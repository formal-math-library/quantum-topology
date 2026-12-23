/-
Born pictures on the axis as shells over annuli born between parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Strip.Basic
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupArcs
import Canon.Lasagna.SphereProduct.Proofs.Shapes.ExchangeMoves
import Canon.Lemmas.FoamCategories.Kirby.PairPictures

/-!
# Cups as born pictures

While the parallels of an alternating cable make room on the axis an annulus is born on the
segment between the two new places.  With a clock that runs at unit speed near the upper end this
is the strip picture of a birth, and the born picture is a shell over the cobordism it sweeps.

## Main results

* `FoamCat.KirbyColour.exists_birthClock`: the clock.
* `FoamCat.KirbyColour.exists_pairBirth_of_bornPicture`: the cobordism under a born picture.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter
open Lasagna (copyRadius bornHeight bornTime)

noncomputable section

namespace FoamCat.KirbyColour

/-- **A clock for the arc of a birth**: levels `l`, equal to `|u|` from `U < 1` on, and places `z`
along the segment, with the points of a born curve up to the level `1`. -/
theorem exists_birthClock {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ (l z : ℝ → ℝ) (U : ℝ), U ∈ Ioo (0 : ℝ) 1 ∧ ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ z ∧
      (∀ u, 1 / 2 ≤ l u) ∧ (∀ u, z u ∈ Icc (0 : ℝ) 1) ∧ Function.Injective (fun u => (z u, l u)) ∧
      (∀ u, deriv z u ≠ 0 ∨ deriv l u ≠ 0) ∧ (∀ u, |u| ≤ U → l u ≤ U) ∧
      (∀ u, U ≤ |u| → l u = |u|) ∧ (∀ u, U ≤ u → z u = 1) ∧ (∀ u, u ≤ -U → z u = 0) ∧
      ∀ t s, (∃ u, |u| ≤ 1 ∧ l u = t ∧ z u = s) ↔
        ∃ v ∈ Icc (0 : ℝ) 1, 2 * bornHeight v - 1 = t ∧ bornTime ε v = s := by
  set F₀ : ℝ := 2 * bornHeight (1 - ε) - 1 with hF₀
  have hH1 : bornHeight 1 = 1 := by
    rw [Lasagna.bornHeight_eq (by simp), Lasagna.bornRadius, mul_one, Real.sin_pi]; simp
  have hF1 : F₀ < 1 := by
    have := Lasagna.strictMonoOn_bornHeight (show (1 / 2 : ℝ) ≤ 1 - ε by linarith)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) (by linarith)
    linarith
  have hF2 : 1 / 2 ≤ F₀ := by linarith [Lasagna.le_bornHeight (1 - ε)]
  set U₀ : ℝ := (1 + F₀) / 2 with hU₀
  have hU₀pos : 0 < U₀ := by linarith
  set c : ℝ := (1 / 2 - ε) / U₀ with hcdef
  have hc : 0 < c := div_pos (by linarith) hU₀pos
  have hcU : c * U₀ = 1 / 2 - ε := div_mul_cancel₀ _ hU₀pos.ne'
  let F : ℝ → ℝ := fun u => 2 * bornHeight (1 / 2 + c * u) - 1
  have hFsm : ContDiff ℝ ∞ F :=
    (contDiff_const.mul (Lasagna.contDiff_bornHeight.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).sub contDiff_const
  have hFe : ∀ u, F (-u) = F u := fun u => by
    simp only [F]; rw [← Lasagna.bornHeight_one_sub]; ring_nf
  have hFm : StrictMonoOn F (Ici 0) := fun u hu v hv huv => by
    have := Lasagna.strictMonoOn_bornHeight (show (1 / 2 : ℝ) ≤ 1 / 2 + c * u by
      nlinarith [mem_Ici.1 hu]) (show (1 / 2 : ℝ) ≤ 1 / 2 + c * v by nlinarith [mem_Ici.1 hv])
      (by nlinarith)
    simp only [F]; linarith
  have hFU : F U₀ = F₀ := by simp only [F, hcU, hF₀]; ring_nf
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (hFsm.continuous.continuousAt.eventually (Iio_mem_nhds (show F U₀ < U₀ by linarith)))
  set U : ℝ := U₀ + min (δ / 2) ((1 - U₀) / 2) with hU
  have hm : 0 < min (δ / 2) ((1 - U₀) / 2) := lt_min (by linarith) (by linarith)
  have hU1 : U < 1 := by linarith [min_le_right (δ / 2) ((1 - U₀) / 2)]
  have hFle : ∀ u ∈ Icc U₀ U, F u ≤ u := fun u hu => by
    have := hnear (show dist U U₀ < δ by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (δ / 2) ((1 - U₀) / 2)])
    have := hFm.monotoneOn (mem_Ici.2 (hU₀pos.le.trans hu.1))
      (mem_Ici.2 (show 0 ≤ U by linarith)) hu.2
    linarith [hu.1]
  let χ : ℝ → ℝ := fun u => Real.smoothTransition ((u - U₀) / (U - U₀))
  have hχsm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ u ≤ U₀, χ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ u, U ≤ u → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  let l : ℝ → ℝ := fun u => F u + χ u * (u - F u) + χ (-u) * (-u - F u)
  have hlsm : ContDiff ℝ ∞ l := (hFsm.add (hχsm.mul (contDiff_id.sub hFsm))).add
    ((hχsm.comp contDiff_neg).mul (contDiff_neg.sub hFsm))
  have hle : ∀ u, l (-u) = l u := fun u => by simp only [l, neg_neg, hFe]; ring
  have hlr : ∀ u, -U₀ < u → l u = F u + χ u * (u - F u) := fun u hu => by
    simp only [l, hχ0 (-u) (by linarith)]; ring
  have hlU : ∀ u, U ≤ |u| → l u = |u| := by
    intro u hu
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hu ⊢
      rw [hlr u (by linarith), hχ1 u hu]; ring
    · rw [abs_of_nonpos h] at hu ⊢
      rw [← hle, hlr (-u) (by linarith), hχ1 (-u) hu]; ring
  have hl0 : ∀ u, |u| ≤ U₀ → l u = F u := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    simp only [l, hχ0 u h2, hχ0 (-u) (by linarith)]; ring
  have hd : ∀ u : ℝ, 0 < u → 0 < deriv l u := fun u hu => by
    have e : l =ᶠ[𝓝 u] fun v => F v + χ v * (v - F v) := by
      filter_upwards [Ioi_mem_nhds (show -U₀ < u by linarith)] with v hv using hlr v hv
    have hF' : HasDerivAt F (deriv F u) u := (hFsm.differentiable (by simp) u).hasDerivAt
    have hχ' : HasDerivAt χ (deriv χ u) u := (hχsm.differentiable (by simp) u).hasDerivAt
    rw [e.deriv_eq, (hF'.fun_add (hχ'.fun_mul ((hasDerivAt_id' u).fun_sub hF'))).deriv]
    have hFpos : 0 < deriv F u := by
      have h : HasDerivAt F (2 * (deriv bornHeight (1 / 2 + c * u) * (c * 1))) u :=
        (((Lasagna.contDiff_bornHeight.differentiable (by simp) _).hasDerivAt.comp u
          (((hasDerivAt_id u).const_mul c).const_add (1 / 2))).const_mul 2).sub_const 1
      rw [h.deriv]
      have := Lasagna.deriv_bornHeight_pos (show 1 / 2 < 1 / 2 + c * u by nlinarith)
      positivity
    have hprod : 0 ≤ deriv χ u * (u - F u) := by
      rcases lt_or_ge u U₀ with h | h
      · have : χ =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with v hv using hχ0 v (le_of_lt hv)
        rw [this.deriv_eq, deriv_const, zero_mul]
      rcases le_or_gt u U with h' | h'
      · refine mul_nonneg (Monotone.deriv_nonneg fun v w hvw =>
          Real.smoothTransition.monotone ?_) (sub_nonneg.2 (hFle u ⟨h, h'⟩))
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      · have : χ =ᶠ[𝓝 u] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h'] with v hv using hχ1 v (le_of_lt hv)
        rw [this.deriv_eq, deriv_const, zero_mul]
    have h0 : 0 ≤ χ u := Real.smoothTransition.nonneg _
    have h1 : χ u ≤ 1 := Real.smoothTransition.le_one _
    have : 0 < (1 - χ u) * deriv F u + χ u := by
      rcases h1.lt_or_eq with h | h
      · nlinarith
      · rw [h]; simp
    linarith [show deriv F u + (deriv χ u * (u - F u) + χ u * (1 - deriv F u)) =
      (1 - χ u) * deriv F u + χ u + deriv χ u * (u - F u) by ring]
  have hlm : StrictMonoOn l (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hlsm.continuous.continuousOn fun x hx =>
      hd x (by simpa using hx)
  have habs : ∀ u, l |u| = l u := fun u => by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hle]
  have hlow : ∀ u, |u| ≤ U → l u ≤ U := fun u hu => by
    rw [← habs]
    refine (hlm.monotoneOn (abs_nonneg u) (show (0 : ℝ) ≤ U by linarith) hu).trans ?_
    rw [hlU U (le_abs_self U), abs_of_pos (by linarith)]
  let z : ℝ → ℝ := fun u => bornTime ε (1 / 2 + c * u)
  have hzsm : ContDiff ℝ ∞ z := (Lasagna.contDiff_bornTime ε).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hz1 : ∀ u, U₀ ≤ u → z u = 1 := fun u hu =>
    Lasagna.bornTime_of_ge hε (by nlinarith)
  have hz0 : ∀ u, u ≤ -U₀ → z u = 0 := fun u hu =>
    Lasagna.bornTime_of_le hε hε' (by nlinarith)
  have hzn : ∀ u, z (-u) = 1 - z u := fun u => by
    simp only [z]; rw [← Lasagna.bornTime_one_sub hε hε']; ring_nf
  have hzhalf : ∀ u : ℝ, 0 < u → 1 / 2 < z u := fun u hu =>
    lt_of_lt_of_le (lt_min (by nlinarith) (by norm_num))
      ((Lasagna.bornTime_bounds hε hε').2 (by nlinarith)).1
  refine ⟨l, z, U, ⟨by linarith, hU1⟩, hlsm, hzsm, fun u => ?_, fun u =>
    Lasagna.Shape.bornTime_mem hε hε' _, fun u v e => ?_, fun u => ?_, hlow, hlU,
    fun u hu => hz1 u (by linarith), fun u hu => hz0 u (by linarith), fun t s => ?_⟩
  · rw [← habs]
    refine le_trans ?_ (hlm.monotoneOn self_mem_Ici (abs_nonneg u) (abs_nonneg u))
    rw [hl0 0 (by rw [abs_zero]; linarith)]
    simp only [F]
    linarith [Lasagna.le_bornHeight (1 / 2 + c * 0)]
  · obtain ⟨ez, el⟩ := Prod.mk.inj e
    have h : |u| = |v| := hlm.injOn (abs_nonneg u) (abs_nonneg v) (by rw [habs, habs, el])
    rcases abs_eq_abs.1 h with h | h
    · exact h
    rw [h, hzn] at ez
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have := hzhalf (-v) (by linarith)
      rw [hzn] at this
      linarith
    · rw [h, hv, neg_zero]
    · linarith [hzhalf v hv]
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · refine .inr ?_
      have := hd (-u) (by linarith)
      rw [show l = fun v => l (-v) from funext fun v => (hle v).symm, deriv_comp_neg]
      linarith
    · subst hu
      left
      have h : HasDerivAt z (1 * (c * 1)) 0 := by
        have hb : HasDerivAt (bornTime ε) 1 (1 / 2 + c * 0) := by
          rw [mul_zero, add_zero]
          refine (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (show 2 * ε < 1 / 2 by linarith)
            (show 1 / 2 < 1 - 2 * ε by linarith)] with v hv
          exact Lasagna.bornTime_of_mem hε ⟨hv.1.le, hv.2.le⟩
        exact hb.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add (1 / 2))
      rw [h.deriv]
      simp [hc.ne']
    · exact .inr (hd u hu).ne'
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    rcases le_or_gt |u| U₀ with h | h
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      exact ⟨1 / 2 + c * u, ⟨by nlinarith, by nlinarith⟩, (hl0 u h).symm, rfl⟩
    have hrange : l u ∈ Icc F₀ 1 := by
      rw [← habs]
      constructor
      · rw [← hFU, ← hl0 U₀ (by rw [abs_of_pos hU₀pos])]
        exact hlm.monotoneOn hU₀pos.le (abs_nonneg u) h.le
      · refine (hlm.monotoneOn (abs_nonneg u) (show (0 : ℝ) ≤ 1 by norm_num) hu).trans ?_
        rw [hlU 1 (by rw [abs_one]; linarith), abs_one]
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc (show 1 - ε ≤ 1 by linarith)
      ((continuous_const.mul Lasagna.contDiff_bornHeight.continuous).sub
        continuous_const).continuousOn (show l u ∈ Icc (2 * bornHeight (1 - ε) - 1)
          (2 * bornHeight 1 - 1) by rw [hH1, ← hF₀]; norm_num; exact hrange)
    rcases lt_abs.1 h with h' | h'
    · exact ⟨v, ⟨by linarith [hv.1], hv.2⟩, e,
        (Lasagna.bornTime_of_ge hε hv.1).trans (hz1 u h'.le).symm⟩
    · refine ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_,
        (Lasagna.bornTime_of_le hε hε' (by linarith [hv.1])).trans (hz0 u (by linarith)).symm⟩
      rw [Lasagna.bornHeight_one_sub]
      exact e
  · rintro ⟨v, hv, rfl, rfl⟩
    have right : ∀ w : ℝ, 1 - ε < w → w ≤ 1 →
        ∃ u, U₀ ≤ u ∧ u ≤ 1 ∧ l u = 2 * bornHeight w - 1 := fun w h1 h2 => by
      have a := Lasagna.strictMonoOn_bornHeight.monotoneOn (show (1 / 2 : ℝ) ≤ 1 - ε by linarith)
        (show 1 / 2 ≤ w by linarith) h1.le
      have b := Lasagna.strictMonoOn_bornHeight.monotoneOn (show 1 / 2 ≤ w by linarith)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) h2
      obtain ⟨u, hu, e⟩ := intermediate_value_Icc (show U₀ ≤ 1 by linarith)
        hlsm.continuous.continuousOn (show 2 * bornHeight w - 1 ∈ Icc (l U₀) (l 1) by
          rw [hl0 U₀ (by rw [abs_of_pos hU₀pos]), hFU, hlU 1 (by rw [abs_one]; linarith),
            abs_one]
          constructor <;> linarith)
      exact ⟨u, hu.1, hu.2, e⟩
    rcases le_or_gt v (1 - ε) with h1 | h1
    · rcases le_or_gt ε v with h2 | h2
      · have e : 1 / 2 + c * ((v - 1 / 2) / c) = v := by field_simp; ring
        have habsu : |(v - 1 / 2) / c| ≤ U₀ := by
          rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm, hcU, abs_le]
          constructor <;> linarith
        refine ⟨(v - 1 / 2) / c, by linarith, ?_, by simp only [z, e]⟩
        rw [hl0 _ habsu]
        simp only [F, e]
      · obtain ⟨u, hu0, hu1, e⟩ := right (1 - v) (by linarith) (by linarith [hv.1])
        refine ⟨-u, by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hu1, ?_, ?_⟩
        · rw [hle, e, Lasagna.bornHeight_one_sub]
        · rw [hz0 _ (by linarith), Lasagna.bornTime_of_le hε hε' h2.le]
    · obtain ⟨u, hu0, hu1, e⟩ := right v h1 hv.2
      exact ⟨u, by rw [abs_of_nonneg (by linarith)]; exact hu1, e,
        by rw [hz1 u hu0, Lasagna.bornTime_of_ge hε h1.le]⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {j : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)} {H : ℝ} {f : Parallel m ≃ Lasagna.Strand k}
  {ε : ℝ} {θ : ℝ → ℝ}

/-- The place of an old parallel while room is made, at the time `τ` of a shell. -/
def roomPlace (i : Fin n) (j : ℕ) (θ : ℝ → ℝ) (a : Parallel m) (τ : ℝ) : ℝ :=
  copyRadius a.2 +
    (copyRadius (newNumber i j a) - copyRadius a.2) * roomStage (θ ((1 + τ) / 2))

/-- While room is made the paths keep to the axis. -/
theorem cupPath_eq_roomPlace (a : Parallel m) {ρ : ℝ} (hρ : θ ρ ≤ 2 / 3) :
    cupPath i j H f a (θ ρ) = (roomPlace i j θ a (2 * ρ - 1) : ℂ) := by
  rw [roomPlace, show (1 + (2 * ρ - 1)) / 2 = ρ by ring]
  refine Complex.ext ?_ ?_ <;> simp [re_cupPath, im_cupPath, (moveStage_of_le hρ).1]

/-- **A born picture on the axis is a shell over an annulus born between parallels.** -/
theorem exists_pairBirth_of_bornPicture (T : Knot.Tube L) (hj : j ≤ m i)
    (hε : 0 < ε) (hε' : ε < 1 / 4) (hθ : Lasagna.Shape.IsSchedule (1 / 2) θ 0 (1 / 2))
    (hθle : ∀ ρ, θ ρ ≤ 1 / 2) (hθ' : ∀ ρ, 3 / 4 ≤ ρ → θ ρ = 1 / 2)
    (B : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i)))
    (hb : ∀ q, (B.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hB : B.surface.HasShape T.toSphere (Lasagna.Shape.bornPicture (fun a : Parallel m => a.1)
      (fun a => parallelSign a.2) (cupPath i j H f) i (cupArcAt k i j H) (1 / 2) ε 1 θ)) :
    ∃ S, IsPairBirth T m i j S ∧ B.IsShellOver S := by
  obtain ⟨l, z, U, hU, hlsm, hzsm, hlhalf, hz, hinj, hreg, hlow, hhigh, hz1, hz0, himg⟩ :=
    exists_birthClock hε hε'
  have hU0 := hU.1
  set Δ : ℝ := copyRadius (j + 1) - copyRadius j with hΔ
  have hΔ0 : 0 < Δ := sub_pos.2 (copyRadius_strictMono (Nat.lt_succ_self j))
  let y : ℝ → ℝ := fun u => copyRadius j + Δ * z u
  have hy : ∀ u, y u ∈ Icc (copyRadius j) (copyRadius (j + 1)) := fun u => by
    obtain ⟨h1, h2⟩ := hz u
    constructor <;> simp only [y] <;> nlinarith
  have hysm : ContDiff ℝ ∞ y := contDiff_const.add (contDiff_const.mul hzsm)
  have hyd : ∀ u, deriv y u = Δ * deriv z u := fun u =>
    (((hzsm.differentiable (by simp) u).hasDerivAt.const_mul Δ).const_add _).deriv
  have hyinj : Function.Injective fun u => (y u, l u) := fun u v e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact hinj (Prod.ext (mul_left_cancel₀ hΔ0.ne' (add_left_cancel e1)) e2)
  obtain ⟨δ, hδ, hlo, -⟩ := hθ.exists_margin
  let γ : Parallel m → ℝ → ℝ := roomPlace i j θ
  have hγsm : ∀ a, ContDiff ℝ ∞ (γ a) := fun a => contDiff_const.add (contDiff_const.mul
    (contDiff_stages.1.comp (hθ.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2))))
  have hstage : ∀ s, roomStage s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hγlt : ∀ a b : Parallel m, a.1 = b.1 → (a.2 : ℕ) < b.2 → ∀ τ, γ a τ < γ b τ :=
    fun a b hc h τ => lerp_lt (copyRadius_strictMono h)
      (copyRadius_strictMono (newNumber_lt j hc h)) (hstage _).1 (hstage _).2
  have hγlate : ∀ a τ, 1 / 2 ≤ τ → γ a τ = copyRadius (newNumber i j a) := fun a τ hτ => by
    simp only [γ, roomPlace, hθ' _ (show 3 / 4 ≤ (1 + τ) / 2 by linarith),
      roomStage_of_ge (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  have hγearly : ∀ a τ, τ ≤ 2 * δ → γ a τ = copyRadius a.2 := fun a τ hτ => by
    simp [γ, roomPlace, hlo ((1 + τ) / 2) (by linarith), roomStage,
      Real.smoothTransition.zero_of_nonpos]
  have hapart : ∀ a : Parallel m, a.1 = i → ∀ u, y u ≠ γ a (l u) := fun a ha u e => by
    rw [hγlate a _ (hlhalf u)] at e
    have h1 := copyRadius_strictMono.le_iff_le.1 (e ▸ (hy u).1)
    have h2 := copyRadius_strictMono.le_iff_le.1 (e ▸ (hy u).2)
    have := newNumber_ne j (i := i) (a := a) ha
    omega
  let C : RotatedCurves T (Option (Parallel m)) :=
    { comp := fun x => x.elim i Sigma.fst
      dir := fun x => x.elim (parallelSign (j + 1)) fun a => parallelSign a.2
      place := fun x => x.elim y γ
      time := fun x => x.elim l fun _ => id
      dir_sq := fun x => by cases x <;> exact parallelSign_mul_self _
      contDiff_place := fun x => by cases x; exacts [hysm, hγsm _]
      contDiff_time := fun x => by cases x; exacts [hlsm, contDiff_id]
      regular := fun x u => by
        cases x
        · simp only [Option.elim, hyd, ne_eq, mul_eq_zero, hΔ0.ne', false_or]
          exact hreg u
        · exact Or.inr (by simp)
      injective := fun x y' u v hc hp ht => by
        rcases x with _ | a <;> rcases y' with _ | b <;> simp only [Option.elim] at hc hp ht
        · exact ⟨rfl, hyinj (Prod.ext hp ht)⟩
        · exact absurd (hp.trans (by rw [ht]; rfl)) (hapart b hc.symm u)
        · exact absurd (hp.symm.trans (by rw [← ht]; rfl)) (hapart a hc v)
        · obtain rfl : u = v := ht
          refine ⟨?_, rfl⟩
          rcases lt_trichotomy (a.2 : ℕ) b.2 with h | h | h
          · exact absurd hp (hγlt a b hc h u).ne
          · exact congrArg some (parallel_ext hc h)
          · exact absurd hp.symm (hγlt b a hc.symm h u).ne
      proper := fun x => by
        cases x
        · refine (tendsto_norm_cocompact_atTop (E := ℝ)).congr' ?_
          filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with u hu
          have h1 : (1 : ℝ) ≤ |u| := hu
          simp [hhigh u (by linarith [hU.2])]
        · exact tendsto_norm_cocompact_atTop (E := ℝ) }
  have hi : addPair m i i = m i + 2 := by simp [addPair]
  have hlarge : ∀ u, U < l u → U < |u| := fun u hu => by
    by_contra h
    linarith [hlow u (not_lt.1 h)]
  have early : ∀ t < min (2 * δ) (1 / 2), C.IsVerticalAt m t := fun t ht => by
    have ht1 := ht.trans_le (min_le_left _ _)
    have ht2 := ht.trans_le (min_le_right _ _)
    refine ⟨fun a => ⟨some a, t, rfl, rfl, hγearly a t ht1.le, ?_, by simp [C]⟩, ?_⟩
    · have e : γ a =ᶠ[𝓝 t] fun _ => copyRadius a.2 := by
        filter_upwards [Iio_mem_nhds ht1] with v hv using hγearly a v (le_of_lt hv)
      exact e.deriv_eq.trans (deriv_const _ _)
    · rintro (_ | a) u hu <;> simp only [C, Option.elim] at hu
      · linarith [hlhalf u]
      · exact ⟨a, rfl, hγearly a u (by rw [id] at hu; linarith)⟩
  have late : ∀ t, max U (1 / 2) < t → C.IsVerticalAt (addPair m i) t := fun t ht => by
    have ht1 := (le_max_left _ _).trans_lt ht
    have ht2 := (le_max_right _ _).trans_lt ht
    have vert : ∀ (u : ℝ) (v : ℝ), U < u → (∀ w, U ≤ w → y w = v) → deriv y u = 0 := by
      intro u v hu hv
      have e : y =ᶠ[𝓝 u] fun _ => v := by
        filter_upwards [Ioi_mem_nhds hu] with w hw using hv w (le_of_lt hw)
      exact e.deriv_eq.trans (deriv_const _ _)
    refine ⟨fun b => ?_, ?_⟩
    · rcases parallel_addPair_cases hj b with ⟨hk, hl | hl⟩ | ⟨a, hk, hl⟩
      · have hle : ∀ w, w ≤ -U → y w = copyRadius j := fun w hw => by simp [y, hz0 w hw]
        have e1 : l =ᶠ[𝓝 (-t)] fun w => -w := by
          filter_upwards [Iio_mem_nhds (show -t < -U by linarith)] with w hw
          rw [mem_Iio] at hw
          rw [hhigh w (by rw [abs_of_nonpos] <;> linarith), abs_of_nonpos (by linarith)]
        have e2 : y =ᶠ[𝓝 (-t)] fun _ => copyRadius j := by
          filter_upwards [Iio_mem_nhds (show -t < -U by linarith)] with w hw
          exact hle w (le_of_lt hw)
        refine ⟨none, -t, ?_, hk.symm, ?_, ?_, ?_⟩
        · simp [C, e1.eq_of_nhds]
        · simp [C, hl, e2.eq_of_nhds]
        · exact e2.deriv_eq.trans (deriv_const _ _)
        · simp [C, hl, e1.deriv_eq, parallelSign_succ]
      · have hge : ∀ w, U ≤ w → y w = copyRadius (j + 1) := fun w hw => by
          simp [y, hz1 w hw, Δ]
        have e1 : l =ᶠ[𝓝 t] id := by
          filter_upwards [Ioi_mem_nhds ht1] with w hw
          rw [mem_Ioi] at hw
          rw [hhigh w (by rw [abs_of_nonneg] <;> linarith), abs_of_nonneg (by linarith)]
          rfl
        refine ⟨none, t, ?_, hk.symm, ?_, vert t _ ht1 hge, ?_⟩
        · simp [C, e1.eq_of_nhds]
        · simp [C, hl, hge t ht1.le]
        · simp [C, hl, e1.deriv_eq]
      · refine ⟨some a, t, rfl, hk, ?_, ?_, ?_⟩
        · simp only [C, Option.elim, hγlate a t ht2.le, ← hl, newNumber]
        · have e : γ a =ᶠ[𝓝 t] fun _ => copyRadius (newNumber i j a) := by
            filter_upwards [Ioi_mem_nhds ht2] with v hv using hγlate a v (le_of_lt hv)
          exact e.deriv_eq.trans (deriv_const _ _)
        · rw [← hl]
          split_ifs <;> simp [C, parallelSign_skipPair]
    · rintro (_ | a) u hu <;> simp only [C, Option.elim] at hu
      · rcases lt_abs.1 (hlarge u (by linarith)) with h | h
        · exact ⟨⟨i, ⟨j + 1, by omega⟩⟩, rfl, by simp [C, y, hz1 u h.le, Δ]⟩
        · exact ⟨⟨i, ⟨j, by omega⟩⟩, rfl, by simp [C, y, hz0 u (by linarith)]⟩
      · exact ⟨newParallel i j a, rfl, hγlate a u (by rw [id] at hu; linarith)⟩
  let S := C.toCobordism (m := m) (m' := addPair m i)
    ⟨min (2 * δ) (1 / 2), lt_min (by linarith) (by norm_num), early⟩
    ⟨1 - max U (1 / 2), sub_pos.2 (max_lt hU.2 (by norm_num)), fun t ht => late t (by linarith)⟩
  have hcar : C.carrier = strandPart T γ ∪ arcPart T i (fun u => (y u, l u)) := by
    ext q
    constructor
    · rintro ⟨x, r, rfl⟩
      rcases x with _ | a
      · exact Or.inr ⟨r.2, _, rfl, rfl⟩
      · exact Or.inl ⟨a, _, rfl⟩
    · rintro (⟨a, t, h⟩ | ⟨u, t, h2, h1⟩)
      · refine ⟨some a, (parallelSign a.2 * t, q.2), Prod.ext ?_ rfl⟩
        simp [RotatedCurves.map, C, ← mul_assoc, parallelSign_mul_self, h]
      · refine ⟨none, (parallelSign (j + 1) * t, u), Prod.ext ?_ h2.symm⟩
        simp [RotatedCurves.map, C, ← mul_assoc, parallelSign_mul_self, h1]
  have hpic : IsBirthPicture m i j γ (fun u => (y u, l u)) := by
    refine ⟨fun a => ⟨hγsm a, fun τ => ⟨?_, ?_⟩⟩, fun a τ h => hγearly a τ (by linarith),
      fun a τ h => hγlate a τ (by linarith), hγlt, hysm.prodMk hlsm, hyinj, fun u h0 => ?_,
      fun u => ⟨⟨?_, ?_⟩, by linarith [hlhalf u]⟩, ⟨1, le_rfl, fun u h => ?_, fun u h => ?_⟩,
      hapart⟩
    · simpa [γ, roomPlace] using lerp_lt (Lasagna.Strand.copyRadius_pos (a.2 : ℕ))
        (Lasagna.Strand.copyRadius_pos (newNumber i j a)) (hstage (θ ((1 + τ) / 2))).1
          (hstage (θ ((1 + τ) / 2))).2
    · simpa [γ, roomPlace] using lerp_lt (copyRadius_lt_one (a.2 : ℕ))
        (copyRadius_lt_one (newNumber i j a)) (hstage (θ ((1 + τ) / 2))).1
          (hstage (θ ((1 + τ) / 2))).2
    · have h := ((hysm.differentiable (by simp) u).hasDerivAt.prodMk
        (hlsm.differentiable (by simp) u).hasDerivAt)
      rw [h.deriv, Prod.mk_eq_zero, hyd, mul_eq_zero, or_iff_right hΔ0.ne'] at h0
      exact (hreg u).elim (absurd h0.1) (absurd h0.2)
    · exact (Lasagna.Strand.copyRadius_pos j).trans_le (hy u).1
    · exact (hy u).2.trans_lt (copyRadius_lt_one _)
    · simp [y, hz0 u (by linarith [hU.2]), hhigh u (by rw [abs_of_nonpos] <;> linarith [hU.2]),
        abs_of_nonpos (show u ≤ 0 by linarith)]
    · simp [y, hz1 u (by linarith [hU.2]), Δ, hhigh u (by rw [abs_of_nonneg] <;> linarith [hU.2]),
        abs_of_nonneg (show 0 ≤ u by linarith)]
  have key : ∀ (c : Fin n) (ρ t w : ℝ), Lasagna.shellMap T.toSphere c (ρ, t, (w : ℂ)) =
      Lasagna.radialPoint (T c (t, (w : ℂ)), 2 * ρ - 1) := fun c ρ t w => by
    simp only [Lasagna.radialPoint, show (1 + (2 * ρ - 1)) / 2 = ρ by ring]
    rfl
  have hseg : ∀ w, (cupSegment j w : ℝ) = copyRadius j + Δ * w ∨
      (cupSegment j w : ℝ) = copyRadius j + Δ * (1 - w) := fun w => by
    rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩
    · left; simp only [cupSegment, e, e', Δ]; ring
    · right; simp only [cupSegment, e, e', Δ]; ring
  have hseg' : ∀ v ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (0 : ℝ) 1, bornHeight w = bornHeight v ∧
      cupSegment j (bornTime ε v) = copyRadius j + Δ * bornTime ε w ∧
      cupSegment j (bornTime ε w) = copyRadius j + Δ * bornTime ε v := fun v hv => by
    rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact ⟨v, hv, rfl, by simp only [cupSegment, e, e', Δ]; ring,
        by simp only [cupSegment, e, e', Δ]; ring⟩
    · refine ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, Lasagna.bornHeight_one_sub v,
        ?_, ?_⟩ <;>
        simp only [cupSegment, e, e', Δ, Lasagna.bornTime_one_sub hε hε'] <;> ring
  have hlone : ∀ u, l u ≤ 1 → |u| ≤ 1 := fun u hu => by
    by_contra h
    rw [hhigh u (by linarith [hU.2, not_le.1 h])] at hu
    exact h hu
  have hsurf : B.surface.carrier = Lasagna.radialPoint '' S.surface := by
    rw [hB.carrier_eq]
    have harc : ∀ v : ℝ, (Lasagna.Shape.movingCurve (cupArcAt k i j H) ε 1 θ v) =
        (bornHeight (1 - v), (cupSegment j (bornTime ε (1 - v)) : ℂ)) := fun v => by
      simp only [Lasagna.Shape.movingCurve, one_mul,
        hθ' _ (Lasagna.le_bornHeight (1 - v)), (cupArcAt_ends _).1]
    ext x
    constructor
    · rintro ⟨_, _, _, ⟨a, u, hu, c, -, e⟩ | ⟨v, hv, c, -, e⟩, t, rfl⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        set ρ := Lasagna.Shape.motionRadius (1 / 2) (parallelSign a.2) u with hρ
        have hρm := Lasagna.Shape.motionRadius_mem (show (1 / 2 : ℝ) ≤ 1 by norm_num)
          (parallelSign_mul_self a.2) hu
        rw [← hρ] at hρm
        refine ⟨(T a.1 (t, (γ a (2 * ρ - 1) : ℂ)), 2 * ρ - 1),
          ⟨hcar.symm.subset (.inl ⟨a, t, rfl⟩), ⟨by linarith [hρm.1], by linarith [hρm.2]⟩⟩, ?_⟩
        simp only [Lasagna.Shape.motionCurve, ← hρ]
        rw [cupPath_eq_roomPlace a ((hθle ρ).trans (by norm_num)), key]
      · rw [Lasagna.Shape.bornInterval_one] at hv
        simp only [Prod.mk.injEq] at e
        obtain ⟨e₁, e₂, -⟩ := e
        rw [e₁, e₂]
        obtain ⟨w, hw, hwH, hwS, -⟩ := hseg' (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
        obtain ⟨u, hu, hul, huz⟩ := (himg _ _).2 ⟨w, hw, rfl, rfl⟩
        refine ⟨(T i (t, (y u : ℂ)), l u), ⟨hcar.symm.subset (.inr ⟨u, t, rfl, rfl⟩),
          ⟨by linarith [hlhalf u], ?_⟩⟩, ?_⟩
        · show l u ≤ 1
          rcases le_total U |u| with h | h
          · exact (hhigh u h).trans_le hu
          · exact (hlow u h).trans hU.2.le
        · simp only [harc]
          rw [key, hwS, hul, hwH]
          simp only [y, huz]
    · rintro ⟨⟨p, τ⟩, ⟨hp, h0, h1⟩, rfl⟩
      have hq := hcar.subset hp
      simp only [strandPart, arcPart, mem_union, mem_ofPred_eq] at hq
      simp only at h0 h1
      rcases hq with ⟨a, t, rfl⟩ | ⟨u, t, rfl, rfl⟩
      · obtain ⟨v, hv, hvρ⟩ : ∃ v ∈ Icc (0 : ℝ) 1,
            Lasagna.Shape.motionRadius (1 / 2) (parallelSign a.2) v = (1 + τ) / 2 := by
          refine ⟨orient a.2 τ, orient_mem _ ⟨h0, h1⟩, ?_⟩
          rcases parallelSign_eq_one_or a.2 with e | e <;>
            simp only [Lasagna.Shape.motionRadius, orient, e] <;> ring
        refine ⟨a.1, _, _, .inl ⟨a, v, hv, 1, one_pos, rfl⟩, t, ?_⟩
        simp only [Lasagna.Shape.motionCurve, hvρ]
        rw [cupPath_eq_roomPlace a ((hθle _).trans (by norm_num)), key,
          show 2 * ((1 + τ) / 2) - 1 = τ by ring]
      · obtain ⟨v, hv, hvl, hvz⟩ := (himg (l u) (z u)).1 ⟨u, hlone u h1, rfl, rfl⟩
        obtain ⟨w, hw, hwH, -, hwS⟩ := hseg' v hv
        refine ⟨i, _, _, .inr ⟨1 - w, ?_, 1, one_pos, rfl⟩, t, ?_⟩
        · rw [Lasagna.Shape.bornInterval_one]
          exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
        · simp only [harc, sub_sub_cancel]
          rw [key, hwS, hwH, hvl]
          simp only [y, hvz]
  exact ⟨S, ⟨hj, γ, _, hpic, hcar⟩, fun p _ => hb p, hsurf⟩

end FoamCat.KirbyColour

end
