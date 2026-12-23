/-
Third moves with clearable discs suffice.
-/
import Canon.Bridge.Proofs.KhRTwo.ThirdDetour.Clear
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Displaced
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.PushTrack

/-!
# Third moves with clearable discs suffice

Near a positive triple point a moving link makes a detour: its upper strand makes a finger, the link
moves through the triple point, and the finger is taken back.  The finger passes no triple point,
and the disc of the third move in between can be cleared.

## Main definitions

* `FloerLinks.ClearThird.IsDetour`: the pushes that make such a detour possible.

## Main results

* `FloerLinks.ClearThird.exists_isDetour`: there are such pushes near a triple point.
* `KhRTwo.IsClearClosed.track_of_clearable`: a property of cobordisms that holds of the tracks of
  first and second moves and of positive third moves with clearable discs holds of all tracks.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (PlaneDiagram IsTripleTime planeDet SameParam vertProj vertProjL)
open FloerLinks.CyclicThird
open Knot

namespace FloerLinks.ClearThird

variable {n : ℕ} {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The push of the link passes no triple point, and in the end the disc of radius `r₀` about `x`
can be cleared. -/
structure IsDetour {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : EuclideanSpace ℝ (Fin 3)}
    (h : IsSlow g W) (x : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop where
  exists_isProjectionOf : ∃ D : PlaneDiagram n, D.IsProjectionOf (fingerLink h 1 L)
  velocity : ∀ a l τ, vertProj (deriv (fingerLink h a L l) τ) ≠ 0
  not_isTriple : ∀ a l m o τ σ ρ, ¬IsTriple (fingerLink h a L) l m o τ σ ρ
  isClearable : ∀ r ≤ r₀, KhRTwo.IsClearable (fingerLink h 1 L) x r

/-- **Detours.**  Near a positive triple point there are pushes that make a detour possible and
leave the triple point as it is. -/
theorem exists_isDetour (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {i j k : Fin n} {s t r : ℝ} (ht : IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r)
    (h₁₂ : G e j t 2 < G e i s 2) (h₂₃ : G e k r 2 < G e j t 2) (hs : IsPositiveSigns
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
      (planeDet (deriv (fun τ => vertProj (G e j τ)) t) (deriv (fun τ => vertProj (G e k τ)) r))) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → ℝ) (W : EuclideanSpace ℝ (Fin 3)) (h : IsSlow g W)
      (x : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ), 0 < r₀ ∧
      Diagram.IsEventTimeAt (fun u i τ => vertProj (fingerLink h 1 (G u) i τ)) e x ∧
      IsPositiveAt (fun u => fingerLink h 1 (G u)) e x ∧
      ∀ᶠ u in 𝓝 e, (∃ D : PlaneDiagram n, D.IsProjectionOf (G u)) → IsDetour h x r₀ (G u) := by
  obtain ⟨x, hx⟩ : ∃ x, vertProj (G e i s) = x := ⟨_, rfl⟩
  have hxj : vertProj (G e j t) = x := ht.eq₁₂.symm.trans hx
  have hxk : vertProj (G e k r) = x := ht.eq₂₃.symm.trans hxj
  let κ : Fin 3 → Fin n := ![i, j, k]
  let τ₀ : Fin 3 → ℝ := ![s, t, r]
  have hκ : ∀ b, vertProj (G e (κ b) (τ₀ b)) = x := fun b => by
    fin_cases b
    exacts [hx, hxj, hxk]
  have hd : ∀ l m τ σ, vertProj (G e l τ) = vertProj (G e m σ) → ¬SameParam l m τ σ →
      planeDet (vertProj (deriv (G e l) τ)) (vertProj (deriv (G e m) σ)) ≠ 0 :=
    fun l m τ σ he hne => by
      have := ht.transversal l m τ σ he hne
      rwa [deriv_vertProj, deriv_vertProj] at this
  -- the constants
  obtain ⟨A, σ, hσ0, hσ1, hσ2, hσ12, hv⟩ := exists_axes
    (v := fun b => vertProj (deriv (G e (κ b)) (τ₀ b)))
    (hd i j s t ht.eq₁₂ ht.not_sameParam₁₂) (hd i k s r (hx.trans hxk.symm) ht.not_sameParam₁₃)
    (hd j k t r ht.eq₂₃ ht.not_sameParam₂₃)
  obtain ⟨K', f', C', hf'⟩ := exists_isLift
  obtain ⟨Λ, hΛ, hdisc⟩ := exists_disc A x K'
  obtain ⟨N, K, f, C, hN, hR⟩ := exists_isReach Λ
  have hK : 0 < K + 1 := by linarith [hR.le_bound]
  obtain ⟨ε, hσ⟩ : ∃ ε, IsNearOne σ ε K := by
    have h12 : 0 < |σ 1 - σ 2| := abs_pos.2 (sub_ne_zero.2 hσ12)
    refine ⟨min (1 / 16) (min (K + 1)⁻¹ (|σ 1 - σ 2| / 8)), hσ0, fun b hb => ?_, by positivity,
      min_le_left _ _, ?_, ?_⟩
    · obtain ⟨a₁, a₂⟩ := abs_le.1 hσ1
      obtain ⟨a₃, a₄⟩ := abs_le.1 hσ2
      fin_cases b
      · exact absurd rfl hb
      · constructor <;> simp only [Fin.mk_one] <;> linarith
      · constructor <;> simp only [Fin.reduceFinMk] <;> linarith
    · rw [← le_div_iff₀ hK]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (one_div _).symm
    · have := (min_le_right (1 / 16) (min (K + 1)⁻¹ (|σ 1 - σ 2| / 8))).trans (min_le_right _ _)
      linarith
  -- the heights
  obtain ⟨a, ha, ha'⟩ := exists_between h₁₂
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  let χ : ℝ → ℝ := smoothStep a b
  have hχ : ContDiff ℝ ∞ χ := contDiff_smoothStep a b
  have hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y => ⟨smoothStep_nonneg _ _ y, smoothStep_le_one _ _ y⟩
  obtain ⟨η, hη, on, hη0, hP⟩ := exists_eventually_isPicture hG (κ := κ) (τ₀ := τ₀) hκ
    (fun l q hq => by
      rcases ht.sameParam_of_eq l q (hq.trans hx.symm) with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]) A hv (χ := χ)
    ((eventually_gt_nhds hb').mono fun z hz => smoothStep_of_ge hb hz.le)
    (fun c hc => by
      have : ∀ z₀ < a, ∀ᶠ z in 𝓝 z₀, χ z = 0 := fun z₀ h =>
        (eventually_lt_nhds h).mono fun z hz => smoothStep_of_le hb hz.le
      fin_cases c
      exacts [absurd rfl hc, this _ ha, this _ (h₂₃.trans ha)]) hσ.pos (3 * K + 3 * K' + Λ + 3)
  obtain ⟨r₀, r₁, hr₀, hr₁, hin, hout⟩ := hdisc η hη hη0
  have h : IsSlow (amount (A.scale hη) x f C χ) (A.scale hη).lift := hR.cut.isSlow hχ hχ' _ x
  have hK' : 0 ≤ K' := (hf'.cut.nonneg 0).trans (hf'.apply_le 0)
  have hB : 3 * K ≤ 3 * K + 3 * K' + Λ + 3 := by linarith
  have hclean : ∀ {u}, IsPicture (A.scale hη) x σ ε (3 * K + 3 * K' + Λ + 3) χ on (G u) →
      IsClean (G u) → IsClean (fingerLink h 1 (G u)) := fun hP hL =>
    hP.isClean_fingerLink hR hσ hB hχ hχ' h hL
  have hf : ∀ y ≤ 1, f y = 0 := fun y hy => by
    by_contra h0
    exact absurd (hR.rise.mem_Ioo y h0).1 hy.not_gt
  have ht' := isTripleTime_fingerLink hG ht hx h hf
    (hclean hP.self_of_nhds ⟨fun l τ => deriv_vertProj (G e) l τ ▸ ht.deriv_ne_zero l τ, hd⟩)
    fun l m o τ σ ρ h' => hP.self_of_nhds.isTriple_of_fingerLink hR hσ hB hχ' h h'
  -- the triple point stays as it is
  have h0 : ∀ {l τ}, vertProj (G e l τ) = x → amount (A.scale hη) x f C χ (G e l τ) = 0 :=
    fun hl => amount_eq_zero_of_fst hf (by rw [Axes.fst, hl, sub_self, map_zero]; exact zero_le_one)
  have hat : ∀ {l τ}, vertProj (G e l τ) = x → fingerLink h 1 (G e) l τ = G e l τ ∧
      deriv (fun τ => vertProj (fingerLink h 1 (G e) l τ)) τ =
        deriv (fun τ => vertProj (G e l τ)) τ := fun hl =>
    ⟨by rw [fingerLink_apply, finger_of_eq_zero (h0 hl)],
      by rw [deriv_vertProj, deriv_vertProj, deriv_fingerLink_of_eq_zero h 1 (h0 hl)]⟩
  refine ⟨_, _, h, x, r₀, hr₀, .inr (.inr ⟨i, j, k, s, t, r, ht', ?_⟩),
    KhRTwo.isPositiveAt_of_isPositiveSigns ht' ?_ ?_ ?_ x, hP.mono fun u hP hD => ?_⟩
  · exact (congrArg vertProj (hat hx).1).trans hx
  · rwa [(hat hx).1, (hat hxj).1]
  · rwa [(hat hxk).1, (hat hxj).1]
  · rwa [(hat hx).2, (hat hxj).2, (hat hxk).2]
  obtain ⟨hL, hL'⟩ := exists_isProjectionOf_iff.1 hD
  have hno : ∀ a l m o τ σ ρ, ¬IsTriple (fingerLink h a (G u)) l m o τ σ ρ :=
    fun a l m o τ σ ρ h' => hL' _ _ _ _ _ _ (hP.isTriple_of_fingerLink hR hσ hB hχ' h h').1
  exact ⟨exists_isProjectionOf_iff.2 ⟨hclean hP hL, hno 1⟩,
    fun a l τ => hP.vertProj_deriv_fingerLink_ne_zero hR hB h a (hL.velocity l τ), hno,
    fun r hr => hP.isClearable hR hσ hf' le_rfl hΛ hN hχ hχ' hr₁ hin hout h hD hr⟩

/-- A push without triple points avoids them. -/
theorem IsDetour.avoidsTriples {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : EuclideanSpace ℝ (Fin 3)}
    {h : IsSlow g W} {x : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsDetour h x r₀ L) (a : ℝ → Icc (0 : ℝ) 1) :
    AvoidsTriples (fun _ _ _ => True) fun w => fingerLink h (a w) L := fun w _ =>
  ⟨fun l τ => deriv_vertProj _ l τ ▸ hL.velocity (a w) l τ, fun l m o τ σ ρ h₁ h₂ h₃ h₄ _ => by
    have hne : ∀ {l m τ σ}, fingerLink h (a w) L m σ 2 < fingerLink h (a w) L l τ 2 →
        ¬SameParam l m τ σ := fun {l m τ σ} hlt hs => by
      obtain ⟨rfl, z, hz⟩ := hs
      rw [show τ = σ + z * (2 * π) by linarith,
        ((fingerLink h (a w) L).periodic l).int_mul z σ] at hlt
      exact lt_irrefl _ hlt
    exact hL.not_isTriple (a w) l m o τ σ ρ ⟨h₁, h₂, hne h₃, hne (h₄.trans h₃), hne h₄⟩⟩

end FloerLinks.ClearThird

namespace KhRTwo.IsClearClosed

open FloerLinks.ClearThird

variable {n : ℕ}
  {Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    LinkCobordism L₀ L₁ → Prop} (hQ : IsClearClosed Q)

include hQ

/-- The property holds near positive triple points. -/
theorem holdsNear_of_isPositiveSigns
    {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ} {i j k : Fin n} {s t r : ℝ}
    (ht : IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r)
    (h₁₂ : G e j t 2 < G e i s 2) (h₂₃ : G e k r 2 < G e j t 2) (hs : IsPositiveSigns
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
      (planeDet (deriv (fun τ => vertProj (G e j τ)) t) (deriv (fun τ => vertProj (G e k τ)) r))) :
    HoldsNear Q G e := by
  obtain ⟨g, W, h, x, r₀, hr₀, he, hpos, hev⟩ := exists_isDetour hG ht h₁₂ h₂₃ hs
  obtain ⟨δ₁, hδ₁, hsplit⟩ := exists_track_event (fun u => fingerLink h 1 (G u))
    (contDiff_fingerLink h hG (a := fun _ => 1) contDiff_const contDiff_id) he hpos hr₀
  obtain ⟨δ₂, hδ₂, hev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs hse het ht hgen hp => ?_⟩
  have hd₁ := min_le_left δ₁ δ₂
  have hd₂ := min_le_right δ₁ δ₂
  have hdet : ∀ u ∈ Icc s t, u ≠ e → IsDetour h x r₀ (G u) := fun u hu hue =>
    hev (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]) (hgen u hu hue)
  have hs' : s ∈ Icc s t := ⟨le_rfl, by linarith⟩
  have ht' : t ∈ Icc s t := ⟨by linarith, le_rfl⟩
  obtain ⟨Ds, hDs⟩ := hgen s hs' hse.ne
  obtain ⟨Dt, hDt⟩ := hgen t ht' het.ne'
  have hds := hdet s hs' hse.ne
  have hdt := hdet t ht' het.ne'
  obtain ⟨Es, hEs⟩ := hds.exists_isProjectionOf
  obtain ⟨Et, hEt⟩ := hdt.exists_isProjectionOf
  obtain ⟨h₁, h₂, h₃, hiso⟩ := exists_isotopicB_push h hG hp
  obtain ⟨M, Ψ₁, Ψ₂, hp₁, hp₂, D, H, r, hD, hH, hmove, hkind, hreg, hiso'⟩ :=
    hsplit s t (by linarith) hse het (by linarith)
      (fun u hu hue => (hdet u hu hue).exists_isProjectionOf) h₂
  have hmid := hQ.isotopic hiso' (hQ.stack hH (hkind.elim (hQ.small hp₁ hD hH hmove) fun hc =>
    hQ.third hp₁ hD hH hmove hc.2.1 (hds.isClearable r hc.2.2)) (hQ.regular hp₂ fun w _ => hreg w))
  exact hQ.isotopic hiso (hQ.stack hEt (hQ.stack hEs
    (hQ.track_of_avoidsTriples h₁ (hds.avoidsTriples unitStep) hDs hEs) hmid)
      (hQ.track_of_avoidsTriples h₃ (hdt.avoidsTriples fun w => unitStep (1 - w)) hEt hDt))

/-- **Third moves with clearable discs suffice.**  The property holds of the track of every isotopy
between links with diagrams. -/
theorem track_of_clearable
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n} (h₀ : D₀.IsProjectionOf L₀)
    (h₁ : D₁.IsProjectionOf L₁) : Q L₀ L₁ (LinkCobordism.track Φ hΦ) :=
  hQ.track hΦ (fun _ hG _ _ _ _ _ _ _ ht h₁₂ h₂₃ hs =>
    hQ.holdsNear_of_isPositiveSigns hG ht h₁₂ h₂₃ hs) h₀ h₁

end KhRTwo.IsClearClosed

end
