/-
Framings of glued normal forms on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceBorder
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse

/-!
# Framings at an outer end of the triangle

A border of the triangle that is small late in an end and a border of the strip, read at that end,
together frame every operator on the triangle whose fields are those of the pieces where they
are seen, with a bound on the inverse that depends on those of the pieces alone.

## Main definitions

* `FarFloer.Signs.IsSideSmall`: borders that are small late in an end (`IsSmallBeyond` their
  vectors, `IsSeenBefore` their equations).

## Main results

* `FarFloer.Signs.exists_hasInverse_side_lead`: the appended borders;
  `FarFloer.Signs.exists_hasInverse_side` for normal forms.
* `FarFloer.Signs.exists_isSideSmall`, `FarFloer.Signs.isSideSmall_append`,
  `FarFloer.Signs.exists_isSideSmall_opposite`: borders that are small.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripShift stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets)
open scoped ENNReal Matrix

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Beyond the time `σ t = R` the right-hand side `v` has norm at most `δ`. -/
def IsSmallBeyond (σ : ℤˣ) (R δ : ℝ) (v : ℝ × ℝ → Fin d → ℂ) : Prop :=
  ∃ (h : v ∈ triangleTargetSubmodule d) (u : TriangleE d), ‖u‖ ≤ δ ∧
    ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), R ≤ ((σ : ℤ) : ℝ) * y.2 →
      u y = (triangleSpaces d).tgt ⟨v, h⟩ y

/-- The form `q` is an evaluation at a time `σ t ≤ R`. -/
def IsSeenBefore (σ : ℤˣ) (R : ℝ) (q : (ℝ × ℝ → Fin d → ℂ) → ℝ) : Prop :=
  ∃ x ∈ triangleStrip, ∃ l : (Fin d → ℂ) →L[ℝ] ℝ, ((σ : ℤ) : ℝ) * x.2 ≤ R ∧ ∀ u, q u = l (u x)

/-- Beyond the time `σ t = R` the vectors of `b` have norm at most `δ`, and its equations are
evaluations before it. -/
def IsSideSmall (σ : ℤˣ) (R δ : ℝ) (b : StripBorder d) : Prop :=
  (∀ j, IsSmallBeyond σ R δ (b.ψ j)) ∧ ∀ i, IsSeenBefore σ R fun u => b.Q u i

variable {σ : ℤˣ} {R δ : ℝ}

/-- A later time and a larger bound. -/
theorem IsSideSmall.mono {b : StripBorder d} (h : IsSideSmall σ R δ b) {R' δ' : ℝ} (hR : R ≤ R')
    (hδ : δ ≤ δ') : IsSideSmall σ R' δ' b :=
  ⟨fun j => by
    obtain ⟨hj, u, hu, hue⟩ := h.1 j
    exact ⟨hj, u, hu.trans hδ, hue.mono fun y hy hR' => hy (hR.trans hR')⟩,
  fun i => by
    obtain ⟨x, hx, l, hl, hQ⟩ := h.2 i
    exact ⟨x, hx, l, hl.trans hR, hQ⟩⟩

/-- Appended borders are small when the two are. -/
theorem isSideSmall_append {f g : StripBorder d} (hf : IsSideSmall σ R δ f)
    (hg : IsSideSmall σ R δ g) : IsSideSmall σ R δ (f.append g) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  refine ⟨fun j => ?_, fun i => ?_⟩
  · show IsSmallBeyond σ R δ (Fin.append ψ ψ' j)
    change Fin (m + m') at j
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hf.1 j
    | right j => rw [Fin.append_right]; exact hg.1 j
  · show IsSeenBefore σ R fun u => Fin.append (Q u) (Q' u) i
    change Fin (n + n') at i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact hf.2 i
    | right i => simp only [Fin.append_right]; exact hg.2 i

/-- A border of the triangle is small late enough. -/
theorem exists_isSideSmall (σ : ℤˣ) {b : StripBorder d}
    (hψ : ∀ j, b.ψ j ∈ triangleTargets d) (hQ : ∀ i, (fun u => b.Q u i) ∈ triangleForms d)
    (hδ : 0 < δ) : ∃ R₀, ∀ R ≥ R₀, IsSideSmall σ R δ b := by
  have ht : ∀ j, ∃ r : ℝ, ∀ R ≥ r, ∃ u : TriangleE d, ‖u‖ ≤ δ ∧
      ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), R ≤ ((σ : ℤ) : ℝ) * y.2 →
        u y = (triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩ y := fun j => by
    obtain ⟨u, hu, hue⟩ := GLUA.exists_tail four_ne_top ((triangleSpaces d).tgt ⟨b.ψ j, hψ j⟩)
      (A := fun r => {t : ℝ | r ≤ ((σ : ℤ) : ℝ) * t})
      (fun r => measurableSet_le measurable_const (measurable_const.mul measurable_id))
      fun t => (eventually_gt_atTop (((σ : ℤ) : ℝ) * t)).mono fun r hr => by simpa using hr
    obtain ⟨r, hr⟩ := eventually_atTop.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const hδ)
    exact ⟨r, fun R hR => ⟨u R, hr R hR, hue R⟩⟩
  choose r hr using ht
  choose x l hx hQl using hQ
  refine ⟨(∑ j, |r j|) + ∑ i, |(x i).2|, fun R hR => ⟨fun j => ?_, fun i => ?_⟩⟩
  · obtain ⟨u, hu, hue⟩ := hr j R (by
      linarith [le_abs_self (r j), Finset.single_le_sum (f := fun j => |r j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (x i).2])
    exact ⟨hψ j, u, hu, hue⟩
  · refine ⟨x i, hx i, l i, ?_, fun u => congrFun (hQl i) u⟩
    have h : ((σ : ℤ) : ℝ) * (x i).2 ≤ |(x i).2| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_coe_units, one_mul]
    linarith [Finset.single_le_sum (f := fun i => |(x i).2|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i), Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (r j)]

/-- A border of the strip read at an end is not seen late in the opposite one. -/
theorem exists_isSideSmall_opposite {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) :
    ∃ L, ∀ (σ : ℤˣ), ∀ T ≥ L, ∀ R ≥ 0, ∀ δ ≥ 0, IsSideSmall (-σ) R δ (sideBorder σ f T) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  choose x l hx hQl using hQ
  refine ⟨1 + ∑ i, |(x i).2|, fun σ T hT R hR δ hδ => ⟨fun j => ?_, fun i => ?_⟩⟩
  · refine ⟨movedTarget_mem (hψ j) σ T, 0, by simpa using hδ, ?_⟩
    filter_upwards [triangleTargetEmb_ae_eq (p := 4) four_ne_top
      ⟨movedTarget σ T (ψ j), movedTarget_mem (hψ j) σ T⟩, Lp.coeFn_zero (Fin d → ℂ) 4
      (puncturedMeasure ({0} : Finset ℝ))] with y e₁ e₂ hy
    rw [e₂]
    refine Eq.trans ?_ e₁.symm
    simp only [Units.val_neg, Int.cast_neg, neg_mul] at hy
    simp [movedTarget, Real.smoothTransition.zero_of_nonpos
      (show ((σ : ℤ) : ℝ) * y.2 ≤ 0 by linarith)]
  · change Fin n at i
    have hs : |((σ : ℤ) : ℝ) * (x i).2| ≤ ∑ k, |(x k).2| := by
      rw [abs_mul, abs_coe_units, one_mul]
      exact Finset.single_le_sum (f := fun i => |(x i).2|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ k, |(x k).2| := Finset.sum_nonneg fun k _ => abs_nonneg _
    have e : ((σ : ℤ) : ℝ) * ((x i).2 + sideShift σ T) = ((σ : ℤ) : ℝ) * (x i).2 + 2 * T := by
      rw [mul_add, mul_sideShift]
    refine ⟨((x i).1, (x i).2 + sideShift σ T), ⟨⟨(hx i).1, mem_univ _⟩, fun h => ?_⟩, l i, ?_,
      fun u => ?_⟩
    · have h2 : (x i).2 + sideShift σ T = 0 := (Prod.ext_iff.1 (mem_singleton_iff.1 h)).2
      rw [h2, mul_zero] at e
      linarith [(abs_le.1 hs).1]
    · rw [Units.val_neg, Int.cast_neg, neg_mul, e]
      linarith [(abs_le.1 hs).1]
    · refine (congrFun (hQl i) (stripShift (-sideShift σ T) u)).trans ?_
      simp [stripShift]

/-- The appended border of two blocks has a bounded inverse. -/
theorem hasInverse_append {W E X X' Y Y' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {U0 T0 : Submodule ℝ (ℝ × ℝ → Fin d → ℂ)} {Q0 : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ)}
    {R₀ : Realisation U0 T0 Q0 W E} {rp : W →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ)}
    {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η δ M₀ : ℝ}
    (hP : P.IsPatched L L₁ L₂ c η) (g g' : StripBorder d) (hψ : ∀ j, g.ψ j ∈ T0)
    (hψ' : ∀ j, g'.ψ j ∈ T0) (hQ : ∀ i, (fun u => g.Q u i) ∈ Q0)
    (hQ' : ∀ i, (fun u => g'.Q u i) ∈ Q0) {ℓG : Fin g.n → W →L[ℝ] ℝ}
    {ℓG' : Fin g'.n → W →L[ℝ] ℝ} (hℓ : ∀ i w, ℓG i w = g.Q (rp w) i)
    (hℓ' : ∀ i w, ℓG' i w = g'.Q (rp w) i) {e : Fin g.m → Y} {ℓ : Fin g.n → X →L[ℝ] ℝ}
    {e' : Fin g'.m → Y'} {ℓ' : Fin g'.n → X' →L[ℝ] ℝ}
    (hb : P.IsBlock e ℓ (fun j => R₀.tgt ⟨g.ψ j, hψ j⟩) ℓG δ)
    (hb' : P.swap.IsBlock e' ℓ' (fun j => R₀.tgt ⟨g'.ψ j, hψ' j⟩) ℓG' δ)
    (a : (X × (Fin g.m → ℝ)) ≃L[ℝ] Y × (Fin g.n → ℝ))
    (a' : (X' × (Fin g'.m → ℝ)) ≃L[ℝ] Y' × (Fin g'.n → ℝ))
    (ha : ∀ x, a x = bordered L₁ e ℓ g.M x) (ha' : ∀ x, a' x = bordered L₂ e' ℓ' g'.M x)
    (haM : ‖(a.symm : Y × (Fin g.n → ℝ) →L[ℝ] X × (Fin g.m → ℝ))‖ ≤ M₀)
    (haM' : ‖(a'.symm : Y' × (Fin g'.n → ℝ) →L[ℝ] X' × (Fin g'.m → ℝ))‖ ≤ M₀)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : 2 * c * M₀ * (η + (g.m + g'.m) * δ) ≤ 1 / 2) :
    HasInverse rp R₀ L (g.append g') (4 * c * c * M₀) := by
  obtain ⟨m, n, ψ, Q, M⟩ := g
  obtain ⟨m', n', ψ', Q', M'⟩ := g'
  set G : StripBorder d := Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', ψ', Q', M'⟩ with hG
  obtain ⟨A, hA, hAn⟩ := Patching.exists_inverse (MG := G.M) hP hb hb' (fun q q' => by
    obtain ⟨_, _, h⟩ := append_mulVec (⟨m, n, ψ, Q, M⟩ : StripBorder d) ⟨m', n', ψ', Q', M'⟩ q q'
    exact h) a a' ha ha' haM haM' hη hδ hsmall
  have hψG : ∀ j : Fin (m + m'), Fin.append ψ ψ' j ∈ T0 := fun j => by
    induction j using Fin.addCases with
    | left j => simpa [Border.ψ] using hψ j
    | right j => simpa [Border.ψ] using hψ' j
  refine ⟨fun i => ?_, hψG, Fin.append ℓG ℓG', fun i w => ?_, A, fun x => ?_, hAn⟩
  · show (fun u => Fin.append (Q u) (Q' u) i) ∈ Q0
    induction i using Fin.addCases with
    | left i => simpa [Border.Q] using hQ i
    | right i => simpa [Border.Q] using hQ' i
  · show Fin.append ℓG ℓG' i w = Fin.append (Q (rp w)) (Q' (rp w)) i
    induction i using Fin.addCases with
    | left i => simpa [Border.Q] using hℓ i w
    | right i => simpa [Border.Q] using hℓ' i w
  · refine (hA x).trans ?_
    refine congrArg (fun e => bordered L e (Fin.append ℓG ℓG') G.M x) (funext fun j => ?_)
    show _ = R₀.tgt ⟨Fin.append ψ ψ' j, _⟩
    induction j using Fin.addCases with
    | left j => simp; rfl
    | right j => simp; rfl

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Framings at an outer end.**  The bound `C` depends on those of the pieces, on the bound `b`
of the lead fields and on the number `m` of vectors alone; the strip is at the time `2 σ U`, and
the window of scale `T` may end late before it. -/
theorem exists_hasInverse_side_lead {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) (m : ℕ) (M₀ : ℝ) {b : ℝ} (hb₀ : 0 ≤ b) :
    ∃ C δ L : ℝ, 0 < δ ∧ ∀ (σ : ℤˣ) (U T : ℝ), L ≤ T → T ≤ U →
      ∀ (A A₁ A₂ B S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (LB LS : TriangleW d →L[ℝ] TriangleE d) (LS' : StripW d →L[ℝ] StripE d),
      IsLeadMap A B LB → IsLeadMap A₁ S LS → IsLeadMap A₂ S' LS' →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ b * ‖v‖ ∧ ‖A₁ x v‖ ≤ b * ‖v‖ ∧ ‖A₂ x v‖ ≤ b * ‖v‖) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → A x = A₁ x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        A x = A₂ (moveTime (sideShift σ U) x)) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → B x = S x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        B x = S' (moveTime (sideShift σ U) x)) →
      ∀ g : StripBorder d, g.m = m →
        HasInverse (W := TriangleW d) rep (triangleSpaces d) LS g M₀ →
        IsSideSmall σ (2 * U - 7 * T / 4) δ g →
        HasInverse (W := StripW d) rep (stripSpaces d) LS' f M₀ →
          HasInverse (W := TriangleW d) rep (triangleSpaces d) LB
            (g.append (sideBorder σ f U)) C ∧
          HasInverse (W := TriangleW d) rep (triangleSpaces d) LB
            ((sideBorder σ f U).append g) C := by
  obtain ⟨m', n', ψ, Q, M⟩ := f
  choose x l hx hQl using hQ
  obtain ⟨c, K, hc, hK, hpatch⟩ := exists_isPatched_latePatching d 4 hb₀
  set M₁ := max M₀ 0
  set θ : ℝ := 1 / (4 * (c * M₁ + 1) * ((m : ℝ) + m' + 1)) with hθ
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hθ0 : 0 < θ := by positivity
  obtain ⟨ℓ, L₀, hℓ, hblk⟩ := exists_isBorderBlock_side (p := 4) two_lt_four four_ne_top hψ hx
    (fun i u => congrFun (hQl i) u) hθ0
  refine ⟨4 * c * c * M₁, θ / 40, max (max 4 L₀) (K / θ), by positivity,
    fun σ U T hTL hU A A₁ A₂ B S S' LB LS LS' hB hS hS' hA g₁ g₂ h₁ h₂ g hgm hg hsmall hf => ?_⟩
  have hT : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hTL
  obtain ⟨ℓG', hℓG', hb'⟩ :=
    hblk σ U T (((le_max_right _ _).trans (le_max_left _ _)).trans hTL) hU hT
  have hη : K / T ≤ θ := by
    rw [div_le_iff₀ (by linarith)]
    have := ((le_max_right _ _).trans hTL : K / θ ≤ T)
    rw [div_le_iff₀ hθ0] at this
    linarith
  have hP := hpatch σ U T hU hT A A₁ A₂ B S S' _ _ _ hB hS hS' hA g₁ g₂ h₁ h₂
  obtain ⟨mg, ng, ψg, Qg, Mg⟩ := g
  obtain rfl : mg = m := hgm
  obtain ⟨hQg, hψg, ℓg, hℓg, a, ha, haM⟩ := hg
  obtain ⟨-, hψf, ℓf, hℓf, a', ha', haM'⟩ := hf
  obtain rfl : ℓf = ℓ := funext fun i => ContinuousLinearMap.ext fun w => by rw [hℓf, hℓ]
  obtain ⟨hu, hxs⟩ := hsmall
  choose hu₀ u hu₁ hue using hu
  choose z hz lz hzR hzQ using hxs
  have hb := isBorderBlock_triangle (σ := σ) (p := 4) two_lt_four four_ne_top hU hT (ψ := ψg) hψg
    (x := z) hz (fun i => lt_of_le_of_lt (hzR i) (by linarith)) (l := lz) (Q := Qg)
    (fun i v => hzQ i v) (R := 2 * U - 7 * T / 4) (δ := θ / 40) (by linarith)
    fun j => ⟨u j, hu₁ j, hue j⟩
  rw [show 40 * (θ / 40) = θ by ring] at hb
  have hℓG : ∀ i, (lz i).comp (triangleEval two_lt_four four_ne_top (z i)) = ℓg i := fun i =>
    ContinuousLinearMap.ext fun w => by
      rw [hℓg, ContinuousLinearMap.comp_apply, triangleEval_apply]
      exact (hzQ i (rep w)).symm
  simp only [hℓG] at hb
  set G' : StripBorder d := ⟨m', n', fun j => movedTarget σ U (ψ j),
    fun u => Q (stripShift (-sideShift σ U) u), M⟩
  have hside : sideBorder σ (⟨m', n', ψ, Q, M⟩ : StripBorder d) U = G' := rfl
  have hsm : 2 * c * M₁ * (K / T + ((mg : ℝ) + m') * θ) ≤ 1 / 2 := by
    have hM₁ : 0 ≤ M₁ := le_max_right _ _
    calc 2 * c * M₁ * (K / T + ((mg : ℝ) + m') * θ)
        ≤ 2 * (c * M₁ + 1) * (((mg : ℝ) + m' + 1) * θ) := by
          refine mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
      _ = 1 / 2 := by rw [hθ]; field_simp; ring
  have hM : ∀ {C : ℝ}, C ≤ M₀ → C ≤ M₁ := fun h => h.trans (le_max_left _ _)
  rw [hside]
  refine ⟨hasInverse_append hP ⟨mg, ng, ψg, Qg, Mg⟩ G' hb.mem_whole hb'.mem_whole hb.mem_forms
    hb'.mem_forms hℓg hℓG' hb.block hb'.block a a' ha ha' (hM haM) (hM haM') (by positivity)
    hθ0.le hsm, ?_⟩
  refine hasInverse_append hP.swap G' ⟨mg, ng, ψg, Qg, Mg⟩ hb'.mem_whole hb.mem_whole
    hb'.mem_forms hb.mem_forms hℓG' hℓg hb'.block hb.block a' a ha' ha (hM haM') (hM haM)
    (by positivity) hθ0.le ?_
  rwa [add_comm (m' : ℝ) mg]


-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- The same for normal forms. -/
theorem exists_hasInverse_side {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) (m : ℕ) (M₀ : ℝ) :
    ∃ C δ L : ℝ, 0 < δ ∧ ∀ (σ : ℤˣ) (T : ℝ), L ≤ T →
      ∀ (B S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      IsModelMap B (triangleModelMap d B) → IsModelMap S (triangleModelMap d S) →
      IsModelMap S' (spacedStripMap (p := 4) S') →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → B x = S x) →
      (∀ x ∈ interior strip, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        B x = S' (moveTime (sideShift σ T) x)) →
      ∀ g : StripBorder d, g.m = m →
        HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d S) g M₀ →
        IsSideSmall σ (T / 4) δ g →
        HasInverse (W := StripW d) rep (stripSpaces d) (spacedStripMap S') f M₀ →
          HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d B)
            (g.append (sideBorder σ f T)) C ∧
          HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d B)
            ((sideBorder σ f T).append g) C := by
  obtain ⟨C, δ, L, hδ, h⟩ := exists_hasInverse_side_lead hψ hQ m M₀ zero_le_one
  exact ⟨C, δ, L, hδ, fun σ T hT B S S' hB hS hS' h₁ h₂ g hm hg hsmall hf =>
    h σ T T hT le_rfl _ _ _ B S S' _ _ _ hB hS hS'
    (fun _ _ v => ⟨(norm_mulI v).trans_le (one_mul _).ge, (norm_mulI v).trans_le (one_mul _).ge,
      (norm_mulI v).trans_le (one_mul _).ge⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x hx h => h₁ x hx (by linarith)) (fun x hx h => h₂ x hx (by linarith)) g hm hg
    (hsmall.mono (by linarith) le_rfl) hf⟩

end FarFloer.Signs
