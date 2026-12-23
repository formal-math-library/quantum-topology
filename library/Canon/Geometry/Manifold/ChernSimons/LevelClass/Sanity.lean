/-
Tests for the characteristic class and the levels of Chern–Simons theory.
-/
import Canon.Geometry.Manifold.ChernSimons.LevelClass
import Canon.Lemmas.ChernSimons.CircleLevel.TorusPeriod
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.LevelTorsion
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Tests for the characteristic class and the levels

On Milnor's classifying space of the circle the square of the first Chern class is a level; its
real image is the characteristic class at `k = 1` of the form with value `2` on the derivative of
the exponential, and at no other `k`. The form of a level is determined by its class, the zero form
is the form of no level, and no torsion class is a level.
-/

noncomputable section

namespace UniversalPrincipalBundle.LevelClassSanity

open Manifold CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold ContDiff Real

/-- The real image of an integral cocycle. -/
def realCocycle {B : Type} [TopologicalSpace B] (α : singularCocyclesB ℤ B ℤ 4) :
    singularCocyclesB ℝ B ℝ 4 :=
  ⟨fun σ => (α.1 σ : ℝ), by
    have h : singularCoboundary ℤ B ℤ 4 α.1 = 0 := α.2
    refine LinearMap.mem_ker.2 (funext fun σ => ?_)
    have h' := congrArg (fun n : ℤ => (n : ℝ)) (congrFun h σ)
    simpa [singularCoboundary] using h'⟩

/-- The value of a real coboundary on a smooth cycle is zero. -/
theorem sum_coboundary_eq_zero {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X] (γ : C(X, B))
    (β : singularCochain B ℝ 3) {z : SmoothSimplex I X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    (z.sum fun σ m =>
      (m : ℝ) * singularCochainMap ℝ ℝ 4 γ (singularCoboundary ℝ B ℝ 3 β) σ.toSingular) = 0 := by
  rw [singularCochainMap_singularCoboundary]
  generalize singularCochainMap ℝ ℝ 3 γ β = b
  have h : (z.sum fun σ m => (m : ℝ) * singularCoboundary ℝ X ℝ 3 b σ.toSingular) =
      Finsupp.linearCombination ℤ b (toSingularChain 3 (chainBoundary 3 z)) := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), hc, hd, map_add, map_add,
        map_add]
    | single σ n =>
      rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one σ n, map_smul,
        chainBoundary_single, map_smul, map_smul, map_sum, map_sum]
      simp [singularCoboundary, Finset.mul_sum, toSingularChain_single,
        SmoothSimplex.δ_toSingular]
  rw [h, hz, map_zero, map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The Chern–Weil four-form is linear in the invariant form. -/
theorem chernWeilForm_smul {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (J : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold J ∞ X] (c : ℝ) (Tr : LieGroup.InvariantQuadraticForm I G)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 4 → TangentSpace J x) :
    LieGroup.invariantForms.chernWeilForm I J (c • Tr) Θ x v =
      c * LieGroup.invariantForms.chernWeilForm I J Tr Θ x v := by
  rw [LieGroup.chernWeilForm_apply_four, LieGroup.chernWeilForm_apply_four]
  show 2 * (c * _ - c * _ + c * _) = _
  ring

/-- The form of an integral class is, up to the normalisation `k / 8π²`, the form of which its
real image is the characteristic class. -/
theorem isDegreeFourClass_of_isFormOfLevel {α : singularCocyclesB ℤ BG ℤ 4}
    {Tr : LieGroup.InvariantQuadraticForm I G} {k : ℝ}
    (h : ChernSimons.IsFormOfLevel I G ξ (Submodule.Quotient.mk α)
      ((k / (8 * π ^ 2)) • Tr)) :
    IsDegreeFourClass I G ξ Tr k (Submodule.Quotient.mk (realCocycle α)) := by
  refine ⟨h.1, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ z hz α' hα'
  have hΩ' : Manifold.pullback IP (𝓡 4) P.proj
      ((k / (8 * π ^ 2)) • Ω : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ) =
      LieGroup.invariantForms.chernWeilForm I IP ((k / (8 * π ^ 2)) • Tr) Θ := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [chernWeilForm_smul, ← hΩ]
    rfl
  have h1 := h.2 X o IP P hP Θ hΘ _ hΩ' γ hγ z hz α rfl
  obtain ⟨β, hβ⟩ : α'.1 - (realCocycle α).1 ∈ singularCoboundariesB ℝ BG ℝ 4 :=
    (Submodule.Quotient.eq
      ((singularCoboundariesB ℝ BG ℝ 4).submoduleOf (singularCocyclesB ℝ BG ℝ 4))).1 hα'
  have hα'' : α'.1 = (realCocycle α).1 + singularCoboundary ℝ BG ℝ 3 β := by
    rw [hβ, add_sub_cancel]
  rw [h1, hα'', map_add]
  simp only [Pi.add_apply, mul_add]
  rw [Finsupp.sum_add,
    sum_coboundary_eq_zero γ β (CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz), add_zero,
    Finsupp.sum, Int.cast_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  push_cast
  rfl

/-- Conversely: a real image which is the characteristic class gives the form of the class. -/
theorem isFormOfLevel_of_isDegreeFourClass {α : singularCocyclesB ℤ BG ℤ 4}
    {Tr : LieGroup.InvariantQuadraticForm I G} {k : ℝ} (hk : k ≠ 0)
    (h : IsDegreeFourClass I G ξ Tr k (Submodule.Quotient.mk (realCocycle α))) :
    ChernSimons.IsFormOfLevel I G ξ (Submodule.Quotient.mk α) ((k / (8 * π ^ 2)) • Tr) := by
  refine ⟨h.1, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ z hz α' hα'
  have hc : k / (8 * π ^ 2) ≠ 0 := div_ne_zero hk (by positivity)
  have hΩ' : Manifold.pullback IP (𝓡 4) P.proj
      ((k / (8 * π ^ 2))⁻¹ • Ω : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ) =
      LieGroup.invariantForms.chernWeilForm I IP Tr Θ := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    have e : Manifold.pullback IP (𝓡 4) P.proj Ω p v = _ :=
      DFunLike.congr_fun (congrFun hΩ p) v
    rw [chernWeilForm_smul] at e
    show (k / (8 * π ^ 2))⁻¹ * _ = _
    exact (congrArg ((k / (8 * π ^ 2))⁻¹ * ·) e).trans (inv_mul_cancel_left₀ hc _)
  have hq : (Submodule.Quotient.mk (realCocycle α') : singularCohomologyB ℝ BG ℝ 4) =
      Submodule.Quotient.mk (realCocycle α) := by
    obtain ⟨β, hβ⟩ : α'.1 - α.1 ∈ singularCoboundariesB ℤ BG ℤ 4 :=
      (Submodule.Quotient.eq
        ((singularCoboundariesB ℤ BG ℤ 4).submoduleOf (singularCocyclesB ℤ BG ℤ 4))).1 hα'
    refine (Submodule.Quotient.eq
      ((singularCoboundariesB ℝ BG ℝ 4).submoduleOf (singularCocyclesB ℝ BG ℝ 4))).2
      ⟨fun σ => (β σ : ℝ), funext fun σ => ?_⟩
    have e := congrArg (fun n : ℤ => (n : ℝ)) (congrFun hβ σ)
    simpa [singularCoboundary, realCocycle] using e
  have h1 := h.2 X o IP P hP Θ hΘ _ hΩ' γ hγ z hz (realCocycle α') hq
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul] at h1
  rw [h1, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  push_cast
  rfl

/-- The form of a level is determined by its class. -/
theorem form_eq_of_cls_eq [T2Space G] {L L' : ChernSimonsLevel I G ξ} (h : L.cls = L'.cls) :
    L.form = L'.form :=
  ChernSimonsLevel.form_eq h

section Circle

open CircleLevel

/-- The trace form of the circle whose `1 / 8π²` multiple is the form of `c₁²`: its value on the
derivative of the exponential is `2`. -/
def circleTrace : LieGroup.InvariantQuadraticForm (𝓡 1) Circle := (8 * π ^ 2) • levelForm

/-- The value of the trace form. -/
theorem circleTrace_expVector : circleTrace.1 ![expVector, expVector] = 2 := by
  show 8 * π ^ 2 * levelForm.1 ![expVector, expVector] = 2
  rw [levelForm_apply, levelCoord_expVector]
  field_simp
  norm_num

/-- The real class `c₁²` on Milnor's classifying space of the circle. -/
def chernSquare : singularCohomologyB ℝ (MilnorJoin.Base Circle) ℝ 4 :=
  Submodule.Quotient.mk (realCocycle (windingSquare MilnorJoin.isPrincipalBundle_proj))

/-- Example: `c₁²` is the characteristic class at `k = 1` of the trace form with value `2` on the
derivative of the exponential. -/
theorem isDegreeFourClass_circle :
    IsDegreeFourClass (𝓡 1) Circle (MilnorJoin.proj Circle) circleTrace 1 chernSquare := by
  refine isDegreeFourClass_of_isFormOfLevel ?_
  rw [circleTrace, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul]
  exact isFormOfLevel_windingSquare

/-- The same for any real cocycle with the integral values of the winding square. -/
theorem isDegreeFourClass_windingSquare
    (α : singularCocyclesB ℝ (MilnorJoin.Base Circle) ℝ 4)
    (hα : ∀ σ, α.1 σ = ((windingSquare MilnorJoin.isPrincipalBundle_proj).1 σ : ℝ)) :
    IsDegreeFourClass (𝓡 1) Circle (MilnorJoin.proj Circle) ((8 * π ^ 2) • levelForm) 1
      (Submodule.Quotient.mk α) := by
  have h : α = realCocycle (windingSquare MilnorJoin.isPrincipalBundle_proj) :=
    Subtype.ext (funext hα)
  rw [h]
  exact isDegreeFourClass_circle

/-- Non-example: at no other non-zero level is `c₁²` the class of that trace form. -/
theorem not_isDegreeFourClass_circle {k : ℝ} (hk : k ≠ 0) (hk1 : k ≠ 1) :
    ¬ IsDegreeFourClass (𝓡 1) Circle (MilnorJoin.proj Circle) circleTrace k chernSquare := fun h => by
  have h1 := isFormOfLevel_of_isDegreeFourClass hk h
  rw [circleTrace, smul_smul, div_mul_cancel₀ _ (by positivity)] at h1
  exact not_isFormOfLevel_windingSquare_smul hk1 h1

/-- Example: `c₁²` is a level of the circle. -/
def circleLevel : ChernSimonsLevel (𝓡 1) Circle (MilnorJoin.proj Circle) where
  cls := Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)
  form := levelForm
  isFormOfLevel := isFormOfLevel_windingSquare
  nondegenerate x hx := by
    have h := hx x
    rw [LieGroup.InvariantQuadraticForm.tr, levelForm_apply] at h
    have h0 : levelCoord x = 0 := by
      simpa [Real.pi_ne_zero] using h
    rw [eq_levelCoord_smul x, h0, zero_smul]

/-- Non-example: no level of the circle has the form `0`. -/
theorem form_ne_zero (L : ChernSimonsLevel (𝓡 1) Circle (MilnorJoin.proj Circle)) : L.form ≠ 0 := by
  intro h
  have h1 : levelCoord expVector = 0 := by
    rw [L.nondegenerate expVector fun y => by rw [h]; rfl]
    exact map_zero _
  rw [levelCoord_expVector] at h1
  exact one_ne_zero h1

/-- Non-example: neither the zero class nor any torsion class is a level of the circle. -/
theorem zsmul_cls_ne_zero (L : ChernSimonsLevel (𝓡 1) Circle (MilnorJoin.proj Circle)) {n : ℤ}
    (hn : n ≠ 0) : n • L.cls ≠ 0 := by
  have : Nontrivial (GroupLieAlgebra (𝓡 1) Circle) := ⟨expVector, 0, fun h => one_ne_zero <| by
    rw [← levelCoord_expVector, h, map_zero]⟩
  exact L.zsmul_cls_ne_zero hn

end Circle

end UniversalPrincipalBundle.LevelClassSanity

end
