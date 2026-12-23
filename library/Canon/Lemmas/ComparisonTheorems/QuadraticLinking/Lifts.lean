/-
Lifts of coboundaries and Poincaré duals of the images of a class.
-/
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.FurtherNotions.ConnectingLift
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Lifts and duals of the images of a class

A map of the coefficients `ℂ/aℤ → ℂ/bℤ` induced by the multiplication by a number multiplies the
complex lifts of the coboundary of a class by this number.  The Poincaré dual of a multiple of a
class is the multiple of the dual.

## Main results

* `FurtherNotions.IsConnectingLift.map`
* `CGP.IsQuadraticLinkingValue.IsPoincareDual.zsmul`
* `CGP.IsQuadraticLinkingValue.IsPoincareDual.neg_orientation`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

/-- The lifts for the image `u'` of a class under the map `ℂ/aℤ → ℂ/bℤ` that multiplies by `k` are
the multiples by `k`. -/
theorem FurtherNotions.IsConnectingLift.map {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {j : C(M, W)} {a b k : ℂ}
    {f : ℂ ⧸ AddSubgroup.zmultiples a →+ ℂ ⧸ AddSubgroup.zmultiples b}
    (hf : ∀ t : ℂ, f t = ((k * t : ℂ) : ℂ ⧸ AddSubgroup.zmultiples b))
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {u' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples b) 1}
    (hu : ∀ (x : M) (γ : Path x x),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples b) γ u' =
        f (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples a) γ u))
    {y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (h : IsConnectingLift j u y) :
    IsConnectingLift j u' (k • y) := by
  obtain ⟨g, v, hg, rfl, hy⟩ := h
  have hcob : ∀ {X : Type} [TopologicalSpace X]
      (φ : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples a) 1),
      singularCoboundary ℤ X _ 1 (fun s => f (φ s)) = fun s => f (singularCoboundary ℤ X _ 1 φ s) :=
    fun φ => singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ f φ
  refine ⟨fun s => f (g s), ⟨fun s => f (v.1 s), mem_singularCocycles_iff.2 ?_⟩,
    funext fun s => congrArg f (congrFun hg s), ?_, fun s => ?_⟩
  · rw [hcob, mem_singularCocycles_iff.1 v.2]
    exact funext fun _ => map_zero f
  · exact sub_eq_zero.1 (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M _ _ fun y γ =>
      (map_sub _ _ u').trans (sub_eq_zero.2 (hu y γ).symm))
  · rw [hcob]
    exact (congrArg f (hy s)).trans (hf _)

universe u

/-- The dual of a multiple is the multiple of the dual. -/
theorem CGP.IsQuadraticLinkingValue.IsPoincareDual.zsmul {M : Type u} [TopologicalSpace M]
    {A : Type} [AddCommGroup A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I 1 M] {o : Manifold.Orientation I M} {u : singularCohomologyB ℤ M A 1}
    {y : SecondHomology M A} (h : IsPoincareDual o u y) (k : ℤ) :
    IsPoincareDual o (k • u) (k • y) := by
  obtain ⟨μ, a, z, hμ, rfl, hz, rfl⟩ := h
  let e := (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) 2).toAddEquiv
  refine ⟨μ, k • a, k • z, hμ, rfl, ?_, map_zsmul _ k z⟩
  refine (congrArg e (map_zsmul _ k z)).trans ((map_zsmul e k _).trans ?_)
  refine (congrArg (k • ·) hz).trans ?_
  refine Eq.trans ?_ (capChainWith_comp (k • AddMonoidHom.id A) a.1 μ).symm
  ext s
  simp

/-- The dual of a class for the opposite orientation is the dual of its opposite. -/
theorem CGP.IsQuadraticLinkingValue.IsPoincareDual.neg_orientation {M : Type} [TopologicalSpace M]
    {A : Type} [AddCommGroup A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I 1 M] {o : Manifold.Orientation I M} {u : singularCohomologyB ℤ M A 1}
    {y : SecondHomology M A} (h : IsPoincareDual o u y) : IsPoincareDual (-o) (-u) y := by
  obtain ⟨μ, a, z, hμ, rfl, hz, rfl⟩ := h
  refine ⟨-μ, -a, z, hμ.neg_orientation, rfl, hz.trans ?_, rfl⟩
  rw [capChainWith, capChainWith, Finsupp.sum_neg_index fun _ => by simp; rfl]
  exact Finsupp.sum_congr fun s _ => by simp
