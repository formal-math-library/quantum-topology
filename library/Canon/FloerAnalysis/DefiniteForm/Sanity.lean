/-
Tests of negative definite four-manifolds.
-/
import Canon.FloerAnalysis.DefiniteForm
import Canon.Lemmas.FurtherTheory.DefiniteForm.Cylinder
import Canon.Lemmas.FurtherTheory.DefiniteForm.DiscBundle
import Canon.Lemmas.FurtherTheory.DefiniteForm.HomologyForm
import Canon.Lemmas.FurtherTheory.DefiniteForm.RelativeClasses
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.NegativeDefiniteFilling.RelativeRestriction
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Tests of negative definite four-manifolds

## Properties

* `exists_form`: the cup product of relative classes is a symmetric nondegenerate bilinear form of
  their images, and the manifold is negative definite exactly when this form is.
* `iff_forall_nonpos`: the condition `b₂⁺ = 0`.
* `iff_integral`, `iff_homology`: the form read on integral classes and on `H₂(X; ℤ)`.
* `iff_of_isBoundary`: the form read on all classes when the boundary is a rational homology sphere.
* `iff_of_noncompactSpace`: what the condition says on a manifold that is not compact.

## Examples

* `ball`: the four-ball is negative definite.
* `cylinder`, `not_isNegativeDefinite_cylinder`: so is the cylinder over `S² × S¹`, although its form
  on relative classes is degenerate.
* `discBundle`, `exists_discBundle`: the disc bundle of the tangent bundle of the sphere has a
  negative definite form that is not zero, and with the opposite orientation it is not negative
  definite.
-/

noncomputable section

namespace FurtherTheory.DefiniteFormSanity

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis Manifold3

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

section Form

variable [T2Space X] [CompactSpace X]

/-- **The intersection form.**  The cup product of relative classes is a symmetric nondegenerate
bilinear form of their images, and `X` is negative definite exactly when this form is. -/
theorem exists_form (oX : Manifold.Orientation (𝓡∂ 4) X) :
    ∃ (V : Submodule ℚ (relativeCohomology ℚ X ℚ (∅ : Set X) 2)) (Q : LinearMap.BilinForm ℚ V),
      (V : Set _) = range (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) ∧
      (∀ z, Manifold.IsFundamentalCycle oX z →
        ∀ (φ ψ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) x y,
          relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk φ) = x.1 →
          relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk ψ) = y.1 →
            Q x y = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z) ∧
        Q.IsSymm ∧ Q.Nondegenerate ∧ (HasNegativeDefiniteForm oX ↔ ∀ x, x ≠ 0 → Q x x < 0) := by
  obtain ⟨Q, hsymm, hnd, hQ⟩ := exists_bilinForm oX
  refine ⟨_, Q, rfl, fun z hz φ ψ x y hx hy => ?_, hsymm, hnd, fun h x hx => ?_,
    fun h c hc h0 => ?_⟩
  · rw [← show imageClass _ φ = x from Subtype.ext hx,
      ← show imageClass _ ψ = y from Subtype.ext hy]
    exact hQ z hz φ ψ
  · obtain ⟨q, hq, hs⟩ := h x.1 x.2 fun h0 => hx (Subtype.ext h0)
    exact ((isCupSquare_iff_of_bilinForm hQ x).1 hs).trans_lt hq
  · exact ⟨_, h ⟨c, hc⟩ fun h1 => h0 (congrArg Subtype.val h1),
      (isCupSquare_iff_of_bilinForm hQ ⟨c, hc⟩).2 rfl⟩

/-- **The condition `b₂⁺ = 0`.**  The manifold is negative definite exactly when no class has a
positive square. -/
theorem iff_forall_nonpos :
    HasNegativeDefiniteForm oX ↔ ∀ c q, IsCupSquare oX c q → q ≤ 0 := by
  refine ⟨fun h c q hs => ?_, fun h c => exists_isCupSquare_neg_of_forall_nonpos h⟩
  by_cases h0 : c = 0
  · exact (eq_zero_of_isCupSquare_zero (h0 ▸ hs)).le
  · obtain ⟨q', hq', hs'⟩ := h c (mem_range_of_isCupSquare hs) h0
    exact eq_of_isCupSquare hs hs' ▸ hq'.le

/-- **Integral classes.**  The manifold is negative definite exactly when every integral class
relative to the boundary whose image in `H²(X; ℤ)` is not torsion has a negative square. -/
theorem iff_integral :
    HasNegativeDefiniteForm oX ↔ ∀ α : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2,
      relativeToAbsolute ℤ X ℤ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk α) ∉
          Submodule.torsion ℤ _ →
        ∀ z, Manifold.IsFundamentalCycle oX z →
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) z < 0 :=
  hasNegativeDefiniteForm_iff_integral

/-- **The form on homology.**  The manifold is negative definite exactly when its intersection form
on `H₂(X; ℤ)` is negative outside the radical. -/
theorem iff_homology
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q) :
    HasNegativeDefiniteForm oX ↔ ∀ x, (∃ y, Q x y ≠ 0) → Q x x < 0 :=
  hasNegativeDefiniteForm_iff_homology hQ

/-- **Boundary a rational homology sphere.**  Then `V` is all of `H²(X; ℚ)`, and the form can as
well be read on the relative classes. -/
theorem iff_of_isBoundary {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : IsRationalHomologySphere (𝓡 3) Y) {j : Y → X}
    (hj : o.IsBoundary j oX) :
    (HasNegativeDefiniteForm oX ↔ ∀ c ≠ 0, ∃ q < 0, IsCupSquare oX c q) ∧
      (HasNegativeDefiniteForm oX ↔ IsNegativeDefinite oX) := by
  have h := (bijective_relativeToAbsolute_iff ℚ ℚ _ 2).2
    (isRelativeRestrictionBijective_boundary hY hj)
  exact ⟨forall_congr' fun c => forall_prop_of_true (h.2 c),
    (isNegativeDefinite_iff.trans (and_iff_left h.1)).symm⟩

end Form

/-- A manifold whose relative classes vanish on it is negative definite: there is nothing to
test. -/
theorem of_map_eq_zero
    (h : ∀ a, relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 a = 0) :
    HasNegativeDefiniteForm oX := by
  rintro _ ⟨a, rfl⟩ hc
  exact absurd (h a) hc

/-- **Not compact.**  On a manifold without fundamental class the condition says `V = 0`. -/
theorem iff_of_noncompactSpace [T2Space X] [NoncompactSpace X] :
    HasNegativeDefiniteForm oX ↔
      ∀ a, relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 a = 0 := by
  refine ⟨fun h a => by_contra fun h0 => ?_, of_map_eq_zero⟩
  obtain ⟨-, -, z, -, hz, -⟩ := h _ ⟨a, rfl⟩ h0
  have hz' : Manifold.IsFundamentalCycle oX z := hz
  have hK : IsCompact (⋃ σ ∈ z.support, range (SingularSimplex.toMap σ)) :=
    z.support.isCompact_biUnion fun σ _ =>
      isCompact_range (SingularSimplex.toMap σ).continuous
  refine not_compactSpace_iff.2 ‹NoncompactSpace X›
    ⟨hK.of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  refine closure_minimal (fun q hq => ?_) hK.isClosed ((𝓡∂ 4).dense_interior (M := X) p)
  by_contra hn
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero hz'.1 hq (hz'.2.2 q hq) one_ne_zero
    (HomologousRel.of_mem ?_)
  rw [one_zsmul]
  refine (mem_singularChainsIn_iff z).2 fun σ hσ t ht => hn ?_
  exact mem_biUnion hσ ⟨t, ht⟩

/-- The four-ball is negative definite: it has no classes of degree two. -/
theorem ball : HasNegativeDefiniteForm (Manifold.ClosedBall.orientation 4) := by
  have : ContractibleSpace (Manifold.ClosedBall 4) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : Subsingleton (singularCohomologyB ℚ (Manifold.ClosedBall 4) ℚ 2) :=
    subsingleton_singularCohomology_of_contractibleSpace ℚ _ ℚ two_ne_zero
  exact of_map_eq_zero fun a => relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2
    (Subsingleton.elim _ _)

/-- **Only the image counts.**  The cylinder over `S² × S¹` is negative definite with `V = 0`. -/
theorem cylinder : HasNegativeDefiniteForm
    (BordismB.cylinder BordismB.SphereCircle.manifold).orientation :=
  of_map_eq_zero (Cylinder.map_id_eq_zero _ 2)

/-- On relative classes the form of this cylinder is degenerate, so the form on `V` is not the
form on `H²(X, ∂X; ℚ)`. -/
theorem not_isNegativeDefinite_cylinder : ¬ IsNegativeDefinite
    (BordismB.cylinder BordismB.SphereCircle.manifold).orientation := fun h => by
  obtain ⟨a, ha⟩ := Cylinder.exists_relative_ne_zero
  exact ha ((isNegativeDefinite_iff.1 h).2
    ((Cylinder.map_id_eq_zero _ 2 a).trans (map_zero _).symm))

/-- **The sign of the form.**  The disc bundle of the tangent bundle of the sphere, inside the
quadric, is negative definite in the complex orientation, and with the opposite one it is not. -/
theorem discBundle
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
    (j : W.carrier → Quadric.Space) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j)
    (hr : range j = {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64) :
    HasNegativeDefiniteForm W.orientation ∧ ¬ HasNegativeDefiniteForm (-W.orientation) := by
  refine ⟨fun c => DiscBundle.exists_isCupSquare_neg W j hj hinj hr ho hint, fun h => ?_⟩
  obtain ⟨a, ha⟩ := DiscBundle.exists_ne_zero W j hj hinj hr ho hint
  obtain ⟨q, hq, hs⟩ := h _ ⟨a, rfl⟩ ha
  obtain ⟨q', hq', hs'⟩ := DiscBundle.exists_isCupSquare_neg W j hj hinj hr ho hint ⟨a, rfl⟩ ha
  linarith [eq_of_isCupSquare (isCupSquare_neg_orientation_iff.1 hs) hs']

/-- **A form that is not zero.**  This disc bundle exists, and its image `V` is not zero. -/
theorem exists_discBundle :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation },
      HasNegativeDefiniteForm W.orientation ∧
        (∃ a, relativeToAbsolute ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 a ≠ 0) ∧
        ¬ HasNegativeDefiniteForm (-W.orientation) := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  have h := discBundle W j hj hinj hr ho hint
  exact ⟨W, h.1, DiscBundle.exists_ne_zero W j hj hinj hr ho hint, h.2⟩

end FurtherTheory.DefiniteFormSanity

end
