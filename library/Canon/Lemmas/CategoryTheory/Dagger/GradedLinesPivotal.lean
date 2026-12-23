import Canon.CategoryTheory.Dagger.Pivotal
import Canon.Lemmas.CategoryTheory.BraidedGradedLines

/-!
# Graded lines as a dagger pivotal category

The lines over `ℂ` graded by an additive commutative group `G` form a rigid monoidal category
(`CategoryTheory.RibbonBalancedSanity.Ln`): one line in each degree, a morphism between lines of
the same degree is a complex number, and the cups and caps have scalar `1`. Here the category
gets its dagger, the complex conjugate of the scalar, and its pivotal structure of scalar `1`,
and is shown to be dagger pivotal. It is the full subcategory of the finite-dimensional graded
Hilbert spaces on the one-dimensional ones, and serves as a small model in which adjoint mates
and adjoints can be computed.
-/

namespace CategoryTheory.RibbonBalancedSanity

open MonoidalCategory

variable {G : Type} [AddCommGroup G]

/-- The dagger of graded lines: the complex conjugate of the scalar. -/
instance daggerLn : DaggerCategory (Ln G) where
  dagger f := mk (star (v f)) fun h => by rw [v_eq_zero f fun e => h e.symm, star_zero]
  dagger_id _ := hom_ext (by simp)
  dagger_comp _ _ := hom_ext (by simp [mul_comm])
  dagger_dagger _ := hom_ext (by simp)

omit [AddCommGroup G] in
/-- The scalar of the dagger of a morphism of graded lines is the complex conjugate of its scalar.
-/
@[simp] theorem v_dagger {X Y : Ln G} (f : X ⟶ Y) : v f† = star (v f) := rfl

/-- Graded lines are dagger monoidal. -/
instance isDaggerMonoidalLn : IsDaggerMonoidal (Ln G) where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

omit [AddCommGroup G] in
/-- The isomorphism between two graded lines of the same degree has scalar `1`. -/
@[simp] theorem v_isoOfEq_hom {X Y : Ln G} (h : X.as = Y.as) : v (isoOfEq h).hom = 1 := rfl

omit [AddCommGroup G] in
/-- The inverse of the isomorphism between two graded lines of the same degree has scalar `1`. -/
@[simp] theorem v_isoOfEq_inv {X Y : Ln G} (h : X.as = Y.as) : v (isoOfEq h).inv = 1 := rfl

/-- The scalar of an adjoint mate, for any choice of the duals. -/
theorem v_leftAdjointMate_of_hasLeftDual {X Y : Ln G} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) : v (ᘁf) = v (η_ (ᘁX) X) * v f * v (ε_ (ᘁY) Y) := by
  simp only [leftAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_leftUnitor_inv,
    v_associator_hom, v_rightUnitor_hom]
  ring

/-- The pivotal structure of graded lines, of scalar `1`. -/
instance pivotalLn : PivotalCategory (Ln G) where
  pivot A := isoOfEq (neg_neg A.as).symm
  pivot_naturality f := hom_ext (by
    simp only [v_comp, v_leftAdjointMate]
    exact (mul_comm _ _))
  pivot_tensor A B := hom_ext (by
    simp [v_leftAdjointMate_of_hasLeftDual, leftDualTensorIso, leftDualIso,
      ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, monoidalComp])

/-- The pivotal isomorphism of a graded line has scalar `1`. -/
@[simp] theorem v_pivot_hom (A : Ln G) : v (PivotalCategory.pivot A).hom = 1 := rfl

/-- The inverse of the pivotal isomorphism of a graded line has scalar `1`. -/
@[simp] theorem v_pivot_inv (A : Ln G) : v (PivotalCategory.pivot A).inv = 1 := rfl

/-- Graded lines are dagger pivotal. -/
instance isDaggerPivotalLn : IsDaggerPivotal (Ln G) where
  dagger_coevaluation _ := hom_ext (by simp)

end CategoryTheory.RibbonBalancedSanity
