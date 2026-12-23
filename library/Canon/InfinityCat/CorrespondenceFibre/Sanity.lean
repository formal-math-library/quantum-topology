import Canon.InfinityCat.CorrespondenceFibre

/-!
# Tests for the fibres of families on correspondences over one colour

The map from sections lies over the tuple, its values on objects are the values of the sections
at the points over the identity, and a tuple of one colour is available over the pointed finite
sets themselves.
-/

namespace InfinityCat.CorrespondenceFibre.Sanity

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O}
  {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {B E W K : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

/-- The image lies over the tuple and its degeneracies. -/
theorem proj_sectionsToFibre :
    correspondenceFamily.sectionsToFibre hr ω β p a j hj ≫
      (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X)).ι ≫
        correspondenceFamily.proj ω β p =
      SSet.const (nerveEquiv.symm X) := by
  exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)

/-- An object of the sections goes to the section whose value at a point over the part of the
tuple is the value of the object at the point of `K`. -/
theorem sectionsToSimplex_vertex
    (v : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
    (z : (partPoints ω (constChain X 0)) _⦋0⦌) :
    (sectionsToSimplex hr ω p a j v).app _ z =
      (sectionsEvaluation p a).app _ ((partPoints.toIdentity hr ω 0 ≫ j).app _ z, v) := by
  refine congrArg ((sectionsEvaluation p a).app _) (Prod.ext rfl ?_)
  change (SSet.yonedaEquiv.symm v).app _ _ = v
  rw [SSet.yonedaEquiv_symm_zero]
  have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ := Subsingleton.elim _ _
  change (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).map _ v = v
  rw [e, op_id]
  exact (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).map_id_apply _ v

include hj in
/-- A simplex of sections lies over the points and positions of the parts. -/
theorem sectionsToSimplex_isSection {d : SimplexCategoryᵒᵖ}
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj d) :
    sectionsToSimplex hr ω p a j x ≫ p = partPoints.base ω β (constChain X d.unop.len) :=
  (isCorrespondenceSection_sectionsToSimplex hr ω β p a j hj x).1

/-- The pointed set with one point is a tuple of one colour: its only position is the identity. -/
theorem one_colour (s : Fin ((𝟭 FinPtd.{w}).obj (FinPtd.of 1)).card) : s = (0 : Fin 1) :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The pointed set with two points is not. -/
theorem not_one_colour :
    ¬ ∃ r : Fin ((𝟭 FinPtd.{w}).obj (FinPtd.of 2)).card, ∀ s, s = r :=
  fun ⟨r, h⟩ => absurd ((h (0 : Fin 2)).trans (h (1 : Fin 2)).symm) (by decide)

end InfinityCat.CorrespondenceFibre.Sanity
