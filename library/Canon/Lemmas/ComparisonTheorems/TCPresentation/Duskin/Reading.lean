/-
Maps to the simplicial set of maps to a Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Choices
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Maps to the simplicial set of maps to a Duskin nerve

The simplicial set of maps from `K` to the Duskin nerve of a bicategory `B` is equivalent to the
Duskin nerve of the bicategory of diagrams of shape `K` in `B`: the map that reads a map as a
diagram is a trivial fibration.

* `ComparisonTheorems.TCPresentation.read K B`: the map.
* `ComparisonTheorems.TCPresentation.rlp_read`: it has the lifting property against monomorphisms.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

section

variable {B : Type v} [Bicategory.{w, w'} B] {K L : SSet.{max v w w'}}

/-- The restriction of a diagram is the composite of the maps to the Duskin nerve. -/
theorem homEquiv_comap (f : K ⟶ L) (X : Diagram L B) :
    Diagram.homEquiv (X.comap f) = f ≫ Diagram.homEquiv X := by
  ext n s
  exact congrArg (fun φ => X.comap φ) (SSet.yonedaEquiv_symm_comp s f)

/-- The diagram of a composite is the restriction of the diagram. -/
theorem homEquiv_symm_comp (f : K ⟶ L) (φ : L ⟶ duskinNerve B) :
    Diagram.homEquiv.symm (f ≫ φ) = (Diagram.homEquiv.symm φ).comap f := by
  rw [Equiv.symm_apply_eq, homEquiv_comap, Equiv.apply_symm_apply]

end

variable {K L : SSet.{max v w w'}} {B : Type v} [Bicategory.{w, w'} B]

/-- The diagrams of diagrams are the maps to the Duskin nerve of the bicategory of diagrams. -/
def diagramsEquiv : Diagram L (Diagrams K B) ≃ (L ⟶ duskinNerve (Diagrams K B)) :=
  Diagram.homEquiv

/-- The diagrams on a product are the maps to the simplicial set of maps to the Duskin nerve. -/
noncomputable def prodEquiv : Diagram (tensorObj K L) B ≃ (L ⟶ (ihom K).obj (duskinNerve B)) :=
  Diagram.homEquiv.trans ((ihom.adjunction K).homEquiv L (duskinNerve B))

variable (K B) in
/-- The map from the simplicial set of maps from `K` to the Duskin nerve of `B` to the Duskin nerve
of the bicategory of diagrams of shape `K`. -/
noncomputable def read : (ihom K).obj (duskinNerve B) ⟶ duskinNerve (Diagrams K B) :=
  diagramsEquiv (curry (prodEquiv.symm (𝟙 ((ihom K).obj (duskinNerve B)))))

/-- The map of a restriction is a composite. -/
theorem prodEquiv_comap {L' : SSet.{max v w w'}} (f : L' ⟶ L) (Z : Diagram (tensorObj K L) B) :
    prodEquiv (Z.comap (MonoidalCategoryStruct.whiskerLeft K f)) = f ≫ prodEquiv Z := by
  rw [prodEquiv, Equiv.trans_apply, homEquiv_comap]
  exact (ihom.adjunction K).homEquiv_naturality_left f _

/-- The map of a restriction is a composite. -/
theorem diagramsEquiv_comap {L' : SSet.{max v w w'}} (f : L' ⟶ L) (W : Diagram L (Diagrams K B)) :
    diagramsEquiv (W.comap f) = f ≫ diagramsEquiv W :=
  homEquiv_comap f W

/-- The reading map sends a diagram on a product to its diagram of diagrams. -/
theorem prodEquiv_comp_read (Z : Diagram (tensorObj K L) B) :
    prodEquiv Z ≫ read K B = diagramsEquiv (curry Z) := by
  have h : Z = (prodEquiv.symm (𝟙 ((ihom K).obj (duskinNerve B)))).comap
      (MonoidalCategoryStruct.whiskerLeft K (prodEquiv Z)) := by
    rw [← prodEquiv.injective.eq_iff, prodEquiv_comap, Equiv.apply_symm_apply, Category.comp_id]
  conv_rhs => rw [h, ← curry_comap]
  exact (diagramsEquiv_comap _ _).symm

/-- The reading map lifts against the inclusion of a subcomplex. -/
theorem hasLiftingProperty_ι (A : L.Subcomplex) : HasLiftingProperty A.ι (read K B) where
  sq_hasLift {f g} sq := by
    obtain ⟨Z, h₁, h₂⟩ := exists_curry_eq (diagramsEquiv.symm g) (A := A) (prodEquiv.symm f) (by
      rw [← diagramsEquiv.injective.eq_iff, ← prodEquiv_comp_read, diagramsEquiv_comap,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, sq.w])
    refine ⟨⟨⟨prodEquiv Z, ?_, ?_⟩⟩⟩
    · rw [← prodEquiv_comap, h₂, Equiv.apply_symm_apply]
    · rw [prodEquiv_comp_read, h₁, Equiv.apply_symm_apply]

variable (K B) in
/-- The map that reads a map to the Duskin nerve as a diagram is a trivial fibration. -/
theorem rlp_read : (MorphismProperty.monomorphisms SSet.{max v w w'}).rlp (read K B) := by
  intro A L i (hi : Mono i)
  have := hasLiftingProperty_ι (K := K) (B := B) (Subcomplex.range i)
  have e : Arrow.mk i ≅ Arrow.mk (Subcomplex.range i).ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl L) (Category.comp_id i).symm
  exact .of_arrow_iso_left e.symm _

end ComparisonTheorems.TCPresentation
