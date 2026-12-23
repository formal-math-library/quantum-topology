/-
The symmetric monoidal structures on open-closed TQFTs and on knowledgeable Frobenius objects.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Lemmas.FurtherTheorems.OpenClosed.TensorFrobenius

/-!
# Tensor products of open-closed TQFTs and of knowledgeable Frobenius objects

Let `V` be a symmetric monoidal category.  The open-closed TQFTs in `V` and the knowledgeable
Frobenius objects in `V` both form symmetric monoidal categories: theories are multiplied value by
value, knowledgeable Frobenius objects component by component.

## Main definitions

* `FurtherTheorems.OpenClosed.TQFT.symmetricCategory`: the pointwise structure on open-closed TQFTs.
* `FurtherTheorems.OpenClosed.KnowledgeableFrobenius.symmetricCategory`: the componentwise structure on
  knowledgeable Frobenius objects.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FurtherTheorems.OpenClosed

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

namespace TQFT

/-- The pointwise tensor product of open-closed TQFTs in `V`, that of symmetric monoidal functors. -/
instance monoidalCategory : MonoidalCategory (OpenClosedTQFT V) :=
  BraidedFunctor.monoidalCategory

/-- The pointwise symmetric monoidal structure on the category of open-closed TQFTs in `V`: the
tensor product `Z ⊗ Z'` has the values `Z w ⊗ Z' w`, the unit is constant with value the unit object
of `V`, and the constraints and the symmetry are those of `V` at every sequence `w`.

See more: lauda-pfeiffer-open-closed-strings p.46 -/
instance symmetricCategory : SymmetricCategory (OpenClosedTQFT V) :=
  BraidedFunctor.symmetricCategory

end TQFT

namespace KnowledgeableFrobenius

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The tensor product of two Frobenius objects, with Mathlib's tensor products of monoids and of
comonoids. -/
abbrev frobeniusTensor (X Y : V) [FrobeniusObj X] [FrobeniusObj Y] : FrobeniusObj (X ⊗ Y) where
  mul_comul := tensorObj_mul_comul X Y
  mul_comul' := tensorObj_mul_comul' X Y

attribute [local instance] frobeniusTensor

/-- The tensor product `(A ⊗ A', C ⊗ C', ι ⊗ ι', ι* ⊗ ι'*)` of two knowledgeable Frobenius
objects. -/
abbrev tensor (P Q : KnowledgeableFrobenius V) : KnowledgeableFrobenius V where
  A := P.A ⊗ Q.A
  C := P.C ⊗ Q.C
  ι := P.ι ⊗ₘ Q.ι
  ιStar := P.ιStar ⊗ₘ Q.ιStar
  symmA := ⟨tensorObj_braiding_mul_counit P.A Q.A⟩
  isKnowledgeable :=
    { knowledge := tensorObj_knowledge P.ι P.ιStar Q.ι Q.ιStar
      duality := tensorObj_duality P.ι P.ιStar Q.ι Q.ιStar
      cardy := tensorObj_cardy P.ι P.ιStar Q.ι Q.ιStar }

variable (V) in
/-- The unit `(1, 1, id, id)` of the tensor product of knowledgeable Frobenius objects. -/
abbrev unit : KnowledgeableFrobenius V where
  A := 𝟙_ V
  C := 𝟙_ V
  ι := 𝟙 _
  ιStar := 𝟙 _
  symmA := isSymmetricFrobeniusObj_tensorUnit V
  isKnowledgeable := isKnowledgeable_tensorUnit V

variable {P P' Q Q' : KnowledgeableFrobenius V}

/-- The tensor product `(φ₁ ⊗ ψ₁, φ₂ ⊗ ψ₂)` of two homomorphisms. -/
abbrev tensorHom (φ : P ⟶ P') (ψ : Q ⟶ Q') : tensor P Q ⟶ tensor P' Q' where
  homA := φ.homA ⊗ₘ ψ.homA
  homC := φ.homC ⊗ₘ ψ.homC
  isFrobeniusHomA := { toIsComonHom := isComonHom_tensorHom φ.homA ψ.homA }
  isFrobeniusHomC := { toIsComonHom := isComonHom_tensorHom φ.homC ψ.homC }
  ι_comm := by simp only [tensorHom_comp_tensorHom, φ.ι_comm, ψ.ι_comm]
  ιStar_comm := by simp only [tensorHom_comp_tensorHom, φ.ιStar_comm, ψ.ιStar_comm]

/-- The homomorphism `(A ⊗ ψ₁, C ⊗ ψ₂)`. -/
abbrev whiskerLeft (P : KnowledgeableFrobenius V) (ψ : Q ⟶ Q') : tensor P Q ⟶ tensor P Q' where
  homA := P.A ◁ ψ.homA
  homC := P.C ◁ ψ.homC
  isFrobeniusHomA := id_tensorHom P.A ψ.homA ▸ (tensorHom (𝟙 P) ψ).isFrobeniusHomA
  isFrobeniusHomC := id_tensorHom P.C ψ.homC ▸ (tensorHom (𝟙 P) ψ).isFrobeniusHomC
  ι_comm := by simp [← id_tensorHom, ψ.ι_comm]
  ιStar_comm := by simp [← id_tensorHom, ψ.ιStar_comm]

/-- The homomorphism `(φ₁ ⊗ A, φ₂ ⊗ C)`. -/
abbrev whiskerRight (φ : P ⟶ P') (Q : KnowledgeableFrobenius V) : tensor P Q ⟶ tensor P' Q where
  homA := φ.homA ▷ Q.A
  homC := φ.homC ▷ Q.C
  isFrobeniusHomA := tensorHom_id φ.homA Q.A ▸ (tensorHom φ (𝟙 Q)).isFrobeniusHomA
  isFrobeniusHomC := tensorHom_id φ.homC Q.C ▸ (tensorHom φ (𝟙 Q)).isFrobeniusHomC
  ι_comm := by simp [← tensorHom_id, φ.ι_comm]
  ιStar_comm := by simp [← tensorHom_id, φ.ιStar_comm]

/-- An isomorphism of knowledgeable Frobenius objects from isomorphisms of the two components that
respect all operations. -/
abbrev isoMk (eA : P.A ≅ Q.A) (eC : P.C ≅ Q.C) (hA : IsComonHom eA.hom) (hC : IsComonHom eC.hom)
    [IsMonHom eA.hom] [IsMonHom eC.hom] (hι : P.ι ≫ eA.hom = eC.hom ≫ Q.ι)
    (hιStar : P.ιStar ≫ eC.hom = eA.hom ≫ Q.ιStar) : P ≅ Q where
  hom :=
    { homA := eA.hom
      homC := eC.hom
      isFrobeniusHomA := { }
      isFrobeniusHomC := { }
      ι_comm := hι
      ιStar_comm := hιStar }
  inv :=
    { homA := eA.inv
      homC := eC.inv
      isFrobeniusHomA := { }
      isFrobeniusHomC := { }
      ι_comm := by rw [Iso.comp_inv_eq, Category.assoc, hι, Iso.inv_hom_id_assoc]
      ιStar_comm := by rw [Iso.comp_inv_eq, Category.assoc, hιStar, Iso.inv_hom_id_assoc] }
  hom_inv_id := KnowledgeableFrobenius.Hom.ext eA.hom_inv_id eC.hom_inv_id
  inv_hom_id := KnowledgeableFrobenius.Hom.ext eA.inv_hom_id eC.inv_hom_id

/-- The componentwise tensor product of knowledgeable Frobenius objects in `V`, with unit
`(1, 1, id, id)` and with the pairs of the constraints of `V` as constraints. -/
instance monoidalCategory : MonoidalCategory (KnowledgeableFrobenius V) where
  tensorObj := tensor
  tensorHom := tensorHom
  whiskerLeft P _ _ ψ := whiskerLeft P ψ
  whiskerRight φ Q := whiskerRight φ Q
  tensorUnit := unit V
  associator P Q R := isoMk (α_ P.A Q.A R.A) (α_ P.C Q.C R.C) (isComonHom_associator _ _ _)
    (isComonHom_associator _ _ _) (associator_naturality _ _ _) (associator_naturality _ _ _)
  leftUnitor P := isoMk (λ_ P.A) (λ_ P.C) (isComonHom_leftUnitor _) (isComonHom_leftUnitor _)
    (by simp) (by simp)
  rightUnitor P := isoMk (ρ_ P.A) (ρ_ P.C) (isComonHom_rightUnitor _) (isComonHom_rightUnitor _)
    (by simp) (by simp)
  tensorHom_def _ _ := KnowledgeableFrobenius.Hom.ext (tensorHom_def _ _) (tensorHom_def _ _)
  id_tensorHom_id _ _ := KnowledgeableFrobenius.Hom.ext (id_tensorHom_id _ _) (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := KnowledgeableFrobenius.Hom.ext
    (tensorHom_comp_tensorHom _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := KnowledgeableFrobenius.Hom.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  id_whiskerRight _ _ := KnowledgeableFrobenius.Hom.ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  associator_naturality _ _ _ := KnowledgeableFrobenius.Hom.ext
    (associator_naturality _ _ _) (associator_naturality _ _ _)
  leftUnitor_naturality _ := KnowledgeableFrobenius.Hom.ext
    (leftUnitor_naturality _) (leftUnitor_naturality _)
  rightUnitor_naturality _ := KnowledgeableFrobenius.Hom.ext
    (rightUnitor_naturality _) (rightUnitor_naturality _)
  pentagon _ _ _ _ := KnowledgeableFrobenius.Hom.ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := KnowledgeableFrobenius.Hom.ext (triangle _ _) (triangle _ _)

/-- The componentwise symmetric monoidal structure on the category of knowledgeable Frobenius objects
in `V`.  Objects are multiplied by `(A, C, ι, ι*) ⊗ (A', C', ι', ι'*) = (A ⊗ A', C ⊗ C', ι ⊗ ι',
ι* ⊗ ι'*)`, homomorphisms by `(φ₁, φ₂) ⊗ (ψ₁, ψ₂) = (φ₁ ⊗ ψ₁, φ₂ ⊗ ψ₂)`; the unit is `(1, 1, id, id)`,
and the constraints and the symmetry are pairs of those of `V`.

See more: lauda-pfeiffer-open-closed-strings p.8 -/
instance symmetricCategory : SymmetricCategory (KnowledgeableFrobenius V) where
  braiding P Q := isoMk (β_ P.A Q.A) (β_ P.C Q.C) (isComonHom_braiding _ _)
    (isComonHom_braiding _ _) (BraidedCategory.braiding_naturality _ _)
    (BraidedCategory.braiding_naturality _ _)
  braiding_naturality_right _ _ _ _ := KnowledgeableFrobenius.Hom.ext
    (BraidedCategory.braiding_naturality_right _ _) (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ := KnowledgeableFrobenius.Hom.ext
    (BraidedCategory.braiding_naturality_left _ _) (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := KnowledgeableFrobenius.Hom.ext
    (BraidedCategory.hexagon_forward _ _ _) (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := KnowledgeableFrobenius.Hom.ext
    (BraidedCategory.hexagon_reverse _ _ _) (BraidedCategory.hexagon_reverse _ _ _)
  symmetry _ _ := KnowledgeableFrobenius.Hom.ext
    (SymmetricCategory.symmetry _ _) (SymmetricCategory.symmetry _ _)

end KnowledgeableFrobenius

end FurtherTheorems.OpenClosed
