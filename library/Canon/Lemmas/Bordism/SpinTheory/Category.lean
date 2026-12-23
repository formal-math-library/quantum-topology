/-
The symmetric monoidal category of spin surfaces and spin bordisms.
-/
import Canon.Lemmas.Bordism.SpinTheory.Tensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The spin bordism category

The spin surfaces and the classes of spin bordisms form a symmetric monoidal category: the
composition is gluing, the tensor product is the disjoint union, and the associativity, unit and
symmetry isomorphisms are the mapping cylinders of the canonical diffeomorphisms.

## Main definitions

* `BordismB.SpinBordism.category`, `BordismB.SpinBordism.monoidalCategory` and
  `BordismB.SpinBordism.symmetricCategory`.

## Implementation notes

The structures are definitions and not instances, like those for extended surfaces.
-/

open CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinBordism

open SpinSurface (Diffeo empty)

/-- The **spin bordism category**: the objects are the spin surfaces, the morphisms are the classes
of spin bordisms, composed by gluing, and the identities are the classes of product cylinders. -/
@[instance_reducible]
def category : Category SpinSurface where
  Hom := Hom
  id S := Hom.ofDiffeo (.refl S)
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

attribute [local instance] category

/-- The isomorphism given by a diffeomorphism of spin surfaces. -/
def isoOfDiffeo {S T : SpinSurface} (f : S.Diffeo T) : S ≅ T where
  hom := Hom.ofDiffeo f
  inv := Hom.ofDiffeo f.symm
  hom_inv_id := (Hom.ofDiffeo_comp_ofDiffeo f f.symm).trans
    (congrArg Hom.ofDiffeo (Diffeo.ext f.toDiffeomorph.symm_apply_apply))
  inv_hom_id := (Hom.ofDiffeo_comp_ofDiffeo f.symm f).trans
    (congrArg Hom.ofDiffeo (Diffeo.ext f.toDiffeomorph.apply_symm_apply))

/-- The disjoint union of two identities is an identity. -/
theorem id_tensor_id (S T : SpinSurface) : Hom.tensor (𝟙 S) (𝟙 T) = 𝟙 (S.union T) :=
  (Hom.ofDiffeo_tensor_ofDiffeo (.refl S) (.refl T)).trans
    (congrArg Hom.ofDiffeo (Diffeo.ext fun x => by cases x <;> rfl))

/-- The **monoidal structure of the spin bordism category**: the disjoint union. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory SpinSurface where
  tensorObj := SpinSurface.union
  whiskerLeft S _ _ f := Hom.tensor (𝟙 S) f
  whiskerRight f S := Hom.tensor f (𝟙 S)
  tensorHom f g := Hom.tensor f g
  tensorUnit := empty
  associator S T U := isoOfDiffeo (.sumAssoc S T U)
  leftUnitor S := isoOfDiffeo (.emptySum S)
  rightUnitor S := isoOfDiffeo (.sumEmpty S)
  tensorHom_def {_ T S' _} f g := ((Hom.tensor_comp_tensor f (𝟙 T) (𝟙 S') g).trans
    (congrArg₂ Hom.tensor (Category.comp_id f) (Category.id_comp g))).symm
  id_tensorHom_id := id_tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := id_tensor_id
  id_whiskerRight := id_tensor_id
  associator_naturality := Hom.tensor_comp_sumAssoc
  leftUnitor_naturality := Hom.tensor_comp_emptySum
  rightUnitor_naturality := Hom.tensor_comp_sumEmpty
  pentagon R S T U := by
    change ((Hom.ofDiffeo (.sumAssoc R S T)).tensor (Hom.ofDiffeo (.refl U))).comp
        ((Hom.ofDiffeo (.sumAssoc R (S.union T) U)).comp
          ((Hom.ofDiffeo (.refl R)).tensor (Hom.ofDiffeo (.sumAssoc S T U)))) =
      (Hom.ofDiffeo (.sumAssoc (R.union S) T U)).comp (Hom.ofDiffeo (.sumAssoc R S (T.union U)))
    simp only [Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
    refine congrArg Hom.ofDiffeo (Diffeo.ext ?_)
    rintro (((x | x) | x) | x) <;> rfl
  triangle S T := by
    change (Hom.ofDiffeo (.sumAssoc S empty T)).comp
        ((Hom.ofDiffeo (.refl S)).tensor (Hom.ofDiffeo (.emptySum T))) =
      (Hom.ofDiffeo (.sumEmpty S)).tensor (Hom.ofDiffeo (.refl T))
    simp only [Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
    refine congrArg Hom.ofDiffeo (Diffeo.ext ?_)
    rintro ((x | x) | x)
    · rfl
    · exact isEmptyElim x
    · rfl

attribute [local instance] monoidalCategory

/-- The **symmetry of the spin bordism category**: the exchange of the parts of a disjoint union. -/
@[instance_reducible]
def symmetricCategory : SymmetricCategory SpinSurface where
  braiding S T := isoOfDiffeo (.sumComm S T)
  braiding_naturality_right S _ _ f := Hom.tensor_comp_sumComm (𝟙 S) f
  braiding_naturality_left f S := Hom.tensor_comp_sumComm f (𝟙 S)
  hexagon_forward S T U := by
    change (Hom.ofDiffeo (.sumAssoc S T U)).comp ((Hom.ofDiffeo (.sumComm S (T.union U))).comp
        (Hom.ofDiffeo (.sumAssoc T U S))) =
      ((Hom.ofDiffeo (.sumComm S T)).tensor (Hom.ofDiffeo (.refl U))).comp
        ((Hom.ofDiffeo (.sumAssoc T S U)).comp
          ((Hom.ofDiffeo (.refl T)).tensor (Hom.ofDiffeo (.sumComm S U))))
    simp only [Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
    refine congrArg Hom.ofDiffeo (Diffeo.ext ?_)
    rintro ((x | x) | x) <;> rfl
  hexagon_reverse S T U := by
    change (Hom.ofDiffeo (.symm (.sumAssoc S T U))).comp
        ((Hom.ofDiffeo (.sumComm (S.union T) U)).comp (Hom.ofDiffeo (.symm (.sumAssoc U S T)))) =
      ((Hom.ofDiffeo (.refl S)).tensor (Hom.ofDiffeo (.sumComm T U))).comp
        ((Hom.ofDiffeo (.symm (.sumAssoc S U T))).comp
          ((Hom.ofDiffeo (.sumComm S U)).tensor (Hom.ofDiffeo (.refl T))))
    simp only [Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
    refine congrArg Hom.ofDiffeo (Diffeo.ext ?_)
    rintro (x | x | x) <;> rfl
  symmetry S T := (Hom.ofDiffeo_comp_ofDiffeo (.sumComm S T) (.sumComm T S)).trans
    (congrArg Hom.ofDiffeo (Diffeo.ext fun x => by cases x <;> rfl))

end BordismB.SpinBordism
