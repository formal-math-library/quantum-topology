/-
The symmetric monoidal structure of the extended category of defect bordisms.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Flat

/-!
# Disjoint unions in the extended category of defect bordisms

The disjoint union of two objects carries the sum of their Lagrangian subspaces, that of two
morphisms the sum of their weights.  The structure maps are those of decorated bordisms, with the
weight zero.

## Main definitions

* `DefectTQFT.RTDefect.ExtendedBord.monoidalCategory`
* `DefectTQFT.RTDefect.ExtendedBord.symmetricCategory`
-/

open CategoryTheory MonoidalCategory FurtherTheory.RTDefect

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {N : ℕ}

namespace IsFlatHom

/-- The removal of an empty first summand. -/
theorem leftUnitor (S : DefectSurface D) :
    IsFlatHom (S := sumSurface (emptyDefectSurface D) S) (T := S) (λ_ S.shape).hom :=
  braiding_rightUnitor S.shape ▸ (braiding (emptyDefectSurface D) S).comp (rightUnitor S)

/-- The addition of an empty first summand. -/
theorem leftUnitor_inv (S : DefectSurface D) :
    IsFlatHom (S := S) (T := sumSurface (emptyDefectSurface D) S) (λ_ S.shape).inv :=
  rightUnitor_inv_braiding S.shape ▸ (rightUnitor_inv S).comp (braiding S (emptyDefectSurface D))

end IsFlatHom

/-- Squares with two flat sides commute as soon as they do for the classes and the other sides have
one weight. -/
theorem WeightedBordism.comp_eq_comp {S T S' T' : DefectSurface D} {f : WeightedBordism S T N}
    {g : WeightedBordism S' T' N} {a : WeightedBordism T T' N} {b : WeightedBordism S S' N}
    (ha : a.IsFlat) (hb : b.IsFlat) (h : f.bordism ≫ a.bordism = b.bordism ≫ g.bordism)
    (hw : f.weight = g.weight) : f.comp a = b.comp g :=
  WeightedBordism.ext h (by rw [comp_weight_of_pull f ha.pull_eq, comp_weight_of_push g hb.push_eq,
    ha.weight_eq, hb.weight_eq, hw, add_zero, zero_add])

namespace ExtendedBord

open WeightedBordism (isFlat_id comp_eq_comp)

/-- An isomorphism of decorated surfaces that carries the Lagrangian subspaces onto each other, with
the weight zero. -/
def flatIso {S T : DefectSurface D} (φ : S.shape ≅ T.shape) (h : IsFlatHom φ.hom)
    (h' : IsFlatHom φ.inv) : (⟨S⟩ : ExtendedBord D N) ≅ ⟨T⟩ where
  hom := h.weighted N
  inv := h'.weighted N
  hom_inv_id := (h.isFlat_weighted.comp h'.isFlat_weighted).eq (isFlat_id S) φ.hom_inv_id
  inv_hom_id := (h'.isFlat_weighted.comp h.isFlat_weighted).eq (isFlat_id T) φ.inv_hom_id

instance monoidalCategoryStruct : MonoidalCategoryStruct (ExtendedBord D N) where
  tensorObj S T := ⟨sumSurface S.surface T.surface⟩
  whiskerLeft S _ _ f := (WeightedBordism.id S.surface N).tensor f
  whiskerRight f T := f.tensor (WeightedBordism.id T.surface N)
  tensorHom f g := f.tensor g
  tensorUnit := ⟨emptyDefectSurface D⟩
  associator R S T := flatIso (α_ R.surface.shape S.surface.shape T.surface.shape)
    (IsFlatHom.associator _ _ _) (IsFlatHom.associator_inv _ _ _)
  leftUnitor S := flatIso (λ_ S.surface.shape) (IsFlatHom.leftUnitor _)
    (IsFlatHom.leftUnitor_inv _)
  rightUnitor S := flatIso (ρ_ S.surface.shape) (IsFlatHom.rightUnitor _)
    (IsFlatHom.rightUnitor_inv _)

/-- The extended category of defect bordisms under disjoint union, for which the weights add.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: the structure maps are those of decorated bordisms, with the weight zero. -/
instance monoidalCategory : MonoidalCategory (ExtendedBord D N) :=
  .ofTensorHom
    (id_tensorHom_id := fun S T => ((isFlat_id S.surface).tensor (isFlat_id T.surface)).eq
      (isFlat_id _) (id_tensorHom_id S.surface.shape T.surface.shape))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := WeightedBordism.tensor_comp_tensor)
    (associator_naturality := fun f g h => comp_eq_comp (IsFlatHom.associator _ _ _).isFlat_weighted
      (IsFlatHom.associator _ _ _).isFlat_weighted
      (associator_naturality f.bordism g.bordism h.bordism) (add_assoc _ _ _))
    (leftUnitor_naturality := fun f => comp_eq_comp (IsFlatHom.leftUnitor _).isFlat_weighted
      (IsFlatHom.leftUnitor _).isFlat_weighted
      ((congrArg (· ≫ _) (id_tensorHom _ f.bordism)).trans (leftUnitor_naturality f.bordism))
      (zero_add _))
    (rightUnitor_naturality := fun f => comp_eq_comp (IsFlatHom.rightUnitor _).isFlat_weighted
      (IsFlatHom.rightUnitor _).isFlat_weighted
      ((congrArg (· ≫ _) (tensorHom_id f.bordism _)).trans (rightUnitor_naturality f.bordism))
      (add_zero _))
    (pentagon := fun W X Y Z =>
      (((IsFlatHom.associator _ _ _).isFlat_weighted.tensor (isFlat_id _)).comp
        ((IsFlatHom.associator _ _ _).isFlat_weighted.comp
          ((isFlat_id _).tensor (IsFlatHom.associator _ _ _).isFlat_weighted))).eq
        ((IsFlatHom.associator _ _ _).isFlat_weighted.comp
          (IsFlatHom.associator _ _ _).isFlat_weighted)
        (DefectObj.pentagon_equation W.surface.shape X.surface.shape Y.surface.shape
          Z.surface.shape))
    (triangle := fun X Y => ((IsFlatHom.associator _ _ _).isFlat_weighted.comp
      ((isFlat_id _).tensor (IsFlatHom.leftUnitor _).isFlat_weighted)).eq
        ((IsFlatHom.rightUnitor _).isFlat_weighted.tensor (isFlat_id _))
        (DefectObj.triangle_equation X.surface.shape Y.surface.shape))

/-- The symmetric monoidal structure of the extended category of defect bordisms: the exchange of
the summands of a disjoint union, with the weight zero.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.16 -/
instance symmetricCategory : SymmetricCategory (ExtendedBord D N) where
  braiding S T := flatIso (β_ S.surface.shape T.surface.shape) (IsFlatHom.braiding _ _)
    (IsFlatHom.braiding _ _)
  braiding_naturality_right X _ _ f := comp_eq_comp (IsFlatHom.braiding _ _).isFlat_weighted
    (IsFlatHom.braiding _ _).isFlat_weighted
    (BraidedCategory.braiding_naturality_right X.surface.shape f.bordism) (add_comm _ _)
  braiding_naturality_left f Z := comp_eq_comp (IsFlatHom.braiding _ _).isFlat_weighted
    (IsFlatHom.braiding _ _).isFlat_weighted
    (BraidedCategory.braiding_naturality_left f.bordism Z.surface.shape) (add_comm _ _)
  hexagon_forward A B C := ((IsFlatHom.associator _ _ _).isFlat_weighted.comp
    ((IsFlatHom.braiding _ _).isFlat_weighted.comp
      (IsFlatHom.associator _ _ _).isFlat_weighted)).eq
    (((IsFlatHom.braiding _ _).isFlat_weighted.tensor (isFlat_id _)).comp
      ((IsFlatHom.associator _ _ _).isFlat_weighted.comp
        ((isFlat_id _).tensor (IsFlatHom.braiding _ _).isFlat_weighted)))
    (DefectObj.hexagon_equation A.surface.shape B.surface.shape C.surface.shape)
  hexagon_reverse A B C := ((IsFlatHom.associator_inv _ _ _).isFlat_weighted.comp
    ((IsFlatHom.braiding _ _).isFlat_weighted.comp
      (IsFlatHom.associator_inv _ _ _).isFlat_weighted)).eq
    (((isFlat_id _).tensor (IsFlatHom.braiding _ _).isFlat_weighted).comp
      ((IsFlatHom.associator_inv _ _ _).isFlat_weighted.comp
        ((IsFlatHom.braiding _ _).isFlat_weighted.tensor (isFlat_id _))))
    (DefectObj.hexagon_equation_inv A.surface.shape B.surface.shape C.surface.shape)
  symmetry A B := ((IsFlatHom.braiding _ _).isFlat_weighted.comp
    (IsFlatHom.braiding _ _).isFlat_weighted).eq (isFlat_id _)
      (SymmetricCategory.symmetry A.surface.shape B.surface.shape)

end ExtendedBord

end DefectTQFT.RTDefect

end
