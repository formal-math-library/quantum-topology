import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.MonoidalAux

open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SmoothCob

open SumObject EmptyBordism

variable {n : ℕ}

local notation "ℰ" => SmoothCob.smoothEmbeddingCompDiffeo _

/-- The disjoint-union monoidal structure `(Cob(n + 1), ⊔, ∅)` on `SmoothCob n`. The tensor
product `X ⊗ Y` is the disjoint union `X ⊕ Y` of the manifolds with the sum orientation; on
morphisms `[W] ⊗ [W'] = [W ⊔ W']`, the class of the disjoint union of cobordisms. The unit `𝟙_` is
the empty manifold. The associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` and the unitors `𝟙_ ⊗ X ≅ X`,
`X ⊗ 𝟙_ ≅ X` are the cylinder classes of the canonical diffeomorphisms of disjoint unions (the
cylinder `X × [0, 1]` with one end re-parametrised by the diffeomorphism).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-disjoint-union-monoidal-structure-on-a-cobordism-category. -/
instance : MonoidalCategory (SmoothCob.{u} n) :=
  letI := monoidalStruct (n := n)
  MonoidalCategory.ofTensorHom (id_tensorHom_id := tensorIdEq)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensorClass_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => assoc_naturality f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => leftUnit_naturality f)
    (rightUnitor_naturality := fun f => rightUnit_naturality f)
    (pentagon := pentagon_cyl) (triangle := triangle_cyl)

/-- The manifold of `X ⊗ Y` is the disjoint union of their manifolds. -/
theorem tensorObj_toManifold (X Y : SmoothCob.{u} n) :
    (X ⊗ Y).toManifold = sum X.toManifold Y.toManifold := rfl

/-- The carrier of `X ⊗ Y` is the sum type of the carriers. -/
theorem tensorObj_carrier (X Y : SmoothCob.{u} n) :
    (X ⊗ Y).toManifold.carrier = (X.toManifold ⊕ Y.toManifold) := rfl

/-- The tensor product of two objects is `sumObj`. -/
theorem tensorObj_eq (X Y : SmoothCob.{u} n) : X ⊗ Y = sumObj X Y := rfl

/-- The unit object is the empty manifold. -/
theorem tensorUnit_toManifold : (𝟙_ (SmoothCob.{u} n)).toManifold = empty n := rfl

/-- The manifold of the unit object is empty. -/
theorem isEmpty_tensorUnit : IsEmpty (𝟙_ (SmoothCob.{u} n)).toManifold := isEmpty_empty n

/-- The tensor product of two morphisms is `tensorClass`. -/
theorem tensorHom_eq_tensorClass {X₀ X₁ X₀' X₁' : SmoothCob.{u} n} (f : X₀ ⟶ X₁)
    (g : X₀' ⟶ X₁') : f ⊗ₘ g = tensorClass f g := rfl

/-- `[W] ⊗ [W'] = [W ⊔ W']`: the tensor product of the classes of two cobordisms is the class of
their disjoint union. -/
theorem tensorHom_toClass {X₀ X₁ X₀' X₁' : SmoothCob.{u} n}
    (W : Cobordism X₀.toManifold X₁.toManifold) (W' : Cobordism X₀'.toManifold X₁'.toManifold) :
    @Eq (X₀ ⊗ X₀' ⟶ X₁ ⊗ X₁') ((W.toClass : X₀ ⟶ X₁) ⊗ₘ (W'.toClass : X₀' ⟶ X₁'))
      (cobordismSum W W').toClass := rfl

/-- The associator is the cylinder isomorphism of the associativity diffeomorphism of `⊔`. -/
theorem associator_eq_cylIso (X Y Z : SmoothCob.{u} n) :
    α_ X Y Z = cylIso (assocDiffeo X Y Z).symm := rfl

/-- The associator's morphism is the cylinder class of the associativity diffeomorphism. -/
theorem associator_hom_eq_cylClass (X Y Z : SmoothCob.{u} n) :
    (α_ X Y Z).hom = cylClass ℰ (assocDiffeo X Y Z).symm := rfl

/-- The left unitor's morphism is the cylinder class of the diffeomorphism `∅ ⊔ X ≅ X`. -/
theorem leftUnitor_hom_eq_cylClass (X : SmoothCob.{u} n) :
    (λ_ X).hom = cylClass ℰ (leftUnitDiffeo X).symm := rfl

/-- The right unitor's morphism is the cylinder class of the diffeomorphism `X ⊔ ∅ ≅ X`. -/
theorem rightUnitor_hom_eq_cylClass (X : SmoothCob.{u} n) :
    (ρ_ X).hom = cylClass ℰ (rightUnitDiffeo X).symm := rfl

/-- The associator's morphism is the class of a mapping cylinder of the associativity
diffeomorphism `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`. -/
theorem associator_hom_eq_toClass (X Y Z : SmoothCob.{u} n) :
    ∃ V : Cobordism ((X ⊗ Y) ⊗ Z).toManifold (X ⊗ (Y ⊗ Z)).toManifold,
      V.IsMappingCylinderFun (assocDiffeo X Y Z).symm.toDiffeo.symm ∧
        (α_ X Y Z).hom = (V.toClass : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) :=
  exists_isMappingCylinderFun_cylClass _

/-- The left unitor's morphism is the class of a mapping cylinder of `∅ ⊔ X ≅ X`. -/
theorem leftUnitor_hom_eq_toClass (X : SmoothCob.{u} n) :
    ∃ V : Cobordism (𝟙_ (SmoothCob.{u} n) ⊗ X).toManifold X.toManifold,
      V.IsMappingCylinderFun (leftUnitDiffeo X).symm.toDiffeo.symm ∧
        (λ_ X).hom = (V.toClass : 𝟙_ (SmoothCob.{u} n) ⊗ X ⟶ X) :=
  exists_isMappingCylinderFun_cylClass _

/-- The right unitor's morphism is the class of a mapping cylinder of `X ⊔ ∅ ≅ X`. -/
theorem rightUnitor_hom_eq_toClass (X : SmoothCob.{u} n) :
    ∃ V : Cobordism (X ⊗ 𝟙_ (SmoothCob.{u} n)).toManifold X.toManifold,
      V.IsMappingCylinderFun (rightUnitDiffeo X).symm.toDiffeo.symm ∧
        (ρ_ X).hom = (V.toClass : X ⊗ 𝟙_ (SmoothCob.{u} n) ⟶ X) :=
  exists_isMappingCylinderFun_cylClass _

end SmoothCob
