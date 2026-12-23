/-
Operators of isomorphisms of decorated surfaces and the structure maps of a theory.
-/
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.EmptyParts
import Canon.Lemmas.DGGPR.LawsHold

/-!
# Operators of isomorphisms

In a theory the operators of isomorphisms of decorated surfaces compose and tensor, and those of
the associativity, symmetry and unit isomorphisms are the associator, the symmetry and the
unitors, also after the surfaces have been rewritten along equalities.

## Main definitions and results

* `FieldTheoryResults.RTDefect.emptyUnionIso`, `FieldTheoryResults.RTDefect.unionEmptyIso`: a surface without points
  is a unit for disjoint unions.
* `FieldTheoryResults.RTDefect.exists_operator_assoc`, `FieldTheoryResults.RTDefect.exists_operator_comm`,
  `FieldTheoryResults.RTDefect.exists_operator_emptyUnion`, `FieldTheoryResults.RTDefect.exists_operator_unionEmpty`:
  their operators.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A surface without points is a unit on the left. -/
def emptyUnionIso (E B : DecoratedSurface C) [IsEmpty E.surface.carrier] :
    SurfaceIso (E.sum B) B :=
  ((Spanning.surfaceIsoOfIsEmpty E).symm.sumCongr (SurfaceIso.refl B)).trans
    (SurfaceIso.emptySum B)

/-- A surface without points is a unit on the right. -/
def unionEmptyIso (A E : DecoratedSurface C) [IsEmpty E.surface.carrier] :
    SurfaceIso (A.sum E) A :=
  ((SurfaceIso.refl A).sumCongr (Spanning.surfaceIsoOfIsEmpty E).symm).trans
    (SurfaceIso.sumEmpty A)

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k} (Z : RTTheory k θ D)

/-- An operator of a composite is the composite of operators. -/
theorem map_cylinder_trans {S T U : DecoratedSurface C} {g : SurfaceIso S T} {h : SurfaceIso T U}
    {A : DecoratedCobordism S T} {B : DecoratedCobordism T U} {Y : DecoratedCobordism S U}
    (hA : A.IsMappingCylinder g.toDiffeomorph) (hB : B.IsMappingCylinder h.toDiffeomorph)
    (hY : Y.IsMappingCylinder (g.trans h).toDiffeomorph) : Z.map A ≫ Z.map B = Z.map Y := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  exact (Z.isGraphTQFT.1.map_comp _ _ _ hX).symm.trans (Z.isGraphTQFT.1.map_congr _ _
    ((cobordismLaws C).cylinder_gluing g h A B X Y hA hB hX hY))

/-- An operator of a disjoint union is the tensor product of operators. -/
theorem map_cylinder_sum {S T S' T' : DecoratedSurface C} {g : SurfaceIso S T}
    {h : SurfaceIso S' T'} {A : DecoratedCobordism S T} {B : DecoratedCobordism S' T'}
    {Y : DecoratedCobordism (S.sum S') (T.sum T')} (hA : A.IsMappingCylinder g.toDiffeomorph)
    (hB : B.IsMappingCylinder h.toDiffeomorph)
    (hY : Y.IsMappingCylinder (g.sumCongr h).toDiffeomorph) :
    (Z.map A ⊗ₘ Z.map B) ≫ (Z.μ T T').hom = (Z.μ S S').hom ≫ Z.map Y := by
  obtain ⟨X, -, hX⟩ := DecoratedCobordism.exists_isDisjointUnion A B
  rw [Z.isGraphTQFT.1.μ_natural _ _ _ hX, Z.isGraphTQFT.1.map_congr _ _
    ((cobordismLaws C).cylinder_union g h A B X Y hA hB hX hY)]

/-- **The associativity isomorphism** has an operator which is the associator. -/
theorem exists_operator_assoc {A B U AB BU L R R' : DecoratedSurface C} (hAB : A.sum B = AB)
    (hL : AB.sum U = L) (hBU : B.sum U = BU) (hR : A.sum BU = R) (hR' : R' = R)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : HEq (SurfaceIso.sumAssoc A B U).toDiffeomorph f) :
    ∃ φ : Z.obj L ⟶ Z.obj R', IsCylinderOperator Z.map f φ ∧
      (((Z.μ A B).hom ≫ eqToHom (congrArg Z.obj hAB)) ▷ Z.obj U) ≫
          ((Z.μ AB U).hom ≫ eqToHom (congrArg Z.obj hL)) ≫ φ ≫ eqToHom (congrArg Z.obj hR') =
        (α_ (Z.obj A) (Z.obj B) (Z.obj U)).hom ≫
          (Z.obj A ◁ ((Z.μ B U).hom ≫ eqToHom (congrArg Z.obj hBU))) ≫
            (Z.μ A BU).hom ≫ eqToHom (congrArg Z.obj hR) := by
  subst hAB hL hBU hR hR'
  obtain rfl := eq_of_heq hf
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumAssoc A B U)
  refine ⟨Z.map M, ⟨M, hM, rfl⟩, ?_⟩
  simpa using Z.isGraphTQFT.1.associativity A B U M hM

/-- **The symmetry isomorphism** has an operator which is the symmetry. -/
theorem exists_operator_comm {A B L R R' : DecoratedSurface C} (hL : A.sum B = L)
    (hR : B.sum A = R) (hR' : R' = R)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : HEq (SurfaceIso.sumComm A B).toDiffeomorph f) :
    ∃ φ : Z.obj L ⟶ Z.obj R', IsCylinderOperator Z.map f φ ∧
      ((Z.μ A B).hom ≫ eqToHom (congrArg Z.obj hL)) ≫ φ ≫ eqToHom (congrArg Z.obj hR') =
        (β_ (Z.obj A) (Z.obj B)).hom ≫ (Z.μ B A).hom ≫ eqToHom (congrArg Z.obj hR) := by
  subst hL hR hR'
  obtain rfl := eq_of_heq hf
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumComm A B)
  refine ⟨Z.map M, ⟨M, hM, rfl⟩, ?_⟩
  simpa using Z.isGraphTQFT.1.braided A B M hM

/-- **The left unit** has an operator which is the unitor. -/
theorem exists_operator_emptyUnion {E B L R' : DecoratedSurface C} [hE : IsEmpty E.surface.carrier]
    (hL : E.sum B = L) (hR' : R' = B)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : HEq (emptyUnionIso E B).toDiffeomorph f) :
    ∃ φ : Z.obj L ⟶ Z.obj R', IsCylinderOperator Z.map f φ ∧
      ((Z.μ E B).hom ≫ eqToHom (congrArg Z.obj hL)) ≫ φ ≫ eqToHom (congrArg Z.obj hR') =
        ((emptyIso Z E hE).hom ▷ Z.obj B) ≫ (λ_ (Z.obj B)).hom := by
  subst hL hR'
  obtain rfl := eq_of_heq hf
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder (emptyUnionIso E R')
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl R')
  obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isMappingCylinder
    ((Spanning.surfaceIsoOfIsEmpty E).symm.sumCongr (SurfaceIso.refl R'))
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.emptySum R')
  refine ⟨Z.map M, ⟨M, hM, rfl⟩, ?_⟩
  have h₁ := map_cylinder_sum Z
    (DecoratedCobordism.isMappingCylinder_ofIsEmpty E DecoratedSurface.empty _) hI hY
  have h₂ := map_cylinder_trans Z hY hU hM
  rw [show Z.map I = 𝟙 _ from Z.isGraphTQFT.1.map_id R' I hI, tensorHom_id] at h₁
  simp only [eqToHom_refl, Category.comp_id, emptyIso, comp_whiskerRight, Category.assoc]
  rw [Z.isGraphTQFT.1.left_unitality R' U hU, inv_hom_whiskerRight_assoc, reassoc_of% h₁, h₂]

/-- **The right unit** has an operator which is the unitor. -/
theorem exists_operator_unionEmpty {A E L R' : DecoratedSurface C} [hE : IsEmpty E.surface.carrier]
    (hL : A.sum E = L) (hR' : R' = A)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : HEq (unionEmptyIso A E).toDiffeomorph f) :
    ∃ φ : Z.obj L ⟶ Z.obj R', IsCylinderOperator Z.map f φ ∧
      ((Z.μ A E).hom ≫ eqToHom (congrArg Z.obj hL)) ≫ φ ≫ eqToHom (congrArg Z.obj hR') =
        (Z.obj A ◁ (emptyIso Z E hE).hom) ≫ (ρ_ (Z.obj A)).hom := by
  subst hL hR'
  obtain rfl := eq_of_heq hf
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder (unionEmptyIso R' E)
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl R')
  obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isMappingCylinder
    ((SurfaceIso.refl R').sumCongr (Spanning.surfaceIsoOfIsEmpty E).symm)
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty R')
  refine ⟨Z.map M, ⟨M, hM, rfl⟩, ?_⟩
  have h₁ := map_cylinder_sum Z hI
    (DecoratedCobordism.isMappingCylinder_ofIsEmpty E DecoratedSurface.empty _) hY
  have h₂ := map_cylinder_trans Z hY hU hM
  rw [show Z.map I = 𝟙 _ from Z.isGraphTQFT.1.map_id R' I hI, id_tensorHom] at h₁
  simp only [eqToHom_refl, Category.comp_id, emptyIso, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [Z.isGraphTQFT.1.right_unitality R' U hU, whiskerLeft_inv_hom_assoc, reassoc_of% h₁, h₂]

end FieldTheoryResults.RTDefect

end
