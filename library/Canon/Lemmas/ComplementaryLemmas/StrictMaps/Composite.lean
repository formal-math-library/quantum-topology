/-
Composites of strict symmetric monoidal homomorphisms between Gray monoids.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.ComplementaryLemmas.StrictMaps.IdentityCells

/-!
# Composites of strict homomorphisms

Between Gray monoids all cells of a strict symmetric monoidal homomorphism are identities, and a
homomorphism with identity cells is strict. So the composite of two strict ones is strict. This
needs Gray monoids: in general even the composite of two identities is not strict.

* `ComplementaryLemmas.IdentityCells.IsStrict.isId_u` and its companions: the cells are identities.
* `ComplementaryLemmas.IdentityCells.isStrict_compositeData`: composites of strict homomorphisms.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.IdentityCells

section Gray

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {U : TensorUnit S} {π : Pentagonator S} {ν : TwoUnitors U} (hM : IsGrayMonoid S π ν)
include hM

theorem isId_tensorIdIso (a b : M) : IsId (S.tensorIdIso a b) := hM.isCubical.1 (a, b)

theorem isId_tensorEqToHomLeft {a a' : M} (p : a = a') (b : M) :
    IsId (S.tensorEqToHomLeft p b) := by
  subst p; exact isId_tensorIdIso hM a b

theorem isId_tensorEqToHomRight (b : M) {a a' : M} (p : a = a') :
    IsId (S.tensorEqToHomRight b p) := by
  subst p; exact isId_tensorIdIso hM b a

/-- `(f ⊗ 1) ≫ (f' ⊗ g') = (f ≫ f') ⊗ g'`. -/
theorem isId_tensorator_left {a a' a'' b b' : M} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    IsId (tensorator S.tensor f f' (𝟙 b) g) :=
  IsId.symm (hM.isCubical.2.2 f f' g)

/-- `(f ⊗ g) ≫ (1 ⊗ g') = f ⊗ (g ≫ g')`. -/
theorem isId_tensorator_right {a a' b b' b'' : M} (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    IsId (tensorator S.tensor f (𝟙 a') g g') :=
  IsId.symm (hM.isCubical.2.1 f g g')

end Gray

theorem isId_eqToHomTransIso {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {a b c : M}
    (p : a = b) (q : b = c) : IsId (eqToHomTransIso p q) := by
  subst p q; exact (isId_leftUnitor _).symm

theorem isId_pasteNat {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
    {a b c a' b' c' : M} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {y : b ⟶ c} {y' : b' ⟶ c'} {n : p ≫ x' ≅ x ≫ q} {n' : q ≫ y' ≅ y ≫ r} (hn : IsId n)
    (hn' : IsId n') : IsId (pasteNat n n') :=
  (isId_associator _ _ _).symm.trans ((hn.whiskerRight _).trans ((isId_associator _ _ _).trans
    ((hn'.whiskerLeft _).trans (isId_associator _ _ _).symm)))

variable {M : Type u} [Bicategory.{w, v} M] {M' : Type u₁} [Bicategory.{w₁, v₁} M']
  {M'' : Type u₂} [Bicategory.{w₂, v₂} M''] [Bicategory.Strict M'] [Bicategory.Strict M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}

section Cells

variable {H : SymmetricMonoidalHomomorphismData Sm Sm'} (hH : H.IsStrict)
include hH

theorem IsStrict.isId_χ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsId (tensorComparisonNat H.χ.hom f g) :=
  (isTransportSquare_iff (isId_eqToIso _) (isId_eqToIso _)).1 (hH.χ_naturality f g)

theorem IsStrict.isId_u (A B : M) : IsId (H.u A B) :=
  (isTransportSquare_iff (isId_eqToIso _) (isId_eqToIso _)).1 (hH.u_eq A B)

variable (hM : IsGrayMonoid S' π' ν')
include hM

theorem IsStrict.isId_ω (A B C : M) : IsId (H.ω A B C) := by
  have h := (isTransportSquare_iff
    ((((isId_eqToIso _).tensorHomIso _ (isId_refl _)).trans
      (isId_tensorEqToHomLeft hM _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm))
    ((((isId_refl _).tensorHomIso _ (isId_eqToIso _)).trans
      (isId_tensorEqToHomRight hM _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm))).1 (hH.ω_eq A B C)
  exact ((isId_associator _ _ _).symm.of_trans_left h).symm

theorem IsStrict.isId_γ (A : M) : IsId (H.γ A) := by
  have h := (isTransportSquare_iff
    ((((isId_eqToIso _).tensorHomIso _ (isId_refl _)).trans
      (isId_tensorEqToHomLeft hM _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm))
    (isId_eqToIso _)).1 (hH.γ_eq A)
  exact (isId_associator _ _ _).symm.of_trans_left ((isId_rightUnitor _).of_trans_right h)

theorem IsStrict.isId_δ (A : M) : IsId (H.δ A) := by
  have h := (isTransportSquare_iff
    ((((isId_refl _).tensorHomIso _ (isId_eqToIso _)).trans
      (isId_tensorEqToHomRight hM _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm))
    (isId_eqToIso _)).1 (hH.δ_eq A)
  exact ((isId_associator _ _ _).symm.of_trans_left ((isId_rightUnitor _).of_trans_right h)).symm

end Cells

section Composite

variable {H : SymmetricMonoidalHomomorphismData Sm Sm'}
  {K : SymmetricMonoidalHomomorphismData Sm' Sm''} (hH : H.IsStrict) (hK : K.IsStrict)
include hK

omit [Bicategory.Strict M'] [Bicategory.Strict M''] in
/-- A strict homomorphism takes identifications of objects to identifications. -/
theorem IsStrict.map_eqToHom {a b : M'} (p : a = b) :
    K.map (eqToHom p) = eqToHom (congrArg K.obj p) := by
  subst p; exact (hK.mapId_eq a).choose

omit [Bicategory.Strict M'] [Bicategory.Strict M''] in
theorem IsStrict.isId_mapSquare {a b c d : M'} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    {n : p ≫ x' ≅ x ≫ q} (hn : IsId n) : IsId (K.mapSquare n) :=
  (IsId.symm (hK.mapComp_eq _ _)).trans ((hn.map₂Iso _).trans (hK.mapComp_eq _ _))

omit [Bicategory.Strict M'] [Bicategory.Strict M''] in
theorem IsStrict.isId_mapComp₃ {a b c d : M'} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    IsId (K.mapComp₃ p q r) :=
  IsId.trans (hK.mapComp_eq _ _) (IsId.whiskerLeft _ (hK.mapComp_eq _ _))

include hH

/-- The associativity cell and the unit cells of the composite. -/
theorem isId_comp_cells (hM' : IsGrayMonoid S' π' ν') (hM'' : IsGrayMonoid S'' π'' ν'') :
    (∀ A B C, IsId (SymBicatComp.compOmega H.χ K.χ H.ω K.ω A B C)) ∧
      (∀ A, IsId (SymBicatComp.compGamma H.χ K.χ H.γ K.γ A)) ∧
      ∀ A, IsId (SymBicatComp.compDelta H.χ K.χ H.δ K.δ A) := by
  unfold SymBicatComp.compOmega SymBicatComp.compGamma SymBicatComp.compDelta
  refine ⟨fun A B C => ?_, fun A => ?_, fun A => ?_⟩
  all_goals repeat' first
    | exact isId_associator _ _ _
    | exact isId_leftUnitor _
    | exact isId_refl _
    | exact isId_tensorator_left hM'' _ _ _
    | exact isId_tensorator_right hM'' _ _ _
    | exact hK.mapId_eq _
    | exact IsStrict.isId_mapComp₃ hK _ _ _
    | exact IsStrict.isId_ω hH hM' _ _ _
    | exact IsStrict.isId_ω hK hM'' _ _ _
    | exact IsStrict.isId_γ hH hM' _
    | exact IsStrict.isId_γ hK hM'' _
    | exact IsStrict.isId_δ hH hM' _
    | exact IsStrict.isId_δ hK hM'' _
    | exact IsStrict.isId_χ hK _ _
    | refine IsId.trans ?_ ?_
    | refine IsId.symm ?_
    | refine IsId.whiskerLeft _ ?_
    | refine IsId.whiskerRight ?_ _
    | refine IsId.tensorHomIso _ ?_ ?_
    | refine IsId.map₂Iso _ ?_

omit [Bicategory.Strict M'] in
/-- The tensor comparison of the composite is an identity. -/
theorem comp_χ_app (A B : M) : (SymBicatComp.compositeData H K).χ.hom.app (A, B) =
    eqToHom ((hK.tensor_obj _ _).trans (congrArg K.obj (hH.tensor_obj A B))) :=
  (congr (congrArg _ (hK.χ_app _ _)) ((congrArg K.map (hH.χ_app A B)).trans
    (IsStrict.map_eqToHom hK _))).trans (isId_eqToHomTransIso _ _).choose.symm

omit [Bicategory.Strict M'] in
/-- The unit comparison of the composite is an identity. -/
theorem comp_ι_hom : (SymBicatComp.compositeData H K).ι.hom =
    eqToHom (hK.unit_obj.trans (congrArg K.obj hH.unit_obj)) :=
  (congr (congrArg _ hK.ι_hom) ((congrArg K.map hH.ι_hom).trans
    (IsStrict.map_eqToHom hK _))).trans (isId_eqToHomTransIso _ _).choose.symm

/-- Between Gray monoids the composite of two strict homomorphisms is strict. -/
theorem isStrict_compositeData (hM' : IsGrayMonoid S' π' ν') (hM'' : IsGrayMonoid S'' π'' ν'') :
    (SymBicatComp.compositeData H K).IsStrict where
  mapId_eq a := (IsId.map₂Iso K.toPseudofunctor (hH.mapId_eq a)).trans (hK.mapId_eq _)
  mapComp_eq f g := (IsId.map₂Iso K.toPseudofunctor (hH.mapComp_eq f g)).trans (hK.mapComp_eq _ _)
  tensor_obj A B := (hK.tensor_obj _ _).trans (congrArg K.obj (hH.tensor_obj A B))
  χ_app A B := comp_χ_app hH hK A B
  χ_naturality f g := by
    refine (isTransportSquare_iff (isId_eqToIso _) (isId_eqToIso _)).2 ?_
    exact isId_pasteNat (IsStrict.isId_χ hK _ _)
      (IsStrict.isId_mapSquare hK (IsStrict.isId_χ hH f g))
  unit_obj := hK.unit_obj.trans (congrArg K.obj hH.unit_obj)
  ι_hom := comp_ι_hom hH hK
  u_eq A B := by
    refine (isTransportSquare_iff (isId_eqToIso _) (isId_eqToIso _)).2 ?_
    exact (isId_associator _ _ _).symm.trans (((IsStrict.isId_u hK _ _).whiskerRight _).trans
      ((isId_associator _ _ _).trans ((IsId.whiskerLeft _ (IsStrict.isId_mapSquare hK
        (IsStrict.isId_u hH A B))).trans (isId_associator _ _ _).symm)))
  ω_eq A B C := by
    refine (isTransportSquare_iff ?_ ?_).2
      (((isId_comp_cells hH hK hM' hM'').1 A B C).symm.trans (isId_associator _ _ _).symm)
    · exact (((isId_eqToIso _).tensorHomIso _ (isId_refl _)).trans
        (isId_tensorEqToHomLeft hM'' _ _)).whiskerRight _ |>.trans
        (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm)
    · exact (((isId_refl _).tensorHomIso _ (isId_eqToIso _)).trans
        (isId_tensorEqToHomRight hM'' _ _)).whiskerRight _ |>.trans
        (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm)
  γ_eq A := by
    refine (isTransportSquare_iff ?_ (isId_eqToIso _)).2 ((isId_rightUnitor _).trans
      (((isId_comp_cells hH hK hM' hM'').2.1 A).trans (isId_associator _ _ _).symm))
    exact (((isId_eqToIso _).tensorHomIso _ (isId_refl _)).trans
      (isId_tensorEqToHomLeft hM'' _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm)
  δ_eq A := by
    refine (isTransportSquare_iff ?_ (isId_eqToIso _)).2 ((isId_rightUnitor _).trans
      (((isId_comp_cells hH hK hM' hM'').2.2 A).symm.trans (isId_associator _ _ _).symm))
    exact (((isId_refl _).tensorHomIso _ (isId_eqToIso _)).trans
      (isId_tensorEqToHomRight hM'' _ _)).whiskerRight _ |>.trans
      (((isId_eqToIso _).whiskerLeft _).trans (isId_eqToHomTransIso _ _).symm)

end Composite

end ComplementaryLemmas.IdentityCells
