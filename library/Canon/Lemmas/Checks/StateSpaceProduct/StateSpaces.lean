/-
The state spaces of a framed field theory at products of closed manifolds.
-/
import Canon.Lemmas.Checks.StateSpaceProduct.Readings
import Canon.PrTensor.FramedFieldTheory.StateSpace
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# State spaces of products are tensor products

The value of a field theory with values in the Morita 3-category of tensor categories at a closed
2-morphism, or in the Morita 4-category of braided tensor categories at a closed 3-morphism, is an
endofunctor of the category of vector spaces. At a monoidal product of two closed cells it is the
composite of the two endofunctors, naturally.

Such an endofunctor has a vector space, its value at the field. That of a composite is the tensor
product of the two, naturally. So the vector space that a field theory assigns to a monoidal product
of closed cells of top dimension is the tensor product of those of the factors.

## Main statements

* `Checks.StateSpaceProduct.isMultiplicative_unitLoops_inv_two`,
  `Checks.StateSpaceProduct.isMultiplicative_unitLoops_inv_three`: products of closed cells of the
  target are read as composites.
* `Checks.StateSpaceProduct.isMultiplicative_valueEndofunctor_two`,
  `Checks.StateSpaceProduct.isMultiplicative_valueEndofunctor_three`: products go to composites.
* `Checks.StateSpaceProduct.nonempty_evalUnit_iso`: evaluation at the unit of a tensor category
  turns composition of bimodule endofunctors into the tensor product.
* `Checks.StateSpaceProduct.isMultiplicative_stateSpace_two`,
  `Checks.StateSpaceProduct.isMultiplicative_stateSpace_three`: the vector spaces of products.
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat PrTensor

namespace Checks.StateSpaceProduct

noncomputable section

section Composition

open Bicategory

variable {B : Type*} [Bicategory B] (a : B)

/-- Composition of the endomorphisms of an object of a bicategory, as a functor. -/
@[simps]
def compFunctor : (a ⟶ a) × (a ⟶ a) ⥤ (a ⟶ a) where
  obj p := p.1 ≫ p.2
  map {p q} s := (s.1 ▷ p.2) ≫ (q.1 ◁ s.2)
  map_id p := by simp
  map_comp r s := by simp [whisker_exchange_assoc]

/-- The identity is a right unit for composition. -/
theorem nonempty_compFunctor_rightUnitor :
    Nonempty ((𝟭 (a ⟶ a)).prod' ((Functor.const _).obj (𝟙 a)) ⋙ compFunctor a ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (fun f => ρ_ f) fun {f g} η => by
    change (η ▷ 𝟙 a ≫ g ◁ 𝟙 (𝟙 a)) ≫ (ρ_ g).hom = (ρ_ f).hom ≫ η
    simp⟩

/-- The identity is a left unit for composition. -/
theorem nonempty_compFunctor_leftUnitor :
    Nonempty (((Functor.const _).obj (𝟙 a)).prod' (𝟭 (a ⟶ a)) ⋙ compFunctor a ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (fun f => λ_ f) fun {f g} η => by
    change (𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ η) ≫ (λ_ g).hom = (λ_ f).hom ≫ η
    simp⟩

end Composition

section Tens

open Bicategory TensPresentation

variable {k : Type u} [Field k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj}

/-- Identity transformations label identities. -/
theorem homMk_three_id (P : TensPresentation k A) (g : unitBimod k ⟶ unitBimod k) :
    hoCat.homMk (P.three (𝟙 g)) = 𝟙 (hoCat.mk (P.two g)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.three_id g)).trans (hoCat.homMk_idHom _)

/-- Composites of transformations label composites. -/
theorem homMk_three_comp (P : TensPresentation k A) {g g' g'' : unitBimod k ⟶ unitBimod k}
    (η : g ⟶ g') (θ : g' ⟶ g'') :
    hoCat.homMk (P.three (η ≫ θ)) = hoCat.homMk (P.three η) ≫ hoCat.homMk (P.three θ) :=
  (BraidedDualizability.FFT.homMk_comp_of_isComposite (P.three_comp η θ)).symm

/-- The labels of the loops at the unit, as closed cells of the resolution of the target. -/
theorem labelFunctor_comp_eq_unitLoops (hP : P.IsStrictAtUnit e) :
    labelFunctor P.two P.three (homMk_three_id P) (homMk_three_comp P) ⋙
      hoCat.map (eqToHom (unitSpace_eq hP) ≫ symmMonoidalFun.loopComparison 2 (n := 1) A e) =
        unitLoops hP :=
  labelFunctor_comp (hoCat.map (eqToHom (unitSpace_eq hP) ≫
    symmMonoidalFun.loopComparison 2 (n := 1) A e)) (unitLoops hP).map_id (unitLoops hP).map_comp

/-- Composition of endofunctors labels the composition of endomorphisms of the identity. -/
theorem isNaturalComposite_two (P : TensPresentation k A) :
    TCPresentation.IsNaturalComposite
      (((A.obj (1 : ℕ)).homSpace (P.obj (BrTensCat.vect k).toTensCat)
        (P.obj (BrTensCat.vect k).toTensCat)).compFirst (P.one (unitBimod k)) (P.one (unitBimod k))
          (P.one (unitBimod k)))
      (((A.obj (1 : ℕ)).homSpace (P.obj (BrTensCat.vect k).toTensCat)
        (P.obj (BrTensCat.vect k).toTensCat)).compSecond (P.one (unitBimod k)) (P.one (unitBimod k))
          (P.one (unitBimod k)))
      (((A.obj (1 : ℕ)).homSpace (P.obj (BrTensCat.vect k).toTensCat)
        (P.obj (BrTensCat.vect k).toTensCat)).compComposite (P.one (unitBimod k))
          (P.one (unitBimod k)) (P.one (unitBimod k)))
      (T := (unitBimod k ⟶ unitBimod k) × (unitBimod k ⟶ unitBimod k)) (S := fun p q => p ⟶ q)
      (fun p => P.two p.1) (fun p => P.two p.2) (fun p => P.two ((compFunctor _).obj p))
      (fun s => P.three s.1) (fun s => P.three s.2) fun s => P.three ((compFunctor _).map s) :=
  P.two_hcomp (unitBimod k) (unitBimod k) (unitBimod k)

/-- The endomorphisms of a unit object with a given identity are those at the object `e`. -/
theorem sigma_eq_of_isUnitCellsAt
    (h : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (A.map f) (gammaBase A e l) = gammaBase A e l')
    {x : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    (hf : IsStrictAtUnit.IsUnitCellsAt A e x f) :
    (⟨(A.obj (1 : ℕ)).homSpace x x, f⟩ : Σ X : NUpleSimplicialSpace.{v} 2, X.Obj) =
      ⟨(endGamma (n := 2) A (gammaBase A e) h).obj (1 : ℕ), idFamily (n := 2) A _ h (1 : ℕ)⟩ := by
  obtain ⟨rfl, rfl⟩ := hf
  rfl

/-- A monoidal product of closed 2-morphisms of the resolution is read as the composite,
naturally. -/
theorem isMultiplicative_unitLoops_inv_two (hP : P.IsStrictAtUnit e) :
    IsMultiplicative (closedCellsGamma 2 (symmMonoidalFun.resolution A))
      (onClosedCells (unitLoops hP).inv) (compFunctor (unitBimod k)) := by
  have b {l l' : SegalGamma} (f : l ⟶ l') := objMap_map_gammaBase A e f
  have hE : endGamma (n := 1) (endGamma (n := 2) A (gammaBase A e) b) (idFamily (n := 2) A _ b)
      (objMap_idFamily (n := 2) A _ b) = loopGamma 2 (n := 1) A e :=
    (iteratedEndGamma_succ (n := 1) 1 A (gammaBase A e) b).symm
  have hL : (labelFunctor P.two P.three (homMk_three_id P) (homMk_three_comp P)).IsEquivalence :=
    isEquivalence_labelFunctor (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      ((P.complete.1.homSpace _ _).homSpace _ _)) P.two_essSurj P.three_surjective P.three_injective
  obtain ⟨V, hV, hm, hVe⟩ := exists_isMultiplicative_of_labels
    (isSymmetricMonoidal_endGamma (n := 2) (gammaBase A e) b P.symmetricMonoidal)
    (isCompleteNFoldSegal_endGamma (n := 2) (gammaBase A e) b P.complete_values)
    (idFamily (n := 2) A _ b) (objMap_idFamily (n := 2) A _ b) hE (sigma_eq_of_isUnitCellsAt b hP)
    (hid := homMk_three_id P) (hcomp := homMk_three_comp P) (m := compFunctor (unitBimod k))
    (nonempty_compFunctor_rightUnitor (unitBimod k))
    (nonempty_compFunctor_leftUnitor (unitBimod k)) (P.two_id (unitBimod k))
    (isNaturalComposite_two P)
  have iN : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  exact @isMultiplicative_onClosedCells (unitBimod k ⟶ unitBimod k) _
    (compFunctor (unitBimod k)) 2 A e P.symmetricMonoidal _ (unitSpace_eq hP) _ hL V hV hm
    (hVe (unitSpace_eq hP)) (unitLoops hP) iN (labelFunctor_comp_eq_unitLoops hP)

/-- The value of a field theory at a monoidal product of closed 2-morphisms is the composite of the
values, naturally. -/
theorem isMultiplicative_valueEndofunctor_two (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj) :
    IsMultiplicative (closedCellsGamma 2 F) (valueEndofunctor hP Z) (compFunctor (unitBimod k)) :=
  (isMultiplicative_unitLoops_inv_two hP).closedCellsValue Z

end Tens

section BrTens

open Bicategory BrTensPresentation BrTensPresentation.IsScalarValue

variable {k : Type u} [Field k] {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

variable (S) in
/-- The identity of the category of vector spaces. -/
def idEndofunctor : UnitEndofunctor S :=
  ⟨𝟙 _, S.three_id (unitTwo S).2⟩

variable (S) in
/-- Composition of the endofunctors of the category of vector spaces in `S`. -/
@[simps]
def endofunctorComp : UnitEndofunctor S × UnitEndofunctor S ⥤ UnitEndofunctor S where
  obj p := ⟨p.1.1 ≫ p.2.1, S.three_comp p.1.2 p.2.2⟩
  map {p q} s := ⟨(s.1.hom ▷ p.2.1) ≫ (q.1.1 ◁ s.2.hom)⟩
  map_id p := InducedCategory.hom_ext (by simp)
  map_comp r s := InducedCategory.hom_ext (by simp [whisker_exchange_assoc])

/-- The identity is a right unit for composition. -/
theorem nonempty_endofunctorComp_rightUnitor :
    Nonempty ((𝟭 _).prod' ((Functor.const _).obj (idEndofunctor S)) ⋙ endofunctorComp S ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (fun f => InducedCategory.isoMk (ρ_ f.1)) fun {f g} η =>
    InducedCategory.hom_ext (by
      change (η.hom ▷ 𝟙 _ ≫ g.1 ◁ 𝟙 (𝟙 _)) ≫ (ρ_ g.1).hom = (ρ_ f.1).hom ≫ η.hom
      simp)⟩

/-- The identity is a left unit for composition. -/
theorem nonempty_endofunctorComp_leftUnitor :
    Nonempty (((Functor.const _).obj (idEndofunctor S)).prod' (𝟭 _) ⋙ endofunctorComp S ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (fun f => InducedCategory.isoMk (λ_ f.1)) fun {f g} η =>
    InducedCategory.hom_ext (by
      change (𝟙 (𝟙 _) ▷ f.1 ≫ 𝟙 _ ◁ η.hom) ≫ (λ_ g.1).hom = (λ_ f.1).hom ≫ η.hom
      simp)⟩

/-- The arrow that labels a transformation of endofunctors in `S`. -/
abbrev labelFour (P : BrTensPresentation S A) {g g' : UnitEndofunctor S} (η : g ⟶ g') :=
  P.four (f := g) (g := g') η.hom

/-- Identity transformations label identities. -/
theorem homMk_four_id (P : BrTensPresentation S A) (g : UnitEndofunctor S) :
    hoCat.homMk (labelFour P (𝟙 g)) = 𝟙 (hoCat.mk (P.three g)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.four_id g)).trans (hoCat.homMk_idHom _)

/-- Composites of transformations label composites. -/
theorem homMk_four_comp (P : BrTensPresentation S A) {g g' g'' : UnitEndofunctor S}
    (η : g ⟶ g') (θ : g' ⟶ g'') :
    hoCat.homMk (labelFour P (η ≫ θ)) = hoCat.homMk (labelFour P η) ≫ hoCat.homMk (labelFour P θ) :=
  (BraidedDualizability.FFT.homMk_comp_of_isComposite (P.four_comp η.hom θ.hom)).symm

/-- The labels of the loops at the unit, as closed cells of the resolution of the target. -/
theorem labelFunctor_comp_eq_unitLoops_three (hP : IsStrictAtUnitTwo P e) :
    labelFunctor (C := UnitEndofunctor S) P.three (labelFour P) (homMk_four_id P)
        (homMk_four_comp P) ⋙
      hoCat.map (eqToHom (unitSpace_eq hP) ≫ symmMonoidalFun.loopComparison 3 (n := 1) A e) =
        unitLoops hP :=
  labelFunctor_comp (hoCat.map (eqToHom (unitSpace_eq hP) ≫
    symmMonoidalFun.loopComparison 3 (n := 1) A e)) (unitLoops hP).map_id (unitLoops hP).map_comp

/-- Composition of endofunctors labels composition of loops at the unit. -/
theorem isNaturalComposite_three (P : BrTensPresentation S A) :
    TCPresentation.IsNaturalComposite
      ((((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
        (P.one (unitOne S)) (P.one (unitOne S))).compFirst (P.two (unitTwo S)) (P.two (unitTwo S))
          (P.two (unitTwo S)))
      ((((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
        (P.one (unitOne S)) (P.one (unitOne S))).compSecond (P.two (unitTwo S)) (P.two (unitTwo S))
          (P.two (unitTwo S)))
      ((((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
        (P.one (unitOne S)) (P.one (unitOne S))).compComposite (P.two (unitTwo S))
          (P.two (unitTwo S)) (P.two (unitTwo S)))
      (T := UnitEndofunctor S × UnitEndofunctor S) (S := fun p q => p ⟶ q) (fun p => P.three p.1)
      (fun p => P.three p.2) (fun p => P.three ((endofunctorComp S).obj p))
      (fun s => labelFour P s.1) (fun s => labelFour P s.2)
      fun s => labelFour P ((endofunctorComp S).map s) := by
  obtain ⟨t, a, b, c, hinv, h⟩ := P.three_hcomp (unitTwo S) (unitTwo S) (unitTwo S)
  exact ⟨t, a, b, c, hinv, fun s => h (s.1.hom, s.2.hom)⟩

/-- The endomorphisms of a unit object, as a `Γ`-object of the values at `e`. -/
theorem sigma_eq_of_isUnitCellsAt_two
    (h : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (A.map f) (gammaBase A e l) = gammaBase A e l')
    {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f}
    (hg : IsStrictAtUnitTwo.IsUnitCellsAt A e x f g) :
    (⟨((A.obj (1 : ℕ)).homSpace x x).homSpace f f, g⟩ : Σ X : NUpleSimplicialSpace.{v} 2, X.Obj) =
      ⟨(endGamma (n := 2) (endGamma (n := 3) A (gammaBase A e) h) (idFamily (n := 3) A _ h)
          (objMap_idFamily (n := 3) A _ h)).obj (1 : ℕ),
        idFamily (n := 2) (endGamma (n := 3) A (gammaBase A e) h) (idFamily (n := 3) A _ h)
          (objMap_idFamily (n := 3) A _ h) (1 : ℕ)⟩ := by
  obtain ⟨rfl, rfl, rfl⟩ := hg
  rfl

/-- Double loops are endomorphisms of identities. -/
theorem iteratedEndGamma_two (M : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3)
    (b : ∀ l : SegalGamma, (M.obj l).Obj)
    (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l') :
    iteratedEndGamma 2 (n := 1) M b hb = endGamma (n := 1) (endGamma (n := 2) M b hb)
      (idFamily (n := 2) M b hb) (objMap_idFamily (n := 2) M b hb) :=
  iteratedEndGamma_succ (n := 1) 1 M b hb

/-- A monoidal product of closed 3-morphisms of the resolution is read as the composite,
naturally. -/
theorem isMultiplicative_unitLoops_inv_three (hP : IsStrictAtUnitTwo P e) :
    IsMultiplicative (closedCellsGamma 3 (symmMonoidalFun.resolution A))
      (onClosedCells (unitLoops hP).inv) (endofunctorComp S) := by
  have b {l l' : SegalGamma} (f : l ⟶ l') := objMap_map_gammaBase A e f
  let M : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3 := endGamma (n := 3) A (gammaBase A e) b
  let c : ∀ l, (M.obj l).Obj := idFamily (n := 3) A (gammaBase A e) b
  have hc {l l' : SegalGamma} (f : l ⟶ l') : objMap (M.map f) (c l) = c l' :=
    objMap_idFamily (n := 3) A (gammaBase A e) b f
  have h₁ : loopGamma 3 (n := 1) A e = iteratedEndGamma 2 (n := 1) M c hc :=
    iteratedEndGamma_succ (n := 1) 2 A (gammaBase A e) b
  have hE := (h₁.trans (iteratedEndGamma_two M c hc)).symm
  have hL : (labelFunctor (C := UnitEndofunctor S) P.three (labelFour P) (homMk_four_id P)
      (homMk_four_comp P)).IsEquivalence :=
    isEquivalence_labelFunctor (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (((P.complete.1.homSpace _ _).homSpace _ _).homSpace _ _)) P.three_essSurj
      (fun w => (P.four_surjective w).elim fun η hη => ⟨⟨η⟩, hη⟩)
      fun η θ h => InducedCategory.hom_ext (P.four_injective η.hom θ.hom h)
  obtain ⟨V, hV, hm, hVe⟩ := exists_isMultiplicative_of_labels
    (isSymmetricMonoidal_endGamma (n := 2) c hc
      (isSymmetricMonoidal_endGamma (n := 3) (gammaBase A e) b P.symmetricMonoidal))
    (isCompleteNFoldSegal_endGamma (n := 2) c hc
      (isCompleteNFoldSegal_endGamma (n := 3) (gammaBase A e) b P.complete_values))
    (idFamily (n := 2) M c hc) (objMap_idFamily (n := 2) M c hc) hE
    (sigma_eq_of_isUnitCellsAt_two b hP) (hid := homMk_four_id P) (hcomp := homMk_four_comp P)
    (m := endofunctorComp S) nonempty_endofunctorComp_rightUnitor
    nonempty_endofunctorComp_leftUnitor (P.three_id (unitTwo S)) (isNaturalComposite_three P)
  have iN : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  exact @isMultiplicative_onClosedCells (UnitEndofunctor S) _ (endofunctorComp S) 3 A e
    P.symmetricMonoidal _ (unitSpace_eq hP) _ hL V hV hm (hVe (unitSpace_eq hP)) (unitLoops hP) iN
    (labelFunctor_comp_eq_unitLoops_three hP)

/-- The value of a field theory at a monoidal product of closed 3-morphisms is the composite of the
values, naturally. -/
theorem isMultiplicative_valueEndofunctor_three (hP : IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    IsMultiplicative (closedCellsGamma 3 F) (valueEndofunctor hP Z) (endofunctorComp S) :=
  (isMultiplicative_unitLoops_inv_three hP).closedCellsValue Z

end BrTens

section StateSpaces

open MonoidalCategory
open scoped MonoidalLeftAction

variable {k : Type u} [Field k]

section Evaluation

open Functor.OplaxLeftLinear in
/-- The lineators of functors that commute with tensor products on the left turn their values at the
unit into tensor products, naturally. -/
theorem map_comp_lineator {C : Type*} [Category* C] [MonoidalCategory C] {F G : C ⥤ C}
    [F.OplaxLeftLinear C] [G.OplaxLeftLinear C] {θ : F ⟶ G}
    (h : ∀ c m : C, δₗ F c m ≫ (c ⊴ₗ θ.app m) = θ.app (c ⊙ₗ m) ≫ δₗ G c m) {x y : C} (f : x ⟶ y) :
    (F.map f ≫ θ.app y) ≫ G.map (ρ_ y).inv ≫ δₗ G y (𝟙_ C) =
      (F.map (ρ_ x).inv ≫ δₗ F x (𝟙_ C)) ≫ (f ⊗ₘ θ.app (𝟙_ C)) := by
  have e : F.map (f ▷ 𝟙_ C) ≫ δₗ F y (𝟙_ C) = δₗ F x (𝟙_ C) ≫ f ▷ F.obj (𝟙_ C) :=
    δₗ_naturality_left F f (𝟙_ C)
  have e' : δₗ F y (𝟙_ C) ≫ y ◁ θ.app (𝟙_ C) = θ.app (y ⊗ 𝟙_ C) ≫ δₗ G y (𝟙_ C) := h y (𝟙_ C)
  rw [Category.assoc, ← θ.naturality_assoc, ← e', ← F.map_comp_assoc, rightUnitor_inv_naturality,
    F.map_comp_assoc, reassoc_of% e, MonoidalCategory.tensorHom_def, Category.assoc]

variable (C : TensCat k)

/-- Evaluation of bimodule endofunctors of a tensor category at the unit object. -/
@[simps]
def evalUnit : (BimodCatB.regular C ⟶ BimodCatB.regular C) ⥤ C.carrier where
  obj g := g.toBimoduleFunctor.toFunctor.obj (𝟙_ C.carrier)
  map η := η.1.app (𝟙_ C.carrier)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- It turns composition into the tensor product. -/
theorem nonempty_evalUnit_iso :
    Nonempty (compFunctor (BimodCatB.regular C) ⋙ evalUnit C ≅
      (evalUnit C).prod (evalUnit C) ⋙ tensor C.carrier) :=
  ⟨NatIso.ofComponents (fun p => p.2.toBimoduleFunctor.toFunctor.mapIso (ρ_ _).symm ≪≫
    (Functor.LeftLinear.μₗIso p.2.toBimoduleFunctor.toFunctor
      ((evalUnit C).obj p.1) (𝟙_ C.carrier)).symm) fun s =>
    map_comp_lineator s.2.2.1 ((evalUnit C).map s.1)⟩

end Evaluation

section Values

variable {C D : Type*} [Category* C] [Category* D] {E : SegalGamma ⥤ NUpleSimplicialSpace.{v} 1}

/-- A functor that turns one operation into another keeps multiplicative readings. -/
theorem IsMultiplicative.comp_functor {V : hoCat (E.obj (1 : ℕ)) ⥤ C} {m : C × C ⥤ C}
    (h : IsMultiplicative E V m) {W : C ⥤ D} {m' : D × D ⥤ D}
    (hW : Nonempty (m ⋙ W ≅ W.prod W ⋙ m')) : IsMultiplicative E (V ⋙ W) m' := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := hW
  exact ⟨Functor.isoWhiskerRight i W ≪≫ Functor.isoWhiskerLeft (Functor.prod' _ _) j⟩

/-- The vector space that a field theory assigns to a monoidal product of closed 2-morphisms is the
tensor product of those of the factors, naturally. -/
theorem isMultiplicative_stateSpace_two {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj) :
    IsMultiplicative (closedCellsGamma 2 F)
      (TensPresentation.valueEndofunctor hP Z ⋙ TensPresentation.evalAtField)
      (tensor (ModuleCat.{u} k)) :=
  (isMultiplicative_valueEndofunctor_two hP Z).comp_functor
    (nonempty_evalUnit_iso (BrTensCat.vect k).toTensCat)

/-- The vector space of a composite of endofunctors in `S` is the tensor product of those of the
factors. -/
theorem nonempty_endofunctorComp_evalAtField_iso (S : SubBrTens k) :
    Nonempty (endofunctorComp S ⋙ BrTensPresentation.evalAtField ≅
      BrTensPresentation.evalAtField.prod BrTensPresentation.evalAtField ⋙
        tensor (ModuleCat.{u} k)) := by
  obtain ⟨i⟩ := nonempty_evalUnit_iso (BrTensCat.vect k).toTensCat
  let U : BrTensPresentation.UnitEndofunctor S ⥤
      (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) :=
    inducedFunctor _ ⋙ CenteredBimod.toHomFunctor _ _
  exact ⟨Functor.isoWhiskerLeft (U.prod U) i⟩

/-- The vector space that a field theory assigns to a monoidal product of closed 3-morphisms is the
tensor product of those of the factors, naturally. -/
theorem isMultiplicative_stateSpace_three {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    IsMultiplicative (closedCellsGamma 3 F)
      (BrTensPresentation.valueEndofunctor hP Z ⋙ BrTensPresentation.evalAtField)
      (tensor (ModuleCat.{u} k)) :=
  (isMultiplicative_valueEndofunctor_three hP Z).comp_functor
    (nonempty_endofunctorComp_evalAtField_iso S)

end Values

end StateSpaces

end

end Checks.StateSpaceProduct
