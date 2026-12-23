import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.Descent
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.NumberTheory.TotallyPositive
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RepresentationTheory.Coinduced

universe w v u v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

section Envelope

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] (E : EnvelopingCategory k T P)
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]
  [HasRightDual ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))] {hE : E.IsNaturalAction}

omit [Preadditive T] [MonoidalPreadditive T] [Abelian P] [MonoidalPreadditive P] in
/-- The inverse of an isomorphism `φ : A* ≅ A` of right `A`-modules is a map of right
`A`-modules. -/
theorem EnvelopingCategory.dualIso_inv_act (φ : (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ ≅ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))
    (hφ : φ.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ φ.hom) :
    φ.inv ▷ _ ≫ dualRightAction MonObj.mul = MonObj.mul ≫ φ.inv := by
  rw [← cancel_mono φ.hom, Category.assoc, ← hφ, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Unimodular case: if `D ⊠ 1 ≅ 1`, an `A`-module isomorphism `φ : A* ≅ A` makes `D` the dual
distinguished object.
Catalogue: qt-def-the-object-d-of-a-finite-tensor-category-distinguished-objec. -/
theorem EnvelopingCategory.DualDistinguishedObject.exists_of_dualIso
    (φ : (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ ≅ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))
    (hφ : φ.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ φ.hom) (D : T)
    (e : (E.tensor.obj D).obj (𝟙_ T) ≅ 𝟙_ P) :
    ∃ X : E.DualDistinguishedObject hE, X.obj = D := by
  refine ⟨⟨D, whiskerRightIso e _ ≪≫ λ_ _ ≪≫ φ.symm, ?_⟩, rfl⟩
  have hφ := EnvelopingCategory.dualIso_inv_act φ hφ
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc,
    hφ, leftUnitor_whiskerRight, associator_naturality_left_assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc]

/-- The dual distinguished object is determined only up to isomorphism: any `D' ≅ D` carries the
structure too.
Catalogue: qt-def-the-object-d-of-a-finite-tensor-category-distinguished-objec. -/
theorem EnvelopingCategory.DualDistinguishedObject.exists_of_iso
    (X : E.DualDistinguishedObject hE) {D' : T} (e : D' ≅ X.obj) :
    ∃ Y : E.DualDistinguishedObject hE, Y.obj = D' := by
  refine ⟨⟨D', whiskerRightIso ((E.tensor.mapIso e).app (𝟙_ T)) _ ≪≫ X.iso, ?_⟩, rfl⟩
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc, X.iso_hom_act,
    associator_naturality_left_assoc, whisker_exchange_assoc]

/-- Conversely, a dual distinguished object with `D ⊠ 1 ≅ 1` gives an `A`-module isomorphism
`A* ≅ A`: it exists exactly in the unimodular case. -/
theorem EnvelopingCategory.DualDistinguishedObject.exists_dualIso
    (X : E.DualDistinguishedObject hE) (e : (E.tensor.obj X.obj).obj (𝟙_ T) ≅ 𝟙_ P) :
    ∃ φ : (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ ≅ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)),
      φ.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ φ.hom := by
  refine ⟨X.iso.symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _, ?_⟩
  rw [← cancel_epi (X.iso.hom ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))), reassoc_of% X.iso_hom_act]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc,
    leftUnitor_whiskerRight, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]

end Envelope

section EnvelopeUniqueness

open MonoidalCategory.MonoidalLeftAction

open scoped RightMod

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {E : EnvelopingCategory k T P}
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]
  {hE : E.IsNaturalAction}

attribute [local instance] internalHomModFunctorLeftLinear

/-- An isomorphism of free right modules that commutes with the multiplications of `A`, in the
category of right `A`-modules. -/
noncomputable def freeModIsoOf {X Y : P}
    (g : X ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≅ Y ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))
    (hg : g.hom ▷ _ ≫ (α_ _ _ _).hom ≫ Y ◁ MonObj.mul =
      (α_ _ _ _).hom ≫ X ◁ MonObj.mul ≫ g.hom) :
    X ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≅
      Y ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) where
  hom := RightMod.homMk g.hom ((Category.assoc _ _ _).trans hg.symm)
  inv := RightMod.homMk g.inv (by
    have h : g.inv ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫ ((α_ _ _ _).hom ≫ X ◁ MonObj.mul) =
        ((α_ _ _ _).hom ≫ Y ◁ MonObj.mul) ≫ g.inv := by
      rw [← cancel_epi (g.hom ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))), hom_inv_whiskerRight_assoc,
        Category.assoc, reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
    exact h.symm)
  hom_inv_id := by
    ext
    exact g.hom_inv_id
  inv_hom_id := by
    ext
    exact g.inv_hom_id

/-- The dual distinguished object is unique up to isomorphism. -/
theorem EnvelopingCategory.DualDistinguishedObject.nonempty_obj_iso
    (X Y : E.DualDistinguishedObject hE) : Nonempty (X.obj ≅ Y.obj) := by
  obtain ⟨φ, -⟩ := hE.2
  refine ⟨EnvelopingCategory.descendIso φ (freeModIsoOf (X.iso ≪≫ Y.iso.symm) ?_)⟩
  rw [← cancel_mono Y.iso.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, ← Y.iso_hom_act,
    inv_hom_whiskerRight_assoc, X.iso_hom_act, Iso.inv_hom_id, Category.comp_id]

/-- Two `A`-module isomorphisms `A* ≅ A` differ by an automorphism of the unit. -/
theorem EnvelopingCategory.IsNaturalAction.exists_unit_iso (hE : E.IsNaturalAction)
    (φ ψ : (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ ≅ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))
    (hφ : φ.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ φ.hom)
    (hψ : ψ.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ ψ.hom)
    (e : (E.tensor.obj (𝟙_ T)).obj (𝟙_ T) ≅ 𝟙_ P) :
    ∃ a : 𝟙_ T ≅ 𝟙_ T, ψ.hom =
      φ.hom ≫ (whiskerRightIso e _ ≪≫ λ_ _).inv ≫
        (E.tensor.map a.hom).app (𝟙_ T) ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
          (whiskerRightIso e _ ≪≫ λ_ _).hom := by
  obtain ⟨φ₀, -⟩ := hE.2
  let c : (E.tensor.obj (𝟙_ T)).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≅
      ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) := whiskerRightIso e _ ≪≫ λ_ _
  have hc : c.hom ▷ _ ≫ MonObj.mul = (α_ _ _ _).hom ≫ _ ◁ MonObj.mul ≫ c.hom := by
    simp only [c, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc,
      leftUnitor_whiskerRight, associator_naturality_left_assoc, whisker_exchange_assoc,
      leftUnitor_naturality]
  let g := c ≪≫ φ.symm ≪≫ ψ ≪≫ c.symm
  have hg : g.hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ MonObj.mul =
      (α_ _ _ _).hom ≫ _ ◁ MonObj.mul ≫ g.hom := by
    rw [← cancel_mono c.hom]
    simp only [g, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, ← hc,
      inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hψ, ← Category.assoc (φ.inv ▷ _),
      EnvelopingCategory.dualIso_inv_act φ hφ, Category.assoc, reassoc_of% hc]
  refine ⟨EnvelopingCategory.descendIso φ₀ (freeModIsoOf g hg), ?_⟩
  have h : (E.tensor.map (EnvelopingCategory.descendIso φ₀ (freeModIsoOf g hg)).hom).app (𝟙_ T) ▷
      ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) = g.hom :=
    congrArg Mod.Hom.hom (EnvelopingCategory.descend_spec φ₀ (freeModIsoOf g hg).hom)
  rw [h]
  change _ = φ.hom ≫ c.inv ≫ g.hom ≫ c.hom
  simp only [g, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]

end EnvelopeUniqueness

section Represent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `A(0) = 1`: the unit represents `Hom_C(-, 1)`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem Functor.HomToUnitRepresentation.exists_obj_unit :
    ∃ R : (𝟭 C).HomToUnitRepresentation, R.obj = 𝟙_ C :=
  ⟨⟨𝟙_ C, Functor.RepresentableBy.yoneda (𝟙_ C)⟩, rfl⟩

/-- `A(n)` is unique up to isomorphism.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem Functor.HomToUnitRepresentation.nonempty_iso {Q : Type u₁} [Category.{v} Q] {mult : Q ⥤ C}
    (R S : mult.HomToUnitRepresentation) : Nonempty (R.obj ≅ S.obj) :=
  ⟨R.representableBy.uniqueUpToIso S.representableBy⟩

end Represent

section RepresentTower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C]

/-- `A(0)` is the unit, carried to `C^{⊠1}`: `A(0) ≅ e⁻¹(1)` for `e : C^{⊠1} ≌ C`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem DelignePowerTower.HomToUnitObject.nonempty_iso_zero (T : DelignePowerTower k C)
    (R : T.HomToUnitObject 0) : Nonempty (R.obj ≅ T.base.inverse.obj (𝟙_ C)) :=
  ⟨R.representableBy.uniqueUpToIso ((T.base.toAdjunction.representableBy (𝟙_ C)).ofIso
    (Functor.isoWhiskerRight (NatIso.op T.mult_zero) (yoneda.obj (𝟙_ C))))⟩

/-- `⊗¹ A(0) ≅ 1`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem DelignePowerTower.HomToUnitObject.nonempty_mult_obj_iso_unit (T : DelignePowerTower k C)
    (R : T.HomToUnitObject 0) : Nonempty ((T.mult 0).obj R.obj ≅ 𝟙_ C) :=
  (DelignePowerTower.HomToUnitObject.nonempty_iso_zero T R).map fun e =>
    (T.mult 0).mapIso e ≪≫ T.mult_zero.app _ ≪≫ T.base.counitIso.app (𝟙_ C)

/-- On pure tensors, `A(1)` represents `X ⊠ Y ↦ Hom_C(X ⊗ Y, 1)`:
`Hom(X ⊠ Y, A(1)) ≃ Hom_C(e X ⊗ Y, 1)` for `e : C^{⊠1} ≌ C`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem DelignePowerTower.HomToUnitObject.nonempty_homEquiv_one (T : DelignePowerTower k C)
    (R : T.HomToUnitObject 1) (X : T.Pow 0) (Y : C) :
    Nonempty ((((T.step 0).tensor.obj X).obj Y ⟶ R.obj) ≃ (T.base.functor.obj X ⊗ Y ⟶ 𝟙_ C)) :=
  ⟨R.representableBy.homEquiv.trans (Iso.homCongr
    (((T.mult_succ 0).app X).app Y ≪≫ whiskerRightIso (T.mult_zero.app X) Y) (Iso.refl _))⟩

/-- For `C = ModuleCat ℚ` (all vector spaces; no tower shown), every `A(0)` of every Deligne
power tower has `⊗¹ A(0) ≅ ℚ`; a free functor `mult` (the zero functor, with `A(0) = 0`) gives
`mult A(0) = 0`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem DelignePowerTower.HomToUnitObject.vec_mult_obj_iso_unit :
    ∀ (T : DelignePowerTower ℚ (ModuleCat.{0} ℚ)) (R : T.HomToUnitObject 0),
      Nonempty ((T.mult 0).obj R.obj ≅ 𝟙_ (ModuleCat.{0} ℚ)) :=
  fun T R => ⟨(T.mult 0).mapIso (R.representableBy.uniqueUpToIso
    ((T.base.toAdjunction.representableBy (𝟙_ _)).ofIso
      (Functor.isoWhiskerRight (NatIso.op T.mult_zero) (yoneda.obj (𝟙_ _))))) ≪≫
    T.mult_zero.app _ ≪≫ T.base.counitIso.app (𝟙_ _)⟩

end RepresentTower

section Hochschild

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

/-- The unit `η : 1 ⟶ A` is a Hochschild 0-cocycle: `d⁰η = 0` (`x·1 - 1·x = 0`).
Catalogue: qt-con-hochschild-complex-of-the-canonical-algebra-a. -/
theorem MonObj.hochschildDifferential_zero_one (A : D) [MonObj A] :
    MonObj.hochschildDifferential A 0 MonObj.one = 0 := by
  show (A ◁ MonObj.one ≫ MonObj.mul : A ⊗ 𝟙_ D ⟶ A) +
      (∑ i : Fin 0, (-1 : ℤ) ^ (i.val + 1) • (MonObj.hochschildFace A 0 i ≫ MonObj.one) :
        A ⊗ 𝟙_ D ⟶ A) +
      (-1 : ℤ) ^ (0 + 1) • ((((ρ_ A).hom ≫ (λ_ A).inv) ≫ MonObj.one ▷ A ≫ MonObj.mul :
        A ⊗ 𝟙_ D ⟶ A)) = 0
  rw [Fin.sum_univ_zero, add_zero, MonObj.mul_one, MonObj.one_mul]
  simp

/-- The identity 1-cochain `ρ : A ⊗ 1 ⟶ A` has `d¹(id)(x, y) = xy - xy + xy = xy`.
Catalogue: qt-con-hochschild-complex-of-the-canonical-algebra-a. -/
theorem MonObj.hochschildDifferential_one_rightUnitor (A : D) [MonObj A] :
    MonObj.hochschildDifferential A 1 (ρ_ A).hom =
      (A ◁ (ρ_ A).hom ≫ MonObj.mul : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) := by
  have h1 : ((α_ A A (𝟙_ D)).inv ≫ MonObj.mul ▷ 𝟙_ D) ≫ (ρ_ A).hom =
      A ◁ (ρ_ A).hom ≫ MonObj.mul := by
    rw [Category.assoc, rightUnitor_naturality, whiskerLeft_rightUnitor, Category.assoc]
  have h2 : (A ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ A (𝟙_ D) A).inv) ≫ (ρ_ A).hom ▷ A ≫
      MonObj.mul = A ◁ (ρ_ A).hom ≫ MonObj.mul := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, triangle_assoc_comp_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  show (A ◁ (ρ_ A).hom ≫ MonObj.mul : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) +
      (∑ i : Fin 1, (-1 : ℤ) ^ (i.val + 1) • (MonObj.hochschildFace A 1 i ≫ (ρ_ A).hom) :
        A ⊗ (A ⊗ 𝟙_ D) ⟶ A) +
      (-1 : ℤ) ^ (1 + 1) • ((A ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ A (𝟙_ D) A).inv) ≫
        (ρ_ A).hom ▷ A ≫ MonObj.mul : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) = _
  have hs := Fin.sum_univ_one (fun i : Fin 1 =>
    ((-1 : ℤ) ^ (i.val + 1) • (MonObj.hochschildFace A 1 i ≫ (ρ_ A).hom) : A ⊗ (A ⊗ 𝟙_ D) ⟶ A))
  first | simp only [Fin.sum_univ_one] | rw [hs] | erw [Fin.sum_univ_one]
  show (A ◁ (ρ_ A).hom ≫ MonObj.mul : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) +
      (-1 : ℤ) ^ ((0 : Fin 1).val + 1) •
        (((α_ A A (𝟙_ D)).inv ≫ MonObj.mul ▷ 𝟙_ D) ≫ (ρ_ A).hom : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) +
      (-1 : ℤ) ^ (1 + 1) • ((A ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ A (𝟙_ D) A).inv) ≫
        (ρ_ A).hom ▷ A ≫ MonObj.mul : A ⊗ (A ⊗ 𝟙_ D) ⟶ A) = _
  rw [h1, h2]
  simp

end Hochschild

/-- For a `k`-algebra, `d¹` of the identity cochain is the multiplication `x ⊗ y ↦ xy`.
Catalogue: qt-con-hochschild-complex. -/
theorem _root_.AlgCat.hochschildDifferential_one_rightUnitor {k : Type u} [CommRing k]
    (A : AlgCat.{u} k) :
    AlgCat.hochschildDifferential A 1 (ρ_ (ModuleCat.of k A)).hom =
      (ModuleCat.of k A ◁ (ρ_ (ModuleCat.of k A)).hom ≫ ModuleCat.ofHom (LinearMap.mul' k A) :
        ModuleCat.of k A ⊗ (ModuleCat.of k A ⊗ 𝟙_ (ModuleCat k)) ⟶ ModuleCat.of k A) :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj A
  MonObj.hochschildDifferential_one_rightUnitor (ModuleCat.of k A)

/-- For a `k`-algebra, the unit is a 0-cocycle.
Catalogue: qt-con-hochschild-complex. -/
theorem _root_.AlgCat.hochschildDifferential_zero_unit {k : Type u} [CommRing k]
    (A : AlgCat.{u} k) :
    AlgCat.hochschildDifferential A 0 (ModuleCat.ofHom (Algebra.linearMap k A)) = 0 :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj A
  MonObj.hochschildDifferential_zero_one (ModuleCat.of k A)

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] {g : ∀ X : C, X ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ}

/-- The negative `-e` of an isomorphism `e`. -/
def negIsoHelper {X Y : C} (e : X ≅ Y) : X ≅ Y where
  hom := -e.hom
  inv := -e.inv
  hom_inv_id := by rw [Preadditive.neg_comp_neg, e.hom_inv_id]
  inv_hom_id := by rw [Preadditive.neg_comp_neg, e.inv_hom_id]

omit [RightRigidCategory C] in
lemma neg_whiskerRight_aux {X Y : C} (f : X ⟶ Y) (Z : C) : (-f) ▷ Z = -(f ▷ Z) :=
  (tensorRight Z).map_neg

omit [RightRigidCategory C] in
lemma whiskerLeft_neg_aux (Z : C) {X Y : C} (f : X ⟶ Y) : Z ◁ (-f) = -(Z ◁ f) :=
  (tensorLeft Z).map_neg

lemma rightAdjointMate_neg_aux {X Y : C} (f : X ⟶ Y) : (-f)ᘁ = -(fᘁ) := by
  simp only [rightAdjointMate, neg_whiskerRight_aux, whiskerLeft_neg_aux, Preadditive.comp_neg,
    Preadditive.neg_comp]

section Pivotalization

variable {G : ∀ X : C, X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ}

/-- The sign-flipped lift `(X, -f)` of an object `(X, f)` of the pivotalization. -/
def MonoidalCategory.Pivotalization.negObj (X : Pivotalization C G) : Pivotalization C G :=
  ⟨X.obj, negIsoHelper X.pivot, by
    simp only [negIsoHelper, rightAdjointMate_neg_aux, Preadditive.neg_comp_neg, X.pivot_sq]⟩

/-- `(X, f)` and `(X, -f)` are distinct objects of `C̃`: the identity of `X` is a morphism
`(X, f) ⟶ (X, -f)` only if `2f = 0`.
Catalogue: qt-def-pivotalization. -/
theorem MonoidalCategory.Pivotalization.pivot_hom_add_self_of_id (X : Pivotalization C G)
    (φ : X ⟶ X.negObj) (hφ : φ.1 = 𝟙 X.obj) : X.pivot.hom + X.pivot.hom = 0 := by
  have h := φ.2
  rw [hφ] at h
  change 𝟙 X.obj ≫ (-X.pivot.hom) = X.pivot.hom ≫ ((𝟙 X.obj)ᘁ)ᘁ at h
  rw [Category.id_comp, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id] at h
  nth_rewrite 2 [← h]
  exact add_neg_cancel _

/-- The square roots of `g_X` come in sign pairs: with `(X, f)`, `(X, -f)` satisfies the law of
an object of `C̃`.
Catalogue: qt-def-pivotalization. -/
theorem MonoidalCategory.Pivotalization.neg_pivot_hom_comp (X : Pivotalization C G) :
    (-X.pivot.hom) ≫ ((-X.pivot.hom)ᘁ)ᘁ = (G X.obj).hom := by
  rw [rightAdjointMate_neg_aux, rightAdjointMate_neg_aux, Preadditive.neg_comp_neg, X.pivot_sq]

end Pivotalization

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A natural square root `a` of `g` gives objects `(X, a_X)` of the pivotalization.
Catalogue: qt-def-square-root-of-the-canonical-double-dual-isomorphism-candida. -/
theorem MonoidalCategory.DoubleDualSqrt.app_hom_comp (a : DoubleDualSqrt g) (X : C) :
    (a.app X).hom ≫ ((a.app X).homᘁ)ᘁ = g X := by
  rw [← a.naturality, a.sq]

/-- The square root `-a`. -/
def MonoidalCategory.DoubleDualSqrt.negSqrt (a : DoubleDualSqrt g) : DoubleDualSqrt g where
  app X := negIsoHelper (a.app X)
  naturality f := by
    simp only [negIsoHelper, Preadditive.comp_neg, Preadditive.neg_comp, a.naturality]
  sq X := by simp only [negIsoHelper, Preadditive.neg_comp_neg, a.sq]

/-- `-a` is not tensor when `a` is: `β_{XY}(-a) = -β_{XY}(a)`.
Catalogue: qt-def-square-root-of-the-canonical-double-dual-isomorphism-candida. -/
theorem MonoidalCategory.DoubleDualSqrt.tensorDefect_negSqrt (a : DoubleDualSqrt g) (X Y : C) :
    a.negSqrt.tensorDefect X Y = -a.tensorDefect X Y := by
  simp only [tensorDefect, negSqrt, negIsoHelper, tensorHom_def, neg_whiskerRight_aux,
    whiskerLeft_neg_aux, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, neg_neg]

/-- `d_X` is linear in `a`: `d_X(-a) = -d_X(a)`.
Catalogue: qt-not-dimension-function-associated-to-a-square-root-of-the-canoni. -/
theorem MonoidalCategory.DoubleDualSqrt.dim_negSqrt (a : DoubleDualSqrt g) (X : C) :
    a.negSqrt.dim X = -a.dim X := by
  simp only [dim, negSqrt, negIsoHelper, neg_whiskerRight_aux, Preadditive.neg_comp,
    Preadditive.comp_neg]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- `d_X` is an isomorphism invariant: `X ≅ Y` gives `d_Y = d_X`.
Catalogue: qt-not-dimension-function-associated-to-a-square-root-of-the-canoni. -/
theorem MonoidalCategory.DoubleDualSqrt.dim_eq_of_iso (a : DoubleDualSqrt g) {X Y : C}
    (φ : X ≅ Y) : a.dim Y = a.dim X := by
  have hY : (a.app Y).hom = φ.inv ≫ (a.app X).hom ≫ (φ.homᘁ)ᘁ := by
    rw [← a.naturality, Iso.inv_hom_id_assoc]
  rw [dim, dim, hY]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

/-- Degenerate case: a zero object has dimension `0`.
Catalogue: qt-not-dimension-function-associated-to-a-square-root-of-the-canoni. -/
theorem MonoidalCategory.DoubleDualSqrt.dim_eq_zero_of_isZero (a : DoubleDualSqrt g) {X : C}
    (hX : Limits.IsZero X) : a.dim X = 0 := by
  rw [dim, hX.eq_of_src (a.app X).hom 0]
  simp

end Duals

section Degenerate

noncomputable section

open Limits ZeroObject

namespace Distinguished.Degenerate

/-- The zero abelian category, modules over the zero ring. -/
abbrev ZeroCat : Type 1 := ModuleCat.{0} PUnit.{1}

/-- Every object of `ZeroCat` is zero. -/
theorem isZero (X : ZeroCat) : IsZero X :=
  have : Subsingleton X := Module.subsingleton PUnit.{1} X
  ModuleCat.isZero_of_subsingleton X

scoped instance (X Y : ZeroCat) : Subsingleton (X ⟶ Y) := ⟨(isZero X).eq_of_src⟩

scoped instance : Linear ℚ ZeroCat where
  homModule _ _ :=
    { smul _ f := f
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := Subsingleton.elim _ _
      smul_add _ _ _ := Subsingleton.elim _ _
      add_smul _ _ _ := Subsingleton.elim _ _
      zero_smul _ := Subsingleton.elim _ _ }
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

scoped instance : MonoidalLinear ℚ ZeroCat where
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ _ _ := Subsingleton.elim _ _

scoped instance (X : ZeroCat) : ExactPairing X X where
  coevaluation' := (isZero _).to_ _
  evaluation' := (isZero _).to_ _
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

scoped instance : RightRigidCategory ZeroCat where
  rightDual X := ⟨X⟩

/-- Every endofunctor of `ZeroCat` is left adjoint to a constant functor. -/
def adjConst (F : ZeroCat ⥤ ZeroCat) :
    F ⊣ (Functor.const ZeroCat).obj (ModuleCat.of PUnit.{1} PUnit.{1}) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ := equivOfSubsingletonOfSubsingleton (fun _ => (isZero _).to_ _)
        (fun _ => (isZero _).to_ _)
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- Every endofunctor of `ZeroCat` is right exact `ℚ`-linear. -/
theorem isRightExactLinear_self (F : ZeroCat ⥤ ZeroCat) : F.IsRightExactLinear ℚ := by
  have : F.IsLeftAdjoint := (adjConst F).isLeftAdjoint
  exact ⟨⟨fun {_ _ _ _} => Subsingleton.elim _ _⟩, ⟨fun {_ _} _ _ => Subsingleton.elim _ _⟩,
    inferInstance⟩

scoped instance : MonoidalLeftAction.HasInternalHom ZeroCat ZeroCat where
  isLeftAdjoint_actionRight _ := (adjConst _).isLeftAdjoint

/-- Functor categories into `ZeroCat`-like targets have at most one morphism. -/
theorem fun_subsingleton {X : Type*} [Category X] {Z : Type*} [Category Z]
    (hs : ∀ z z' : Z, Subsingleton (z ⟶ z')) (F G : X ⥤ Z) : Subsingleton (F ⟶ G) :=
  ⟨fun _ _ => NatTrans.ext (funext fun _ => (hs _ _).elim _ _)⟩

/-- ... and at least one. -/
theorem fun_nonempty {X : Type*} [Category X] {Z : Type*} [Category Z]
    (hs : ∀ z z' : Z, Subsingleton (z ⟶ z')) (hn : ∀ z z' : Z, Nonempty (z ⟶ z'))
    (F G : X ⥤ Z) : Nonempty (F ⟶ G) :=
  ⟨{ app _ := (hn _ _).some
     naturality _ _ _ := (hs _ _).elim _ _ }⟩

/-- In a category with exactly one morphism between any two objects, any two objects are
isomorphic. -/
def contrIso {X : Type*} [Category X] (hs : ∀ x y : X, Subsingleton (x ⟶ y))
    (hn : ∀ x y : X, Nonempty (x ⟶ y)) (x y : X) : x ≅ y where
  hom := (hn x y).some
  inv := (hn y x).some
  hom_inv_id := (hs _ _).elim _ _
  inv_hom_id := (hs _ _).elim _ _

theorem zeroCat_nonempty (X Y : ZeroCat) : Nonempty (X ⟶ Y) := ⟨(isZero X).to_ Y⟩

/-- `ZeroCat` is its own Deligne square: `⊠ = ⊗`. -/
def deligne : DeligneTensorProduct ℚ ZeroCat ZeroCat ZeroCat where
  tensor := curriedTensor ZeroCat
  tensor_left _ := isRightExactLinear_self _
  tensor_right _ := isRightExactLinear_self _
  essSurj A _ _ _ F hF _ := by
    have hz : ∀ X Y, IsZero ((F.obj X).obj Y) := fun X Y => by
      obtain ⟨_, -, -⟩ := hF X
      exact (F.obj X).map_isZero (isZero Y)
    refine ⟨(Functor.const ZeroCat).obj 0, ?_,
      ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => (isZero_zero A).iso (hz X Y))
        (fun _ => (isZero_zero A).eq_of_src _ _))
        (fun _ => by ext; exact (isZero_zero A).eq_of_src _ _)⟩⟩
    have hs : ∀ (X : ZeroCat) (Y : A), Subsingleton
        (((Functor.const ZeroCat).obj (0 : A)).obj X ⟶ Y) := fun _ _ => ⟨(isZero_zero A).eq_of_src⟩
    let adj : (Functor.const ZeroCat).obj (0 : A) ⊣
        (Functor.const A).obj (ModuleCat.of PUnit.{1} PUnit.{1}) :=
      Adjunction.mkOfHomEquiv
        { homEquiv X Y := @equivOfSubsingletonOfSubsingleton _ _ (hs X Y) inferInstance
            (fun _ => (isZero _).to_ _) (fun _ => (isZero_zero A).to_ _)
          homEquiv_naturality_left_symm _ _ := (hs _ _).elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }
    have : ((Functor.const ZeroCat).obj (0 : A)).IsLeftAdjoint := adj.isLeftAdjoint
    exact ⟨⟨fun {_ _ _ _} => (isZero_zero A).eq_of_src _ _⟩,
      ⟨fun {_ _} _ _ => (isZero_zero A).eq_of_src _ _⟩, inferInstance⟩
  fullyFaithful A _ _ _ G G' hG _ := by
    obtain ⟨_, -, -⟩ := hG
    have hz : ∀ X, IsZero (G.obj X) := fun X => G.map_isZero (isZero X)
    let η₀ : G ⟶ G' :=
      { app X := (hz X).to_ _
        naturality _ _ _ := (hz _).eq_of_src _ _ }
    refine ⟨fun η η' _ => ?_, fun t => ⟨η₀, ?_⟩⟩
    · ext X; exact (hz X).eq_of_src _ _
    · ext X Y; exact (hz _).eq_of_src _ _

/-- The degenerate enveloping category `ZeroCat^e = ZeroCat`. -/
def enveloping : EnvelopingCategory ℚ ZeroCat ZeroCat where
  toDeligneTensorProduct := deligne
  tensorMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := (isZero _).iso (isZero _)
      μIso _ _ := (isZero _).iso (isZero _)
      μIso_hom_natural_left _ _ := Subsingleton.elim _ _
      μIso_hom_natural_right _ _ := Subsingleton.elim _ _
      associativity _ _ _ := Subsingleton.elim _ _
      left_unitality _ := Subsingleton.elim _ _
      right_unitality _ := Subsingleton.elim _ _ }
  tensorLeft_rightExact _ := isRightExactLinear_self _
  tensorRight_rightExact _ := isRightExactLinear_self _

/-- The action of the zero category on itself is the tensoring on the two sides. -/
theorem isNaturalAction : enveloping.IsNaturalAction :=
  ⟨fun _ => isRightExactLinear_self _,
    NatIso.ofComponents
      (fun _ => NatIso.ofComponents
        (fun _ => NatIso.ofComponents (fun _ => (isZero _).iso (isZero _))
          fun _ => (isZero _).eq_of_src _ _)
        fun _ => NatTrans.ext (funext fun _ => (isZero _).eq_of_src _ _))
      fun _ => NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
        (isZero _).eq_of_src _ _)),
    fun _ _ _ _ _ => (isZero _).eq_of_src _ _, fun _ => (isZero _).eq_of_src _ _⟩

end Distinguished.Degenerate

open Distinguished.Degenerate in
/-- Degenerate case: the zero object `D = 0` of the zero category `T = 0` (with `P = T^e = 0`),
`(0 ⊠ 1) ⊗ A ≅ A*` between zero objects. Shows the fields jointly satisfiable; clears nothing.
Catalogue: qt-def-the-object-d-of-a-finite-tensor-category-distinguished-objec. -/
def EnvelopingCategory.dualDistinguishedObjectZero :
    EnvelopingCategory.DualDistinguishedObject enveloping isNaturalAction where
  obj := 0
  iso := (isZero _).iso (isZero _)
  iso_hom_act := Subsingleton.elim _ _

end

end Degenerate

end CategoryTheory

open scoped ComplexOrder in
/-- `1 ∈ ℚ` is totally positive.
Catalogue: qt-def-totally-positive-algebraic-number. -/
theorem isTotallyPositive_one_rat : IsTotallyPositive (1 : ℚ) := by
  refine ⟨one_mem _, fun i => ?_⟩
  show (0 : ℂ) < i 1
  rw [map_one, ← Complex.ofReal_one]
  exact Complex.zero_lt_real.mpr one_pos

open scoped ComplexOrder in
/-- `0 ∈ ℚ` is not totally positive (`i(0) = 0` is not `> 0`).
Catalogue: qt-def-totally-positive-algebraic-number. -/
theorem not_isTotallyPositive_zero_rat : ¬ IsTotallyPositive (0 : ℚ) := by
  rintro ⟨h, hi⟩
  have := hi ((Rat.castHom ℂ).comp (algebraicClosure ℚ ℚ).val.toRingHom)
  have h0 : ((Rat.castHom ℂ).comp (algebraicClosure ℚ ℚ).val.toRingHom) ⟨0, h⟩ = 0 := map_zero _
  exact lt_irrefl (0 : ℂ) (lt_of_lt_of_eq this h0)

open Polynomial in
open scoped ComplexOrder in
/-- `√2 ∈ ℝ` is positive but not totally positive: some embedding `ℚ̄ ∩ ℝ → ℂ` sends it to its
conjugate `-√2` (a root of its minimal polynomial `X² - 2`), so ⸢every embedding⸣ is not "some
embedding".
Catalogue: qt-def-totally-positive-algebraic-number. -/
theorem not_isTotallyPositive_sqrt_two : ¬ IsTotallyPositive (Real.sqrt 2 : ℝ) := by
  rintro ⟨h, hi⟩
  have hirr : Irreducible (X ^ 2 - C (2 : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => irrational_sqrt_two ⟨|b|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb, Rat.cast_ofNat]
  have hmin : X ^ 2 - C (2 : ℚ) = minpoly ℚ (⟨√2, h⟩ : algebraicClosure ℚ ℝ) := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ two_ne_zero)
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    refine Subtype.ext ?_
    simp only [IntermediateField.coe_pow, Real.sq_sqrt zero_le_two]
    exact (map_ofNat (algebraMap ℚ ℝ) 2).symm
  have hroot : -((√2 : ℝ) : ℂ) ∈ (minpoly ℚ (⟨√2, h⟩ : algebraicClosure ℚ ℝ)).rootSet ℂ := by
    rw [← hmin, mem_rootSet]
    refine ⟨X_pow_sub_C_ne_zero two_pos _, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt zero_le_two]
    simp
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℝ) := by
    convert algebraicClosure.isAlgebraic ℚ ℝ <;> rfl
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hroot
  obtain ⟨ψ, hψ⟩ := hroot
  have hpos := hi ψ.toRingHom
  change (0 : ℂ) < ψ ⟨√2, h⟩ at hpos
  rw [show ψ ⟨√2, h⟩ = -((√2 : ℝ) : ℂ) from hψ, ← Complex.ofReal_neg, Complex.zero_lt_real] at hpos
  exact absurd hpos (not_lt.mpr (neg_nonpos.mpr (Real.sqrt_nonneg 2)))

namespace CategoryTheory.Distinguished.VecWitness

open MonoidalCategory

noncomputable section

/-- In `Vec_ℚ` the right dual `fᘁ : Yᘁ ⟶ Xᘁ` is the transpose `φ ↦ φ ∘ f`. -/
theorem rightAdjointMate_apply {X Y : FGModuleCat ℚ} (f : X ⟶ Y) (φ : Module.Dual ℚ Y) (x : X) :
    (show Module.Dual ℚ X from (fᘁ).hom.hom φ) x = φ (f.hom.hom x) :=
  congrArg (fun g => g.hom.hom (φ ⊗ₜ[ℚ] x)) (rightAdjointMate_comp_evaluation f)

/-- The canonical evaluation isomorphism `a_X : X ≅ X**`, `x ↦ (φ ↦ φ x)`. -/
def evalIso (X : FGModuleCat ℚ) : X ≅ (Xᘁ)ᘁ :=
  (Module.evalEquiv ℚ X).toFGModuleCatIso

/-- The canonical isomorphism `g_X = a_{X**} ∘ a_X : X ⟶ X****` of `Vec_ℚ`. -/
def canonicalG (X : FGModuleCat ℚ) : X ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ :=
  (evalIso X).hom ≫ (evalIso ((Xᘁ)ᘁ)).hom

/-- `a` is natural: `a_Y ∘ f = f** ∘ a_X`. -/
theorem evalIso_naturality {X Y : FGModuleCat ℚ} (f : X ⟶ Y) :
    f ≫ (evalIso Y).hom = (evalIso X).hom ≫ (fᘁ)ᘁ := by
  ext x
  refine LinearMap.ext fun ψ => ?_
  exact ((rightAdjointMate_apply f ψ x).symm.trans
    (rightAdjointMate_apply (fᘁ) (Module.Dual.eval ℚ X x) ψ).symm)

/-- `Vec_ℚ = FGModuleCat ℚ = Rep(ℚ)`, finite-dimensional rational vector spaces. -/
abbrev V := FGModuleCat.{0} ℚ

/-- The scalar of an endomorphism of the unit. -/
def scal (c : 𝟙_ V ⟶ 𝟙_ V) : ℚ := c.hom.hom (1 : ℚ)

theorem hom_hom_sum {X Y : V} {ι : Type} (S : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ S, f i).hom.hom = ∑ i ∈ S, (f i).hom.hom := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem eq_scal_smul (c : 𝟙_ V ⟶ 𝟙_ V) : c = scal c • 𝟙 _ := by
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℚ)
  change c.hom.hom x = scal c • x
  have : x = x • (1 : ℚ) := by simp
  rw [this, map_smul]; simp [scal, mul_comm]

/-- `ι b i : 𝟙 ⟶ Y`, `t ↦ t • b i`. -/
def bι (Y : V) (i : Fin (Module.finrank ℚ Y)) : 𝟙_ V ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y (Module.finBasis ℚ Y i)))

/-- `π b i : Y ⟶ 𝟙`, the `i`-th coordinate. -/
def bπ (Y : V) (i : Fin (Module.finrank ℚ Y)) : Y ⟶ 𝟙_ V :=
  ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis ℚ Y).coord i))

theorem sum_bπ_bι (Y : V) : ∑ i, bπ Y i ≫ bι Y i = 𝟙 Y := by
  ext y
  rw [hom_hom_sum]
  simp only [LinearMap.sum_apply]
  change ∑ i, (Module.finBasis ℚ Y).coord i y • Module.finBasis ℚ Y i = y
  exact (Module.finBasis ℚ Y).sum_repr y

theorem bι_bπ (Y : V) (i j) : bι Y i ≫ bπ Y j = if i = j then 𝟙 _ else 0 := by
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℚ)
  change ((Module.finBasis ℚ Y).coord j) (x • Module.finBasis ℚ Y i) = _
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem eq_sum_bπ {Y : V} (g : Y ⟶ 𝟙_ V) : g = ∑ i, scal (bι Y i ≫ g) • bπ Y i := by
  conv_lhs => rw [← Category.id_comp g, ← sum_bπ_bι, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc]
  nth_rw 1 [eq_scal_smul (bι Y i ≫ g)]
  rw [Linear.comp_smul, Category.comp_id]

theorem eq_sum_bι {Y : V} (g : 𝟙_ V ⟶ Y) : g = ∑ j, scal (g ≫ bπ Y j) • bι Y j := by
  conv_lhs => rw [← Category.comp_id g, ← sum_bπ_bι, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc]
  nth_rw 1 [eq_scal_smul (g ≫ bπ Y i)]
  rw [Linear.smul_comp, Category.id_comp]

section Deligne
variable {A : Type 1} [Category.{0} A] [Preadditive A] (F : V ⥤ V ⥤ A)

/-- `F(X ⊗ Y, 𝟙) ⟶ F(X, Y)`, through a basis of `Y`. -/
def Φ (X Y : V) : (F.flip.obj (𝟙_ V)).obj (X ⊗ Y) ⟶ (F.obj X).obj Y :=
  ∑ i, (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y i ≫ (ρ_ X).hom) ≫ (F.obj X).map (bι Y i)

/-- `F(X, Y) ⟶ F(X ⊗ Y, 𝟙)`, through a basis of `Y`. -/
def Ψ (X Y : V) : (F.obj X).obj Y ⟶ (F.flip.obj (𝟙_ V)).obj (X ⊗ Y) :=
  ∑ i, (F.obj X).map (bπ Y i) ≫ (F.flip.obj (𝟙_ V)).map ((ρ_ X).inv ≫ X ◁ bι Y i)

theorem Φ_natX {X X' : V} (g : X ⟶ X') (Y : V) :
    (F.flip.obj (𝟙_ V)).map (g ▷ Y) ≫ Φ F X' Y = Φ F X Y ≫ (F.map g).app Y := by
  simp only [Φ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← _root_.CategoryTheory.Functor.map_comp_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality,
    show X ◁ bπ Y i ≫ (ρ_ X).hom ≫ g = (X ◁ bπ Y i ≫ (ρ_ X).hom) ≫ g by
      simp only [Category.assoc], _root_.CategoryTheory.Functor.map_comp_assoc]
  congr 1
  exact ((F.map g).naturality (bι Y i)).symm

variable [∀ X, (F.obj X).Additive] [∀ Y, (F.flip.obj Y).Additive]

theorem Φ_Ψ (X Y : V) : Φ F X Y ≫ Ψ F X Y = 𝟙 _ := by
  simp only [Φ, Ψ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  simp only [← _root_.CategoryTheory.Functor.map_comp_assoc, bι_bπ]
  simp only [apply_ite (F.obj X).map, _root_.CategoryTheory.Functor.map_zero, ite_comp,
    Limits.zero_comp, comp_ite, Limits.comp_zero]
  simp only [(F.obj X).map_id, Category.id_comp, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← _root_.CategoryTheory.Functor.map_comp]
  rw [← _root_.CategoryTheory.Functor.map_sum, ← (F.flip.obj (𝟙_ V)).map_id]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← whiskerLeft_sum, sum_bπ_bι, MonoidalCategory.whiskerLeft_id]

theorem Ψ_Φ (X Y : V) : Ψ F X Y ≫ Φ F X Y = 𝟙 _ := by
  simp only [Φ, Ψ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have h (i j) : (F.flip.obj (𝟙_ V)).map ((ρ_ X).inv ≫ X ◁ bι Y i) ≫
      (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y j ≫ (ρ_ X).hom) = if i = j then 𝟙 _ else 0 := by
    rw [← _root_.CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, bι_bπ]
    split_ifs
    · simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id,
        _root_.CategoryTheory.Functor.map_id]
    · simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
        _root_.CategoryTheory.Functor.map_zero]
  simp only [reassoc_of% h, ite_comp, Category.id_comp, Limits.zero_comp, comp_ite,
    Limits.comp_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← _root_.CategoryTheory.Functor.map_comp]
  rw [← _root_.CategoryTheory.Functor.map_sum, sum_bπ_bι, _root_.CategoryTheory.Functor.map_id]

variable [Linear ℚ A] [∀ X, (F.obj X).Linear ℚ] [∀ Y, (F.flip.obj Y).Linear ℚ]

theorem Φ_natY (X : V) {Y Y' : V} (f : Y ⟶ Y') :
    (F.flip.obj (𝟙_ V)).map (X ◁ f) ≫ Φ F X Y' = Φ F X Y ≫ (F.obj X).map f := by
  simp only [Φ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have h1 (j) : (F.flip.obj (𝟙_ V)).map (X ◁ f) ≫
      (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y' j ≫ (ρ_ X).hom) = ∑ i,
        scal (bι Y i ≫ f ≫ bπ Y' j) • (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y i ≫ (ρ_ X).hom) := by
    rw [← _root_.CategoryTheory.Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
    conv_lhs => rw [eq_sum_bπ (f ≫ bπ Y' j)]
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Linear.smul_comp, _root_.CategoryTheory.Functor.map_sum,
      _root_.CategoryTheory.Functor.map_smul]
  have h2 (i) : (F.obj X).map (bι Y i) ≫ (F.obj X).map f =
      ∑ j, scal (bι Y i ≫ f ≫ bπ Y' j) • (F.obj X).map (bι Y' j) := by
    rw [← _root_.CategoryTheory.Functor.map_comp]
    conv_lhs => rw [eq_sum_bι (bι Y i ≫ f)]
    simp only [_root_.CategoryTheory.Functor.map_sum, _root_.CategoryTheory.Functor.map_smul,
      Category.assoc]
  simp only [← Category.assoc, h1]
  simp only [Category.assoc, h2, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]
  exact Finset.sum_comm

end Deligne
section FF
variable {A : Type 1} [Category.{0} A] [Preadditive A] {G G' : V ⥤ A} [G.Additive]

theorem app_eq_sum (X : V) (θ : tensorLeft X ⋙ G ⟶ tensorLeft X ⋙ G') (Y : V) :
    θ.app Y = ∑ i, G.map (X ◁ bπ Y i) ≫ θ.app (𝟙_ V) ≫ G'.map (X ◁ bι Y i) := by
  have h (i) : G.map (X ◁ bι Y i) ≫ θ.app Y = θ.app (𝟙_ V) ≫ G'.map (X ◁ bι Y i) :=
    θ.naturality (bι Y i)
  simp only [← h]
  simp only [← _root_.CategoryTheory.Functor.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [← Preadditive.sum_comp, ← _root_.CategoryTheory.Functor.map_sum, ← whiskerLeft_sum,
    sum_bπ_bι, MonoidalCategory.whiskerLeft_id, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem rho_tensor_unit' (X : V) : (ρ_ X).inv ▷ 𝟙_ V ≫ (ρ_ (X ⊗ 𝟙_ V)).hom = 𝟙 _ := by
  monoidal

/-- The preimage of `t` under whiskering with `⊗`. -/
def descNat (t : curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G ⟶
    curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G') : G ⟶ G' where
  app X := G.map (ρ_ X).inv ≫ (t.app X).app (𝟙_ V) ≫ G'.map (ρ_ X).hom
  naturality X X' f := by
    have h := congr_arg (fun θ => θ.app (𝟙_ V)) (t.naturality f)
    simp only [NatTrans.comp_app] at h
    change G.map (f ▷ 𝟙_ V) ≫ _ = _ ≫ G'.map (f ▷ 𝟙_ V) at h
    rw [← _root_.CategoryTheory.Functor.map_comp_assoc, rightUnitor_inv_naturality,
      _root_.CategoryTheory.Functor.map_comp_assoc, reassoc_of% h, Category.assoc, Category.assoc,
      ← _root_.CategoryTheory.Functor.map_comp, ← _root_.CategoryTheory.Functor.map_comp,
      rightUnitor_naturality]

theorem descNat_spec [G'.Additive] (t : curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G ⟶
    curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G') :
    Functor.whiskerLeft (curriedTensor V) ((Functor.whiskeringRight V V A).map (descNat t)) =
      t := by
  ext X Y
  change (descNat t).app (X ⊗ Y) = (t.app X).app Y
  refine (app_eq_sum X (Functor.whiskerLeft (tensorLeft X) (descNat t)) Y).trans ?_
  rw [app_eq_sum X (t.app X) Y]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  change G.map (ρ_ (X ⊗ 𝟙_ V)).inv ≫ (t.app (X ⊗ 𝟙_ V)).app (𝟙_ V) ≫
    G'.map (ρ_ (X ⊗ 𝟙_ V)).hom = _
  have h := congr_arg (fun θ => θ.app (𝟙_ V)) (t.naturality (ρ_ X).inv)
  simp only [NatTrans.comp_app] at h
  change G.map ((ρ_ X).inv ▷ 𝟙_ V) ≫ _ = _ ≫ G'.map ((ρ_ X).inv ▷ 𝟙_ V) at h
  have e : (ρ_ (X ⊗ 𝟙_ V)).inv = (ρ_ X).inv ▷ 𝟙_ V := by monoidal
  rw [e, reassoc_of% h, ← _root_.CategoryTheory.Functor.map_comp, rho_tensor_unit',
    _root_.CategoryTheory.Functor.map_id, Category.comp_id]

end FF

theorem isRightExactLinear_tensorLeft (X : V) : (tensorLeft X).IsRightExactLinear ℚ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `- ⊗ Y ≅ Y ⊗ -` by the braiding. -/
def tensorRightIsoLeft (Y : V) : tensorLeft Y ≅ tensorRight Y :=
  NatIso.ofComponents (fun X => β_ Y X) (fun f => BraidedCategory.braiding_naturality_right Y f)

scoped instance (Y : V) : (tensorRight Y).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (tensorRightIsoLeft Y)

theorem isRightExactLinear_tensorRight (Y : V) : (tensorRight Y).IsRightExactLinear ℚ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- `Vec_ℚ ⊠ Vec_ℚ = Vec_ℚ`, with `⊠ = ⊗`. -/
def deligneV : DeligneTensorProduct ℚ V V V where
  tensor := curriedTensor V
  tensor_left X := isRightExactLinear_tensorLeft X
  tensor_right Y := isRightExactLinear_tensorRight Y
  essSurj A _ _ _ F hF hF' := by
    have : ∀ X, (F.obj X).Additive := fun X => (hF X).1
    have : ∀ X, (F.obj X).Linear ℚ := fun X => (hF X).2.1
    have : ∀ Y, (F.flip.obj Y).Additive := fun Y => (hF' Y).1
    have : ∀ Y, (F.flip.obj Y).Linear ℚ := fun Y => (hF' Y).2.1
    refine ⟨F.flip.obj (𝟙_ V), hF' _, ⟨NatIso.ofComponents (fun X => NatIso.ofComponents
      (fun Y => Iso.mk (Φ F X Y) (Ψ F X Y) (Φ_Ψ F X Y) (Ψ_Φ F X Y))
        (fun f => Φ_natY F X f)) (fun g => ?_)⟩⟩
    ext Y
    exact Φ_natX F g Y
  fullyFaithful A _ _ _ G G' hG hG' := by
    have : G.Additive := hG.1
    have : G'.Additive := hG'.1
    refine ⟨fun η η' h => ?_, fun t => ⟨descNat t, descNat_spec t⟩⟩
    ext X
    have h' := congr_arg (fun θ => (θ.app X).app (𝟙_ V)) h
    change η.app (X ⊗ 𝟙_ V) = η'.app (X ⊗ 𝟙_ V) at h'
    rw [← cancel_epi (G.map (ρ_ X).hom), η.naturality, η'.naturality, h']

/-- `(X, Yᵐᵒᵖ) ↦ X ⊗ Y` through `uncurry`, isomorphic to the braided tensor functor. -/
def uncurryIso : Functor.prod (𝟭 V) (unmopFunctor V) ⋙ tensor V ≅
    Functor.prod (𝟭 V) (unmopFunctor V) ⋙ Functor.uncurry.obj (curriedTensor V) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact MonoidalCategory.tensorHom_def _ _)

/-- `Vec_ℚ^e = Vec_ℚ ⊠ Vec_ℚ^mop = Vec_ℚ`. -/
def envelopingV : EnvelopingCategory ℚ V V where
  toDeligneTensorProduct := deligneV
  tensorMonoidal := Functor.Monoidal.transport uncurryIso
  tensorLeft_rightExact X := isRightExactLinear_tensorLeft X
  tensorRight_rightExact X := isRightExactLinear_tensorRight X

theorem envelopingV_μ (X Y X' Y' : V) : letI := envelopingV.tensorMonoidal
    Functor.LaxMonoidal.μ (Functor.prod (𝟭 V) (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor) (X, MonoidalOpposite.mop Y)
        (X', MonoidalOpposite.mop Y') = tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom := by
  refine (Functor.Monoidal.transport_μ uncurryIso _ _).trans ?_
  simp only [uncurryIso, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, Iso.refl_inv,
    Iso.refl_hom, Category.comp_id, Functor.LaxMonoidal.comp_μ, tensor_μ]
  change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 (X' ⊗ Y')) ≫ tensorμ X Y X' Y' ≫ (𝟙 (X ⊗ X') ⊗ₘ (β_ Y Y').hom) = _
  rw [id_tensorHom_id, Category.id_comp, id_tensorHom]

theorem envelopingV_ε : letI := envelopingV.tensorMonoidal
    Functor.LaxMonoidal.ε (Functor.prod (𝟭 V) (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor) = (λ_ (𝟙_ V)).inv := by
  refine (Functor.Monoidal.transport_ε uncurryIso).trans ?_
  simp only [uncurryIso, NatIso.ofComponents_hom_app, Iso.refl_hom, Category.comp_id,
    Functor.LaxMonoidal.comp_ε, tensor_ε]
  change _ ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) = _
  rw [id_tensorHom_id, Category.comp_id]

/-- `(X ⊗ Y) ⊗ W ≅ (X ⊗ W) ⊗ Y`, braiding `Y` past `W`. -/
def bim (X Y W : V) : (X ⊗ Y) ⊗ W ≅ (X ⊗ W) ⊗ Y :=
  α_ X Y W ≪≫ whiskerLeftIso X (β_ Y W) ≪≫ (α_ X W Y).symm

theorem bim_natW (X Y : V) {W W' : V} (f : W ⟶ W') :
    (X ⊗ Y) ◁ f ≫ (bim X Y W').hom = (bim X Y W).hom ≫ (X ◁ f) ▷ Y := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

theorem bim_natY (X : V) {Y Y' : V} (f : Y ⟶ Y') (W : V) :
    (X ◁ f) ▷ W ≫ (bim X Y' W).hom = (bim X Y W).hom ≫ (X ⊗ W) ◁ f := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

theorem bim_natX {X X' : V} (f : X ⟶ X') (Y W : V) :
    (f ▷ Y) ▷ W ≫ (bim X' Y W).hom = (bim X Y W).hom ≫ (f ▷ W) ▷ Y := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

theorem bim_assoc (X Y X' Y' W : V) :
    (tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom) ▷ W ≫ (bim (X ⊗ X') (Y' ⊗ Y) W).hom ≫
      (α_ ((X ⊗ X') ⊗ W) Y' Y).inv ≫ ((α_ X X' W).hom ▷ Y' ≫ (α_ X (X' ⊗ W) Y').hom) ▷ Y =
    (α_ (X ⊗ Y) (X' ⊗ Y') W).hom ≫ (X ⊗ Y) ◁ (bim X' Y' W).hom ≫
      (bim X Y ((X' ⊗ W) ⊗ Y')).hom := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext
  apply TensorProduct.ext_fourfold'
  intro x y x' y'
  apply LinearMap.ext
  intro w
  rfl

theorem bim_unit (W : V) :
    (λ_ (𝟙_ V)).inv ▷ W ≫ (bim (𝟙_ V) (𝟙_ V) W).hom ≫ (ρ_ _).hom ≫ (λ_ W).hom = (λ_ W).hom := by
  have hβ : (β_ (𝟙_ V) W).hom = (λ_ W).hom ≫ (ρ_ W).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [bim, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, hβ]
  monoidal

/-- The bimodule action isomorphism `(X ⊠ Y) ⊙ₗ W ≅ (X ⊗ W) ⊗ Y`. -/
def bimIso : envelopingV.tensor ⋙ (Functor.whiskeringRight V V (V ⥤ V)).obj
      (MonoidalLeftAction.curriedAction V V) ≅
    curriedTensor V ⋙ Functor.whiskeringLeft V V V ⋙
      (Functor.whiskeringLeft V (V ⥤ V) (V ⥤ V)).obj (curriedTensor V).flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => NatIso.ofComponents
    (fun W => bim X Y W) (fun f => bim_natW X Y f))
    (fun f => NatTrans.ext (funext fun W => bim_natY X f W)))
    (fun f => NatTrans.ext (funext fun Y => NatTrans.ext (funext fun W => bim_natX f Y W)))

/-- For a monoid whose unit is invertible, the transposed action on `Aᘁ` is `Aᘁ ◁ η⁻¹ ≫ ρ`. -/
theorem dualRightAction_mul_of_isIso {C : Type*} [Category C] [MonoidalCategory C] {A : C}
    [MonObj A] [HasRightDual A] [IsIso (MonObj.one : 𝟙_ C ⟶ A)] :
    dualRightAction (MonObj.mul : A ⊗ A ⟶ A) =
      (Aᘁ : C) ◁ inv (MonObj.one : 𝟙_ C ⟶ A) ≫ (ρ_ (Aᘁ : C)).hom := by
  set g := inv (MonObj.one : 𝟙_ C ⟶ A)
  have hmul : (MonObj.mul : A ⊗ A ⟶ A) = g ▷ A ≫ (λ_ A).hom := by
    rw [← MonObj.one_mul A, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have h1 : (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) =
      ((Aᘁ : C) ◁ g ≫ (ρ_ (Aᘁ : C)).hom) ▷ A ≫ ε_ A (Aᘁ : C) := by
    rw [hmul]
    monoidal
  rw [dualRightAction, h1]
  generalize ((Aᘁ : C) ◁ g ≫ (ρ_ (Aᘁ : C)).hom) = h
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc,
    reassoc_of% (ExactPairing.coevaluation_evaluation A (Aᘁ : C))]
  simp

scoped instance : MonoidalLeftAction.HasInternalHom V V where
  isLeftAdjoint_actionRight m :=
    Functor.isLeftAdjoint_of_iso (F := tensorLeft m)
      (NatIso.ofComponents (fun X => β_ m X)
        (fun f => BraidedCategory.braiding_naturality_right m f))

/-- Acting on the unit is the identity functor. -/
def actionRightUnitIso : MonoidalLeftAction.actionRight V (𝟙_ V) ≅ 𝟭 V :=
  NatIso.ofComponents (fun X => ρ_ X) (fun f => rightUnitor_naturality f)

scoped instance : (MonoidalLeftAction.actionRight V (𝟙_ V)).Full :=
  Functor.Full.of_iso actionRightUnitIso.symm
scoped instance : (MonoidalLeftAction.actionRight V (𝟙_ V)).Faithful :=
  Functor.Faithful.of_iso actionRightUnitIso.symm

theorem isIso_one : IsIso (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) := by
  have key : ∀ {L : V ⥤ V} {R : V ⥤ V} (adj : L ⊣ R) [IsIso adj.unit] {X Y : V}
      (f : L.obj X ≅ Y), IsIso (adj.homEquiv X Y f.hom) := by
    intro L R adj _ X Y f
    rw [adj.homEquiv_unit]
    infer_instance
  exact key (MonoidalLeftAction.internalHomAdjunction V (𝟙_ V))
    (MonoidalLeftActionStruct.actionUnitIso (𝟙_ V))

attribute [local instance] isIso_one

theorem finrank_A : Module.finrank ℚ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) = 1 := by
  rw [← (FGModuleCat.isoToLinearEquiv
    (asIso (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))))).finrank_eq]
  exact Module.finrank_self ℚ

theorem finrank_dual : Module.finrank ℚ ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) = 1 := by
  rw [← finrank_A]
  exact Subspace.dual_finrank_eq

theorem mul_eq : (MonObj.mul : ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⟶ _) =
    ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ◁ inv (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) ≫
      (ρ_ _).hom := by
  rw [← MonObj.mul_one ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)), ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A linear isomorphism `A* ≅ A` of the one-dimensional canonical algebra of `Vec_ℚ`. -/
def dualIso : ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) ≅ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) :=
  (LinearEquiv.ofFinrankEq _ _ (finrank_dual.trans finrank_A.symm)).toFGModuleCatIso

end

end CategoryTheory.Distinguished.VecWitness

namespace CategoryTheory.Distinguished.VecWitness

attribute [local instance] isIso_one

open MonoidalCategory

noncomputable section

/-- The action of `Vec_ℚ` on itself is the tensoring on the two sides. -/
theorem isNaturalAction : envelopingV.IsNaturalAction :=
  ⟨fun W => isRightExactLinear_tensorRight W, bimIso,
    fun X Y X' Y' W => by rw [envelopingV_μ]; exact bim_assoc X Y X' Y' W,
    fun W => by rw [envelopingV_ε]; exact bim_unit W⟩

variable (E : EnvelopingCategory ℚ V V) (hE : E.IsNaturalAction)

/-- The chosen isomorphism `A* ≅ A` of `Vec_ℚ` is a map of right `A`-modules. -/
theorem dualIso_act : dualIso.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ dualIso.hom := by
  rw [dualRightAction_mul_of_isIso, mul_eq, ← whisker_exchange_assoc, rightUnitor_naturality,
    Category.assoc]

/-- `D = 1` is the dual distinguished object when `1 ⊠ 1 ≅ 1`. -/
def dualDistinguishedObjectOf (e : (E.tensor.obj (𝟙_ V)).obj (𝟙_ V) ≅ 𝟙_ V) :
    E.DualDistinguishedObject hE where
  obj := 𝟙_ V
  iso := whiskerRightIso e _ ≪≫ λ_ _ ≪≫ dualIso.symm
  iso_hom_act := by
    have hφ := EnvelopingCategory.dualIso_inv_act dualIso dualIso_act
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
      Category.assoc, hφ, leftUnitor_whiskerRight, associator_naturality_left_assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]

end

end CategoryTheory.Distinguished.VecWitness

namespace CategoryTheory

section VecWitnesses

open MonoidalCategory Distinguished.VecWitness

noncomputable section

/-- The canonical pivotal structure of `Vec_ℚ`, `a_X : X ≅ X**` (evaluation), is a natural square
root of the canonical isomorphism `g_X = a_{X**} ∘ a_X : X ≅ X****`, for every finite-dimensional
rational vector space `X`.
Catalogue: qt-def-square-root-of-the-canonical-double-dual-isomorphism-candida. -/
def doubleDualSqrtVec_prepWitness : MonoidalCategory.DoubleDualSqrt canonicalG where
  app := evalIso
  naturality := evalIso_naturality
  sq _ := rfl

/-- A square root of `g` is natural, so on `Vec_ℚ` it is the evaluation as soon as it is that at
`ℚ`. -/
theorem MonoidalCategory.DoubleDualSqrt.app_eq_evalIso
    (a : MonoidalCategory.DoubleDualSqrt canonicalG)
    (h : (a.app (𝟙_ V)).hom = (evalIso (𝟙_ V)).hom) (X : V) :
    (a.app X).hom = (evalIso X).hom := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f : 𝟙_ V ⟶ X :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
  have e : f ≫ (a.app X).hom = f ≫ (evalIso X).hom :=
    (a.naturality f).trans ((congrArg (· ≫ (fᘁ)ᘁ) h).trans (evalIso_naturality f).symm)
  have hx : f.hom.hom (1 : ℚ) = x := LinearMap.toSpanSingleton_apply_one ℚ X x
  rw [← hx]
  exact congrArg (fun m => m.hom.hom (1 : ℚ)) e

/-- For the nontrivial group `G = ℤ/2`, `Q = Rep_ℚ(G)`, `C = Rep_ℚ(1) = Vec_ℚ`, `mult` the fiber
functor `res : Rep_ℚ(G) ⥤ Vec_ℚ`, the coinduced module `coind(ℚ) = Fun(G, ℚ) = ℚ[G]*` represents
`Hom_Vec(res -, ℚ)` by the restriction–coinduction adjunction (EGNO Example 7.9.11).
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
def homToUnitRep_prepWitness :
    Functor.HomToUnitRepresentation (Rep.resFunctor.{0} (1 : Unit →* Multiplicative (ZMod 2)) :
      Rep.{0} ℚ (Multiplicative (ZMod 2)) ⥤ Rep.{0} ℚ Unit) where
  obj := (Rep.coindFunctor ℚ (1 : Unit →* Multiplicative (ZMod 2))).obj (𝟙_ (Rep.{0} ℚ Unit))
  representableBy :=
    (Rep.resCoindAdjunction ℚ (1 : Unit →* Multiplicative (ZMod 2))).representableBy
      (𝟙_ (Rep.{0} ℚ Unit))

/-- For `C = Vec_ℚ = Rep(ℚ)` with `C ⊠ Cᵐᵒᵖ = Vec_ℚ` (`envelopingV`, a proved Deligne product):
the dual distinguished object is `D = 1`, with `(1 ⊠ 1) ⊗ A ≅ A*` a map of right `A`-modules
(EGNO Example 7.18.11).
Catalogue: qt-def-the-object-d-of-a-finite-tensor-category-distinguished-objec. -/
def dualDistObjVec_prepWitness :
    EnvelopingCategory.DualDistinguishedObject envelopingV isNaturalAction :=
  dualDistinguishedObjectOf envelopingV isNaturalAction (λ_ (𝟙_ V))

/-- For `C = Vec_ℚ` the dual distinguished object is one-dimensional, so `ℚ²` is none. -/
theorem EnvelopingCategory.DualDistinguishedObject.finrank_obj_vec
    (X : envelopingV.DualDistinguishedObject isNaturalAction) : Module.finrank ℚ X.obj = 1 := by
  obtain ⟨i⟩ := EnvelopingCategory.DualDistinguishedObject.nonempty_obj_iso X
    dualDistObjVec_prepWitness
  exact (FGModuleCat.isoToLinearEquiv i).finrank_eq.trans (Module.finrank_self ℚ)

/-- The plane is not the dual distinguished object of `Vec_ℚ`. -/
theorem EnvelopingCategory.DualDistinguishedObject.obj_ne_plane
    (X : envelopingV.DualDistinguishedObject isNaturalAction) : IsEmpty (X.obj ≅ FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  ⟨fun i => absurd (((FGModuleCat.isoToLinearEquiv i).finrank_eq.symm.trans
    (EnvelopingCategory.DualDistinguishedObject.finrank_obj_vec X)).symm.trans
      (Module.finrank_fin_fun ℚ)).symm (by decide)⟩

/-- For `C = Vec_ℚ`: every Deligne power `C^{⊠(m+1)}` is `Vec_ℚ` (`⊠ = ⊗`, `deligneV`) and every
extended tensor product `⊗^{m+1}` is the identity.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
def delignePowerTowerVec_prepWitness : DelignePowerTower ℚ V where
  Pow _ := V
  base := Equivalence.refl
  step _ := deligneV
  mult _ := 𝟭 V
  mult_rightExact _ := ⟨inferInstance, inferInstance, inferInstance⟩
  mult_zero := Iso.refl _
  mult_succ _ := NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _))

/-- For `C = Vec_ℚ`, `A(n) = ℚ` represents `Hom(⊗^{n+1} -, ℚ) = Hom(-, ℚ)`.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
def homToUnitObjectVec_prepWitness (n : ℕ) :
    delignePowerTowerVec_prepWitness.HomToUnitObject n where
  obj := 𝟙_ V
  representableBy := Functor.RepresentableBy.yoneda (𝟙_ V)

/-- For the tower `delignePowerTowerVec_prepWitness` of `Vec_ℚ`, every `A(n)` is the unit `ℚ`.
Not proved: the same for every tower. That `ℚ[ℤ/2]*` of `homToUnitRep_prepWitness` is no `A(n)`
is not proved here.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
theorem delignePowerTowerVec_obj_iso_unit (n : ℕ)
    (R : delignePowerTowerVec_prepWitness.HomToUnitObject n) : Nonempty (R.obj ≅ 𝟙_ V) :=
  ⟨R.representableBy.uniqueUpToIso (Functor.RepresentableBy.yoneda (𝟙_ V))⟩

end

end VecWitnesses

/-- A Hochschild coboundary of degree `n + 1` is exactly an image `d^n g`: catches coboundaries
taken as the cocycles `ker d^{n+1}` (which would make every `HH^{n+1}(A)` vanish, false for
`A = k[ε]`, whose `HH^1` contains the derivation `ε ↦ ε`).
Catalogue: qt-con-hochschild-complex-of-the-canonical-algebra-a. -/
theorem MonObj.mem_hochschildCoboundaries_succ_iff {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] (A : D) [MonObj A] (n : ℕ)
    (f : tensorPow A (n + 1) ⟶ A) :
    f ∈ MonObj.hochschildCoboundaries A (n + 1) ↔ ∃ g, MonObj.hochschildDifferential A n g = f :=
  AddMonoidHom.mem_range

/-- Agreement of `MonoidalCategory.Pivotalization C g` with EGNO Definition 7.21.9: `C̃` is the
`ℤ/2`-equivariantization of `C` under `X ↦ X**`, whose objects are the pairs `(X, f : X ≅ X**)`
with the equivariance condition `f** ∘ f = g_X`, and whose morphisms are the `h : X ⟶ Y`
intertwining the equivariant structures, `f_Y ∘ h = h** ∘ f_X`.
Catalogue: qt-def-pivotalization. -/
theorem pivotalization_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (g : ∀ X : C, X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ) :
    Nonempty (MonoidalCategory.Pivotalization C g ≃
        {p : Σ X : C, X ≅ (Xᘁ)ᘁ // p.2.hom ≫ (p.2.homᘁ)ᘁ = (g p.1).hom}) ∧
      ∀ P Q : MonoidalCategory.Pivotalization C g,
        Nonempty ((P ⟶ Q) ≃ {h : P.obj ⟶ Q.obj // h ≫ Q.pivot.hom = P.pivot.hom ≫ (hᘁ)ᘁ}) :=
  ⟨⟨{ toFun := fun P => ⟨⟨P.obj, P.pivot⟩, P.pivot_sq⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩, fun _ _ => ⟨Equiv.refl _⟩⟩

end CategoryTheory

namespace CategoryTheory.Distinguished.SquaredNorm

/-- The scalar of `c • f` is `c` times the scalar of `f`. -/
theorem scalar_smul {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {X : C} [IsAbsolutelySimple k X] (c : k) (f : X ⟶ X) :
    IsAbsolutelySimple.scalar k (c • f) = c * IsAbsolutelySimple.scalar k f := by
  have hs : ∀ g : X ⟶ X, algebraMap k (End X) (IsAbsolutelySimple.scalar k g) = g := fun g =>
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) g)
  have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩
  apply (algebraMap k (End X)).injective
  rw [hs, map_mul, hs, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end CategoryTheory.Distinguished.SquaredNorm

namespace CategoryTheory

open MonoidalCategory

/-- Agreement of `MonoidalCategory.squaredNorm` with EGNO Definition 7.21.2 (7.70):
`|X|² = Tr(ψ) · Tr((ψ⁻¹)*)` for ANY chosen isomorphism `ψ` (here `ψ : **X ≅ X`, left duals) of a
simple `X`. The value does not depend on the choice of `ψ`, as the source asserts.
Catalogue: qt-def-squared-norm. -/
theorem squaredNorm_agreement (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAbsolutelySimple k (𝟙_ C)] (x : C)
    [IsAbsolutelySimple k x] (a : (ᘁ(ᘁx)) ≅ x) :
    MonoidalCategory.squaredNorm k x ⟨a⟩ =
      IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁx)) (ᘁx) ≫ a.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
        IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫
          leftAdjointMate a.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx)) := by
  have key : ∀ b : (ᘁ(ᘁx)) ≅ x,
      IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁx)) (ᘁx) ≫ b.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
        IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫
          leftAdjointMate b.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx)) =
      IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁx)) (ᘁx) ≫ a.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
        IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫
          leftAdjointMate a.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx)) := by
    intro b
    obtain ⟨c, hc⟩ :=
      IsAbsolutelySimple.surjective_algebraMap (k := k) (X := x) (a.inv ≫ b.hom)
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have hbh : b.hom = c • a.hom := by
      rw [← Iso.hom_inv_id_assoc a b.hom, ← hc]
      simp only [End.one_def]
      change a.hom ≫ (c • 𝟙 x : x ⟶ x) = _
      rw [Linear.comp_smul, Category.comp_id]
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply id_nonzero x
      rw [← b.inv_hom_id, hbh, zero_smul, Limits.comp_zero]
    have hbi : b.inv = c⁻¹ • a.inv := by
      rw [← cancel_mono b.hom, b.inv_hom_id, hbh, Linear.smul_comp, Linear.comp_smul,
        a.inv_hom_id, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hm : leftAdjointMate b.inv = c⁻¹ • leftAdjointMate a.inv := by
      rw [hbi]
      simp only [leftAdjointMate, MonoidalLinear.whiskerLeft_smul,
        MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
    rw [hbh, hm]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      Distinguished.SquaredNorm.scalar_smul]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hc0, one_mul]
  exact key _

end CategoryTheory

namespace CategoryTheory

open MonoidalCategory

/-- The unit `η = 𝟙` of the unit algebra `ℚ = 𝟙_ (ModuleCat ℚ)` is not a degree-0 coboundary:
`B^0(A) = 0` (there is no `C^{-1}`), so `HH^0(A) = ker d^0` keeps the centre. Catches degree-0
coboundaries taken as all of `C^0(A)`, which would make every `HH^0(A)` vanish.
Catalogue: qt-con-hochschild-complex-of-the-canonical-algebra-a. -/
theorem MonObj.one_notMem_hochschildCoboundaries_zero_unit :
    (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) ∉
      MonObj.hochschildCoboundaries (𝟙_ (ModuleCat.{0} ℚ)) 0 := by
  intro h
  have h0 : (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 0 := AddSubgroup.mem_bot.mp h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) =>
    f.hom (show ℚ from 1)) h0
  simp at h1
  exact one_ne_zero (α := ℚ) h1

/-- For the unit algebra `ℚ = 𝟙_ (ModuleCat ℚ)` the degree-0 coboundaries are not all of
`C^0 = End(ℚ) ≅ ℚ`: catches `B^0(A) = C^0(A)` (which kills `HH^0(A) = Z(A) = ℚ`); the zero
object does not separate the two conventions, the unit algebra over `ℚ` does.
Catalogue: qt-con-hochschild-complex-of-the-canonical-algebra-a. -/
theorem MonObj.hochschildCoboundaries_zero_unit_ne_top :
    MonObj.hochschildCoboundaries (𝟙_ (ModuleCat.{0} ℚ)) 0 ≠ ⊤ := fun h =>
  MonObj.one_notMem_hochschildCoboundaries_zero_unit (h ▸ AddSubgroup.mem_top _)

end CategoryTheory

attribute [local simp] CategoryTheory.MonObj.hochschildCoboundaries

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Distinguished

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

noncomputable section

/-- In `Vec_ℚ` the right dual `fᘁ : Yᘁ ⟶ Xᘁ` is the transpose `φ ↦ φ ∘ f`. -/
theorem rightAdjointMate_apply {X Y : FGModuleCat ℚ} (f : X ⟶ Y) (φ : Module.Dual ℚ Y) (x : X) :
    (show Module.Dual ℚ X from (fᘁ).hom.hom φ) x = φ (f.hom.hom x) :=
  congrArg (fun g => g.hom.hom (φ ⊗ₜ[ℚ] x)) (rightAdjointMate_comp_evaluation f)

/-- The canonical evaluation isomorphism `a_X : X ≅ X**`, `x ↦ (φ ↦ φ x)`. -/
def evalIso (X : FGModuleCat ℚ) : X ≅ (Xᘁ)ᘁ :=
  (Module.evalEquiv ℚ X).toFGModuleCatIso

/-- The canonical isomorphism `g_X = a_{X**} ∘ a_X : X ⟶ X****` of `Vec_ℚ`. -/
def canonicalG (X : FGModuleCat ℚ) : X ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ :=
  (evalIso X).hom ≫ (evalIso ((Xᘁ)ᘁ)).hom

/-- `g_X = a_{X**} ∘ a_X` as an isomorphism `X ≅ X****`. -/
def canonicalGIso (X : FGModuleCat ℚ) : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ :=
  evalIso X ≪≫ evalIso ((Xᘁ)ᘁ)

/-- `a` is natural: `a_Y ∘ f = f** ∘ a_X`. -/
theorem evalIso_naturality {X Y : FGModuleCat ℚ} (f : X ⟶ Y) :
    f ≫ (evalIso Y).hom = (evalIso X).hom ≫ (fᘁ)ᘁ := by
  ext x
  refine LinearMap.ext fun ψ => ?_
  exact ((rightAdjointMate_apply f ψ x).symm.trans
    (rightAdjointMate_apply (fᘁ) (Module.Dual.eval ℚ X x) ψ).symm)

/-- The canonical pivotal structure of `Vec_ℚ`, `a_X : X ≅ X**`, is a natural square root of the
canonical isomorphism `g_X : X ≅ X****`.
Catalogue: qt-def-square-root-of-the-canonical-double-dual-isomorphism-candida. -/
def doubleDualSqrtVec : DoubleDualSqrt canonicalG where
  app := evalIso
  naturality := evalIso_naturality
  sq _ := rfl

/-- The object `(ℚ², a_{ℚ²})` of the pivotalization `Ṽec_ℚ` of `Vec_ℚ` for `g = a_{X**} ∘ a_X`.
Catalogue: qt-def-pivotalization. -/
def pivotalizationObjVec : Pivotalization (FGModuleCat ℚ) canonicalGIso where
  obj := FGModuleCat.of ℚ (Fin 2 → ℚ)
  pivot := evalIso _
  pivot_sq := doubleDualSqrtVec.app_hom_comp _

/-- The object `(ℚ, a_ℚ)` of the pivotalization of `Vec_ℚ`. -/
def pivotalizationObjLine : Pivotalization (FGModuleCat ℚ) canonicalGIso where
  obj := FGModuleCat.of ℚ ℚ
  pivot := evalIso _
  pivot_sq := doubleDualSqrtVec.app_hom_comp _

/-- The first-coordinate projection `ℚ² ⟶ ℚ`, a morphism `(ℚ², a) ⟶ (ℚ, a)` of the
pivotalization of `Vec_ℚ` by naturality of `a`.
Catalogue: qt-def-pivotalization. -/
def pivotalizationHomVec : pivotalizationObjVec ⟶ pivotalizationObjLine :=
  ⟨ConcreteCategory.ofHom (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0),
    evalIso_naturality _⟩

/-- Degenerate: `A(0) = 1` in `Vec_ℚ`, the unit representing `Hom(-, 1)` for `mult = 𝟭` by Yoneda
(EGNO §7.22, `n = 0`, identity structure map). The source's `A(n)`, `n ≥ 1`, is not covered here.
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
def homToUnitRepresentationVec : (𝟭 (FGModuleCat.{0} ℚ)).HomToUnitRepresentation where
  obj := 𝟙_ (FGModuleCat ℚ)
  representableBy := Functor.RepresentableBy.yoneda (𝟙_ (FGModuleCat ℚ))

/-- For the nontrivial group `G = ℤ/2`, `Q = Rep_ℚ(G)`, `C = Rep_ℚ(1) = Vec_ℚ`, `mult` the fiber
functor `res : Rep_ℚ(G) ⥤ Vec_ℚ`, the coinduced module `coind(ℚ) = Fun(G, ℚ) = ℚ[G]*` represents
`Hom_Vec(res -, ℚ)` by the restriction–coinduction adjunction (EGNO Example 7.9.11: `Hom(k, k) = H*`
for `H = ℚ[G]`).
Catalogue: qt-con-the-object-a-n-representing-n-1-fold-tensor-to-unit-maps. -/
def homToUnitRepresentationRep :
    (Rep.resFunctor.{0} (1 : Unit →* Multiplicative (ZMod 2)) :
      Rep.{0} ℚ (Multiplicative (ZMod 2)) ⥤ Rep.{0} ℚ Unit).HomToUnitRepresentation where
  obj := (Rep.coindFunctor ℚ (1 : Unit →* Multiplicative (ZMod 2))).obj (𝟙_ (Rep.{0} ℚ Unit))
  representableBy :=
    (Rep.resCoindAdjunction ℚ (1 : Unit →* Multiplicative (ZMod 2))).representableBy
      (𝟙_ (Rep.{0} ℚ Unit))

end

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Distinguished

namespace IsTotallyPositive.Examples

open Polynomial

/-- `√2` is an algebraic number: a root of `X² - 2 ∈ ℚ[X]`. -/
theorem sqrt_two_mem : Real.sqrt 2 ∈ algebraicClosure ℚ ℝ := by
  rw [mem_algebraicClosure_iff]
  refine ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero two_pos _, ?_⟩
  simp only [map_sub, map_pow, aeval_X, Real.sq_sqrt zero_le_two, map_ofNat, sub_self]

/-- There is a `ℚ`-algebra map `ℚ̄ ∩ ℝ → ℂ` sending `√2` to its Galois conjugate `-√2`: the
minimal polynomial of `√2` over `ℚ` is `X² - 2`, and `-√2` is a root of it in `ℂ`. -/
theorem exists_algHom_sqrt_two_eq_neg :
    ∃ ψ : algebraicClosure ℚ ℝ →ₐ[ℚ] ℂ,
      ψ ⟨Real.sqrt 2, sqrt_two_mem⟩ = -((Real.sqrt 2 : ℝ) : ℂ) := by
  have hirr : Irreducible (X ^ 2 - C (2 : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => irrational_sqrt_two ⟨|b|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb, Rat.cast_ofNat]
  have hmin : X ^ 2 - C (2 : ℚ) =
      minpoly ℚ (⟨Real.sqrt 2, sqrt_two_mem⟩ : algebraicClosure ℚ ℝ) := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ two_ne_zero)
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    refine Subtype.ext ?_
    simp only [IntermediateField.coe_pow, Real.sq_sqrt zero_le_two]
    exact (map_ofNat (algebraMap ℚ ℝ) 2).symm
  have hroot : -((Real.sqrt 2 : ℝ) : ℂ) ∈
      (minpoly ℚ (⟨Real.sqrt 2, sqrt_two_mem⟩ : algebraicClosure ℚ ℝ)).rootSet ℂ := by
    rw [← hmin, mem_rootSet]
    refine ⟨X_pow_sub_C_ne_zero two_pos _, ?_⟩
    simp only [map_sub, map_pow, aeval_X, neg_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat, map_ofNat, sub_self]
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℝ) := by
    convert algebraicClosure.isAlgebraic ℚ ℝ <;> rfl
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hroot
  exact hroot

/-- Every ring map `i : ℚ̄ ∩ ℝ → ℂ` sends `√2` to `√2` or to `-√2`, since `i(√2)² = 2`. -/
theorem ringHom_sqrt_two (i : algebraicClosure ℚ ℝ →+* ℂ) :
    i ⟨Real.sqrt 2, sqrt_two_mem⟩ = ((Real.sqrt 2 : ℝ) : ℂ) ∨
      i ⟨Real.sqrt 2, sqrt_two_mem⟩ = -((Real.sqrt 2 : ℝ) : ℂ) := by
  have hs : (⟨Real.sqrt 2, sqrt_two_mem⟩ : algebraicClosure ℚ ℝ) *
      ⟨Real.sqrt 2, sqrt_two_mem⟩ = 2 := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_mul]
    exact (Real.mul_self_sqrt zero_le_two).trans (map_ofNat (algebraicClosure ℚ ℝ).val 2).symm
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [← mul_self_eq_mul_self_iff, hc, ← map_mul, hs, map_ofNat]

open scoped ComplexOrder in
/-- `2 + √2 ∈ ℝ` is totally positive: every embedding `i : ℚ̄ ∩ ℝ → ℂ` sends it to `2 + √2` or to
its Galois conjugate `2 - √2`, and both are positive reals (`√2 < 2`). -/
theorem isTotallyPositive_two_add_sqrt_two : IsTotallyPositive (2 + Real.sqrt 2 : ℝ) := by
  have h : 2 + Real.sqrt 2 ∈ algebraicClosure ℚ ℝ := by
    refine add_mem ?_ sqrt_two_mem
    exact (map_ofNat (algebraicClosure ℚ ℝ).val 2) ▸ (2 : algebraicClosure ℚ ℝ).2
  refine ⟨h, fun i => ?_⟩
  have he : (⟨2 + Real.sqrt 2, h⟩ : algebraicClosure ℚ ℝ) = 2 + ⟨Real.sqrt 2, sqrt_two_mem⟩ := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_add]
    exact congrArg (· + Real.sqrt 2) (map_ofNat (algebraicClosure ℚ ℝ).val 2).symm
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  rw [he, map_add, map_ofNat]
  rcases ringHom_sqrt_two i with hi | hi
  · rw [hi, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.zero_lt_real]
    linarith [Real.sqrt_nonneg 2]
  · rw [hi, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_add,
      Complex.zero_lt_real]
    linarith

open scoped ComplexOrder in
/-- The near miss: `1 + √2 ∈ ℝ` is a positive real algebraic number that is not totally positive:
the embedding sending `√2` to `-√2` sends it to its Galois conjugate `1 - √2 < 0`. -/
theorem not_isTotallyPositive_one_add_sqrt_two : ¬ IsTotallyPositive (1 + Real.sqrt 2 : ℝ) := by
  rintro ⟨h, hi⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_sqrt_two_eq_neg
  have he : (⟨1 + Real.sqrt 2, h⟩ : algebraicClosure ℚ ℝ) = 1 + ⟨Real.sqrt 2, sqrt_two_mem⟩ := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_add, IntermediateField.coe_one]
  have hpos := hi ψ.toRingHom
  change (0 : ℂ) < ψ ⟨1 + Real.sqrt 2, h⟩ at hpos
  rw [he, map_add, map_one, hψ, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_add,
    Complex.zero_lt_real] at hpos
  have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  linarith

/-- `2 + √2` is irrational, so its positivity under every embedding is not that of a rational
number, on which all embeddings agree. -/
theorem irrational_two_add_sqrt_two : Irrational (2 + Real.sqrt 2) := by
  have h := irrational_sqrt_two.natCast_add 2
  rwa [Nat.cast_ofNat] at h

/-- The clause ⸤for every embedding⸥ is exercised at `2 + √2`: two ring maps `ℚ̄ ∩ ℝ → ℂ` take
different values on it (`2 + √2` and `2 - √2`). -/
theorem exists_ringHom_ne_two_add_sqrt_two :
    ∃ (h : 2 + Real.sqrt 2 ∈ algebraicClosure ℚ ℝ) (i j : algebraicClosure ℚ ℝ →+* ℂ),
      i ⟨2 + Real.sqrt 2, h⟩ ≠ j ⟨2 + Real.sqrt 2, h⟩ := by
  obtain ⟨h, -⟩ := isTotallyPositive_two_add_sqrt_two
  obtain ⟨ψ, hψ⟩ := exists_algHom_sqrt_two_eq_neg
  refine ⟨h, Complex.ofRealHom.comp (algebraicClosure ℚ ℝ).val.toRingHom, ψ.toRingHom, ?_⟩
  have he : (⟨2 + Real.sqrt 2, h⟩ : algebraicClosure ℚ ℝ) = 2 + ⟨Real.sqrt 2, sqrt_two_mem⟩ := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_add]
    exact congrArg (· + Real.sqrt 2) (map_ofNat (algebraicClosure ℚ ℝ).val 2).symm
  intro heq
  change ((2 + Real.sqrt 2 : ℝ) : ℂ) = ψ ⟨2 + Real.sqrt 2, h⟩ at heq
  rw [he, map_add, map_ofNat, hψ, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, Complex.ofReal_inj] at heq
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

end IsTotallyPositive.Examples

namespace IsTotallyPositive.Tests

open scoped ComplexOrder

/-- A totally positive element is algebraic over `ℚ`. -/
theorem isAlgebraic_of_isTotallyPositive {k : Type*} [Field k] [CharZero k] {a : k}
    (h : IsTotallyPositive a) : IsAlgebraic ℚ a :=
  mem_algebraicClosure_iff.mp h.1

/-- In `ℚ`, the totally positive elements are exactly the positive rationals. -/
theorem isTotallyPositive_rat_iff (q : ℚ) : IsTotallyPositive q ↔ 0 < q := by
  constructor
  · rintro ⟨h, hi⟩
    have h1 := hi ((Rat.castHom ℂ).comp (algebraicClosure ℚ ℚ).val.toRingHom)
    have h0 : ((Rat.castHom ℂ).comp (algebraicClosure ℚ ℚ).val.toRingHom) ⟨q, h⟩ = ((q : ℝ) : ℂ) :=
      (Complex.ofReal_ratCast q).symm
    have h2 : (0 : ℂ) < ((q : ℝ) : ℂ) := lt_of_lt_of_eq h1 h0
    exact_mod_cast Complex.zero_lt_real.mp h2
  · intro hq
    have h : q ∈ algebraicClosure ℚ ℚ := mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap q)
    refine ⟨h, fun i => ?_⟩
    have h0 : (⟨q, h⟩ : algebraicClosure ℚ ℚ) = ((q : ℚ) : algebraicClosure ℚ ℚ) :=
      Subtype.ext (by simp)
    have h1 : i ⟨q, h⟩ = ((q : ℝ) : ℂ) :=
      (congrArg i h0).trans ((map_ratCast i q).trans (Complex.ofReal_ratCast q).symm)
    have h2 : (0 : ℂ) < ((q : ℝ) : ℂ) := Complex.zero_lt_real.mpr (by exact_mod_cast hq)
    exact lt_of_lt_of_eq h2 h1.symm

/-- `-1 ∈ ℚ` is not totally positive. -/
theorem not_isTotallyPositive_neg_one_rat : ¬ IsTotallyPositive (-1 : ℚ) := by
  rw [isTotallyPositive_rat_iff]
  norm_num

/-- A totally positive real number is positive. -/
theorem pos_of_isTotallyPositive_real {x : ℝ} (h : IsTotallyPositive x) : 0 < x := by
  obtain ⟨hx, hi⟩ := h
  exact Complex.zero_lt_real.mp (hi (Complex.ofRealHom.comp (algebraicClosure ℚ ℝ).val.toRingHom))

/-- Sums of totally positive elements are totally positive. -/
theorem isTotallyPositive_add {k : Type*} [Field k] [CharZero k] {a b : k}
    (ha : IsTotallyPositive a) (hb : IsTotallyPositive b) : IsTotallyPositive (a + b) := by
  obtain ⟨ha, hia⟩ := ha
  obtain ⟨hb, hib⟩ := hb
  refine ⟨add_mem ha hb, fun i => ?_⟩
  have h0 : (⟨a + b, add_mem ha hb⟩ : algebraicClosure ℚ k) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [h0, map_add]
  exact add_pos (hia i) (hib i)

/-- Products of totally positive elements are totally positive. -/
theorem isTotallyPositive_mul {k : Type*} [Field k] [CharZero k] {a b : k}
    (ha : IsTotallyPositive a) (hb : IsTotallyPositive b) : IsTotallyPositive (a * b) := by
  obtain ⟨ha, hia⟩ := ha
  obtain ⟨hb, hib⟩ := hb
  refine ⟨mul_mem ha hb, fun i => ?_⟩
  have h0 : (⟨a * b, mul_mem ha hb⟩ : algebraicClosure ℚ k) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [h0, map_mul]
  exact mul_pos (hia i) (hib i)

/-- The irrational real `2 + √2` is totally positive: its conjugate `2 - √2` is positive too. -/
theorem isTotallyPositive_two_add_sqrt_two_real : IsTotallyPositive (2 + Real.sqrt 2 : ℝ) :=
  IsTotallyPositive.Examples.isTotallyPositive_two_add_sqrt_two

/-- The positive real `1 + √2` is not totally positive: its conjugate `1 - √2` is negative. -/
theorem not_isTotallyPositive_one_add_sqrt_two_real :
    ¬ IsTotallyPositive (1 + Real.sqrt 2 : ℝ) :=
  IsTotallyPositive.Examples.not_isTotallyPositive_one_add_sqrt_two

/-- A positive transcendental real, here Liouville's number with base `2`, is not totally
positive. -/
theorem not_isTotallyPositive_liouvilleNumber :
    0 < liouvilleNumber 2 ∧ ¬ IsTotallyPositive (liouvilleNumber 2) := by
  refine ⟨(LiouvilleNumber.summable (by norm_num : (1 : ℝ) < 2)).tsum_pos
    (fun _ => by positivity) 0 (by positivity), fun h => ?_⟩
  have h2 := transcendental_liouvilleNumber (le_refl 2)
  rw [Nat.cast_ofNat] at h2
  exact h2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr (isAlgebraic_of_isTotallyPositive h))

/-- Link with the library's other formulation, through minimal polynomials: an element is
totally positive in the sense of embeddings of the subfield of algebraic elements exactly when
every complex root of its minimal polynomial over `ℚ` is a positive real number. -/
theorem isTotallyPositive_iff_isTotallyPositiveB {k : Type*} [Field k] [CharZero k] (a : k) :
    IsTotallyPositive a ↔ IsTotallyPositiveB a := by
  constructor
  · rintro ⟨h, hi⟩ z hz
    have ha : IsIntegral ℚ a := (mem_algebraicClosure_iff.mp h).isIntegral
    obtain ⟨φ, hφ⟩ := MinpolyRoots.exists_ringHom_algebraicClosure ha hz
    have h1 : (0 : ℂ) < z := hφ ▸ hi φ
    exact ⟨z.re, (Complex.pos_iff.mp h1).1,
      Complex.ext rfl (by simpa using (Complex.pos_iff.mp h1).2.symm)⟩
  · intro hB
    have ha : IsIntegral ℚ a := by
      by_contra hx
      obtain ⟨r, hr, h1⟩ := hB (-1) (by rw [minpoly.eq_zero hx, map_zero])
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
      linarith
    have h : a ∈ algebraicClosure ℚ k := mem_algebraicClosure_iff.mpr ha.isAlgebraic
    refine ⟨h, fun i => ?_⟩
    obtain ⟨r, hr, h1⟩ := hB _ (MinpolyRoots.aeval_apply_minpoly_coe
      (L := (algebraicClosure ℚ k).toSubfield) i ⟨a, h⟩)
    have h2 : i ⟨a, h⟩ = (r : ℂ) := h1
    rw [h2]
    exact Complex.zero_lt_real.mpr hr

end IsTotallyPositive.Tests
