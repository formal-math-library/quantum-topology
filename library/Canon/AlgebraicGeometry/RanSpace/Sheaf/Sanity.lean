import Canon.AlgebraicGeometry.Perverse.SingularSupport.AllSheaves.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Sanity
import Canon.AlgebraicGeometry.RanSpace.Sheaf
import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Product
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.ExternalProduct
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.InfiniteSpace
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.ZeroGerms
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.RingTheory.TensorProduct.MvPolynomial

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry ZeroObject
open CategoryTheory.SemilatticeInf

noncomputable section

namespace RanSpaceSheafSanity

/-- The object `f : A → B` of `TwArr(fSet)`. -/
abbrev tw {A B : Type} [Finite A] [Finite B] (f : A → B) : TwArr FintypeCat.{0} :=
  ⟨Arrow.mk (FintypeCat.homMk (X := .of A) (Y := .of B) f)⟩

/-- The object `id : {0, …, n - 1} → {0, …, n - 1}` of `TwArr` of the skeleton. -/
abbrev sk (n : ℕ) : TwArr FintypeCat.Skeleton.{0} :=
  ⟨Arrow.mk (𝟙 (FintypeCat.Skeleton.mk n))⟩

/-- The identity of a two-element set does not factor as `ψ_J ∘ const ∘ ψ_I`: no morphism
`(id : Bool → Bool) ⟶ (const true)` in `TwArr(fSet)` (the square must commute).
Catalogue: rt-not-twisted-arrow-category. -/
theorem twArr_isEmpty_hom_id_const : IsEmpty (tw (id : Bool → Bool) ⟶ tw fun _ : Bool => true) :=
  ⟨fun a => by
    have h₁ := ConcreteCategory.congr_hom a.w false
    have h₂ := ConcreteCategory.congr_hom a.w true
    change false = a.tgt true at h₁
    change true = a.tgt true at h₂
    exact Bool.false_ne_true (h₁.trans h₂.symm)⟩

/-- The two morphisms of AGKRRV Example 11.1.6 exist: `(∅ → J) ⟶ (I →ψ J)` and `(∅ → J) ⟶ (∅ → ∅)`.
Catalogue: rt-not-twisted-arrow-category. -/
theorem twArr_example_11_1_6 {I J : Type} [Finite I] [Finite J] (ψ : I → J) :
    Nonempty (tw (PEmpty.elim : PEmpty → J) ⟶ tw ψ) ∧
      Nonempty (tw (PEmpty.elim : PEmpty → J) ⟶ tw (id : PEmpty → PEmpty)) :=
  ⟨⟨⟨FintypeCat.homMk PEmpty.elim, 𝟙 _, FintypeCat.hom_ext _ _ fun x => x.elim⟩⟩,
    ⟨⟨𝟙 _, FintypeCat.homMk PEmpty.elim, FintypeCat.hom_ext _ _ fun x => x.elim⟩⟩⟩

/-- Lurie's direction: no morphism `(∅ → ∅) ⟶ (∅ → pt)` (it would need `ψ_J : pt → ∅`).
Catalogue: rt-not-twisted-arrow-category. -/
theorem twArr_isEmpty_hom_empty_pt :
    IsEmpty (tw (id : PEmpty → PEmpty) ⟶ tw (PEmpty.elim : PEmpty → Unit)) :=
  ⟨fun a => (a.tgt ()).elim⟩

section TwistedArrow

variable {C : Type u} [Category.{v} C]

/-- `TwArr(C) ⥤ TwistedArrow(C)ᵒᵖ`, `(I →φ J) ↦ φ ∈ Hom(I, J)`. -/
def toTwistedArrow : TwArr C ⥤ (TwistedArrow C)ᵒᵖ where
  obj f := op ⟨(op f.arr.left, f.arr.right), f.arr.hom⟩
  map a := Quiver.Hom.op ⟨(a.src.op, a.tgt), a.w.symm⟩

/-- `TwistedArrow(C)ᵒᵖ ⥤ TwArr(C)`, `φ ∈ Hom(I, J) ↦ (I →φ J)`. -/
def ofTwistedArrow : (TwistedArrow C)ᵒᵖ ⥤ TwArr C where
  obj x := ⟨Arrow.mk x.unop.2⟩
  map h := ⟨h.unop.1.1.unop, h.unop.1.2, h.unop.2.symm⟩

/-- `TwArr(C)` is the opposite of Canon's `TwistedArrow C = (Functor.hom C).Elements` (Lurie's
convention against the Elements one).
Catalogue: rt-not-twisted-arrow-category. -/
def twArrEquivTwistedArrowOp : TwArr C ≌ (TwistedArrow C)ᵒᵖ :=
  CategoryTheory.Equivalence.mk toTwistedArrow ofTwistedArrow
  (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    TwArr.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans (Category.id_comp f).symm)

end TwistedArrow

/-- `fSet^surj`: `{0, 1} ↠ {0}` is a morphism.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
theorem surj_hom_two_one :
    Nonempty ((⟨FintypeCat.Skeleton.mk 2⟩ : FintypeCat.Surj) ⟶ ⟨FintypeCat.Skeleton.mk 1⟩) :=
  ⟨⟨fun _ => ⟨(0 : Fin 1)⟩, show Epi _ from ⟨fun g h e => funext fun x => by
    rw [Subsingleton.elim (α := ULift (Fin 1)) x ⟨0⟩]; exact congrFun e ⟨(0 : Fin 2)⟩⟩⟩⟩

/-- `fSet^surj`: no map `{0} → {0, 1}` is a morphism.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
theorem surj_isEmpty_hom_one_two :
    IsEmpty ((⟨FintypeCat.Skeleton.mk 1⟩ : FintypeCat.Surj) ⟶ ⟨FintypeCat.Skeleton.mk 2⟩) :=
  ⟨fun f => by
    have h := (show Epi f.hom from f.property).left_cancellation
      (Z := FintypeCat.Skeleton.mk 2) (𝟙 _) (fun _ => f.hom ⟨(0 : Fin 1)⟩) (funext fun x => by
        rw [Subsingleton.elim (α := ULift (Fin 1)) x ⟨0⟩]; rfl)
    have h₀ : (⟨0⟩ : ULift (Fin 2)) = f.hom ⟨(0 : Fin 1)⟩ := congrFun h ⟨(0 : Fin 2)⟩
    have h₁ : (⟨1⟩ : ULift (Fin 2)) = f.hom ⟨(0 : Fin 1)⟩ := congrFun h ⟨(1 : Fin 2)⟩
    exact absurd (h₀.trans h₁.symm) (by decide)⟩

/-- The object `Bool ↠ pt` of `TwArr(fSet)` (the fold map of a two-element set; the source's own
objects are those of AGKRRV Example 11.1.6).
Catalogue: rt-not-twisted-arrow-category. -/
def twBoolUnit : TwArr FintypeCat.{0} :=
  tw fun _ : Bool => ()

/-- The morphism `(Bool ↠ pt) ⟶ (id : pt → pt)` of `TwArr(fSet)`: `ψ_I = Bool ↠ pt`, `ψ_J = id`,
the square `Bool → pt = ψ_J ∘ id ∘ ψ_I`.
Catalogue: rt-not-twisted-arrow-category. -/
def twHomFold : TwArr.Hom twBoolUnit (tw (id : Unit → Unit)) :=
  ⟨FintypeCat.homMk fun _ => (), 𝟙 _, FintypeCat.hom_ext _ _ fun _ => rfl⟩

/-- `twHomFold` is not an identity: its source is not its target (`Bool ≠ pt` as sources).
Catalogue: rt-not-twisted-arrow-category. -/
theorem twHomFold_src_not_injective : ¬ Function.Injective twHomFold.src := fun h =>
  Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

/-- The unit commutative algebra of `Prop`, `I ↦ True`. -/
def unitPowers : TensorPowers Prop where
  pow := (Functor.const _).obj True
  powEmpty := Iso.refl _
  powSum _ _ := ⟨homOfLE fun _ => ⟨trivial, trivial⟩, homOfLE fun _ => trivial, rfl, rfl⟩
  powSum_natural _ _ := Subsingleton.elim _ _
  powSum_leftUnitality _ := Subsingleton.elim _ _
  powSum_associativity _ _ _ := Subsingleton.elim _ _
  powSum_symmetry _ _ := Subsingleton.elim _ _

/-- `Prop` with `⊗ = ∨` and `𝟙 = False`. -/
def PropOr : Type := Prop

instance : Category PropOr := inferInstanceAs (Category Prop)
instance (a b : PropOr) : Subsingleton (a ⟶ b) :=
  show Subsingleton (ULift (PLift (@LE.le Prop _ a b))) from inferInstance
instance : HasInitial PropOr := inferInstanceAs (HasInitial Prop)
instance : HasBinaryCoproducts PropOr := inferInstanceAs (HasBinaryCoproducts Prop)
instance : MonoidalCategory PropOr := monoidalOfHasFiniteCoproducts PropOr
instance : SymmetricCategory PropOr := symmetricOfHasFiniteCoproducts PropOr

/-- A morphism of `PropOr` from an implication. -/
def propOrHom {a b : PropOr} (h : @LE.le Prop _ a b) : a ⟶ b := ⟨⟨h⟩⟩

/-- Helper (thin, not the model): the commutative algebra `True` of `(Prop, ∨)` as
`I ↦ True^{⊔I} = (I ≠ ∅)`, multiplication along fibres the implications `I ≠ ∅ → J ≠ ∅`; its
coherence fields hold because all parallel maps agree. The model is `polyPowers`. -/
def orPowers : TensorPowers PropOr where
  pow :=
    { obj I := (Nonempty I : Prop)
      map φ := propOrHom fun ⟨x⟩ => ⟨φ x⟩ }
  powEmpty := ⟨propOrHom fun ⟨x⟩ => x.elim, initial.to _, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  powSum I J :=
    ⟨propOrHom fun ⟨x⟩ => x.elim
        (fun i => (coprod.inl : (Nonempty I : PropOr) ⟶ _).down.down ⟨i⟩)
        (fun j => (coprod.inr : _ ⟶ (_ ⨿ (Nonempty J : PropOr))).down.down ⟨j⟩),
      coprod.desc (propOrHom fun ⟨i⟩ => ⟨Sum.inl i⟩) (propOrHom fun ⟨j⟩ => ⟨Sum.inr j⟩),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  powSum_natural _ _ := Subsingleton.elim _ _
  powSum_leftUnitality _ := Subsingleton.elim _ _
  powSum_associativity _ _ _ := Subsingleton.elim _ _
  powSum_symmetry _ _ := Subsingleton.elim _ _

/-- The model is not the unit: `True^{⊗pt}` holds, so it has no map to `𝟙 = False`.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
theorem orPowers_isEmpty_hom_unit : IsEmpty (orPowers.pow.obj (.of PUnit) ⟶ 𝟙_ PropOr) :=
  ⟨fun h => (h ≫ initial.to (False : PropOr)).down.down ⟨PUnit.unit⟩⟩

/-- The right unit law `pow(I ⊔ ∅ → I) = ρ ∘ (id ⊗ powEmpty) ∘ powSum` holds in every
`TensorPowers`: it follows from the unit `C^{⊗∅} ≅ 𝟙` at the empty set, the left unit law and the
symmetry.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
theorem tensorPowers_rightUnitality {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] (T : TensorPowers 𝒞) (I : FintypeCat.{0}) :
    T.pow.map (FintypeCat.homMk (X := .of (I ⊕ FintypeCat.of PEmpty)) (Y := I)
        (Sum.elim id PEmpty.elim)) =
      (T.powSum I (.of PEmpty)).hom ≫ (T.pow.obj I ◁ T.powEmpty.hom) ≫ (ρ_ (T.pow.obj I)).hom := by
  have hsw : FintypeCat.homMk (X := .of (I ⊕ FintypeCat.of PEmpty)) (Y := I)
      (Sum.elim id PEmpty.elim) = FintypeCat.homMk (X := .of (I ⊕ FintypeCat.of PEmpty))
        (Y := .of (FintypeCat.of PEmpty ⊕ I)) Sum.swap ≫
      FintypeCat.homMk (X := .of (FintypeCat.of PEmpty ⊕ I)) (Y := I) (Sum.elim PEmpty.elim id) :=
    FintypeCat.hom_ext _ _ fun x => by rcases x with x | x; exacts [rfl, x.elim]
  have hs := T.powSum_symmetry I (.of PEmpty)
  rw [← Iso.eq_comp_inv] at hs
  rw [hsw, Functor.map_comp, T.powSum_leftUnitality, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]

/-- Two maps into the one-point set agree. -/
theorem hom_pUnit_ext {I : FintypeCat.{0}} (f g : I ⟶ FintypeCat.of PUnit) : f = g :=
  FintypeCat.hom_ext _ _ fun _ => rfl

/-- The fold `pt ⊔ pt → pt`. -/
abbrev foldPt : FintypeCat.of (FintypeCat.of PUnit.{1} ⊕ FintypeCat.of PUnit.{1}) ⟶
    FintypeCat.of PUnit.{1} :=
  FintypeCat.homMk fun _ => PUnit.unit

/-- The monoid object `C^{⊗pt}` of a `TensorPowers 𝒞`, with multiplication
`pow(pt ⊔ pt → pt) ∘ powSum⁻¹` and unit `pow(∅ → pt) ∘ powEmpty⁻¹`. -/
@[instance_reducible]
def TensorPowers.monObj {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] (T : TensorPowers 𝒞) : MonObj (T.pow.obj (.of PUnit)) where
  one := T.powEmpty.inv ≫ T.pow.map (FintypeCat.homMk (X := .of PEmpty) PEmpty.elim)
  mul := (T.powSum (.of PUnit) (.of PUnit)).inv ≫ T.pow.map foldPt
  one_mul := by
    have h := T.powSum_natural (FintypeCat.homMk (X := .of PEmpty)
      (Y := .of PUnit) PEmpty.elim) (𝟙 (FintypeCat.of PUnit))
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
      ← Iso.inv_comp_eq] at h
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp]
    rw [hom_pUnit_ext (_ ≫ _) (FintypeCat.homMk (X := .of (FintypeCat.of PEmpty ⊕ _))
      (Y := .of PUnit) (Sum.elim PEmpty.elim id)), T.powSum_leftUnitality]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  mul_one := by
    have h := T.powSum_natural (𝟙 (FintypeCat.of PUnit))
      (FintypeCat.homMk (X := .of PEmpty) (Y := .of PUnit) PEmpty.elim)
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom,
      ← Iso.inv_comp_eq] at h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp]
    rw [hom_pUnit_ext (_ ≫ _) (FintypeCat.homMk (X := .of (_ ⊕ FintypeCat.of PEmpty))
      (Y := .of PUnit) (Sum.elim id PEmpty.elim)), tensorPowers_rightUnitality]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  mul_assoc := by
    have hl := T.powSum_natural foldPt (𝟙 (FintypeCat.of PUnit))
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
      ← Iso.inv_comp_eq] at hl
    have hr := T.powSum_natural (𝟙 (FintypeCat.of PUnit)) foldPt
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom,
      ← Iso.inv_comp_eq] at hr
    have ha := T.powSum_associativity (.of PUnit) (.of PUnit) (.of PUnit)
    have key : ((T.powSum (.of PUnit) (.of PUnit)).inv ▷ T.pow.obj (.of PUnit)) ≫
        (T.powSum (.of (FintypeCat.of PUnit ⊕ FintypeCat.of PUnit)) (.of PUnit)).inv ≫
        T.pow.map (FintypeCat.homMk (X := .of (FintypeCat.of (FintypeCat.of PUnit.{1} ⊕
          FintypeCat.of PUnit.{1}) ⊕ FintypeCat.of PUnit.{1}))
          (Y := .of (FintypeCat.of PUnit.{1} ⊕ FintypeCat.of (FintypeCat.of PUnit.{1} ⊕
            FintypeCat.of PUnit.{1}))) (Equiv.sumAssoc _ _ _)) =
        (α_ _ _ _).hom ≫ (T.pow.obj (.of PUnit) ◁ (T.powSum (.of PUnit) (.of PUnit)).inv) ≫
          (T.powSum (.of PUnit) (.of (FintypeCat.of PUnit ⊕ FintypeCat.of PUnit))).inv := by
      rw [← cancel_mono (T.powSum _ _).hom, ← cancel_mono (_ ◁ (T.powSum _ _).hom)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id, ha,
        Iso.inv_hom_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, ← hl, ← hr]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp]
    rw [hom_pUnit_ext (_ ≫ foldPt) (_ ≫ _ ≫ foldPt), CategoryTheory.Functor.map_comp,
      reassoc_of% key]

/-- A `TensorPowers 𝒞` is a commutative algebra of `𝒞`: `C = C^{⊗pt}` with multiplication
`mult_{pt ⊔ pt → pt}` and unit `mult_{∅ → pt}` is a commutative monoid object (Mathlib's
`CommMon`), its axioms following from the four coherence fields and the right unit law.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
def TensorPowers.toCommMon {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] (T : TensorPowers 𝒞) : CommMon 𝒞 where
  X := T.pow.obj (.of PUnit)
  mon := TensorPowers.monObj T
  comm := letI := TensorPowers.monObj T
    { mul_comm := by
        have h := (T.powSum_symmetry (.of PUnit) (.of PUnit)).symm
        rw [← Iso.eq_inv_comp] at h
        change (β_ _ _).hom ≫ (T.powSum _ _).inv ≫ T.pow.map foldPt =
          (T.powSum _ _).inv ≫ T.pow.map foldPt
        rw [h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
          ← CategoryTheory.Functor.map_comp, hom_pUnit_ext (_ ≫ _) foldPt] }

/-- `I ↦ ℚ[x_i : i ∈ I]`, `φ ↦ rename φ` (the multiplication along the fibres of `φ`). -/
def polyPow : FintypeCat.{0} ⥤ ModuleCat.{0} ℚ where
  obj I := ModuleCat.of ℚ (MvPolynomial I ℚ)
  map φ := ModuleCat.ofHom (MvPolynomial.rename φ).toLinearMap
  map_id I := ModuleCat.hom_ext <| LinearMap.ext fun p => by
    change MvPolynomial.rename _ p = p
    exact (congrArg (fun g => MvPolynomial.rename g p) (funext (FintypeCat.id_apply I))).trans
      (MvPolynomial.rename_id_apply p)
  map_comp φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun p => by
    change MvPolynomial.rename _ p = MvPolynomial.rename ψ (MvPolynomial.rename φ p)
    rw [MvPolynomial.rename_rename]
    rfl

/-- `ℚ[x_i] ⊗ ℚ[x_j] ≃ ℚ[x_{I ⊔ J}]`, `p ⊗ q ↦ p q`. -/
theorem tensorEquivSum_tmul {I J : Type} (p : MvPolynomial I ℚ) (q : MvPolynomial J ℚ) :
    MvPolynomial.tensorEquivSum ℚ I J ℚ (p ⊗ₜ q) =
      MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q := by
  have hl : ((MvPolynomial.tensorEquivSum ℚ I J ℚ).toAlgHom.comp
      Algebra.TensorProduct.includeLeft) = MvPolynomial.rename Sum.inl :=
    MvPolynomial.algHom_ext fun i => by simp
  have hr : ((MvPolynomial.tensorEquivSum ℚ I J ℚ).toAlgHom.comp
      Algebra.TensorProduct.includeRight) = MvPolynomial.rename Sum.inr :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [← mul_one p, ← one_mul q, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one, one_mul,
    ← hl, ← hr]
  rfl

/-- `ℚ[x_i] ⊗ ℚ[x_j] ≅ ℚ[x_{I ⊔ J}]` in `ModuleCat ℚ`. -/
def polySumIso (I J : FintypeCat.{0}) :
    polyPow.obj I ⊗ polyPow.obj J ≅ polyPow.obj (FintypeCat.of (I ⊕ J)) :=
  (MvPolynomial.tensorEquivSum ℚ I J ℚ).toLinearEquiv.toModuleIso

/-- `p ⊗ q ↦ p q`. -/
theorem polySumIso_hom_tmul {I J : FintypeCat.{0}} (p : MvPolynomial I ℚ)
    (q : MvPolynomial J ℚ) : (polySumIso I J).hom.hom (p ⊗ₜ q) =
      MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q :=
  tensorEquivSum_tmul p q

/-- `mult_φ = rename φ`. -/
theorem polyPow_map_apply {I J : FintypeCat.{0}} (φ : I ⟶ J) (p : MvPolynomial I ℚ) :
    (polyPow.map φ).hom p = MvPolynomial.rename φ p := rfl

/-- `(p q) r = p (q r)` through `ℚ[x_i] ⊗ ℚ[x_j] ≅ ℚ[x_{I ⊔ J}]`. -/
theorem polySumIso_assoc (I J K : FintypeCat.{0}) :
    ((polySumIso I J).hom ▷ polyPow.obj K) ≫ (polySumIso (.of (I ⊕ J)) K).hom ≫
        polyPow.map (FintypeCat.homMk (X := .of (FintypeCat.of (I ⊕ J) ⊕ K))
          (Y := .of (I ⊕ FintypeCat.of (J ⊕ K))) (Equiv.sumAssoc I J K)) =
      (α_ (polyPow.obj I) (polyPow.obj J) (polyPow.obj K)).hom ≫
        (polyPow.obj I ◁ (polySumIso J K).hom) ≫ (polySumIso I (.of (J ⊕ K))).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃'
    fun (p : MvPolynomial I ℚ) (q : MvPolynomial J ℚ) (r : MvPolynomial K ℚ) => ?_
  change MvPolynomial.rename (Equiv.sumAssoc I J K) (MvPolynomial.tensorEquivSum ℚ (I ⊕ J) K ℚ
      (MvPolynomial.tensorEquivSum ℚ I J ℚ (p ⊗ₜ q) ⊗ₜ r)) =
    MvPolynomial.tensorEquivSum ℚ I (J ⊕ K) ℚ (p ⊗ₜ MvPolynomial.tensorEquivSum ℚ J K ℚ (q ⊗ₜ r))
  simp only [tensorEquivSum_tmul, map_mul, MvPolynomial.rename_rename, mul_assoc]
  rfl

/-- The MODEL: the commutative algebra `ℚ[x]` of `ModuleCat ℚ` as `I ↦ ℚ[x]^{⊗I} = ℚ[x_i : i ∈ I]`,
`C^{⊗(I ⊔ J)} ≅ C^{⊗I} ⊗ C^{⊗J}` by `MvPolynomial.tensorEquivSum`, multiplication along the
fibres of `φ` the renaming `x_i ↦ x_{φ(i)}`.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
def polyPowers : TensorPowers (ModuleCat.{0} ℚ) where
  pow := polyPow
  powEmpty := (MvPolynomial.isEmptyAlgEquiv ℚ PEmpty).toLinearEquiv.toModuleIso
  powSum I J := (polySumIso I J).symm
  powSum_natural {I I' J J'} f g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    refine ModuleCat.MonoidalCategory.tensor_ext
      fun (p : MvPolynomial I ℚ) (q : MvPolynomial J ℚ) => ?_
    change MvPolynomial.rename (Sum.map f g) (MvPolynomial.tensorEquivSum ℚ I J ℚ (p ⊗ₜ q)) =
      MvPolynomial.tensorEquivSum ℚ I' J' ℚ (MvPolynomial.rename f p ⊗ₜ MvPolynomial.rename g q)
    rw [tensorEquivSum_tmul, tensorEquivSum_tmul, map_mul, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    rfl
  powSum_leftUnitality I := by
    rw [← Iso.inv_comp_eq]
    refine ModuleCat.MonoidalCategory.tensor_ext
      fun (p : MvPolynomial PEmpty ℚ) (q : MvPolynomial I ℚ) => ?_
    change MvPolynomial.rename (Sum.elim PEmpty.elim id)
        (MvPolynomial.tensorEquivSum ℚ PEmpty I ℚ (p ⊗ₜ q)) =
      MvPolynomial.isEmptyAlgEquiv ℚ PEmpty p • q
    rw [tensorEquivSum_tmul, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    induction p using MvPolynomial.induction_on with
    | C a =>
      have ha : MvPolynomial.isEmptyAlgEquiv ℚ PEmpty (MvPolynomial.C a) = a := by
        rw [← MvPolynomial.isEmptyAlgEquiv_symm_apply, AlgEquiv.apply_symm_apply]
      rw [MvPolynomial.rename_C, ha, MvPolynomial.C_mul']
      exact congrArg (a • ·) (MvPolynomial.rename_id_apply q)
    | add p p' hp hp' => rw [map_add, add_mul, hp, hp', map_add, add_smul]
    | mul_X p i _ => exact i.elim
  powSum_associativity I J K := by
    simp only [Iso.symm_hom, ← whiskerLeftIso_inv, ← whiskerRightIso_inv]
    simp only [← Category.assoc, Iso.comp_inv_eq]
    simp only [Category.assoc, Iso.eq_inv_comp]
    exact polySumIso_assoc I J K
  powSum_symmetry I J := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    refine ModuleCat.MonoidalCategory.tensor_ext
      fun (p : MvPolynomial I ℚ) (q : MvPolynomial J ℚ) => ?_
    change MvPolynomial.rename Sum.swap (MvPolynomial.tensorEquivSum ℚ I J ℚ (p ⊗ₜ q)) =
      MvPolynomial.tensorEquivSum ℚ J I ℚ (q ⊗ₜ p)
    rw [tensorEquivSum_tmul, tensorEquivSum_tmul, map_mul, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename, mul_comm]
    rfl

/-- For `C = ℚ[x]`, `mult` along the fold `Bool → pt` sends `x_false x_true` to `x²`.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
theorem polyPow_map_fold :
    (polyPowers.pow.map (FintypeCat.homMk (X := .of Bool) (Y := .of PUnit) fun _ => ())).hom
      (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool ℚ) =
      (MvPolynomial.X PUnit.unit ^ 2 : MvPolynomial PUnit ℚ) := by
  change MvPolynomial.rename _ _ = _
  rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, sq]

/-- The fold `{0, 1} ↠ {0}` as an object of `TwArr` of the skeleton. -/
abbrev skFold : TwArr FintypeCat.Skeleton.{0} :=
  ⟨Arrow.mk (X := FintypeCat.Skeleton.mk 2) (Y := FintypeCat.Skeleton.mk 1) fun _ => ⟨(0 : Fin 1)⟩⟩

/-- `(ψ_I, ψ_J) = (fold, id) : ({0, 1} ↠ {0}) ⟶ (id : {0} → {0})`. -/
def skFoldHom : skFold ⟶ sk 1 :=
  ⟨fun _ => ⟨(0 : Fin 1)⟩, 𝟙 _, rfl⟩

/-- (11.1) on morphisms, `mult_{ψ_I} ⊗ (Δ_{ψ_J})_*`, for `C = ℚ[x]` at `(fold, id)`: it sends
`x_0 x_1 ⊗ s` to `x_0² ⊗ s`, for every sheaf theory `Shv` with values in `ℚ`-modules.
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
theorem twArrDiagram_map_fold (Shv : Type ⥤ ModuleCat.{0} ℚ) (X : Type)
    (s : Shv.obj ((diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj
      (FintypeCat.Skeleton.mk 1))))) :
    ((Ran.twArrDiagram polyPowers Shv X).map skFoldHom).hom
        ((MvPolynomial.X ⟨0⟩ * MvPolynomial.X ⟨1⟩ : MvPolynomial (ULift (Fin 2)) ℚ) ⊗ₜ[ℚ] s) =
      (MvPolynomial.X ⟨0⟩ ^ 2 : MvPolynomial (ULift (Fin 1)) ℚ) ⊗ₜ[ℚ] s := by
  have h : Shv.map ((diagonalPowers X).map (FintypeCat.Skeleton.incl.op.map
      (𝟙 (FintypeCat.Skeleton.mk 1)).op)) = 𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  change (polyPow.map _ ⊗ₘ Shv.map ((diagonalPowers X).map (FintypeCat.Skeleton.incl.op.map
      (𝟙 (FintypeCat.Skeleton.mk 1)).op))).hom _ = _
  rw [h]
  refine (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).trans ?_
  have hp : MvPolynomial.rename (fun _ : ULift (Fin 2) => (⟨0⟩ : ULift (Fin 1)))
      (MvPolynomial.X ⟨0⟩ * MvPolynomial.X ⟨1⟩ : MvPolynomial (ULift (Fin 2)) ℚ) =
      MvPolynomial.X ⟨0⟩ ^ 2 := by
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, sq]
  exact congrArg (· ⊗ₜ[ℚ] s) hp

/-- `X^∅` is the point: in `Prop` it holds even for `X = False`.
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
theorem diagonalPowers_empty (X : Prop) : (diagonalPowers X).obj (op (FintypeCat.of PEmpty)) :=
  (Pi.lift (fun j => PEmpty.elim j) : True ⟶ _).le trivial

/-- `X^{pt} = X`.
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
theorem diagonalPowers_unit (X : Prop) :
    (diagonalPowers X).obj (op (FintypeCat.of PUnit)) ↔ X :=
  ⟨fun h => (Pi.π (fun _ : PUnit => X) PUnit.unit).le h,
    fun h => (Pi.lift (fun _ : PUnit => homOfLE fun _ => h) : True ⟶ _).le trivial⟩

/-- `diagonalPowers X` is Mathlib's `piConst.obj X` on finite sets, wherever all small products
exist (`J ↦ ∏_J X`, `φ ↦ x ↦ x ∘ φ` on both sides).
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
def diagonalPowersIsoPiConst {𝒮 : Type u} [Category.{v} 𝒮] [HasProducts.{0} 𝒮]
    [HasFiniteProducts 𝒮] (X : 𝒮) :
    diagonalPowers X ≅ FintypeCat.incl.op ⋙ piConst.obj X :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun φ => Pi.hom_ext _ _ fun j => by
    simp only [diagonalPowers, piConst, Functor.comp_map, Functor.op_map, Iso.refl_hom,
      Category.id_comp, Category.comp_id, Pi.map'_comp_π]
    erw [Pi.lift_π]
    rfl

/-- (11.1) is contravariant in `J` through `X^J`: in `Prop` with `C = Vect_e`, `Shv = id` and
`X = False`, it holds at `(∅ → ∅)` (`X^∅ = pt`) and fails at `(pt → pt)` (`X^{pt} = X`).
Catalogue: rt-con-diagram-twarr-dgcat-c-i-shv-used-define-rep-ran. -/
theorem twArrDiagram_obj_empty_and_not_obj_one :
    (Ran.twArrDiagram unitPowers (𝟭 Prop) False).obj (sk 0) ∧
      ¬ (Ran.twArrDiagram unitPowers (𝟭 Prop) False).obj (sk 1) :=
  ⟨And.intro trivial ((Pi.lift fun j => j.down.elim0 : True ⟶ _).le trivial),
    fun h => (Pi.π (fun _ => False) ⟨(0 : Fin 1)⟩).le (And.right h)⟩

/-- AGKRRV Example 11.1.6: for `C = Vect_e`, `C_Ran ≃ Vect = Shv(pt)`; in `Prop` (`Shv = id`),
`C_Ran` holds for every `X`, even `X = False` where every `X^J`, `J ≠ ∅`, fails.
Catalogue: rt-con-category-c-ran. -/
theorem cRan_unit (X : Prop) : Ran.cRan unitPowers (𝟭 Prop) X :=
  (colimit.ι (Ran.twArrDiagram unitPowers (𝟭 Prop) X) (sk 0)).le
    (And.intro trivial ((Pi.lift fun j => j.down.elim0 : True ⟶ _).le trivial))

/-- With the zero sheaf theory (`Shv = False`), `C_Ran = 0`.
Catalogue: rt-con-category-c-ran. -/
theorem cRan_zero (X : Prop) : ¬ Ran.cRan unitPowers ((Functor.const Prop).obj False) X := by
  intro h
  rw [Ran.cRan, CompleteLattice.colimit_eq_iSup, iSup_Prop_eq] at h
  obtain ⟨j, hj⟩ := h
  exact And.right hj

/-- `C_Ran` is formed in `ModuleCat ℚ` (its colimit is over a small category). -/
example (T : TensorPowers (ModuleCat.{0} ℚ)) (Shv : Type ⥤ ModuleCat.{0} ℚ) (X : Type) :
    ModuleCat.{0} ℚ :=
  Ran.cRan T Shv X

/-- In `Prop`, `SHV(Ran_X) ↔ X` (`Ran_X = colim X^I` over non-empty `I`): the empty set is
excluded, else `X^∅ = True` would make it `True`.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
theorem sheaves_prop_iff (X : Prop) : Ran.sheaves (𝟭 Prop) X ↔ X := by
  rw [Ran.sheaves, CompleteLattice.colimit_eq_iSup, iSup_Prop_eq]
  refine ⟨fun ⟨I, hI⟩ => ?_, fun h => ⟨op ⟨⟨FintypeCat.Skeleton.mk 1⟩, Nat.one_pos⟩, ?_⟩⟩
  · exact (Pi.π (fun _ => X) ⟨⟨0, I.unop.property⟩⟩).le hI
  · exact (Pi.lift (fun _ => homOfLE fun _ => h) : True ⟶ _).le trivial

/-- With the zero sheaf theory (`Shv = False`), `SHV(Ran) = 0`.
Catalogue: rt-con-category-sheaves-ran-space-shv. -/
theorem sheaves_zero (X : Prop) : ¬ Ran.sheaves ((Functor.const Prop).obj False) X := by
  rw [Ran.sheaves, CompleteLattice.colimit_eq_iSup, iSup_Prop_eq]
  exact fun ⟨_, h⟩ => h

/-- `SHV(Ran)` is formed in `ModuleCat ℚ` (its colimit is over a small category). -/
example (Shv : Type ⥤ ModuleCat.{0} ℚ) (X : Type) : ModuleCat.{0} ℚ :=
  Ran.sheaves Shv X

/-- In `Prop`, a tensor product of a list is the conjunction. -/
theorem foldr_tensor_prop (l : List Prop) : l.foldr (· ⊗ ·) (𝟙_ Prop) ↔ ∀ p ∈ l, p := by
  induction l with
  | nil => exact ⟨fun _ p hp => by simp at hp, fun _ => trivial⟩
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h => ⟨And.left h, ih.1 (And.right h)⟩, fun h => And.intro h.1 (ih.2 h.2)⟩

/-- In `Prop`, `V_j = ⊗_{φ(i) = j} V_i` holds iff every `V_i` with `φ(i) = j` does.
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
theorem tensorAlongFibres_prop {I J : Type} [Fintype I] [DecidableEq J] (φ : I → J)
    (V : I → Prop) (j : J) : tensorAlongFibres φ V j ↔ ∀ i, φ i = j → V i := by
  rw [tensorAlongFibres, foldr_tensor_prop, List.forall_mem_map]
  simp [Finset.mem_toList]

/-- An empty fibre gives the unit: `V_j = 𝟙`.
Catalogue: rt-con-pushforward-tuple-representations-along-surjection-finite-se. -/
theorem tensorAlongFibres_empty_fibre {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {I J : Type} [Fintype I] [DecidableEq J] (φ : I → J) (V : I → C) (j : J)
    (h : ∀ i, φ i ≠ j) : tensorAlongFibres φ V j = 𝟙_ C := by
  rw [tensorAlongFibres, Finset.filter_eq_empty_iff.2 fun i _ => h i, Finset.toList_empty]
  rfl

section BoxProd

open ComplementaryLemmas CartesianMonoidalCategory SingularSupportSanity

variable {k : Type u} [Field k] {Y₁ Y₂ : Over (Spec (.of k))}

/-- `T*(Y₁ × Y₂) = T*Y₁ × T*Y₂`: the sum of a covector of `Y₁` and a covector of `Y₂` belongs to
`N₁ × N₂` exactly if they belong to `N₁` and `N₂`.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem mem_prod_iff {N₁ : Set (CotangentVector Y₁)} {N₂ : Set (CotangentVector Y₂)}
    (y : RationalPoint (Y₁ ⊗ Y₂)) (ξ₁ : CotangentSpace (y ≫ fst Y₁ Y₂))
    (ξ₂ : CotangentSpace (y ≫ snd Y₁ Y₂)) :
    ⟨y, codifferential (fst Y₁ Y₂) y ξ₁ + codifferential (snd Y₁ Y₂) y ξ₂⟩ ∈
      CotangentVector.prod N₁ N₂ ↔ ⟨_, ξ₁⟩ ∈ N₁ ∧ ⟨_, ξ₂⟩ ∈ N₂ := by
  refine ⟨fun ⟨η₁, η₂, h₁, h₂, h⟩ => ?_, fun ⟨h₁, h₂⟩ => ⟨ξ₁, ξ₂, h₁, h₂, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((codifferential_coprod_bijective y).1 (a₁ := (ξ₁, ξ₂))
    (a₂ := (η₁, η₂)) h)
  exact ⟨h₁, h₂⟩

/-- Every cotangent vector of `Y₁ × Y₂` belongs to `T*Y₁ × T*Y₂`.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem prod_univ : CotangentVector.prod (.univ : Set (CotangentVector Y₁))
    (.univ : Set (CotangentVector Y₂)) = .univ :=
  Set.eq_univ_of_forall fun v =>
    have ⟨⟨ξ₁, ξ₂⟩, h⟩ := (codifferential_coprod_bijective v.point).2 v.covector
    ⟨ξ₁, ξ₂, trivial, trivial, h.symm⟩

variable {P : MicrolocalSheafTheory.{w, v, u} k} (M : SingSuppExternalProduct P)
  (N₁ : {N : Set (CotangentVector Y₁) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N})
  (N₂ : {N : Set (CotangentVector Y₂) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N})

/-- (E.12) lands in `Shv_{N₁×N₂}(Y₁ × Y₂)`.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem boxProd_mem
    (F : (P.withSingSupp N₁.1).FullSubcategory × (P.withSingSupp N₂.1).FullSubcategory) :
    P.withSingSupp (CotangentVector.prod N₁.1 N₂.1) ((M.boxProd N₁ N₂).obj F).obj :=
  ((M.boxProd N₁ N₂).obj F).property

/-- `Shv_{T*Y}(Y) = Shv(Y)`.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem withSingSupp_univ (F : P.Shv Y₁) : P.withSingSupp Set.univ F :=
  Set.subset_univ _

attribute [local instance] HasDerivedCategory.standard

variable (k) in
/-- The external product of complexes of skyscraper sheaves at rational points: the stalk of
`F₁ ⊠ F₂` at `(y₁, y₂)` is the tensor product of the stalks of `F₁` at `y₁` and of `F₂` at `y₂`.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
def skyscraperProduct : SingSuppExternalProduct (skyscraperTheory k) where
  extProd Y₁ Y₂ := VectorFamily.externalProduct (· ≫ fst Y₁ Y₂) (· ≫ snd Y₁ Y₂)
  singSupp_extProd F₁ F₂ := by
    ext v
    refine (Set.ext_iff.1 (VectorFamily.support_externalProduct _ _ F₁ F₂) v.point).trans ?_
    obtain ⟨⟨ξ₁, ξ₂⟩, h⟩ := (codifferential_coprod_bijective v.point).2 v.covector
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨ξ₁, ξ₂, h₁, h₂, h.symm⟩, fun ⟨_, _, h₁, h₂, _⟩ => ⟨h₁, h₂⟩⟩

/-- The singular support of an external product of complexes of skyscraper sheaves. -/
theorem mem_singSupp_extProd_iff (F₁ : (skyscraperTheory k).Shv Y₁)
    (F₂ : (skyscraperTheory k).Shv Y₂) (v : CotangentVector (Y₁ ⊗ Y₂)) :
    v ∈ (skyscraperTheory k).singSupp (((skyscraperProduct k).extProd Y₁ Y₂).obj (F₁, F₂)) ↔
      v.point ≫ fst Y₁ Y₂ ∈ VectorFamily.support F₁ ∧
        v.point ≫ snd Y₁ Y₂ ∈ VectorFamily.support F₂ :=
  Set.ext_iff.1 (VectorFamily.support_externalProduct (· ≫ fst Y₁ Y₂) (· ≫ snd Y₁ Y₂) F₁ F₂)
    v.point

/-- The cotangent vectors at `y`, closed and conical. -/
def fibre (y : RationalPoint Y₁) :
    {N : Set (CotangentVector Y₁) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N} :=
  ⟨{v | v.point = y}, CotangentVector.isClosed_fiber y, fun _ hv _ _ => hv⟩

/-- The skyscraper sheaf `ℚ` at `y`, in `Shv_N(Y)` for `N` the fibre of `T*Y` at `y`. -/
def skyscraper (y : RationalPoint Y₁) :
    ((skyscraperTheory k).withSingSupp (fibre y).1).FullSubcategory :=
  ⟨skyscraperSum {y}, (singSupp_skyscraperSum {y}).subset⟩

/-- (E.12) on the skyscraper sheaves at `y₁` and `y₂`: the singular support of the value consists of
all cotangent vectors at `(y₁, y₂)`, so the value is not zero.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem singSupp_boxProd_skyscraper (y₁ : RationalPoint Y₁) (y₂ : RationalPoint Y₂) :
    (skyscraperTheory k).singSupp (((skyscraperProduct k).boxProd (fibre y₁) (fibre y₂)).obj
      (skyscraper y₁, skyscraper y₂)).obj = {v | v.point = lift y₁ y₂} := by
  ext v
  refine (mem_singSupp_extProd_iff (skyscraperSum {y₁}) (skyscraperSum {y₂}) v).trans ?_
  refine (and_congr (Set.ext_iff.1 (singSupp_skyscraperSum {y₁}) ⟨_, 0⟩)
    (Set.ext_iff.1 (singSupp_skyscraperSum {y₂}) ⟨_, 0⟩)).trans ?_
  refine ⟨fun ⟨h₁, h₂⟩ => CartesianMonoidalCategory.hom_ext _ _ (h₁.trans (lift_fst _ _).symm)
    (h₂.trans (lift_snd _ _).symm), fun hv => ?_⟩
  exact ⟨(congrArg (· ≫ fst Y₁ Y₂) hv).trans (lift_fst _ _),
    (congrArg (· ≫ snd Y₁ Y₂) hv).trans (lift_snd _ _)⟩

/-- Exclusion from `Shv_N`: on the affine line the skyscraper sheaf at `y` is not in `Shv_N` for `N`
the zero section, since its singular support contains the differential of the coordinate.
Catalogue: rt-con-functor-shv-n1-shv-n2-shv-n1-n2. -/
theorem not_withSingSupp_zeroSection (y : RationalPoint (line k)) :
    ¬ (skyscraperTheory k).withSingSupp (CotangentVector.zeroSection (line k))
      (skyscraperSum {y}) := fun h => by
  rw [MicrolocalSheafTheory.withSingSupp, singSupp_skyscraperSum] at h
  exact one_ne_zero ((smul_differential_coordinate_eq_zero_iff y 1).1 ((one_smul k _).trans
    (h (a := CotangentVector.differential (coordinate k) y) rfl)))

end BoxProd

section Betti

open ComplementaryLemmas BettiSheafTheory

/-- `Y` as the colimit of the one-object diagram `X`, for `X ≅ Y`. -/
def isoPresentation {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) :
    ColimitPresentation (Discrete PUnit.{1}) Y where
  diag := (Functor.const _).obj X
  ι := (Functor.const _).map e.hom
  isColimit :=
    { desc := fun s => e.inv ≫ s.ι.app ⟨⟨⟩⟩
      fac := fun s j => by
        obtain ⟨⟨⟩⟩ := j
        simp
      uniq := fun s m hm => by
        rw [← hm ⟨⟨⟩⟩]
        simp }

/-- Closure under colimits of shape `Discrete PUnit` is closure under isomorphisms. -/
theorem isClosedUnderIsomorphisms_of_discrete {C : Type*} [Category* C] (Q : ObjectProperty C)
    [Q.IsClosedUnderColimitsOfShape (Discrete PUnit.{1})] : Q.IsClosedUnderIsomorphisms where
  of_iso e h := Q.colimitsOfShape_le (Discrete PUnit.{1}) _
    ⟨{ toColimitPresentation := isoPresentation e, prop_diag_obj := fun _ => h }⟩

variable {e : Type} [Field e] {X : Over (Spec (.of ℂ))} [HasDerivedCategory.{w}
  (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]

/-- Membership in `SHV^B(X)` is membership in every localizing `Q` containing the union
of the `SHV^B_Λ(X)`. -/
theorem bettiSheaves_iff (F : Scheme.AllSheaves.{w} e X.left X.hom) : bettiSheaves e F ↔
    ∀ Q : ObjectProperty (Scheme.AllSheaves.{w} e X.left X.hom), Q.IsTriangulated →
      (∀ ι : Type, Q.IsClosedUnderColimitsOfShape (Discrete ι)) →
      (fun F => ∃ Λ, withSingSupp e Λ F) ≤ Q → Q F := by
  simp [bettiSheaves, sInf_apply, and_imp]

/-- `SHV^B_Λ(X) ⊆ SHV^B(X)` for each conical Lagrangian `Λ` (the colimit insertions).
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem withSingSupp_le_bettiSheaves
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    withSingSupp.{w} e Λ ≤ bettiSheaves e :=
  fun F h => (bettiSheaves_iff F).2 fun _ _ _ hQ => hQ _ ⟨Λ, h⟩

/-- The zero objects are Betti sheaves (`SingSupp 0 = ∅`, and `∅` is conical Lagrangian).
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_of_isZero {F : Scheme.AllSheaves.{w} e X.left X.hom} (hF : IsZero F) :
    bettiSheaves e F :=
  withSingSupp_le_bettiSheaves ⟨∅, SingularSupportBettiSanity.isConicalLagrangian_empty⟩ _
    (SingularSupportBettiSanity.withSingSupp_of_isZero _ hF)

variable (e X) in
/-- `SHV^B(X)` is closed under small coproducts.
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_isClosedUnderCoproducts (ι : Type) :
    (bettiSheaves.{w} e (X := X)).IsClosedUnderColimitsOfShape (Discrete ι) where
  colimitsOfShape_le F := fun ⟨h⟩ => (bettiSheaves_iff F).2 fun Q _ hQ _ =>
    Q.colimitsOfShape_le (Discrete ι) _
      ⟨h.ofLE fun G hG => (bettiSheaves_iff G).1 hG Q ‹_› hQ ‹_›⟩

variable (e X) in
/-- `SHV^B(X)` is closed under isomorphisms.
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_isClosedUnderIsomorphisms :
    (bettiSheaves.{w} e (X := X)).IsClosedUnderIsomorphisms :=
  have := bettiSheaves_isClosedUnderCoproducts.{w} e X PUnit
  isClosedUnderIsomorphisms_of_discrete _

variable (e X) in
/-- `SHV^B(X)` is a triangulated subcategory of `Shv^all(X)` (closed under shifts and cones).
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_isTriangulated : (bettiSheaves.{w} e (X := X)).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, bettiSheaves_of_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n :=
    { le_shift := fun F hF => (bettiSheaves_iff _).2 fun Q _ hQ hU =>
        Q.le_shift n F ((bettiSheaves_iff F).1 hF Q ‹_› hQ hU) }
  ext₂' T hT h₁ h₃ := ⟨T.obj₂, (bettiSheaves_iff _).2 fun Q _ hQ hU => by
    have := hQ PUnit
    have := isClosedUnderIsomorphisms_of_discrete Q
    obtain ⟨G, hG, ⟨e⟩⟩ := Q.ext_of_isTriangulatedClosed₂' T hT
      ((bettiSheaves_iff _).1 h₁ Q ‹_› hQ hU) ((bettiSheaves_iff _).1 h₃ Q ‹_› hQ hU)
    exact Q.prop_of_iso e.symm hG,
    ⟨Iso.refl _⟩⟩

open scoped Classical in
/-- The skyscraper sheaves at the complex points of `X` are Betti sheaves, for `X` locally of finite
type. Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_skyscraper [LocallyOfFiniteType X.hom] (y : RationalPoint X)
    {M : ModuleCat.{0} e} (hM : ¬ IsZero M) : bettiSheaves e
      ((DerivedCategory.singleFunctor _ 0).obj (skyscraperSheaf y.toComplexPoint M) :
        Scheme.AllSheaves.{w} e X.left X.hom) :=
  withSingSupp_le_bettiSheaves ⟨_, SingularSupportBettiSanity.isConicalLagrangian_fiber y⟩ _
    ((SingularSupportBettiSanity.withSingSupp_fiber_skyscraper_iff y y hM).2 rfl)

open SingularSupportBettiSanity (affineSpace) in
/-- The constant sheaves on the affine spaces `𝔸ⁿ` are Betti sheaves.
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem bettiSheaves_constantSheaf {e : Type} [Field e]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)] (n : ℕ)
    (M : ModuleCat.{0} e) [Nontrivial M] : bettiSheaves e
      ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} e)).obj M) :
        Scheme.AllSheaves.{w} e (affineSpace n).left (affineSpace n).hom) :=
  have : Smooth (affineSpace n).hom := HasRingHomProperty.Spec_iff.2
    (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩)
  withSingSupp_le_bettiSheaves ⟨_, SingularSupportBettiSanity.isConicalLagrangian_zeroSection⟩ _
    ((SingularSupportBettiSanity.withSingSupp_constantSheaf_iff _ M).2 subset_rfl)

open SingularSupportAllSheavesSanity (affineLineMap affinePt continuous_affinePt)

/-- The affine space of infinite dimension. -/
abbrev infiniteSpace : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial ℕ ℂ))))

/-- The line through two points of the affine space of infinite dimension, on functions. -/
def restrictToLine (a b : ℕ → ℂ) : MvPolynomial ℕ ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i => .C (a i) + .C (b i - a i) * .X

/-- The line through two points of the affine space of infinite dimension. -/
def lineThrough (a b : ℕ → ℂ) : Over.mk affineLineMap ⟶ infiniteSpace :=
  Over.homMk (Spec.map (CommRingCat.ofHom (restrictToLine a b).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg (fun f : ℂ →+* Polynomial ℂ => Spec.map (CommRingCat.ofHom f))
      (restrictToLine a b).comp_algebraMap)

/-- The value of a polynomial at a point of a line. -/
theorem eval_restrictToLine (a b : ℕ → ℂ) (c : ℂ) (p : MvPolynomial ℕ ℂ) :
    (restrictToLine a b p).eval c = MvPolynomial.eval (fun i => a i + (b i - a i) * c) p :=
  congrArg (fun f : MvPolynomial ℕ ℂ →+* ℂ => f p) (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom c).comp (restrictToLine a b).toRingHom)
    (g := MvPolynomial.eval (fun i => a i + (b i - a i) * c)) (by simp [restrictToLine])
    (by simp [restrictToLine]))

/-- The complex points at which a polynomial is not zero are dense. -/
theorem dense_basicOpen {p : MvPolynomial ℕ ℂ} (hp : p ≠ 0) :
    Dense {x : Scheme.ComplexPoints (R := ℂ) infiniteSpace.left infiniteSpace.hom |
      x.1 (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen p} := by
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun b => (h b).trans (map_zero _).symm)
  let a (i : ℕ) : ℂ := Spec.preimage x.1 (.X i)
  have h0 : Scheme.complexPointsMap _ (Over.w (lineThrough a b)) (affinePt 0) = x := by
    refine Subtype.ext ?_
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_preimage x.1]
    congr 1
    ext1
    refine MvPolynomial.ringHom_ext (fun z => ?_) fun i => ?_
    · have h1 : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial ℕ ℂ)) ≫ Spec.preimage x.1 =
          CommRingCat.ofHom (algebraMap ℂ ℂ) :=
        Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact x.2)
      refine Eq.trans ?_ (congrArg (fun f => f.hom z) h1).symm
      change (restrictToLine a b (.C z)).eval 0 = _
      simp [restrictToLine]
    · change (restrictToLine a b (.X i)).eval 0 = _
      simp [restrictToLine, a]
  have hd : Dense {c | (restrictToLine a b p).eval c ≠ 0} := by
    have h1 : restrictToLine a b p ≠ 0 := fun h => hb (by
      simpa [h] using (eval_restrictToLine a b 1 p).symm)
    refine (dense_univ.sdiff_finset (restrictToLine a b p).roots.toFinset).mono fun c hc h => ?_
    exact hc.2 (by simpa [h1] using h)
  obtain ⟨c, hc, hc'⟩ := hd.inter_open_nonempty _ (hO.preimage
    ((Scheme.continuous_complexPointsMap _ (Over.w (lineThrough a b))).comp continuous_affinePt))
      ⟨0, show Scheme.complexPointsMap _ (Over.w (lineThrough a b)) (affinePt 0) ∈ O from
        h0.symm ▸ hx⟩
  refine ⟨_, hc, fun h => hc' ?_⟩
  have : (restrictToLine a b p).eval c ∈ IsLocalRing.maximalIdeal ℂ := h
  simpa using this

/-- The closure of a conormal lies over the closure of the subscheme. -/
theorem image_mem_closure_range {k : Type u} [Field k] {X Z : Over (Spec (.of k))} (i : Z ⟶ X)
    {v : CotangentVector X} (hv : v ∈ closure (MicrolocalSheafTheory.conormal i)) :
    v.point.image ∈ closure (Set.range i.left) := by
  let := RationalPoint.zariskiTopology X
  have hc : Continuous fun v : CotangentVector X => v.point.image :=
    continuous_induced_dom.comp CotangentVector.continuous_point
  refine closure_minimal ?_ (isClosed_closure.preimage hc) hv
  rintro _ ⟨w, -, rfl⟩
  exact subset_closure ⟨w.point.image, rfl⟩

/-- Exclusion: the constant sheaf on the affine space of infinite dimension is not a Betti sheaf. No
smooth subscheme of this space is dense, so conical Lagrangians lie over proper closed subsets.
Catalogue: rt-con-betti-sheaves-shv-b-colimit-conical-algebraic-lagrangians. -/
theorem not_bettiSheaves_constantSheaf {e : Type} [Field e]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e)
      (TopCat.of (Scheme.ComplexPoints (R := ℂ) infiniteSpace.left infiniteSpace.hom)))] :
    ¬ bettiSheaves e ((DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (Opens.grothendieckTopology _) (ModuleCat.{0} e)).obj (.of e e)) :
        Scheme.AllSheaves.{w} e infiniteSpace.left infiniteSpace.hom) := by
  intro h
  have : Nonempty (TopCat.of
      (Scheme.ComplexPoints (R := ℂ) infiniteSpace.left infiniteSpace.hom)) :=
    ⟨Scheme.complexPointsMap _ (Over.w (lineThrough 0 0)) (affinePt 0)⟩
  refine not_hasZeroGerms_constantSheaf (.of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)
    ((bettiSheaves_iff _).1 h (zeroGermComplexes _ _) inferInstance inferInstance ?_ 0))
  rintro F ⟨Λ, hF⟩ n
  obtain ⟨m, Z, i, hl, hi, hΛ⟩ := Λ.2.2
  let η : PrimeSpectrum (MvPolynomial ℕ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hη (j : m) : η ∉ closure (Set.range (i j).left) := by
    intro h
    have := (hi j).1
    have := (hi j).2
    have : LocallyOfFiniteType ((i j).left ≫ Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial ℕ ℂ)))) := by
      have h1 : LocallyOfFiniteType (Z j).hom := inferInstance
      rwa [← Over.w (i j)] at h1
    refine not_dense_range_of_locallyOfFiniteType (i j).left fun x => ?_
    exact ((PrimeSpectrum.le_iff_specializes η x).1 bot_le).mem_closed isClosed_closure h
  obtain ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hp, hW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_compl fun h => (Set.mem_iUnion.1 h).elim hη :
        η ∈ (⋃ j, closure (Set.range (i j).left))ᶜ)
      (hl.closure.isClosed_iUnion fun _ => isClosed_closure).isOpen_compl
  refine .of_dense (dense_basicOpen (p := p) ?_) fun x hx => by_contra fun hn => ?_
  · rintro rfl
    exact hp (Submodule.zero_mem _)
  · let y : RationalPoint infiniteSpace := Over.homMk x.1 (x.2.trans (Spec.map_id _))
    have hy : (⟨y, 0⟩ : CotangentVector infiniteSpace) ∈ Λ.1 :=
      hF (AllSheaves.zero_mem_singSupp (n := n) hn)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hΛ ▸ hy)
    exact hW hx (Set.mem_iUnion.2 ⟨j, image_mem_closure_range (i j) hj⟩)

end Betti

end RanSpaceSheafSanity
