import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.UnitTuple
import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Complexes of D-modules without inverse images

Vector fields on the Gaussian integers kill `i`, and modulo two there is a vector field that sends
`i` to one.  So no complex of D-modules on the Gaussian integers represents the horizontal sections
of D-modules on all schemes over them, and the tuples of complexes of D-modules on all schemes
over the integers have no coCartesian lifts.

## Main results

* `DerivedGeometry.GaussianTuples.not_hasCoCartesianLifts`.
-/

universe u

noncomputable section

open CategoryTheory Opposite InfinityCat AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)
open DerivedGeometry.DifferentialOperatorSheafTests

namespace DerivedGeometry.GaussianTuples

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A multilinear map vanishes when one of the sections does. -/
theorem app_update_zero {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
    (φ : ComplexMultilinearMap f K L) (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι)
    (m n : ℤ) : φ.app U (Function.update x a ⟨m, 0⟩) n = 0 :=
  (φ.applyAt U x a m n).map_zero

/-- Let all vector fields on `X` kill the function `c`, and let a vector field on `Y` send its
pullback to one.  Then horizontal maps in one variable over `Y ⟶ X` vanish. -/
theorem app_eq_zero_of_isHorizontalMultilinear {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {ι : Type} [Fintype ι] [LinearOrder ι] [Subsingleton ι] (a : ι)
    {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    {φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj L)} (hφ : IsHorizontalMultilinear φ)
    {U : X.left.Opens} (c : Γ(X.left, U))
    (hc : ∀ (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U'), IsVectorField v →
      v.1 ⟨U', le_rfl⟩ (restrictSections X h c) = 0)
    (v : differentialOperatorsOn Y (f.left ⁻¹ᵁ U)) (hv : IsVectorField v)
    (hv1 : v.1 ⟨_, le_rfl⟩ ((f.left.app U).hom c) = 1)
    (y : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (n : ℤ) :
    φ.app U y n = 0 := by
  let x := fun b => (⟨(y b).1, 0⟩ : GradedSection ((forgetActionComplex X).obj (K b)) U)
  have hx : φ.app U x n = 0 := by
    rw [← Function.update_eq_self a x]
    exact app_update_zero φ U x a _ n
  have h := hφ U x n (fun _ => 1) (fun _ _ => c) (fun b _ => (y b).2) (fun b U' h w hw => by
    refine Eq.trans (b := 0) ((congrArg (operatorSMul _ w) (map_zero _)).trans
      (operatorSMul_zero _ w)) ((Fintype.sum_subsingleton _ 0).trans ?_).symm
    refine (congrArg (fun t => functionSMul _ t _) (hc U' h w hw)).trans ?_
    exact (congrArg (fun t => operatorSMul _ t _) (map_zero (mulOn X U'))).trans
      (zero_smul ((differentialOperatorSheaf X).obj.obj (op U')) _)) _ le_rfl v hv
  have hy : Function.update x a ⟨(x a).1, (y a).2⟩ = y := funext fun b => by
    obtain rfl := Subsingleton.elim a b
    exact Function.update_self _ _ _
  have h0 : operatorSMul (L.X n) v (restrictDSection (L.X n) le_rfl (φ.app U x n)) = 0 :=
    (congrArg (fun t => operatorSMul (L.X n) v (restrictDSection (L.X n) le_rfl t)) hx).trans
      ((congrArg _ (map_zero _)).trans (operatorSMul_zero _ v))
  have h1 := (h0.symm.trans h).trans ((Fintype.sum_subsingleton _ a).trans
    (Fintype.sum_subsingleton _ 0))
  rw [restrictSections_self, hv1] at h1
  have h2 := h1.trans ((congrArg (fun t => operatorSMul (L.X n) t _) (map_one (mulOn Y _))).trans
    (one_smul ((differentialOperatorSheaf Y).obj.obj (op (f.left ⁻¹ᵁ U))) _))
  rw [hy] at h2
  exact (ConcreteCategory.congr_hom ((L.X n).val.presheaf.map_id _) (φ.app U y n)).symm.trans
    h2.symm

/-- The map between the empty tuples over a map of schemes. -/
def emptyMap {X Y : P.FullSubcategory} (f : Y ⟶ X) :
    DModuleTuple.emptyTuple X ⟶ DModuleTuple.emptyTuple Y :=
  ⟨{ base := f.hom
     index := Fin.elim0
     map := fun j => j.elim0 }, fun j => j.elim0⟩

/-- A map from the empty tuple to the structure sheaf has the value one. -/
def IsOne {X Y : P.FullSubcategory}
    (F : DModuleTuple.emptyTuple X ⟶ DModuleTuple.singleObj Y (structureKFlat Y.obj)) : Prop :=
  ∀ U x, (F.1.map 0).app U x 0 = structureOne Y.obj (F.1.base.left ⁻¹ᵁ U)

/-- The value of a composite without variables. -/
theorem comp_app_empty {X : P.FullSubcategory} {B C : DModuleTuple P}
    (φ : DModuleTuple.emptyTuple X ⟶ B) (χ : B ⟶ C) (j : Fin C.arity) (U : X.obj.left.Opens)
    (x : ∀ i : {i : Fin 0 // (φ ≫ χ).1.index i = some j},
      GradedSection ((DModuleTuple.emptyTuple X).toKFlatTuple.complex i.1).obj U) (n : ℤ) :
    ((φ ≫ χ).1.map j).app U x n =
      (χ.1.map j).app (φ.1.base.left ⁻¹ᵁ U)
        (fun a => (φ.1.map a.1).out U fun b => b.1.elim0) n := by
  have hk : (ComplexMultilinearMap.koszulExponent
      (fun i => ((KFlatTuple.fiberEquiv φ.1.index χ.1.index j).symm i).1)
        fun i => (x i).1).negOnePow = 1 := by
    have : ComplexMultilinearMap.koszulExponent
      (fun i => ((KFlatTuple.fiberEquiv φ.1.index χ.1.index j).symm i).1)
        (fun i => (x i).1) = 0 := Finset.sum_eq_zero fun i _ => i.1.elim0
    rw [this, Int.negOnePow_zero]
  refine (congrArg (· • (χ.1.map j).app (φ.1.base.left ⁻¹ᵁ U) _ n) hk).trans
    ((one_smul _ _).trans ?_)
  refine congrArg (fun y => (χ.1.map j).app (φ.1.base.left ⁻¹ᵁ U) y n) (funext fun a => ?_)
  exact congrArg ((φ.1.map a.1).out U) (funext fun b => b.1.elim0)

/-- The function one is such a map over every map of schemes. -/
theorem isOne_emptyMap {X Y : P.FullSubcategory} (f : Y ⟶ X) :
    IsOne (emptyMap f ≫ DModuleTuple.unitMap Y) := fun U x =>
  (comp_app_empty _ _ 0 U x 0).trans (structureNullary_app Y.obj _ _ _)

/-- Let all vector fields on `X` kill the function `c`, and let a vector field on `Y` send its
pullback to one.  Then the unit on `X` has no inverse image on `Y`. -/
theorem structureOne_eq_zero (h : HasCoCartesianLifts (DModuleTuple.proj (P := P)))
    {X Y : P.FullSubcategory} (f : Y ⟶ X) (c : Γ(X.obj.left, ⊤))
    (hc : ∀ (U : X.obj.left.Opens) (v : differentialOperatorsOn X.obj U), IsVectorField v →
      v.1 ⟨U, le_rfl⟩ (restrictSections X.obj le_top c) = 0)
    (v : differentialOperatorsOn Y.obj ⊤) (hv : IsVectorField v)
    (hv1 : v.1 ⟨⊤, le_rfl⟩ ((f.hom.left.app ⊤).hom c) = 1) :
    structureOne Y.obj ⊤ = 0 := by
  let g : (DModuleTuple.proj (P := P)).obj (DModuleTuple.emptyTuple X) ⟶
      (op X, FinPtd.of.{u + 1} 1) := (𝟙 (op X), Fin.elim0)
  obtain ⟨⟨W, m, K⟩, φ, hφ⟩ := h _ g
  have hl : (DModuleTuple.proj (P := P)).IsHomLift g φ := hφ.toIsHomLift
  have e := IsHomLift.codomain_eq (DModuleTuple.proj (P := P)) g φ
  obtain rfl : W = X := congrArg (fun t => t.1.unop) e
  obtain rfl : m = 1 := congrArg (fun t => t.2.card) e
  let g' : (op W, FinPtd.of.{u + 1} 1) ⟶ (DModuleTuple.proj (P := P)).obj
    (DModuleTuple.singleObj Y (structureKFlat Y.obj)) := (f.op, some)
  have hgg : g ≫ g' = (DModuleTuple.proj (P := P)).map (emptyMap f ≫ DModuleTuple.unitMap Y) :=
    Prod.ext ((Category.id_comp _).trans (Category.comp_id (f.op)).symm) (funext fun i => i.elim0)
  have : (DModuleTuple.proj (P := P)).IsHomLift (g ≫ g') (emptyMap f ≫ DModuleTuple.unitMap Y) := by
    rw [hgg]
    exact IsHomLift.map _ _
  obtain ⟨χ, ⟨h1, h2⟩, -⟩ := hφ.universal_property' g' (emptyMap f ≫ DModuleTuple.unitMap Y)
  have hg' : g' = (DModuleTuple.proj (P := P)).map χ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (DModuleTuple.proj (P := P)) _ _ g' χ h1
  have hb : χ.1.base = f.hom := congrArg (fun t => t.1.unop.hom) hg'.symm
  have hi : χ.1.index 0 = some 0 := congrFun (congrArg Prod.snd hg'.symm) (0 : Fin 1)
  have one : IsOne (φ ≫ χ) := by rw [h2]; exact isOne_emptyMap f
  have val := (comp_app_empty φ χ 0 ⊤ (fun i => i.1.elim0) 0).symm.trans (one ⊤ fun i => i.1.elim0)
  refine val.symm.trans (app_eq_zero_of_isHorizontalMultilinear ⟨0, hi⟩ (χ.2 0) c ?_ v hv ?_ _ 0)
  · exact fun U _ w hw => hc U w hw
  · rw [hb]
    exact hv1

/-- The function one is not zero where functions are not. -/
theorem structureOne_ne_zero {k : Type u} [CommRing k] {Y : Over (Spec (CommRingCat.of k))}
    {U : Y.left.Opens} (h : (1 : Γ(Y.left, U)) ≠ 0) : structureOne Y U ≠ 0 := fun h0 => by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule Y)
  have h1 := congrArg ((DModuleMap.ofHom e.hom).app U) h0
  have h2 : (DModuleMap.ofHom e.hom).app U (structureOne Y U) = (1 : Γ(Y.left, U)) :=
    congrArg (fun t : structureModule Y ⟶ structureModule Y =>
      (DModuleMap.ofHom t).app U (1 : Γ(Y.left, U))) e.inv_hom_id
  exact h (h2.symm.trans (h1.trans (map_zero _)))

/-- The derivation `d/dε` of the dual numbers over the field with two elements. -/
def dualNumberDerivation : Derivation ℤ (DualNumber (ZMod 2)) (DualNumber (ZMod 2)) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => TrivSqZeroExt.inl x.snd
      map_zero' := rfl
      map_add' := fun x y => by simp }) fun x y => by
    change TrivSqZeroExt.inl (x * y).snd =
      x * TrivSqZeroExt.inl y.snd + y * TrivSqZeroExt.inl x.snd
    ext
    · simp; ring
    · simp
      have : (2 : ZMod 2) = 0 := rfl
      linear_combination (- x.snd * y.snd) * this

/-- The map from the Gaussian integers that sends `i` to `1 + ε`. -/
def gaussianReduction : GaussianInt →+* DualNumber (ZMod 2) :=
  Zsqrtd.lift ⟨1 + DualNumber.eps, TrivSqZeroExt.ext rfl rfl⟩

/-- The image of `i` has the derivative one. -/
theorem dualNumberDerivation_reduction : dualNumberDerivation (gaussianReduction ⟨0, 1⟩) = 1 := by
  have : gaussianReduction ⟨0, 1⟩ = 1 + DualNumber.eps := by simp [gaussianReduction]
  rw [this]
  exact TrivSqZeroExt.ext rfl rfl

/-- It gives a map of schemes over the integers. -/
def gaussianMap : specOver ℤ (DualNumber (ZMod 2)) ⟶ specOver ℤ GaussianInt :=
  Over.homMk (Spec.map (CommRingCat.ofHom gaussianReduction)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) (Subsingleton.elim _ _))

/-- Functions pull back along it by that map of rings. -/
theorem gaussianMap_app (a : GaussianInt) :
    (gaussianMap.left.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of GaussianInt)).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber (ZMod 2)))).inv.hom (gaussianReduction a) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom gaussianReduction)) a).symm

/-- Derivations are vector fields. -/
theorem isVectorField_derivationOperator {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) : IsVectorField (derivationOperator D) := fun _ a b =>
  germ_injective fun x => localDerivation_mul D (germ a x) (germ b x)

/-- In a localisation of the Gaussian integers two is no zero divisor. -/
theorem localized_eq_zero {S : Submonoid GaussianInt} (hS : (0 : GaussianInt) ∉ S)
    (z : LocalizedModule S GaussianInt) (h : z + z = 0) : z = 0 := by
  induction z using LocalizedModule.induction_on with | _ a s => ?_
  rw [LocalizedModule.mk_add_mk, ← LocalizedModule.zero_mk 1] at h
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h
  have h2 : (u : GaussianInt) * ((s : GaussianInt) * a + (s : GaussianInt) * a) = 0 := by
    simpa [Submonoid.smul_def] using hu
  have hu0 : (u : GaussianInt) ≠ 0 := fun h => hS (h ▸ u.2)
  have hs0 : (s : GaussianInt) ≠ 0 := fun h => hS (h ▸ s.2)
  have h3 : (s : GaussianInt) * a = 0 :=
    add_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hu0)
  rw [(mul_eq_zero.1 h3).resolve_left hs0, LocalizedModule.zero_mk]

/-- Vector fields on the Gaussian integers kill `i`. -/
theorem vectorField_gaussian {U : (specOver ℤ GaussianInt).left.Opens}
    {v : differentialOperatorsOn (specOver ℤ GaussianInt) U} (hv : IsVectorField v)
    {t : Γ((specOver ℤ GaussianInt).left, U)} (ht : t * t = -1) : v.1 ⟨U, le_rfl⟩ t = 0 := by
  have h0 : v.1 ⟨U, le_rfl⟩ 1 = 0 := by simpa using hv ⟨U, le_rfl⟩ 1 1
  have h1 := hv ⟨U, le_rfl⟩ t t
  rw [ht, map_neg, h0, neg_zero, ← mul_add] at h1
  have h2 : v.1 ⟨U, le_rfl⟩ t + v.1 ⟨U, le_rfl⟩ t = 0 := by
    linear_combination t * h1 + (v.1 ⟨U, le_rfl⟩ t + v.1 ⟨U, le_rfl⟩ t) * ht
  exact germ_injective fun x => localized_eq_zero
    (S := (show PrimeSpectrum GaussianInt from x.1).asIdeal.primeCompl)
    (fun h => h (Ideal.zero_mem _)) _ (congrArg (fun s => germ s x) h2)

/-- The function `i` has the square `-1`. -/
theorem gaussianI_mul_self : (Scheme.ΓSpecIso (CommRingCat.of GaussianInt)).inv.hom ⟨0, 1⟩ *
    (Scheme.ΓSpecIso (CommRingCat.of GaussianInt)).inv.hom ⟨0, 1⟩ = -1 := by
  rw [← map_mul, ← map_one (Scheme.ΓSpecIso (CommRingCat.of GaussianInt)).inv.hom, ← map_neg]
  exact congrArg _ (Zsqrtd.ext rfl rfl)

/-- The tuples of complexes of D-modules on all schemes over the integers have no coCartesian
lifts. -/
theorem not_hasCoCartesianLifts :
    ¬ HasCoCartesianLifts (DModuleTuple.proj
      (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))))) := fun h => by
  let X : (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))).FullSubcategory :=
    ⟨specOver ℤ GaussianInt, trivial⟩
  let Y : (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))).FullSubcategory :=
    ⟨specOver ℤ (DualNumber (ZMod 2)), trivial⟩
  let f : Y ⟶ X := ObjectProperty.homMk gaussianMap
  refine structureOne_ne_zero (Y := Y.obj) (U := ⊤) ?_ (structureOne_eq_zero h f
    ((Scheme.ΓSpecIso (CommRingCat.of GaussianInt)).inv.hom ⟨0, 1⟩) (fun U v hv => ?_)
    (derivationOperator dualNumberDerivation) (isVectorField_derivationOperator _) ?_)
  · intro h
    have h1 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber (ZMod 2)))).hom.hom h
    rw [map_one, map_zero] at h1
    exact one_ne_zero (α := ZMod 2) (congrArg TrivSqZeroExt.fst h1)
  · refine vectorField_gaussian hv ?_
    rw [← map_mul, gaussianI_mul_self, map_neg, map_one]
  · refine (congrArg ((derivationOperator dualNumberDerivation).1 ⟨⊤, le_rfl⟩)
      (gaussianMap_app ⟨0, 1⟩)).trans ((derivationOperator_apply _ _).trans ?_)
    rw [dualNumberDerivation_reduction, map_one]

end DerivedGeometry.GaussianTuples
