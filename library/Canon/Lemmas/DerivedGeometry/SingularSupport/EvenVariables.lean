import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellSubcomplex
import Canon.Lemmas.DerivedGeometry.SingularSupport.SurjectiveOperators

/-!
# Bounded homology after killing cycles of degree one

Let cells `z_l` of degree two be attached along cycles `e_l`, let odd derivations `δ_j` be dual to
the `e_l` up to boundaries, and let their operators on a semifree module `F` have null-homotopic
`p`-th powers.  The partial derivative by `z_j` is then minus a nilpotent operator on homology,
and an upper bound on the homology of `F` grows by at most `2 p` for each cell.

* `DerivedGeometry.CellExtension.homologyVanishes_baseChange_even`: the bound.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

open FreeExtension (monomialsIn monomial mapCoeff partialEven)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {E : CellExtension B}
  {F : SemifreeModule B.obj}

variable (E) in
/-- The partial derivative by a cell of degree two, on the extension. -/
noncomputable def cellPartial (o : E.Index) : E.total.obj.carrier →+ E.total.obj.carrier :=
  (partialEven (B := B) (n := E.degree) o).toAddMonoidHom

variable (E) in
/-- An odd derivation of the coefficients, on the extension. -/
noncomputable def cellDerivation (δ : oddDerivations B.obj) :
    E.total.obj.carrier →+ E.total.obj.carrier :=
  (mapCoeff (B := B) E.degree δ.1).toAddMonoidHom

/-- The coefficientwise action of an operator on the extension. -/
noncomputable def coefficientwise (f : E.total.obj.carrier →+ E.total.obj.carrier) :
    (F.baseChange E.incl.hom).toDGModule.carrier →+
      (F.baseChange E.incl.hom).toDGModule.carrier :=
  (Finsupp.mapRange.addMonoidHom f :
    (F.basis →₀ E.total.obj.carrier) →+ (F.basis →₀ E.total.obj.carrier))

theorem cellDerivation_incl (δ : oddDerivations B.obj) (a : B.obj.carrier) :
    E.cellDerivation δ (E.incl.hom.toAlgHom a) = E.incl.hom.toAlgHom (δ.1 a) :=
  FreeExtension.mapCoeff_monomial _ 0 a

theorem cellDerivation_mem {δ : oddDerivations B.obj} {N : ℤ} {a : E.total.obj.carrier}
    (ha : a ∈ E.total.obj.deg N) : E.cellDerivation δ a ∈ E.total.obj.deg (N - 1) :=
  FreeExtension.mapCoeff_mem ha

theorem cellDerivation_mul (δ : oddDerivations B.obj) (a b : E.total.obj.carrier) :
    E.cellDerivation δ (a * b) =
      E.cellDerivation δ a * b + Twist.twist E.total.obj a * E.cellDerivation δ b := by
  induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
  | zero => simp
  | add u v hu hv =>
    simp only [add_mul, map_add, hu, hv]
    abel
  | @homogeneous N u =>
    rw [Twist.twist_apply u.2, smul_mul_assoc]
    exact FreeExtension.mapCoeff_mul δ b u.2

theorem twist_cellDerivation (δ : oddDerivations B.obj) (a : E.total.obj.carrier) :
    Twist.twist E.total.obj (E.cellDerivation δ a) =
      -E.cellDerivation δ (Twist.twist E.total.obj a) := by
  induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  | @homogeneous N u =>
    rw [Twist.twist_apply (cellDerivation_mem u.2), Twist.twist_apply u.2, map_zsmul,
      Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul]

variable (hn : ∀ i, E.degree i = 2) (e : E.Index → B.obj.carrier)
  (hval : ∀ i, E.val i = monomial B E.degree 0 (e i))

section
include hn

theorem cellPartial_mul (o : E.Index) (a b : E.total.obj.carrier) :
    E.cellPartial o (a * b) = E.cellPartial o a * b + a * E.cellPartial o b :=
  FreeExtension.partialEven_mul hn o a b

theorem cellPartial_incl (o : E.Index) (a : B.obj.carrier) :
    E.cellPartial o (E.incl.hom.toAlgHom a) = 0 :=
  FreeExtension.partialEven_coeff hn o a

theorem cellPartial_mem (o : E.Index) {N : ℤ} {a : E.total.obj.carrier}
    (ha : a ∈ E.total.obj.deg N) : E.cellPartial o a ∈ E.total.obj.deg (N - 2) :=
  FreeExtension.partialEven_mem hn o ha

theorem cellPartial_twist (o : E.Index) (a : E.total.obj.carrier) :
    E.cellPartial o (Twist.twist E.total.obj a) = Twist.twist E.total.obj (E.cellPartial o a) := by
  induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | @homogeneous N u =>
    rw [Twist.twist_apply (cellPartial_mem hn o u.2), Twist.twist_apply u.2, map_zsmul,
      Int.negOnePow_sub, Int.negOnePow_even 2 even_two, mul_one]

include hval

theorem cellPartial_d (l : E.Index) (p : E.total.obj.carrier) :
    E.cellPartial l (E.total.obj.d p) = E.total.obj.d (E.cellPartial l p) := by
  classical
  refine sub_eq_zero.1 (FreeExtension.eq_zero_of_leibniz
    (partialEven l ∘ₗ FreeExtension.deriv E.val_mem - FreeExtension.deriv E.val_mem ∘ₗ partialEven l)
    1 (fun {N p} q hp => ?_) (fun a => ?_) (s := Set.univ) (fun i _ => ?_)
    (FreeExtension.mem_monomialsIn_univ p))
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, FreeExtension.deriv_mul E.val_mem q hp,
      FreeExtension.deriv_mul E.val_mem _ (FreeExtension.partialEven_mem hn l hp),
      FreeExtension.deriv_mul E.val_mem _ hp, map_add, map_zsmul,
      FreeExtension.partialEven_mul hn, Int.negOnePow_sub, Int.negOnePow_even 2 even_two, mul_one,
      one_mul, sub_mul, mul_sub, smul_sub, smul_add]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, FreeExtension.deriv_coeff,
      FreeExtension.partialEven_coeff hn, map_zero, sub_zero]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, FreeExtension.deriv_gen, hval,
      FreeExtension.partialEven_coeff hn, zero_sub, neg_eq_zero]
    rw [FreeExtension.gen, FreeExtension.partialEven_monomial,
      if_pos (FreeExtension.isAllowed_of_two hn _), map_nsmul]
    by_cases h : i = l
    · rw [h, tsub_self, FreeExtension.deriv_coeff, DGAlgCat.d_unit, map_zero, smul_zero]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), zero_smul]

/-- The anticommutator of an odd derivation of the coefficients with the differential. -/
theorem d_cellDerivation [Fintype E.Index] (δ : oddDerivations B.obj) (p : E.total.obj.carrier) :
    E.total.obj.d (E.cellDerivation δ p) + E.cellDerivation δ (E.total.obj.d p) =
      ∑ l, E.incl.hom.toAlgHom (δ.1 (e l)) * E.cellPartial l p := by
  classical
  let K : FreeExtension B E.degree →ₗ[k] FreeExtension B E.degree :=
    FreeExtension.deriv E.val_mem ∘ₗ mapCoeff E.degree δ.1 +
      mapCoeff E.degree δ.1 ∘ₗ FreeExtension.deriv E.val_mem -
        ∑ l, LinearMap.mulLeft k (monomial B E.degree 0 (δ.1 (e l))) ∘ₗ partialEven l
  have hK : ∀ q, K q = FreeExtension.deriv E.val_mem (mapCoeff E.degree δ.1 q) +
      mapCoeff E.degree δ.1 (FreeExtension.deriv E.val_mem q) -
        ∑ l, monomial B E.degree 0 (δ.1 (e l)) * partialEven l q := fun q => by
    simp [K, LinearMap.sum_apply]
  refine sub_eq_zero.1 ((hK p).symm.trans ?_)
  refine FreeExtension.eq_zero_of_leibniz K 0 (fun {N p} q hp => ?_) (fun a => ?_)
    (s := Set.univ) (fun i _ => ?_) (FreeExtension.mem_monomialsIn_univ p)
  · have he : ∀ l, δ.1 (e l) ∈ B.obj.deg 0 := fun l => by
      refine δ.2.1 (n := 1) ?_
      have h := FreeExtension.mem_deg.1 (E.val_mem l) ⟨0, FreeExtension.isAllowed_zero⟩
      rw [hval l, FreeExtension.coeff_monomial_self ⟨0, FreeExtension.isAllowed_zero⟩, hn l,
        FreeExtension.weight_zero] at h
      simpa using h
    have hcomm : ∀ l, monomial B E.degree 0 (δ.1 (e l)) * p =
        p * monomial B E.degree 0 (δ.1 (e l)) := fun l => by
      have h : E.incl.hom.toAlgHom (δ.1 (e l)) * (show E.total.obj.carrier from p) = _ :=
        E.total.property (m := 0) (FreeExtension.monomial_mem_deg (he l) (by simp)) hp
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact h
    simp only [hK, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      FreeExtension.deriv_mul E.val_mem q hp, FreeExtension.mapCoeff_mul δ q hp, map_add, map_zsmul,
      FreeExtension.deriv_mul E.val_mem q (FreeExtension.mapCoeff_mem hp),
      FreeExtension.deriv_mul E.val_mem _ hp, FreeExtension.mapCoeff_mul δ _ hp,
      FreeExtension.mapCoeff_mul δ q (FreeExtension.deriv_mem E.val_mem hp), sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, FreeExtension.partialEven_mul hn,
      Finset.sum_add_distrib, smul_add, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Int.negOnePow_sub, Int.negOnePow_one, ← mul_assoc, hcomm]
    simp only [mul_neg, mul_one, Units.val_neg, neg_smul]
    abel
  · simp only [hK, FreeExtension.mapCoeff_monomial, FreeExtension.deriv_coeff,
      FreeExtension.partialEven_coeff hn, mul_zero, Finset.sum_const_zero, sub_zero, ← map_add,
      δ.2.2.2, add_neg_cancel, map_zero]
  · rw [hK, FreeExtension.deriv_gen, hval, FreeExtension.mapCoeff_monomial, FreeExtension.gen,
      FreeExtension.mapCoeff_monomial, oddDerivations_one, map_zero, map_zero, zero_add,
      Finset.sum_eq_single i, FreeExtension.partialEven_monomial,
      if_pos (FreeExtension.isAllowed_of_two hn _), Finsupp.single_eq_same, one_smul, tsub_self]
    · rw [← FreeExtension.one_def, mul_one, sub_self]
    · intro l _ hl
      rw [FreeExtension.partialEven_monomial, if_pos (FreeExtension.isAllowed_of_two hn _),
        Finsupp.single_eq_of_ne hl, zero_smul, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h

end

section Module

variable {s : Set E.Index}

theorem coefficientwise_mem_moduleIn {f : E.total.obj.carrier →+ E.total.obj.carrier}
    (hf : ∀ p ∈ monomialsIn B E.degree s, f p ∈ monomialsIn B E.degree s)
    {x : (F.baseChange E.incl.hom).toDGModule.carrier} (hx : x ∈ E.moduleIn F s) :
    coefficientwise f x ∈ E.moduleIn F s :=
  fun i => hf _ (hx i)

theorem coefficientwise_mem_deg {f : E.total.obj.carrier →+ E.total.obj.carrier} {r : ℤ}
    (hf : ∀ {N : ℤ} {a : E.total.obj.carrier}, a ∈ E.total.obj.deg N → f a ∈ E.total.obj.deg (N - r))
    {n : ℤ} {x : (F.baseChange E.incl.hom).toDGModule.carrier}
    (hx : x ∈ (F.baseChange E.incl.hom).toDGModule.deg n) :
    coefficientwise f x ∈ (F.baseChange E.incl.hom).toDGModule.deg (n - r) :=
  fun i => (sub_right_comm n ((F.baseChange E.incl.hom).degree i) r) ▸ hf (hx i)

theorem mapCoeff_mem_monomialsIn (δ : B.obj.carrier →ₗ[k] B.obj.carrier)
    {p : FreeExtension B E.degree} (hp : p ∈ monomialsIn B E.degree s) :
    mapCoeff E.degree δ p ∈ monomialsIn B E.degree s := by
  refine FreeExtension.monomialsIn_induction
    (C := fun p => mapCoeff E.degree δ p ∈ monomialsIn B E.degree s) hp (by simp)
    (fun p q h h' => by rw [map_add]; exact add_mem h h') fun d i a _ hd => ?_
  rw [FreeExtension.mapCoeff_monomial]
  exact FreeExtension.monomial_mem_monomialsIn hd _

theorem homBaseChange_mem_moduleIn (m : ℤ) (f : F.toDGModule.carrier →+ F.toDGModule.carrier)
    (hm : ∀ p ∈ monomialsIn B E.degree s,
      Twist.twistPow E.total.obj m p ∈ monomialsIn B E.degree s)
    {x : (F.baseChange E.incl.hom).toDGModule.carrier} (hx : x ∈ E.moduleIn F s) :
    (show (F.baseChange E.incl.hom).toDGModule.carrier from
      SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom m f x) ∈ E.moduleIn F s := by
  let x' : F.basis →₀ E.total.obj.carrier := x
  let M : (F.basis →₀ E.total.obj.carrier) →+ (F.basis →₀ E.total.obj.carrier) :=
    SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom m f
  change ∀ i, (M x') i ∈ monomialsIn B E.degree s
  intro i
  rw [← x'.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Submodule.sum_mem (monomialsIn B E.degree s) fun j _ => ?_
  rw [show M (Finsupp.single j (x' j)) = _ from SemifreeModule.homBaseChange_single j (x' j)]
  exact FreeExtension.mul_mem_monomialsIn (hm _ (hx j)) (incl_mem_monomialsIn _)

end Module

section Coefficientwise

open SemifreeModule (baseChangeUnit)

variable (F) in
/-- A combination with one term is a multiple of a generator. -/
theorem single_eq_smul_unit (i : F.basis) (a : E.total.obj.carrier) :
    (Finsupp.single i a : F.basis →₀ E.total.obj.carrier) =
      a • F.baseChangeUnit E.incl.hom (F.gen i).val := by
  change _ = a • F.toBaseChange E.incl.hom (Finsupp.single i 1)
  rw [show F.toBaseChange E.incl.hom (Finsupp.single i 1) =
      Finsupp.single i (E.incl.hom.toAlgHom 1) from
    Finsupp.mapRange_single (hf := map_zero E.incl.hom.toAlgHom) .., map_one, Finsupp.smul_single,
    smul_eq_mul, mul_one]

variable (F) in
/-- Additive maps out of a base change agree as soon as they agree on multiples of generators. -/
theorem baseChange_addHom_ext {N : Type*} [AddCommGroup N]
    {u v : (F.baseChange E.incl.hom).toDGModule.carrier →+ N}
    (h : ∀ (i : F.basis) (a : E.total.obj.carrier),
      u (a • F.baseChangeUnit E.incl.hom (F.gen i).val) =
        v (a • F.baseChangeUnit E.incl.hom (F.gen i).val)) : u = v := by
  refine (Finsupp.addHom_ext fun i a => ?_ :
    (u : (F.basis →₀ E.total.obj.carrier) →+ N) = v)
  exact (congrArg u (single_eq_smul_unit F i a)).trans
    ((h i a).trans (congrArg v (single_eq_smul_unit F i a).symm))

theorem coefficientwise_cellDerivation_smul (δ : oddDerivations B.obj) (a : E.total.obj.carrier)
    (x : (F.baseChange E.incl.hom).toDGModule.carrier) :
    coefficientwise (E.cellDerivation δ) (a • x) = E.cellDerivation δ a • x +
      Twist.twist E.total.obj a • coefficientwise (E.cellDerivation δ) x :=
  Finsupp.ext fun _ => cellDerivation_mul δ a _

theorem coefficientwise_cellDerivation_unit (δ : oddDerivations B.obj)
    (y : F.toDGModule.carrier) :
    coefficientwise (E.cellDerivation δ) (F.baseChangeUnit E.incl.hom y) =
      F.baseChangeUnit E.incl.hom (F.connection δ y) :=
  Finsupp.ext fun _ => cellDerivation_incl δ _

omit [Algebra ℚ k] in
theorem connection_gen (δ : oddDerivations B.obj) (i : F.basis) :
    F.connection δ (F.gen i).val = 0 :=
  (Finsupp.mapRange_single (hf := map_zero _) ..).trans
    ((congrArg (Finsupp.single i) (oddDerivations_one δ)).trans (Finsupp.single_zero i))

include hn

theorem coefficientwise_cellPartial_smul (o : E.Index) (a : E.total.obj.carrier)
    (x : (F.baseChange E.incl.hom).toDGModule.carrier) :
    coefficientwise (E.cellPartial o) (a • x) =
      E.cellPartial o a • x + a • coefficientwise (E.cellPartial o) x :=
  Finsupp.ext fun _ => cellPartial_mul hn o a _

theorem coefficientwise_cellPartial_unit (o : E.Index) (y : F.toDGModule.carrier) :
    coefficientwise (E.cellPartial o) (F.baseChangeUnit E.incl.hom y) = 0 :=
  Finsupp.ext fun _ => cellPartial_incl hn o _

include hval

theorem coefficientwise_cellPartial_d (o : E.Index)
    (x : (F.baseChange E.incl.hom).toDGModule.carrier) :
    coefficientwise (E.cellPartial o) ((F.baseChange E.incl.hom).toDGModule.d x) =
      (F.baseChange E.incl.hom).toDGModule.d (coefficientwise (E.cellPartial o) x) := by
  refine DFunLike.congr_fun (baseChange_addHom_ext F
    (u := (coefficientwise (E.cellPartial o)).comp (F.baseChange E.incl.hom).toDGModule.d)
    (v := (F.baseChange E.incl.hom).toDGModule.d.comp (coefficientwise (E.cellPartial o)))
    fun i a => ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, SemifreeModule.d_smul_any,
    SemifreeModule.baseChangeUnit_d, map_add, coefficientwise_cellPartial_smul hn,
    coefficientwise_cellPartial_smul hn, coefficientwise_cellPartial_smul hn,
    coefficientwise_cellPartial_unit hn, coefficientwise_cellPartial_unit hn]
  simp only [smul_zero, add_zero, SemifreeModule.d_smul_any, SemifreeModule.baseChangeUnit_d,
    cellPartial_twist hn, cellPartial_d hn e hval]

/-- The anticommutator of the coefficientwise odd derivation with the differential. -/
theorem d_coefficientwise_cellDerivation [Fintype E.Index] (δ : oddDerivations B.obj)
    (x : (F.baseChange E.incl.hom).toDGModule.carrier) :
    (F.baseChange E.incl.hom).toDGModule.d (coefficientwise (E.cellDerivation δ) x) +
        coefficientwise (E.cellDerivation δ) ((F.baseChange E.incl.hom).toDGModule.d x) =
      (∑ o, E.incl.hom.toAlgHom (δ.1 (e o)) • coefficientwise (E.cellPartial o) x) +
        (show (F.baseChange E.incl.hom).toDGModule.carrier from
          SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom (-2) (F.chiMap δ) x) := by
  let T := (F.baseChange E.incl.hom).toDGModule
  let Φ : T.carrier →+ T.carrier :=
    SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom (-2) (F.chiMap δ)
  let R : T.carrier →+ T.carrier := AddMonoidHom.mk'
    (fun x => ∑ o, E.incl.hom.toAlgHom (δ.1 (e o)) • coefficientwise (E.cellPartial o) x)
    fun x y => by simp only [map_add, smul_add, Finset.sum_add_distrib]
  refine DFunLike.congr_fun (baseChange_addHom_ext F
    (u := T.d.comp (coefficientwise (E.cellDerivation δ)) +
      (coefficientwise (E.cellDerivation δ)).comp T.d)
    (v := R + Φ) fun i a => ?_) x
  have hchi : F.chiMap δ (F.gen i).val = F.connection δ (F.toDGModule.d (F.gen i).val) :=
    F.chiMap_gen δ i
  have hΦg : Φ (a • F.baseChangeUnit E.incl.hom (F.gen i).val) =
      a • F.baseChangeUnit E.incl.hom (F.chiMap δ (F.gen i).val) :=
    (congrArg Φ (single_eq_smul_unit F i a).symm).trans
      ((SemifreeModule.homBaseChange_single (F := F) (G := F) i a).trans
        (congrArg (· • F.baseChangeUnit E.incl.hom (F.chiMap δ (F.gen i).val)) (by
          rw [Twist.twistPow, if_pos (by decide : Even (-2 : ℤ)), AddMonoidHom.id_apply])))
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  rw [hΦg]
  simp only [R, T, AddMonoidHom.mk'_apply, coefficientwise_cellPartial_smul hn,
    coefficientwise_cellPartial_unit hn, smul_zero, add_zero, smul_smul, ← Finset.sum_smul,
    ← d_cellDerivation hn e hval δ a, coefficientwise_cellDerivation_smul,
    coefficientwise_cellDerivation_unit, connection_gen, map_zero, SemifreeModule.d_smul_any,
    SemifreeModule.baseChangeUnit_d, map_add, hchi, twist_twist, twist_cellDerivation, add_smul,
    neg_smul]
  abel

omit hn hval

theorem d_homBaseChange {n : ℤ} {f : F.toDGModule.carrier →+ F.toDGModule.carrier}
    (hf : f ∈ DGModule.gradedHom F.toDGModule F.toDGModule n) (i : F.basis)
    (a : E.total.obj.carrier) :
    DGModule.homD (F.baseChange E.incl.hom).toDGModule (F.baseChange E.incl.hom).toDGModule n
        (SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom n f)
        (a • F.baseChangeUnit E.incl.hom (F.gen i).val) =
      Twist.twistPow E.total.obj (n - 1) a • F.baseChangeUnit E.incl.hom
        (DGModule.homD F.toDGModule F.toDGModule n f (F.gen i).val) := by
  rw [SemifreeModule.homD_homBaseChange hf]
  refine (congrArg _ (single_eq_smul_unit F i a).symm).trans ?_
  exact SemifreeModule.homBaseChange_single i a

end Coefficientwise

include hn hval in
/-- **Killing cycles of degree one.** -/
theorem homologyVanishes_baseChange_even [Fintype E.Index] [DecidableEq E.Index]
    (δ : E.Index → oddDerivations B.obj) (b : E.Index → E.Index → B.obj.carrier)
    (hb : ∀ j l, b j l ∈ B.obj.deg 1)
    (hδ : ∀ j l, (δ j).1 (e l) = (if j = l then 1 else 0) + B.obj.d (b j l)) {p : ℕ}
    (hnil : ∀ j, ∃ h ∈ DGModule.gradedHom F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1),
      ∀ x, F.toDGModule.d (h x) + h (F.toDGModule.d x) = (⇑(F.chiMap (δ j)))^[p] x)
    {c : ℤ} (hF : ∀ m, c < m → F.toDGModule.HomologyVanishes m) {m : ℤ}
    (hm : c + 2 * p * Fintype.card E.Index < m) :
    (F.baseChange E.incl.hom).toDGModule.HomologyVanishes m := by
  have hval' : ∀ i, E.val i ∈ monomialsIn B E.degree ∅ := fun i => by
    rw [hval i]
    exact FreeExtension.monomial_mem_monomialsIn (by simp) _
  let T := (F.baseChange E.incl.hom).toDGModule
  let idx : E.Index ≃ Fin (Fintype.card E.Index) := Fintype.equivFin E.Index
  let s : ℕ → Set E.Index := fun j => {i | (idx i : ℕ) < j}
  let S : ℕ → AddSubgroup T.carrier := fun j => E.moduleIn F (s j)
  have htop : ∀ x, x ∈ S (Fintype.card E.Index) := fun x i =>
    FreeExtension.monomialsIn_mono (fun a _ => (idx a).2) (mem_moduleIn_univ x i)
  intro x hx
  obtain ⟨hxm, hdx⟩ := AddSubgroup.mem_inf.1 hx
  have h0 : ∀ n, c < n → ∀ z ∈ S 0 ⊓ T.deg n, T.d z = 0 →
      z ∈ (S 0 ⊓ T.deg (n + 1)).map T.d := by
    intro n hcn z hz hdz
    have hs : s 0 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun i hi => Nat.not_lt_zero _ hi
    obtain ⟨hzS, hzn⟩ := AddSubgroup.mem_inf.1 hz
    simp only [S, hs] at hzS ⊢
    obtain ⟨w, hwS, hw, hdw⟩ := exists_primitive_moduleIn_empty (hF n hcn) hzS hzn hdz
    exact ⟨w, ⟨hwS, hw⟩, hdw⟩
  rcases Nat.eq_zero_or_pos (Fintype.card E.Index) with hz | hpos
  · obtain ⟨w, hw, hdw⟩ := h0 m (by simpa [hz] using hm) x ⟨hz ▸ htop x, hxm⟩ hdx
    exact ⟨w, hw.2, hdw⟩
  let l : ℕ → E.Index := fun j => idx.symm ⟨min j (Fintype.card E.Index - 1), by omega⟩
  have hl : ∀ j, l j ∈ s (j + 1) := fun j => by
    show (idx (l j) : ℕ) < j + 1
    simp only [l, Equiv.apply_symm_apply]
    omega
  have hins : ∀ j, s (j + 1) ⊆ insert (l j) (s j) := fun j i (hi : (idx i : ℕ) < j + 1) => by
    by_cases h : (idx i : ℕ) < j
    · exact Or.inr h
    · left
      refine idx.injective (Fin.ext ?_)
      simp only [l, Equiv.apply_symm_apply]
      have := (idx i).2
      omega
  let D : E.Index → T.carrier →+ T.carrier := fun o => coefficientwise (E.cellPartial o)
  have hDS : ∀ (o : E.Index) (j : ℕ) {y : T.carrier}, y ∈ S j → D o y ∈ S j := fun o j _ hy =>
    coefficientwise_mem_moduleIn
      (fun q hq => FreeExtension.partialEven_mem_monomialsIn hn o hq) hy
  let Φ : E.Index → T.carrier →+ T.carrier := fun o =>
    SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom (-2) (F.chiMap (δ o))
  have htw : ∀ (i : ℤ), Even i → ∀ q : E.total.obj.carrier, Twist.twistPow E.total.obj i q = q :=
    fun i hi q => by rw [Twist.twistPow, if_pos hi, AddMonoidHom.id_apply]
  have hΦmem : ∀ o, Φ o ∈ DGModule.gradedHom T T (-2) := fun o =>
    SemifreeModule.homBaseChange_mem (F := F) (G := F) (F.chiMap_mem _).1
  have hΦd : ∀ o y, Φ o (T.d y) = T.d (Φ o y) := fun o y => by
    have h : DGModule.homD T T (-2) (Φ o) = 0 := baseChange_addHom_ext F fun i a => by
      rw [d_homBaseChange (F.chiMap_mem (δ o)).1,
        show DGModule.homD F.toDGModule F.toDGModule (-2) (F.chiMap (δ o)) = 0 from
          (F.chiMap_mem (δ o)).2, AddMonoidHom.zero_apply, map_zero, smul_zero,
        AddMonoidHom.zero_apply]
    have h' := DFunLike.congr_fun h y
    rw [DGModule.homD_apply, Int.negOnePow_even _ (by decide : Even (-2 : ℤ)), Units.val_one,
      one_smul, AddMonoidHom.zero_apply] at h'
    exact (sub_eq_zero.1 h').symm
  have hΦiter : ∀ (o : E.Index) (q : ℕ) (i : F.basis) (a : E.total.obj.carrier),
      (⇑(Φ o))^[q] (a • F.baseChangeUnit E.incl.hom (F.gen i).val) =
        a • F.baseChangeUnit E.incl.hom ((⇑(F.chiMap (δ o)))^[q] (F.gen i).val) := by
    intro o q i a
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, DGModule.map_smul_twist (hΦmem o),
        htw _ (by decide), Function.iterate_succ_apply']
      exact congrArg (a • ·) (SemifreeModule.homBaseChange_toBaseChange (F := F) (G := F)
        (φ := E.incl.hom) (F.chiMap_mem (δ o)).1 _)
  refine Exists.elim (SurjectiveOperators.exists_primitive (deg := T.deg) (d := T.d)
    (S := S) (D := fun j => D (l j)) (Φ := fun j => Φ (l j))
    (fun j y hy i => FreeExtension.monomialsIn_mono
      (fun a (ha : (idx a : ℕ) < j) => show (idx a : ℕ) < j + 1 by omega) (hy i))
    (fun j => coefficientwise_cellPartial_d hn e hval (l j)) (fun j => hΦd (l j))
    (fun j n y hy => ⟨hDS _ _ hy.1, coefficientwise_mem_deg (cellPartial_mem hn _) hy.2⟩)
    (fun j n y hy => ⟨d_mem_moduleIn hval' hy.1, T.d_mem hy.2⟩)
    (fun j y hy hDy i => FreeExtension.mem_monomialsIn_of_partialEven_eq_zero hn
      (FreeExtension.monomialsIn_mono (hins j) (hy i))
      (DFunLike.congr_fun (F := F.basis →₀ E.total.obj.carrier) hDy i))
    (fun j n y hy => ?_)
    (fun j n y hy => ⟨homBaseChange_mem_moduleIn _ _
      (fun q hq => (congrArg (fun r : FreeExtension B E.degree => r ∈ monomialsIn B E.degree _)
        (htw (-2) (by decide) q)).mpr hq) hy.1,
      (sub_eq_add_neg n 2) ▸ (hΦmem (l j)).1 hy.2⟩)
    (fun j n z hz hdz => ?_) T.d_d (p := p) (fun j n z hz hdz => ?_) h0
    (Fintype.card E.Index) hm ⟨htop x, hxm⟩ hdx) fun w hw => ⟨w, hw.1.2, hw.2⟩
  · classical
    let y' : F.basis →₀ FreeExtension B E.degree := y
    choose q hqS hqn hq using fun i : F.basis =>
      FreeExtension.exists_partialEven_eq hn (hl j) (hy.1 i) (hy.2 i)
    refine ⟨(y'.support.sum fun i => Finsupp.single i (q i) :
      F.basis →₀ FreeExtension B E.degree), ⟨fun i => ?_, fun (i : F.basis) => ?_⟩,
        Finsupp.ext fun (i : F.basis) => ?_⟩
    · change (y'.support.sum fun i => Finsupp.single i (q i)) i ∈ _
      rw [Finsupp.finsetSum_apply]
      exact Submodule.sum_mem _ fun o _ => by
        rw [Finsupp.single_apply]; split_ifs with h
        exacts [h ▸ hqS o, zero_mem _]
    · change (y'.support.sum fun i => Finsupp.single i (q i)) i ∈
        FreeExtension.deg B E.degree (n + 2 - F.degree i)
      rw [Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun o _ => ?_
      rw [Finsupp.single_apply]; split_ifs with h
      · subst h
        exact (sub_add_eq_add_sub n (F.degree o) 2) ▸ hqn o
      · exact zero_mem _
    · change partialEven (l j) ((y'.support.sum fun i => Finsupp.single i (q i)) i) = y' i
      rw [Finsupp.finsetSum_apply, map_sum]
      simp only [Finsupp.single_apply, apply_ite (partialEven (l j)), map_zero, Finset.sum_ite_eq']
      split_ifs with h
      exacts [hq i, (Finsupp.notMem_support_iff.1 h).symm]
  · have hC := d_coefficientwise_cellDerivation hn e hval (δ (l j)) z
    rw [hdz, map_zero, add_zero] at hC
    have hd : ∀ o, T.d (E.incl.hom.toAlgHom (b (l j) o) • D o z) =
        E.incl.hom.toAlgHom (B.obj.d (b (l j) o)) • D o z := fun o => by
      rw [SemifreeModule.d_smul_any, ← coefficientwise_cellPartial_d hn e hval o, hdz, map_zero,
        smul_zero, add_zero, E.incl.hom.map_d]
    refine ⟨coefficientwise (E.cellDerivation (δ (l j))) z -
      ∑ o, E.incl.hom.toAlgHom (b (l j) o) • D o z, sub_mem ⟨coefficientwise_mem_moduleIn
        (fun q hq => mapCoeff_mem_monomialsIn _ hq) hz.1, ?_⟩ (sum_mem fun o _ => ⟨?_, ?_⟩), ?_⟩
    · rw [show n - 2 + 1 = n - 1 by ring]
      exact coefficientwise_mem_deg cellDerivation_mem hz.2
    · exact smul_mem_moduleIn (incl_mem_monomialsIn _) (hDS o _ hz.1)
    · rw [show n - 2 + 1 = 1 + (n - 2) by ring]
      exact T.smul_mem (E.incl.hom.map_mem (hb _ o))
        (coefficientwise_mem_deg (cellPartial_mem hn o) hz.2)
    · rw [map_sub, map_sum, hC]
      simp only [hd, hδ, map_add, add_smul, Finset.sum_add_distrib, apply_ite (E.incl.hom.toAlgHom),
        map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, D, Φ]
      abel
  · obtain ⟨h, hh, hhd⟩ := hnil (l j)
    let H : T.carrier →+ T.carrier :=
      SemifreeModule.homBaseChange (F := F) (G := F) E.incl.hom (-2 * (p : ℤ) + 1) h
    have hodd : Odd (-2 * (p : ℤ) + 1) := ⟨-(p : ℤ), by ring⟩
    refine ⟨H z, ⟨homBaseChange_mem_moduleIn _ _ (fun q hq => ?_) hz.1, ?_⟩, ?_⟩
    · rw [Twist.twistPow, if_neg (Int.not_even_iff_odd.2 hodd)]
      exact twist_mem_monomialsIn hq
    · rw [show n - 2 * (p : ℤ) + 1 = n + (-2 * (p : ℤ) + 1) by ring]
      exact (SemifreeModule.homBaseChange_mem (F := F) (G := F) hh).1 hz.2
    · have key : DGModule.homD T T (-2 * (p : ℤ) + 1) H =
          AddMonoidHom.mk' (⇑(Φ (l j)))^[p] (iterate_map_add (Φ (l j)) p) := by
        refine baseChange_addHom_ext F fun i a => ?_
        rw [d_homBaseChange hh, AddMonoidHom.mk'_apply, hΦiter, htw _ ⟨-(p : ℤ), by ring⟩,
          DGModule.homD_apply, Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one, neg_smul,
          one_smul, sub_neg_eq_add, hhd]
      have h' := DFunLike.congr_fun key z
      rw [DGModule.homD_apply, hdz, map_zero, smul_zero, sub_zero] at h'
      exact h'

end DerivedGeometry.CellExtension
