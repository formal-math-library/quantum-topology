import Canon.DerivedGeometry.DG.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.Finsupp.SMul

/-!
# Semifree dg modules

A semifree dg module over a dg algebra is given by a graded basis with a rank, and the
differential of each basis element as a combination of basis elements of lower rank.  The module
is free as a graded module and has the filtration by rank, whose successive quotients are free on
cycles.

## Main definitions

* `DerivedGeometry.DGAlgCat.twist A`: the involution `a ↦ (-1)^{|a|} a`;
* `DerivedGeometry.SemifreeModule A`: semifree dg modules;
* `DerivedGeometry.SemifreeModule.toDGModule`: the underlying dg module;
* `DerivedGeometry.SemifreeModule.baseChange`: the base change along a map of dg algebras;
* `DerivedGeometry.SemifreeModule.free`: the free modules on generators with zero differential.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace Twist

variable (A : DGAlgCat.{u} k)

/-- The involution that multiplies the part of degree `n` by `(-1)^n`. -/
def twist : A.carrier →+ A.carrier :=
  (DirectSum.toAddMonoid fun n => (n.negOnePow : ℤ) • (A.deg n).subtype.toAddMonoidHom).comp
    (decomposeAddEquiv A.deg).toAddMonoidHom

variable {A}

lemma twist_apply {n : ℤ} {a : A.carrier} (ha : a ∈ A.deg n) :
    twist A a = (n.negOnePow : ℤ) • a := by
  simp [twist, decompose_of_mem A.deg ha]

lemma twist_mem {n : ℤ} {a : A.carrier} (ha : a ∈ A.deg n) : twist A a ∈ A.deg n := by
  rw [twist_apply ha]
  exact zsmul_mem ha _

lemma twist_mul (a b : A.carrier) : twist A (a * b) = twist A a * twist A b := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | add x y hx hy => simp [mul_add, hx, hy]
    | @homogeneous n b =>
      rw [twist_apply (SetLike.GradedMul.mul_mem a.2 b.2), twist_apply a.2, twist_apply b.2,
        smul_mul_smul_comm, Int.negOnePow_add, Units.val_mul]

lemma d_mul (a b : A.carrier) : A.d (a * b) = A.d a * b + twist A a * A.d b := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel
  | @homogeneous m a => rw [A.d_mul b a.2, twist_apply a.2, smul_mul_assoc]

lemma d_twist (a : A.carrier) : A.d (twist A a) = -twist A (A.d a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | @homogeneous m a =>
    rw [twist_apply a.2, twist_apply (A.d_mem a.2), map_zsmul, ← neg_smul, Int.negOnePow_sub]
    simp

lemma map_twist {B : DGAlgCat.{u} k} (φ : A ⟶ B) (a : A.carrier) :
    φ.toAlgHom (twist A a) = twist B (φ.toAlgHom a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m a => rw [twist_apply a.2, twist_apply (φ.map_mem a.2), map_zsmul]

end Twist

open Twist

namespace SemifreeModule

/-- The differential on combinations of generators determined by its values on the generators. -/
noncomputable def extendD (A : DGAlgCat.{u} k) {ι : Type u} (δ : ι → (ι →₀ A.carrier)) :
    (ι →₀ A.carrier) →+ (ι →₀ A.carrier) :=
  Finsupp.liftAddHom fun i => AddMonoidHom.mk'
    (fun c => Finsupp.single i (A.d c) + twist A c • δ i)
    fun a b => by simp only [map_add, Finsupp.single_add, add_smul]; abel

variable {A : DGAlgCat.{u} k} {ι : Type u} (δ : ι → (ι →₀ A.carrier))

lemma extendD_single (i : ι) (c : A.carrier) :
    extendD A δ (Finsupp.single i c) = Finsupp.single i (A.d c) + twist A c • δ i :=
  Finsupp.liftAddHom_apply_single _ i c

lemma extendD_smul (a : A.carrier) (x : ι →₀ A.carrier) :
    extendD A δ (a • x) = A.d a • x + twist A a • extendD A δ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel
  | single i c =>
    rw [Finsupp.smul_single, smul_eq_mul, extendD_single, extendD_single, Twist.d_mul, twist_mul,
      Finsupp.single_add, smul_add, Finsupp.smul_single, smul_eq_mul, smul_smul, Finsupp.smul_single,
      smul_eq_mul, add_assoc]

end SemifreeModule

/-- A *semifree dg module* over a dg algebra `A`: a set of homogeneous generators, free as a
graded module, with a rank in `ℕ` and a differential such that the differential of a generator
is a combination of generators of strictly lower rank, homogeneous of one degree less, and the
differential has square zero.

See more: standard textbooks
Convention: homological degrees, any integers; the generators and their ranks are part of the data, the filtration by rank being the one whose successive quotients are free on cycles. -/
structure SemifreeModule (A : DGAlgCat.{u} k) where
  /-- The generators. -/
  basis : Type u
  /-- The degree of a generator. -/
  degree : basis → ℤ
  /-- The rank of a generator. -/
  rank : basis → ℕ
  /-- The differential of a generator. -/
  differential : basis → (basis →₀ A.carrier)
  /-- The differential has degree `-1`. -/
  differential_mem : ∀ i j, differential i j ∈ A.deg (degree i - 1 - degree j)
  /-- The differential lowers ranks. -/
  rank_lt : ∀ i j, differential i j ≠ 0 → rank j < rank i
  /-- The differential has square zero. -/
  differential_sq : ∀ i, SemifreeModule.extendD A differential (differential i) = 0

namespace SemifreeModule

variable {A B C : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- The elements of degree `n`: combinations with coefficients of the complementary degrees. -/
def degSubgroup (n : ℤ) : AddSubgroup (M.basis →₀ A.carrier) where
  carrier := {x | ∀ i, x i ∈ A.deg (n - M.degree i)}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  neg_mem' hx i := neg_mem (hx i)

lemma single_mem {n m : ℤ} {i : M.basis} {c : A.carrier} (hc : c ∈ A.deg m)
    (h : m + M.degree i = n) : Finsupp.single i c ∈ M.degSubgroup n := by
  classical
  intro j
  rw [Finsupp.single_apply]
  split
  · subst_vars
    rwa [add_sub_cancel_right]
  · exact zero_mem _

/-- The decomposition of a combination into homogeneous ones. -/
noncomputable def split : (M.basis →₀ A.carrier) →+ ⨁ n, M.degSubgroup n :=
  Finsupp.liftAddHom fun i => (DirectSum.toAddMonoid fun m => AddMonoidHom.mk'
    (fun c : A.deg m => DirectSum.of (fun n => M.degSubgroup n) (m + M.degree i)
      ⟨Finsupp.single i c.1, M.single_mem c.2 rfl⟩)
    (fun a b => by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (Finsupp.single_add _ _ _)))).comp
    (decomposeAddEquiv A.deg).toAddMonoidHom

lemma split_single {m n : ℤ} {i : M.basis} {c : A.carrier} (hc : c ∈ A.deg m)
    (h : m + M.degree i = n) :
    M.split (Finsupp.single i c) =
      DirectSum.of (fun n => M.degSubgroup n) n ⟨Finsupp.single i c, M.single_mem hc h⟩ := by
  subst h
  simp [split, decompose_of_mem A.deg hc]

lemma isInternal : DirectSum.IsInternal M.degSubgroup := by
  classical
  refine Function.bijective_iff_has_inverse.2 ⟨M.split, fun z => ?_, fun x => ?_⟩
  · induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | of n x =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨x, hx⟩ := x
      have key : M.split (∑ i ∈ x.support, Finsupp.single i (x i)) =
          DirectSum.of (fun n => M.degSubgroup n) n ⟨∑ i ∈ x.support, Finsupp.single i (x i),
            sum_mem fun i _ => M.single_mem (hx i) (sub_add_cancel _ _)⟩ := by
        rw [map_sum, Finset.sum_congr rfl fun i _ => M.split_single (hx i) (sub_add_cancel _ _),
          ← map_sum]
        exact congrArg _ (Subtype.ext (by simp))
      have e : (∑ i ∈ x.support, Finsupp.single i (x i)) = x := x.sum_single
      simp only [e] at key
      exact key
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      induction c using DirectSum.Decomposition.inductionOn A.deg with
      | zero => simp
      | add a b ha hb => simp only [Finsupp.single_add, map_add, ha, hb]
      | @homogeneous m a => rw [M.split_single a.2 rfl, DirectSum.coeAddMonoidHom_of]

lemma extendD_mem {n : ℤ} {x : M.basis →₀ A.carrier} (hx : x ∈ M.degSubgroup n) :
    extendD A M.differential x ∈ M.degSubgroup (n - 1) := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [extendD_single]
  refine add_mem (M.single_mem (A.d_mem (hx i)) (by ring)) fun j => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  convert SetLike.GradedMul.mul_mem (twist_mem (hx i)) (M.differential_mem i j) using 2
  ring

lemma extendD_extendD (x : M.basis →₀ A.carrier) :
    extendD A M.differential (extendD A M.differential x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single i c =>
    rw [extendD_single, map_add, extendD_single, A.d_d, extendD_smul, M.differential_sq,
      smul_zero, add_zero, d_twist, Finsupp.single_zero, zero_add, neg_smul, add_neg_cancel]

/-- The dg module underlying a semifree one.

See more: standard textbooks
Convention: the differential of `a • e` is `da • e` plus `(-1)^|a| a • de`. -/
noncomputable def toDGModule : DGModule A where
  carrier := M.basis →₀ A.carrier
  deg := M.degSubgroup
  isInternal := M.isInternal
  smul_mem {m n a x} ha hx i := by
    rw [Finsupp.smul_apply, smul_eq_mul]
    convert SetLike.GradedMul.mul_mem ha (hx i) using 2
    ring
  d := extendD A M.differential
  d_mem := M.extendD_mem
  d_d := M.extendD_extendD
  d_smul x ha := by rw [extendD_smul, twist_apply ha, smul_assoc]

/-- A generator, as an element. -/
noncomputable def gen (i : M.basis) : M.toDGModule.Homog :=
  ⟨M.degree i, Finsupp.single i 1, M.single_mem SetLike.GradedOne.one_mem (zero_add _)⟩

lemma extendD_mapRange (φ : A ⟶ B) {ι : Type u} (δ : ι → (ι →₀ A.carrier))
    (x : ι →₀ A.carrier) :
    extendD B (fun i => (δ i).mapRange φ.toAlgHom (map_zero _))
        (x.mapRange φ.toAlgHom (map_zero _)) =
      (extendD A δ x).mapRange φ.toAlgHom (map_zero _) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add φ.toAlgHom), map_add, hx, hy, map_add,
      Finsupp.mapRange_add (map_add φ.toAlgHom)]
  | single i c =>
    rw [Finsupp.mapRange_single, extendD_single, extendD_single,
      Finsupp.mapRange_add (map_add φ.toAlgHom), Finsupp.mapRange_single, φ.map_d, ← map_twist]
    congr 1
    ext j
    simp

/-- The base change `B ⊗_A M` along a map `φ : A → B`: the same generators, with the coefficients
of the differential pushed along `φ`. -/
@[simps]
noncomputable def baseChange (φ : A ⟶ B) : SemifreeModule B where
  basis := M.basis
  degree := M.degree
  rank := M.rank
  differential i := (M.differential i).mapRange φ.toAlgHom (map_zero _)
  differential_mem i j := φ.map_mem (M.differential_mem i j)
  rank_lt i j h := M.rank_lt i j fun h' => h (by
    rw [Finsupp.mapRange_apply, h', map_zero])
  differential_sq i := by rw [extendD_mapRange, M.differential_sq, Finsupp.mapRange_zero]

/-- The map from a semifree module to its base change, `m ↦ 1 ⊗ m`. -/
noncomputable def toBaseChange (φ : A ⟶ B) :
    (M.basis →₀ A.carrier) →+ (M.basis →₀ B.carrier) :=
  Finsupp.mapRange.addMonoidHom φ.toAlgHom.toRingHom.toAddMonoidHom

lemma toBaseChange_smul (φ : A ⟶ B) (a : A.carrier) (x : M.basis →₀ A.carrier) :
    M.toBaseChange φ (a • x) = φ.toAlgHom a • M.toBaseChange φ x := by
  ext i
  exact map_mul φ.toAlgHom a (x i)

lemma toBaseChange_mem (φ : A ⟶ B) {n : ℤ} {x : M.basis →₀ A.carrier}
    (hx : x ∈ M.degSubgroup n) : M.toBaseChange φ x ∈ (M.baseChange φ).degSubgroup n :=
  fun i => φ.map_mem (hx i)

lemma toBaseChange_d (φ : A ⟶ B) (x : M.basis →₀ A.carrier) :
    M.toBaseChange φ (extendD A M.differential x) =
      extendD B (M.baseChange φ).differential (M.toBaseChange φ x) :=
  (extendD_mapRange φ M.differential x).symm

section BaseChangeMap

variable {φ : A ⟶ B} {ψ : A ⟶ C} (χ : B ⟶ C) (h : φ ≫ χ = ψ)

/-- The map `B ⊗_A M → C ⊗_A M` of base changes induced by `χ : B → C` under `A`. -/
noncomputable def baseChangeMap (M : SemifreeModule A) (φ : A ⟶ B) (ψ : A ⟶ C) (χ : B ⟶ C) :
    (M.baseChange φ).toDGModule.carrier →+ (M.baseChange ψ).toDGModule.carrier :=
  (M.baseChange φ).toBaseChange χ

lemma baseChangeMap_apply (x : M.basis →₀ B.carrier) (i : M.basis) :
    (show M.basis →₀ C.carrier from M.baseChangeMap φ ψ χ x) i = χ.toAlgHom (x i) := rfl

lemma baseChangeMap_mem {n : ℤ} {x : (M.baseChange φ).toDGModule.carrier}
    (hx : x ∈ (M.baseChange φ).toDGModule.deg n) :
    M.baseChangeMap φ ψ χ x ∈ (M.baseChange ψ).toDGModule.deg n :=
  (M.baseChange φ).toBaseChange_mem χ hx

lemma baseChangeMap_smul (b : B.carrier) (x : (M.baseChange φ).toDGModule.carrier) :
    M.baseChangeMap φ ψ χ (b • x) = χ.toAlgHom b • M.baseChangeMap φ ψ χ x :=
  (M.baseChange φ).toBaseChange_smul χ b x

include h in
lemma baseChangeMap_d (x : (M.baseChange φ).toDGModule.carrier) :
    M.baseChangeMap φ ψ χ ((M.baseChange φ).toDGModule.d x) =
      (M.baseChange ψ).toDGModule.d (M.baseChangeMap φ ψ χ x) := by
  subst h
  refine ((M.baseChange φ).toBaseChange_d χ x).trans ?_
  congr 2
  funext i
  exact Finsupp.ext fun j => rfl

lemma baseChangeMap_id (x : M.basis →₀ B.carrier) :
    M.baseChangeMap φ φ (𝟙 B) x = x :=
  Finsupp.ext fun _ => rfl

lemma baseChangeMap_comp {D : DGAlgCat.{u} k} (θ : A ⟶ D) (χ' : C ⟶ D)
    (x : M.basis →₀ B.carrier) :
    M.baseChangeMap φ θ (χ ≫ χ') x = M.baseChangeMap ψ θ χ' (M.baseChangeMap φ ψ χ x) :=
  Finsupp.ext fun _ => rfl

end BaseChangeMap

section BaseChangeSquare

variable {A' : DGAlgCat.{u} k} (φ : A ⟶ A') (ι : A ⟶ B) (ι' : A' ⟶ C) (χ : B ⟶ C)

/-- The map `B ⊗_A M → C ⊗_{A'} (A' ⊗_A M)` of a commutative square of algebras. -/
noncomputable def baseChangeSquare :
    (M.baseChange ι).toDGModule.carrier →+ ((M.baseChange φ).baseChange ι').toDGModule.carrier :=
  (M.baseChange ι).toBaseChange χ

lemma baseChangeSquare_apply (x : M.basis →₀ B.carrier) (i : M.basis) :
    (show M.basis →₀ C.carrier from M.baseChangeSquare φ ι ι' χ x) i = χ.toAlgHom (x i) := rfl

lemma baseChangeSquare_mem {n : ℤ} {x : (M.baseChange ι).toDGModule.carrier}
    (hx : x ∈ (M.baseChange ι).toDGModule.deg n) :
    M.baseChangeSquare φ ι ι' χ x ∈ ((M.baseChange φ).baseChange ι').toDGModule.deg n :=
  (M.baseChange ι).toBaseChange_mem χ hx

lemma baseChangeSquare_smul (b : B.carrier) (x : (M.baseChange ι).toDGModule.carrier) :
    M.baseChangeSquare φ ι ι' χ (b • x) = χ.toAlgHom b • M.baseChangeSquare φ ι ι' χ x :=
  (M.baseChange ι).toBaseChange_smul χ b x

lemma baseChangeSquare_d (h : ι ≫ χ = φ ≫ ι') (x : (M.baseChange ι).toDGModule.carrier) :
    M.baseChangeSquare φ ι ι' χ ((M.baseChange ι).toDGModule.d x) =
      ((M.baseChange φ).baseChange ι').toDGModule.d (M.baseChangeSquare φ ι ι' χ x) := by
  refine ((M.baseChange ι).toBaseChange_d χ x).trans ?_
  refine congrArg (fun δ => extendD C δ ((M.baseChange ι).toBaseChange χ x)) ?_
  funext i
  exact Finsupp.ext fun j =>
    congrArg (fun g : A ⟶ C => g.toAlgHom (M.differential i j)) h

end BaseChangeSquare

/-- The free module on generators of given degrees, with zero differential. -/
@[simps]
def free (A : DGAlgCat.{u} k) {ι : Type u} (degree : ι → ℤ) : SemifreeModule A where
  basis := ι
  degree := degree
  rank _ := 0
  differential _ := 0
  differential_mem _ _ := zero_mem _
  rank_lt _ _ h := absurd rfl h
  differential_sq _ := map_zero _

/-- The unit `A`: free on one generator of degree zero. -/
abbrev unit (A : DGAlgCat.{u} k) : SemifreeModule A :=
  free A (fun _ : PUnit.{u + 1} => (0 : ℤ))

end SemifreeModule

end DerivedGeometry
