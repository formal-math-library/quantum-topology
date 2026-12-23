import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Vassiliev
import Canon.Lemmas.GroupAlgebra.AlmostDirect
import Canon.Lemmas.GroupAlgebra.CosetFiltration

/-!
# Pure braids, the augmentation ideal and Vassiliev invariants

Lemmas that relate the Vassiliev invariants of braids to the powers of the augmentation ideal of
the group ring of the pure braid group.

* The pure braid groups are dimension separated (`Braid.dimSeparated_pureBraidGroup`), by
  combing.
* The pure braid group is the normal closure of the squares of the Artin generators
  (`Braid.PureBraidGroup.eq_normalClosure`).
* The desingularization of a singular braid with `d` double points is a braid times an element
  of the `d`-th power of the augmentation ideal (`Braid.desingularize_mem_cosetFil`).
* The desingularizations of the singular braids with trivial permutation and `d` double points
  span the `d`-th power of the augmentation ideal (`Braid.span_singular_eq_augPow`), so the
  Vassiliev invariants of pure braids of order at most `k` are the functions whose linear
  extension kills the `(k + 1)`-st power (`Braid.isVassilievOn_one_iff_augPow`).
-/

/-!
## Pure braid groups are dimension separated

By combing, the pure braid group on `n + 1` strands is an almost direct product of a free group
and the pure braid group on `n` strands.  Free groups are dimension separated and the property
passes to almost direct products, so every non-trivial pure braid is told apart from the trivial
braid by an integer-valued function whose linear extension kills a power of the augmentation
ideal of the integral group ring of the pure braid group.
-/

open MonoidAlgebra GroupAlgebra

namespace Braid

/-- Artin's action of a pure braid moves every element of the free group by an element of the
square of the augmentation ideal of its group ring. -/
lemma single_pureArtin_sub_single_mem_augPow_two (R : Type*) [CommRing R] {n : ℕ}
    (p : ↥(PureBraidGroup n)) (x : FreeGroup (Fin n)) :
    single (pureArtin n p x) (1 : R) - single x 1 ∈ augPow R (FreeGroup (Fin n)) 2 := by
  refine single_apply_sub_single_mem_augPow_two R (pureArtin n p) (Set.range FreeGroup.of)
    (FreeGroup.closure_range_of _) ?_ x
  rintro _ ⟨i, rfl⟩
  exact pureArtin_conj p i

/-- The pure braid groups are dimension separated: every non-trivial pure braid is told apart
from the trivial braid by an integer-valued function whose linear extension kills a power of the
augmentation ideal. -/
theorem dimSeparated_pureBraidGroup (n : ℕ) : DimSeparated ↥(PureBraidGroup n) := by
  induction n with
  | zero =>
    have h : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    have : Subsingleton ↥(PureBraidGroup 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact DimSeparated.of_subsingleton _
  | succ n ih =>
    exact DimSeparated.of_mulEquiv (combing n)
      (DimSeparated.semidirectProduct (pureArtin n) (single_pureArtin_sub_single_mem_augPow_two ℤ)
        (dimSeparated_freeGroup _) ih)

end Braid

/-!
## The pure braid group is the normal closure of the squares of the generators

The pure braid group on `n` strands is the smallest normal subgroup of the braid group that
contains the squares `σ i ^ 2` of the Artin generators
(`Braid.PureBraidGroup.eq_normalClosure`).  By combing, a pure braid on `n + 1` strands is the
product of a word in the braids `A_{k, n}`, which are conjugates of the `σ k ^ 2`, and a pure
braid on the first `n` strands.
-/

namespace Braid

namespace PureBraidGroup

open BraidGroup Combing

/-- The braid in the image of a free-group element under `Braid.Combing.freeToBraid` lies in the
normal closure of the squares of the generators. -/
lemma freeToBraid_mem_normalClosure (n : ℕ) (x : FreeGroup (Fin n)) :
    freeToBraid n x ∈
      Subgroup.normalClosure (Set.range fun i : Fin (n + 1 - 1) => σ (n := n + 1) i ^ 2) := by
  induction x using FreeGroup.induction_on with
  | C1 => exact one_mem _
  | of k =>
    have hk : k.val < n + 1 - 1 := by omega
    rw [freeToBraid_of, pureGen_eq, gen_of_lt hk, ← pow_two]
    exact (Subgroup.normalClosure_normal).conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_range_self (⟨k.val, hk⟩ : Fin (n + 1 - 1)))) _
  | inv_of k h =>
    rw [map_inv]
    exact inv_mem h
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The inclusion `B_n → B_{n+1}` maps the normal closure of the squares of the generators into
the normal closure of the squares of the generators. -/
lemma inclSucc_mem_normalClosure (n : ℕ) {b : BraidGroup n}
    (hb : b ∈ Subgroup.normalClosure (Set.range fun i : Fin (n - 1) => σ (n := n) i ^ 2)) :
    inclSucc n b ∈
      Subgroup.normalClosure (Set.range fun i : Fin (n + 1 - 1) => σ (n := n + 1) i ^ 2) := by
  have hle : Subgroup.normalClosure (Set.range fun i : Fin (n - 1) => σ (n := n) i ^ 2) ≤
      (Subgroup.normalClosure
        (Set.range fun i : Fin (n + 1 - 1) => σ (n := n + 1) i ^ 2)).comap (inclSucc n) := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, map_pow, inclSucc_σ]
    exact Subgroup.subset_normalClosure
      (Set.mem_range_self (⟨i.val, by omega⟩ : Fin (n + 1 - 1)))
  exact hle hb

/-- The pure braid group is the normal closure of the squares of the Artin generators. -/
theorem eq_normalClosure (n : ℕ) :
    PureBraidGroup n = Subgroup.normalClosure (Set.range fun i : Fin (n - 1) => σ (n := n) i ^ 2) := by
  apply le_antisymm
  · induction n with
    | zero =>
      intro b _
      have h : Subsingleton (BraidGroup 0) := subsingleton_of_le_one (Nat.zero_le 1)
      rw [Subsingleton.elim b 1]
      exact one_mem _
    | succ n ih =>
      intro g hg
      have h := eq_freeToBraid_mul_inclSucc (⟨g, hg⟩ : ↥(PureBraidGroup (n + 1)))
      simp only at h
      rw [h]
      exact mul_mem (freeToBraid_mem_normalClosure n _)
        (inclSucc_mem_normalClosure n (ih (combing n ⟨g, hg⟩).right.2))
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact σ_sq_mem i

end PureBraidGroup

end Braid

/-!
## Desingularization and the powers of the augmentation ideal of pure braids

The desingularization of a singular braid with `d` double points is a braid with the same
permutation times an element of the `d`-th power of the augmentation ideal of the integral group
ring of the pure braid group (`Braid.desingularize_mem_cosetFil`).  Hence a function on pure
braids whose linear extension kills the `(k + 1)`-st power of that ideal gives, by transport to
the coset of a braid `β`, a Vassiliev invariant of order at most `k` of the braids with the
permutation of `β` (`Braid.isVassilievOn_cosetExt`).
-/

open MonoidAlgebra GroupAlgebra

namespace Braid

open SingularBraidMonoid

variable {n : ℕ}

/-- The desingularization of a singular braid `x` is the product of a braid with the permutation
of `x` and an element of the power of the augmentation ideal of the group ring of the pure braid
group whose exponent is the number of double points of `x`. -/
theorem desingularize_mem_cosetFil (R : Type*) [CommRing R] (x : SingularBraidMonoid n) :
    ∃ β : BraidGroup n, BraidGroup.toPerm n β = SingularBraidMonoid.toPerm n x ∧
      desingularize R n x ∈ cosetFil R (PureBraidGroup n) β x.doublePoints := by
  induction x using SingularBraidMonoid.induction_on with
  | one =>
    refine ⟨1, by simp, ?_⟩
    have h : (1 : SingularBraidMonoid n).doublePoints = 0 := by simp [doublePoints]
    rw [h, map_one]
    exact single_mem_cosetFil 1
  | braid b x ih =>
    obtain ⟨β, hβ, hx⟩ := ih
    refine ⟨b * β, by rw [map_mul, map_mul, hβ, toPerm_ofBraid], ?_⟩
    rw [map_mul, doublePoints_mul, doublePoints_ofBraid, desingularize_ofBraid]
    exact mul_mem_cosetFil (single_mem_cosetFil b) hx
  | tau i x ih =>
    obtain ⟨β, hβ, hx⟩ := ih
    refine ⟨BraidGroup.σ i * β, by rw [map_mul, map_mul, hβ, toPerm_τ], ?_⟩
    rw [map_mul, doublePoints_mul, doublePoints_τ, desingularize_τ]
    refine mul_mem_cosetFil (single_sub_single_inv_mem_cosetFil ?_) hx
    rw [← pow_two]
    exact PureBraidGroup.σ_sq_mem i

/-- The desingularization of a singular braid with trivial permutation is the image of an element
of the power of the augmentation ideal of the group ring of the pure braid group whose exponent
is the number of double points. -/
theorem exists_subgroupIncl_eq_desingularize (R : Type*) [CommRing R] {x : SingularBraidMonoid n}
    (hx : SingularBraidMonoid.toPerm n x = 1) :
    ∃ y ∈ augPow R ↥(PureBraidGroup n) x.doublePoints,
      desingularize R n x = subgroupIncl R (PureBraidGroup n) y := by
  obtain ⟨β, hβ, hmem⟩ := desingularize_mem_cosetFil R x
  have hβ' : (1 : BraidGroup n)⁻¹ * β ∈ PureBraidGroup n := by
    rw [inv_one, one_mul, PureBraidGroup.mem_iff, hβ, hx]
  obtain ⟨y, hy, hyz⟩ := cosetFil_of_mem hmem hβ'
  exact ⟨y, hy, by rw [hyz, ← one_def, one_mul]⟩

/-- A function on pure braids whose linear extension kills the `(k + 1)`-st power of the
augmentation ideal of the group ring of the pure braid group gives, by transport to the coset of
a braid `β`, a Vassiliev invariant of order at most `k` of the braids with the permutation of
`β`. -/
theorem isVassilievOn_cosetExt {A : Type*} [AddCommGroup A] {k : ℕ}
    {v : ↥(PureBraidGroup n) → A}
    (hv : ∀ y ∈ augPow ℤ ↥(PureBraidGroup n) (k + 1), linExt v y = 0) (β : BraidGroup n) :
    IsVassilievOn (BraidGroup.toPerm n β) k (cosetExt (PureBraidGroup n) β v) := by
  intro x hx hk
  obtain ⟨γ, hγ, hmem⟩ := desingularize_mem_cosetFil ℤ x
  rw [skeinExtension_eq_linExt]
  refine linExt_cosetExt_eq_zero (PureBraidGroup n) hv hk (cosetFil_of_mem hmem ?_)
  rw [PureBraidGroup.inv_mul_mem_iff, hγ, hx]

open Pointwise in
/-- The braids with the permutation of `b` form the left coset of `b` with respect to the pure
braid group. -/
theorem PureBraidGroup.setOf_toPerm_eq (b : BraidGroup n) :
    {β : BraidGroup n | BraidGroup.toPerm n β = BraidGroup.toPerm n b} =
      b • (PureBraidGroup n : Set (BraidGroup n)) := by
  ext β
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    PureBraidGroup.inv_mul_mem_iff, Set.mem_ofPred_eq, eq_comm]

/-- Left multiplication by `b` is a bijection from the pure braids onto the braids with the
permutation of `b`. -/
theorem PureBraidGroup.bijOn_mul_left (b : BraidGroup n) :
    Set.BijOn (fun p : BraidGroup n => b * p) (PureBraidGroup n : Set (BraidGroup n))
      {β : BraidGroup n | BraidGroup.toPerm n β = BraidGroup.toPerm n b} := by
  refine ⟨fun p hp => ?_, fun p _ q _ h => mul_left_cancel h, fun β hβ => ⟨b⁻¹ * β, ?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, map_mul, PureBraidGroup.mem_iff.1 hp, mul_one]
  · rw [SetLike.mem_coe, PureBraidGroup.inv_mul_mem_iff]
    exact hβ.symm
  · exact mul_inv_cancel_left b β

/-- If the pure braid group is dimension separated, two different braids with the same
permutation take different values under an integer-valued Vassiliev invariant of their class. -/
theorem exists_isVassilievOn_ne_of_dimSeparated (h : DimSeparated ↥(PureBraidGroup n))
    {β β' : BraidGroup n} (hne : β ≠ β')
    (hperm : BraidGroup.toPerm n β = BraidGroup.toPerm n β') :
    ∃ (k : ℕ) (v : BraidGroup n → ℤ),
      IsVassilievOn (BraidGroup.toPerm n β) k v ∧ v β ≠ v β' := by
  have hmem : β⁻¹ * β' ∈ PureBraidGroup n := PureBraidGroup.inv_mul_mem_iff.2 hperm
  have hp : (⟨β⁻¹ * β', hmem⟩ : ↥(PureBraidGroup n)) ≠ 1 := by
    intro h1
    have h2 : β⁻¹ * β' = 1 := congrArg Subtype.val h1
    exact hne (inv_mul_eq_one.1 h2)
  obtain ⟨k, v, hv, hvne⟩ := h _ hp
  refine ⟨k, cosetExt (PureBraidGroup n) β v,
    isVassilievOn_cosetExt (fun y hy => hv y (augPow_antitone ℤ _ (Nat.le_succ k) hy)) β, ?_⟩
  have h1 : cosetExt (PureBraidGroup n) β v β' = v ⟨β⁻¹ * β', hmem⟩ := by
    have := cosetExt_mul (PureBraidGroup n) β v ⟨β⁻¹ * β', hmem⟩
    rwa [mul_inv_cancel_left] at this
  rw [cosetExt_self, h1]
  exact hvne.symm

end Braid

/-!
## Vassiliev invariants of pure braids and powers of the augmentation ideal

The desingularizations of the singular braids with trivial permutation and `d` double points
span, inside the group ring of the braid group, the image of the `d`-th power of the
augmentation ideal of the group ring of the pure braid group
(`Braid.subgroupIncl_mem_singularSpan` for one inclusion, `Braid.desingularize_mem_cosetFil` for
the other; `Braid.span_singular_eq_augPow` inside the group ring of the pure braid group).  Hence
a function on braids is a Vassiliev invariant of order at most `k` of pure braids if and only if
its linear extension kills the `(k + 1)`-st power of the augmentation ideal of the integral group
ring (`Braid.isVassilievOn_one_iff_augPow`).
-/

open MonoidAlgebra GroupAlgebra

namespace Braid

open SingularBraidMonoid

variable {n : ℕ} (R : Type*) [CommRing R]

/-- The span, in the group ring of the braid group, of the desingularizations of the
singular braids with trivial permutation and `d` double points. -/
noncomputable def singularSpan (n d : ℕ) : Submodule R (MonoidAlgebra R (BraidGroup n)) :=
  Submodule.span R {z | ∃ x : SingularBraidMonoid n,
    SingularBraidMonoid.toPerm n x = 1 ∧ x.doublePoints = d ∧ z = desingularize R n x}

variable {R}

/-- The spans of desingularizations are multiplicative in the number of double points. -/
lemma mul_mem_singularSpan {d e : ℕ} {a b : MonoidAlgebra R (BraidGroup n)}
    (ha : a ∈ singularSpan R n d) (hb : b ∈ singularSpan R n e) : a * b ∈ singularSpan R n (d + e) := by
  have h : singularSpan R n d * singularSpan R n e ≤ singularSpan R n (d + e) := by
    rw [singularSpan, singularSpan, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ⟨x, hx, rfl, rfl⟩, b, ⟨y, hy, rfl, rfl⟩, rfl⟩
    exact Submodule.subset_span
      ⟨x * y, by rw [map_mul, hx, hy, mul_one], doublePoints_mul x y, (map_mul _ x y).symm⟩
  exact h (Submodule.mul_mem_mul ha hb)

/-- A pure braid lies in the span attached to no double point. -/
lemma single_mem_singularSpan {p : BraidGroup n} (hp : p ∈ PureBraidGroup n) :
    single p (1 : R) ∈ singularSpan R n 0 := by
  refine Submodule.subset_span ⟨ofBraid n p, ?_, doublePoints_ofBraid p, ?_⟩
  · rw [toPerm_ofBraid]
    exact PureBraidGroup.mem_iff.1 hp
  · rw [desingularize_ofBraid]

/-- The spans of desingularizations are stable under left multiplication by pure braids. -/
lemma single_mul_mem_singularSpan {p : BraidGroup n} (hp : p ∈ PureBraidGroup n) {d : ℕ}
    {z : MonoidAlgebra R (BraidGroup n)} (hz : z ∈ singularSpan R n d) :
    single p (1 : R) * z ∈ singularSpan R n d := by
  have h := mul_mem_singularSpan (single_mem_singularSpan hp) hz
  rwa [zero_add] at h

/-- The spans of desingularizations are stable under conjugation by braids. -/
lemma conj_mem_singularSpan (g : BraidGroup n) {d : ℕ} {z : MonoidAlgebra R (BraidGroup n)}
    (hz : z ∈ singularSpan R n d) :
    single g (1 : R) * z * single g⁻¹ (1 : R) ∈ singularSpan R n d := by
  have h : singularSpan R n d ≤ (singularSpan R n d).comap
      ((LinearMap.mulLeft R (single g (1 : R))).comp
        (LinearMap.mulRight R (single g⁻¹ (1 : R)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl, rfl⟩
    refine Submodule.subset_span ⟨ofBraid n g * x * ofBraid n g⁻¹, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hx, mul_one, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    · rw [doublePoints_mul, doublePoints_mul, doublePoints_ofBraid, doublePoints_ofBraid,
        zero_add, add_zero]
    · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [map_mul, map_mul, desingularize_ofBraid, desingularize_ofBraid, mul_assoc]
  have h' := h hz
  simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at h'
  rwa [mul_assoc]

/-- The pure braids `p` for which `p - 1` is a combination of desingularizations of singular
braids with trivial permutation and one double point. -/
noncomputable def singularSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (BraidGroup n) where
  carrier := {p | p ∈ PureBraidGroup n ∧ single p (1 : R) - 1 ∈ singularSpan R n 1}
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    rw [← one_def, sub_self]
    exact zero_mem _
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨mul_mem hp hq, ?_⟩
    have h : single (p * q) (1 : R) - 1 =
        single p (1 : R) * (single q (1 : R) - 1) + (single p (1 : R) - 1) := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]
      abel
    rw [h]
    exact add_mem (single_mul_mem_singularSpan hp hq') hp'
  inv_mem' := by
    rintro p ⟨hp, hp'⟩
    refine ⟨inv_mem hp, ?_⟩
    have h : single p⁻¹ (1 : R) - 1 = -(single p⁻¹ (1 : R) * (single p (1 : R) - 1)) := by
      rw [mul_sub, single_mul_single, inv_mul_cancel, mul_one, mul_one, one_def]
      abel
    rw [h]
    exact neg_mem (single_mul_mem_singularSpan (inv_mem hp) hp')

/-- The subgroup `Braid.singularSubgroup` is normal. -/
lemma singularSubgroup_normal (R : Type*) [CommRing R] (n : ℕ) :
    (singularSubgroup R n).Normal := by
  refine ⟨fun p hp g => ⟨(PureBraidGroup.instNormal n).conj_mem p hp.1 g, ?_⟩⟩
  have h : single (g * p * g⁻¹) (1 : R) - 1 =
      single g (1 : R) * (single p (1 : R) - 1) * single g⁻¹ (1 : R) := by
    rw [mul_sub, sub_mul, single_mul_single, single_mul_single, mul_one, mul_one, mul_one,
      single_mul_single, mul_one, mul_inv_cancel, one_def]
  rw [h]
  exact conj_mem_singularSpan g hp.2

/-- The square of a generator lies in `Braid.singularSubgroup`. -/
lemma σ_sq_mem_singularSubgroup (i : Fin (n - 1)) :
    BraidGroup.σ i ^ 2 ∈ singularSubgroup R n := by
  refine ⟨PureBraidGroup.σ_sq_mem i, Submodule.subset_span ⟨ofBraid n (BraidGroup.σ i) * τ i,
    ?_, ?_, ?_⟩⟩
  · rw [map_mul, toPerm_ofBraid, toPerm_τ, ← map_mul, ← pow_two, BraidGroup.toPerm_σ_sq]
  · rw [doublePoints_mul, doublePoints_ofBraid, doublePoints_τ]
  · rw [map_mul, desingularize_ofBraid, desingularize_τ, mul_sub, single_mul_single,
      single_mul_single, mul_one, mul_inv_cancel, pow_two, one_def]

/-- For every pure braid `p`, the element `p - 1` is a combination of desingularizations of
singular braids with trivial permutation and one double point. -/
lemma single_sub_one_mem_singularSpan {p : BraidGroup n} (hp : p ∈ PureBraidGroup n) :
    single p (1 : R) - 1 ∈ singularSpan R n 1 := by
  have hn := singularSubgroup_normal R n
  have hle : PureBraidGroup n ≤ singularSubgroup R n := by
    rw [PureBraidGroup.eq_normalClosure]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact σ_sq_mem_singularSubgroup i
  exact (hle hp).2

/-- The image in the group ring of the braid group of the `d`-th power of the augmentation ideal
of the group ring of the pure braid group is spanned by desingularizations of singular braids
with trivial permutation and `d` double points. -/
theorem subgroupIncl_mem_singularSpan {d : ℕ} {y : MonoidAlgebra R ↥(PureBraidGroup n)}
    (hy : y ∈ augPow R ↥(PureBraidGroup n) d) :
    subgroupIncl R (PureBraidGroup n) y ∈ singularSpan R n d := by
  induction d generalizing y with
  | zero =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add y z hy' hz' =>
      rw [map_add]
      exact add_mem (hy' Submodule.mem_top) (hz' Submodule.mem_top)
    | single p c =>
      have h : subgroupIncl R (PureBraidGroup n) (single p c) =
          c • single (p : BraidGroup n) (1 : R) := by
        rw [subgroupIncl_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (single_mem_singularSpan p.2)
  | succ d ih =>
    rw [augPow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have ha' : subgroupIncl R (PureBraidGroup n) a ∈ singularSpan R n 1 := by
        rw [augSub_eq_span] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨p, rfl⟩
          rw [map_sub, map_one, subgroupIncl_single]
          exact single_sub_one_mem_singularSpan p.2
        · rw [map_zero]; exact zero_mem _
        · intro x y _ _ hx hy
          rw [map_add]
          exact add_mem hx hy
        · intro c x _ hx
          rw [map_smul]
          exact Submodule.smul_mem _ _ hx
      have h := mul_mem_singularSpan ha' (ih hb)
      rwa [← map_mul, add_comm] at h
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

/-- The singular braids with trivial permutation and `d` double points, read in the group ring
of the pure braid group, span the `d`-th power of its augmentation ideal. -/
theorem span_singular_eq_augPow (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule.span R {x : MonoidAlgebra R ↥(PureBraidGroup n) |
        ∃ s : SingularBraidMonoid n, SingularBraidMonoid.toPerm n s = 1 ∧ s.doublePoints = d ∧
          MonoidAlgebra.mapDomain Subtype.val x = desingularize R n s} =
      augPow R ↥(PureBraidGroup n) d := by
  have hinj : Function.Injective (subgroupIncl R (PureBraidGroup n)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro x ⟨s, hs, rfl, hx⟩
    obtain ⟨y, hy, hyz⟩ := exists_subgroupIncl_eq_desingularize R hs
    have hxy : x = y := hinj (hx.trans hyz)
    rw [hxy]
    exact hy
  · intro y hy
    have hle : singularSpan R n d ≤ (Submodule.span R {x : MonoidAlgebra R ↥(PureBraidGroup n) |
        ∃ s : SingularBraidMonoid n, SingularBraidMonoid.toPerm n s = 1 ∧ s.doublePoints = d ∧
          MonoidAlgebra.mapDomain Subtype.val x = desingularize R n s}).map
        (subgroupIncl R (PureBraidGroup n)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, hs, rfl, rfl⟩
      obtain ⟨z, _, hz⟩ := exists_subgroupIncl_eq_desingularize R hs
      exact ⟨z, Submodule.subset_span ⟨s, hs, rfl, hz.symm⟩, hz.symm⟩
    obtain ⟨x, hx, hxy⟩ := hle (subgroupIncl_mem_singularSpan hy)
    have hxy' : x = y := hinj hxy
    rwa [← hxy']

/-- A function on braids is a Vassiliev invariant of order at most `k` of pure braids if and only
if its linear extension kills the `(k + 1)`-st power of the augmentation ideal of the integral
group ring of the pure braid group. -/
theorem isVassilievOn_one_iff_augPow {A : Type*} [AddCommGroup A] (k : ℕ)
    (v : BraidGroup n → A) :
    IsVassilievOn (1 : Equiv.Perm (Fin n)) k v ↔
      ∀ y ∈ augPow ℤ ↥(PureBraidGroup n) (k + 1),
        linExt v (subgroupIncl ℤ (PureBraidGroup n) y) = 0 := by
  constructor
  · intro h y hy
    have hmem := subgroupIncl_mem_singularSpan (R := ℤ) hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, hx, hd, rfl⟩
      rw [← skeinExtension_eq_linExt]
      exact h x hx (by omega)
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [map_smul, ha, smul_zero]
  · intro h x hx hk
    obtain ⟨y, hy, hyz⟩ := exists_subgroupIncl_eq_desingularize ℤ hx
    rw [skeinExtension_eq_linExt, hyz]
    exact h y (augPow_antitone ℤ _ hk hy)

end Braid
