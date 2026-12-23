/-
Tests for separable subgroups and LERF groups.
-/
import Canon.GroupTheory.SubgroupSeparable
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for separable subgroups and LERF groups

* A subgroup is separable exactly when it is the intersection of the subgroups of finite index
  containing it, and exactly when every outside element is told apart from it in a finite quotient.
* The trivial subgroup is separable exactly in residually finite groups; LERF groups are
  residually finite; finite subgroups of residually finite groups are separable.
* Examples: finite groups, the infinite cyclic group, and the direct sum of one cyclic group
  of each finite order; the last has a subgroup that is not finitely generated and not separable.
* Non-example: the additive group of `ℚ`.
-/

namespace SubgroupSeparableSanity

open Group

variable {G : Type*} [Group G]

/-- A separable subgroup is the intersection of the subgroups of finite index containing it, and
conversely. -/
theorem isSeparable_iff_sInf (H : Subgroup G) :
    H.IsSeparable ↔ sInf {K : Subgroup G | K.FiniteIndex ∧ H ≤ K} = H := by
  constructor
  · intro h
    refine le_antisymm (fun g hg => ?_) (le_sInf fun K hK => hK.2)
    by_contra hgH
    obtain ⟨K, hK, hHK, hgK⟩ := h g hgH
    exact hgK (Subgroup.mem_sInf.1 hg K ⟨hK, hHK⟩)
  · intro h g hg
    rw [← h] at hg
    simp only [Subgroup.mem_sInf, Set.mem_ofPred_eq, not_forall] at hg
    obtain ⟨K, ⟨hK, hHK⟩, hgK⟩ := hg
    exact ⟨K, hK, hHK, hgK⟩

/-- A separable subgroup is told apart from every outside element in a finite quotient, and
conversely. -/
theorem isSeparable_iff_finite_quotient {G : Type} [Group G] (H : Subgroup G) :
    H.IsSeparable ↔ ∀ g ∉ H, ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q),
      φ g ∉ H.map φ := by
  constructor
  · intro h g hg
    obtain ⟨K, hK, hHK, hgK⟩ := h g hg
    refine ⟨G ⧸ K.normalCore, inferInstance, inferInstance, QuotientGroup.mk' _, ?_⟩
    rintro ⟨x, hx, hxg⟩
    obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).1 hxg
    exact hgK (K.mul_mem (hHK hx) (Subgroup.normalCore_le K hz))
  · intro h g hg
    obtain ⟨Q, _, _, φ, hφ⟩ := h g hg
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
    refine ⟨(H.map φ).comap φ, ?_, H.le_comap_map φ, hφ⟩
    exact Subgroup.finiteIndex_of_le (H := φ.ker) (φ.ker_le_comap _)

/-- The trivial subgroup is separable exactly when the group is residually finite. -/
theorem bot_isSeparable_iff : (⊥ : Subgroup G).IsSeparable ↔ Group.ResiduallyFinite G := by
  constructor
  · intro h
    rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
    intro g hg
    by_contra hne
    obtain ⟨K, hK, -, hgK⟩ := h g (by simpa using hne)
    exact hgK (Subgroup.normalCore_le K (hg { toSubgroup := K.normalCore }))
  · intro h g hg
    have h' : ¬∀ N : FiniteIndexNormalSubgroup G, g ∈ N := fun hN =>
      hg (by simpa using (Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.1 h g hN))
    push Not at h'
    obtain ⟨N, hN⟩ := h'
    exact ⟨N.toSubgroup, N.isFiniteIndex', bot_le, hN⟩

/-- A LERF group is residually finite, the trivial subgroup being finitely generated. -/
theorem residuallyFinite_of_isLERF (h : IsLERF G) : Group.ResiduallyFinite G :=
  bot_isSeparable_iff.1 (h ⊥ Subgroup.FG.bot)

/-- A subgroup of finite index is separable. -/
theorem isSeparable_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] : H.IsSeparable :=
  fun _ hg => ⟨H, inferInstance, le_rfl, hg⟩

/-- Finite groups are LERF. -/
theorem isLERF_of_finite [Finite G] : IsLERF G :=
  fun H _ => isSeparable_of_finiteIndex H

/-- A finite subgroup of a residually finite group is separable. -/
theorem isSeparable_of_finite (h : Group.ResiduallyFinite G) (H : Subgroup G) [Finite H] :
    H.IsSeparable := by
  intro g hg
  have key : ∀ x : H, ∃ N : FiniteIndexNormalSubgroup G, (x : G)⁻¹ * g ∉ N := by
    intro x
    by_contra hN
    push Not at hN
    have := Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.1 h _ hN
    exact hg (inv_mul_eq_one.1 this ▸ x.2)
  choose N hN using key
  let M : Subgroup G := ⨅ x, (N x).toSubgroup
  have : M.Normal := Subgroup.normal_iInf_normal fun x => (N x).isNormal'
  have : M.FiniteIndex := Subgroup.finiteIndex_iInf fun x => (N x).isFiniteIndex'
  refine ⟨H ⊔ M, Subgroup.finiteIndex_of_le le_sup_right, le_sup_left, fun hgs => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := H) (t := M)).1 hgs
  refine hN ⟨a, ha⟩ ?_
  rw [inv_mul_cancel_left]
  exact (iInf_le (fun x => (N x).toSubgroup) ⟨a, ha⟩) hb

/-- The infinite cyclic group is residually finite: each nontrivial integer survives in a finite
cyclic quotient. -/
theorem residuallyFinite_int : Group.ResiduallyFinite (Multiplicative ℤ) := by
  rw [← bot_isSeparable_iff]
  intro g hg
  have hg' : Multiplicative.toAdd g ≠ 0 := fun h0 => hg (by simpa using h0)
  let φ := AddMonoidHom.toMultiplicative
    (Int.castAddHom (ZMod ((Multiplicative.toAdd g).natAbs + 1)))
  refine ⟨φ.ker, Subgroup.finiteIndex_ker φ, bot_le, fun hk => ?_⟩
  have h1 : ((Multiplicative.toAdd g : ℤ) : ZMod ((Multiplicative.toAdd g).natAbs + 1)) = 0 := by
    simpa [φ] using hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 := Int.natAbs_dvd_natAbs.2 h1
  simp only [Int.natAbs_natCast] at h2
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hg') h2
  omega

/-- The infinite cyclic group is LERF. -/
theorem isLERF_int : IsLERF (Multiplicative ℤ) := by
  intro H _
  rcases eq_or_ne H ⊥ with rfl | hH
  · exact bot_isSeparable_iff.2 residuallyFinite_int
  · obtain ⟨a, ha, ha1⟩ := (H.ne_bot_iff_exists_ne_one).1 hH |>.elim fun x hx =>
      (⟨x.1, x.2, fun h1 => hx (Subtype.ext h1)⟩ : ∃ a, a ∈ H ∧ a ≠ 1)
    have : NeZero (Multiplicative.toAdd a).natAbs :=
      ⟨fun h0 => ha1 (by simpa using Int.natAbs_eq_zero.1 h0)⟩
    let φ := AddMonoidHom.toMultiplicative
      (Int.castAddHom (ZMod (Multiplicative.toAdd a).natAbs))
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
    have hfi : H.FiniteIndex := by
      refine Subgroup.finiteIndex_of_le (H := φ.ker) fun x hx => ?_
      have hdvd : Multiplicative.toAdd a ∣ Multiplicative.toAdd x :=
        Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [φ] using hx))
      obtain ⟨k, hk⟩ := hdvd
      have hx' : x = a ^ k := Multiplicative.toAdd.injective (by simp [hk, mul_comm])
      exact hx' ▸ H.zpow_mem ha k
    exact isSeparable_of_finiteIndex H

/-- The additive group of the rational numbers is not LERF: it has no proper subgroup of finite
index, so its trivial subgroup is not separable. -/
theorem not_isLERF_rat : ¬IsLERF (Multiplicative ℚ) := by
  intro h
  obtain ⟨K, hK, -, hg⟩ := h ⊥ Subgroup.FG.bot (Multiplicative.ofAdd 1) (by simp)
  refine hg ?_
  have hi : (K.index : ℚ) ≠ 0 := by exact_mod_cast hK.index_ne_zero
  have := K.pow_index_mem (Multiplicative.ofAdd ((1 : ℚ) / K.index))
  rwa [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel hi] at this

/-! ### A LERF group with a subgroup that is not separable -/

/-- The direct sum of one cyclic group of each finite order. -/
abbrev CyclicSum : Type := Π₀ n : ℕ, ZMod (n + 1)

/-- The homomorphism from the direct sum to `ℚ/ℤ` sending the generator of order `n + 1` to
`1 / (n + 1)`. -/
noncomputable def toCircle : CyclicSum →+ AddCircle (1 : ℚ) :=
  DFinsupp.sumAddHom fun n => ZMod.lift (n + 1)
    ⟨zmultiplesHom (AddCircle (1 : ℚ)) ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)), by
      rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1, ?_⟩
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      simp [mul_inv_cancel₀ this]⟩

/-- The generator of order `n + 1` goes to `1 / (n + 1)`. -/
theorem toCircle_single (n : ℕ) :
    toCircle (DFinsupp.single n (1 : ZMod (n + 1))) =
      ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  rw [toCircle, DFinsupp.sumAddHom_single]
  rw [show (1 : ZMod (n + 1)) = ((1 : ℤ) : ZMod (n + 1)) by simp, ZMod.lift_coe]
  simp

/-- The direct sum of the cyclic groups is residually finite. -/
theorem residuallyFinite_cyclicSum : Group.ResiduallyFinite (Multiplicative CyclicSum) := by
  rw [← bot_isSeparable_iff]
  intro g hg
  have hg' : Multiplicative.toAdd g ≠ 0 := fun h0 => hg (by simpa using h0)
  obtain ⟨n, hn⟩ : ∃ n, Multiplicative.toAdd g n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg' (DFinsupp.ext hall)
  let φ := AddMonoidHom.toMultiplicative (DFinsupp.evalAddMonoidHom
    (β := fun i : ℕ => ZMod (i + 1)) n)
  refine ⟨φ.ker, Subgroup.finiteIndex_ker φ, bot_le, fun hk => hn ?_⟩
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hk)

/-- Every element of the direct sum has finite order. -/
theorem isOfFinOrder (x : Multiplicative CyclicSum) : IsOfFinOrder x := by
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [isOfFinOrder_ofAdd_iff]
  induction y using DFinsupp.induction with
  | h0 => exact IsOfFinAddOrder.zero
  | ha i b f _ _ hf =>
    refine (AddCommute.all _ _).isOfFinAddOrder_add ?_ hf
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨i + 1, Nat.succ_pos i, by
      rw [← DFinsupp.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, DFinsupp.single_zero]⟩

/-- The direct sum of the cyclic groups is LERF: its finitely generated subgroups are finite. -/
theorem isLERF_cyclicSum : IsLERF (Multiplicative CyclicSum) := fun H hH => by
  have := (Group.fg_iff_subgroup_fg H).2 hH
  have : Finite H := CommGroup.finite_of_fg_isMulTorsion (↥H) fun x : H =>
    Submonoid.isOfFinOrder_coe.1 (isOfFinOrder x.1)
  exact isSeparable_of_finite residuallyFinite_cyclicSum H

/-- A subgroup of a LERF group that is not finitely generated need not be separable: the kernel
of the epimorphism onto `ℚ/ℤ`. -/
theorem not_isSeparable_ker :
    ¬(AddMonoidHom.toMultiplicative toCircle).ker.IsSeparable := by
  intro h
  have h2 : toCircle (DFinsupp.single 1 1) ≠ 0 := by
    rw [toCircle_single, Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hk' : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      simp at hk ⊢
      linarith
    have := Int.cast_inj.1 hk'
    omega
  obtain ⟨K, hK, hker, hx⟩ := h (Multiplicative.ofAdd (DFinsupp.single 1 1))
    (fun hk => h2 (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hk)))
  refine hx ?_
  obtain ⟨N, hN⟩ : ∃ N, 2 * K.index = N + 1 :=
    ⟨2 * K.index - 1, by have := Nat.pos_of_ne_zero hK.index_ne_zero; omega⟩
  have hy := K.pow_index_mem (Multiplicative.ofAdd
    (DFinsupp.single N (1 : ZMod (N + 1)) : CyclicSum))
  have hd : Multiplicative.ofAdd (DFinsupp.single 1 1 : CyclicSum) *
      (Multiplicative.ofAdd (DFinsupp.single N (1 : ZMod (N + 1)) : CyclicSum) ^ K.index)⁻¹ ∈
        (AddMonoidHom.toMultiplicative toCircle).ker := by
    refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
    change toCircle (DFinsupp.single 1 1 + -(K.index • DFinsupp.single N 1)) = 0
    rw [map_add, map_neg, map_nsmul, toCircle_single, toCircle_single, ← hN, add_neg_eq_zero,
      ← AddCircle.coe_nsmul]
    congr 1
    have : (K.index : ℚ) ≠ 0 := by exact_mod_cast hK.index_ne_zero
    push_cast
    rw [nsmul_eq_mul]
    field_simp
  simpa using K.mul_mem (hker hd) hy

end SubgroupSeparableSanity
