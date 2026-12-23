/-
Tests for virtual retracts.
-/
import Canon.GroupTheory.VirtualRetract
import Canon.GroupTheory.SubgroupSeparable
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for virtual retracts

* Retracts and subgroups of finite index are virtual retracts.
* In a residually finite group a virtual retract is separable, as (G.10) of Aschenbrenner, Friedl
  and Wilton says.
* Non-examples: the integers in the rationals, and the centre of the integral Heisenberg group,
  which is separable.
-/

namespace Subgroup.VirtualRetractSanity

variable {G : Type*} [Group G]

/-- A retract is a virtual retract. -/
theorem of_retraction {A : Subgroup G} (r : G →* A) (h : ∀ a : A, r a = a) : A.IsVirtualRetract :=
  ⟨⊤, le_top, r.comp (Subgroup.subtype ⊤), inferInstance, fun a => h a⟩

/-- The trivial subgroup is a virtual retract. -/
theorem bot : (⊥ : Subgroup G).IsVirtualRetract :=
  of_retraction 1 fun a => Subtype.ext (Subgroup.mem_bot.1 a.2).symm

/-- A subgroup of finite index is a virtual retract. -/
theorem of_finiteIndex {A : Subgroup G} [hA : A.FiniteIndex] : A.IsVirtualRetract :=
  ⟨A, le_rfl, MonoidHom.id A, hA, fun _ => rfl⟩

/-- A cyclic factor of the lattice of the plane is a retract. -/
theorem factor :
    (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)).ker.IsVirtualRetract :=
  of_retraction
    ((AddMonoidHom.toMultiplicative (AddMonoidHom.inl ℤ ℤ |>.comp (AddMonoidHom.fst ℤ ℤ))).codRestrict
      _ fun v => MonoidHom.mem_ker.2 rfl)
    fun a => Subtype.ext <| Multiplicative.toAdd.injective <| by
      have h : (a : Multiplicative (ℤ × ℤ)).toAdd.2 = 0 := congrArg Multiplicative.toAdd a.2
      exact Prod.ext rfl h.symm

/-- In a residually finite group a virtual retract is separable. -/
theorem isSeparable [hG : Group.ResiduallyFinite G] {A : Subgroup G} (h : A.IsVirtualRetract) :
    A.IsSeparable := by
  obtain ⟨K, hAK, r, hK, hr⟩ := h
  intro g hg
  by_cases hgK : g ∈ K
  swap
  · exact ⟨K, hK, hAK, hgK⟩
  have hne : g⁻¹ * r ⟨g, hgK⟩ ≠ 1 := fun e => hg (by
    rw [inv_mul_eq_one] at e
    exact e.symm ▸ (r ⟨g, hgK⟩).2)
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  let f₁ : K →* G ⧸ N.toSubgroup := (QuotientGroup.mk' _).comp K.subtype
  let f₂ : K →* G ⧸ N.toSubgroup := (QuotientGroup.mk' _).comp (A.subtype.comp r)
  refine ⟨(f₁.eqLocus f₂).map K.subtype, ?_, fun a ha => ?_, ?_⟩
  · have : (f₁.eqLocus f₂).FiniteIndex := by
      have : (f₁.ker ⊓ f₂.ker).FiniteIndex := inferInstance
      exact Subgroup.finiteIndex_of_le (H := f₁.ker ⊓ f₂.ker) fun k ⟨h1, h2⟩ => by
        change f₁ k = f₂ k
        rw [MonoidHom.mem_ker.1 h1, MonoidHom.mem_ker.1 h2]
    constructor
    rw [Subgroup.index_map, K.ker_subtype, sup_bot_eq, Subgroup.range_subtype]
    exact mul_ne_zero this.index_ne_zero hK.index_ne_zero
  · refine ⟨⟨a, hAK ha⟩, ?_, rfl⟩
    change f₁ _ = f₂ _
    exact congrArg (QuotientGroup.mk' N.toSubgroup)
      (congrArg Subtype.val (hr ⟨a, ha⟩)).symm
  · rintro ⟨k, hk, rfl⟩
    exact hN (QuotientGroup.eq.1 (show QuotientGroup.mk' N.toSubgroup (k : G) =
      QuotientGroup.mk' N.toSubgroup (r k : G) from hk))

/-- In the integers the even numbers are a virtual retract, although they are no retract. -/
theorem even_int : (zpowers (Multiplicative.ofAdd (2 : ℤ))).IsVirtualRetract := by
  have hker : (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).ker =
      zpowers (Multiplicative.ofAdd (2 : ℤ)) := by
    ext x
    rw [MonoidHom.mem_ker, mem_zpowers_iff, ← Multiplicative.toAdd.injective.eq_iff]
    simp only [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Int.coe_castAddHom,
      toAdd_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Multiplicative.toAdd.injective (by simp [toAdd_zpow, hk]; ring)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp [toAdd_zpow]; ring⟩
  rw [← hker]
  have := Finite.of_equiv (ZMod 2) (Multiplicative.ofAdd : ZMod 2 ≃ Multiplicative (ZMod 2))
  exact of_finiteIndex

/-- The even numbers are no retract of the integers: the image of `1` would halve `2`. -/
theorem even_int_not_retract
    (r : Multiplicative ℤ →* zpowers (Multiplicative.ofAdd (2 : ℤ))) :
    ¬∀ a : zpowers (Multiplicative.ofAdd (2 : ℤ)), r a = a := fun hr => by
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (r (Multiplicative.ofAdd (1 : ℤ))).2
  have h2 : r (Multiplicative.ofAdd (1 : ℤ) ^ 2) = ⟨_, mem_zpowers _⟩ :=
    (congrArg r (Multiplicative.toAdd.injective (by simp))).trans (hr ⟨_, mem_zpowers _⟩)
  have h := congrArg (fun x : zpowers (Multiplicative.ofAdd (2 : ℤ)) =>
    (x : Multiplicative ℤ).toAdd) ((map_pow r _ 2).symm.trans h2)
  simp [← hm, toAdd_zpow] at h
  omega

/-- The integers are not a virtual retract of the rationals. -/
theorem not_int_rat : ¬(zpowers (Multiplicative.ofAdd (1 : ℚ))).IsVirtualRetract := by
  rintro ⟨K, hK, r, hfin, hr⟩
  have hhalf : Multiplicative.ofAdd (1 / 2 : ℚ) ∈ K := by
    have := K.pow_index_mem (Multiplicative.ofAdd (1 / (2 * K.index) : ℚ))
    rwa [← ofAdd_nsmul, nsmul_eq_mul, show (K.index : ℚ) * (1 / (2 * K.index)) = 1 / 2 by
      have : (K.index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hfin.index_ne_zero
      field_simp] at this
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (r ⟨_, hhalf⟩).2
  have hsq : (⟨_, hhalf⟩ : K) ^ 2 = Subgroup.inclusion hK ⟨_, mem_zpowers _⟩ :=
    Subtype.ext (Multiplicative.toAdd.injective (by simp))
  have := congrArg (fun x : zpowers (Multiplicative.ofAdd (1 : ℚ)) => (x : Multiplicative ℚ).toAdd)
    ((map_pow r _ 2).symm.trans ((congrArg r hsq).trans (hr _)))
  simp only [Subgroup.coe_pow, ← hm, toAdd_pow, toAdd_zpow, toAdd_ofAdd,
    nsmul_eq_mul, zsmul_eq_mul, mul_one] at this
  have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast this
  omega

/-- The integral Heisenberg group of triples `(x, y, z)`. -/
@[ext]
structure Heisenberg where
  /-- The first coordinate. -/
  x : ℤ
  /-- The second coordinate. -/
  y : ℤ
  /-- The central coordinate. -/
  z : ℤ

local instance : Mul Heisenberg := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

local instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

local instance : Inv Heisenberg := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem mul_def (a b : Heisenberg) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl

theorem one_def : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl

theorem inv_def (a : Heisenberg) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

local instance : Group Heisenberg :=
  Group.ofLeftAxioms (fun a b c => by ext <;> simp [mul_def] <;> ring)
    (fun a => by ext <;> simp [mul_def, one_def])
    (fun a => by ext <;> simp [mul_def, one_def, inv_def])

/-- The two coordinates of a triple modulo the centre. -/
def xy : Heisenberg →* Multiplicative (ℤ × ℤ) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' a b := by simp [mul_def]; rfl

/-- The centre of the Heisenberg group is separable and is no virtual retract. -/
theorem heisenberg_centre : xy.ker.IsSeparable ∧ ¬xy.ker.IsVirtualRetract := by
  constructor
  · intro g hg
    set n := g.x.natAbs + g.y.natAbs + 1
    let q : Heisenberg →* Multiplicative (ZMod n × ZMod n) :=
      (AddMonoidHom.toMultiplicative
        ((Int.castAddHom (ZMod n)).prodMap (Int.castAddHom (ZMod n)))).comp xy
    refine ⟨q.ker, ?_, fun a ha => ?_, fun hq => hg ?_⟩
    · have := Finite.of_equiv (ZMod n × ZMod n) (Multiplicative.ofAdd)
      infer_instance
    · simp [q, MonoidHom.mem_ker, MonoidHom.mem_ker.1 ha, Prod.ext_iff]
    · have h := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hq)
      simp [q, xy, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      have hx : g.x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.1 (by simp; omega)
      have hy : g.y = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.2 (by simp; omega)
      exact MonoidHom.mem_ker.2 (by simp [xy, hx, hy])
  · rintro ⟨K, hA, r, hK, hr⟩
    obtain ⟨i, hi, -, hiK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hK.index_ne_zero
      (⟨1, 0, 0⟩ : Heisenberg)
    obtain ⟨j, hj, -, hjK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hK.index_ne_zero
      (⟨0, 1, 0⟩ : Heisenberg)
    have powx : ∀ n : ℕ, (⟨1, 0, 0⟩ : Heisenberg) ^ n = ⟨n, 0, 0⟩ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih]; ext <;> simp [mul_def]
    have powy : ∀ n : ℕ, (⟨0, 1, 0⟩ : Heisenberg) ^ n = ⟨0, n, 0⟩ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih]; ext <;> simp [mul_def]
    rw [powx] at hiK
    rw [powy] at hjK
    set c : xy.ker := ⟨⟨0, 0, (i : ℤ) * j⟩, rfl⟩
    have hc : Subgroup.inclusion hA c =
        (⟨_, hiK⟩ : K) * ⟨_, hjK⟩ * (⟨_, hiK⟩ : K)⁻¹ * (⟨_, hjK⟩ : K)⁻¹ := by
      refine Subtype.ext ?_
      simp only [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_inv, c]
      ext <;> simp [mul_def, inv_def]
    have hcomm : ∀ a b : xy.ker, a * b = b * a := fun a b => Subtype.ext <| by
      have ha := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 a.2)
      have hb := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 b.2)
      simp [xy] at ha hb
      ext <;> simp [Subgroup.coe_mul, mul_def, ha.1, ha.2, hb.1, hb.2]; ring
    have h1 := (congrArg r hc).symm.trans (hr c)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      hcomm (r ⟨_, hiK⟩) (r ⟨_, hjK⟩), mul_inv_cancel_right, mul_inv_cancel] at h1
    have h2 : (0 : ℤ) = (i : ℤ) * j := congrArg Heisenberg.z (congrArg Subtype.val h1)
    have : (0 : ℤ) < (i : ℤ) * j := mul_pos (by exact_mod_cast hi) (by exact_mod_cast hj)
    linarith

end Subgroup.VirtualRetractSanity
