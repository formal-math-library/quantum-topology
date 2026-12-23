/-
Homology modulo a prime of a finitely generated free complex over the integers.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ranks modulo a prime

An endomorphism `d` of square zero of the free abelian group on a finite set has a homology `H`
and, modulo a prime `l`, a homology over `ZMod l`.  The latter has as many elements as `H ⧸ l H`
and the elements of `H` killed by `l` together, so it depends on the group `H` alone.

## Main results

* `FarFloer.LensSpace.natCard_homology_reduceMod`: the count.
* `FarFloer.LensSpace.natCard_homology_mul_eq`: the count by the rank modulo a prime.
* `FarFloer.LensSpace.finrank_homology_reduceMod_eq_of_addEquiv`: isomorphic integral homology
  gives one number of generators less twice the rank modulo every prime.
* `FarFloer.LensSpace.natCard_eq_add_two_mul_finrank_of_addEquiv`: free integral homology.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module

variable {ι : Type*} (d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)) (l : ℕ)

/-- The reduction of chains. -/
private def red : (ι →₀ ℤ) →+ (ι →₀ ZMod l) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod l))

/-- The endomorphism modulo `l` with the entries of an integral one. -/
def reduceMod : (ι →₀ ZMod l) →ₗ[ZMod l] (ι →₀ ZMod l) :=
  linearCombination (ZMod l) fun x => (d (single x 1)).mapRange Int.cast Int.cast_zero

/-- Reduction commutes with the endomorphisms. -/
private theorem reduceMod_red (v : ι →₀ ℤ) : reduceMod d l (red l v) = red l (d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single x c =>
    rw [← smul_single_one x c, (red l).map_zsmul, map_zsmul, map_zsmul, (red l).map_zsmul]
    congr 1
    simp [red, reduceMod]

/-- The kernel of reduction is the multiples. -/
private theorem exists_smul_eq_of_red_eq_zero {v : ι →₀ ℤ} (h : red l v = 0) :
    ∃ y, (l : ℤ) • y = v := by
  refine ⟨v.mapRange (fun a => a / (l : ℤ)) (by simp), Finsupp.ext fun x => ?_⟩
  have hx : ((v x : ℤ) : ZMod l) = 0 := by simpa [red] using DFunLike.congr_fun h x
  simp only [Finsupp.smul_apply, mapRange_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 hx)

/-- Reduction of a multiple vanishes. -/
private theorem red_smul (y : ι →₀ ℤ) : red l ((l : ℤ) • y) = 0 := by
  ext x
  simp [red]

variable {d} [NeZero l]

/-- Every chain modulo `l` lifts. -/
private theorem red_surjective : Function.Surjective (red l : (ι →₀ ℤ) →+ (ι →₀ ZMod l)) :=
  fun v => ⟨v.mapRange (fun a => (a.val : ℤ)) (by simp), Finsupp.ext fun x => by simp [red]⟩

/-- **Homology modulo a number.**  It has as many elements as the quotient of the integral
homology by `l` and the elements killed by `l` together. -/
theorem natCard_homology_reduceMod (hd : ∀ v, d (d v) = 0) :
    Nat.card ((LinearMap.ker (reduceMod d l)).toAddSubgroup ⧸
        (LinearMap.range (reduceMod d l)).toAddSubgroup.addSubgroupOf
          (LinearMap.ker (reduceMod d l)).toAddSubgroup) =
      Nat.card ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ⧸
          (nsmulAddMonoidHom l :
            (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →+ _).range) *
        Nat.card (nsmulAddMonoidHom l :
          (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →+ _).ker := by
  have hl : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne l)
  set D := reduceMod d l with hD
  set H := LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)
  set K := (LinearMap.ker D).toAddSubgroup ⧸
    (LinearMap.range D).toAddSubgroup.addSubgroupOf (LinearMap.ker D).toAddSubgroup
  let A : AddSubgroup (ι →₀ ℤ) := ((red l).comp d.toAddMonoidHom).ker
  -- the class modulo `l` of a chain with boundary divisible by `l`
  let π : A →+ K := (QuotientAddGroup.mk' _).comp
    (((red l).comp A.subtype).codRestrict (LinearMap.ker D).toAddSubgroup fun v => by
      show D (red l v.1) = 0
      rw [hD, reduceMod_red]
      exact v.2)
  have hπ : Function.Surjective π := fun a => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨w, rfl⟩ := red_surjective l v
    exact ⟨⟨w, show red l (d w) = 0 by rw [← reduceMod_red]; exact hv⟩, rfl⟩
  -- its boundary divided by `l`
  have hdiv : ∀ v : A, ∃ u : LinearMap.ker d, (l : ℤ) • u.1 = d v.1 := fun v => by
    obtain ⟨y, hy⟩ := exists_smul_eq_of_red_eq_zero l (show red l (d v.1) = 0 from v.2)
    refine ⟨⟨y, LinearMap.mem_ker.2 ?_⟩, hy⟩
    have := congrArg d hy
    rw [map_smul, hd] at this
    exact (smul_eq_zero.1 this).resolve_left hl
  choose u hu using hdiv
  have huniq : ∀ (v : A) (y : LinearMap.ker d), (l : ℤ) • y.1 = d v.1 → u v = y := fun v y hy =>
    Subtype.ext (smul_right_injective _ hl ((hu v).trans hy.symm))
  let β : A →+ H :=
    { toFun := fun v => Submodule.Quotient.mk (u v)
      map_zero' := by rw [huniq 0 0 (by simp), Submodule.Quotient.mk_zero]
      map_add' := fun v w => by
        rw [huniq (v + w) (u v + u w) (by simp [smul_add, hu]), Submodule.Quotient.mk_add] }
  have hker : π.ker ≤ β.ker := fun v hv => by
    obtain ⟨q', hq'⟩ := (QuotientAddGroup.eq_zero_iff _).1 hv
    obtain ⟨q, rfl⟩ := red_surjective l q'
    change D (red l q) = red l v.1 at hq'
    rw [hD, reduceMod_red] at hq'
    obtain ⟨y, hy⟩ := exists_smul_eq_of_red_eq_zero l
      (show red l (v.1 - d q) = 0 by rw [map_sub, hq', sub_self])
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨y, ?_⟩
    refine (congrArg Subtype.val (huniq v ⟨d y, hd y⟩ ?_)).symm
    rw [← map_smul, hy, map_sub, hd, sub_zero]
  let β' : K →+ H := (QuotientAddGroup.lift π.ker β hker).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm.toAddMonoidHom
  have hβ' : ∀ v, β' (π v) = β v := fun v => by
    show QuotientAddGroup.lift π.ker β hker
      ((QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm (π v)) = β v
    rw [show (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm (π v) =
      (v : A ⧸ π.ker) from (AddEquiv.symm_apply_eq _).2 rfl]
    rfl
  have hrange : β'.range = (nsmulAddMonoidHom l : H →+ H).ker := by
    ext a
    refine ⟨?_, fun ha => ?_⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨v, rfl⟩ := hπ b
      rw [hβ', AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← natCast_zsmul]
      exact (Submodule.Quotient.mk_smul _ _ _).symm.trans
        ((Submodule.Quotient.mk_eq_zero _).2 ⟨v.1, (hu v).symm⟩)
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← natCast_zsmul] at ha
      obtain ⟨w, hw⟩ :=
        (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.Quotient.mk_smul _ _ _).trans ha)
      change d w = (l : ℤ) • x.1 at hw
      exact ⟨π ⟨w, show red l (d w) = 0 by rw [hw, red_smul]⟩,
        (hβ' _).trans (congrArg Submodule.Quotient.mk (huniq _ x hw.symm))⟩
  -- the reduction of cycles
  let ι₀ : LinearMap.ker d →+ A :=
    (LinearMap.ker d).toAddSubgroup.subtype.codRestrict A fun z =>
      show red l (d z.1) = 0 by rw [LinearMap.mem_ker.1 z.2, map_zero]
  have hφ0 : ((LinearMap.range d).submoduleOf (LinearMap.ker d)).toAddSubgroup ≤
      (π.comp ι₀).ker := by
    rintro z ⟨q, hq⟩
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨red l q, ?_⟩
    show D (red l q) = red l z.1
    rw [hD, reduceMod_red]
    exact congrArg (red l) hq
  let φ : H →+ K := QuotientAddGroup.lift _ (π.comp ι₀) hφ0
  have hφker : φ.ker = (nsmulAddMonoidHom l : H →+ H).range := by
    ext a
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨q', hq'⟩ := (QuotientAddGroup.eq_zero_iff _).1 (show π (ι₀ z) = 0 from hz)
      obtain ⟨q, rfl⟩ := red_surjective l q'
      change D (red l q) = red l z.1 at hq'
      rw [hD, reduceMod_red] at hq'
      obtain ⟨y, hy⟩ := exists_smul_eq_of_red_eq_zero l
        (show red l (z.1 - d q) = 0 by rw [map_sub, hq', sub_self])
      have hyker : d y = 0 := by
        have := congrArg d hy
        rw [map_smul, map_sub, LinearMap.mem_ker.1 z.2, hd, sub_zero] at this
        exact (smul_eq_zero.1 this).resolve_left hl
      refine ⟨Submodule.Quotient.mk ⟨y, hyker⟩, ?_⟩
      rw [nsmulAddMonoidHom_apply, ← natCast_zsmul, ← Submodule.Quotient.mk_smul]
      refine (Submodule.Quotient.eq _).2 ⟨-q, ?_⟩
      show d (-q) = (l : ℤ) • y - z.1
      rw [map_neg, hy, sub_sub_cancel_left]
    · rintro ⟨b, hb⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [AddMonoidHom.mem_ker, ← hb, nsmulAddMonoidHom_apply, ← natCast_zsmul,
        ← Submodule.Quotient.mk_smul]
      refine (QuotientAddGroup.eq_zero_iff _).2 ⟨0, ?_⟩
      show D 0 = red l ((l : ℤ) • y.1)
      rw [red_smul, map_zero]
  have hker' : β'.ker = φ.range := by
    ext b
    obtain ⟨v, rfl⟩ := hπ b
    rw [AddMonoidHom.mem_ker, hβ']
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
      change d t = (u v).1 at ht
      refine ⟨Submodule.Quotient.mk ⟨v.1 - (l : ℤ) • t, LinearMap.mem_ker.2
        (by rw [map_sub, map_smul, ht, hu, sub_self])⟩, ?_⟩
      show π (ι₀ _) = π v
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      show red l (v.1 - (l : ℤ) • t) = red l v.1
      rw [map_sub, red_smul, sub_zero]
    · rintro ⟨a, ha⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [← hβ', ← show π (ι₀ z) = π v from ha, hβ',
        show β (ι₀ z) = Submodule.Quotient.mk (u (ι₀ z)) from rfl,
        huniq (ι₀ z) 0 (by
          rw [show d (ι₀ z : A).1 = 0 from LinearMap.mem_ker.1 z.2]; simp),
        Submodule.Quotient.mk_zero]
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup β'.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange β').toEquiv, hrange, hker',
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hφker, mul_comm]

/-- **The count by the rank.** -/
theorem natCard_homology_mul_eq [Finite ι] [Fact l.Prime] (hd : ∀ v, d (d v) = 0) :
    Nat.card ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ⧸
          (nsmulAddMonoidHom l :
            (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →+ _).range) *
        Nat.card (nsmulAddMonoidHom l :
          (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →+ _).ker *
      l ^ (2 * finrank (ZMod l) (LinearMap.range (reduceMod d l))) = l ^ Nat.card ι := by
  have := Fintype.ofFinite ι
  set D := reduceMod d l
  have hsub : (LinearMap.range D).toAddSubgroup ≤ (LinearMap.ker D).toAddSubgroup := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := red_surjective l v
    show D (D (red l w)) = 0
    rw [reduceMod_red, reduceMod_red, hd, map_zero]
  have hr : Nat.card (LinearMap.range D).toAddSubgroup =
      l ^ finrank (ZMod l) (LinearMap.range D) :=
    (Module.natCard_eq_pow_finrank (K := ZMod l) (V := LinearMap.range D)).trans
      (congrArg (· ^ _) (Nat.card_zmod l))
  have hk : Nat.card (LinearMap.ker D).toAddSubgroup =
      l ^ finrank (ZMod l) (LinearMap.ker D) :=
    (Module.natCard_eq_pow_finrank (K := ZMod l) (V := LinearMap.ker D)).trans
      (congrArg (· ^ _) (Nat.card_zmod l))
  have hdim := D.finrank_range_add_finrank_ker
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at hdim
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((LinearMap.range D).toAddSubgroup.addSubgroupOf (LinearMap.ker D).toAddSubgroup)
  rw [natCard_homology_reduceMod l hd, hk,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hsub).toEquiv, hr] at hlag
  rw [two_mul, pow_add, ← mul_assoc, ← hlag, ← pow_add, ← hdim, Nat.add_comm]

/-- **The ranks modulo a prime are determined by the integral homology.** -/
theorem finrank_homology_reduceMod_eq_of_addEquiv [Finite ι] {ι' : Type*} [Finite ι']
    {d' : (ι' →₀ ℤ) →ₗ[ℤ] (ι' →₀ ℤ)} [Fact l.Prime] (hd : ∀ v, d (d v) = 0)
    (hd' : ∀ v, d' (d' v) = 0)
    (e : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d'))) :
    Nat.card ι + 2 * finrank (ZMod l) (LinearMap.range (reduceMod d' l)) =
      Nat.card ι' + 2 * finrank (ZMod l) (LinearMap.range (reduceMod d l)) := by
  have h := natCard_homology_mul_eq l hd
  have h' := natCard_homology_mul_eq l hd'
  refine Nat.pow_right_injective (Fact.out : l.Prime).two_le ?_
  show l ^ _ = l ^ _
  rw [pow_add, pow_add, ← h, ← h', mul_right_comm _ (l ^ _) (l ^ _)]
  congr 2
  congr 1
  · refine Nat.card_congr (QuotientAddGroup.congr _ _ e ?_).toEquiv
    ext a
    constructor
    · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
      exact ⟨e c, (map_nsmul e l c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨l • e.symm c, ⟨e.symm c, rfl⟩, by simp⟩
  · refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => ?_)
    show l • a = 0 ↔ l • e a = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]

/-- **Free integral homology.**  If the homology is free of rank `p`, then modulo every prime the
homology has dimension `p`: the generators are `p` and twice the rank. -/
theorem natCard_eq_add_two_mul_finrank_of_addEquiv [Finite ι] [Fact l.Prime]
    (hd : ∀ v, d (d v) = 0) {p : ℕ}
    (e : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
      (Fin p → ℤ)) :
    Nat.card ι = p + 2 * finrank (ZMod l) (LinearMap.range (reduceMod d l)) := by
  set z : (Fin p →₀ ℤ) →ₗ[ℤ] (Fin p →₀ ℤ) := 0
  have hbot : (LinearMap.range z).submoduleOf (LinearMap.ker z) = ⊥ := by
    simp [z, Submodule.submoduleOf, Submodule.comap_bot]
  have e' : (LinearMap.ker z ⧸ (LinearMap.range z).submoduleOf (LinearMap.ker z)) ≃+
      (Fin p → ℤ) :=
    ((Submodule.quotEquivOfEqBot _ hbot).trans
      ((LinearEquiv.ofTop _ LinearMap.ker_zero).trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin p)))).toAddEquiv
  have h := finrank_homology_reduceMod_eq_of_addEquiv l hd (d' := z) (fun _ => rfl)
    (e.trans e'.symm)
  have h0 : LinearMap.range (reduceMod z l) = ⊥ :=
    LinearMap.range_eq_bot.2 (Finsupp.lhom_ext fun x c => by simp [reduceMod, z])
  rwa [h0, finrank_bot, mul_zero, add_zero, Nat.card_fin] at h

omit [NeZero l] in
/-- The entries of the reduction are those of the endomorphism modulo `l`. -/
theorem reduceMod_single_apply (x y : ι) :
    reduceMod d l (single x 1) y = (d (single x 1) y : ZMod l) := by
  simp [reduceMod]

/-- The reduction of an endomorphism of square zero has square zero. -/
theorem reduceMod_comp_self (hd : ∀ v, d (d v) = 0) :
    reduceMod d l ∘ₗ reduceMod d l = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := red_surjective l v
  simp [reduceMod_red, hd]

end FarFloer.LensSpace

end
