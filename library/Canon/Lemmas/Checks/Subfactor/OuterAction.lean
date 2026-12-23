import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.CompositeSymmetry
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# Outer actions, crossed products and fixed points

The source calls an automorphism of a factor inner when it is the conjugation by an element, says
that outerness makes the crossed product `R ⋊ G` of the formal sums `∑ a g * u g` a factor, and
recovers the group from the fixed points `R ^ G ⊆ R`. For a factor `R` of type II₁ the definition
`Subfactor.IsOuterAction` is compared with all three.

## Main results

* `Checks.OuterAction.iff_forall_units`: an action is outer exactly when no element other than `1`
  acts by the conjugation by an invertible element, unitary or not.
* `Checks.OuterAction.iff_forall_skewMonoidAlgebra`: an action is outer exactly when only the
  scalars of the crossed product commute with `R`.
* `Checks.OuterAction.isSimpleRing_skewMonoidAlgebra`: the crossed product of an outer action is a
  simple algebra.
* `Checks.OuterAction.iff_isIrreducible`: an action of a finite group is outer exactly when it is
  faithful and only the scalars of `R` commute with the fixed points.
* `Checks.OuterAction.existsUnique_eq`: an automorphism of `R` that fixes the fixed points of an
  outer action is the automorphism of exactly one element of the group.
-/

universe u v

namespace Checks.OuterAction

open SkewMonoidAlgebra (single coeff_mul_single_one coeff_single_one_mul coeff_single_apply)

section Ring

variable {k : Type*} [Ring k] {G : Type*} [Group G] [MulSemiringAction G k]
  (hout : ∀ g : G, g ≠ 1 → ∀ a : k, (∀ x, a * g • x = x * a) → a = 0)
include hout

/-- When no nonzero coefficient intertwines the action of an element other than `1`, an element of
the crossed product that commutes with the coefficients is a central coefficient. -/
theorem eq_single_one_of_commute {z : SkewMonoidAlgebra k G}
    (hz : ∀ x, z * single 1 x = single 1 x * z) :
    z = single 1 (z.coeff 1) ∧ ∀ x, x * z.coeff 1 = z.coeff 1 * x := by
  classical
  have h : ∀ g x, z.coeff g * g • x = x * z.coeff g := fun g x => by
    rw [← coeff_mul_single_one, hz, coeff_single_one_mul]
  refine ⟨SkewMonoidAlgebra.ext fun g => ?_, fun x => by simpa using (h 1 x).symm⟩
  rw [coeff_single_apply]
  split_ifs with hg
  · rw [hg]
  · exact hout g (Ne.symm hg) _ (h g)

/-- When the coefficients form a simple ring and no nonzero coefficient intertwines the action of an
element other than `1`, the crossed product is a simple ring. -/
theorem isSimpleRing_of_forall [IsSimpleRing k] : IsSimpleRing (SkewMonoidAlgebra k G) := by
  classical
  suffices key : ∀ (I : TwoSidedIdeal (SkewMonoidAlgebra k G)) (n : ℕ), ∀ z ∈ I, z ≠ 0 →
      z.support.card = n → (1 : SkewMonoidAlgebra k G) ∈ I by
    refine .of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => I.one_mem_iff.1 ?_
    obtain ⟨z, hz, hz0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hI)
    exact key I _ z hz hz0 rfl
  intro I n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hz0 hn
    obtain ⟨g, hg⟩ : ∃ g, z.coeff g ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (SkewMonoidAlgebra.ext h)
    -- the element moved so that its coefficient at `1` is not zero
    let w := z * single g⁻¹ 1
    have hw1 : w.coeff 1 ≠ 0 := by simpa [w] using hg
    have hwn : w.support.card ≤ n := by
      rw [← hn, ← Finset.card_map (mulRightEmbedding g⁻¹) (s := z.support)]
      refine Finset.card_le_card fun h hh => Finset.mem_map.2 ⟨h * g, ?_, by simp⟩
      simpa [w] using hh
    -- the coefficients at `1` of the elements of the ideal with support in that of `w`
    let J : TwoSidedIdeal k := TwoSidedIdeal.mk'
      {a | ∃ v ∈ I, (∀ h, w.coeff h = 0 → v.coeff h = 0) ∧ v.coeff 1 = a}
      ⟨0, I.zero_mem, fun _ _ => rfl, rfl⟩
      (fun {a b} ⟨v, hv, hv', ha⟩ ⟨v', hv2, hv2', hb⟩ => ⟨v + v', I.add_mem hv hv2, fun h hh => by
        simp [hv' h hh, hv2' h hh], by simp [ha, hb]⟩)
      (fun {a} ⟨v, hv, hv', ha⟩ => ⟨-v, I.neg_mem hv, fun h hh => by simp [hv' h hh], by simp [ha]⟩)
      (fun {r a} ⟨v, hv, hv', ha⟩ => ⟨single 1 r * v, I.mul_mem_left _ _ hv, fun h hh => by
        simp [hv' h hh], by simp [ha]⟩)
      (fun {a r} ⟨v, hv, hv', ha⟩ => ⟨v * single 1 r, I.mul_mem_right _ _ hv, fun h hh => by
        simp [hv' h hh], by simp [ha]⟩)
    obtain ⟨v, hv, hv', hv1⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1
      (IsSimpleRing.one_mem_of_ne_zero_mem J hw1
        ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨w, I.mul_mem_right _ _ hz, fun _ h => h, rfl⟩))
    by_cases hc : ∀ x, v * single 1 x = single 1 x * v
    · have h1 := (eq_single_one_of_commute hout hc).1
      rw [hv1, SkewMonoidAlgebra.single_one_one] at h1
      rwa [← h1]
    · push Not at hc
      obtain ⟨x, hx⟩ := hc
      refine ih _ ?_ (v * single 1 x - single 1 x * v)
        (I.sub_mem (I.mul_mem_right _ _ hv) (I.mul_mem_left _ _ hv)) (sub_ne_zero.2 hx) rfl
      refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨1, ?_, ?_⟩))
        hwn
      · intro h hh
        rw [SkewMonoidAlgebra.mem_support_iff] at hh ⊢
        exact fun h0 => hh (by simp [hv' h h0])
      · exact SkewMonoidAlgebra.mem_support_iff.2 hw1
      · rw [SkewMonoidAlgebra.mem_support_iff, not_not]
        simp [hv1]

end Ring

open Subfactor SmallIndexSubfactors VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- **An action on a factor is outer exactly when no element other than `1` acts by the conjugation
by an invertible element.** -/
theorem iff_forall_units (hR : R.IsFactorB) :
    IsOuterAction R α ↔
      ∀ g, g ≠ 1 → ¬ ∃ a : (R.toStarSubalgebra)ˣ, ∀ x, α g x = a * x * (a⁻¹ : _ˣ) := by
  refine ⟨fun h g hg ⟨a, ha⟩ => ?_,
    fun h g hg ⟨u, hu, hu', hx⟩ => h g hg ⟨⟨u, star u, hu', hu⟩, hx⟩⟩
  have h0 : (a : R.toStarSubalgebra) = 0 := h.eq_zero_of_intertwines hR hg.symm a fun y => by
    rw [action_one_apply, ha, Units.inv_mul_cancel_right]
  have h1 : (1 : R.toStarSubalgebra) = 0 := by rw [← a.mul_inv, h0, zero_mul]
  have : Subsingleton R.toStarSubalgebra := subsingleton_of_zero_eq_one h1.symm
  exact h g hg ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, fun x => Subsingleton.elim _ _⟩

/-- The action by automorphisms, as an action on the ring. -/
@[reducible] noncomputable def ringAction
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) :
    MulSemiringAction G R.toStarSubalgebra where
  smul g x := α g x
  one_smul := action_one_apply
  mul_smul := action_mul_apply
  smul_zero g := map_zero (α g)
  smul_add g := map_add (α g)
  smul_one g := map_one (α g)
  smul_mul g := map_mul (α g)

/-- **An action on a factor of type II₁ is outer exactly when only the scalars of the crossed
product commute with the factor.** -/
theorem iff_forall_skewMonoidAlgebra (hR : R.IsIIOneFactor) :
    letI := ringAction α
    IsOuterAction R α ↔ ∀ z : SkewMonoidAlgebra R.toStarSubalgebra G,
      (∀ x, z * single 1 x = single 1 x * z) → ∃ c : ℂ, z = single 1 (c • 1) := by
  let _ := ringAction α
  refine ⟨fun h z hz => ?_, fun h g hg ⟨u, hu, hu', hx⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := eq_single_one_of_commute (fun g hg a ha =>
      h.eq_zero_of_intertwines hR.1 hg a fun y => by rw [action_one_apply]; exact ha y) hz
    obtain ⟨c, hc⟩ := hR.1 _ (z.coeff 1).2 (mem_commutant_iff.2 fun x hx =>
      congrArg Subtype.val (h2 ⟨x, hx⟩))
    exact ⟨c, by rw [h1]; exact congrArg _ (Subtype.ext hc)⟩
  · have := hR.isSimpleRing
    obtain ⟨c, hc⟩ := h (single g (star u)) fun x => by
      rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single, mul_one,
        one_mul, one_smul]
      congr 1
      show star u * α g x = x * star u
      rw [hx, ← mul_assoc, ← mul_assoc, hu, one_mul]
    have h0 := congrArg (fun z => z.coeff g) hc
    simp only [SkewMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hg] at h0
    rw [h0, mul_zero] at hu'
    exact zero_ne_one hu'

/-- **The crossed product of an outer action on a factor of type II₁ is a simple algebra.** -/
theorem isSimpleRing_skewMonoidAlgebra (hR : R.IsIIOneFactor) (h : IsOuterAction R α) :
    letI := ringAction α
    IsSimpleRing (SkewMonoidAlgebra R.toStarSubalgebra G) := by
  let _ := ringAction α
  have := hR.isSimpleRing
  exact isSimpleRing_of_forall fun g hg a ha =>
    h.eq_zero_of_intertwines hR.1 hg a fun y => by rw [action_one_apply]; exact ha y

/-- **An action of a finite group on a factor of type II₁ is outer exactly when it is faithful and
only the scalars commute with the fixed points.** -/
theorem iff_isIrreducible [Finite G] (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) :
    IsOuterAction R α ↔ Function.Injective α ∧ IsIrreducible P R := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_one α).2 fun g hg => ?_, ?_⟩,
    fun h g hg ⟨u, hu, hu', hx⟩ => ?_⟩
  · by_contra hne
    exact h g hne ⟨1, by simp, by simp, fun x => by rw [hg]; simp⟩
  · exact isIrreducible_of_isFixedPointAlgebra h hR hP (S := ⊥) ⟨le_rfl, fun x =>
      ⟨fun _ g hg => by rw [Subgroup.mem_bot.1 hg, action_one_apply], fun _ => x.2⟩⟩
  · obtain ⟨c, hc⟩ := h.2.2 u u.2 (mem_commutant_iff.2 fun p hp => by
      have e : u * ⟨p, hP.1 hp⟩ * star u = ⟨p, hP.1 hp⟩ := by
        rw [← hx]
        exact (hP.2 ⟨p, hP.1 hp⟩).1 hp g trivial
      have e' : u * ⟨p, hP.1 hp⟩ = ⟨p, hP.1 hp⟩ * u := by
        rw [← mul_one (u * _), ← hu, ← mul_assoc, e]
      exact (congrArg Subtype.val e').symm)
    refine hg (h.1 (StarAlgEquiv.ext fun x => ?_))
    have hc' : u * x = x * u := by
      rw [show u = c • 1 from Subtype.ext hc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [hx, hc', mul_assoc, hu', mul_one, action_one_apply]

/-- **The group is recovered from its fixed points.** For an outer action of a finite group on a
factor of type II₁, an automorphism of the factor that fixes the fixed points is the automorphism
of exactly one element of the group. -/
theorem existsUnique_eq [Finite G] (hR : R.IsIIOneFactor) (h : IsOuterAction R α)
    (hP : IsFixedPointAlgebra R α Set.univ P)
    (θ : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)
    (hθ : ∀ x : R.toStarSubalgebra, (x : H →L[ℂ] H) ∈ P → θ x = x) : ∃! g, α g = θ := by
  obtain ⟨g, hg⟩ := FarTopology.Subfactor.exists_restrict_eq_action h hR ⟨le_rfl, hR.1⟩
    (fun g hg x hx hxz => congrArg Subtype.val (h.eq_zero_of_intertwines hR.1 (Ne.symm hg) ⟨x, hx⟩
      fun z => Subtype.ext (by rw [action_one_apply]; exact hxz z))) hP θ hθ
  have key : α g⁻¹ = θ := StarAlgEquiv.ext fun x => by
    have e : θ (α g (α g⁻¹ x)) = α g⁻¹ x := Subtype.ext (hg (α g⁻¹ x))
    rw [← e, ← action_mul_apply, mul_inv_cancel, action_one_apply]
  exact ⟨g⁻¹, key, fun k hk => ((iff_isIrreducible hR hP).1 h).1 (hk.trans key.symm)⟩

end Checks.OuterAction
