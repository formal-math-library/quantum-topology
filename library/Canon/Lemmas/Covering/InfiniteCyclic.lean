import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.Existence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.Quotient

/-!
# Coverings whose fibres are the orbits of the powers of one homeomorphism

Let `p : E → X` be a covering map onto `X` with `E` connected, and `t` a homeomorphism of `E` of
infinite order such that two points of `E` have the same image exactly when a power of `t` carries
one to the other. This file compares such pairs with Mathlib's quotient covering maps for an
action of the integers, determines their covering transformations, and gives the standard
examples over the circle. It also constructs such a pair from a homomorphism of the fundamental
group of the base onto the integers. No definition of the library is used.

## Main results

* `Homeomorph.zpowAddAction`: the action of the integers by the powers of a homeomorphism.
* `IsCoveringMap.isAddQuotientCoveringMap_zpow`: `p` is a quotient covering map for this action;
  conversely `IsAddQuotientCoveringMap.apply_eq_iff_exists_zpow` and
  `IsAddQuotientCoveringMap.eq_zero_of_zpow_vadd_one_eq_one` for the homeomorphism by which `1`
  acts.
* `IsCoveringMap.eq_zero_of_zpow_apply_eq`: no power of `t` other than the identity has a fixed
  point; `IsCoveringMap.infinite_fiber_of_zpow`: the fibres are infinite;
  `IsCoveringMap.not_compactSpace_of_zpow`: the total space is not compact over a `T₁` base.
* `IsCoveringMap.exists_zpow_eq_of_comp_eq`: every continuous map of `E` over `X` is a power of
  `t`; `IsCoveringMap.eq_or_eq_inv_of_apply_eq_iff`: the homeomorphism `t` is determined up to
  inversion.
* `AddCircle.coe_eq_coe_iff_exists_zpow_addRight`, `Circle.exp_eq_exp_iff_exists_zpow_addRight`:
  the fibres of the coverings of the circle by the line are the orbits of a translation.
* `IsQuotientCoveringMap.pathConnectedSpace_of_surjective`: the total space of a quotient covering
  map with surjective holonomy is path connected; `exists_isCoveringMap_zpow_of_surjective`: every
  homomorphism of the fundamental group onto the integers comes from such a covering.
* `IsCoveringMap.exists_homeomorph_of_zpow_of_range_eq`: two such coverings of a locally path
  connected space with the same subgroup of the fundamental group are isomorphic, the
  isomorphism carrying `t` to `t'` or to its inverse.
-/

open Topology

universe u

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-! ### The action of the integers by the powers of a homeomorphism -/

/-- The action of the additive group of integers on a space by the powers of a homeomorphism
`t`: the integer `n` acts as `t ^ n`. -/
@[implicit_reducible]
def Homeomorph.zpowAddAction (t : E ≃ₜ E) : AddAction ℤ E where
  vadd n e := (t ^ n) e
  zero_vadd e := by
    change (t ^ (0 : ℤ)) e = e
    rw [zpow_zero, Homeomorph.one_apply]
  add_vadd m n e := by
    change (t ^ (m + n)) e = (t ^ m) ((t ^ n) e)
    rw [zpow_add, Homeomorph.mul_apply]

/-- In the action by the powers of a homeomorphism `t`, the integer `n` acts as `t ^ n`. -/
theorem Homeomorph.zpowAddAction_vadd (t : E ≃ₜ E) (n : ℤ) (e : E) :
    letI := t.zpowAddAction
    n +ᵥ e = (t ^ n) e :=
  rfl

/-- The powers of a homeomorphism act by continuous maps. -/
theorem Homeomorph.continuousConstVAdd_zpowAddAction (t : E ≃ₜ E) :
    letI := t.zpowAddAction
    ContinuousConstVAdd ℤ E :=
  letI := t.zpowAddAction
  ⟨fun n => (t ^ n).continuous⟩

/-- For a continuous action of the integers, the `n`-th power of the homeomorphism by which `1`
acts is the action of `n`. -/
theorem Homeomorph.zpow_vadd_one_apply [AddAction ℤ E] [ContinuousConstVAdd ℤ E] (n : ℤ) (a : E) :
    (Homeomorph.vadd (1 : ℤ) ^ n) a = n +ᵥ a := by
  induction n using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, add_vadd]
    rfl
  | pred k ih =>
    have hinv : (Homeomorph.vadd (1 : ℤ))⁻¹ a = (-1 : ℤ) +ᵥ a := by
      rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq]
      change a = (1 : ℤ) +ᵥ ((-1 : ℤ) +ᵥ a)
      rw [← add_vadd, add_neg_cancel, zero_vadd]
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, hinv, sub_eq_add_neg, add_vadd]

/-- The `n`-th power of the right translation by `a` of a topological additive group is the
right translation by `n • a`. -/
theorem Homeomorph.zpow_addRight_apply {G : Type*} [TopologicalSpace G] [AddGroup G]
    [ContinuousAdd G] (a : G) (n : ℤ) (x : G) :
    (Homeomorph.addRight a ^ n) x = x + n • a := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, add_zsmul, one_zsmul]
    change x + a + (k : ℤ) • a = x + ((k : ℤ) • a + a)
    rw [add_assoc, (AddCommute.zsmul_right (AddCommute.refl a) (k : ℤ)).eq]
  | pred k ih =>
    have hinv : (Homeomorph.addRight a)⁻¹ x = x + -a := rfl
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, hinv, sub_zsmul, one_zsmul, add_assoc,
      ((AddCommute.refl a).neg_left.zsmul_right (-(k : ℤ))).eq]

/-! ### Comparison with quotient covering maps -/

/-- A covering transformation of a covering map with connected total space that fixes a point
is the identity. -/
theorem IsCoveringMap.eq_one_of_apply_eq {p : E → X} (hp : IsCoveringMap p)
    [PreconnectedSpace E] {s : E ≃ₜ E} (hs : ∀ e, p (s e) = p e) {e : E} (he : s e = e) :
    s = 1 := by
  ext a
  exact congrFun (hp.eq_of_comp_eq s.continuous continuous_id (funext hs) e he) a

/-- If the fibres of `p` are the orbits of the powers of `t`, every power of `t` is a map over
the base. -/
theorem Homeomorph.apply_zpow_eq_of_apply_eq_iff {X : Type*} {p : E → X} {t : E ≃ₜ E}
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') (n : ℤ) (e : E) :
    p ((t ^ n) e) = p e :=
  ((hfib e ((t ^ n) e)).2 ⟨n, rfl⟩).symm

/-- A surjective covering map from a connected space whose fibres are the orbits of the powers of
a homeomorphism `t` of infinite order is a quotient covering map for the action of the integers
by the powers of `t`. -/
theorem IsCoveringMap.isAddQuotientCoveringMap_zpow {p : E → X} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) [PreconnectedSpace E] {t : E ≃ₜ E}
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) :
    letI := t.zpowAddAction
    IsAddQuotientCoveringMap p ℤ := by
  let _ := t.zpowAddAction
  refine
    { toIsQuotientMap := hp.isQuotientMap hs
      toContinuousConstVAdd := t.continuousConstVAdd_zpowAddAction
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    rw [eq_comm, hfib e₂ e₁]
    rfl
  · intro e
    obtain ⟨U, hU, heU, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective e
    refine ⟨U, hU.mem_nhds heU, fun n hn => ?_⟩
    obtain ⟨_, ⟨a, haU, rfl⟩, hna⟩ := hn
    have hfix : (t ^ n) a = a := hinj hna haU (t.apply_zpow_eq_of_apply_eq_iff hfib n a)
    exact hinf n (hp.eq_one_of_apply_eq (t.apply_zpow_eq_of_apply_eq_iff hfib n) hfix)

/-- The fibres of a quotient covering map for an action of the integers are the orbits of the
powers of the homeomorphism by which the integer `1` acts. -/
theorem IsAddQuotientCoveringMap.apply_eq_iff_exists_zpow {p : E → X} [AddAction ℤ E]
    [ContinuousConstVAdd ℤ E] (hp : IsAddQuotientCoveringMap p ℤ) (e e' : E) :
    p e = p e' ↔ ∃ n : ℤ, (Homeomorph.vadd (1 : ℤ) ^ n) e = e' := by
  rw [eq_comm, hp.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (Homeomorph.zpow_vadd_one_apply n e).trans hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (Homeomorph.zpow_vadd_one_apply n e).symm.trans hn⟩

/-- For a quotient covering map for an action of the integers on a nonempty space, the
homeomorphism by which the integer `1` acts has infinite order. -/
theorem IsAddQuotientCoveringMap.eq_zero_of_zpow_vadd_one_eq_one {p : E → X} [AddAction ℤ E]
    [ContinuousConstVAdd ℤ E] (hp : IsAddQuotientCoveringMap p ℤ) [Nonempty E] {n : ℤ}
    (hn : Homeomorph.vadd (1 : ℤ) ^ n = (1 : E ≃ₜ E)) : n = 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have h1 : n +ᵥ e = e := by
    rw [← Homeomorph.zpow_vadd_one_apply n e, hn, Homeomorph.one_apply]
  have := hp.isCancelVAdd
  exact IsCancelVAdd.right_cancel n 0 e (by rw [h1, zero_vadd])

/-! ### Free action, fibres and covering transformations -/

section Deck

variable {p : E → X} {t : E ≃ₜ E}

/-- If the fibres of a covering map with connected total space are the orbits of the powers of a
homeomorphism `t` of infinite order, then no power of `t` other than the identity has a fixed
point. -/
theorem IsCoveringMap.eq_zero_of_zpow_apply_eq (hp : IsCoveringMap p) [PreconnectedSpace E]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) {n : ℤ} {e : E} (h : (t ^ n) e = e) : n = 0 :=
  hinf n (hp.eq_one_of_apply_eq (t.apply_zpow_eq_of_apply_eq_iff hfib n) h)

/-- Under the same hypotheses every nonempty fibre is infinite. -/
theorem IsCoveringMap.infinite_fiber_of_zpow (hp : IsCoveringMap p) [PreconnectedSpace E]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) (e : E) : (p ⁻¹' {p e}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (t ^ n) e) ?_ ?_
  · intro m n hmn
    have h : (t ^ (m - n)) e = e := by
      have h1 : (t ^ (m - n)) e = (t ^ (-n)) ((t ^ m) e) := by
        rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_eq_sub]
      have h2 : (t ^ m) e = (t ^ n) e := hmn
      rw [h1, h2, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply]
    exact sub_eq_zero.1 (hp.eq_zero_of_zpow_apply_eq hfib hinf h)
  · intro n
    exact t.apply_zpow_eq_of_apply_eq_iff hfib n e

/-- Under the same hypotheses the total space, if nonempty, is not compact when the points of
the base are closed: a fibre is an infinite closed discrete subset. -/
theorem IsCoveringMap.not_compactSpace_of_zpow (hp : IsCoveringMap p) [PreconnectedSpace E]
    [Nonempty E] [T1Space X]
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) : ¬ CompactSpace E := by
  intro hE
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have hclosed : IsClosed (p ⁻¹' {p e}) := isClosed_singleton.preimage hp.continuous
  have hcompact : IsCompact (p ⁻¹' {p e}) := hclosed.isCompact
  have hdiscrete : DiscreteTopology (p ⁻¹' {p e}) := (hp (p e)).discreteTopology_fiber
  exact hp.infinite_fiber_of_zpow hfib hinf e (hcompact.finite ⟨hdiscrete⟩)

/-- If the fibres of a covering map with connected, nonempty total space are the orbits of the
powers of a homeomorphism `t`, then every continuous map of the total space over the base is a
power of `t`. -/
theorem IsCoveringMap.exists_zpow_eq_of_comp_eq (hp : IsCoveringMap p) [PreconnectedSpace E]
    [Nonempty E] (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') {φ : E → E}
    (hφ : Continuous φ) (hφp : ∀ e, p (φ e) = p e) : ∃ n : ℤ, φ = ⇑(t ^ n) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨n, hn⟩ := (hfib e (φ e)).1 (hφp e).symm
  refine ⟨n, hp.eq_of_comp_eq hφ (t ^ n).continuous (funext fun a => ?_) e hn.symm⟩
  exact (hφp a).trans (t.apply_zpow_eq_of_apply_eq_iff hfib n a).symm

/-- Two homeomorphisms of infinite order whose powers both have the fibres of a covering map
with connected, nonempty total space as orbits are equal or inverse to each other. -/
theorem IsCoveringMap.eq_or_eq_inv_of_apply_eq_iff (hp : IsCoveringMap p) [PreconnectedSpace E]
    [Nonempty E] {t' : E ≃ₜ E} (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0)
    (hfib' : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t' ^ n) e = e') : t' = t ∨ t' = t⁻¹ := by
  obtain ⟨n, hn⟩ := hp.exists_zpow_eq_of_comp_eq hfib t'.continuous
    (fun e => by simpa using t'.apply_zpow_eq_of_apply_eq_iff hfib' 1 e)
  obtain ⟨m, hm⟩ := hp.exists_zpow_eq_of_comp_eq hfib' t.continuous
    (fun e => by simpa using t.apply_zpow_eq_of_apply_eq_iff hfib 1 e)
  have hn' : t' = t ^ n := Homeomorph.ext fun a => congrFun hn a
  have hm' : t = t' ^ m := Homeomorph.ext fun a => congrFun hm a
  have h1 : t ^ (n * m - 1) = 1 := by
    rw [zpow_sub_one, zpow_mul, ← hn', ← hm', mul_inv_cancel]
  have h2 : n * m = 1 := sub_eq_zero.1 (hinf _ h1)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
  · left
    rw [hn', h, zpow_one]
  · right
    rw [hn', h, zpow_neg_one]

end Deck

/-! ### The coverings of the circle by the line -/

/-- Two real numbers have the same image in the circle `ℝ / ℤ a` exactly when a power of the
translation by `a` carries one to the other. -/
theorem AddCircle.coe_eq_coe_iff_exists_zpow_addRight (a x y : ℝ) :
    (x : AddCircle a) = (y : AddCircle a) ↔ ∃ n : ℤ, (Homeomorph.addRight a ^ n) x = y := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Homeomorph.zpow_addRight_apply, hn]
    abel
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Homeomorph.zpow_addRight_apply] at hn
    rw [← hn]
    abel

/-- The translation of the real line by a nonzero number has infinite order. -/
theorem Homeomorph.eq_zero_of_zpow_addRight_eq_one {a : ℝ} (ha : a ≠ 0) {n : ℤ}
    (hn : Homeomorph.addRight a ^ n = 1) : n = 0 := by
  have h := congrArg (fun f : ℝ ≃ₜ ℝ => f 0) hn
  simp only [Homeomorph.zpow_addRight_apply, Homeomorph.one_apply, zero_add] at h
  rcases smul_eq_zero.1 h with h | h
  · exact h
  · exact (ha h).elim

/-- Two real numbers have the same image under the exponential map onto the unit circle exactly
when a power of the translation by `2π` carries one to the other. -/
theorem Circle.exp_eq_exp_iff_exists_zpow_addRight (x y : ℝ) :
    Circle.exp x = Circle.exp y ↔
      ∃ n : ℤ, (Homeomorph.addRight (2 * Real.pi) ^ n) x = y := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [Homeomorph.zpow_addRight_apply, hm]
    simp
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Homeomorph.zpow_addRight_apply] at hn
    rw [← hn]
    simp

/-! ### Existence from a homomorphism onto the integers -/

/-- The `n`-th power of the homeomorphism by which a group element `g` acts is the action of
`g ^ n`. -/
theorem Homeomorph.zpow_smul_apply {G E : Type*} [TopologicalSpace E] [Group G] [MulAction G E]
    [ContinuousConstSMul G E] (g : G) (n : ℤ) (a : E) :
    (Homeomorph.smul g ^ n) a = g ^ n • a := by
  induction n using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, zpow_add_one, mul_smul]
    rfl
  | pred k ih =>
    have hinv : (Homeomorph.smul g)⁻¹ a = g⁻¹ • a := by
      rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq]
      change a = g • g⁻¹ • a
      rw [smul_inv_smul]
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, hinv, zpow_sub_one, mul_smul]

/-- The total space of a quotient covering map over a path connected base is path connected as
soon as the holonomy homomorphism at one point is surjective. -/
theorem IsQuotientCoveringMap.pathConnectedSpace_of_surjective {E X G : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) [PathConnectedSpace X] {x : X} (e : p ⁻¹' {x})
    (hsurj : Function.Surjective (hp.fundamentalGroupToMulOpposite e)) :
    PathConnectedSpace E := by
  have key : ∀ a : E, Joined e.1 a := by
    intro a
    obtain ⟨γ, g, hg⟩ := hp.exists_smul_monodromy_eq e (⟨a, rfl⟩ : p ⁻¹' {p a})
    obtain ⟨δ, hδ⟩ := hsurj (MulOpposite.op g)
    have h1 : g • e.1 = hp.isCoveringMap.monodromy δ e :=
      hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 hδ
    have j1 : Joined e.1 (g • e.1) := by
      rw [h1]
      exact ⟨(hp.isCoveringMap.liftPathQuotient δ e).out⟩
    have j2 : Joined (g • e.1) (g • (hp.isCoveringMap.monodromy γ e : E)) :=
      ⟨(hp.isCoveringMap.liftPathQuotient γ e).out.map (hp.continuous_const_smul g)⟩
    have hg' : g • (hp.isCoveringMap.monodromy γ e : E) = a := hg
    exact j1.trans (hg' ▸ j2)
  exact ⟨⟨e.1⟩, fun a b => (key a).symm.trans (key b)⟩

/-- Over a path connected, locally path connected and semilocally simply connected space, every
homomorphism of the fundamental group onto the infinite cyclic group is realised by a covering
map from a path connected space whose fibres are the orbits of the powers of a homeomorphism of
infinite order. -/
theorem exists_isCoveringMap_zpow_of_surjective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x₀ : X} (ψ : FundamentalGroup X x₀ →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (t : E ≃ₜ E),
      IsCoveringMap p ∧ Function.Surjective p ∧ PathConnectedSpace E ∧
        (∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') ∧ ∀ n : ℤ, t ^ n = 1 → n = 0 := by
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp ψ) hX
  have hc : ContinuousConstSMul (Multiplicative ℤ) E := hp.toContinuousConstSMul
  have hpow : ∀ (n : ℤ) (a : E),
      (Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ)) ^ n) a = Multiplicative.ofAdd n • a := by
    intro n a
    rw [Homeomorph.zpow_smul_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨E, inferInstance, p, Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ)), hp.isCoveringMap,
    hp.surjective, ?_, fun a b => ?_, fun n hn => ?_⟩
  · refine hp.pathConnectedSpace_of_surjective e ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).surjective.comp hψ
  · rw [eq_comm, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, (hpow _ a).trans hg⟩
    · rintro ⟨n, hn⟩
      exact ⟨Multiplicative.ofAdd n, (hpow n a).symm.trans hn⟩
  · have h1 : Multiplicative.ofAdd n • e.1 = e.1 := by
      rw [← hpow n e.1, hn, Homeomorph.one_apply]
    have h2 := hp.eq_one_of_smul_eq h1
    exact Multiplicative.ofAdd.injective h2

/-! ### Classification by the subgroup -/

/-- Two homomorphisms of a group onto the infinite cyclic group, the kernel of the first lying in
the kernel of the second, agree up to inversion. -/
theorem MonoidHom.eq_or_eq_inv_of_ker_le_int {P : Type*} [Group P] (ψ m : P →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) (hm : Function.Surjective m) (hle : ψ.ker ≤ m.ker) :
    (∀ x, m x = ψ x) ∨ ∀ x, m x = (ψ x)⁻¹ := by
  obtain ⟨a, ha⟩ := hψ (Multiplicative.ofAdd 1)
  have key : ∀ x, m x = m a ^ Multiplicative.toAdd (ψ x) := by
    intro x
    have hx : x * (a ^ Multiplicative.toAdd (ψ x))⁻¹ ∈ m.ker := by
      apply hle
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ha, mul_inv_eq_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_inv_eq_one] at hx
  obtain ⟨y, hy⟩ := hm (Multiplicative.ofAdd 1)
  have h1 : Multiplicative.toAdd (ψ y) * Multiplicative.toAdd (m a) = 1 := by
    have := congrArg Multiplicative.toAdd ((key y).symm.trans hy)
    rwa [toAdd_zpow, smul_eq_mul, toAdd_ofAdd] at this
  have h2 : ∀ x, Multiplicative.toAdd (m x) =
      Multiplicative.toAdd (ψ x) * Multiplicative.toAdd (m a) := by
    intro x
    rw [key x, toAdd_zpow, smul_eq_mul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
  · left
    intro x
    apply Multiplicative.toAdd.injective
    rw [h2 x, h, mul_one]
  · right
    intro x
    apply Multiplicative.toAdd.injective
    rw [h2 x, h, mul_neg, mul_one, toAdd_inv]

namespace IsCoveringMap

variable {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  {p : E → X} {p' : E' → X} {t : E ≃ₜ E} {t' : E' ≃ₜ E'}

/-- Two coverings of a path connected and locally path connected space whose fibres are the
orbits of the powers of homeomorphisms `t` and `t'` of infinite order are isomorphic, by a
homeomorphism over the base that carries `t` to `t'`, as soon as the lifts of every loop at a
base point to chosen points `e` and `e'` end at the images of `e` and `e'` under the same powers
of `t` and `t'`. -/
theorem exists_homeomorph_of_monodromy_eq_zpow [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [PreconnectedSpace E] [PreconnectedSpace E']
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    (hs : Function.Surjective p) (hs' : Function.Surjective p')
    (ht : ∀ e₁ e₂ : E, p e₁ = p e₂ ↔ ∃ n : ℤ, (t ^ n) e₁ = e₂)
    (ht' : ∀ e₁ e₂ : E', p' e₁ = p' e₂ ↔ ∃ n : ℤ, (t' ^ n) e₁ = e₂)
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) (hinf' : ∀ n : ℤ, t' ^ n = 1 → n = 0)
    {x : X} (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x})
    (H : ∀ (γ : FundamentalGroup X x) (n : ℤ), (t ^ n) e = hp.monodromy γ e →
      (t' ^ n) e' = hp'.monodromy γ e') :
    ∃ φ : E ≃ₜ E', (∀ a, p' (φ a) = p a) ∧ (∀ a, φ (t a) = t' (φ a)) ∧ φ e = e' := by
  let _ := t.zpowAddAction
  let _ := t'.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hs ht hinf
  have hq' : IsAddQuotientCoveringMap p' ℤ := hp'.isAddQuotientCoveringMap_zpow hs' ht' hinf'
  have Heq : hq.toMultiplicative.fundamentalGroupToMulOpposite e =
      hq'.toMultiplicative.fundamentalGroupToMulOpposite e' := by
    ext γ
    rw [eq_comm, IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    exact H γ _ hq.toMultiplicative.unop_fundamentalGroupToMulOpposite_smul
  obtain ⟨φ, hφ, hφp, hφG, hφe⟩ :=
    hq.toMultiplicative.exists_equivariant_map hq'.toMultiplicative e e' Heq
  have hhom := hq.toMultiplicative.isHomeomorph_of_equivariant hq'.toMultiplicative hφ hφG hφp
  refine ⟨hhom.homeomorph φ, hφp, fun a => ?_, hφe⟩
  exact hφG (Multiplicative.ofAdd 1) a

/-- **Infinite cyclic coverings are classified by their subgroups.** Two coverings of a locally
path connected space by path connected spaces, whose fibres are the orbits of the powers of
homeomorphisms `t` and `t'` of infinite order, and for which the fundamental groups of the total
spaces at points `e` and `e'` over a common point have the same image in the fundamental group
of the base, are isomorphic: there is a homeomorphism over the base carrying `e` to `e'` and `t`
to `t'` or to its inverse. -/
theorem exists_homeomorph_of_zpow_of_range_eq [LocallyPathConnectedSpace X]
    [PathConnectedSpace E] [PathConnectedSpace E']
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    (hs : Function.Surjective p) (hs' : Function.Surjective p')
    (ht : ∀ e₁ e₂ : E, p e₁ = p e₂ ↔ ∃ n : ℤ, (t ^ n) e₁ = e₂)
    (ht' : ∀ e₁ e₂ : E', p' e₁ = p' e₂ ↔ ∃ n : ℤ, (t' ^ n) e₁ = e₂)
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) (hinf' : ∀ n : ℤ, t' ^ n = 1 → n = 0)
    {x : X} {e : E} {e' : E'} (he : p e = x) (he' : p' e' = x)
    (hr : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range =
      (FundamentalGroup.mapOfEq ⟨p', hp'.continuous⟩ he').range) :
    ∃ φ : E ≃ₜ E', (∀ a, p' (φ a) = p a) ∧ φ e = e' ∧
      ((∀ a, φ (t a) = t' (φ a)) ∨ ∀ a, φ (t a) = t'⁻¹ (φ a)) := by
  have : PathConnectedSpace X := hs.pathConnectedSpace hp.continuous
  let _ := t.zpowAddAction
  let _ := t'.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hs ht hinf
  have hq' : IsAddQuotientCoveringMap p' ℤ := hp'.isAddQuotientCoveringMap_zpow hs' ht' hinf'
  set β := hq.fundamentalGroupToMulOpposite ⟨e, he⟩ with hβ
  set β' := hq'.fundamentalGroupToMulOpposite ⟨e', he'⟩ with hβ'
  let u : (Multiplicative ℤ)ᵐᵒᵖ →* Multiplicative ℤ :=
    (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.toMonoidHom
  have hu : Function.Injective u := (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.injective
  have hus : Function.Surjective u :=
    (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.surjective
  have hk : ∀ b : FundamentalGroup X x →* (Multiplicative ℤ)ᵐᵒᵖ, (u.comp b).ker = b.ker := by
    intro b
    ext γ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one u, hu.eq_iff]
  have hker : (u.comp β).ker = (u.comp β').ker := by
    rw [hk, hk, hβ, hβ', hq.ker_fundamentalGroupToMulOpposite,
      hq'.ker_fundamentalGroupToMulOpposite, hq.ker_monodromyPerm ⟨e, he⟩,
      hq'.ker_monodromyPerm ⟨e', he'⟩]
    exact hr
  have hval : ∀ (γ : FundamentalGroup X x) (n : ℤ),
      (t ^ n) e = hp.monodromy γ ⟨e, he⟩ → u (β γ) = Multiplicative.ofAdd n := by
    intro γ n hn
    have : β γ = MulOpposite.op (Multiplicative.ofAdd n) :=
      hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 hn
    rw [this]
    rfl
  have hval' : ∀ (γ : FundamentalGroup X x) (n : ℤ),
      u (β' γ) = Multiplicative.ofAdd n → (t' ^ n) e' = hp'.monodromy γ ⟨e', he'⟩ := by
    intro γ n hn
    have : β' γ = MulOpposite.op (Multiplicative.ofAdd n) := hu hn
    exact hq'.fundamentalGroupToMulOpposite_apply_eq_Iff.1 this
  rcases MonoidHom.eq_or_eq_inv_of_ker_le_int (u.comp β) (u.comp β')
    (hus.comp (hq.fundamentalGroupToMulOpposite_surjective _))
    (hus.comp (hq'.fundamentalGroupToMulOpposite_surjective _)) hker.le with h | h
  · obtain ⟨φ, h1, h2, h3⟩ := hp.exists_homeomorph_of_monodromy_eq_zpow hp' hs hs' ht ht' hinf
      hinf' ⟨e, he⟩ ⟨e', he'⟩ fun γ n hn => hval' γ n ((h γ).trans (hval γ n hn))
    exact ⟨φ, h1, h3, Or.inl h2⟩
  · have ht'' : ∀ e₁ e₂ : E', p' e₁ = p' e₂ ↔ ∃ n : ℤ, (t'⁻¹ ^ n) e₁ = e₂ := by
      intro e₁ e₂
      rw [ht']
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨-n, by rwa [inv_zpow', neg_neg]⟩
      · rintro ⟨n, hn⟩
        exact ⟨-n, by rwa [← inv_zpow']⟩
    have hinf'' : ∀ n : ℤ, t'⁻¹ ^ n = 1 → n = 0 := by
      intro n hn
      rw [inv_zpow'] at hn
      exact neg_eq_zero.1 (hinf' _ hn)
    obtain ⟨φ, h1, h2, h3⟩ := hp.exists_homeomorph_of_monodromy_eq_zpow hp' hs hs' ht ht'' hinf
      hinf'' ⟨e, he⟩ ⟨e', he'⟩ fun γ n hn => by
        rw [inv_zpow']
        refine hval' γ (-n) ((h γ).trans ?_)
        rw [MonoidHom.comp_apply, hval γ n hn, ofAdd_neg]
    exact ⟨φ, h1, h3, Or.inr h2⟩

end IsCoveringMap
