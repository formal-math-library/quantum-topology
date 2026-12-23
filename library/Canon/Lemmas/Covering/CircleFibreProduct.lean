/-
The fibre product of a map to the circle with the covering of the circle by the line.
-/
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Covering.QuotientPullback
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The fibre product of a map to the circle with the line

Let `φ : X → ℝ / ℤ a` be a continuous map. Its fibre product with the quotient map of the line is
the subspace `{(x, r) | φ x = r mod a}` of `X × ℝ`, Mathlib's `Function.Pullback`. The first
projection is a covering map onto `X`, and the up shift `(x, r) ↦ (x, r + a)` is a homeomorphism
over `X` whose powers have the fibres as orbits and act freely. For a path connected `X` the
fibre product is path connected exactly when `φ` induces a surjection of fundamental groups.
No definition of the library is used.

## Main results

* `AddCircle.pullbackShift φ`: the up shift of the fibre product, with
  `AddCircle.pullbackShift_zpow_apply`.
* `AddCircle.isCoveringMap_pullback_fst`, `AddCircle.pullback_fst_surjective`,
  `AddCircle.pullback_fst_eq_iff`, `AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq`: the first
  projection is a covering map onto the base whose fibres are the free orbits of the up shift.
* `AddCircle.pathConnectedSpace_pullback`,
  `AddCircle.surjective_map_of_pathConnectedSpace_pullback`: the fibre product over a path
  connected space is path connected exactly when `φ` is onto on fundamental groups.
* `IsCoveringMap.exists_monodromy_eq_zpow`: the monodromy character of a covering whose fibres
  are the orbits of the powers of a homeomorphism, in terms of lifts of loops.
* `exists_isCoveringMap_zpow_monodromy_of_surjective`: every homomorphism of the fundamental
  group onto the infinite cyclic group is the monodromy character of such a covering.
-/

open Topology unitInterval

namespace AddCircle

variable {X : Type*} [TopologicalSpace X] {a : ℝ}

/-- The up shift of the fibre product `{(x, r) | φ x = r mod a}` of a map `φ` to the circle
`ℝ / ℤ a` with the quotient map of the line: the homeomorphism `(x, r) ↦ (x, r + a)`. -/
def pullbackShift (φ : X → AddCircle a) :
    Function.Pullback φ ((↑) : ℝ → AddCircle a) ≃ₜ
      Function.Pullback φ ((↑) : ℝ → AddCircle a) :=
  have hup : ∀ e : Function.Pullback φ ((↑) : ℝ → AddCircle a),
      φ e.1.1 = ((e.1.2 + a : ℝ) : AddCircle a) := fun e => by
    rw [AddCircle.coe_add_period]
    exact e.2
  have hdown : ∀ e : Function.Pullback φ ((↑) : ℝ → AddCircle a),
      φ e.1.1 = ((e.1.2 - a : ℝ) : AddCircle a) := fun e => by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    exact e.2
  { toFun := fun e => ⟨(e.1.1, e.1.2 + a), hup e⟩
    invFun := fun e => ⟨(e.1.1, e.1.2 - a), hdown e⟩
    left_inv := fun e => Subtype.ext (Prod.ext rfl (add_sub_cancel_right e.1.2 a))
    right_inv := fun e => Subtype.ext (Prod.ext rfl (sub_add_cancel e.1.2 a))
    continuous_toFun := Continuous.subtype_mk
      (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.add continuous_const)) hup
    continuous_invFun := Continuous.subtype_mk
      (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.sub continuous_const))
      hdown }

/-- The up shift sends `(x, r)` to `(x, r + a)`. -/
theorem pullbackShift_apply (φ : X → AddCircle a)
    (e : Function.Pullback φ ((↑) : ℝ → AddCircle a)) :
    (pullbackShift φ e).1 = (e.1.1, e.1.2 + a) :=
  rfl

/-- The inverse of the up shift, the down shift, sends `(x, r)` to `(x, r - a)`. -/
theorem pullbackShift_symm_apply (φ : X → AddCircle a)
    (e : Function.Pullback φ ((↑) : ℝ → AddCircle a)) :
    ((pullbackShift φ).symm e).1 = (e.1.1, e.1.2 - a) :=
  rfl

/-- The `n`-th power of the up shift sends `(x, r)` to `(x, r + n a)`. -/
theorem pullbackShift_zpow_apply (φ : X → AddCircle a) (n : ℤ)
    (e : Function.Pullback φ ((↑) : ℝ → AddCircle a)) :
    ((pullbackShift φ ^ n) e).1 = (e.1.1, e.1.2 + n • a) := by
  induction n using Int.induction_on generalizing e with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, pullbackShift_apply, add_zsmul, one_zsmul]
    ext
    · rfl
    · simp only; ring
  | pred k ih =>
    have hinv : (pullbackShift φ)⁻¹ e = (pullbackShift φ).symm e := rfl
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, hinv, pullbackShift_symm_apply, sub_zsmul,
      one_zsmul]
    ext
    · rfl
    · simp only; ring


/-! ### The first projection is a covering map whose fibres are the orbits of the shift -/

/-- The first projection of the fibre product of a continuous map to the circle with the
quotient map of the line is a covering map. -/
theorem isCoveringMap_pullback_fst (φ : C(X, AddCircle a)) :
    IsCoveringMap
      (Function.Pullback.fst : Function.Pullback φ ((↑) : ℝ → AddCircle a) → X) := by
  let _ := (AddCircle.isAddQuotientCoveringMap_coe a).pullbackAddAction φ
  exact ((AddCircle.isAddQuotientCoveringMap_coe a).pullback φ.continuous).isCoveringMap

/-- The first projection of the fibre product of a map to the circle with the quotient map of
the line is onto. -/
theorem pullback_fst_surjective {X : Type*} (φ : X → AddCircle a) :
    Function.Surjective
      (Function.Pullback.fst : Function.Pullback φ ((↑) : ℝ → AddCircle a) → X) := by
  intro x
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (φ x)
  exact ⟨⟨(x, r), hr.symm⟩, rfl⟩

/-- Two points of the fibre product lie over the same point exactly when a power of the up
shift carries one to the other. -/
theorem pullback_fst_eq_iff (φ : X → AddCircle a)
    (e e' : Function.Pullback φ ((↑) : ℝ → AddCircle a)) :
    e.fst = e'.fst ↔ ∃ n : ℤ, (pullbackShift φ ^ n) e = e' := by
  constructor
  · intro h
    have h1 : e.1.1 = e'.1.1 := h
    have h2 : ((e.1.2 : ℝ) : AddCircle a) = ((e'.1.2 : ℝ) : AddCircle a) := by
      rw [← e.2, ← e'.2, h1]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_coe_iff_exists_zpow_addRight a _ _).1 h2
    rw [Homeomorph.zpow_addRight_apply] at hn
    refine ⟨n, Subtype.ext ?_⟩
    rw [pullbackShift_zpow_apply, hn, h1]
  · rintro ⟨n, rfl⟩
    exact (congrArg Prod.fst (pullbackShift_zpow_apply φ n e)).symm

/-- No power of the up shift other than the identity has a fixed point, when the period is not
zero. -/
theorem eq_zero_of_pullbackShift_zpow_apply_eq (ha : a ≠ 0) (φ : X → AddCircle a) {n : ℤ}
    {e : Function.Pullback φ ((↑) : ℝ → AddCircle a)} (h : (pullbackShift φ ^ n) e = e) :
    n = 0 := by
  have h1 := congrArg Prod.snd
    ((pullbackShift_zpow_apply φ n e).symm.trans (congrArg Subtype.val h))
  have h2 : n • a = 0 := by simpa using h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact (ha h3).elim


/-! ### Connectedness of the fibre product -/

/-- A path `γ` of the base from `x` to `y` lifts to the fibre product: the point `(x, r)` is
joined to the point `(y, r')`, where `r'` is the end of the lift to the line, starting at `r`,
of the image of `γ` in the circle. -/
theorem exists_joined_liftPath (φ : C(X, AddCircle a)) {x y : X} (γ : Path x y) (r : ℝ)
    (hr : φ x = (r : AddCircle a))
    (h0 : (φ.comp γ.toContinuousMap) 0 = ((r : ℝ) : AddCircle a)) :
    ∃ h : φ y = (((AddCircle.isCoveringMap_coe a).liftPath (φ.comp γ.toContinuousMap) r h0 1 :
        ℝ) : AddCircle a),
      Joined (⟨(x, r), hr⟩ : Function.Pullback φ ((↑) : ℝ → AddCircle a))
        ⟨(y, (AddCircle.isCoveringMap_coe a).liftPath (φ.comp γ.toContinuousMap) r h0 1), h⟩ := by
  set ρ := (AddCircle.isCoveringMap_coe a).liftPath (φ.comp γ.toContinuousMap) r h0 with hρ
  have hlift : ∀ s : I, φ (γ s) = ((ρ s : ℝ) : AddCircle a) := fun s =>
    (congrFun ((AddCircle.isCoveringMap_coe a).liftPath_lifts (φ.comp γ.toContinuousMap) r h0)
      s).symm
  have h1 : φ y = ((ρ 1 : ℝ) : AddCircle a) := by
    have := hlift 1
    rwa [γ.target] at this
  refine ⟨h1, ⟨?_⟩⟩
  exact
    { toFun := fun s => ⟨(γ s, ρ s), hlift s⟩
      continuous_toFun := Continuous.subtype_mk (γ.continuous.prodMk ρ.continuous) hlift
      source' := Subtype.ext (Prod.ext γ.source
        ((AddCircle.isCoveringMap_coe a).liftPath_zero (φ.comp γ.toContinuousMap) r h0))
      target' := Subtype.ext (Prod.ext γ.target rfl) }

/-- Two points of the fibre product over a point `x` of the base are joined by a path as soon as
the map of fundamental groups at `x` induced by `φ` is onto. -/
theorem joined_of_fst_eq (φ : C(X, AddCircle a)) {x : X}
    (hsurj : Function.Surjective (FundamentalGroup.map φ x))
    (e₁ e₂ : Function.Pullback φ ((↑) : ℝ → AddCircle a)) (h₁ : e₁.fst = x) (h₂ : e₂.fst = x) :
    Joined e₁ e₂ := by
  obtain ⟨⟨x₁, r₁⟩, hr₁⟩ := e₁
  obtain ⟨⟨x₂, r₂⟩, hr₂⟩ := e₂
  obtain rfl : x₁ = x := h₁
  obtain rfl : x₂ = x₁ := h₂
  have hr₁' : φ x₂ = (r₁ : AddCircle a) := hr₁
  have hr₂' : φ x₂ = (r₂ : AddCircle a) := hr₂
  let w : Path r₁ r₂ := PathConnectedSpace.somePath r₁ r₂
  let α : Path (φ x₂) (φ x₂) :=
    { toFun := fun s => ((w s : ℝ) : AddCircle a)
      continuous_toFun := continuous_quotient_mk'.comp w.continuous
      source' := by rw [w.source, hr₁']
      target' := by rw [w.target, hr₂'] }
  obtain ⟨δ, hδ⟩ := hsurj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))
  obtain ⟨δ₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ)
  have hhom : (δ₀.map φ.continuous).Homotopic α := Path.Homotopic.Quotient.exact hδ
  have h0 : (φ.comp δ₀.toContinuousMap) 0 = ((r₁ : ℝ) : AddCircle a) := by
    simp [hr₁']
  have h0' : α.toContinuousMap 0 = ((r₁ : ℝ) : AddCircle a) := by
    simp [hr₁']
  obtain ⟨h, hj⟩ := exists_joined_liftPath φ δ₀ r₁ hr₁' h0
  have hend :
      (AddCircle.isCoveringMap_coe a).liftPath (φ.comp δ₀.toContinuousMap) r₁ h0 1 = r₂ := by
    have e1 :=
      (AddCircle.isCoveringMap_coe a).liftPath_apply_one_eq_of_homotopicRel hhom r₁ h0 h0'
    have e2 : w.toContinuousMap =
        (AddCircle.isCoveringMap_coe a).liftPath α.toContinuousMap r₁ h0' :=
      ((AddCircle.isCoveringMap_coe a).eq_liftPath_iff' h0').2 ⟨rfl, w.source⟩
    refine e1.trans ?_
    rw [← e2]
    exact w.target
  have hpt : (⟨(x₂,
      (AddCircle.isCoveringMap_coe a).liftPath (φ.comp δ₀.toContinuousMap) r₁ h0 1), h⟩ :
      Function.Pullback φ ((↑) : ℝ → AddCircle a)) = ⟨(x₂, r₂), hr₂⟩ :=
    Subtype.ext (Prod.ext rfl hend)
  rw [hpt] at hj
  exact hj

/-- The fibre product of a map `φ` from a path connected space to the circle with the quotient
map of the line is path connected as soon as the map of fundamental groups induced by `φ` at one
point is onto. -/
theorem pathConnectedSpace_pullback [PathConnectedSpace X] (φ : C(X, AddCircle a)) {x : X}
    (hsurj : Function.Surjective (FundamentalGroup.map φ x)) :
    PathConnectedSpace (Function.Pullback φ ((↑) : ℝ → AddCircle a)) := by
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (φ x)
  let e₀ : Function.Pullback φ ((↑) : ℝ → AddCircle a) := ⟨(x, r₀), hr₀.symm⟩
  have key : ∀ e : Function.Pullback φ ((↑) : ℝ → AddCircle a), Joined e e₀ := by
    intro e
    obtain ⟨h, hj⟩ := exists_joined_liftPath φ (PathConnectedSpace.somePath e.1.1 x) e.1.2 e.2
      (by simpa using e.2)
    exact hj.trans (joined_of_fst_eq φ hsurj _ _ rfl rfl)
  exact ⟨⟨e₀⟩, fun e e' => (key e).trans (key e').symm⟩

/-- If the fibre product of a map `φ` to the circle with the quotient map of the line is path
connected, then the map of fundamental groups induced by `φ` is onto at every point. -/
theorem surjective_map_of_pathConnectedSpace_pullback (φ : C(X, AddCircle a))
    [PathConnectedSpace (Function.Pullback φ ((↑) : ℝ → AddCircle a))] (x : X) :
    Function.Surjective (FundamentalGroup.map φ x) := by
  intro c
  obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)
  obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (φ x)
  have hr₁' : φ x = (r₁ : AddCircle a) := hr₁.symm
  have h0 : α.toContinuousMap 0 = ((r₁ : ℝ) : AddCircle a) := by simp [hr₁']
  set ρ := (AddCircle.isCoveringMap_coe a).liftPath α.toContinuousMap r₁ h0 with hρ
  have hlift : ∀ s : I, ((ρ s : ℝ) : AddCircle a) = α s := fun s =>
    congrFun ((AddCircle.isCoveringMap_coe a).liftPath_lifts α.toContinuousMap r₁ h0) s
  have hr₂ : φ x = ((ρ 1 : ℝ) : AddCircle a) := by rw [hlift 1, α.target]
  let e₁ : Function.Pullback φ ((↑) : ℝ → AddCircle a) := ⟨(x, r₁), hr₁'⟩
  let e₂ : Function.Pullback φ ((↑) : ℝ → AddCircle a) := ⟨(x, ρ 1), hr₂⟩
  let Γ : Path e₁ e₂ := PathConnectedSpace.somePath e₁ e₂
  let δ₀ : Path x x := Γ.map (continuous_fst.comp continuous_subtype_val)
  let τ : Path r₁ (ρ 1) := Γ.map (continuous_snd.comp continuous_subtype_val)
  let ρ' : Path r₁ (ρ 1) :=
    ⟨ρ, (AddCircle.isCoveringMap_coe a).liftPath_zero α.toContinuousMap r₁ h0, rfl⟩
  let Q : C(ℝ, AddCircle a) := ⟨((↑) : ℝ → AddCircle a), continuous_quotient_mk'⟩
  have hom : ContinuousMap.HomotopicRel (τ.map Q.continuous).toContinuousMap
      (ρ'.map Q.continuous).toContinuousMap {0, 1} :=
    (SimplyConnectedSpace.paths_homotopic τ ρ').map Q
  have e1 : (τ.map Q.continuous).toContinuousMap = (δ₀.map φ.continuous).toContinuousMap := by
    ext s
    exact ((Γ s).2).symm
  have e2 : (ρ'.map Q.continuous).toContinuousMap = α.toContinuousMap := by
    ext s
    exact hlift s
  rw [e1, e2] at hom
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ₀), ?_⟩
  exact Path.Homotopic.Quotient.eq.2 hom

end AddCircle

/-! ### The monodromy character -/

universe u

/-- Let `p : E → X` be a covering map onto `X` from a path connected space whose fibres are the
orbits of the powers of a homeomorphism `t` of infinite order, and `e` a point of `E`. There is
a homomorphism `ψ` of the fundamental group of `X` at `p e` onto the infinite cyclic group such
that the lift of a loop of class `γ` that starts at `e` ends at `t ^ ψ(γ) e`; its kernel is the
image of the fundamental group of `E`. -/
theorem IsCoveringMap.exists_monodromy_eq_zpow {E X : Type u} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    [PathConnectedSpace E] {t : E ≃ₜ E}
    (hfib : ∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e')
    (hinf : ∀ n : ℤ, t ^ n = 1 → n = 0) (e : E) :
    ∃ ψ : FundamentalGroup X (p e) →* Multiplicative ℤ, Function.Surjective ψ ∧
      ψ.ker = (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range ∧
      ∀ γ : FundamentalGroup X (p e),
        (hp.monodromy γ ⟨e, rfl⟩ : E) = (t ^ Multiplicative.toAdd (ψ γ)) e := by
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hs hfib hinf
  refine ⟨Hurewicz.monodromyInt hq e, Hurewicz.monodromyInt_surjective hq e,
    Hurewicz.ker_monodromyInt hq e, fun γ => ?_⟩
  have h1 := (Hurewicz.monodromyInt_eq_iff hq e γ
    (Multiplicative.toAdd (Hurewicz.monodromyInt hq e γ))).1 rfl
  exact (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm

/-- Over a path connected, locally path connected and semilocally simply connected space, every
homomorphism `ψ` of the fundamental group onto the infinite cyclic group is the monodromy of a
covering map from a path connected space whose fibres are the orbits of the powers of a
homeomorphism `t` of infinite order: the lift of a loop of class `γ` that starts at a suitable
point `e` over the base point ends at `t ^ ψ(γ) e`. -/
theorem exists_isCoveringMap_zpow_monodromy_of_surjective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x₀ : X} (ψ : FundamentalGroup X x₀ →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (t : E ≃ₜ E) (hp : IsCoveringMap p)
      (e : p ⁻¹' {x₀}), Function.Surjective p ∧ PathConnectedSpace E ∧
        (∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') ∧ (∀ n : ℤ, t ^ n = 1 → n = 0) ∧
        ∀ γ : FundamentalGroup X x₀,
          (hp.monodromy γ e : E) = (t ^ Multiplicative.toAdd (ψ γ)) e := by
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp ψ) hX
  have hc : ContinuousConstSMul (Multiplicative ℤ) E := hp.toContinuousConstSMul
  have hpow : ∀ (n : ℤ) (a : E),
      (Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ)) ^ n) a = Multiplicative.ofAdd n • a := by
    intro n a
    rw [Homeomorph.zpow_smul_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨E, inferInstance, p, Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ)), hp.isCoveringMap,
    e, hp.surjective, ?_, fun a b => ?_, fun n hn => ?_, fun γ => ?_⟩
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
  · have h1 : hp.fundamentalGroupToMulOpposite e γ = MulOpposite.op (ψ γ) := by
      rw [he]
      rfl
    rw [hpow]
    exact (hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm
