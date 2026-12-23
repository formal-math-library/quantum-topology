/-
The integral over flat bundles under a gauge transformation of the set of bundles.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# The integral over flat bundles and gauge transformations of the boundary condition

The integral `FiniteGauge.bundleIntegral B C F` is taken relative to the gauge transformations
that are `1` on the set `B`.  A gauge transformation `k` which is not `1` on `B` carries the set
`C` of path transports to another set, the classes to the classes and the automorphisms to the
automorphisms, because the gauge transformations that are `1` on `B` form a normal subgroup.
So the integral over the transformed set is the integral of the transformed function.  For the
path transports with a given restriction `τ` along a map `i` this describes the dependence of
the integral on `τ` within its gauge class.

## Main results

* `FiniteGauge.bundleIntegral_image_gauge`: the integral over the image of a set of path
  transports under a gauge transformation.
* `FiniteGauge.bundleIntegral_gauge`: the same as a change of variables.
* `FiniteGauge.bundleIntegral_comap_eq_gauge`: the integral over the path transports with
  restriction `τ.gauge h` along a map.
-/

open Set Function

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- Conjugation by a gauge transformation `k` carries the gauge transformations that are `1` on
`B` and leave `ρ` unchanged to those that leave the gauge transform of `ρ` by `k` unchanged. -/
def stabilizerEquivConj (B : Set X) (ρ : PathTransport X G) (k : X → G) :
    {m : X → G // (∀ x ∈ B, m x = 1) ∧ ρ.gauge m = ρ} ≃
      {m : X → G // (∀ x ∈ B, m x = 1) ∧ (ρ.gauge k).gauge m = ρ.gauge k} where
  toFun m := ⟨fun x => (k x)⁻¹ * m.1 x * k x, fun x hx => by
      change (k x)⁻¹ * m.1 x * k x = 1
      rw [m.2.1 x hx, mul_one, inv_mul_cancel], by
      rw [PathTransport.gauge_gauge]
      have e : (fun x => k x * ((k x)⁻¹ * m.1 x * k x)) = fun x => m.1 x * k x := by
        funext x
        group
      rw [e, ← PathTransport.gauge_gauge, m.2.2]⟩
  invFun m := ⟨fun x => k x * m.1 x * (k x)⁻¹, fun x hx => by
      change k x * m.1 x * (k x)⁻¹ = 1
      rw [m.2.1 x hx, mul_one, mul_inv_cancel], by
      have h := congrArg (fun σ : PathTransport X G => σ.gauge fun x => (k x)⁻¹) m.2.2
      simp only [PathTransport.gauge_gauge] at h
      have e₂ : (fun x => k x * (k x)⁻¹) = fun _ => (1 : G) := by
        funext x
        rw [mul_inv_cancel]
      rw [e₂, PathTransport.gauge_one] at h
      exact h⟩
  left_inv m := Subtype.ext (funext fun x => by
    change k x * ((k x)⁻¹ * m.1 x * k x) * (k x)⁻¹ = m.1 x
    group)
  right_inv m := Subtype.ext (funext fun x => by
    change (k x)⁻¹ * (k x * m.1 x * (k x)⁻¹) * k x = m.1 x
    group)

/-- **The integral over a gauge transformed set of flat bundles.**  For any gauge
transformation `k`, the integral of `F` over the gauge transforms by `k` of the path transports
in `C` is the integral over `C` of `F` of the gauge transform, both relative to the gauge
transformations that are `1` on `B`. -/
theorem bundleIntegral_image_gauge (B : Set X) (C : Set (PathTransport X G)) (k : X → G)
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (m : X → G), ρ ∈ (fun ρ => ρ.gauge k) '' C →
      ρ.gauge m ∈ (fun ρ => ρ.gauge k) '' C → (∀ x ∈ B, m x = 1) → F (ρ.gauge m) = F ρ) :
    bundleIntegral B ((fun ρ : PathTransport X G => ρ.gauge k) '' C) F =
      bundleIntegral B C fun ρ => F (ρ.gauge k) := by
  have hinj : Injective fun ρ : PathTransport X G => ρ.gauge k := by
    intro ρ ρ' h
    have h2 := congrArg (fun σ : PathTransport X G => σ.gauge fun x => (k x)⁻¹) h
    simp only [PathTransport.gauge_gauge, mul_inv_cancel] at h2
    rwa [PathTransport.gauge_one, PathTransport.gauge_one] at h2
  -- the bijection of the two sets
  let E : C ≃ ((fun ρ : PathTransport X G => ρ.gauge k) '' C) :=
    Equiv.Set.image _ C hinj
  have hE : ∀ ρ : C, (E ρ).1 = ρ.1.gauge k := fun _ => rfl
  -- it carries classes to classes
  have hrel : ∀ ρ ρ' : C, (gaugeSetoid B C).r ρ ρ' ↔
      (gaugeSetoid B ((fun ρ : PathTransport X G => ρ.gauge k) '' C)).r (E ρ) (E ρ') := by
    intro ρ ρ'
    constructor
    · rintro ⟨m, hm, h⟩
      refine ⟨fun x => (k x)⁻¹ * m x * k x, fun x hx => by
        change (k x)⁻¹ * m x * k x = 1
        rw [hm x hx, mul_one, inv_mul_cancel], ?_⟩
      rw [hE, hE, h, PathTransport.gauge_gauge, PathTransport.gauge_gauge]
      congr 1
      funext x
      group
    · rintro ⟨m, hm, h⟩
      refine ⟨fun x => k x * m x * (k x)⁻¹, fun x hx => by
        change k x * m x * (k x)⁻¹ = 1
        rw [hm x hx, mul_one, mul_inv_cancel], ?_⟩
      rw [hE, hE, PathTransport.gauge_gauge] at h
      apply hinj
      change ρ'.1.gauge k = (ρ.1.gauge fun x => k x * m x * (k x)⁻¹).gauge k
      rw [h, PathTransport.gauge_gauge]
      congr 1
      funext x
      group
  let Q : Quotient (gaugeSetoid B C) ≃
      Quotient (gaugeSetoid B ((fun ρ : PathTransport X G => ρ.gauge k) '' C)) :=
    Quotient.congr E hrel
  rw [bundleIntegral_eq_finsum_of_rep B _ F hF (fun c => E (Q.symm c).out) fun c => by
    have h : Q (Quotient.mk _ (Q.symm c).out) = c := by
      rw [Quotient.out_eq, Equiv.apply_symm_apply]
    exact h]
  rw [← finsum_comp_equiv Q]
  unfold bundleIntegral
  refine finsum_congr fun c => ?_
  rw [Equiv.symm_apply_apply, hE, ← Nat.card_congr (stabilizerEquivConj B c.out.1 k)]

/-- **Change of variables by a gauge transformation.**  For a function `F` on the path
transports in `C` which takes the same value on path transports that differ by a gauge
transformation equal to `1` on `B`, and for any gauge transformation `k`, the integral of
`ρ ↦ F (ρ.gauge k)` over the path transports whose transform by `k` lies in `C` is the integral
of `F` over `C`. -/
theorem bundleIntegral_gauge (B : Set X) (C : Set (PathTransport X G)) (k : X → G)
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (j : X → G), ρ ∈ C → ρ.gauge j ∈ C → (∀ x ∈ B, j x = 1) →
      F (ρ.gauge j) = F ρ) :
    bundleIntegral B {ρ | ρ.gauge k ∈ C} (fun ρ => F (ρ.gauge k)) = bundleIntegral B C F := by
  have e : (fun ρ : PathTransport X G => ρ.gauge k) '' {ρ | ρ.gauge k ∈ C} = C := by
    ext ρ
    constructor
    · rintro ⟨ρ', hρ', rfl⟩
      exact hρ'
    · intro hρ
      have h : (ρ.gauge fun x => (k x)⁻¹).gauge k = ρ := by
        rw [PathTransport.gauge_gauge]
        simp only [inv_mul_cancel]
        exact ρ.gauge_one
      exact ⟨ρ.gauge fun x => (k x)⁻¹, by change (ρ.gauge fun x => (k x)⁻¹).gauge k ∈ C; rwa [h],
        h⟩
  have h := bundleIntegral_image_gauge B {ρ | ρ.gauge k ∈ C} k F (by rwa [e])
  rw [e] at h
  exact h.symm

/-- **The integral over the flat bundles whose restriction is a gauge transform.**  Let `k` be a
gauge transformation of `X` which restricts along `i` to the gauge transformation `h` of `Y`.
The integral of `F` over the path transports on `X` with restriction `τ.gauge h` is the
integral, over those with restriction `τ`, of `F` of the gauge transform by `k`. -/
theorem bundleIntegral_comap_eq_gauge {Y : Type} [TopologicalSpace Y] (i : C(Y, X))
    (τ : PathTransport Y G) (h : Y → G) (k : X → G) (hk : ∀ y, k (i y) = h y)
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (m : X → G), ρ.comap i = τ.gauge h →
      (∀ x ∈ Set.range i, m x = 1) → F (ρ.gauge m) = F ρ) :
    bundleIntegral (Set.range i) {ρ | ρ.comap i = τ.gauge h} F =
      bundleIntegral (Set.range i) {ρ | ρ.comap i = τ} fun ρ => F (ρ.gauge k) := by
  have hki : k ∘ i = h := funext hk
  have e : {ρ : PathTransport X G | ρ.comap i = τ.gauge h} =
      (fun ρ : PathTransport X G => ρ.gauge k) '' {ρ | ρ.comap i = τ} := by
    ext ρ
    constructor
    · intro hρ
      refine ⟨ρ.gauge fun x => (k x)⁻¹, ?_, ?_⟩
      · change (ρ.gauge fun x => (k x)⁻¹).comap i = τ
        have hρ' : ρ.comap i = τ.gauge h := hρ
        rw [PathTransport.comap_gauge, hρ', PathTransport.gauge_gauge]
        have e' : (fun y => h y * ((fun x => (k x)⁻¹) ∘ i) y) = fun _ => (1 : G) := by
          funext y
          change h y * (k (i y))⁻¹ = 1
          rw [hk, mul_inv_cancel]
        rw [e', PathTransport.gauge_one]
      · change (ρ.gauge fun x => (k x)⁻¹).gauge k = ρ
        rw [PathTransport.gauge_gauge]
        simp only [inv_mul_cancel]
        exact ρ.gauge_one
    · rintro ⟨ρ', hρ', rfl⟩
      change (ρ'.gauge k).comap i = τ.gauge h
      have hρ'' : ρ'.comap i = τ := hρ'
      rw [PathTransport.comap_gauge, hρ'', hki]
  rw [e]
  refine bundleIntegral_image_gauge _ _ k F fun ρ m hρ _ hm => hF ρ m ?_ hm
  rw [← e] at hρ
  exact hρ

end FiniteGauge
