/-
The action of the gauge transformations on sets of path transports, and the integral over flat
bundles as a sum over its orbits.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.Covering.TransportGluing

/-!
# The gauge group acting on path transports

The gauge transformations of a space `X` with values in a group `G` which are `1` on a set `B`
form a group, a subgroup of the group of all functions from `X` to `G`.  It acts on every set of
path transports that is preserved by these gauge transformations, and the integral
`FiniteGauge.bundleIntegral` over such a set is the sum over the orbits of this action of the
function divided by the order of the stabiliser.

## Main definitions and results

* `FiniteGauge.gaugeSubgroup G B`: the group of the gauge transformations which are `1` on `B`.
* `FiniteGauge.gaugeMulAction B C hC`: its action on a set `C` of path transports,
  `k • ρ = ρ.gauge k⁻¹`.
* `FiniteGauge.gaugeOrbitEquiv`: the classes of `FiniteGauge.gaugeSetoid` are the orbits.
* `FiniteGauge.gaugeStabilizerEquiv`: the stabiliser is the set of automorphisms counted by the
  integral.
* `FiniteGauge.bundleIntegral_eq_finsum_orbit`: the integral as a sum over the orbits.
* `FiniteGauge.restrictionMulAction`: the action on the path transports with a given
  restriction along a map, of the gauge transformations that are `1` on the image of the map.
-/

open MulAction Function

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- The group of the gauge transformations of `X` with values in `G` which are `1` on the set
`B`, a subgroup of the group of all functions from `X` to `G`. -/
def gaugeSubgroup (G : Type*) [Group G] (B : Set X) : Subgroup (X → G) where
  carrier := {k | ∀ x ∈ B, k x = 1}
  mul_mem' := fun {a b} ha hb x hx => by
    rw [Pi.mul_apply, ha x hx, hb x hx, one_mul]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha x hx => by
    rw [Pi.inv_apply, ha x hx, inv_one]

omit [TopologicalSpace X] in
/-- A function is in the gauge group relative to `B` exactly when it is `1` on `B`. -/
theorem mem_gaugeSubgroup {B : Set X} {k : X → G} :
    k ∈ gaugeSubgroup G B ↔ ∀ x ∈ B, k x = 1 := Iff.rfl

variable (B : Set X) (C : Set (PathTransport X G))

/-- The action of the gauge transformations which are `1` on `B` on a set `C` of path
transports which they preserve: `k • ρ` is the gauge transform of `ρ` by the inverse of `k`. -/
@[reducible]
def gaugeMulAction
    (hC : ∀ ρ ∈ C, ∀ k : X → G, (∀ x ∈ B, k x = 1) → ρ.gauge k ∈ C) :
    MulAction (gaugeSubgroup G B) C where
  smul k ρ := ⟨ρ.1.gauge (k : X → G)⁻¹, hC ρ.1 ρ.2 _ (inv_mem k.2)⟩
  one_smul ρ := Subtype.ext (by
    change ρ.1.gauge ((1 : X → G))⁻¹ = ρ.1
    rw [inv_one]
    exact ρ.1.gauge_one)
  mul_smul k k' ρ := Subtype.ext (by
    change ρ.1.gauge ((k : X → G) * (k' : X → G))⁻¹ =
      (ρ.1.gauge (k' : X → G)⁻¹).gauge (k : X → G)⁻¹
    rw [PathTransport.gauge_gauge, mul_inv_rev]
    rfl)

variable {B C} [MulAction (gaugeSubgroup G B) C]
  (hact : ∀ (k : gaugeSubgroup G B) (ρ : C),
    ((k • ρ : C) : PathTransport X G) = ρ.1.gauge (k : X → G)⁻¹)

include hact in
/-- Two path transports are in the same orbit of the gauge group exactly when they are gauge
equivalent. -/
theorem orbitRel_iff_gaugeSetoid (ρ ρ' : C) :
    (orbitRel (gaugeSubgroup G B) C).r ρ ρ' ↔ (gaugeSetoid B C).r ρ ρ' := by
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg Subtype.val hk
    simp only at h
    rw [hact] at h
    refine ⟨fun x => (k : X → G) x, k.2, ?_⟩
    rw [← h, PathTransport.gauge_gauge]
    have e : (fun x => (k : X → G)⁻¹ x * (k : X → G) x) = fun _ => 1 := by
      funext x
      rw [Pi.inv_apply, inv_mul_cancel]
    rw [e, PathTransport.gauge_one]
  · rintro ⟨k, hk, h⟩
    refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
    simp only
    rw [hact, h, PathTransport.gauge_gauge]
    have e : (fun x => k x * (k⁻¹ : X → G) x) = fun _ => 1 := by
      funext x
      rw [Pi.inv_apply, mul_inv_cancel]
    rw [e, PathTransport.gauge_one]

include hact in
/-- A gauge transformation fixes a path transport under the action exactly when the gauge
transform by it is the path transport itself. -/
theorem smul_eq_iff_gauge_eq (k : gaugeSubgroup G B) (ρ : C) :
    k • ρ = ρ ↔ ρ.1.gauge (k : X → G) = ρ.1 := by
  have e : (fun x => (k : X → G)⁻¹ x * (k : X → G) x) = fun _ => 1 := by
    funext x
    rw [Pi.inv_apply, inv_mul_cancel]
  have e' : (fun x => (k : X → G) x * (k : X → G)⁻¹ x) = fun _ => 1 := by
    funext x
    rw [Pi.inv_apply, mul_inv_cancel]
  rw [Subtype.ext_iff, hact]
  constructor
  · intro h
    have h2 : (ρ.1.gauge (k : X → G)⁻¹).gauge (k : X → G) = ρ.1.gauge (k : X → G) :=
      congrArg (fun τ => τ.gauge (k : X → G)) h
    rw [PathTransport.gauge_gauge, e, PathTransport.gauge_one] at h2
    exact h2.symm
  · intro h
    have h2 : (ρ.1.gauge (k : X → G)).gauge (k : X → G)⁻¹ = ρ.1.gauge (k : X → G)⁻¹ :=
      congrArg (fun τ => τ.gauge (k : X → G)⁻¹) h
    rw [PathTransport.gauge_gauge, e', PathTransport.gauge_one] at h2
    exact h2.symm

/-- The classes of gauge equivalence are the orbits of the gauge group. -/
def gaugeOrbitEquiv : Quotient (gaugeSetoid B C) ≃ orbitRel.Quotient (gaugeSubgroup G B) C :=
  Quotient.congr (Equiv.refl C) fun ρ ρ' => (orbitRel_iff_gaugeSetoid hact ρ ρ').symm

/-- The stabiliser of a path transport in the gauge group is the set of the gauge
transformations, `1` on `B`, that leave it unchanged. -/
def gaugeStabilizerEquiv (ρ : C) :
    stabilizer (gaugeSubgroup G B) ρ ≃
      {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.1.gauge k = ρ.1} where
  toFun k := ⟨(k.1 : X → G), k.1.2,
    (smul_eq_iff_gauge_eq hact k.1 ρ).1 (mem_stabilizer_iff.1 k.2)⟩
  invFun k := ⟨⟨k.1, k.2.1⟩,
    mem_stabilizer_iff.2 ((smul_eq_iff_gauge_eq hact ⟨k.1, k.2.1⟩ ρ).2 k.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representative of an orbit of the gauge group used by the integral over flat
bundles. -/
def gaugeOrbitRep (c : orbitRel.Quotient (gaugeSubgroup G B) C) : C :=
  ((gaugeOrbitEquiv hact).symm c).out

/-- The representative of an orbit lies in the orbit. -/
theorem mk_gaugeOrbitRep : LeftInverse Quotient.mk'' (gaugeOrbitRep hact) := fun c => by
  have h : gaugeOrbitEquiv hact (Quotient.mk _ ((gaugeOrbitEquiv hact).symm c).out) = c := by
    rw [Quotient.out_eq, Equiv.apply_symm_apply]
  exact h

/-- **The integral over flat bundles as a sum over orbits.**  The integral of a function over
a set of path transports preserved by the gauge transformations that are `1` on `B` is the sum,
over the orbits of the group of these gauge transformations, of the function divided by the
order of the stabiliser. -/
theorem bundleIntegral_eq_finsum_orbit (F : PathTransport X G → ℂ) :
    bundleIntegral B C F = ∑ᶠ c : orbitRel.Quotient (gaugeSubgroup G B) C,
      F (gaugeOrbitRep hact c).1 /
        (Nat.card (stabilizer (gaugeSubgroup G B) (gaugeOrbitRep hact c)) : ℂ) := by
  unfold bundleIntegral
  rw [← finsum_comp_equiv (gaugeOrbitEquiv hact)]
  refine finsum_congr fun c => ?_
  have e : gaugeOrbitRep hact (gaugeOrbitEquiv hact c) = c.out := by
    unfold gaugeOrbitRep
    rw [Equiv.symm_apply_apply]
  rw [e, Nat.card_congr (gaugeStabilizerEquiv hact c.out)]

section Restriction

variable {Y : Type} [TopologicalSpace Y]

/-- A gauge transformation that is `1` on the image of a map does not change the restriction of
a path transport along the map. -/
theorem comap_gauge_of_forall_range {i : C(Y, X)} {τ : PathTransport Y G}
    {ρ : PathTransport X G} (hρ : ρ.comap i = τ) {k : X → G}
    (hk : ∀ x ∈ Set.range i, k x = 1) : (ρ.gauge k).comap i = τ := by
  have e : k ∘ i = fun _ => 1 := funext fun y => hk _ ⟨y, rfl⟩
  rw [PathTransport.comap_gauge, e, PathTransport.gauge_one, hρ]

/-- The action of the gauge transformations that are `1` on the image of a map `i` on the path
transports with a given restriction along `i`. -/
instance restrictionMulAction (i : C(Y, X)) (τ : PathTransport Y G) :
    MulAction (gaugeSubgroup G (Set.range i)) {ρ : PathTransport X G | ρ.comap i = τ} :=
  gaugeMulAction _ _ fun _ hρ _ hk => comap_gauge_of_forall_range hρ hk

/-- The action on the path transports with a given restriction is the gauge transform by the
inverse. -/
theorem coe_restriction_smul (i : C(Y, X)) (τ : PathTransport Y G)
    (k : gaugeSubgroup G (Set.range i)) (ρ : {ρ : PathTransport X G | ρ.comap i = τ}) :
    ((k • ρ : {ρ : PathTransport X G | ρ.comap i = τ}) : PathTransport X G) =
      ρ.1.gauge (k : X → G)⁻¹ := rfl

end Restriction

end FiniteGauge
