/-
Potentials given near each point of a simply connected space.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local potentials

A set with steps, each weighted by an element of a group, is spread over a simply connected
space: every point carries a part that only shrinks nearby, any two members of a part are joined
by steps inside it, and each member is carried by a connected set of points. If the weights have a
potential on each part, they have a potential on all steps inside the parts.

## Main results

* `FiniteTypeFoundations.SpinLift.exists_potential`
-/

open Filter Topology Set

namespace FiniteTypeFoundations.SpinLift

variable {Y 𝒯 K G : Type*} [Group G] (nb : 𝒯 → K → 𝒯) (u : 𝒯 → K → G)

/-- A potential of the weights of the steps inside a set. -/
def IsPotentialOn (s : Set 𝒯) (p : 𝒯 → G) : Prop :=
  ∀ T ∈ s, ∀ k, nb T k ∈ s → p (nb T k) = u T k * p T

/-- Two members of a set are joined by steps inside it. -/
def IsStepConnected (s : Set 𝒯) : Prop :=
  ∀ T ∈ s, ∀ T' ∈ s, Relation.ReflTransGen (fun a b => b ∈ s ∧ ∃ k, nb a k = b) T T'

variable {nb u}

/-- Potentials on a connected set differ by a constant on the right. -/
theorem IsPotentialOn.inv_mul_eq {s t : Set 𝒯} (hst : s ⊆ t) (hs : IsStepConnected nb s)
    {p q : 𝒯 → G} (hp : IsPotentialOn nb u t p) (hq : IsPotentialOn nb u s q) {T T' : 𝒯}
    (hT : T ∈ s) (hT' : T' ∈ s) : (p T')⁻¹ * q T' = (p T)⁻¹ * q T := by
  suffices H : ∀ U, Relation.ReflTransGen (fun a b => b ∈ s ∧ ∃ k, nb a k = b) T U →
      U ∈ s ∧ (p U)⁻¹ * q U = (p T)⁻¹ * q T from (H T' (hs T hT T' hT')).2
  intro U h
  induction h with
  | refl => exact ⟨hT, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨hb, k, rfl⟩ := hab
    refine ⟨hb, ?_⟩
    rw [hp a (hst ih.1) k (hst hb), hq a ih.1 k hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact ih.2

variable [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- **Local potentials give a potential.** -/
theorem exists_potential (St : Y → Set 𝒯) (hne : ∀ y, (St y).Nonempty)
    (hev : ∀ y, ∀ᶠ z in 𝓝 y, St z ⊆ St y) (hconn : ∀ y, IsStepConnected nb (St y))
    (hloc : ∀ y, ∃ p, IsPotentialOn nb u (St y) p)
    (hpre : ∀ T, IsPreconnected {y | T ∈ St y}) :
    ∃ Ψ, ∀ y, IsPotentialOn nb u (St y) Ψ := by
  classical
  choose p hp using hloc
  choose pick hpick using hne
  let φ : Y → Y → G := fun x y => (p x (pick y))⁻¹ * p y (pick y)
  have hφeq : ∀ x y, St y ⊆ St x → ∀ T ∈ St y, p y T = p x T * φ x y := fun x y h T hT => by
    rw [← mul_inv_cancel_left (p x T) (p y T)]
    exact congrArg _ ((hp x).inv_mul_eq h (hconn y) (hp y) (hpick y) hT)
  have htrans : ∀ x y z, St y ⊆ St x → St z ⊆ St y → φ x z = φ x y * φ y z := fun x y z h h' => by
    show _ = φ x y * ((p y (pick z))⁻¹ * p z (pick z))
    rw [hφeq x y h _ (h' (hpick z))]
    simp only [φ, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun x => inv_mul_cancel _,
      fun x => (hev x).mono fun y hy => (hev y).mono fun z hz => ?_⟩
    exact htrans x y z hy hz
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hφ.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id Y) y₀ ⟨y₀, 1⟩ rfl
  have hpt : ∀ y, (F y).point = y := fun y => congrFun hF y
  let g : Y → G := fun y => (F y).value
  have hg : ∀ x, ∀ᶠ z in 𝓝 x, St z ⊆ St x ∧ g z = g x * φ x z := by
    intro x
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hev x)
    have hO : IsOpen {e : IsLocalCocycle.Total φ | e.point ∈ U ∧ e.value = g x * φ x e.point} := by
      rintro ⟨y, h⟩ ⟨hy : y ∈ U, rfl : h = g x * φ x y⟩
      filter_upwards [hUo.mem_nhds hy, hev y] with z hz hz'
      refine ⟨hz, ?_⟩
      show g x * φ x y * φ y z = g x * φ x z
      rw [htrans x y z (hU y hy) hz', mul_assoc]
    have hx : F x ∈ {e : IsLocalCocycle.Total φ | e.point ∈ U ∧ e.value = g x * φ x e.point} := by
      refine ⟨(hpt x).symm ▸ hxU, ?_⟩
      show g x = g x * φ x (F x).point
      rw [hpt, hφ.self, mul_one]
    filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hx)] with z hz
    obtain ⟨h1, h2⟩ := hz
    rw [hpt] at h1 h2
    exact ⟨hU z h1, h2⟩
  have hloc' : ∀ T, ∀ x, T ∈ St x → ∀ᶠ z in 𝓝 x, T ∈ St z →
      p z T * (g z)⁻¹ = p x T * (g x)⁻¹ := fun T x _ => (hg x).mono fun z ⟨hsub, hz⟩ hT => by
    rw [hφeq x z hsub T hT, hz]
    simp [mul_assoc]
  let Ψ : 𝒯 → G := fun T => if h : ∃ y, T ∈ St y then p h.choose T * (g h.choose)⁻¹ else 1
  have hΨ : ∀ y, ∀ T ∈ St y, Ψ T = p y T * (g y)⁻¹ := by
    intro y T hT
    have h : ∃ y, T ∈ St y := ⟨y, hT⟩
    have : PreconnectedSpace {y | T ∈ St y} := Subtype.preconnectedSpace (hpre T)
    have hc : IsLocallyConstant fun z : {y | T ∈ St y} => p z T * (g z)⁻¹ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hloc' T x.1 x.2)] with z hz
      exact hz z.2
    simp only [Ψ, dif_pos h]
    exact hc.apply_eq_of_preconnectedSpace ⟨h.choose, h.choose_spec⟩ ⟨y, hT⟩
  refine ⟨Ψ, fun y T hT k hk => ?_⟩
  rw [hΨ y _ hk, hΨ y _ hT, hp y T hT k hk, mul_assoc]

end FiniteTypeFoundations.SpinLift
