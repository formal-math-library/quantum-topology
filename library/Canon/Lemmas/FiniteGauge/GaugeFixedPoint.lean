/-
The integral over the flat bundles on a simply connected space with the gauge fixed at a point.
-/
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport

/-!
# Flat bundles with the gauge fixed at a point

On a simply connected space the flat bundles with a point chosen in the fibre over a point `x`
of the space form one class, and this class has no automorphism other than the identity: a
gauge transformation which fixes the trivial path transport is constant, and it is `1` at `x`.
So the integral over these bundles of a gauge invariant function is its value on the trivial
path transport.

* `FiniteGauge.bundleIntegral_singleton_univ_of_simplyConnectedSpace`: the integral over the
  bundles with the gauge fixed at a point of a simply connected space.
-/

namespace FiniteGauge

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- **On a simply connected space there is one flat bundle with the gauge fixed at a point, and
it has no automorphism other than the identity**: the integral over the bundles, with the gauge
fixed at the point `x`, of a gauge invariant function is its value on the trivial path
transport. -/
theorem bundleIntegral_singleton_univ_of_simplyConnectedSpace [SimplyConnectedSpace X] (x : X)
    (F : PathTransport X G → ℂ) (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ) :
    bundleIntegral ({x} : Set X) Set.univ F = F (PathTransport.trivial X G) := by
  have : Unique (Quotient (gaugeSetoid (G := G) ({x} : Set X) Set.univ)) :=
    { default := Quotient.mk _ ⟨PathTransport.trivial X G, Set.mem_univ _⟩
      uniq := fun c => by
        induction c using Quotient.ind with
        | _ ρ =>
          obtain ⟨h, hh⟩ := ρ.1.exists_eq_trivial_gauge
          refine (Quotient.sound (s := gaugeSetoid (G := G) ({x} : Set X) Set.univ)
            (a := ⟨PathTransport.trivial X G, Set.mem_univ _⟩) (b := ρ)
            ⟨fun z => (h x)⁻¹ * h z, fun z hz => ?_, hh.trans ?_⟩).symm
          · rw [Set.mem_singleton_iff.1 hz]
            exact inv_mul_cancel (h x)
          · exact (PathTransport.trivial_gauge_eq_iff h _).2 ⟨(h x)⁻¹, fun _ => rfl⟩ }
  rw [bundleIntegral_eq_finsum_of_rep ({x} : Set X) Set.univ F (fun ρ k _ _ _ => hF ρ k)
    (fun _ => ⟨PathTransport.trivial X G, Set.mem_univ _⟩) fun c => (Unique.eq_default _).trans
      (Unique.eq_default c).symm, finsum_unique]
  have hcard : Nat.card {k : X → G // (∀ z ∈ ({x} : Set X), k z = 1) ∧
      (PathTransport.trivial X G).gauge k = PathTransport.trivial X G} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩,
      ⟨⟨fun _ => 1, fun _ _ => rfl, PathTransport.trivial_gauge_const 1⟩⟩⟩
    obtain ⟨c, hc⟩ := (PathTransport.trivial_gauge_eq_self_iff a.1).1 a.2.2
    obtain ⟨c', hc'⟩ := (PathTransport.trivial_gauge_eq_self_iff b.1).1 b.2.2
    have h1 := a.2.1 x rfl
    have h2 := b.2.1 x rfl
    rw [hc] at h1
    rw [hc'] at h2
    rw [hc, hc', show c = 1 from h1, show c' = 1 from h2]
  rw [hcard, Nat.cast_one, div_one]

end FiniteGauge
