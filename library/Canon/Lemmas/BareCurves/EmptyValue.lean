/-
The value of the empty curve.
-/
import Canon.Lemmas.BareCurves.HitParts
import Canon.Lemmas.BareCurves.ReducedValue

/-!
# The value of the empty curve

The empty curve has no hits with the chains, and its boundary is the empty link.

## Main result

* `BareCurves.ChainSystem.value_of_isEmpty`
-/

open AlgebraicTopology Manifold Set SkeinCount Topology
open Homfly (ClosedLink)
open scoped ContDiff

namespace BareCurves

/-- **The value of the empty curve** is that of the empty link. -/
theorem ChainSystem.value_of_isEmpty {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type}
    [Fintype ι] {part : EuclideanSpace ℝ (Fin 3) → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : Rˣ}
    {b : BareMap (∅ : Set X) → R} {Φ : ClosedLink F → V}
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)
    (hΦ : IsSkeinValue part a (z : R) Φ) (t : ℝ) {u : BareMap (range i)} (hu : IsEmpty u.carrier) :
    C.value a z b Φ (t, u) = Φ (ClosedLink.empty F) := by
  have h1 (k) : C.hits k (t, 0) u univ = 0 := by
    rw [hits, univ_eq_empty_iff.2 hu, hitNumber]
    split_ifs with h
    exacts [hasHits_empty_iff.1 h.choose_spec, rfl]
  have h2 := C.value_eq (b := b) hpart hi hΦ (t := t) (u := u)
    ⟨fun p => hu.elim p, fun p => hu.elim p, fun p => hu.elim p, fun p => hu.elim p⟩
    ⟨fun p => hu.elim p, fun p => hu.elim p⟩ (fun p => hu.elim p) (w := fun _ => 0)
    (fun m ⟨p, _⟩ => hu.elim p) (D := ClosedLink.empty F)
    ⟨finZeroElim, finZeroElim, finZeroElim, fun p => hu.elim p, finZeroElim⟩
  simpa [h1, eulerCharacteristic_of_isEmpty] using h2

end BareCurves
