/-
Equivalence of unoriented bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.CollarModel
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Bridge.Proofs.Bordism.Gluing

/-!
# Equivalence of bordisms in the two parts of the library

This library asks a diffeomorphism of bordisms to respect the collars on a strip `{t < ε}`, the
other part of the library to respect them near every point of the ends.  The ends being compact, the two
conditions agree.

## Main results

* `Unoriented.BordismB.isEquivalent_toOther_iff`: two bordisms are equivalent in one library
  exactly when they are equivalent in the other.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- A property which holds on a strip along an end holds near every point of the end. -/
theorem eventually_of_strip {X : Type} [TopologicalSpace X]
    {P : EuclideanHalfSpace 1 × X → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : EuclideanHalfSpace 1 × X, p.1.1 0 < ε → P p) (x : X) :
    ∀ᶠ p : X × EuclideanHalfSpace 1 in 𝓝 (x, 0), P p.swap :=
  ((Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < ε from hε)).mono fun p hp => h p.swap
        hp

/-- A property which holds near every point of a compact end holds on a strip along it. -/
theorem exists_strip_of_eventually {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] {P : X × EuclideanHalfSpace 1 → Prop}
    (h : ∀ x : X, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), P p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X, p.1.1 0 < ε → P p.swap := by
  obtain ⟨δ, hδ, hδ'⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (N := X) (O := Prod.swap ⁻¹' interior {p | P p}) (isOpen_interior.preimage continuous_swap)
    fun x => by
      rw [mem_preimage, Prod.swap_prod_mk, _root_.BordismB.halfLineMk_zero]
      exact mem_interior_iff_mem_nhds.2 (h x)
  exact ⟨δ, hδ, fun p hp => (interior_subset (hδ' p hp) :)⟩

variable {M N : ClosedManifold m} {W W' : BordismB M N}

/-- Equivalent bordisms are equivalent in the other part of the library. -/
theorem Equiv.isEquivalent_toOther (h : W.Equiv W') : W.toOther.IsEquivalent W'.toOther := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  refine ⟨(W.toOtherDiffeomorph.symm.trans ψ).trans W'.toOtherDiffeomorph,
    fun x => ?_, fun y => ?_⟩
  · exact (eventually_of_strip hε hin x).mono fun p hp => congrArg W'.toOtherPoint hp
  · exact (eventually_of_strip hδ hout y).mono fun p hp => congrArg W'.toOtherPoint hp

/-- Bordisms which are equivalent in the other part of the library are equivalent. -/
theorem equiv_of_isEquivalent_toOther (h : W.toOther.IsEquivalent W'.toOther) : W.Equiv W' := by
  obtain ⟨φ, hin, hout⟩ := h
  refine ⟨(W.toOtherDiffeomorph.trans φ).trans W'.toOtherDiffeomorph.symm, ?_, ?_⟩
  · obtain ⟨ε, hε, he⟩ := exists_strip_of_eventually (m := m) hin
    exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩
  · obtain ⟨ε, hε, he⟩ := exists_strip_of_eventually (m := m) hout
    exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩

/-- Two bordisms are equivalent exactly when they are equivalent in the other part of the library. -/
theorem isEquivalent_toOther_iff : W.toOther.IsEquivalent W'.toOther ↔ W.Equiv W' :=
  ⟨equiv_of_isEquivalent_toOther, Equiv.isEquivalent_toOther⟩

end BordismB

end

end Unoriented
