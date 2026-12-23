/-
Pair values of the empty link at odd levels.
-/
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueUniv
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Pair values of the empty link

Isotopic links have equally many components, so at odd levels a value of the empty link in a
closed oriented manifold is a value of the invariant of the manifold.

## Main results

* `Canon.ClosedOrientedManifold.IsPairValue.isSO3RTInvariant`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Isotopic links have equally many components. -/
theorem FramedLink.IsIsotopic.numComponents_eq_of_manifold {M : ClosedOrientedManifold 3}
    {L L' : FramedLink (𝓡 3) M.carrier} (h : L.IsIsotopic L') :
    L.numComponents = L'.numComponents := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ hxy =>
    obtain ⟨e, -⟩ := hxy
    simpa using Fintype.card_congr e

/-- At odd levels a value of the empty link is a value `⟨·⟩'_r` of the manifold. -/
theorem ClosedOrientedManifold.IsPairValue.isSO3RTInvariant {M : ClosedOrientedManifold 3} {p : ℕ}
    {a : ℂˣ} {v : ℂ} (hodd : Odd p)
    (h : M.IsPairValue p a (FramedLink.emptyLink (𝓡 3) M.carrier) v) :
    M.IsSO3RTInvariant p a v := by
  obtain ⟨⟨hp, ha⟩, D, S, hD, rfl⟩ := h
  have hS : S = Finset.univ := by
    obtain ⟨F, hF, strand, e, -, -, τ, ψ, σ, -, -, L', hiso, ι, -⟩ := hD
    refine Finset.eq_univ_of_forall fun i => by_contra fun hi => ?_
    exact ((ι.symm ⟨i, hi⟩).cast hiso.numComponents_eq_of_manifold.symm).elim0
  subst hS
  obtain ⟨F, hF, hsur⟩ := hD.exists_isSurgeryPresentation
  exact ⟨⟨hp, hodd, ha⟩, F.blackboard hF.1.immersed, ⟨M, hsur, .refl _⟩, D,
    ⟨F, hF, SpatialFramedLink.isIsotopic_refl _⟩, D.pairValue_univ_of_odd hodd a⟩

end Canon

end
