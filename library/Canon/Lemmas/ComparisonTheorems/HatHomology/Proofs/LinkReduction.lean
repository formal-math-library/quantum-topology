/-
Lemmas only: the hat homology of a link is the one of its grid diagrams as soon as this holds on the
diagrams of the knots that the link becomes.
-/
import Canon.Grid.Link
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GridCopies
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinExists
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# Reduction to diagrams of knots

The hat knot Floer homology of a link is read on a diagram of the knot that the link becomes in a
connected sum of copies of `S² × S¹`, and every link becomes such a knot.  So the groups of a grid
diagram are the homology of its link, the only one up to isomorphism, if they are the homology read
on the diagrams of every such knot.

## Main results

* `ComparisonTheorems.HatHomology.isLinkHatHomology_iff_of_isReadOn`: the reduction.
-/

open scoped Manifold ContDiff
open FurtherNotions.KnotFloer HeegaardFloer

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **It is enough to read the homology on diagrams of knots.**  If the homology read on the
diagrams of any knot that the link becomes in a connected sum is the combinatorial one, then the
bigraded groups that are the hat knot Floer homology of the link are those isomorphic to the groups
of its grid diagram. -/
theorem isLinkHatHomology_iff_of_isReadOn {m n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {G : Grid.Diagram n} (hG : G.Presents L) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (h : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1),
      IsKnotification o K (Manifold.sphereOrientation 3) L →
        ∀ H, IsLinkHatHomology.IsReadOn ℤ o K H ↔ ∀ e i : ℤ,
          Nonempty (H e i ≃ₗ[ℤ] hatGroup G S u (e, i))) (H : ℚ → ℤ → ModuleCat ℤ) :
    IsLinkHatHomology ℤ L H ↔ ∀ d i, Nonempty (H d i ≃ₗ[ℤ] KnotFloer.hatHomology G S u d i) := by
  have hl : ((Fintype.card G.Component : ℚ) - 1) / 2 = m / 2 := by
    rw [hG.card_eq]
    simp
  have h₀ : ∀ (d : ℚ) i, (∀ e : ℤ, d ≠ e + m / 2) →
      Subsingleton (KnotFloer.hatHomology G S u d i) := fun d i hd =>
    subsingleton_hatHomology G S u (fun e he => hd e (by rw [← he, hl])) i
  constructor
  · rintro ⟨⟨Y, i₁, i₂, i₃, i₄, o, K, hK, hR⟩, hH⟩ d i
    by_cases hd : ∃ e : ℤ, d = e + m / 2
    · obtain ⟨e, rfl⟩ := hd
      have f : Nonempty (H (e + m / 2) i ≃ₗ[ℤ]
        KnotFloer.hatHomology G S u (e + ((Fintype.card G.Component : ℚ) - 1) / 2) i) :=
          (h Y o K hK _).1 hR e i
      rwa [hl] at f
    · have := hH d i fun e he => hd ⟨e, he⟩
      have := h₀ d i fun e he => hd ⟨e, he⟩
      exact ⟨.ofSubsingleton _ _⟩
  · intro f
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Manifold.connectedSpace_sphere 3
    obtain ⟨Y, _, _, _, _, _, o, K, hK⟩ := exists_isKnotification (Manifold.sphereOrientation 3) L
    refine ⟨⟨Y, _, _, _, _, o, K, hK, (h Y o K hK _).2 fun e i => ?_⟩, fun d i hd => ?_⟩
    · change Nonempty (H (e + m / 2) i ≃ₗ[ℤ]
        KnotFloer.hatHomology G S u (e + ((Fintype.card G.Component : ℚ) - 1) / 2) i)
      rw [hl]
      exact f _ i
    · have := h₀ d i hd
      exact (f d i).some.toEquiv.subsingleton

end ComparisonTheorems.HatHomology

end
