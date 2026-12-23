/-
Round circles with disjoint projections die one after the other.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FurtherProofs.DiscPair.CircleDeath

/-!
# Deaths of round circles side by side

Horizontal round circles with disjoint projections have a diagram without crossings, and one of them
can die while the others stay.

## Main results

* `FarFloer.HaydenSundberg.exists_roundDeath`.
-/

noncomputable section

open Diagram Knot Real Set
open scoped Manifold ContDiff

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A link with an embedded projection has a frame without crossings. -/
theorem exists_frame_of_injective_projection {n : ℕ} (L : Link 𝓘(ℝ, E3) E3 n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    ∃ (Y : Σ P : PD, P.Orientation) (G : Frame Y) (e : Fin G.n ≃ Fin n), Y.1.numCrossings = 0 ∧
      ∀ i s, G.link i s = L (e i) s := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents (PlaneDiagram.ofLinkInjective L himm hinj)
  exact ⟨⟨P, o⟩, ⟨n, L, PlaneDiagram.ofLinkInjective L himm hinj,
      PlaneDiagram.isProjectionOf_ofLink _ _ _ _, comp, par, hm,
      (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩, Equiv.refl _,
    by rw [hm.numCrossings_eq, PlaneDiagram.crossingNumber_ofLinkInjective], fun _ _ => rfl⟩

/-- **The death of one of several round circles side by side**, with the frame of the others. -/
theorem exists_roundDeath {m : ℕ} {X : Σ P : PD, P.Orientation} (F : Frame X) (hn : F.n = m + 1)
    (c : Fin F.n → E3) (σ : Fin F.n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hc : ∀ i j, i ≠ j → 4 * ρ ≤ |c i 0 - c j 0|)
    (hlink : ∀ i s, F.link i s = roundCircle (c i) ρ (σ i) s) :
    ∃ (Y : Σ P : PD, P.Orientation) (G : Frame Y) (e : Fin G.n ↪ Fin F.n)
      (D : LinkCobordism F.link G.link) (s : MovieStep X Y)
      (φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (R : Link 𝓘(ℝ, E3) E3 m), G.n = m ∧
      Y.1.numCrossings = 0 ∧ (∀ i s, G.link i s = F.link (e i) s) ∧ s.kind = .death ∧
      IsDeathStep F G D s ∧ (∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2) ∧
      ∀ x t, (x, t) ∈ D.carrier ↔ (φ.symm x, t) ∈ deathCarrier R := by
  let emb : Fin m ↪ Fin F.n := (Fin.succEmb m).trans (finCongr hn).symm.toEmbedding
  obtain ⟨himm, hinj⟩ := roundCircle_projection hρ (fun j => hσ (emb j))
    fun i j h => hc _ _ fun h' => h (emb.injective h')
  have hL : ∀ j, F.link (emb j) = roundCircle (c (emb j)) ρ (σ (emb j)) := fun j =>
    funext (hlink _)
  obtain ⟨Y, G, e, hY, hG⟩ := exists_frame_of_injective_projection (F.link.sublink emb)
    (fun j t => by
      show vertProj (deriv (F.link (emb j)) t) ≠ 0
      rw [hL]
      exact himm j t)
    (fun i j s t h => hinj i j s t (by
      show vertProj (roundCircle _ _ _ s) = vertProj (roundCircle _ _ _ t)
      rw [← hlink, ← hlink]
      exact h))
  obtain ⟨k, R, D, s, -, hR, hD, hs, hstep⟩ := exists_circleDeath F G hn c σ hρ hσ hc hlink e hG
  exact ⟨Y, G, e.toEmbedding.trans emb, D, s, discPlacement (c k) hρ (hσ k), R,
    by simpa using Fintype.card_congr e, hY, hG, hs, hstep, hR, hD⟩

end FarFloer.HaydenSundberg

end
