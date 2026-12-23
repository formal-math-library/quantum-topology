/-
A surgery of degree k is one on k disjoint Y-graphs whose proper subfamilies change nothing.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.OfSucc
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Split
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.StarFamily
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph

/-!
# Fission

In the interior piece of a surgery of degree `k` all edges between nodes are cut, with the gluing
unchanged outside a compact part of the piece.  This gives `k` disjoint Y-graphs in the same
piece: surgery along all of them gives the same cobordism, and surgery along fewer gives the
cobordism back.

Route: the split of a clasper at its edges, read over star charts, with the surgeries in the piece
pushed into the cobordism.

## Main results

* `FiniteTypeFoundations.Cobordism.IsYkSurgery.exists_fission`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- **Fission**: a surgery of degree `k` is surgery along `k` disjoint Y-graphs in an interior
piece, of which every proper subfamily gives the cobordism back. -/
theorem Cobordism.IsYkSurgery.exists_fission {k : ℕ} {M N : Cobordism g f}
    (h : M.IsYkSurgery k N) :
    ∃ (P : Cobordism.InteriorPiece M)
      (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (U : Fin k → Set P.space.carrier)
      (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
      (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      M.IsSurgeryAlong P
        (fun x : (Σ i : (Finset.univ : Finset (Fin k)), Fin (G i).numEdges × Bool) => κ x.1 x.2) N ∧
      ∀ p : Finset (Fin k), p ≠ Finset.univ →
        M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) M := by
  obtain ⟨P, G, hc, ha, hn, U, κ, hκ, hN⟩ := h
  obtain ⟨τ, Q, hl, hagree, hQc, hQa, hQn, hto⟩ := Cutting.exists_otherClasper hc ha hκ
  obtain rfl : k = Q.numNodes := hn.symm.trans hQn.symm
  have : Nonempty (Fin G.numEdges × Bool) := by
    obtain ⟨ends, -⟩ := hκ
    exact ⟨ends (.inr (.inr (⟨0, ha.numNodes_pos hc.nonempty⟩, 0)))⟩
  obtain ⟨W', _, _, _, _, o', σ, ψ, hg⟩ := Cutting.exists_open_gluing hl
  obtain ⟨ρ, σ₁, ψ₁, hρ, hg₁, hψ₁⟩ :=
    hto (o' := Manifold.Orientation.ofOther o') hg
  obtain ⟨R, η, hR, hd, ⟨σ₂, ψ₂, hg₂, hψ₂⟩, hself⟩ :=
    Cutting.exists_split_gluing hQc hQa hρ hg₁
  choose nl nd nn f hf using fun i => Clasper.exists_kindEquiv (R i).kind
  obtain ⟨θ, hS, hV, hmove⟩ := Cutting.exists_starFamily hR hd f hf
  refine ⟨P, fun i => Clasper.ModelBridge.backModel.clasper (R i) (f i) (hf i), _,
    fun i x => Canon.solidTorusCover (θ i x), hS, hV, ?_, fun T hT => ?_⟩
  · obtain ⟨σ₃, ψ₃, hg₃, hψ₃⟩ := hmove Finset.univ (hg₂.reindex (Equiv.sigmaCongrLeft
      (β := fun i => Fin (R i).numEdges × Bool)
      (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)))
    exact Cobordism.IsSurgeryAlong.of_eventuallyEq hg hg₃ (hψ₃.trans (hψ₂.trans hψ₁)) hagree
      (fun _ _ _ _ => rfl) hN
  · obtain ⟨σ₃, χ, hχ, hid⟩ := hself T hT
    obtain ⟨σ₄, χ', hχ', hid'⟩ := hmove T hχ
    exact Cobordism.IsSurgeryAlong.of_eventuallyEq (ι := PEmpty.{1}) (τ := fun i => i.elim)
      (Cutting.isFramedSurgeryGluing_id _ fun i => i.elim) hχ' (hid'.trans hid)
      (κ := fun i => i.elim) (fun i => i.elim) (fun _ _ _ _ => rfl)
      (isSurgeryRelBoundary_self_of_isEmpty _ _)

end FiniteTypeFoundations

end
