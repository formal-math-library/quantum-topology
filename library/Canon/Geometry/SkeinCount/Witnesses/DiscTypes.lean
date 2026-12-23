/-
Topological types of discs with nodes.
-/
import Canon.Geometry.SkeinCount.Witnesses.CylinderCount
import Canon.Lemmas.SkeinCount.Cylinder.Nodal
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Lemmas.SkeinCount.Path.Types

/-!
# The boundary circles of discs with nodes

The boundary of the disc is one boundary circle of the smoothed domain when no node lies on it.

## Main definition

* `SkeinsOnBranes.Cylinder.pinched`: the disc with an elliptic node.
-/

noncomputable section

open Set AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- If no node lies on the boundary of the disc, then this is one boundary circle of the smoothed
domain. -/
theorem card_quot_isBoundaryStep {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {γ : Fin 1 → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) (h : ∀ q ∈ (𝓡∂ 2).boundary u.carrier, ∀ r, s(q, r) ∉ u.nodes) :
    Nat.card (Quot u.IsBoundaryStep) = 1 := by
  have hγb : ∀ θ, γ 0 θ ∈ (𝓡∂ 2).boundary u.carrier := fun θ => ((hγ.1 0).2 θ).2.1
  have : Nonempty (Quot u.IsBoundaryStep) := ⟨Quot.mk _ ⟨γ 0 0, hγb 0⟩⟩
  have : Subsingleton (Quot u.IsBoundaryStep) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with | _ p
    induction y using Quot.ind with | _ q
    obtain ⟨⟨i, a⟩, ⟨-, ha⟩, -⟩ := hγ.2 p p.2
    obtain ⟨⟨j, b⟩, ⟨-, hb⟩, -⟩ := hγ.2 q q.2
    have hp : Function.Periodic (γ 0) 1 := fun θ => ((hγ.1 0).2 θ).1
    obtain ⟨c, hc, hbc⟩ := hp.exists_mem_Ioc one_pos b a
    rw [Subsingleton.elim i 0] at ha
    rw [Subsingleton.elim j 0] at hb
    exact Quot.sound (NodalMap.isBoundaryStep_of_loops hγ hc.1 (fun θ _ => h _ (hγb θ)) ha
      (Or.inr ⟨hbc.symm.trans hb, h _ (hγb c)⟩))
  exact Nat.card_unique

theorem exists_boundaryLoops : ∃ γ : Fin 1 → ℝ → Surface, IsBoundaryLoops γ := by
  obtain ⟨γ, h1, h2, -⟩ := Disc.isBoundaryBand.2
  exact ⟨γ, h1, h2⟩

theorem eulerCharacteristic_surface : eulerCharacteristic Surface = 1 :=
  (smoothedEuler_discAt (0, 0)).symm.trans (sub_zero _) |>.symm

theorem eq_of_sym2_eq {α : Type*} {p q m : α} (h : s(p, q) = s(m, m)) : p = m ∧ q = m := by
  rcases Sym2.eq_iff.1 h with h | h
  exacts [h, h]

/-- The disc with an elliptic node at its centre. -/
def pinched : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { discCurve with
    nodes := {s(Disc.middle, Disc.middle)}
    isNodeSet := fun p q h => by
      obtain ⟨rfl, rfl⟩ : p = Disc.middle ∧ q = Disc.middle :=
        eq_of_sym2_eq (Finset.mem_singleton.1 h)
      exact ⟨rfl, .rfl, fun _ => Disc.middle_mem_interior, fun q' h' =>
        (eq_of_sym2_eq (Finset.mem_singleton.1 h')).2⟩ }

end SkeinsOnBranes.Cylinder
