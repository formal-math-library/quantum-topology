/-
The image of a core loop between matched levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre

/-!
# The image of a core loop

For matched levels with more than one torus a loop of the frontier in the class of the fibre goes
to a loop in the class of the fibre: the matching gives one such pair of loops in each torus, and
the torus is injective.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_core_image`

This file contains auxiliary lemmas only.
-/

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A loop in the range of an embedding is the image of a loop. -/
theorem exists_loop_of_embedding {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : IsEmbedding f) {a : A} (l : Path (f a) (f a))
    (hl : ∀ s, l s ∈ range f) : ∃ p : Path a a, p.map f.continuous = l := by
  let q : C(I, A) := ⟨fun s => hf.toHomeomorph.symm ⟨l s, hl s⟩,
    hf.toHomeomorph.symm.continuous.comp (l.continuous.subtype_mk hl)⟩
  have hq : ∀ s, f (q s) = l s := fun s =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨l s, hl s⟩)
  refine ⟨⟨q, hf.injective ((hq 0).trans l.source), hf.injective ((hq 1).trans l.target)⟩, ?_⟩
  exact Path.ext (funext hq)

namespace IsSeifertMatched

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A core loop goes to a core loop.** -/
theorem exists_core_image (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
    (hm : IsSeifertMatched X h X' h' g) (hne : ¬ IsConnected (frontier X))
    (ρ : Circle → EuclideanSpace ℝ (Fin 3)) (hmem : ∀ z, ρ z ∈ frontier X)
    (x : X) (hx : (x : EuclideanSpace ℝ (Fin 3)) = ρ 1)
    (hcore : ∃ l : Path x x, (∀ s : I, (l s : EuclideanSpace ℝ (Fin 3)) =
      ρ (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧ fromPath (qmk l) = h x)
    (x' : X') (hx' : (x' : EuclideanSpace ℝ (Fin 3)) = g (ρ 1)) :
    ∃ l' : Path x' x', (∀ s : I, (l' s : EuclideanSpace ℝ (Fin 3)) =
      g (ρ (Circle.exp (2 * Real.pi * (s : ℝ))))) ∧ fromPath (qmk l') = h' x' := by
  obtain ⟨l, hl, hlh⟩ := hcore
  have hxF : (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := hx ▸ hmem 1
  obtain ⟨l₀, l₀', hl₀, hlh₀, hlh₀'⟩ := hm.fibre x x' hxF (hx' ▸ hx ▸ rfl)
  obtain ⟨ψ, hψ, rfl⟩ := hX.exists_frontierChart hxF
  obtain ⟨ψ', hψ', hψψ'⟩ := hψ.exists_image hX hX'.polyhedron.isCompact.isClosed hm.continuousOn
    hm.bijOn
  have hrange : ∀ y : Path (ψ (1, 1)) (ψ (1, 1)),
      (∀ s, (y s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X) → ∀ s, y s ∈ range ψ := fun y hy s => by
    obtain ⟨z, hz, hze⟩ := hψ.range_eq.superset
      ((isPreconnected_range (continuous_subtype_val.comp y.continuous)).subset_connectedComponentIn
        ⟨0, congrArg Subtype.val y.source⟩ (range_subset_iff.2 hy) ⟨s, rfl⟩)
    exact Subtype.ext hze ▸ hz
  obtain ⟨p, hp⟩ := exists_loop_of_embedding hψ.isEmbedding l
    (hrange l fun s => hl s ▸ hmem _)
  obtain ⟨p₀, hp₀⟩ := exists_loop_of_embedding hψ.isEmbedding l₀
    (hrange l₀ fun s => (hl₀ s).1)
  obtain ⟨x₀, hx₀⟩ := hX.isConnected.nonempty
  obtain ⟨hT, -⟩ := hX.exists_borderedGroup_tori hne ⟨x₀, hx₀⟩
  have hpp : (qmk p : Path.Homotopic.Quotient _ _) = qmk p₀ :=
    hX.injective_map_torus hT hψ.isEmbedding hψ.range_eq (show fromPath (qmk (p.map ψ.continuous)) =
      fromPath (qmk (p₀.map ψ.continuous)) by rw [hp, hp₀, hlh, hlh₀])
  obtain rfl : ψ' (1, 1) = x' := Subtype.ext ((hψψ' (1, 1)).2.trans (hx ▸ hx'.symm))
  refine ⟨p.map ψ'.continuous, fun s => ?_, ?_⟩
  · rw [← hl s, ← hp]
    exact (hψψ' (p s)).2
  rw [← hlh₀']
  have hl₀' : p₀.map ψ'.continuous = l₀' := Path.ext (funext fun s => Subtype.ext (by
    rw [(hl₀ s).2, ← hp₀]
    exact (hψψ' (p₀ s)).2))
  rw [← hl₀']
  exact congrArg (fun q => FundamentalGroup.map ψ' (1, 1) (fromPath q)) hpp

end IsSeifertMatched

end LowDimensionalTopology.Tower
