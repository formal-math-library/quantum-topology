/-
The complex of moves and named relations is simply connected.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FiveHoles
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FourHoledComplex
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PlanarMirror
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PuncturedModel
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusComplex
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPentagons
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPotential
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# Moves and relations

The standard markings of a surface up to isotopy, with the twist, braiding, fusion and S-moves as
edges, are connected and simply connected once two-cells are attached along the named relations:
the squares of moves in disjoint pieces and the words of `AdditionalLemmas.Lego.IsRelator`.

## Main results

* `AdditionalLemmas.Lego.isSimplyConnectedType_one_two`: tori with two holes.
* `AdditionalLemmas.Lego.isSimplyConnectedWith_relatorCells`: all surfaces.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
open BordismPresentation.CurveComplex

noncomputable section

namespace AdditionalLemmas.Lego

/-- **Tori with two holes** have simply connected complexes of moves. -/
theorem isSimplyConnectedType_one_two : IsSimplyConnectedType 1 2 := fun X hS => by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_homeomorph_puncturedTorus X hS
  have := hS.compactSpace
  have : CompactSpace (standard 1) := compactSpace_standard 1
  have := isConnected_iff_connectedSpace.1 (isConnected_interior X hS)
  have : ConnectedSpace (puncturedTorus P) := e.symm.surjective.connectedSpace e.symm.continuous
  refine isSimplyConnectedWith_of_potentials hS (by norm_num) fun Γ _ θ hθ => ?_
  obtain ⟨L, G, hG⟩ := hθ.exists_essentialLabel isSimplyConnectedType_zero_four hS (by norm_num) e
  exact hG.exists_potential_of_isPentagonal hθ isSimplyConnectedType_zero_four hS hP
    (hG.isPentagonal hθ isSimplyConnectedType_zero_four hS)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ}

/-- **The named relations suffice.**  For a compact connected oriented surface of genus `g` with `n`
boundary circles and `2g - 2 + n > 0`, the complex of the standard markings up to isotopy, with the
twist, braiding, fusion and S-moves as edges and the named relations as two-cells, is connected and
simply connected. -/
theorem isSimplyConnectedWith_relatorCells (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X) := by
  have hm : SimpleMoves := ⟨isSimplyConnectedType_zero_three, isSimplyConnectedType_zero_four,
    isSimplyConnectedType_torus⟩
  refine isSimplyConnectedWith_of_small (fun {h b} hhb => ?_) hS hgn
  obtain ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ := hhb
  · obtain rfl | rfl | rfl : b = 3 ∨ b = 4 ∨ b = 5 := by omega
    exacts [hm.1, hm.2.1, isSimplyConnectedType_five hm]
  · obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
    exacts [hm.2.2, isSimplyConnectedType_one_two]

end AdditionalLemmas.Lego
