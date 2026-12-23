/-
The bound on the torsion order from a knot cobordism.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.CobordismEnds
import Canon.KnotFloer.TorsionCobordism.Proofs.CobordismState
import Canon.KnotFloer.TorsionCobordism.Proofs.Finite
import Canon.KnotFloer.TorsionCobordism.Statements
import Canon.Lemmas.Grid.Torsion.LevelMovieTop
import Canon.Lemmas.Knot.SphereCobordismMovie

/-!
# The torsion order under knot cobordisms

* `KnotFloer.torsionOrder_le_max_maxima_add_two_mul_genus_proved`: proof of
  `KnotFloer.torsionOrder_le_max_maxima_add_two_mul_genus`.
-/

open scoped Manifold
open Finset MonomialGenerators

namespace KnotFloer

/-- The powers that kill torsion at presentations of the two ends of a connected movie of a
surface of genus `g`. -/
private theorem exists_forall_pow_collapsedVar_eq_zero (M : Diagram.PlaneMovie) {g : ℕ}
    (heuler : M.euler = -2 * (g : ℤ)) (hM : M.IsConnected)
    {D₀ D₁ : Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k₀ k₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD₀ : D₀.IsDiagramOf k₀) (hD₁ : D₁.IsDiagramOf k₁) {n n' : ℕ} (G : Grid.Diagram n)
    (G' : Grid.Diagram n') (c : Fin n) (c' : Fin n')
    (hG : G.PresentsAt ![c] k₀.toSphere) (hG' : G'.PresentsAt ![c'] k₁.toSphere) :
    ∃ a : ℕ, a ≤ Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ∧ ∀ N : ℕ,
      (∀ y, (∃ T, (G'.collapsedVar ![c'] ^ T) y = 0) → (G'.collapsedVar ![c'] ^ N) y = 0) →
      ∀ x, (∃ T, (G.collapsedVar ![c] ^ T) x = 0) →
        (G.collapsedVar ![c] ^ (max N a + 2 * g)) x = 0 := by
  obtain ⟨f, hf⟩ := G.exists_oneXOp_isInduced ![c] (D := univ) fun _ => by simp
  obtain ⟨d, k, hd, hk, htop⟩ :=
    exists_levelMovieState_of_cobordismMovie M hM h0 hN hD₀ hD₁ hG hf
  obtain ⟨e', -⟩ := hG'.exists_labelling
  obtain ⟨cl, hs⟩ := htop n' G' ![c'] hG' e'
  refine ⟨d, hd, fun N hN' x hx => ?_⟩
  rw [show max N d + 2 * g = max N d - d + k by omega]
  exact hs.pow_collapsedVar_eq_zero hf e' hN' hx

/-- Proof of `KnotFloer.torsionOrder_le_max_maxima_add_two_mul_genus`.

Route: Juhász, Miller and Zemke go up and down the cobordism and show that the composite map, times
`v` to the number of deaths, is `v` to the saddles less the births.  Here this relation is the last
clause of `Grid.MovieState`, and `KnotFloer.exists_levelMovieState_of_cobordismMovie` brings it to
the top of the movie.  A power that kills the torsion of the second knot kills its image; this gives
the bound by `Grid.Diagram.LevelMovieState.pow_collapsedVar_eq_zero` and
`KnotFloer.torsionOrder_le_max_add_of_forall`.  The torsion order is finite by
`KnotFloer.torsionOrder_ne_top`.  Departures: the cobordism maps of link Floer homology are not
used, and with them their composition law, the factor `v` for a tube and the invariance under tubing
in spheres.  The relation is carried on collapsed grid homology through a movie of plane diagrams,
`Knot.SphereCobordism.exists_planeMovie`; the movie is not rearranged, as a birth, a death or a
saddle keeps the state in any order. -/
theorem torsionOrder_le_max_maxima_add_two_mul_genus_proved :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      torsionOrder K ≠ ⊤) ∧
    ∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (C : Knot.SphereCobordism K K') (g : ℕ), C.HasGenus g → C.IsMorse →
      torsionOrder K ≤ max C.maxima.encard (torsionOrder K') + 2 * (g : ℕ∞) := by
  refine ⟨torsionOrder_ne_top, fun K K' C g hg hC => ?_⟩
  obtain ⟨k, k', M, D₀, D₁, hk, hk', h0, h1, hD₀, hD₁, heuler, hconst, hmax⟩ :=
    C.exists_planeMovie hg hC
  have h := torsionOrder_le_max_add_of_forall (d := C.maxima.encard) (b := 2 * g) hk hk'
    fun G G' c c' hG hG' => ?_
  · exact_mod_cast h
  · obtain ⟨a, ha, hkill⟩ := exists_forall_pow_collapsedVar_eq_zero M heuler
      ⟨⟨0, by simp [h0]⟩, hconst⟩ h0 h1 hD₀ hD₁ G G' c c' hG hG'
    exact ⟨a, le_trans (by exact_mod_cast ha) hmax, hkill⟩

end KnotFloer
