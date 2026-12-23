/-
The grid invariant τ of torus knots is half of Rasmussen's invariant.
-/
import Canon.KnotFloer.Tau.Proofs.TorusBound
import Canon.KnotFloer.Tau.Proofs.TorusGridPresents
import Canon.KnotFloer.Tau.Proofs.TorusKnotCases
import Canon.Lemmas.Grid.TauFunction

/-!
# The invariant `τ` of torus knots

For `p, q ≥ 2` and `g = (p - 1) (q - 1) / 2` a grid of `T(p, q)` has no class below the level `g`
and, by the genus bound, one in the level `g`; dually for `T(p, -q)`.  So `τ` is half of
Rasmussen's invariant on every torus knot.

## Main results

* `Grid.rasmussenInvariant_torusKnot_eq_two_mul`: `s = 2τ` on torus knots.
-/

open scoped Manifold

namespace Grid

variable {τ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ}

/-- `τ` of `T(p, q)` and of `T(p, -q)`, for `p, q ≥ 2`. -/
theorem tauFunction_torusKnot (hτ : ∀ K, ∀ (n : ℕ) (G : Diagram n), G.Presents K → G.IsHatTau (τ K))
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Int.gcd (p : ℤ) q = 1) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) :
    τ (Knot.torusKnot p q h) = g ∧
      ∀ h' : Int.gcd (p : ℤ) (-q) = 1, τ (Knot.torusKnot p (-q) h') = -g := by
  refine ⟨?_, fun h' => ?_⟩
  · obtain ⟨n, G, hG, hlow⟩ := exists_le_hasHatCycle_torusKnot hp hq h hg
    obtain ⟨m, rfl⟩ := hG.exists_add_two
    have ht := (G.isHatTau_iff_hasHatCycle _).1 (hτ _ _ G hG)
    refine le_antisymm ?_ (hlow 0 _ ht.1)
    by_contra hlt
    exact ht.2 ((Diagram.hasHatCycle_torusKnot_bounds (by omega) hq true h h hG hg 0).1.mono
      (by omega))
  · obtain ⟨n, G, hG, hcl⟩ := exists_hasHatCycle_torusKnot_neg hp hq h' hg
    obtain ⟨m, rfl⟩ := hG.exists_add_two
    have ht := (G.isHatTau_iff_hasHatCycle _).1 (hτ _ _ G hG)
    refine le_antisymm ?_
      ((Diagram.hasHatCycle_torusKnot_bounds (by omega) hq false h h' hG hg 0).2 _ ht.1)
    by_contra hlt
    exact ht.2 ((hcl 0).mono (by omega))

/-- **Rasmussen's invariant is twice `τ` on every torus knot.** -/
theorem rasmussenInvariant_torusKnot_eq_two_mul
    (hτ : ∀ K, ∀ (n : ℕ) (G : Diagram n), G.Presents K → G.IsHatTau (τ K)) (p q : ℤ)
    (h : Int.gcd p q = 1) :
    Knot.rasmussenInvariant (Knot.torusKnot p q h) = 2 * τ (Knot.torusKnot p q h) := by
  refine Knot.torusKnot_induction (P := fun K => Knot.rasmussenInvariant K = 2 * τ K)
    (fun K K' hi hK => ?_) ?_ (fun p q hp hq h => ?_) (fun p q hp hq h => ?_) p q h
  · obtain ⟨n, G, -, hG⟩ := Diagram.exists_presents_of_smooth le_rfl K
    obtain ⟨start, hs⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
    have h' := hτ _ _ G (hs.of_isotopic hi).presents
    obtain ⟨m, rfl⟩ := hG.exists_add_two
    obtain ⟨_, h₁⟩ := hτ _ _ G hG
    obtain ⟨_, h₂⟩ := h'
    rw [← hi.concordant.rasmussenInvariant_eq, hK, h₁.unique h₂]
  · have hU : Diagram.unknotTwo.Presents Knot.unknot.toSphere :=
      ((Diagram.presentsAt_toSphere Diagram.unknotTwo_bijective
        (Diagram.isGridCurve_gridLink _ _ Diagram.unknotTwo_injective)).of_isotopic
        Diagram.isotopic_gridLink_unknotTwo.toSphere).presents
    have ht := (Diagram.unknotTwo.isHatTau_iff_hasHatCycle _).1 (hτ _ _ _ hU)
    rw [Diagram.hasHatCycle_unknotTwo_iff, Diagram.hasHatCycle_unknotTwo_iff] at ht
    rw [Knot.rasmussenInvariant_toSphere_unknot]
    omega
  · obtain ⟨g, hg⟩ : Even (((p : ℤ) - 1) * ((q : ℤ) - 1)) := by
      rw [← Knot.rasmussenInvariant_torusKnot_natCast (by omega) hq h]
      exact Knot.rasmussenInvariant_even _
    rw [Knot.rasmussenInvariant_torusKnot_natCast (by omega) hq h,
      (tauFunction_torusKnot hτ hp hq h (g := g) (by omega)).1]
    omega
  · have h₁ : Int.gcd (p : ℤ) q = 1 := by simpa using h
    obtain ⟨g, hg⟩ : Even (((p : ℤ) - 1) * ((q : ℤ) - 1)) := by
      rw [← Knot.rasmussenInvariant_torusKnot_natCast (by omega) hq h₁]
      exact Knot.rasmussenInvariant_even _
    rw [Knot.rasmussenInvariant_torusKnot_neg (by omega) hq h,
      (tauFunction_torusKnot hτ hp hq h₁ (g := g) (by omega)).2 h]
    omega

end Grid
