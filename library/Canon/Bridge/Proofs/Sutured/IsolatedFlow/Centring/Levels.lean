/-
The levels of the diagram of a completed flow count fibres.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.LevelMap
import Canon.Lemmas.KnotFloer.GenusDetection.SlabLevels

/-!
# Levels as numbers of fibres

Under the hypotheses on a map to the circle of the complement of the knot, minus the number of
points of a generator over connecting orbits of one kind gives the levels of the second basepoint,
and a state that avoids these orbits has none.

## Main results

* `Canon.Sutured.FilledFlow.Reading.isLevel_neg_fibreCount`: the levels.
* `Canon.Sutured.FilledFlow.Reading.notMem_fibres_of_disjoint`: a state that avoids the fibres.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer
open scoped Manifold ContDiff Real

namespace Canon.Sutured.FilledFlow.Reading

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
  {σ τ : D.Generator → Fin D.d → Circle} {ρ : D.Generator → Equiv.Perm (Fin D.d)}
  (P : Fin F.size → Fin F.size → Prop)
include R

open Classical in
/-- **The levels count fibres**: minus the number of points of a generator over connecting orbits
of the kind `P`. -/
theorem isLevel_neg_fibreCount (hh : Continuous h) {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.Orientation.ofOther M.orientation)) {r : ℝ} (hr : 0 < r)
    (Φ : C(↥(range (K.toCircle 0))ᶜ, Circle)) {g : ℝ → ℝ} (hg : Continuous g)
    (hg₂ : ∀ a, g (a + 2 * π) = g a - 2 * π)
    (hΦ : ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → ∀ (hm : T 0 (t, w) ∈ (range (K.toCircle 0))ᶜ) (a : ℝ),
      w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (g a))
    (hlow : ∀ i x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ unstableIn h F.field (F.low i) → (Φ ⟨x, hx⟩ : ℂ) ≠ -Complex.I)
    (hhigh : ∀ j x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ stableIn h F.field (F.high j) → (Φ ⟨x, hx⟩ : ℂ) ≠ Complex.I)
    (hP : ∀ i j x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ F.connection i j → ((Φ ⟨x, hx⟩ : ℂ).re < 0 ↔ P i j))
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x) :
    D.IsLevel (Set.finite_range z).toFinset fun x =>
      -((Finset.univ.filter fun j => D.lower j (σ x j) ∈ {p | ∃ a b, P (R.lowIndex a)
        (R.highIndex b) ∧ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)}).card : ℤ) := by
  set m : Fin D.k := ⟨0, by simp [R.k_eq]⟩
  obtain ⟨U, u, hU, hδ, hl, hu, hQ, -⟩ :=
    R.exists_levelMap hh hT hr Φ hg hg₂ hΦ hlow hhigh P hP m
  have hQ' : ∀ a b α β (hb : D.upper b β ∈ U), D.lower a α = D.upper b β →
      ((u ⟨D.upper b β, hb⟩ : ℂ).re < 0 ↔ D.upper b β ∈ {p | ∃ a b, P (R.lowIndex a)
        (R.highIndex b) ∧ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)}) := by
    refine fun a b α β hb e =>
      (hQ a b α β hb e).trans ⟨fun hab => ⟨a, b, hab, ⟨α, e⟩, ⟨β, rfl⟩⟩, ?_⟩
    rintro ⟨a', b', hab, ha', hb'⟩
    obtain rfl : a' = a := by
      by_contra hne
      exact disjoint_left.1 (D.lower_disjoint hne) ha' ⟨α, e⟩
    obtain rfl : b' = b := by
      by_contra hne
      exact disjoint_left.1 (D.upper_disjoint hne) hb' ⟨β, rfl⟩
    exact hab
  convert D.isLevel_neg_slabCount R.k_eq z hσ hρ m (R.w_ne_z m).2 (R.w_ne_z m).1 hU u hδ hl hu
    _ hQ'

/-- A generator over a state that avoids the orbits of the kind `P` has no point over one. -/
theorem notMem_fibres_of_disjoint (hh : Continuous h) {X : Set M.carrier}
    (hX : ∀ i j, P i j → Disjoint X (F.connection i j))
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d)) {x₀ : D.Generator}
    (hx₀ : ∀ p, p ∈ SymmetricProductSpace.points x₀.1 → G.middle.collar (R.foot p, 0) ∈ X)
    (j : Fin D.d) :
    D.lower j (σ x₀ j) ∉ {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
      p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)} := by
  rintro ⟨a, b, hab, ha, hb⟩
  refine disjoint_left.1 (hX _ _ hab) (hx₀ _ ?_) ((G.mem_connection_iff hh).2
    ⟨(R.back_mem_lower_iff (mem_range_self _) a).1 (by rwa [R.back_collar]),
      (R.back_mem_upper_iff (mem_range_self _) b).1 (by rwa [R.back_collar])⟩)
  rw [← hσ x₀, SymmetricProductSpace.mem_points_mk]
  exact ⟨j, rfl⟩

end Canon.Sutured.FilledFlow.Reading

end
