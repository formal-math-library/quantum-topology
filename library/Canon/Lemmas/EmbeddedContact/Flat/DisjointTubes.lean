/-
Disjoint tubes about the short closed Reeb orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FiniteOrbits
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes

/-!
# Disjoint tubes about short closed orbits

A nondegenerate contact form has finitely many closed Reeb orbits of period less than `L`.  Narrow
contact tubes about them are disjoint.

## Main results

* `EmbeddedContact.Flat.exists_disjoint_tubes`: the tubes.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Disjoint tubes** about the closed orbits of period less than `L`, with any property that some
tube about each closed orbit has. -/
theorem exists_disjoint_tubes [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (L : ℝ) {P : ℝ → (ℝ × ℂ → M) → (ℝ × ℂ → ℝ) → Prop}
    (hP : ∀ γ T, IsReebOrbit α γ T →
      ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ (∀ t, Ψ (t, 0) = γ t) ∧ P T Ψ H) :
    ∃ (n : ℕ) (T : Fin n → ℝ) (r : ℝ) (Ψ : Fin n → ℝ × ℂ → M) (H : Fin n → ℝ × ℂ → ℝ), 0 < r ∧
      (∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L ∧
        IsContactTube α (T i) r (Ψ i) (H i) ∧ P (T i) (Ψ i) (H i)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < r}) (Ψ j '' {p | ‖p.2‖ < r})) ∧
      ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0) := by
  have := (finite_setOf_isReebOrbit hα hn L).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {C : Set M | ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C}
  choose γ T hγ hT hr using fun i : Fin n => (e.symm i).2
  choose ρ Ψ H h hΨ hB using fun i => hP (γ i) (T i) (hγ i)
  have hΨ' (i : Fin n) : (fun t => Ψ i (t, 0)) = γ i := funext (hΨ i)
  have hd {i j : Fin n} (hij : i ≠ j) : Disjoint (range (γ i)) (range (γ j)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    refine hij (e.symm.injective (Subtype.ext ?_))
    rw [← hr i, ← hr j]
    exact (range_eq_of_apply_eq hα hn.choose_spec.1 (hγ j).2.1 (hγ i).2.1 ht').symm
  have hc (i : Fin n) : IsCompact (range (γ i)) :=
    (hγ i).2.2.1.compact_of_continuous (hγ i).1.ne' (hγ i).2.1.1.continuous
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, i ≠ j →
      Disjoint (Ψ i '' {p | ‖p.2‖ < r}) (Ψ j '' {p | ‖p.2‖ < r}) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    obtain ⟨U, V, hU, hV, hUγ, hVγ, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij)
    filter_upwards [(h i).eventually_image_subset (hγ i).1 hU fun t => hUγ ⟨t, (hΨ i t).symm⟩,
      (h j).eventually_image_subset (hγ j).1 hV fun t => hVγ ⟨t, (hΨ j t).symm⟩] with r h2 h3 _
    exact hUV.mono h2 h3
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ≤ ρ i :=
    eventually_all.2 fun i => eventually_of_mem (Ioc_mem_nhdsGT (h i).radius_pos) fun r hr => hr.2
  obtain ⟨r, ⟨h3, h4⟩, h0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨n, T, r, Ψ, H, h0, fun i => ⟨hΨ' i ▸ hγ i, hT i, (h i).mono h0 (h4 i), hB i⟩,
    fun i j => h3 i j, fun γ' T' hγ' hT' => ⟨e ⟨_, γ', T', hγ', hT', rfl⟩, ?_⟩⟩
  rw [hΨ', hr, e.symm_apply_apply]

end EmbeddedContact.Flat
