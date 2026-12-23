/-
Two fingers of a circle into given open sets, in general position to other circles.
-/
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff

/-!
# Two fingers of a circle

Let a circle on a surface miss finitely many others, and let two of its points lie in disjoint
connected open sets.  An isotopy that fixes the points outside these sets carries the two points to
any places of the sets off the other circles, and then the circle crosses the others transversally.

## Main results

* `ComparisonTheorems.HatHomology.map_mem_of_mem`: such an isotopy keeps each of the two sets.
* `ComparisonTheorems.HatHomology.exists_two_fingers`: the two fingers.
-/

open Set Function Topology
open scoped Manifold ContDiff ComplexConjugate
open FloerAnalysis.Isotopy

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- An isotopy that fixes the points outside two disjoint open sets keeps each of them. -/
theorem map_mem_of_mem {V W : Set S} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) (V ∪ W)ᶜ) {x : S} (hx : x ∈ V) (t : ℝ) : A.map t x ∈ V := by
  have hc : Continuous fun s : ℝ => A.map s x :=
    A.contMDiff_map.continuous.comp (continuous_id.prodMk continuous_const)
  have hmem : ∀ s : ℝ, A.map s x ∈ V ∪ W := fun s => by
    by_contra h
    have he : A.map s x = x := (A.map s).injective (A.map_eq_self s _ h)
    exact h (he.symm ▸ Or.inl hx)
  exact (isPreconnected_range hc).subset_left_of_subset_union hV hW hVW
    (range_subset_iff.2 hmem) ⟨x, ⟨0, A.map_zero x⟩, hx⟩ (mem_range_self t)

/-- A point of a connected open set is carried to any other one by an isotopy that fixes the points
outside. -/
theorem exists_ambientIsotopy_of_mem {W : Set S} (hW : IsOpen W) (hWc : IsPreconnected W) {x y : S}
    (hx : x ∈ W) (hy : y ∈ W) : ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Wᶜ, A.map 1 x = y := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hj := (hW.isConnected_iff_isPathConnected.1 ⟨⟨x, hx⟩, hWc⟩).joinedIn x hx y hy
  obtain ⟨Δ⟩ := exists_drag (I := 𝓘(ℝ, ℂ)) hW hj.somePath hj.somePath_mem
  exact ⟨⟨Δ.map, Δ.contMDiff_map, Δ.contMDiff_symm, Δ.map_zero, fun t z hz =>
    Δ.map_of_notMem t z hz⟩, Δ.map_one⟩

/-- **Two fingers** of a circle that misses finitely many others, in general position to them. -/
theorem exists_two_fingers [SigmaCompactSpace S] {m : ℕ} {A : Fin m → Circle → S} {b : Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hAb : ∀ i, Disjoint (range (A i)) (range b)) {V W : Set S} (hV : IsOpen V) (hW : IsOpen W)
    (hVc : IsPreconnected V) (hWc : IsPreconnected W) (hVW : Disjoint V W) {x y g h : S}
    (hx : x ∈ V) (hy : y ∈ W) (hg : g ∈ V) (hh : h ∈ W)
    (hgA : ∀ i, g ∉ range (A i)) (hhA : ∀ i, h ∉ range (A i)) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (V ∪ W)ᶜ, Φ.map 1 x = g ∧ Φ.map 1 y = h ∧ ∀ i s t,
      A i s = (Φ.map 1 ∘ b) t → (conj (HeegaardFloer.velocity (A i) s) *
        HeegaardFloer.velocity (Φ.map 1 ∘ b) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨B, hB⟩ := exists_ambientIsotopy_of_mem hV hVc hx hg
  obtain ⟨C, hC⟩ := exists_ambientIsotopy_of_mem hW hWc hy hh
  obtain ⟨E, hE⟩ := (B.restrict (P := (V ∪ W)ᶜ)
    (compl_subset_compl.2 subset_union_left)).exists_trans subset_rfl
      (C.restrict (compl_subset_compl.2 subset_union_right))
  have hEx : E.map 1 x = g := by
    rw [(hE x).1]
    exact (congrArg (C.map 1) hB).trans (C.map_eq_self 1 g (disjoint_left.1 hVW hg))
  have hEy : E.map 1 y = h := by
    rw [(hE y).1]
    exact (congrArg (C.map 1) (B.map_eq_self 1 y (disjoint_right.1 hVW hy))).trans hC
  obtain ⟨L, -, hLK, Φ, hΦ⟩ := Sutured.exists_transversalIsotopy_off hA
    (B := fun _ : Fin 1 => E.map 1 ∘ b) (fun _ => hb.diffeomorph_comp (E.map 1))
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (K := (V ∪ W)ᶜ ∪ {g, h})
    ((hV.union hW).isClosed_compl.union (Set.toFinite {g, h}).isClosed) fun i _ s t hst hK => by
      refine absurd hK ?_
      rintro (hK | hK | hK)
      · rw [hst] at hK
        have he : E.map 1 (b t) = b t := (E.map 1).injective (E.map_eq_self 1 _ hK)
        exact disjoint_left.1 (hAb i) ⟨s, hst.trans he⟩ ⟨t, rfl⟩
      · exact hgA i ⟨s, hK⟩
      · exact hhA i ⟨s, hK⟩
  have hsub : (V ∪ W)ᶜ ∪ {g, h} ⊆ Lᶜ := fun z hz hzL => disjoint_left.1 hLK hzL hz
  obtain ⟨Ψ, hΨ⟩ := E.exists_trans subset_rfl (Φ.restrict (subset_union_left.trans hsub))
  have hΨ1 : Ψ.map 1 ∘ b = Φ.map 1 ∘ E.map 1 ∘ b := funext fun t => (hΨ (b t)).1
  refine ⟨Ψ, ?_, ?_, fun i s t hst => ?_⟩
  · rw [(hΨ x).1, hEx]
    exact Φ.map_eq_self 1 g (hsub (Or.inr (Or.inl rfl)))
  · rw [(hΨ y).1, hEy]
    exact Φ.map_eq_self 1 h (hsub (Or.inr (Or.inr rfl)))
  · rw [hΨ1] at hst ⊢
    exact hΦ i 0 s t hst

end ComparisonTheorems.HatHomology
