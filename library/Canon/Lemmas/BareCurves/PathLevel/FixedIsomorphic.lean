/-
Lemmas only: fixed solutions and isomorphic maps.
-/
import Canon.Lemmas.BareCurves.IsomorphicMaps
import Canon.Lemmas.BareCurves.PathLevel.Marks
import Canon.Lemmas.BareCurves.PathLevel.PassesNode

/-!
# Fixed solutions and isomorphic maps

## Main result

* `BareCurves.IsFixed.of_isIsomorphic`: isomorphic maps are fixed together.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **Isomorphic maps** are fixed together. -/
theorem IsFixed.of_isIsomorphic {O : Set X} {Γ : Family σ J J₀ (range i)}
    {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop} {t : ℝ} {u v : BareMap (range i)}
    (h : IsFixed closes O Γ Q t u) (hσ : (σ t).IsTamed (J t))
    (hv : IsNearlyHolomorphic (σ t) (J t) v) (huv : u.IsIsomorphic v) :
    IsFixed closes O Γ Q t v := by
  obtain ⟨himm, N, R, c, hR, hc, ⟨G, hG, huG, hGq⟩, hk⟩ := h
  have hvG := mem_of_isIsomorphic hG huG huv hv
  obtain ⟨e, he, hve⟩ := huv.symm
  obtain ⟨π₀, hπ₀⟩ := exists_perm_of_isBiholomorphism Γ hσ hv he hve
  obtain ⟨π, hπ⟩ := hGq _ hvG
  have hs (k) (hk' : u.IsHolomorphic (Γ.branch t u k)) :
      ∃ s, HasSignFor (movedField R (J₀ t) (c k t)) i closes v.toFun s := by
    obtain ⟨s, hs⟩ := (hk k hk').2.2.1
    exact ⟨s, hve ▸ hs.comp he⟩
  -- the branches that `v` solves
  have h1 : π '' {k | u.IsHolomorphic (Γ.branch t u k)} =
      {k | v.IsHolomorphic (Γ.branch t v k)} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
    · rintro _ ⟨k, hk', rfl⟩
      exact (isHolomorphic_congr fun p => (hπ k hk').2 p _ mem_connectedComponent).2
        (hs k hk').choose_spec.isHolomorphic
    · have h2 : {k | v.IsHolomorphic (Γ.branch t v k)} =
          π₀ '' {k | u.IsHolomorphic (Γ.branch t u k)} := ext fun k =>
        ⟨fun hk => ⟨π₀.symm k, (hπ₀ _).1 (by simpa using hk), by simp⟩, by
          rintro ⟨k, hk, rfl⟩
          exact (hπ₀ k).2 hk⟩
      rw [h2, ncard_image_of_injective _ π₀.injective, ncard_image_of_injective _ π.injective]
  have h2 (k) (hk' : v.IsHolomorphic (Γ.branch t v k)) :
      u.IsHolomorphic (Γ.branch t u (π.symm k)) := by
    obtain ⟨l, hl, rfl⟩ := h1.ge hk'
    simpa using hl
  refine ⟨fun p => ?_, N, R, fun k => c (π.symm k), hR, fun k => hc _, ⟨G, hG, hvG, fun q hq => ?_⟩,
    fun k hk' => ?_⟩
  · have h5 : LeftInverse (surfaceDeriv e.symm (e p)) (surfaceDeriv e p) :=
      DFunLike.congr_fun (surfaceDeriv_symm_comp e p)
    show Injective (curveDeriv (E := E) v.toFun p)
    rw [← hve, curveDeriv_comp]
    exact (himm (e p)).comp h5.injective
  · obtain ⟨π', hπ'⟩ := hGq q hq
    exact ⟨π.symm.trans π', fun k hk' => hπ' _ (h2 k hk')⟩
  · obtain ⟨h3, h4, -, h5⟩ := hk _ (h2 k hk')
    exact ⟨h3, h4, hs _ (h2 k hk'), h5.imp (fun h => h.of_isIsomorphic huv.symm)
      fun h => h.of_isIsomorphic huv⟩

end BareCurves
