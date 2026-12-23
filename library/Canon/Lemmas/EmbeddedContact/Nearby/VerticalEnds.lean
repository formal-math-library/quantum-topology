/-
At large heights the curves of nearby structures are nearly vertical.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.OrbitSheets
import Canon.Lemmas.EmbeddedContact.Nearby.SheetedEnds
import Canon.Lemmas.EmbeddedContact.Nearby.TurnedCharts

/-!
# Vertical ends

Curves of structures that tend to that of a symplectisation, and that tend to one curve of index
one, are nearly vertical at large heights, and they do not meet themselves there.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_isNearlyVertical`: uniformly for all curves of the
  sequence.
-/

open Filter FarFloer.Taubes Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N q : Set M →₀ ℕ} {v : ℕ → Parametrisation M}
  {u : Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
    HasCurveIndex α J u n → 1 ≤ n) (hs : IsNearSequence o α J L α' X')
  (hu : u.IsCurve α J) (hc : ¬ IsOrbitCylinder α u)
  (hI : HasECHIndex α J (P + q) (N + q) (.single u.image 1 + cylinderCurrent q) 1)
  (h : TendstoCurrent α J α' X' v P N (.single u.image 1))

include hα hn he hreg hs hu hc hI h

/-- At large heights the curves are nearly vertical, and they do not meet themselves. -/
theorem TendstoCurrent.exists_forall_isNearlyVertical_and
    (hC : ∀ C ∈ (P + N).support, HasCharts α J α' X' C) {η : ℝ} (hη : 0 < η) : ∃ S : ℝ,
      ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior, S < |((v n).map ζ).1| →
        IsNearlyVertical α J (v n) η ζ ∧
          ∀ ζ' ∈ (v n).interior, (v n).map ζ' = (v n).map ζ → ζ' = ζ := by
  have hJ : IsCompatibleStructure α J := hI.1
  have hCo (C : Set M) (hCs : C ∈ (P + N).support) : C ∈ reebOrbits α := by
    obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hC C hCs univ univ_mem
    obtain ⟨γ, T, hγ, hγC, -⟩ := hΦ.exists_isReebOrbit
    exact ⟨γ, T, hγ, hγC⟩
  have key (C : Set M) (hCs : C ∈ (P + N).support) : ∃ W ∈ 𝓝ˢ C, ∃ S : ℝ, ∀ᶠ n in atTop,
      ∀ ζ ∈ (v n).interior, S < |((v n).map ζ).1| → ((v n).map ζ).2 ∈ W →
        IsNearlyVertical α J (v n) η ζ ∧
          ∀ ζ' ∈ (v n).interior, (v n).map ζ' = (v n).map ζ → ζ' = ζ := by
    -- a neighbourhood of the orbit away from the other orbits
    have hd (C') (hC' : C' ∈ (P + N).support) : {x | C' ≠ C → x ∉ C'} ∈ 𝓝ˢ C := by
      by_cases hCC : C' = C
      · simp [hCC]
      · exact mem_of_superset ((isCompact_of_mem_reebOrbits hα
          (hCo C' hC')).isClosed.isOpen_compl.mem_nhdsSet.2 fun x hx hx' => hCC
            (eq_of_mem_reebOrbits hα (hCo C' hC') (hCo C hCs) hx' hx)) fun x hx _ => hx
    obtain ⟨V, hV, hCV, hVC⟩ := (isCompact_of_mem_reebOrbits hα
      (hCo C hCs)).exists_isOpen_closure_subset ((biInter_finset_mem _).2 hd)
    have hd (C') (hC' : C' ∈ (P + N).support) (hCC : C' ≠ C) : Disjoint (closure V) C' :=
      disjoint_left.2 fun x hx => mem_iInter₂.1 (hVC hx) C' hC' hCC
    obtain ⟨θ, K, Φ, K', Φ', hΦ⟩ := hC C hCs V (hV.mem_nhdsSet.2 hCV)
    obtain ⟨S₁, d₁, h1⟩ := h.exists_isSheeted hα hn he hreg hs hu hc hI hΦ hd
    obtain ⟨S₂, d₂, h2⟩ := h.exists_isSheeted hα hn he hreg hs hu hc hI hΦ.turn hd
    obtain ⟨W₁, hW₁, T₁, h3⟩ := h.exists_forall_of_isSheeted hα hJ hs hΦ hd
      (h1.mono fun n ⟨y, y', h1, h2, _⟩ => ⟨y, y', h1, h2⟩) hη
    obtain ⟨W₂, hW₂, T₂, h4⟩ := h.exists_forall_of_isSheeted hα hJ hs hΦ.turn hd
      (h2.mono fun n ⟨y, y', h1, h2, _⟩ => ⟨y, y', h1, h2⟩) hη
    refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, max T₁ T₂, ?_⟩
    filter_upwards [h3, h4] with n hn3 hn4 ζ hζ hζS hζW
    rcases lt_abs.1 hζS with h5 | h5
    · exact hn3 ζ hζ (by simpa using (le_max_left _ _).trans_lt h5) hζW.1
    · exact hn4 ζ hζ (by simpa using (le_max_right _ _).trans_lt h5) hζW.2
  choose! W hW S hS using key
  obtain ⟨S₀, hS₀⟩ := ((P + N).support.image S).exists_le
  have hO (σ : ℤˣ) (C) (hC : C ∈ (if σ = 1 then P else N).support) :
      ⋃ C ∈ (P + N).support, W C ∈ 𝓝ˢ C :=
    have h1 := mem_support_add_of_mem hC
    mem_of_superset (hW C h1) (subset_biUnion_of_mem h1)
  obtain ⟨S₁, h1⟩ := h.exists_forall_mem (hO 1)
  obtain ⟨S₂, h2⟩ := h.exists_forall_mem (hO (-1))
  refine ⟨max S₀ (max S₁ S₂), ?_⟩
  filter_upwards [h1, h2, (eventually_all_finset _).2 hS] with n hn1 hn2 hn3 ζ hζ hζS
  obtain ⟨h3, h4⟩ := max_lt_iff.1 hζS
  obtain ⟨h4, h5⟩ := max_lt_iff.1 h4
  have h6 : ((v n).map ζ).2 ∈ ⋃ C ∈ (P + N).support, W C := by
    rcases abs_cases ((v n).map ζ).1 with h6 | h6
    · exact hn1 _ (mem_image_of_mem _ hζ) (by simpa using h4.trans_eq h6.1)
    · exact hn2 _ (mem_image_of_mem _ hζ) (by simpa using h5.trans_eq h6.1)
  obtain ⟨C, hC, h7⟩ := mem_iUnion₂.1 h6
  exact hn3 C hC ζ hζ ((hS₀ _ (Finset.mem_image_of_mem S hC)).trans_lt h3) h7

/-- **At large heights** the curves are nearly vertical. -/
theorem TendstoCurrent.exists_forall_isNearlyVertical
    (hC : ∀ C ∈ (P + N).support, HasCharts α J α' X' C) {η : ℝ} (hη : 0 < η) : ∃ S : ℝ,
      ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior, S < |((v n).map ζ).1| →
        IsNearlyVertical α J (v n) η ζ := by
  obtain ⟨S, hS⟩ := h.exists_forall_isNearlyVertical_and hα hn he hreg hs hu hc hI hC hη
  exact ⟨S, hS.mono fun n hn ζ hζ hζS => (hn ζ hζ hζS).1⟩

end EmbeddedContact
