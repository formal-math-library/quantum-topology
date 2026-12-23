/-
Ends of orbit spaces at maps off the set.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsApart

/-!
# Ends at a corner

An end of the orbit space of an invariant set of maps is a shrinking family of open sets with a
length that grows without bound, takes each large value once and leaves every orbit.  It is at a
map `v` when its sets are the orbits of the maps near `v`.  Ends at maps that are no translates
are apart, and a sequence with translates tending to `v` runs into the end at `v`.

## Main definitions

* `FloerAnalysis.Orbits.IsEnd`: one end.
* `FloerAnalysis.Orbits.IsEndAt`: an end at a map.

## Main results

* `FloerAnalysis.Orbits.isEndAt_of_nhds`: ends at a map from shrinking neighbourhoods of it.
* `FloerAnalysis.Orbits.IsEndAt.exists_disjoint`, `FloerAnalysis.Orbits.IsEndAt.eventually_mem`.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- One end of the orbit space: neighbourhoods `N ε` with the length `L`. -/
structure IsEnd (N : ℝ → Set (Space M)) (L : Space M → ℝ) : Prop where
  /-- The neighbourhoods are open. -/
  isOpen : ∀ ε, IsOpen (N ε)
  /-- They shrink. -/
  mono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε'
  /-- The length is continuous near the end. -/
  continuousOn : ∃ ε > 0, ContinuousOn L (N ε)
  /-- It is large very near the end. -/
  large : ∀ T, ∃ ε > 0, ∀ p ∈ N ε, T < L p
  /-- All large lengths occur near the end. -/
  exists_glued : ∀ ε > 0, ∃ T, ∀ g > T, ∃ p ∈ N ε, L p = g
  /-- Each occurs once. -/
  unique : ∃ ε > 0, InjOn L (N ε)
  /-- No orbit is the end. -/
  no_limit : ∀ p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N ε

/-- An end whose neighbourhoods are the orbits of the maps near `v`. -/
structure IsEndAt (v : C(closedBall (0 : ℂ) 1, X)) (N : ℝ → Set (Space M))
    (L : Space M → ℝ) : Prop extends IsEnd N L where
  /-- Very near the end the orbits pass near `v`. -/
  near : ∀ U ∈ 𝓝 v, ∃ ε > 0, N ε ⊆ Orbits.mk M '' (Subtype.val ⁻¹' U)
  /-- Orbits that pass very near `v` are near the end. -/
  catches : ∀ ε > 0, ∃ U ∈ 𝓝 v, Orbits.mk M '' (Subtype.val ⁻¹' U) ⊆ N ε

/-- Shrinking neighbourhoods of `v` with a length as at an end give an end at `v`. -/
theorem isEndAt_of_nhds (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M) {v : C(closedBall (0 : ℂ) 1, X)}
    {U : ℝ → Set C(closedBall (0 : ℂ) 1, X)} {L : Space M → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hU : ∀ ε, IsOpen (U ε) ∧ v ∈ U ε) (hmono : ∀ ⦃ε ε'⦄, 0 < ε → ε ≤ ε' → U ε ⊆ U ε')
    (hbasis : ∀ s ∈ 𝓝 v, ∃ ε > 0, U ε ⊆ s)
    (hcont : ContinuousOn L (Orbits.mk M '' (Subtype.val ⁻¹' U ε₀)))
    (hlarge : ∀ T, ∃ ε > 0, ∀ p ∈ Orbits.mk M '' (Subtype.val ⁻¹' U ε), T < L p)
    (hglued : ∀ ε > 0, ∃ T, ∀ g > T, ∃ p ∈ Orbits.mk M '' (Subtype.val ⁻¹' U ε), L p = g)
    (hunique : ∃ ε > 0, InjOn L (Orbits.mk M '' (Subtype.val ⁻¹' U ε)))
    (hlimit : ∀ p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ Orbits.mk M '' (Subtype.val ⁻¹' U ε)) :
    IsEndAt v (fun ε => Orbits.mk M '' (Subtype.val ⁻¹' U ε)) L where
  isOpen ε := (isOpenQuotientMap_mk hinv).isOpenMap _ ((hU ε).1.preimage continuous_subtype_val)
  mono h h' := image_mono (preimage_mono (hmono h h'))
  continuousOn := ⟨ε₀, hε₀, hcont⟩
  large := hlarge
  exists_glued := hglued
  unique := hunique
  no_limit := hlimit
  near s hs := (hbasis s hs).imp fun _ h => ⟨h.1, image_mono (preimage_mono h.2)⟩
  catches ε _ := ⟨U ε, (hU ε).1.mem_nhds (hU ε).2, subset_rfl⟩

/-- **Ends at maps that are no translates are apart.** -/
theorem IsEndAt.exists_disjoint [T2Space X] {v v' : C(closedBall (0 : ℂ) 1, X)}
    {N N' : ℝ → Set (Space M)} {L L' : Space M → ℝ} (h : IsEndAt v N L) (h' : IsEndAt v' N' L')
    (hv : ∃ z z', v z ≠ v z') (hv' : ∃ z z', v' z ≠ v' z') (hne : ∀ τ, translate τ v ≠ v') :
    ∃ ε > 0, Disjoint (N ε) (N' ε) := by
  obtain ⟨U, hU, U', hU', hd⟩ := exists_disjoint_nhds M hv hv' hne
  obtain ⟨ε, hε, hsub⟩ := h.near U hU
  obtain ⟨ε', hε', hsub'⟩ := h'.near U' hU'
  exact ⟨min ε ε', lt_min hε hε',
    hd.mono ((h.mono (lt_min hε hε') (min_le_left _ _)).trans hsub)
      ((h'.mono (lt_min hε hε') (min_le_right _ _)).trans hsub')⟩

/-- **Translates tending to the map run into its end.** -/
theorem IsEndAt.eventually_mem (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M)
    {v : C(closedBall (0 : ℂ) 1, X)} {N : ℝ → Set (Space M)} {L : Space M → ℝ}
    (h : IsEndAt v N L) {ι : Type*} {l : Filter ι} {w : ι → M} {τ : ι → ℝ}
    (hw : Tendsto (fun j => translate (τ j) (w j).1) l (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, Orbits.mk M (w j) ∈ N ε := by
  obtain ⟨U, hU, hsub⟩ := h.catches ε hε
  filter_upwards [hw hU] with j hj
  exact hsub ⟨⟨_, hinv (τ j) _ (w j).2⟩, hj, (Orbits.mk_eq_mk_iff.2 ⟨τ j, rfl⟩).symm⟩

end FloerAnalysis.Orbits
