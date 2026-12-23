/-
A holomorphic disc over a band is constant when its lift is confined.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingComponent

/-!
# Confined discs over a band

The lift to the strip of a disc over a band has its boundary on two thin sets.  When from every
point of the region where the lift may lie a path avoids these sets and leaves the region, the lift
is constant. The region of the triangles beside a generator of a winding triple lies at small
heights.

## Main results

* `FloerAnalysis.Isotopy.IsBand.comp_eq_of_confined`: a confined disc over a band is constant.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerAnalysis

/-- A graph over the second coordinate has no interior. -/
theorem interior_fst_graph_eq_empty (f : ℝ → ℝ) : interior {p : ℝ × ℝ | p.1 = f p.2} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have h := interior_subset (hball (show (p.1 + ε / 2, p.2) ∈ ball p ε by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, hε⟩))
  have h' : p ∈ {p : ℝ × ℝ | p.1 = f p.2} := interior_subset hp
  simp only [mem_ofPred_eq] at h h'
  linarith

/-- A graph over the first coordinate has no interior. -/
theorem interior_snd_graph_eq_empty (f : ℝ → ℝ) : interior {p : ℝ × ℝ | p.2 = f p.1} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have h := interior_subset (hball (show (p.1, p.2 + ε / 2) ∈ ball p ε by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff, abs_lt]
    exact ⟨hε, ⟨by linarith, by linarith⟩⟩))
  have h' : p ∈ {p : ℝ × ℝ | p.2 = f p.1} := interior_subset hp
  simp only [mem_ofPred_eq] at h h'
  linarith

/-- A path that avoids `Γ` and leaves `M` gives a connected set with these properties. -/
theorem exists_preconnected_escape {X : Type*} [TopologicalSpace X] {M Γ : Set X} {γ : ℝ → X}
    {r₀ r₁ : ℝ} {p : X} (hγ : ContinuousOn γ (uIcc r₀ r₁)) (h₀ : γ r₀ = p)
    (hΓ : ∀ r ∈ uIcc r₀ r₁, γ r ∉ Γ) (h₁ : γ r₁ ∉ M) :
    ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧ ¬ Z ⊆ M :=
  ⟨γ '' uIcc r₀ r₁, isPreconnected_uIcc.image γ hγ, ⟨r₀, left_mem_uIcc, h₀⟩,
    disjoint_left.2 fun q hq hqΓ => by
      obtain ⟨r, hr, rfl⟩ := hq
      exact hΓ r hr hqΓ,
    fun h => h₁ (h ⟨r₁, right_mem_uIcc, rfl⟩)⟩

/-- The left half of the circle is connected. -/
theorem isPreconnected_leftArc : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} := by
  convert Surgery.isPreconnected_rightArc.image (fun z : ℂ => -z) continuous_neg.continuousOn
    using 1
  ext z
  refine ⟨fun h => ⟨-z, ⟨(norm_neg z).trans h.1, by simpa using h.2⟩, neg_neg z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact ⟨(norm_neg w).trans hw.1, by simpa using hw.2⟩

namespace Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **A confined disc over a band is constant**: its lift lies in `M` with boundary on the thin
set `Γ`, and every other point of `M` is joined to a point outside `M` in the complement of
`Γ`. -/
theorem IsBand.comp_eq_of_confined (hG : IsBand G) {w : ℂ → ℝ × ℝ}
    (hw : ContinuousOn w (closedBall 0 1)) (hws : MapsTo w (closedBall 0 1) bandStrip)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z) {M Γ : Set (ℝ × ℝ)}
    (hM : MapsTo w (closedBall 0 1) M) (hbdry : ∀ z : ℂ, ‖z‖ = 1 → w z ∈ Γ)
    (hΓ : interior Γ = ∅)
    (hesc : ∀ p ∈ M, p ∉ Γ → ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧ ¬ Z ⊆ M)
    {z₁ z₂ : ℂ} (h₁ : z₁ ∈ closedBall (0 : ℂ) 1) (h₂ : z₂ ∈ closedBall (0 : ℂ) 1) :
    G (w z₁) = G (w z₂) := by
  by_contra hne
  have hO := hG.isOpen_image_lift hw hws hd h₁ h₂ hne
  obtain ⟨p, hpO, hpΓ⟩ : ∃ p ∈ w '' ball 0 1, p ∉ Γ := by
    by_contra h
    push Not at h
    exact notMem_empty (w 0)
      (hΓ ▸ interior_maximal h hO (mem_image_of_mem w (mem_ball_self one_pos)))
  obtain ⟨Z, hZ, hpZ, hZΓ, hZM⟩ :=
    hesc p ((image_mono ball_subset_closedBall).trans hM.image_subset hpO) hpΓ
  have hK : IsClosed (w '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hw).isClosed
  refine hZM ((hZ.subset_left_of_subset_union hO hK.isOpen_compl ?_ (fun q hq => ?_)
    ⟨p, hpZ, hpO⟩).trans ((image_mono ball_subset_closedBall).trans hM.image_subset))
  · exact disjoint_left.2 fun q h hc => hc (image_mono ball_subset_closedBall h)
  · by_cases hqK : q ∈ w '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hqK
      refine Or.inl ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz)
        fun h => disjoint_left.1 hZΓ hq (hbdry z h)), rfl⟩
    · exact Or.inr hqK

end Isotopy

namespace Surgery.WindingFrame

open Isotopy (IsBand mem_bandStrip mapsTo_graphTriangle graphTriangle cutTriangle)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)

/-- Between two crossings of a translate with its core the height is not zero. -/
theorem translateHeight_ne_zero {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) (hπ : s ≠ π) :
    translateHeight s ≠ 0 := by
  rw [translateHeight, div_ne_zero_iff]
  refine ⟨fun h => ?_, by norm_num⟩
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have h0 : (0 : ℝ) < n := by nlinarith [hs.1, Real.pi_pos]
  have h2 : (n : ℝ) < 2 := by nlinarith [hs.2, Real.pi_pos]
  have h0' : (0 : ℤ) < n := by exact_mod_cast h0
  have h2' : n < (2 : ℤ) := by exact_mod_cast h2
  exact hπ (by rw [← hn, show n = 1 by omega]; simp)

include hσ hk in
omit [RiemannSurface S] [Nonempty S] in
/-- The triangles beside a generator are at heights of at most one half. -/
theorem abs_snd_le_half_of_mem_diagTriangle {j : Fin d} {p : ℝ × ℝ}
    (hp : p ∈ F.diagTriangle a b σ k j) : |p.2| ≤ 1 / 2 := by
  rw [diagTriangle] at hp
  split_ifs at hp with hj
  · subst hj
    obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
    have h := abs_sub_left_of_mem_uIcc hp.1
    simp only [sub_zero, diagHeight, if_pos] at h
    exact h.trans (F.windingLevel_eq_iff a b hL).1.le
  · have h := abs_sub_left_of_mem_uIcc hp.2
    simp only [sub_zero] at h
    exact h.trans ((translateHeight_spec.2.2 _).trans (by norm_num))

end Surgery.WindingFrame

end FloerAnalysis
