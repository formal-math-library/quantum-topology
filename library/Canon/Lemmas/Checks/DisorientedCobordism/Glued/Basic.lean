/-
Gluing smooth disoriented surfaces along a middle end.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks
import Canon.Lemmas.Topology.GluedComponents

/-!
# Smooth disoriented surfaces glued along an end

A smooth disoriented surface from `S` to `T` and one from `T` to `U` are glued along `T`.  The seams
of the surface glued are the seams of both, joined at the marks of `T`, and its regions are the
regions of both, joined along the circles and the intervals of `T`.

## Main definition

* `ClarkMorrisonWalker.SmoothCobordism.Gluing M M' N`: the surface `N` is glued from `M` and `M'`.
-/

open Set Function Topology Manifold Sum Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T U : DisorientedSmoothing}

/-- The smooth disoriented surface `N` from `S` to `U` is **glued** from the surface `M` from `S` to
`T` and the surface `M'` from `T` to `U`: it consists of copies of `M` and `M'`, which have the end
`T` in common.  The outer ends, the seams, the fringes and the dots are those of both.  A function
that defines a seam is positive on the side of the fringe. -/
structure Gluing (M : SmoothCobordism S T) (M' : SmoothCobordism T U)
    (N : SmoothCobordism S U) where
  /-- The copy of `M`. -/
  lower : M.carrier → N.carrier
  /-- The copy of `M'`. -/
  upper : M'.carrier → N.carrier
  continuous_lower : Continuous lower
  continuous_upper : Continuous upper
  injective_lower : Injective lower
  injective_upper : Injective upper
  cover : ∀ y, y ∈ range lower ∨ y ∈ range upper
  lower_eq_upper_iff : ∀ x x', lower x = upper x' ↔
    (∃ c z, x = M.circle (inr c) z ∧ x' = M'.circle (inl c) z) ∨
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x = M.interval (inr i) t ∧ x' = M'.interval (inl i) t
  lower_circle : ∀ c z, lower (M.circle (inl c) z) = N.circle (inl c) z
  upper_circle : ∀ c z, upper (M'.circle (inr c) z) = N.circle (inr c) z
  lower_interval : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, lower (M.interval (inl i) t) = N.interval (inl i) t
  upper_interval : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, upper (M'.interval (inr i) t) = N.interval (inr i) t
  lower_mem_seam_iff : ∀ x, lower x ∈ N.seam ↔ x ∈ M.seam
  upper_mem_seam_iff : ∀ x, upper x ∈ N.seam ↔ x ∈ M'.seam
  fringe_lower : ∀ x φ ψ, IsDefiningFunction M.disorientation φ x →
    IsDefiningFunction N.disorientation ψ (lower x) → ∀ᶠ y in 𝓝 x, 0 < ψ (lower y) ↔ 0 < φ y
  fringe_upper : ∀ x φ ψ, IsDefiningFunction M'.disorientation φ x →
    IsDefiningFunction N.disorientation ψ (upper x) → ∀ᶠ y in 𝓝 x, 0 < ψ (upper y) ↔ 0 < φ y
  dots : ∀ R, N.dots R = (∑ᶠ r : {r // lower '' M.regionSet r ⊆ N.regionSet R}, M.dots r) +
    ∑ᶠ r : {r // upper '' M'.regionSet r ⊆ N.regionSet R}, M'.dots r

section Regions

variable {M : SmoothCobordism S T} {Y : DisorientedSurface S T}
  {s : ConnectedComponents M.seam → Y.Seam} {r : M.Region → Y.Region}

/-- An interval of an end is in the region at the side of the seam at which it starts. -/
theorem region_interval (hm : ∀ m h, s (.mk ⟨M.mark m, h⟩) = Y.seamOf m)
    (hs : ∀ x : M.seam, ∃ φ, IsDefiningFunction M.disorientation φ x ∧ ∀ᶠ y in 𝓝 (x : M.carrier),
      ∀ h, r (M.region y h) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y)))))
    (i : EndInterval S T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    r (M.region (M.interval i t) (M.interval_notMem_seam i ht)) =
      Y.regionOf (sidePiece Y.seamOf i.start.1 i.start.2) := by
  have h0 : M.interval i 0 ∈ M.seam := by
    rw [M.interval_zero]
    exact M.mark_mem_seam _
  obtain ⟨φ, hφ, hr⟩ := hs ⟨M.interval i 0, h0⟩
  have hc := (M.contMDiffOn_interval i).continuousOn
  have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {0} := fun t ht => ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩
  have h1 := (hφ.eventually_curve (M.contMDiffOn_interval i)
    (.inl ⟨rfl, M.pointsToSide_start i⟩)).filter_mono (nhdsWithin_mono _ hsub)
  have h2 := ((hc 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).eventually hr
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot one_pos
  obtain ⟨t', ht', h3, h4⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  have hg : Continuous fun t : Ioo (0 : ℝ) 1 =>
      (⟨M.interval i t, M.interval_notMem_seam i t.2⟩ : (M.seamᶜ : Set M.carrier)) :=
    (hc.comp_continuous continuous_subtype_val fun t => Ioo_subset_Icc_self t.2).subtype_mk _
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have h5 : M.region (M.interval i t) (M.interval_notMem_seam i ht) =
      M.region (M.interval i t') (M.interval_notMem_seam i ht') :=
    congrArg hg.connectedComponentsMap (Subsingleton.elim
      (ConnectedComponents.mk (⟨t, ht⟩ : Ioo (0 : ℝ) 1)) (.mk ⟨t', ht'⟩))
  have h6 : decide (0 < φ (M.interval i t')) = i.start.2 := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact h3
  rw [h5, h4, h6]
  refine congrArg (fun z => Y.regionOf (inr (inr (z, i.start.2)))) ((congrArg s ?_).trans
    (hm i.start.1 (M.mark_mem_seam _)))
  exact congrArg ConnectedComponents.mk (Subtype.ext (M.interval_zero i))

end Regions

end ClarkMorrisonWalker.SmoothCobordism
