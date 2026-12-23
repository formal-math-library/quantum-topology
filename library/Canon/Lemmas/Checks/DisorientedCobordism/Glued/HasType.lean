/-
The type of a glued disoriented surface is the composite of the types.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Euler

/-!
# The type of a glued surface

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.HasType.comp`: a surface glued from surfaces of the types `Y`
  and `Y'` has the type `Y.comp Y'`.
-/

open Set Filter Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T U : DisorientedSmoothing} {M : SmoothCobordism S T} {M' : SmoothCobordism T U}
  {N : SmoothCobordism S U} {Y : DisorientedSurface S T} {Y' : DisorientedSurface T U}

namespace Gluing

variable (G : M.Gluing M' N)

theorem lower_mark (m : S.Mark) : G.lower (M.mark (inl m)) = N.mark (inl m) := by
  rcases m with m | m
  · exact (congrArg G.lower (M.interval_zero (inl (m, true))).symm).trans
      ((G.lower_interval _ 0 (by simp)).trans (N.interval_zero _))
  · have h := G.lower_interval (S.interval.symm (m, true)) 1 (by simp)
    rw [M.interval_one, N.interval_one] at h
    simpa [EndInterval.finish] using h

theorem upper_mark (m : U.Mark) : G.upper (M'.mark (inr m)) = N.mark (inr m) := by
  rcases m with m | m
  · exact (congrArg G.upper (M'.interval_zero (inr (m, true))).symm).trans
      ((G.upper_interval _ 0 (by simp)).trans (N.interval_zero _))
  · have h := G.upper_interval (U.interval.symm (m, true)) 1 (by simp)
    rw [M'.interval_one, N.interval_one] at h
    simpa [EndInterval.finish] using h

theorem image_lower_subset_iff {r : M.Region} {R : N.Region} :
    G.lower '' M.regionSet r ⊆ N.regionSet R ↔ G.lowerRegion r = R := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe r
  constructor
  · exact fun h => (h ⟨x, ⟨hx, rfl⟩, rfl⟩).2
  · rintro rfl _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(G.lower_mem_seam_iff _).not.2 hy, congrArg G.lowerRegion h⟩

theorem image_upper_subset_iff {r : M'.Region} {R : N.Region} :
    G.upper '' M'.regionSet r ⊆ N.regionSet R ↔ G.upperRegion r = R := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe r
  constructor
  · exact fun h => (h ⟨x, ⟨hx, rfl⟩, rfl⟩).2
  · rintro rfl _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(G.upper_mem_seam_iff _).not.2 hy, congrArg G.upperRegion h⟩

/-- The dots of a region of the surface glued are those of its parts. -/
theorem dots_eq (R : N.Region) :
    N.dots R = fiberSum M.dots G.lowerRegion R + fiberSum M'.dots G.upperRegion R := by
  classical
  simp only [G.dots, finsum_subtype_eq_finsum_cond, G.image_lower_subset_iff,
    G.image_upper_subset_iff, fiberSum]
  exact congrArg₂ _ (finsum_congr fun _ => finsum_eq_if) (finsum_congr fun _ => finsum_eq_if)

end Gluing

open DisorientedSurface in
/-- **The type of a glued surface** is the composite of the types of its parts. -/
theorem HasType.comp (h : M.HasType Y) (h' : M'.HasType Y') (G : M.Gluing M' N) :
    N.HasType (Y.comp Y') := by
  obtain ⟨s, r, hm, hc, hs, hr⟩ := h
  obtain ⟨s', r', hm', hc', hs', hr'⟩ := h'
  obtain ⟨es, hes, hes'⟩ := G.exists_seamEquiv s s' hm hm'
  obtain ⟨er, her, her'⟩ := G.exists_regionEquiv r r' hm hm' hc hc' hs hs'
  have hlow (q : M.Region) : er (G.lowerRegion q) = Quot.mk _ (inl (r q)) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact her x _ x.2
  have hupp (q : M'.Region) : er (G.upperRegion q) = Quot.mk _ (inr (r' q)) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact her' x _ x.2
  refine ⟨es, er, ?_, ?_, fun x => ?_, fun R => ⟨?_, ?_⟩⟩
  · rintro (m | m) h
    · refine (congrArg (fun z => es (.mk z)) (Subtype.ext (G.lower_mark m).symm)).trans
        ((hes _ (M.mark_mem_seam _)).trans (congrArg (fun z => Quot.mk _ (inl z)) (hm _ _)))
    · refine (congrArg (fun z => es (.mk z)) (Subtype.ext (G.upper_mark m).symm)).trans
        ((hes' _ (M'.mark_mem_seam _)).trans (congrArg (fun z => Quot.mk _ (inr z)) (hm' _ _)))
  · rintro (c | c) z h
    · refine (congrArg (fun z => er (.mk z)) (Subtype.ext (G.lower_circle c z).symm)).trans
        ((her _ ((G.lower_mem_seam_iff _).not.2 (M.circle_notMem_seam _ _))
          (M.circle_notMem_seam _ _)).trans (congrArg (fun z => Quot.mk _ (inl z)) (hc _ _ _)))
    · refine (congrArg (fun z => er (.mk z)) (Subtype.ext (G.upper_circle c z).symm)).trans
        ((her' _ ((G.upper_mem_seam_iff _).not.2 (M'.circle_notMem_seam _ _))
          (M'.circle_notMem_seam _ _)).trans (congrArg (fun z => Quot.mk _ (inr z)) (hc' _ _ _)))
  · obtain ⟨ψ, hψ⟩ := exists_isDefiningFunction x.2
    refine ⟨ψ, hψ, ?_⟩
    have key := (G.isClosedEmbedding_lower.isClosedMap.sumElim
      G.isClosedEmbedding_upper.isClosedMap).eventually_nhds_fiber (x : N.carrier) (p := fun w =>
        ∀ h, er (N.region (Sum.elim G.lower G.upper w) h) = (Y.comp Y').regionOf (inr (inr
          (es (.mk x), decide (0 < ψ (Sum.elim G.lower G.upper w)))))) ?_
    · filter_upwards [key] with y hy h
      rcases G.cover y with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [hy (inl w) rfl h, hy (inr w) rfl h]
    · obtain ⟨x, hx⟩ := x
      rintro (w | w) rfl
      · have hw := (G.lower_mem_seam_iff w).1 hx
        obtain ⟨φ, hφ, h1⟩ := hs ⟨w, hw⟩
        rw [nhds_inl, Filter.eventually_map]
        filter_upwards [h1, G.fringe_lower w φ ψ hφ hψ] with y h2 h3 h
        have h4 := (G.lower_mem_seam_iff y).not.1 h
        rw [decide_eq_decide.2 h3.symm] at h2
        exact ((her y h h4).trans (congrArg (fun z => Quot.mk _ (inl z)) (h2 h4))).trans
          (congrArg (fun z => (Y.comp Y').regionOf (inr (inr (z, decide (0 < ψ (G.lower y))))))
            (hes w hw).symm)
      · have hw := (G.upper_mem_seam_iff w).1 hx
        obtain ⟨φ, hφ, h1⟩ := hs' ⟨w, hw⟩
        rw [nhds_inr, Filter.eventually_map]
        filter_upwards [h1, G.fringe_upper w φ ψ hφ hψ] with y h2 h3 h
        have h4 := (G.upper_mem_seam_iff y).not.1 h
        rw [decide_eq_decide.2 h3.symm] at h2
        exact ((her' y h h4).trans (congrArg (fun z => Quot.mk _ (inr z)) (h2 h4))).trans
          (congrArg (fun z => (Y.comp Y').regionOf (inr (inr (z, decide (0 < ψ (G.upper y))))))
            (hes' w hw).symm)
  · have h1 := G.eulerCharacteristic_regionSet_add R
    have h2 : (fun q => eulerCharacteristic (M.regionSet q)) = Y.euler ∘ r :=
      funext fun q => ((hr q).1).symm
    have h3 : (fun q => eulerCharacteristic (M'.regionSet q)) = Y'.euler ∘ r' :=
      funext fun q => ((hr' q).1).symm
    have h4 : ∀ i, Y.middleRegion Y' i = er (G.middleRegion i) := fun i =>
      ((hlow _).trans (congrArg (fun z => Quot.mk _ (inl z))
        (region_interval hm hs (inr i) (by norm_num)))).symm
    rw [h2, h3, fiberSum_equiv r er Y.euler (.mk _ ∘ inl) _ fun q => (hlow q).symm,
      fiberSum_equiv r' er Y'.euler (.mk _ ∘ inr) _ fun q => (hupp q).symm,
      ← fiberSum_read er _ _ _ h4] at h1
    refine (congrArg (· - _) (fiberSum_elim _ _ _ _)).trans ?_
    exact sub_eq_of_eq_add h1.symm
  · have h2 : M.dots = Y.dots ∘ r := funext fun q => ((hr q).2).symm
    have h3 : M'.dots = Y'.dots ∘ r' := funext fun q => ((hr' q).2).symm
    refine (fiberSum_elim _ _ _ _).trans (.trans ?_ (G.dots_eq R).symm)
    rw [h2, h3, fiberSum_equiv r er Y.dots (.mk _ ∘ inl) _ fun q => (hlow q).symm,
      fiberSum_equiv r' er Y'.dots (.mk _ ∘ inr) _ fun q => (hupp q).symm]
    rfl

end ClarkMorrisonWalker.SmoothCobordism
