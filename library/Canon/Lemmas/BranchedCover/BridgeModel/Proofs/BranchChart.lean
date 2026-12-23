/-
The covering of the equator near an end of an arc is the squaring map.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Complements
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Splitting
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.BranchedCover.SqrtChart
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.StandardModel

/-!
# The square root chart at the ends of the arcs

Over a plane neighbourhood of an end of an arc the surface over the equator is connected, as it
contains the one point over the end, and it stays connected without this point, as it is a
surface.  So the covering is the squaring map there.

## Main results

* `BranchedCover.BridgeModel.BridgeData.exists_branchChart`.
-/

open Set Metric Manifold Manifold3 Topology

noncomputable section

namespace BranchedCover.BridgeModel

/-- On the lower half of the equator `equatorPoint` has a continuous inverse. -/
theorem exists_equatorPoint_leftInverse :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ)
      (N : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsOpen N ∧ ContinuousOn g N ∧ (∀ z, g (equatorPoint z) = z ∧ equatorPoint z ∈ N) ∧
      N ∩ equator ⊆ range equatorPoint := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun s =>
    ⟨(s : EuclideanSpace ℝ (Fin 4)) 1 / -(s : EuclideanSpace ℝ (Fin 4)) 3,
      (s : EuclideanSpace ℝ (Fin 4)) 2 / -(s : EuclideanSpace ℝ (Fin 4)) 3⟩
  let N : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {s | (s : EuclideanSpace ℝ (Fin 4)) 3 < 0}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have hg : ContinuousOn g N := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (f := fun s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((s : EuclideanSpace ℝ (Fin 4)) 1 / -(s : EuclideanSpace ℝ (Fin 4)) 3,
          (s : EuclideanSpace ℝ (Fin 4)) 2 / -(s : EuclideanSpace ℝ (Fin 4)) 3))
      (ContinuousOn.prodMk ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (neg_pos.2 hs).ne'
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (neg_pos.2 hs).ne'
  refine ⟨g, N, hN, hg, fun z => ?_, ?_⟩
  · have h0 : dir z 0 / -dir z 2 = z.re ∧ dir z 1 / -dir z 2 = z.im := by
      have := norm_ne_zero_iff.2 (dir_lift_ne_zero z)
      constructor <;> · simp [dir]; field_simp
    exact ⟨Complex.ext h0.1 h0.2, dir_two_neg z⟩
  · rintro s ⟨hsN, hs⟩
    obtain ⟨x, hx, rfl⟩ := mem_equator_iff.1 hs
    obtain ⟨z, hz⟩ := exists_dir_eq hx hsN
    exact ⟨z, (hemisphere_eq_equatorPoint 1 hz.symm).symm⟩

theorem isEmbedding_equatorPoint : IsEmbedding equatorPoint := by
  obtain ⟨g, N, -, hg, hval, -⟩ := exists_equatorPoint_leftInverse
  exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding
    (f := fun s : N => g s) (g := fun z => (⟨equatorPoint z, (hval z).2⟩ : N))
    (fun z => (hval z).1) (continuousOn_iff_continuous_domRestrict.1 hg)
    (continuous_equatorPoint.subtype_mk _))

/-- The image of an open set of the plane is open in the equator. -/
theorem isOpen_preimage_image_equatorPoint {U : Set ℂ} (hU : IsOpen U) :
    ∃ V, IsOpen V ∧ equatorPoint '' U = V ∩ equator := by
  obtain ⟨g, N, hN, hg, hval, hsub⟩ := exists_equatorPoint_leftInverse
  refine ⟨N ∩ g ⁻¹' U, hg.isOpen_inter_preimage hN hU, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨(hval z).2, show g (equatorPoint z) ∈ U from (hval z).1.symm ▸ hz⟩,
      equatorPoint_mem_equator z⟩
  · rintro s ⟨⟨hsN, hsU⟩, hs⟩
    obtain ⟨z, rfl⟩ := hsub ⟨hsN, hs⟩
    exact ⟨z, (hval z).1 ▸ hsU, rfl⟩

namespace BridgeData

variable {g : ℕ} (D : BridgeData (g + 1)) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The surface over the equator is planar at each of its points. -/
theorem isPlanarAt_preimage_equator (hπ : IsDoubleBranchedCover π D.carrier)
    (y : π ⁻¹' equator) : Surface.IsPlanarAt y := by
  obtain ⟨e⟩ := (D.isHeegaardSplitting hπ).nonempty_homeomorph_inter_standard
  have h : π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) = π ⁻¹' equator := by
    rw [← preimage_inter, inter_comm]
    rfl
  let e' := (Homeomorph.setCongr h.symm).trans e
  rw [← e'.symm_apply_apply y]
  exact Surface.IsPlanarAt.map e'.symm.isOpenEmbedding (Surface.StandardModel.exists_chart g _)

/-- **The chart at an end.**  Over a plane chart around an end of an arc which holds no other
end, the covering of the equator is the squaring map. -/
theorem exists_branchChart (hπ : IsDoubleBranchedCover π D.carrier) {c : ℂ → ℂ}
    (hc : IsEmbedding c) (h0 : dir (c 0) ∈ D.points) (hB : ∀ z, z ≠ 0 → dir (c z) ∉ D.points) :
    ∃ G : ℂ → Y, IsEmbedding G ∧ (∀ w, π (G w) = equatorPoint (c (w ^ 2))) ∧
      range G = π ⁻¹' (equatorPoint '' range c) := by
  have hk : 0 < g + 1 := g.succ_pos
  let c' : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := equatorPoint ∘ c
  have hrange : range c' = equatorPoint '' range c := range_comp _ _
  have hopen : IsOpen (range c) := by
    rw [← image_univ]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ hc.continuous.continuousOn
      hc.injective.injOn
  -- the preimage of the plane is connected and open in the surface
  set P : Set Y := π ⁻¹' range c'
  have h0B : c' 0 ∈ D.carrier := (D.equatorPoint_mem_carrier_iff hk _).2 h0
  have hPc : IsPreconnected P := isPreconnected_preimage_of_mem hπ
    (isPreconnected_range (continuous_equatorPoint.comp hc.continuous)) (mem_range_self 0) h0B
  obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_of_mem hπ h0B
  have hsub : P ⊆ π ⁻¹' equator := preimage_mono (range_subset_iff.2 fun z =>
    equatorPoint_mem_equator _)
  obtain ⟨V, hV, hVeq⟩ := isOpen_preimage_image_equatorPoint hopen
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hPc
  have hincl : IsOpenEmbedding (inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    rw [range_inclusion]
    refine isOpen_induced_iff.2 ⟨π ⁻¹' V, hV.preimage (continuous_of_isDoubleBranchedCover hπ), ?_⟩
    ext ⟨y, hy⟩
    simp only [P, mem_preimage, hrange, hVeq, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
  have hconn : IsPreconnected (π ⁻¹' (c' '' {0}ᶜ)) := by
    have hpoint : IsPreconnected ({⟨y₀, 0, hy₀.symm⟩} : Set P)ᶜ := by
      refine isPreconnected_compl_of_forall_exists_isPreconnected_diff isClosed_singleton
        fun q hq V' hV' => ?_
      rw [mem_singleton_iff] at hq
      have himg : inclusion hsub '' interior V' ∈ 𝓝 (inclusion hsub q) :=
        (hincl.isOpenMap _ isOpen_interior).mem_nhds
          (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hV'))
      obtain ⟨φ, hφ, hφ0, hφU⟩ := (D.isPlanarAt_preimage_equator hπ (inclusion hsub q)
        ).exists_isOpenEmbedding_subset himg
      refine ⟨inclusion hsub ⁻¹' range φ, fun x hx => ?_, hφ.isOpen_range.preimage
        hincl.continuous, ⟨0, hφ0⟩, ?_⟩
      · obtain ⟨x', hx', e⟩ := hφU hx
        exact interior_subset (hincl.injective e ▸ hx')
      · have hr : range φ ⊆ range (inclusion hsub) :=
          hφU.trans (image_subset_range _ _)
        have himage : inclusion hsub ⁻¹' range φ \ {⟨y₀, 0, hy₀.symm⟩} =
            inclusion hsub ⁻¹' (φ '' {0}ᶜ) := by
          ext x
          constructor
          · rintro ⟨⟨v, hv⟩, hne⟩
            refine ⟨v, fun hv0 => hne ?_, hv⟩
            rw [mem_singleton_iff] at hv0 ⊢
            rw [hv0, hφ0] at hv
            exact (hincl.injective hv).symm.trans hq
          · rintro ⟨v, hv, e⟩
            refine ⟨⟨v, e⟩, fun hxy => hv ?_⟩
            rw [mem_singleton_iff] at hxy ⊢
            exact hφ.injective (e.trans (by rw [hxy, ← hq, hφ0]))
        rw [himage]
        refine ⟨?_, ?_⟩
        · obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
          obtain ⟨x, hx⟩ := hr (mem_range_self v)
          exact ⟨x, v, hv, hx.symm⟩
        · refine hincl.isEmbedding.isInducing.isPreconnected_image.1 ?_
          rw [image_preimage_eq_of_subset ((image_subset_range _ _).trans hr)]
          exact (isConnected_compl_singleton_of_one_lt_rank (by
            rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected.image _
            hφ.continuous.continuousOn
    have h := hpoint.image _ continuous_subtype_val.continuousOn
    convert h using 1
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      refine ⟨⟨y, z, e⟩, fun he => hz ?_, rfl⟩
      rw [mem_singleton_iff] at he
      obtain rfl : y = y₀ := congrArg Subtype.val he
      rw [hy₀] at e
      exact hc.injective (equatorPoint_injective e)
    · rintro ⟨⟨_, z, e⟩, hne, rfl⟩
      refine ⟨z, fun hz => hne ?_, e⟩
      rw [mem_singleton_iff] at hz ⊢
      exact Subtype.ext (huniq _ (e.symm.trans (congrArg c' hz)))
  obtain ⟨G, hG, hGp, hGr⟩ := exists_sqrt_chart hπ
    (c := c') (isEmbedding_equatorPoint.comp hc) h0B
    (fun z hz hz' => hB z hz ((D.equatorPoint_mem_carrier_iff hk _).1 hz')) hconn
  exact ⟨G, hG, hGp, hGr.trans (congrArg _ hrange)⟩

end BridgeData

end BranchedCover.BridgeModel
