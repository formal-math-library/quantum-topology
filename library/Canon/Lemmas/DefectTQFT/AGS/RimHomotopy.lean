import Canon.Lemmas.Jordan.TorusCoordinates.Basic

/-!
# Closed curves around a disc of the plane

By the annulus theorem a closed curve of the plane that does not meet the inside of an embedded
closed disc moves into the boundary of the disc, off its inside.

## Main results

* `DefectTQFT.AGS.exists_homotopy_rim`
-/

open Set Metric Topology

noncomputable section

namespace DefectTQFT.AGS

/-- **A closed curve around an embedded disc of the plane** moves into the boundary of the disc. -/
theorem exists_homotopy_rim {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hfi : InjOn f (closedBall 0 1)) {b : C(Circle, ℂ)} (hb : ∀ z, b z ∉ f '' ball 0 1) :
    ∃ (θ : C(Circle, Circle)) (H : C(unitInterval × Circle, ℂ)), (∀ z, H (0, z) = b z) ∧
      (∀ z, H (1, z) = f (θ z)) ∧ ∀ p, H p ∉ f '' ball 0 1 := by
  have hcb (ζ : Circle) : (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hin := Jordan.inside_image_sphere hf hfi
  have hopen : IsOpen (f '' ball 0 1) := hin ▸ Jordan.isOpen_inside
    ((isCompact_sphere 0 1).image_of_continuousOn (hf.mono sphere_subset_closedBall)).isClosed
  obtain ⟨R, hR0, hR⟩ := (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf).union
    (isCompact_range b.continuous)).isBounded.subset_ball_lt 0 (f 0)
  -- the centre of the disc is moved to the origin
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight (f 0)
  have hr : range (fun ζ : Circle => e (f ζ)) = e '' (f '' sphere 0 1) := by
    rw [← Jordan.range_coe_circle, ← range_comp, ← range_comp]
    rfl
  have heR : e '' ball (f 0) R = ball 0 R := by
    ext w
    exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ by simpa [e, dist_eq_norm] using hv, fun hw =>
      ⟨w + f 0, by simpa [dist_eq_norm] using hw, by simp [e]⟩⟩
  obtain ⟨G, hGc, hGi, hG, hG0, -⟩ := Jordan.exists_annulus_map_nested
    (γ := fun ζ : Circle => e (f ζ))
    (e.continuous.comp (hf.comp_continuous continuous_subtype_val hcb))
    (fun ζ ζ' h => Circle.coe_injective (hfi (hcb ζ) (hcb ζ') (e.injective h)))
    (by
      rw [hr, Jordan.inside_image, hin]
      exact ⟨f 0, ⟨0, mem_ball_self one_pos, rfl⟩, sub_self _⟩)
    (Jordan.isJordanCurve_sphere hR0) (by
      rw [hr, Jordan.inside_sphere hR0, ← heR]
      exact image_mono ((image_mono sphere_subset_closedBall).trans (subset_union_left.trans hR)))
  rw [hr, Jordan.inside_image, Jordan.inside_sphere hR0, hin, ball_union_sphere] at hGc hGi hG
  set K := closedBall (0 : ℂ) R \ e '' (f '' ball 0 1) with hK
  let g : K → Circle × unitInterval := fun w =>
    ((G w).1, ⟨(G w).2, (hG ▸ mem_image_of_mem G w.2).2⟩)
  have hgc : Continuous g := (continuous_fst.comp (hGc.comp_continuous continuous_subtype_val
    Subtype.prop)).prodMk ((continuous_snd.comp (hGc.comp_continuous continuous_subtype_val
    Subtype.prop)).subtype_mk _)
  have hgb : Function.Bijective g := by
    refine ⟨fun w w' h => Subtype.ext (hGi w.2 w'.2 (Prod.ext (Prod.ext_iff.1 h).1
      (congrArg (fun x => (x.2 : ℝ)) h))), fun ⟨ζ, t⟩ => ?_⟩
    obtain ⟨w, hw, h⟩ := hG.superset (show (ζ, (t : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
      ⟨mem_univ _, t.2⟩)
    exact ⟨⟨w, hw⟩, Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1
    ((isCompact_closedBall 0 R).diff (e.isOpenMap _ hopen))
  let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc
  let b' : C(Circle, K) := ⟨fun z => ⟨e (b z), ball_subset_closedBall
    (heR ▸ mem_image_of_mem e (hR (Or.inr ⟨z, rfl⟩))), fun ⟨v, hv, h⟩ => hb z (e.injective h ▸ hv)⟩,
    by fun_prop⟩
  refine ⟨⟨fun z => (φ (b' z)).1, by fun_prop⟩, ⟨fun p => e.symm (φ.symm ((φ (b' p.2)).1,
    unitInterval.symm p.1 * (φ (b' p.2)).2)), by fun_prop⟩, fun z => ?_, fun z => ?_,
    fun p hp => ?_⟩
  · have h : ((φ (b' z)).1, unitInterval.symm 0 * (φ (b' z)).2) = φ (b' z) := by simp
    show e.symm (φ.symm ((φ (b' z)).1, unitInterval.symm 0 * (φ (b' z)).2)) = b z
    rw [h, φ.symm_apply_apply]
    exact e.symm_apply_apply _
  · set ζ := (φ (b' z)).1
    have hζ : e (f ζ) ∈ K := ⟨ball_subset_closedBall (heR ▸ mem_image_of_mem e
      (hR (Or.inl ⟨ζ, hcb ζ, rfl⟩))), fun ⟨v, ⟨w, hw, hwv⟩, h⟩ => by
        rw [← hwv] at h
        rw [hfi (ball_subset_closedBall hw) (hcb ζ) (e.injective h), mem_ball_zero_iff,
          Circle.norm_coe] at hw
        exact lt_irrefl _ hw⟩
    have h : (ζ, unitInterval.symm 1 * (φ (b' z)).2) = φ ⟨e (f ζ), hζ⟩ := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact (congrArg Prod.fst (hG0 ζ)).symm
      · exact Eq.trans (by simp) (congrArg Prod.snd (hG0 ζ)).symm
    show e.symm (φ.symm (ζ, unitInterval.symm 1 * (φ (b' z)).2)) = f ζ
    rw [h, φ.symm_apply_apply]
    exact e.symm_apply_apply _
  · exact (φ.symm ((φ (b' p.2)).1, unitInterval.symm p.1 * (φ (b' p.2)).2)).2.2
      ⟨_, hp, e.apply_symm_apply _⟩

end DefectTQFT.AGS
