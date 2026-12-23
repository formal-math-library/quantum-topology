/-
Maps of two polyhedral annuli with prescribed values on the rims.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.AnnulusDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.RingChart
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.RingCuts
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Maps of annuli of space

An annulus of space coned at one rim straightens to a triangle, in which the coned rim becomes a
polygon whose inside is the open cone.  So a polyhedral annulus with polyhedral rims has a chart by
the periodic strip with boundedly many pieces, and in such charts a homeomorphism of two annuli
which is prescribed on the rims is replaced by a map with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_annulusChart`: the chart of an annulus of space.
* `LowDimensionalTopology.Tower.exists_annulusMap`: **the map of two annuli** with prescribed values on the
  rims.
-/

open Set Diagram Jordan Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A straightening in the coordinate plane is one in the complex plane. -/
theorem IsStraightened.exists_complex_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)} {X R : Set V} (h : IsStraightened K b X R) :
    ∃ B : AffineBasis (Fin 3) ℝ ℂ, IsStraightened K B X R := by
  obtain ⟨hR, f, fi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := h
  let Φ : (Fin 2 → ℝ) ≃L[ℝ] ℂ := Complex.basisOneI.equivFun.toContinuousLinearEquiv.symm
  let F : (Fin 2 → ℝ) →ᵃ[ℝ] ℂ := Φ.toLinearMap.toAffineMap
  let G : ℂ →ᵃ[ℝ] (Fin 2 → ℝ) := Φ.symm.toLinearMap.toAffineMap
  have htot : affineSpan ℝ (range (F ∘ b)) = ⊤ := by
    rw [range_comp]
    exact AffineMap.span_eq_top_of_surjective F Φ.surjective b.tot
  let B : AffineBasis (Fin 3) ℝ ℂ := ⟨F ∘ b, b.ind.map' F Φ.injective, htot⟩
  have himg : Φ '' convexHull ℝ (range b) = convexHull ℝ (range B) := by
    rw [show range B = F '' range b from range_comp F b, ← AffineMap.image_convexHull]
    rfl
  have hback : MapsTo Φ.symm (convexHull ℝ (range B)) (convexHull ℝ (range b)) := by
    rw [← himg]
    rintro _ ⟨x, hx, rfl⟩
    rwa [Φ.symm_apply_apply]
  refine ⟨B, hR, Φ ∘ f, fi ∘ Φ.symm, ⟨fun x hx => ?_, fun y hy => ?_⟩, ?_, ?_,
    Φ.continuous.comp_continuousOn hc, hic.comp Φ.symm.continuous.continuousOn hback, ?_, ?_⟩
  · simp only [Function.comp_apply, Φ.symm_apply_apply, hinv.1 hx]
  · simp only [Function.comp_apply, hinv.2 (hback hy), Φ.apply_symm_apply]
  · exact BijOn.comp ⟨himg ▸ mapsTo_image Φ _, Φ.injective.injOn, himg.superset⟩ hbij
  · rw [image_comp, hrim, ← himg]
    exact Φ.toHomeomorph.image_frontier _
  · exact ((hasPiecesOn_affine F _).comp hp (mapsTo_univ f X)).mono (one_mul K).le
  · exact (hip.comp (hasPiecesOn_affine G _) hback).mono (mul_one K).le

/-- The number of pieces which straighten a capped annulus of size `t`. -/
def capBound (t : ℕ) : ℕ :=
  3 ^ (24 * 16 ^ ((2 * (2 * t * 160) + 1) ^ 4 + 1) ^ 5)

/-- The number of pieces which chart an annulus of size `t`. -/
def annulusChartBound (t : ℕ) : ℕ :=
  capBound t * Plane.ringBound (capBound t * (capBound t * 9))

/-- A point outside the interior of a compact convex plane set lies outside every compact set
within that interior. -/
theorem mem_outside_of_subset_interior {D P : Set ℂ} (hD : Convex ℝ D)
    (hPc : IsCompact P) (hP : P ⊆ interior D) {o : ℂ} (ho : o ∈ interior D) {x : ℂ}
    (hx : x ∉ interior D) : x ∈ outside P := by
  obtain ⟨R, hR⟩ := hPc.isBounded.subset_closedBall o
  set ray := (fun s : ℝ => o + s • (x - o)) '' Ici 1
  have hray : IsPreconnected ray :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn
  have hxray : x ∈ ray := ⟨1, self_mem_Ici, by simp⟩
  have hdis : Disjoint ray P := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hsP
    have hs1 : (1 : ℝ) ≤ s := hs
    have hs0 : 0 < s := one_pos.trans_le hs1
    refine hx ?_
    have hmem := hD.interior ho (hP hsP) (a := 1 - 1 / s) (b := 1 / s)
      (by rw [sub_nonneg, div_le_one hs0]; exact hs1) (by positivity) (by ring)
    convert hmem using 1
    rw [smul_add, smul_smul, one_div_mul_cancel hs0.ne', sub_smul, one_smul, one_smul]
    abel
  have hxo : x ≠ o := fun h => hx (h ▸ ho)
  have hn : 0 < ‖x - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hxo)
  set s := max 1 ((R + 1) / ‖x - o‖)
  have hfar : o + s • (x - o) ∉ Metric.closedBall o R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans_le (le_max_left _ _)), not_le]
    have := (div_le_iff₀ hn).1 (le_max_right 1 ((R + 1) / ‖x - o‖))
    linarith
  exact subset_outside_of_isPreconnected hray hdis ⟨s, mem_Ici.2 (le_max_left _ _), rfl⟩
    (compl_closedBall_subset_outside hR hfar) hxray

variable {A : Set (EuclideanSpace ℝ (Fin 3))}

/-- A rim of an annulus is the range of a loop. -/
theorem range_eq_annulusRim (e : A ≃ₜ Circle × unitInterval) (v : unitInterval) :
    range (fun z : Circle => (e.symm (z, v) : EuclideanSpace ℝ (Fin 3))) = annulusRim e v := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(e x).1, by simp only [← show (e x).2 = v from hx, Prod.mk.eta, e.symm_apply_apply]⟩

/-- **The chart of an annulus of space** with polyhedral rims. -/
theorem exists_annulusChart {t : ℕ} (hA : IsPolyhedronWith t A) (e : A ≃ₜ Circle × unitInterval)
    (hR₀ : IsPolyhedronWith t (annulusRim e 0)) (hR₁ : IsPolyhedronWith t (annulusRim e 1)) :
    ∃ Ψ Ψi, IsRingChart (annulusChartBound t) A (annulusRim e 0) (annulusRim e 1) Ψ Ψi := by
  classical
  obtain ⟨b, hst⟩ := exists_isStraightened_cappedAnnulus e hA hR₁
  obtain ⟨B, hBX, h, hi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := hst.exists_complex_basis
  -- the other rim is a loop with few pieces
  let e' := e.trans ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph)
  have he'0 : annulusRim e' 0 = annulusRim e 1 := by
    refine subset_antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩ <;> refine ⟨x, ?_, rfl⟩
    · simpa [e'] using hx
    · simpa [e'] using hx
  have he'1 : annulusRim e' 1 = annulusRim e 0 := by
    refine subset_antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩ <;> refine ⟨x, ?_, rfl⟩
    · simpa [e'] using hx
    · simpa [e'] using hx
  obtain ⟨b', hst'⟩ := exists_isStraightened_cappedAnnulus e' hA (he'1.symm ▸ hR₀)
  obtain ⟨B', hBX', h', hi', hinv', hbij', hrim', -, hic', -, hip'⟩ := hst'.exists_complex_basis
  obtain ⟨τ, hτ, hτc, hτ01, hτi, hτr⟩ := Plane.exists_triangleLoop B'
  set ι := LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  set D := convexHull ℝ (range B)
  set D' := convexHull ℝ (range B')
  have hDc : IsCompact D := (finite_range B).isCompact_convexHull ℝ
  have hfD' : frontier D' ⊆ D' :=
    ((finite_range B').isCompact_convexHull ℝ).isClosed.frontier_subset
  have hτD : MapsTo τ (Icc 0 1) D' := fun s hs => hfD' (hτr ▸ mem_image_of_mem τ hs)
  have hτR : hi' ∘ τ '' Icc 0 1 = ι '' annulusRim e 1 := by
    rw [image_comp, hτr, ← hrim', hinv'.1.image_image' hBX', he'0]
  have hιA : ι '' A ⊆ cappedAnnulus e := subset_union_left
  have hRX : ι '' annulusRim e 1 ⊆ cappedAnnulus e :=
    (image_mono (annulusRim_subset e 1)).trans hιA
  have hτX : MapsTo (hi' ∘ τ) (Icc 0 1) (cappedAnnulus e) := fun s hs =>
    hRX (hτR.subset (mem_image_of_mem _ hs))
  set θ : ℝ → ℂ := h ∘ hi' ∘ τ
  set P := θ '' Icc 0 1
  have hθp : HasPiecesOn (capBound t * (capBound t * 9)) θ (Icc 0 1) :=
    hp.comp (hip'.comp hτ hτD) hτX
  have hθc : ContinuousOn θ (Icc 0 1) := hc.comp (hic'.comp hτc hτD) hτX
  have hθ01 : θ 0 = θ 1 := by simp only [θ, Function.comp_apply, hτ01]
  have hθi : InjOn θ (Ico 0 1) := fun x hx y hy hxy =>
    hτi hx hy (hinv'.2.injOn (hτD (Ico_subset_Icc_self hx)) (hτD (Ico_subset_Icc_self hy))
      (hbij.injOn (hτX (Ico_subset_Icc_self hx)) (hτX (Ico_subset_Icc_self hy)) hxy))
  have hP : P = h '' (ι '' annulusRim e 1) := by rw [← hτR]; exact image_comp h _ _
  have hι : Function.Injective ι := LinearMap.inl_injective
  have hPint : P ⊆ interior D := by
    rw [hP]
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    by_contra hcon
    have hmem : h (ι x) ∈ h '' (ι '' annulusRim e 0) := by
      rw [hrim]
      exact ⟨subset_closure (hbij.mapsTo (hRX ⟨x, ⟨x, hx, rfl⟩, rfl⟩)), hcon⟩
    obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hyx⟩ := hmem
    obtain rfl := Subtype.ext (hι (hbij.injOn (hιA ⟨y, y.2, rfl⟩) (hιA ⟨x, x.2, rfl⟩) hyx))
    exact zero_ne_one ((show (e y).2 = 0 from hy).symm.trans hx)
  -- the rest of the annulus is outside, the open cone inside
  set U := h '' (ι '' (A \ annulusRim e 1))
  set W := h '' (conePoint '' (annulusRim e 1 ×ˢ Ico 0 1))
  have hcapW : conePoint '' (annulusRim e 1 ×ˢ Ico 0 1) ⊆ cappedAnnulus e :=
    (image_mono (prod_mono_right Ico_subset_Icc_self)).trans subset_union_right
  have hne : ∀ a ∈ annulusRim e 1, ∀ c ∈ Ico (0 : ℝ) 1, ∀ x, conePoint (a, c) ≠ ι x := by
    intro a _ c hc x hx
    have := congrArg Prod.snd hx
    simp [conePoint, ι] at this
    linarith [hc.2]
  have hUP : Disjoint U P := by
    rw [hP]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    exact hx.2 (hι (hbij.injOn (hRX ⟨y, hy, rfl⟩) (hιA ⟨x, hx.1, rfl⟩) hyx) ▸ hy)
  have hWP : Disjoint W P := by
    rw [hP]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨⟨a, c⟩, ⟨ha, hc'⟩, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    exact hne a ha c hc' y
      (hbij.injOn (hRX ⟨y, hy, rfl⟩) (hcapW ⟨(a, c), ⟨ha, hc'⟩, rfl⟩) hyx).symm
  have hUc : IsPreconnected U := by
    have hsurj : (fun p : Circle × ℝ => (e.symm (p.1, projIcc 0 1 zero_le_one p.2) :
        EuclideanSpace ℝ (Fin 3))) '' (univ ×ˢ Ico 0 1) = A \ annulusRim e 1 := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨z, c⟩, ⟨-, hc'⟩, rfl⟩
        refine ⟨(e.symm _).2, ?_⟩
        rintro ⟨x, hx, hxe⟩
        rw [mem_ofPred_eq, Subtype.ext hxe, e.apply_symm_apply] at hx
        have := congrArg Subtype.val hx
        rw [projIcc_of_mem _ (Ico_subset_Icc_self hc')] at this
        exact hc'.2.ne this
      · rintro x ⟨hx, hx1⟩
        refine ⟨((e ⟨x, hx⟩).1, ((e ⟨x, hx⟩).2 : ℝ)), ⟨trivial, (e _).2.2.1,
          lt_of_le_of_ne (e _).2.2.2 fun he => hx1 ⟨⟨x, hx⟩, Subtype.ext he, rfl⟩⟩, ?_⟩
        simp
    have hpre : IsPreconnected (ι '' (A \ annulusRim e 1)) := by
      rw [← hsurj, ← image_comp]
      exact (isPreconnected_univ.prod isPreconnected_Ico).image _
        (ι.continuous_of_finiteDimensional.comp (by fun_prop)).continuousOn
    exact hpre.image h (hc.mono ((image_mono sdiff_subset).trans hιA))
  have hWc : IsPreconnected W := by
    refine ((IsPreconnected.prod ?_ isPreconnected_Ico).image conePoint
      continuous_conePoint.continuousOn).image h (hc.mono hcapW)
    rw [← range_eq_annulusRim e 1]
    exact isPreconnected_range (by fun_prop)
  have hDuni : D = U ∪ P ∪ W := by
    refine subset_antisymm ?_ ?_
    · intro y hy
      obtain ⟨x, hx | ⟨⟨a, c⟩, ⟨ha, hc'⟩, rfl⟩, rfl⟩ := hbij.surjOn hy
      · obtain ⟨x, hx', rfl⟩ := hx
        by_cases hx1 : x ∈ annulusRim e 1
        · exact .inl (.inr (hP ▸ mem_image_of_mem h (mem_image_of_mem ι hx1)))
        · exact .inl (.inl ⟨_, ⟨x, ⟨hx', hx1⟩, rfl⟩, rfl⟩)
      · rcases hc'.2.lt_or_eq with hlt | rfl
        · exact .inr ⟨_, ⟨(a, c), ⟨ha, hc'.1, hlt⟩, rfl⟩, rfl⟩
        · refine .inl (.inr (hP ▸ ⟨ι a, mem_image_of_mem ι ha, ?_⟩))
          simp [ι, conePoint]
    · refine union_subset (union_subset ?_ (hPint.trans interior_subset)) ?_
      · exact (hbij.mapsTo.mono_left ((image_mono sdiff_subset).trans hιA)).image_subset
      · exact (hbij.mapsTo.mono_left hcapW).image_subset
  have hPc : IsCompact P := isCompact_Icc.image_of_continuousOn hθc
  have hU₀ : U ⊆ outside P := by
    let x := e.symm (1, 0)
    have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ∈ annulusRim e 0 := ⟨x, by simp [x], rfl⟩
    have hx1 : (x : EuclideanSpace ℝ (Fin 3)) ∉ annulusRim e 1 := by
      rintro ⟨y, hy, hyx⟩
      rw [mem_ofPred_eq, Subtype.ext hyx, e.apply_symm_apply] at hy
      exact zero_ne_one hy
    refine subset_outside_of_isPreconnected hUc hUP
      ⟨ι x, ⟨x, ⟨x.2, hx1⟩, rfl⟩, rfl⟩ ?_
    exact mem_outside_of_subset_interior (convex_convexHull ℝ _) hPc hPint
      (hPint (mem_image_of_mem θ (left_mem_Icc.2 zero_le_one)))
      (hrim.subset (mem_image_of_mem h (mem_image_of_mem ι hx0))).2
  have hPne : (inside P).Nonempty := by
    have hPr : range (fun z : Circle => h (ι (e.symm (z, 1) : EuclideanSpace ℝ (Fin 3)))) = P := by
      rw [hP, ← range_eq_annulusRim, ← range_comp, ← range_comp]
      rfl
    rw [← hPr]
    refine (isConnected_inside_range (hc.comp_continuous (ι.continuous_of_finiteDimensional.comp
      (by fun_prop)) fun z => hιA ⟨_, (e.symm _).2, rfl⟩) fun z w hzw => ?_).nonempty
    exact (Prod.mk.inj (e.symm.injective (Subtype.ext (hι
      (hbij.injOn (hιA ⟨_, (e.symm _).2, rfl⟩) (hιA ⟨_, (e.symm _).2, rfl⟩) hzw))))).1
  have hinD : inside P ⊆ D := fun y hy => by
    by_contra hyD
    exact (disjoint_inside_outside P).le_bot ⟨hy, mem_outside_of_subset_interior
      (convex_convexHull ℝ _) hPc hPint (hPint (mem_image_of_mem θ (left_mem_Icc.2 zero_le_one)))
      fun h => hyD (interior_subset h)⟩
  have hinW : inside P ⊆ W := fun y hy => by
    rcases hDuni.subset (hinD hy) with (h | h) | h
    · exact absurd (hU₀ h) ((disjoint_inside_outside P).le_bot ⟨hy, ·⟩)
    · exact absurd h hy.1
    · exact h
  obtain ⟨w, hw⟩ := hPne
  have hWin : W ⊆ inside P := subset_inside_of_isPreconnected hWc hWP (hinW hw) hw
  have himg : h '' (ι '' A) = D \ inside P := by
    have hsplit : h '' (ι '' A) = U ∪ P := by
      rw [hP, ← image_union, ← image_union, sdiff_union_of_subset (annulusRim_subset e 1)]
    rw [hsplit, hDuni]
    refine subset_antisymm ?_ ?_
    · intro y hy
      refine ⟨.inl hy, fun hyi => ?_⟩
      rcases hy with hy | hy
      · exact (disjoint_inside_outside P).le_bot ⟨hyi, hU₀ hy⟩
      · exact hyi.1 hy
    · rintro y ⟨hy | hy, hyi⟩
      · exact hy
      · exact absurd (hWin hy) hyi
  -- the chart of the triangle with a hole, carried back
  obtain ⟨Ψ, Ψi, hchart⟩ := Plane.exists_ringChart B hθp hθc hθ01 hθi hPint
  rw [← himg] at hchart
  let f : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => (hi z).1
  have hback : ∀ y ∈ h '' (ι '' A), hi y ∈ ι '' A := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hinv.1 (hιA hx)]
  have hleft : ∀ x ∈ A, f (h (ι x)) = x := fun x hx => by
    simp only [f, hinv.1 (hιA ⟨x, hx, rfl⟩)]
    rfl
  have hsubD : h '' (ι '' A) ⊆ D := (hbij.mapsTo.mono_left hιA).image_subset
  have hres := hchart.map (B := A) (f := f) (fi := h ∘ ι) (L := capBound t)
    (continuous_fst.comp_continuousOn (hic.mono hsubD)) ⟨?_, ?_, ?_⟩ ?_
    (((hasPiecesOn_affine
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toAffineMap univ).comp
        (hip.mono_set hsubD) (mapsTo_univ _ _)).mono (one_mul _).le)
    ((hp.comp (hasPiecesOn_affine ι.toAffineMap A)
      fun x hx => hιA ⟨x, hx, rfl⟩).mono (mul_one _).le)
  · refine ⟨f ∘ Ψ, Ψi ∘ (h ∘ ι), ?_⟩
    convert hres using 2
    · rfl
    · rw [← hrim, ← image_comp, ← image_comp]
      exact (EqOn.image_eq_self fun x hx => hleft x (annulusRim_subset e 0 hx)).symm
    · rw [show θ '' Icc 0 1 = P from rfl, hP, ← image_comp, ← image_comp]
      exact (EqOn.image_eq_self fun x hx => hleft x (annulusRim_subset e 1 hx)).symm
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hback y hy
    simp only [f, ← hxy]
    exact hx
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hxy
    rw [hleft x hx, hleft y hy] at hxy
    rw [hxy]
  · exact fun x hx => ⟨h (ι x), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hleft x hx⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only [Function.comp_apply, hleft x hx]

/-- The capping count lies below a tower when the size does. -/
theorem capBound_le {k x t : ℕ} (hx : 10 ≤ x) (ht : t ≤ iteratedExp (k + 1) x) :
    capBound t ≤ iteratedExp (k + 27) x := by
  have h0 : 0 < x := by omega
  have hc : ∀ {j c : ℕ}, c ≤ 1024 → 1 ≤ j → c ≤ iteratedExp j x := fun hc hj =>
    hc.trans ((show 1024 ≤ iteratedExp 1 10 from le_rfl).trans (iteratedExp_le_iteratedExp hj hx))
  have hk : ∀ {i j a : ℕ}, a ≤ iteratedExp i x → i ≤ j → a ≤ iteratedExp j x := fun ha hij =>
    ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have h₁ := iteratedExp_mul_le h0 (iteratedExp_mul_le h0 (hc (c := 2) (by norm_num) (by omega)) ht)
    (hc (c := 160) (by norm_num) (by omega))
  have h₂ : 2 * (2 * t * 160) + 1 ≤ iteratedExp (k + 1 + 2 + 2 + 3) x :=
    iteratedExp_linear_le h0 (hc (by norm_num) (by omega)) h₁ (hc (by norm_num) (by omega))
  have h₃ := iteratedExp_pow_le h0 h₂ (hc (c := 4) (by norm_num) (by omega))
  have h₄ : (2 * (2 * t * 160) + 1) ^ 4 + 1 ≤ iteratedExp (k + 1 + 2 + 2 + 3 + 3 + 3) x := by
    simpa using iteratedExp_linear_le h0 h₃ (hc (c := 1) (by norm_num) (by omega))
      (hc (c := 1) (by norm_num) (by omega))
  have h₅ := iteratedExp_pow_le h0 h₄ (hc (c := 5) (by norm_num) (by omega))
  have h₆ := iteratedExp_pow_le h0 (hc (c := 16) (by norm_num) (by omega)) h₅
  have h₇ := iteratedExp_mul_le h0 (hc (c := 24) (by norm_num) (by omega)) h₆
  exact hk (iteratedExp_pow_le h0 (hc (c := 3) (by norm_num) (by omega)) h₇) (by omega)

/-- The charting count lies below a tower when the size does. -/
theorem annulusChartBound_le {k x t : ℕ} (hx : 10 ≤ x) (ht : t ≤ iteratedExp (k + 1) x) :
    annulusChartBound t ≤ iteratedExp (k + 74) x := by
  have h0 : 0 < x := by omega
  have hc : ∀ {j c : ℕ}, c ≤ 1024 → 1 ≤ j → c ≤ iteratedExp j x := fun hc hj =>
    hc.trans ((show 1024 ≤ iteratedExp 1 10 from le_rfl).trans (iteratedExp_le_iteratedExp hj hx))
  have hk : ∀ {i j a : ℕ}, a ≤ iteratedExp i x → i ≤ j → a ≤ iteratedExp j x := fun ha hij =>
    ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have hK := capBound_le hx ht
  set K := capBound t
  have hKK : K * (K * 9) ≤ iteratedExp (k + 31) x := iteratedExp_mul_le h0
    (hk hK (Nat.le_add_right _ 2)) (iteratedExp_mul_le h0 hK (hc (by norm_num) (by omega)))
  set M := K * (K * 9)
  set L := M + M + 18 with hL
  have hL' : L ≤ iteratedExp (k + 34) x := by
    simpa [hL, two_mul] using iteratedExp_linear_le h0
      (hc (c := 2) (j := k + 31) (by norm_num) (by omega)) hKK
      (hc (c := 18) (by norm_num) (by omega))
  have hL₁ : L + 1 ≤ iteratedExp (k + 37) x := by
    simpa using iteratedExp_linear_le h0 hL' (hc (c := 1) (by norm_num) (by omega))
      (hc (c := 1) (by norm_num) (by omega))
  have h₁ := iteratedExp_pow_le h0 (iteratedExp_mul_le h0 (hc (c := 4) (by norm_num) (by omega))
    hL₁) (hc (c := 2) (by norm_num) (by omega))
  have h₂ := iteratedExp_linear_le h0 (hc (c := 2) (by norm_num) (by omega)) h₁
    (hc (c := 4) (by norm_num) (by omega))
  have hS := iteratedExp_pow_le h0 h₂ (hc (c := 2) (by norm_num) (by omega))
  set S := (2 * (4 * (L + 1)) ^ 2 + 4) ^ 2 with hS'
  have h₃ : 3 * S ^ 4 * (4 * L) ≤ iteratedExp (k + 55) x := hk (iteratedExp_mul_le h0
    (iteratedExp_mul_le h0 (hc (c := 3) (by norm_num) (by omega))
      (iteratedExp_pow_le h0 hS (hc (c := 4) (by norm_num) (by omega))))
    (hk (iteratedExp_mul_le h0 (hc (c := 4) (by norm_num) (by omega)) hL') (by omega))) le_rfl
  set Q := 3 * S ^ 4 * (4 * L) with hQ
  have h₄ := iteratedExp_pow_le h0 (hc (c := 3) (by norm_num) (by omega))
    (iteratedExp_mul_le h0 (hc (c := 2) (by norm_num) (by omega))
      (iteratedExp_pow_le h0 h₃ (hc (c := 2) (by norm_num) (by omega))))
  have h₅ : Plane.ringBound M ≤ iteratedExp (k + 72) x := by
    rw [show Plane.ringBound M = 2 * (3 ^ (2 * Q ^ 2) + Q) from rfl]
    refine hk (iteratedExp_mul_le h0 (hc (j := k + 66) (by norm_num) (by omega)) ?_) (by omega)
    simpa using iteratedExp_linear_le h0 h₄ (hc (c := 1) (by norm_num) (by omega))
      (hk h₃ (by omega))
  exact iteratedExp_mul_le h0 (hk hK (by omega)) h₅

/-- **The map of two annuli** with prescribed values on the rims. -/
theorem exists_annulusMap {t N : ℕ} {A A' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : IsPolyhedronWith t A) (hA' : IsPolyhedronWith t A') (e : A ≃ₜ Circle × unitInterval)
    (hR₀ : IsPolyhedronWith t (Subtype.val '' {x : A | (e x).2 = 0}))
    (hR₁ : IsPolyhedronWith t (Subtype.val '' {x : A | (e x).2 = 1}))
    (Θ : A ≃ₜ A')
    (hg : HasPiecesOn N g (Subtype.val '' {x : A | (e x).2 = 0 ∨ (e x).2 = 1}))
    (hΘ : ∀ x : A, (e x).2 = 0 ∨ (e x).2 = 1 → (Θ x : EuclideanSpace ℝ (Fin 3)) = g x) :
    ∃ φ, HasPiecesOn (iteratedExp 100 (t + N + 10)) φ A ∧ ContinuousOn φ A ∧ BijOn φ A A' ∧
      EqOn φ g (Subtype.val '' {x : A | (e x).2 = 0 ∨ (e x).2 = 1}) := by
  classical
  have hsplit : Subtype.val '' {x : A | (e x).2 = 0 ∨ (e x).2 = 1} =
      annulusRim e 0 ∪ annulusRim e 1 := by
    rw [annulusRim, annulusRim, ← image_union]
    rfl
  rw [hsplit] at hg ⊢
  let Θf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ A then (Θ ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 3)) else 0
  have hΘf : ∀ x : A, Θf x = Θ x := fun x => dif_pos x.2
  have hΘc : ContinuousOn Θf A :=
    continuousOn_iff_continuous_domRestrict.2 ((by fun_prop : Continuous fun x : A =>
      (Θ x : EuclideanSpace ℝ (Fin 3))).congr fun x => (hΘf x).symm)
  have hΘeq : EqOn Θf g (annulusRim e 0 ∪ annulusRim e 1) := by
    rw [← hsplit]
    rintro _ ⟨x, hx, rfl⟩
    rw [hΘf, hΘ x hx]
  have hgc : ContinuousOn g (annulusRim e 0 ∪ annulusRim e 1) :=
    (hΘc.mono (union_subset (annulusRim_subset e 0) (annulusRim_subset e 1))).congr hΘeq.symm
  let e' : A' ≃ₜ Circle × unitInterval := Θ.symm.trans e
  have hrim : ∀ v, v = 0 ∨ v = 1 → annulusRim e' v = g '' annulusRim e v := by
    intro v hv
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := Θ.surjective y
      have hx : (e x).2 = v := by simpa [e'] using hy
      exact ⟨x, ⟨x, hx, rfl⟩, (hΘ x (by rw [hx]; exact hv)).symm⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [← hΘ x (by rw [show (e x).2 = v from hx]; exact hv)]
      exact ⟨Θ x, by simpa [e'] using hx, rfl⟩
  set t' := (6 * N ^ 2 + 128 * t + 2) ^ 12
  have hI₀ : IsPolyhedronWith t' (annulusRim e' 0) := hrim 0 (.inl rfl) ▸ IsPolyhedronWith.image
    (show IsPolyhedronWith t (annulusRim e 0) from hR₀) (hg.mono_set subset_union_left)
    (hgc.mono subset_union_left)
  have hI₁ : IsPolyhedronWith t' (annulusRim e' 1) := hrim 1 (.inr rfl) ▸ IsPolyhedronWith.image
    (show IsPolyhedronWith t (annulusRim e 1) from hR₁) (hg.mono_set subset_union_right)
    (hgc.mono subset_union_right)
  have htt : t ≤ t' := (show t ≤ 6 * N ^ 2 + 128 * t + 2 by omega).trans
    (Nat.le_self_pow (by norm_num) _)
  obtain ⟨Ψ, Ψi, hΨ⟩ := exists_annulusChart hA e hR₀ hR₁
  obtain ⟨Ψ', Ψi', hΨ'⟩ := exists_annulusChart (hA'.mono htt) e' hI₀ hI₁
  rw [hrim 0 (.inl rfl), hrim 1 (.inr rfl)] at hΨ'
  obtain ⟨φ, hφ, hrest⟩ := hΨ.exists_map hΨ' hg hΘc
    (fun x hx => by rw [hΘf ⟨x, hx⟩]; exact (Θ _).2)
    (fun x hx y hy hxy => congrArg Subtype.val (Θ.injective (Subtype.ext
      ((hΘf ⟨x, hx⟩).symm.trans (hxy.trans (hΘf ⟨y, hy⟩))))))
    hΘeq
  refine ⟨φ, hφ.mono ?_, hrest⟩
  -- arithmetic
  set x := t + N + 10
  have hx : 10 ≤ x := Nat.le_add_left _ _
  have h0 : 0 < x := by omega
  have hk : ∀ {i j a : ℕ}, a ≤ iteratedExp i x → i ≤ j → a ≤ iteratedExp j x := fun ha hij =>
    ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have hc : ∀ {j c : ℕ}, c ≤ 1024 → 1 ≤ j → c ≤ iteratedExp j x := fun hc hj =>
    hc.trans ((show 1024 ≤ iteratedExp 1 10 from le_rfl).trans (iteratedExp_le_iteratedExp hj hx))
  have hN : N ≤ iteratedExp 1 x := (show N ≤ x by omega).trans (self_le_iteratedExp 1 x)
  have ht : t ≤ iteratedExp 1 x := (show t ≤ x by omega).trans (self_le_iteratedExp 1 x)
  have h₁ : 6 * N ^ 2 ≤ iteratedExp 6 x := iteratedExp_mul_le h0 (hc (by norm_num) (by omega))
    (iteratedExp_pow_le h0 hN (hc (c := 2) (by norm_num) le_rfl))
  have h₂ : 128 * t + 2 ≤ iteratedExp 4 x :=
    iteratedExp_linear_le h0 (hc (by norm_num) le_rfl) ht (hc (by norm_num) le_rfl)
  have h₃ : 6 * N ^ 2 + 128 * t + 2 ≤ iteratedExp 9 x := by
    simpa [add_assoc] using iteratedExp_linear_le h0 h₁ (hc (c := 1) (by norm_num) (by omega))
      (hk h₂ (by omega))
  have ht' : t' ≤ iteratedExp (11 + 1) x :=
    iteratedExp_pow_le h0 h₃ (hc (by norm_num) (by omega))
  have hK' := annulusChartBound_le hx ht'
  have hK := annulusChartBound_le hx (k := 11) (t := t) (hk ht (by omega))
  set K := annulusChartBound t
  set K' := annulusChartBound t'
  have h₄ : K' * (N * K) ≤ iteratedExp 89 x := iteratedExp_mul_le h0 (hk hK' (by omega))
    (iteratedExp_mul_le h0 (hk hN (by omega)) hK)
  have h₅ : 4 * (K' * (N * K)) + 4 * (K' * (N * K)) ≤ iteratedExp 91 x := by
    rw [← two_mul, ← mul_assoc]
    exact hk (iteratedExp_mul_le h0 (hc (by norm_num) (by omega)) h₄) (by omega)
  exact hk (iteratedExp_mul_le h0 (iteratedExp_mul_le h0 (hk hK' (by omega))
    (iteratedExp_mul_le h0 (hc (j := 91) (by norm_num) (by omega)) h₅))
    (hk hK (by omega))) (by omega)

end LowDimensionalTopology.Tower
