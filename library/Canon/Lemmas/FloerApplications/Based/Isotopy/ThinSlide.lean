/-
Slides of based diagrams from thin slides off a witness at the basepoints.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.Manifold3.Handlebody

/-!
# Slides from thin slides

A slide has a frame that avoids a neighbourhood of the basepoints.  Fingers of the lower circles
into this neighbourhood have tips that are a witness against every family that avoids it, so
against the circles before the slide and against the thin families.  Squeezed off the arc of the
slide and off the limits of the crossings of the cores and the thin family, they keep this
witness.  So a relation holds for some position of each slide as soon as it
holds from one thin family to the circles before the slide in this situation.

## Main definitions

* `FarFloer.Based.Isotopy.IsThinSlideInvariant`: one thin family is related.

## Main results

* `FarFloer.Based.Isotopy.exists_witnessed_off_arc`: the lower circles.
* `FarFloer.Based.Isotopy.isSlideInvariant_of_thin`: slides from thin slides.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness disjoint_of_isotopy isSmoothCircleIsotopy_mono
  exists_fingers_isCircleWitness exists_cutFamily_of_circles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open scoped Manifold ContDiff

namespace FarFloer.Based.Isotopy

/-- `R` holds from some thin family to the circles before a slide, when the frame avoids the
basepoints, the other family misses the arc and the corners of the thin slide and a finite set in
the avoided set is its witness against every family that misses this set. -/
def IsThinSlideInvariant (R : BasedDiagram → BasedDiagram → Prop) : Prop :=
  ∀ (D : BasedDiagram) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve)
    (T : Set D.Surface), range D.w ⊆ K → T.Finite → T ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    (∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η)) →
    (∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
      IsCircleWitness (range D.w) T a c) →
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η) (hc : IsDiagramFamily D (thinFamily B ν η))
      (hac : CurveFamily.Crosses a (thinFamily B ν η)),
      R (withCircles ha hc hac) (withCircles ha hcore hx)

variable {D : BasedDiagram} {K : Set D.Surface}

/-- **The lower circles off the arc with a witness in `K`.**  They are isotopic, off the
basepoints, to circles that cross the cores and miss the arc and the corners of the thin slide,
and that have finitely many points of `K` as a witness against every family that misses `K`. -/
theorem exists_witnessed_off_arc (B : SlideFrame D.Surface D.d K) {U : Set D.Surface}
    (hU : IsOpen U) (hwU : range D.w ⊆ U) (hUK : U ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) :
    ∃ (a : Fin D.d → Circle → D.Surface) (T : Set D.Surface), IsDiagramFamily D a ∧
      IsSmoothCircleIsotopy (range D.w) D.lower a ∧ CurveFamily.Crosses a B.coreCurve ∧
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) ∧
      Disjoint (thinCorners B) (circleSet a) ∧ T.Finite ∧ T ⊆ K ∧
      ∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
        IsCircleWitness (range D.w) T a c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have hlow := isDiagramFamily_lower D
  obtain ⟨a₁, T, hT, hTU, -, hTa, hiso₁, hemb₁, hdis₁, hwit⟩ := exists_fingers_isCircleWitness
    subset_rfl (finite_range D.w) hlow.isSmoothEmbedding hlow.disjoint
    (disjoint_left.2 fun _ ⟨k, hk⟩ h => hlow.w_notMem k (hk ▸ h)) hlow.exists_mem hU hwU
  set Z : Set D.Surface := range D.w ∪ T with hZdef
  have hZ : IsClosed Z := ((finite_range D.w).union hT).isClosed
  have hZK : Z ⊆ K := union_subset (hwU.trans hUK) (hTU.trans hUK)
  have ha₁Z : Disjoint Z (circleSet a₁) :=
    disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, hTa⟩
  -- off the arc
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hemb₁ hdis₁
  have hFu : F.union = circleSet a₁ := iUnion_congr hF
  obtain ⟨V, W, Φ, -, hsegV, hVW, hVc, hWN, hdisV⟩ :=
    FarFloer.Signs.exists_ambientIsotopy_off_segment B.isDisc B.isOpen_window
      (FarFloer.Signs.segment_subset_window B) B.window_subset (hFu ▸ F.isClosed_union)
      (hFu ▸ F.dense_compl_union)
  have hfix : Z ⊆ (B.chart '' W)ᶜ := fun x hx hxW =>
    disjoint_left.1 B.disjoint_avoid (image_mono hWN hxW) (hZK hx)
  set a₂ : Fin D.d → Circle → D.Surface := fun i u => Φ.map 1 (a₁ i u) with ha₂
  have hdis₂ : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => Φ.map t (a₁ i u))
      (range fun u => Φ.map t (a₁ j u)) := fun t i j hij => by
    simp only [range_comp' (Φ.map t)]
    exact disjoint_image_of_injective (Φ.map t).injective (hdis₁ hij)
  have hiso₂ : IsSmoothCircleIsotopy Z a₁ a₂ := by
    refine ⟨fun i p => Φ.map p.1 (a₁ i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hemb₁ i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [Φ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨(hemb₁ i).diffeomorph_comp (Φ.map t), disjoint_left.2 ?_⟩,
        hdis₂ t⟩⟩
    rintro _ ⟨u, rfl⟩ hP
    have := (Φ.map t).injective (Φ.map_eq_self t _ (hfix hP))
    exact disjoint_left.1 ha₁Z (this ▸ hP) (mem_iUnion.2 ⟨i, u, rfl⟩)
  -- general position off the arc
  set Z' := Z ∪ B.chart '' closure V with hZ'
  have hVwin : closure V ⊆ B.window := hVW.trans hWN
  have hZ'c : IsClosed Z' := hZ.union (hVc.image_of_continuousOn
    (B.isDisc.contMDiffOn.continuousOn.mono (hVwin.trans B.window_subset))).isClosed
  have himg : circleSet a₂ = Φ.map 1 '' circleSet a₁ := by
    simp only [circleSet, image_iUnion, ha₂, range_comp' (Φ.map 1)]
  have ha₂Z : ∀ i, Disjoint (range (a₂ i)) Z' := fun i => by
    refine ((disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₂, ?_⟩).mono_right
      (subset_iUnion (fun i => range (a₂ i)) i)).symm
    rw [himg]
    exact hdisV
  -- the corners are read as constant curves
  have : Finite (thinCorners B) := FarFloer.Signs.finite_thinCorners.to_subtype
  obtain ⟨a, -, hemb, hdis, -, hiso₃, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    (fun i => (hemb₁ i).diffeomorph_comp (Φ.map 1)) (hdis₂ 1) hZ'c ha₂Z
    (b := Sum.elim B.coreCurve fun p : thinCorners B => fun _ => p.1) fun j => by
      rcases j with j | p
      exacts [(hcore.isSmoothEmbedding j).contMDiff, contMDiff_const]
  have hiso₂₃ : IsSmoothCircleIsotopy Z a₁ a :=
    MOV.isSmoothCircleIsotopy_trans hiso₂ (isSmoothCircleIsotopy_mono hiso₃ subset_union_left)
  have hiso : IsSmoothCircleIsotopy (range D.w) D.lower a :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂₃ subset_union_left)
  refine ⟨a, T, hlow.move (finite_range D.w).isClosed subset_rfl hiso hemb hdis, hiso,
    fun i j => hcr i (.inl j),
    (disjoint_of_isotopy hiso₃).mono_left
      ((image_mono (hsegV.trans subset_closure)).trans subset_union_right),
    disjoint_left.2 fun p hp hpa => ?_, hT, hTU.trans hUK, fun c hc hcK => ?_⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hpa
    exact hcr i (.inr ⟨p, hp⟩) u 1 hu (by simp [HeegaardFloer.velocity, deriv_const])
  exact ((hwit c hc.isSmoothEmbedding hc.disjoint (hcK.mono_left hUK) hc.exists_mem).symm.move
    hZ subset_rfl hiso₂₃).symm

/-- **Slides from thin slides.** -/
theorem isSlideInvariant_of_thin {R : BasedDiagram → BasedDiagram → Prop} (hR : IsMoveRelation R)
    (hthin : IsThinSlideInvariant R) : IsSlideInvariant R := by
  intro D b hb _ _ _ hs
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd, hPw, hPb, hABC⟩ := hs
  -- a closed neighbourhood of the basepoints off the slide
  set X : Set D.Surface := P '' discWithHoles 2 ∪ circleSet b ∪ circleSet D.upper with hXdef
  have hXc : IsClosed X := by
    refine (IsClosed.union ?_ ?_).union ?_
    · exact ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
        (hP.continuousOn.mono hsub)).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hb.isSmoothEmbedding k).contMDiff.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (D.upper_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hwX : range D.w ⊆ Xᶜ := by
    rintro _ ⟨k, rfl⟩ ((h | h) | h)
    exacts [disjoint_left.1 hPw h (mem_range_self k), hb.w_notMem k h,
      (isDiagramFamily_upper D).w_notMem k h]
  obtain ⟨O, hO, hwO, hOX⟩ := normal_exists_closure_subset (finite_range D.w).isClosed
    hXc.isOpen_compl hwX
  set K := closure O with hKdef
  have hwK : range D.w ⊆ K := hwO.trans subset_closure
  have hbK : ∀ k, Disjoint (range (b k)) K := fun k => disjoint_left.2 fun x hx hxK =>
    hOX hxK (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hx⟩)))
  have hs' : IsSmoothHandleslide K b D.upper :=
    ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd,
      disjoint_left.2 fun x hx hxK => hOX hxK (Or.inl (Or.inl hx)), hPb, hABC⟩
  obtain ⟨B, π, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame isClosed_closure
    hb.isSmoothEmbedding hb.disjoint hbK hs'
  have hrange : range (range ∘ B.coreCurve) = range (range ∘ b) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hset : circleSet B.coreCurve = circleSet b := circleSet_eq_of_range hrange
  have hcore : IsDiagramFamily D B.coreCurve :=
    ⟨fun k => by rw [hB]; exact hb.isSmoothEmbedding _,
      fun k l h => by rw [hB]; exact hb.disjoint (π.injective.ne h),
      fun k => by rw [hset]; exact hb.w_notMem k, by rw [hset]; exact hb.component⟩
  have hcK : ∀ {c : Fin D.d → Circle → D.Surface}, (∀ k, Disjoint (range (c k)) K) →
      Disjoint K (circleSet c) := fun h => disjoint_iUnion_right.2 fun k => (h k).symm
  -- the thin families
  have hthinFam : ∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η) := fun ν η H =>
    (isDiagramFamily_upper D).move (finite_range D.w).isClosed subset_rfl
      (isSmoothCircleIsotopy_mono
        (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H hslid hupper) hwK)
      (fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).1)
      (FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨a, T, ha, hia, hx, harc, hcorners, hT, hTK, hwit⟩ :=
    exists_witnessed_off_arc B hO hwO subset_closure hcore
  obtain ⟨ν, η, H, hc, hac, hrel⟩ := hthin D K B a ha hcore hx T hwK hT hTK harc hcorners hthinFam
    hwit
  have hcK' : Disjoint K (circleSet (thinFamily B ν η)) :=
    hcK fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).2
  have hab : CurveFamily.Crosses a b := fun k l s t h => by
    simpa [hB] using hx k (π.symm l) s t (by simpa [hB] using h)
  have hadm := isAdmissible_withCircles ha hb hab (hwit b hb (hcK hbK))
  have hcoreK : Disjoint K (circleSet B.coreCurve) := hset ▸ hcK hbK
  exact ⟨a, thinFamily B ν η, ha, hc, hac, hab, hia,
    isSmoothCircleIsotopy_mono (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H hslid hupper)
      hwK,
    hadm, isAdmissible_withCircles ha hc hac (hwit _ hc hcK'),
    hR.trans hrel (hR.of_range_eq rfl hrange.symm
      (isAdmissible_withCircles ha hcore hx (hwit _ hcore hcoreK)) hadm)⟩

end FarFloer.Based.Isotopy

end
