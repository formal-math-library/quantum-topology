/-
Handleslides of marked diagrams from isotopies, thin slides and the interchange of the families.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinSlide
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Handleslides of marked diagrams

A handleslide between admissible diagrams with further points is an isotopy, a thin slide and an
isotopy, up to a biholomorphism and the interchange of the two families.  All of them avoid the
basepoints and the further points.  The lower circles get fingers to the basepoints first, with tips
that are a witness for both sides of the thin slide.  So a relation of marked diagrams that can be
traced through isotopies and holds for one thin slide in this situation holds for handleslides.

## Main definitions

* `ComparisonTheorems.HatHomology.IsThinSlideInvariant`: one thin slide is related.

## Main results

* `ComparisonTheorems.HatHomology.exists_witnessed_off_arc`: the lower circles.
* `ComparisonTheorems.HatHomology.rel_of_isHandleslide`: handleslides.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

/-- `R` holds from some thin family to the circles before a slide, when the frame avoids the marked
points, the other family misses them, the arc and the corners of the thin slide, and a finite set in
the avoided set is its witness against every family that misses this set. -/
def IsThinSlideInvariant (R : MarkedDiagram → MarkedDiagram → Prop) : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve)
    (T : Set D.Surface), range D.w ∪ (z : Set D.Surface) ⊆ K → T.Finite → T ⊆ K →
    (∀ p ∈ z, p ∉ circleSet a) →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    (∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η)) →
    (∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
      IsCircleWitness (range D.w) T a c) →
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η) (hc : IsDiagramFamily D (thinFamily B ν η))
      (hac : CurveFamily.Crosses a (thinFamily B ν η)),
      R ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hcore hx, z⟩

variable {D : PointedDiagram} {z : Finset D.Surface} {K : Set D.Surface}

/-- **The lower circles off the arc with a witness in `K`.**  They are isotopic, off the marked
points, to circles that cross the cores and miss the arc and the corners of the thin slide,
and that have finitely many points of `K` as a witness against every family that misses `K`. -/
theorem exists_witnessed_off_arc (B : SlideFrame D.Surface D.d K) {U : Set D.Surface}
    (hU : IsOpen U) (hwU : range D.w ∪ (z : Set D.Surface) ⊆ U) (hUK : U ⊆ K)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower) (hcore : IsDiagramFamily D B.coreCurve) :
    ∃ (a : Fin D.d → Circle → D.Surface) (T : Set D.Surface), IsDiagramFamily D a ∧
      IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.lower a ∧
      CurveFamily.Crosses a B.coreCurve ∧
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) ∧
      Disjoint (thinCorners B) (circleSet a) ∧ T.Finite ∧ T ⊆ K ∧
      ∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
        IsCircleWitness (range D.w) T a c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have hlow := isDiagramFamily_lower D
  set P : Set D.Surface := range D.w ∪ (z : Set D.Surface) with hP
  have hPf : P.Finite := (finite_range D.w).union z.finite_toSet
  have hwP : range D.w ⊆ P := subset_union_left
  have hPl : Disjoint P (circleSet D.lower) := by
    refine disjoint_left.2 ?_
    rintro p (⟨k, rfl⟩ | hp)
    exacts [hlow.w_notMem k, hz p hp]
  obtain ⟨a₁, T, hT, hTU, -, hTa, hiso₁, hemb₁, hdis₁, hwit⟩ := exists_fingers_isCircleWitness
    hwP hPf hlow.isSmoothEmbedding hlow.disjoint hPl hlow.exists_mem hU (hwP.trans hwU)
  set Z : Set D.Surface := P ∪ T with hZdef
  have hZ : IsClosed Z := (hPf.union hT).isClosed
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
  have hiso : IsSmoothCircleIsotopy P D.lower a :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂₃ subset_union_left)
  refine ⟨a, T, hlow.move hPf.isClosed hwP hiso hemb hdis, hiso,
    fun i j => hcr i (.inl j),
    (disjoint_of_isotopy hiso₃).mono_left
      ((image_mono (hsegV.trans subset_closure)).trans subset_union_right),
    disjoint_left.2 fun p hp hpa => ?_, hT, hTU.trans hUK, fun c hc hcK => ?_⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hpa
    exact hcr i (.inr ⟨p, hp⟩) u 1 hu (by simp [HeegaardFloer.velocity, deriv_const])
  exact ((hwit c hc.isSmoothEmbedding hc.disjoint (hcK.mono_left hUK) hc.exists_mem).symm.move
    hZ (union_subset_union_left T hwP) hiso₂₃).symm

/-- Families of circles of a diagram are carried along biholomorphisms. -/
theorem isDiagramFamily_map {E D : PointedDiagram} (e : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface)
    (hw : e '' range E.w = range D.w) (hd : D.d = E.d) {c : Fin E.d → Circle → E.Surface}
    (hc : IsDiagramFamily E c) : IsDiagramFamily D fun i => e ∘ c (Fin.cast hd i) := by
  have hset : circleSet (fun i => e ∘ c (Fin.cast hd i)) = e '' circleSet c := by
    simp only [circleSet, image_iUnion, ← range_comp]
    exact (finCongr hd).surjective.iUnion_comp fun i => range (e ∘ c i)
  have hinj : Injective e := e.injective
  refine ⟨fun i => (hc.isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e),
    fun i j hij => ?_, fun k hk => ?_, fun p hp => ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective hinj (hc.disjoint fun h => hij (Fin.cast_injective _ h))
  · obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hw.ge (mem_range_self k)
    rw [hset, ← hl, hinj.mem_set_image] at hk
    exact hc.w_notMem l hk
  · obtain ⟨x, rfl⟩ : ∃ x, e x = p := e.surjective p
    rw [hset, hinj.mem_set_image] at hp
    have himg : connectedComponentIn (circleSet fun i => e ∘ c (Fin.cast hd i))ᶜ (e x) =
        e '' connectedComponentIn (circleSet c)ᶜ x := by
      rw [hset, ← image_compl_eq (show Bijective e from e.bijective)]
      exact (e.toHomeomorph.image_connectedComponentIn hp).symm
    obtain ⟨l, hl, huniq⟩ := hc.component x hp
    obtain ⟨k, hk⟩ := hw.le (mem_image_of_mem e (mem_range_self l))
    rw [himg]
    refine ⟨k, ⟨_, hl, hk.symm⟩, fun k' ⟨y, hy, hye⟩ => D.w_injective ?_⟩
    obtain ⟨_, ⟨l', rfl⟩, hl'⟩ := hw.ge (mem_range_self k')
    obtain rfl : y = E.w l' := hinj (hye.trans hl'.symm)
    rw [← hl', hk, huniq l' hy]

variable {R : MarkedDiagram → MarkedDiagram → Prop} (hR : IsMoveRelation R)
  (hiso : ∀ {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface},
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible → D'.IsAdmissible →
    D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) → R ⟨D, z⟩ ⟨D', z'⟩)
  (hthin : IsThinSlideInvariant R)
include hR hiso hthin

/-- **A slide of an upper circle** keeps a relation that is kept by isotopies and thin slides. -/
theorem rel_of_upperSlide {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hz' : ∀ p ∈ z', ∀ i, p ∉ range (D'.lower i) ∪ range (D'.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hw : e '' range D.w = range D'.w) (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
      D'.upper) : R ⟨D, z⟩ ⟨D', z'⟩ := by
  have hinj : Injective e := e.injective
  have hd : D'.d = D.d := (MOV.d_eq_of_equiv e.toHomeomorph hw).symm
  set A := range D'.w ∪ (z' : Set D'.Surface) with hA
  have hAf : A.Finite := (finite_range D'.w).union z'.finite_toSet
  -- the upper circles before the slide
  set b : Fin D'.d → Circle → D'.Surface := fun i => e ∘ D.upper (Fin.cast hd i) with hbdef
  have hb : IsDiagramFamily D' b := isDiagramFamily_map e hw hd (isDiagramFamily_upper D)
  have hbrange : range (fun i => range (e ∘ D.upper i)) = range (range ∘ b) :=
    ((finCongr hd).surjective.range_comp fun i => range (e ∘ D.upper i)).symm
  have hs : IsSmoothHandleslide A b D'.upper := by
    have key : ∀ {n m : ℕ} (h : m = n) {γ : Fin n → Circle → D'.Surface},
        IsSmoothHandleslide A γ D'.upper →
          IsSmoothHandleslide A (fun i => γ (Fin.cast h i)) D'.upper := by
      rintro n _ rfl γ h
      exact h
    exact key hd hu
  have hAb : Disjoint A (circleSet b) := by
    refine disjoint_left.2 ?_
    rintro p (⟨k, rfl⟩ | hp) h
    · exact hb.w_notMem k h
    · obtain ⟨q, hq, rfl⟩ := hez.ge hp
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact hz q hq (Fin.cast hd i) (Or.inr ⟨u, hinj hu⟩)
  have hAu : Disjoint A (circleSet D'.upper) := by
    refine disjoint_left.2 ?_
    rintro p (⟨k, rfl⟩ | hp) h
    · exact (isDiagramFamily_upper D').w_notMem k h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hz' p hp i (Or.inr hi)
  have hAl : ∀ p ∈ z', p ∉ circleSet D'.lower := fun p hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hz' p hp i (Or.inl hi)
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hPinj, hP, hPd, hPA, hPb, hABC⟩ := hs
  -- a closed neighbourhood of the marked points off the slide
  set X : Set D'.Surface := P '' discWithHoles 2 ∪ circleSet b ∪ circleSet D'.upper with hXdef
  have hXc : IsClosed X := by
    refine (IsClosed.union ?_ ?_).union ?_
    · exact ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
        (hP.continuousOn.mono hsub)).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hb.isSmoothEmbedding k).contMDiff.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (D'.upper_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hAX : A ⊆ Xᶜ := fun p hp h => by
    rcases h with (h | h) | h
    exacts [disjoint_left.1 hPA h hp, disjoint_left.1 hAb hp h, disjoint_left.1 hAu hp h]
  obtain ⟨O, hO, hAO, hOX⟩ := normal_exists_closure_subset hAf.isClosed hXc.isOpen_compl hAX
  set K := closure O with hKdef
  have hAK : A ⊆ K := hAO.trans subset_closure
  have hbK : ∀ k, Disjoint (range (b k)) K := fun k => disjoint_left.2 fun x hx hxK =>
    hOX hxK (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hx⟩)))
  have hs' : IsSmoothHandleslide K b D'.upper :=
    ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hPinj, hP, hPd,
      disjoint_left.2 fun x hx hxK => hOX hxK (Or.inl (Or.inl hx)), hPb, hABC⟩
  obtain ⟨B, π, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame isClosed_closure
    hb.isSmoothEmbedding hb.disjoint hbK hs'
  have hrange : range (range ∘ B.coreCurve) = range (range ∘ b) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hset : circleSet B.coreCurve = circleSet b := by
    simpa [circleSet, sUnion_range] using congrArg sUnion hrange
  have hcore : IsDiagramFamily D' B.coreCurve :=
    ⟨fun k => by rw [hB]; exact hb.isSmoothEmbedding _,
      fun k l h => by rw [hB]; exact hb.disjoint (π.injective.ne h),
      fun k => by rw [hset]; exact hb.w_notMem k, by rw [hset]; exact hb.component⟩
  have hcK : ∀ {c : Fin D'.d → Circle → D'.Surface}, (∀ k, Disjoint (range (c k)) K) →
      Disjoint K (circleSet c) := fun h => disjoint_iUnion_right.2 fun k => (h k).symm
  have hcoreK : Disjoint K (circleSet B.coreCurve) := hset ▸ hcK hbK
  -- the thin families
  have hthinIso : ∀ {ν η}, IsThinParam B ν η →
      IsSmoothCircleIsotopy A D'.upper (thinFamily B ν η) := fun H =>
    isSmoothCircleIsotopy_mono (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H hslid hupper) hAK
  have hthinFam : ∀ ν η, IsThinParam B ν η → IsDiagramFamily D' (thinFamily B ν η) := fun ν η H =>
    (isDiagramFamily_upper D').move hAf.isClosed subset_union_left (hthinIso H)
      (fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).1)
      (FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨a, T, ha, hia, hx, harc, hcorners, hT, hTK, hwit⟩ :=
    exists_witnessed_off_arc (z := z') B hO hAO subset_closure hAl hcore
  obtain ⟨ν, η, H, hc, hac, hrel⟩ := hthin D' z' K B a ha hcore hx T hAK hT hTK
    (fun p hp => disjoint_left.1 (disjoint_of_isotopy hia) (Or.inr hp)) harc hcorners hthinFam hwit
  have hthinK : Disjoint K (circleSet (thinFamily B ν η)) :=
    hcK fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).2
  have hadm₀ := isAdmissible_withCircles ha hcore hx (hwit _ hcore hcoreK)
  have hadm₁ := isAdmissible_withCircles ha hc hac (hwit _ hc hthinK)
  -- isotopy, thin slide, isotopy
  have hconst : IsSmoothCircleIsotopy A B.coreCurve B.coreCurve :=
    ⟨fun i p => B.coreCurve i p.2, fun i => (hcore.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨hcore.isSmoothEmbedding i,
        (hcoreK.mono_left hAK).symm.mono_left (subset_iUnion (fun i => range (B.coreCurve i)) i)⟩,
        hcore.disjoint⟩⟩
  have h₁ : R ⟨D, z⟩ ⟨withCircles ha hcore hx, z'⟩ := hiso hz hD hadm₀
    ⟨e, hw, hez, HS.isSmoothCircleIsotopy_lower_of_slide e hl hia,
      HS.isSmoothCircleIsotopy_of_range_eq_left hconst (hbrange.trans hrange.symm) hcore.disjoint
        fun i j hij => by
          simp only [range_comp]
          exact disjoint_image_of_injective hinj (D.upper_disjoint hij)⟩
  have h₂ : R ⟨D', z'⟩ ⟨withCircles ha hc hac, z'⟩ := hiso hz' hD' hadm₁
    ⟨Diffeomorph.refl 𝓘(ℂ) D'.Surface ∞, image_id _, image_id _, hia, hthinIso H⟩
  exact hR.trans h₁ (hR.trans (hR.symm hrel) (hR.symm h₂))

/-- **Handleslides** keep a relation that is kept by isotopies, thin slides and the interchange of
the families. -/
theorem rel_of_isHandleslide {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hz' : ∀ p ∈ z', ∀ i, p ∉ range (D'.lower i) ∪ range (D'.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface)) : R ⟨D, z⟩ ⟨D', z'⟩ := by
  obtain ⟨e, hw, hez, ⟨hl, hu⟩ | ⟨hu, hl⟩⟩ := h
  · exact rel_of_upperSlide hR hiso hthin hz hz' hD hD' e hw hez hl hu
  · exact hR.dual (rel_of_upperSlide hR hiso hthin (D := Duality.dual D) (D' := Duality.dual D')
      (fun p hp i h => hz p hp i h.symm) (fun p hp i h => hz' p hp i h.symm)
      (Duality.isAdmissible_dual D hD) (Duality.isAdmissible_dual D' hD') e hw hez hu hl)

end ComparisonTheorems.HatHomology

end
