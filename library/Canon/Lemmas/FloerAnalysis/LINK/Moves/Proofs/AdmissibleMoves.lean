/-
Moves and free stabilisations of numbered diagrams between admissible members of isotopy classes.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDiffeo
import Canon.Lemmas.FloerAnalysis.INV.MoveLift
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.IsotopyClass
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StabilisationModels
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepValidity
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# Moves between admissible members of isotopy classes

A handleslide, a stabilisation or a free stabilisation of numbered diagrams is, up to isotopies and
diffeomorphisms which keep the numbers, one between admissible diagrams: the family which does not
slide is pushed by fingers to cross both families of the slide, and the disc in which a diagram is
stabilised is shrunk off the isotopy which makes it admissible.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsHandleslide.exists_isAdmissible`: handleslides.
* `FloerAnalysis.Link.LinkPointed.IsStabilisation.exists_isAdmissible`: stabilisations.
* `FloerAnalysis.Link.LinkPointed.IsFreeStep.exists_isAdmissible`: free stabilisations.
-/

open Set Function Metric Manifold3 Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open HeegaardFloer (AngleTorus)
open HeegaardFloer.CurveFamily (Crosses)
open INV (IsPointedFamily)
open Stab (oldMap newMap torusCoordinates modelCircles torusLower torusUpper)

/-- A handleslide is one from the renumbered family. -/
theorem isSmoothHandleslide_cast {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S}
    {n n' m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S} (hn : n' = n)
    (h : IsSmoothHandleslide A γ γ') :
    IsSmoothHandleslide A (fun i => γ (finCongr hn i)) γ' := by
  subst hn
  exact h

/-- An isotopy off a coordinate disc and marked points is one of the model in that disc, its new
circle standing still. -/
theorem isSmoothCircleIsotopy_modelCircles {D : PointedDiagram}
    {c : BoundaryCoordinates D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    {W : Set D.Surface} {γ γ' : Fin D.d → Circle → D.Surface}
    (h : IsSmoothCircleIsotopy (W ∪ (c.coord 0).source) γ γ') (hW : Disjoint W (c.coord 0).source)
    {δ : Circle → AngleTorus} (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    (hδi : Injective δ) (hδs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ))
    (hδv : ∀ s, HeegaardFloer.velocity δ s ≠ 0) :
    IsSmoothCircleIsotopy (oldMap c '' W) (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  set s : ℝ → ℝ := Real.smoothTransition with hs
  have hsI : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsrc : ∀ t i u, F i (s t, u) ∈ (oldMap c).source := fun t i u => by
    rw [Stab.oldMap_source]
    exact Stab.notMem_small_disc c fun hx =>
      disjoint_left.1 ((ht _ (hsI t)).1 i).2 ⟨u, rfl⟩ (Or.inr hx)
  have hemb : ∀ t, ∀ i : Fin (D.d + 1), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (modelCircles D c (fun a u => F a (s t, u)) δ i) := fun t =>
    Stab.isSmoothEmbedding_modelCircles hc (hsrc t) (fun i => ((ht _ (hsI t)).1 i).1) hδ hδi hδs hδv
  have hend : ∀ (t : ℝ) (β : Fin D.d → Circle → D.Surface),
      (range fun i => range fun u => F i (s t, u)) = range (range ∘ β) →
      (range fun i => range (modelCircles D c (fun a u => F a (s t, u)) δ i)) =
        range (range ∘ modelCircles D c β δ) := fun t β hβ => by
    have hsn : ∀ β : Fin D.d → Circle → D.Surface, range (range ∘ modelCircles D c β δ) =
        insert (range (newMap c ∘ δ)) (image (oldMap c) '' range (range ∘ β)) := fun β => by
      rw [modelCircles, Fin.comp_snoc, Fin.range_snoc, ← range_comp]
      exact congrArg (insert _) (congrArg range (funext fun i => range_comp _ _))
    rw [show (range fun i => range (modelCircles D c (fun a u => F a (s t, u)) δ i)) =
      range (range ∘ modelCircles D c (fun a u => F a (s t, u)) δ) from rfl, hsn, hsn, ← hβ]
    rfl
  refine ⟨fun i p => modelCircles D c (fun a u => F a (s p.1, u)) δ i p.2, fun i => ?_, ?_, ?_,
    fun t _ => ⟨fun i => ⟨hemb t i, disjoint_left.2 ?_⟩,
      Stab.disjoint_modelCircles hc (hsrc t) (ht _ (hsI t)).2 hδ⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      have h := (hemb 0 (Fin.last _)).contMDiff
      simp only [modelCircles, Fin.snoc_last] at h ⊢
      exact h.comp contMDiff_snd
    | cast i =>
      simp only [modelCircles, Fin.snoc_castSucc]
      exact (Stab.contMDiffOn_real (Stab.contMDiffOn_oldMap c).1).comp_contMDiff
        ((hF i).comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)) fun p => hsrc p.1 i p.2
  · exact hend 0 γ (by simpa [hs] using h0)
  · exact hend 1 γ' (by simpa [hs] using h1)
  · rintro _ ⟨u, rfl⟩ ⟨x, hx, hxu⟩
    have hxs : x ∈ (oldMap c).source := by
      rw [Stab.oldMap_source]
      exact Stab.notMem_small_disc c fun hxc => disjoint_left.1 hW hx hxc
    revert hxu
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [modelCircles, Fin.snoc_last]
      intro hxu
      exact Stab.oldMap_notMem_newMap_image c hxs
        (disjoint_right.2 (forall_mem_range.2 hδ)) hc ⟨δ u, mem_range_self u, hxu.symm⟩
    · simp only [modelCircles, Fin.snoc_castSucc]
      intro hxu
      exact disjoint_left.1 ((ht _ (hsI t)).1 i).2 ⟨u, rfl⟩
        (Or.inl (show F i (s t, u) ∈ W by
          rw [← (oldMap c).injOn hxs (hsrc t i u) hxu]
          exact hx))

namespace LinkPointed

variable {k : ℕ} {P Q : LinkPointed k}

/-- A stabilisation of an admissible numbered diagram is admissible. -/
theorem IsStabilisation.isAdmissible (h : P.IsStabilisation Q) (hP : P.D.IsAdmissible) :
    Q.D.IsAdmissible := by
  obtain ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
  exact PointedDiagram.IsStabilisation.isAdmissible (z := range P.z) (z' := range Q.z)
    ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm.image_range_w, hm.image_range_z⟩ hP

/-- Isotopies pass to the interchanged diagrams. -/
theorem IsIsotopic.dual (h : P.IsIsotopic Q) : P.dual.IsIsotopic Q.dual :=
  let ⟨e, hm, hl, hu⟩ := h
  ⟨e, hm, hu, hl⟩

/-- A slide of the upper circles is one between admissible members of the isotopy classes. -/
private theorem exists_isAdmissible_of_slideUpper
    (hzP : ∀ i, P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper)
    (hzQ : ∀ i, Q.z i ∉ circleSet Q.D.lower ∪ circleSet Q.D.upper)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hm : P.Matches Q e)
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hs : IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper) :
    ∃ R R' : LinkPointed k, R.D.IsAdmissible ∧ R'.D.IsAdmissible ∧ P.IsIsotopic R ∧
      Q.IsIsotopic R' ∧ R.IsHandleslide R' := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real P.D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real Q.D.Surface
  have hd : P.D.d = Q.D.d := Matches.d_eq (e := e.toHomeomorph) hm
  set σ : Fin Q.D.d ≃ Fin P.D.d := finCongr hd.symm with hσ
  have hu : IsPointedFamily Q.D.w fun i => e ∘ P.D.upper (σ i) :=
    isPointedFamily_map (INV.isPointedFamily_upper P.D) (MOV.realDiffeomorph e)
      hm.image_range_w Q.D.w_injective σ
  have hzu : ∀ i, Q.z i ∉ circleSet fun a => e ∘ P.D.upper (σ a) := fun i hi => by
    obtain ⟨a, u, hau⟩ := mem_iUnion.1 hi
    rw [← (hm i).2] at hau
    exact hzP i (Or.inr (mem_iUnion.2 ⟨σ a, u, e.injective hau⟩))
  have hcl : ∀ {γ : Fin Q.D.d → Circle → Q.D.Surface}, IsPointedFamily Q.D.w γ →
      IsClosed (circleSet γ) := fun h => isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  set U : Set Q.D.Surface :=
    ((circleSet fun a => e ∘ P.D.upper (σ a)) ∪ circleSet Q.D.upper)ᶜ with hU
  have hwU : range Q.D.w ⊆ U := by
    rintro _ ⟨m, rfl⟩ (h | h)
    · exact hu.notMem m h
    · exact Q.D.w_notMem m (Or.inr h)
  obtain ⟨a, T, -, -, ha, hiso, hx, hx', hw, hw'⟩ := Isotopy.exists_fingers_transverse
    (Isotopy.isDiagramFamily_lower Q.D) ((finite_range Q.D.w).union (finite_range Q.z))
    subset_union_left
    (disjoint_union_left.2 ⟨disjoint_left.2 fun _ ⟨m, hm⟩ h => Q.D.w_notMem m (Or.inl (hm ▸ h)),
      disjoint_left.2 fun _ ⟨m, hm⟩ h => hzQ m (Or.inl (hm ▸ h))⟩)
    ((hcl hu).union (hcl (INV.isPointedFamily_upper Q.D))).isOpen_compl hwU hu.isDiagramFamily
    (Isotopy.isDiagramFamily_upper Q.D) (disjoint_compl_left.mono_right subset_union_left)
    (disjoint_compl_left.mono_right subset_union_right)
  have ha' : IsPointedFamily Q.D.w a := ⟨ha.isSmoothEmbedding, ha.disjoint, ha.w_notMem,
    ha.component⟩
  refine ⟨Q.withFamilies ha' hu hx, Q.withFamilies ha' (INV.isPointedFamily_upper Q.D) hx',
    Isotopy.isAdmissible_withCircles ha hu.isDiagramFamily hx hw,
    Isotopy.isAdmissible_withCircles ha (Isotopy.isDiagramFamily_upper Q.D) hx' hw',
    ⟨e, hm, ?_, ?_⟩, Q.isIsotopic_withFamilies ha' _ hx' hiso
      (isSmoothCircleIsotopy_still (INV.isPointedFamily_upper Q.D) fun i h => hzQ i (Or.inr h)),
    ⟨Diffeomorph.refl 𝓘(ℂ) Q.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
      Or.inl ⟨rfl, isSmoothHandleslide_cast hd.symm hs⟩⟩⟩
  · exact HS.isSmoothCircleIsotopy_of_range_eq_left hiso hl Q.D.lower_disjoint fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (P.D.lower_disjoint hij)
  · refine HS.isSmoothCircleIsotopy_of_range_eq_left
      (isSmoothCircleIsotopy_still (P := Q) hu hzu) ?_ hu.disjoint fun i j hij => by
        simp only [range_comp]
        exact disjoint_image_of_injective e.injective (P.D.upper_disjoint hij)
    exact (σ.surjective.range_comp fun i => range (e ∘ P.D.upper i)).symm

/-- **Handleslides** are handleslides between admissible members of the isotopy classes. -/
theorem IsHandleslide.exists_isAdmissible (h : P.IsHandleslide Q)
    (hzP : ∀ i, P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper)
    (hzQ : ∀ i, Q.z i ∉ circleSet Q.D.lower ∪ circleSet Q.D.upper) :
    ∃ R R' : LinkPointed k, R.D.IsAdmissible ∧ R'.D.IsAdmissible ∧ P.IsIsotopic R ∧
      Q.IsIsotopic R' ∧ R.IsHandleslide R' := by
  obtain ⟨e, hm, ⟨hl, hs⟩ | ⟨hu, hs⟩⟩ := h
  · exact exists_isAdmissible_of_slideUpper hzP hzQ e hm hl hs
  · obtain ⟨R, R', hR, hR', hP, hQ, f, hf, hfs⟩ := exists_isAdmissible_of_slideUpper (P := P.dual)
      (Q := Q.dual) (fun i hi => hzP i hi.symm) (fun i hi => hzQ i hi.symm) e hm hu hs
    exact ⟨R.dual, R'.dual, Duality.isAdmissible_dual _ hR, Duality.isAdmissible_dual _ hR',
      hP.dual, hQ.dual, f, hf, hfs.symm⟩

/-- **Stabilisations** are stabilisations between admissible members of the isotopy classes, up to
a diffeomorphism. -/
theorem IsStabilisation.exists_isAdmissible (h : P.IsStabilisation Q)
    (hzP : ∀ i, P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper) :
    ∃ R R₁ R' : LinkPointed k, R.D.IsAdmissible ∧ R₁.D.IsAdmissible ∧ R'.D.IsAdmissible ∧
      P.IsIsotopic R ∧ Q.IsIsotopic R' ∧ R.IsStabilisation R₁ ∧ R₁.AreDiffeomorphic R' := by
  obtain ⟨p, hp⟩ := isStabilisation_iff.1 h
  have hpex := hp.notMem_excluded
  obtain ⟨-, ⟨-, -, -, hp', -⟩, hpz, -⟩ := id hp
  simp only [mem_union, not_or] at hp'
  obtain ⟨⟨hpl, hpu⟩, hpw⟩ := hp'
  obtain ⟨b, hb, hx, hadm, hiso⟩ := P.exists_isAdmissible_withFamilies (finite_singleton p)
    (disjoint_singleton_left.2 hpu) fun i hi => hzP i (Or.inr hi)
  obtain ⟨T, hT, hTd, hTiso⟩ := INV.exists_track_of_isSmoothCircleIsotopy hiso
  obtain ⟨T', hT', hT'd, hT'iso⟩ := INV.exists_track_of_isSmoothCircleIsotopy
    (HS.isSmoothCircleIsotopy_of_range_eq (A := range P.D.w ∪ range P.z ∪ {p})
      (δ := P.D.lower) P.D.lower_isSmoothEmbedding (fun i => disjoint_left.2 fun x hx hm => by
        rcases hm with (⟨m, rfl⟩ | ⟨m, rfl⟩) | hm
        · exact P.D.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
        · exact hzP m (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
        · exact hpl (hm ▸ mem_iUnion.2 ⟨i, hx⟩)) P.D.lower_disjoint rfl)
  have hpT' : p ∉ T' := disjoint_right.1 hT'd (Or.inr rfl)
  have hK : IsClosed (T ∪ T' ∪ (circleSet P.D.lower ∪ circleSet P.D.upper) ∪ circleSet b ∪
      (range P.D.w ∪ range P.z)) := by
    refine ((((hT.union hT').union ((isClosed_iUnion_of_finite fun i =>
      (P.D.isClosed_circles i).1).union (isClosed_iUnion_of_finite fun i =>
      (P.D.isClosed_circles i).2))).union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hb.isSmoothEmbedding i).isEmbedding.continuous).isClosed))).union
        ((finite_range _).union (finite_range _)).isClosed
  have hpb : p ∉ circleSet b := disjoint_left.1 (Isotopy.disjoint_of_isotopy hiso) (Or.inr rfl)
  obtain ⟨c, hcp, hc, hcO⟩ := Stab.exists_coordinates hK.isOpen_compl (s := p) (by
    rintro ((((hh | hh) | (hh | hh)) | hh) | (hh | hh))
    · exact disjoint_left.1 hTd hh (Or.inr rfl)
    · exact hpT' hh
    · exact hpl hh
    · exact hpu hh
    · exact hpb hh
    · exact hpw hh
    · exact hpz hh)
  have hoff : ∀ x ∈ (c.coord 0).source, x ∉ T ∧ x ∉ T' ∧ x ∉ circleSet P.D.lower ∧
      x ∉ circleSet P.D.upper ∧ x ∉ circleSet b ∧ x ∉ range P.D.w ∧ x ∉ range P.z := fun x hx => by
    have := hcO hx
    simp only [mem_compl_iff, mem_union, not_or] at this
    tauto
  have hdis : Disjoint (c.coord 0).source
      (circleSet P.D.lower ∪ circleSet P.D.upper ∪ range P.D.w) :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨-, -, h1, h2, -, h3, -⟩ := hoff x hx
      exact hx'.elim (fun h => h.elim h1 h2) h3
  have hdis' : Disjoint (c.coord 0).source
      (circleSet P.D.lower ∪ circleSet b ∪ range P.D.w) :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨-, -, h1, -, h2, h3, -⟩ := hoff x hx
      exact hx'.elim (fun h => h.elim h1 h2) h3
  have hzs : ∀ i, P.z i ∉ (c.coord 0).source := fun i hi => (hoff _ hi).2.2.2.2.2.2 ⟨i, rfl⟩
  set R := P.withFamilies (INV.isPointedFamily_lower P.D) hb hx with hR
  have hPm := isStabilisationAt_modelPointed (P := P) hc hdis hzs
  have hR₁ : R.IsStabilisation (R.modelPointed c hc hdis') :=
    isStabilisation_iff.2 ⟨_, isStabilisationAt_modelPointed (P := R) hc hdis' hzs⟩
  have hW : Disjoint (range P.D.w ∪ range P.z) (c.coord 0).source :=
    disjoint_right.2 fun x hx hx' => hx'.elim (hoff x hx).2.2.2.2.2.1 (hoff x hx).2.2.2.2.2.2
  have hsep : ∀ {S : Set P.D.Surface}, Disjoint S (range P.D.w ∪ range P.z) →
      (∀ x ∈ (c.coord 0).source, x ∉ S) →
      Disjoint (range P.D.w ∪ range P.z ∪ (c.coord 0).source) S := fun h1 h2 =>
    disjoint_union_left.2 ⟨h1.symm, disjoint_left.2 h2⟩
  have hmodel : (P.modelPointed c hc hdis).IsIsotopic (R.modelPointed c hc hdis') := by
    have hav : range (R.modelPointed c hc hdis').D.w ∪ range (R.modelPointed c hc hdis').z =
        oldMap c '' (range P.D.w ∪ range P.z) := by
      rw [image_union, ← range_comp, ← range_comp]
      rfl
    refine ⟨Diffeomorph.refl 𝓘(ℂ) _ ∞, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [hav]
      exact isSmoothCircleIsotopy_modelCircles hc
        (hT'iso _ (hsep (hT'd.mono_right subset_union_left) fun x hx => (hoff x hx).2.1)) hW
        (fun t => (Stab.mk_notMem_torusCoord_source t).1) (fun _ _ h => congrArg Prod.fst h)
        (HeegaardFloer.AngleTorus.contMDiff_fst 1) fun s => by
          rw [show HeegaardFloer.velocity torusLower s = 1 from
            HeegaardFloer.AngleTorus.deriv_chartAt_fst 1 s]
          exact one_ne_zero
    · rw [hav]
      exact isSmoothCircleIsotopy_modelCircles hc
        (hTiso _ (hsep (hTd.mono_right subset_union_left) fun x hx => (hoff x hx).1)) hW
        (fun t => (Stab.mk_notMem_torusCoord_source t).2) (fun _ _ h => congrArg Prod.snd h)
        (HeegaardFloer.AngleTorus.contMDiff_snd 1) fun s => by
          rw [show HeegaardFloer.velocity torusUpper s = Complex.I from
            HeegaardFloer.AngleTorus.deriv_chartAt_snd 1 s]
          exact Complex.I_ne_zero
  have hdiff : (P.modelPointed c hc hdis).AreDiffeomorphic Q := by
    rw [hcp] at hPm
    exact hPm.areDiffeomorphic_of_mem hp (mem_connectedComponentIn hpex)
  have hadm₁ := hR₁.isAdmissible hadm
  obtain ⟨R', hR', hQR', hd'⟩ := hdiff.exists_isAdmissible hmodel hadm₁
  exact ⟨R, _, R', hadm, hadm₁, hR', P.isIsotopic_withFamilies _ hb hx
    (isSmoothCircleIsotopy_still (INV.isPointedFamily_lower P.D) fun i hi => hzP i (Or.inl hi))
    (Isotopy.isSmoothCircleIsotopy_mono hiso subset_union_left), hQR', hR₁, hd'⟩

/-- **Free stabilisations** are free stabilisations between admissible members of the isotopy
classes, up to a diffeomorphism. -/
theorem IsFreeStep.exists_isAdmissible {i : Fin k} {Q : LinkPointed (k + 1)}
    (h : P.IsFreeStep i Q) (hzP : ∀ j, P.z j ∉ circleSet P.D.lower ∪ circleSet P.D.upper)
    (hinj : Injective P.z) :
    ∃ (R : LinkPointed k) (R₁ R' : LinkPointed (k + 1)), R.D.IsAdmissible ∧ R₁.D.IsAdmissible ∧
      R'.D.IsAdmissible ∧ P.IsIsotopic R ∧ Q.IsIsotopic R' ∧ R.IsFreeStep i R₁ ∧
      R₁.AreDiffeomorphic R' := by
  obtain ⟨ψ, O, hψ, e, he, hew, he0, hez, he1, hem⟩ := h
  obtain ⟨b, hb, hx, hadm, hiso⟩ := P.exists_isAdmissible_withFamilies finite_empty
    (empty_disjoint _) fun j hj => hzP j (Or.inr hj)
  rw [union_empty] at hiso
  have hlow := isSmoothCircleIsotopy_still (INV.isPointedFamily_lower P.D)
    fun j hj => hzP j (Or.inl hj)
  obtain ⟨Tu, hTu, hTud, hbT, hconsu⟩ := BP.exists_cons_of_isSmoothCircleIsotopy hiso
  obtain ⟨Tl, hTl, hTld, -, hconsl⟩ := BP.exists_cons_of_isSmoothCircleIsotopy hlow
  -- a small disc off the two tracks
  have hW : (Tu ∪ Tl)ᶜ ∈ 𝓝 (ψ 0) := (hTu.union hTl).isOpen_compl.mem_nhds fun hh => by
    rw [hψ.centre] at hh
    exact hh.elim (fun h => disjoint_left.1 hTud h (Or.inr ⟨i, rfl⟩))
      fun h => disjoint_left.1 hTld h (Or.inr ⟨i, rfl⟩)
  have h0O : (0 : ℂ) ∈ O := hψ.subset (mem_closedBall_self zero_le_two)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hψ.isDisc.contMDiffOn.continuousOn.continuousAt (hψ.isDisc.isOpen.mem_nhds h0O)) hW)
  set ε : ℝ := min 1 (δ / 3) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set φ : ℂ → P.D.Surface := fun z => ψ (ε • z) with hφ
  set Oφ : Set ℂ := (fun z : ℂ => ε • z) ⁻¹' O with hOφ
  have hφP : BP.IsFreeDisc P.D (range P.z) (P.z i) φ Oφ := hψ.shrink hε0 hε1
  have hsmall : ∀ z ∈ closedBall (0 : ℂ) 2, φ z ∉ Tu ∪ Tl := fun z hz => hball (by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [min_le_right (1 : ℝ) (δ / 3), norm_nonneg z])
  set R := P.withFamilies (INV.isPointedFamily_lower P.D) hb hx with hR
  have hφR : BP.IsFreeDisc R.D (range R.z) (R.z i) φ Oφ := by
    refine ⟨finite_range _, hφP.isDisc, hφP.subset, hφP.centre, disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ (((hh | hh) | hh) | hh)
    · exact hφP.notMem hz (Or.inl (Or.inl (Or.inl hh)))
    · exact hsmall z hz (Or.inl (hbT hh))
    · exact hφP.notMem hz (Or.inl (Or.inr hh))
    · exact hφP.notMem hz (Or.inr hh)
  set R₁ := R.freeStabilised i hφR with hR₁
  -- the stabilisation of the diagram in the small disc and that of the admissible one
  have hmodel : (P.freeStabilised i hφP).IsIsotopic R₁ := by
    have hmem : ∀ c : ℂ, ‖c‖ ≤ 2 → c ∈ closedBall (0 : ℂ) 2 := fun c hc =>
      mem_closedBall_zero_iff.2 hc
    set avoid : Set P.D.Surface := range R₁.D.w ∪ range R₁.z
    have havoid : avoid ⊆ insert (φ 0) (range P.D.w) ∪
        ({φ 1, φ (-1)} ∪ (range P.z \ {P.z i})) := by
      refine union_subset (fun x hx => Or.inl (hφR.range_w ▸ hx)) ?_
      rintro _ ⟨j, rfl⟩
      refine Or.inr ?_
      induction j using Fin.lastCases with
      | last => simp [R₁]
      | cast j =>
        rcases eq_or_ne j i with rfl | hj
        · simp [R₁]
        · exact Or.inr ⟨⟨j, by simp [R₁, hj]; rfl⟩, by simpa [R₁, hj] using hinj.ne hj⟩
    have hcirc : ∀ {c : ℂ}, (c = 1 / 2 ∨ c = -(1 / 2)) →
        Disjoint (range (BP.discCircle φ c)) avoid := fun hc => by
      refine (hφP.isFingerDisc.disjoint_range_marked hc).mono_right (havoid.trans ?_)
      rw [hφP.range_w]
      exact subset_rfl
    have havT : ∀ {T : Set P.D.Surface}, T ⊆ Tu ∪ Tl →
        Disjoint T (range P.D.w ∪ range P.z) → Disjoint avoid T := fun {T} hsub hd => by
      refine disjoint_left.2 fun x hx hxT => ?_
      rcases havoid hx with (rfl | hx) | ((rfl | rfl) | hx)
      · exact hsmall 0 (hmem 0 (by simp)) (hsub hxT)
      · exact disjoint_left.1 hd hxT (Or.inl hx)
      · exact hsmall 1 (hmem 1 (by simp)) (hsub hxT)
      · exact hsmall (-1) (hmem (-1) (by simp)) (hsub hxT)
      · exact disjoint_left.1 hd hxT (Or.inr hx.1)
    have hcT : ∀ {c : ℂ}, ‖c‖ = 1 / 2 → ∀ {T : Set P.D.Surface}, T ⊆ Tu ∪ Tl →
        Disjoint (range (BP.discCircle φ c)) T := fun {c} hc {T} hsub => by
      rw [BP.range_discCircle]
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hzT
      exact hsmall z ((BP.ball_half_subset hc).2.1 hz) (hsub hzT)
    exact ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
      hconsl _ _ hφP.pairData.a_isSmoothEmbedding (hcT (by simp) subset_union_right)
        (hcirc (Or.inr rfl)) (havT subset_union_right hTld),
      hconsu _ _ hφP.pairData.b_isSmoothEmbedding (hcT (by simp) subset_union_left)
        (hcirc (Or.inl rfl)) (havT subset_union_left hTud)⟩
  -- it is diffeomorphic to the given step
  have hdiff : (P.freeStabilised i hφP).AreDiffeomorphic Q := by
    obtain ⟨d, hd, hfix, hdψ⟩ := (hψ.carries_shrink hε0 hε1).symm
    have hmem : ∀ c : ℂ, ‖c‖ ≤ 2 → c ∈ closedBall (0 : ℂ) 2 := fun c hc =>
      mem_closedBall_zero_iff.2 hc
    refine ⟨d.trans e, isPointedDiffeomorphism_trans (D' := hψ.stabilised)
      (hφP.isFingerDisc.isPointedDiffeomorphism_of_fixes hψ.isFingerDisc d hd
        (fun x hx => hfix x hx) hdψ) he, fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      simp only [freeStabilised, Fin.snoc_last, Diffeomorph.coe_trans, Function.comp_apply]
      exact ⟨(congrArg e (hdψ 0 (hmem 0 (by simp)))).trans he0,
        (congrArg e (hdψ (-1) (hmem (-1) (by simp)))).trans hem⟩
    | cast j =>
      simp only [freeStabilised, Fin.snoc_castSucc, Diffeomorph.coe_trans, Function.comp_apply]
      refine ⟨(congrArg e (hfix _ (Or.inl (Or.inr (P.range_w ▸ mem_range_self j))))).trans (hew j),
        ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        exact (congrArg e (hdψ 1 (hmem 1 (by simp)))).trans he1
      · simp only [Function.update_of_ne hj]
        exact (congrArg e (hfix _ (Or.inr ⟨⟨j, rfl⟩, hinj.ne hj⟩))).trans (hez j hj)
  have hstep : R.IsFreeStep i R₁ := isFreeStep_freeStabilised R i hφR
  have hadm₁ : R₁.D.IsAdmissible := hstep.isAdmissible hadm
  obtain ⟨R', hR', hQR', hd'⟩ := hdiff.exists_isAdmissible hmodel hadm₁
  exact ⟨R, R₁, R', hadm, hadm₁, hR', P.isIsotopic_withFamilies _ hb hx hlow hiso, hQR', hstep,
    hd'⟩

end LinkPointed

end FloerAnalysis.Link

end
