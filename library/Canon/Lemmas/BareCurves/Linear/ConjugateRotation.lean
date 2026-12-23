/-
The sign of a curve along conjugate rotations of its normal planes.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.FieldEquiv
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.BareCurves.Linear.RotationSign

/-!
# Signs along conjugate rotations

An automorphism of the normal planes of a curve changes the signs along all rotations of the planes
by the same factor: the sign of the commutator of the automorphism and the normal operator.  So the
square of an automorphism keeps the signs.

## Main result

* `BareCurves.HasBorderSign.conj_square`: **conjugation by a square** keeps the sign.
-/

open FarTopology.InstantonClosed (BorderEquiv)
open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π k k' I : S → E →L[ℝ] E}

namespace IsPlaneAutomorphism

variable (hk : IsPlaneAutomorphism J i u π k k')
include hk

private theorem apply_eq (p : S) (e : E) : k p (k' p e) = π p e ∧ k' p (k p e) = π p e ∧
    π p (k p e) = k p e ∧ k p (π p e) = k p e ∧ π p (k' p e) = k' p e ∧ k' p (π p e) = k' p e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk.comp_eq p
  exact ⟨DFunLike.congr_fun h1 e, DFunLike.congr_fun h2 e, DFunLike.congr_fun h3 e,
    DFunLike.congr_fun h4 e, DFunLike.congr_fun h5 e, DFunLike.congr_fun h6 e⟩

/-- An automorphism of the planes, extended by the identity on the kernel of the projections. -/
private def extend (p : S) : E ≃L[ℝ] E :=
  have h (e : E) : π p (π p e) = π p e := by
    rw [← (hk.apply_eq p e).1, (hk.apply_eq p _).2.2.1]
  .equivOfInverse (k p + (.id ℝ E - π p)) (k' p + (.id ℝ E - π p))
    (fun e => by simp [hk.apply_eq, h]) fun e => by simp [hk.apply_eq, h]

private theorem extend_apply {p : S} {e : E} (he : π p e = e) :
    hk.extend p e = k p e ∧ (hk.extend p).symm e = k' p e :=
  ⟨(congrArg (k p e + ·) (sub_eq_zero.2 he.symm)).trans (add_zero _),
    (congrArg (k' p e + ·) (sub_eq_zero.2 he.symm)).trans (add_zero _)⟩

private theorem apply_extend (p : S) (e : E) : k' p (hk.extend p e) = π p e := by
  refine (map_add (k' p) (k p e) (e - π p e)).trans ?_
  rw [map_sub, (hk.apply_eq p e).2.1, (hk.apply_eq p e).2.2.2.2.2, sub_self, add_zero]

/-- An automorphism of the planes carries the fields in them to such fields. -/
theorem mem_bundleSections {w : S → E} (hw : w ∈ bundleSections i u π) :
    (fun p => k p (w p)) ∈ bundleSections i u π := by
  refine ⟨(hk.isSmoothAlong w hw.1).1, fun p => (hk.apply_eq p _).2.2.1, fun p hp => ?_⟩
  obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
  obtain ⟨v', hv'⟩ := (hk.boundary p hp m hm v).1
  exact ⟨m, hm, v', (congrArg (k p) hv).trans ((hk.apply_eq p _).2.2.2.1.trans hv')⟩

/-- The inverse automorphism. -/
theorem symm (hπ : ∀ p e, π p (structureAt J (u p) e) = structureAt J (u p) (π p e)) :
    IsPlaneAutomorphism J i u π k' k where
  isSmoothAlong w hw := (hk.isSmoothAlong w hw).symm
  map_structure p e := by
    have h (e) := hk.apply_eq p e
    rw [← (h (structureAt J (u p) e)).2.2.2.2.2, hπ, ← (h e).1, ← hk.map_structure, (h _).2.1, hπ,
      (h e).2.2.2.2.1]
  comp_eq p := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk.comp_eq p
    exact ⟨h2, h1, h5, h6, h3, h4⟩
  boundary p hp m hm v := (hk.boundary p hp m hm v).symm

private theorem extend_mem_bundleSections_iff (hπ : IsSubbundle J i u π) {w : S → E} :
    (fun p => hk.extend p (w p)) ∈ bundleSections i u π ↔ w ∈ bundleSections i u π := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · convert (hk.symm hπ.map_structure).mem_bundleSections h with p
    rw [← (hk.extend_apply (h.2.1 p)).2, ContinuousLinearEquiv.symm_apply_apply]
  · simpa only [hk.extend_apply (h.2.1 _)] using hk.mem_bundleSections h

variable [BorderedRiemannSurface S] [FiniteDimensional ℝ E]

/-- An automorphism of the planes carries the forms with values in them to such forms. -/
theorem mem_bundleForms (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π) :
    (fun p => (k p).comp (f p)) ∈ bundleForms J u π := by
  refine ⟨contMDiff_field_apply hu (fun w hw => (hk.isSmoothAlong w hw).1) (Bundle.contMDiff_proj _)
    hf.1, fun p v => ⟨(hk.apply_eq p _).2.2.1, ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply, (hf.2 p v).2, map_neg, hk.map_structure]

private theorem comp_extend_mem_bundleForms_iff (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hπ : IsSubbundle J i u π) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    (fun p => (hk.extend p : E →L[ℝ] E).comp (f p)) ∈ bundleForms J u π ↔
      f ∈ bundleForms J u π := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · convert (hk.symm hπ.map_structure).mem_bundleForms hu h with p
    ext v
    exact ((hk.extend p).symm_apply_apply _).symm.trans (hk.extend_apply (h.2 p v).1).2
  · convert hk.mem_bundleForms hu h using 2 with p
    exact ContinuousLinearMap.ext fun v => (hk.extend_apply (h.2 p v).1).1

/-- An automorphism of the planes changes the operators of the bundle by a term of order zero. -/
theorem exists_potential (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π) :
    ∃ B ∈ bundlePotentials J u π, ∀ A ∈ bundlePotentials J u π, ∃ A' ∈ bundlePotentials J u π,
      ∀ r : ℝ, ∀ w ∈ bundleSections i u π,
        bundleOperator J u π (fun p => B p + r • A' p) (fun p => k p (w p)) =
          fun p => (k p).comp (bundleOperator J u π (fun p => r • A p) w p) := by
  obtain ⟨B, hB, hB'⟩ := exists_linearisedEquation_apply hu.isAlmostComplexStructure
    hu.isHolomorphic hu.contMDiff (fun w hw => (hk.isSmoothAlong w hw).2)
    (hk.symm hπ.map_structure).map_structure
  refine ⟨fun p => (ContinuousLinearMap.compL ℝ _ E E (k p)).comp (B p), fun w hw => ⟨?_, ?_⟩,
    fun A hA => ⟨fun p => (ContinuousLinearMap.compL ℝ _ E E (k p)).comp ((A p).comp (k' p)),
      fun w hw => hk.mem_bundleForms hu.contMDiff (hA _ (hk.isSmoothAlong w hw).2),
      fun r w hw => funext fun p => ContinuousLinearMap.ext fun v => ?_⟩⟩
  · exact contMDiff_field_apply hu.contMDiff (fun w hw => (hk.isSmoothAlong w hw).1)
      (Bundle.contMDiff_proj _) (hB w hw).1
  · intro p v
    simp [((hB w hw).2 p v).2, hk.map_structure, (hk.apply_eq p _).2.2.1]
  · have h1 := hB' _ (hk.isSmoothAlong w hw.1).1 p
    have h2 : (fun q => k' q (k q (w q))) = w :=
      funext fun q => (hk.apply_eq q _).2.1.trans (hw.2.1 q)
    rw [h2] at h1
    have h3 := congrFun h2 p
    simp only [bundleOperator, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul, ContinuousLinearMap.compL_apply, h1, h3, hk.apply_eq]
    module

end IsPlaneAutomorphism

/-- Conjugate rotations of the planes. -/
private theorem isBoundaryRotation_conj [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (hk : IsPlaneAutomorphism J i u (fun p => -(I p).comp (I p)) k k') :
    IsBoundaryRotation J i u (fun p => (k p).comp ((I p).comp (k' p))) ∧ ∀ p e,
      k p (I p (k' p (k p (I p (k' p e))))) = I p (I p e) := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  have hk' := hk.symm hπ.map_structure
  have h (p e) := hk.apply_eq p e
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at h
  have h3 (p e) : I p (I p (I p e)) = -I p e := (hI.1.2 p e).2.1
  have h4 (p e) : k p (I p (k' p (k p (I p (k' p e))))) = I p (I p e) := by
    rw [(h p _).2.1, map_neg, h3, neg_neg, neg_eq_iff_eq_neg.1 (h p e).2.2.2.2.1, map_neg,
      (h p e).1, neg_neg]
  have h5 : normalSections u i (fun p => (k p).comp ((I p).comp (k' p))) =
      normalSections u i I := by
    simp [normalSections, h4]
  refine ⟨⟨⟨fun w hw => (hk.isSmoothAlong _ (hI.1.1 _ (hk.isSmoothAlong w hw).2)).1, fun p e =>
    ⟨Iff.trans ⟨fun h6 => ?_, fun h6 => ?_⟩ (hI.1.2 p e).1, (h4 p _).trans
      (neg_eq_iff_eq_neg.1 (h p _).2.2.1), ?_⟩⟩, fun w hw => ?_⟩, h4⟩
  · have h7 := h4 p e
    rw [show k p (I p (k' p e)) = 0 from h6, map_zero, map_zero, map_zero] at h7
    rw [← neg_eq_zero, ← h3, ← h7, map_zero]
  · have h7 := (h p e).2.2.2.2.2
    rw [h6, map_zero, neg_zero, map_zero] at h7
    simp [← h7]
  · simp only [ContinuousLinearMap.comp_apply, hk'.map_structure, (hI.1.2 p _).2.2,
      hk.map_structure]
  · rw [h5, hsec] at hw ⊢
    exact hk.mem_bundleSections (hsec ▸ hI.2 _ (hsec ▸ hk'.mem_bundleSections hw))

variable [BorderedRiemannSurface S] [FiniteDimensional ℝ E] [CompactSpace S]

/-- **Conjugation by an automorphism** of the planes changes all signs with a border by the same
factor. -/
private theorem exists_forall_hasBorderSign (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hk : IsPlaneAutomorphism J i u π k k')
    (b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) :
    ∃ s : ℤ, ∀ I, IsBoundaryRotation J i u I → (fun p => -(I p).comp (I p)) = π → ∀ σ : ℤˣ,
      HasBorderSign J i u I b σ → ∃ τ : ℤˣ, (τ : ℤ) = s * σ ∧
        HasBorderSign J i u (fun p => (k p).comp ((I p).comp (k' p))) b τ := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨B, hB, hB'⟩ := hk.exists_potential hu hπ
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u π := Set.ext_iff.1 hT f
  -- combinations of terms of order zero
  have hmem {A} (hA : A ∈ bundlePotentials J u π) (a b : ℝ) :
      (fun p => a • B p + b • A p) ∈ bundlePotentials J u π := fun w hw => (hT' _).1 (T0.add_mem
    (T0.smul_mem a ((hT' _).2 (hB w hw))) (T0.smul_mem b ((hT' _).2 (hA w hw))))
  have hL {A} (hA : A ∈ bundlePotentials J u π) {a b : ℝ × ℝ → ℝ} (ha : Continuous a)
      (hb : Continuous b) : Continuous fun q => L ⟨_, hmem hA (a q) (b q)⟩ :=
    hcont (fun q => ⟨_, hmem hA (a q) (b q)⟩) fun w hw => continuous_field_add
      (continuous_field_smul (by fun_prop) ((hB w hw).1.continuous.comp continuous_snd))
      (continuous_field_smul (by fun_prop) ((hA w hw).1.continuous.comp continuous_snd))
  -- the change of fields and forms
  have hCU (w) : (fun p => hk.extend p (w p)) ∈ (U0 : Set (S → E)) ↔ w ∈ (U0 : Set (S → E)) := by
    rw [hU]
    exact hk.extend_mem_bundleSections_iff hπ
  let C : BorderEquiv (U0 : Set (S → E)) (T0 : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (pointForms S E) U0 T0 (pointForms S E) := fieldEquiv hk.extend hCU fun f => by
    rw [hT]
    exact hk.comp_extend_mem_bundleForms_iff hu.contMDiff hπ
  obtain ⟨s, hs⟩ := R.exists_transportSign
    (Dt := fun t => bundleOperator J u π fun p => t • B p + (0 : ℝ) • B p)
    (fun t _ => (hR ⟨_, hmem hB t 0⟩).1) (fun t _ => (hR _).2)
    ((hL hB continuous_fst continuous_const).comp
      (Continuous.prodMk_left (0 : ℝ))).continuousOn b (C.push b)
  refine ⟨s, fun I hI hIπ σ h => ?_⟩
  subst hIπ
  obtain ⟨A, hA, -, hA'⟩ := exists_normalPotential hu hI.1
  obtain ⟨A₁, hA₁, hA₁'⟩ := hB' A hA
  let π (p : S) : E →L[ℝ] E := -(I p).comp (I p)
  let I' (p : S) : E →L[ℝ] E := (k p).comp ((I p).comp (k' p))
  obtain ⟨hI', hII⟩ : IsBoundaryRotation J i u I' ∧ ∀ p e, I' p (I' p e) = I p (I p e) :=
    isBoundaryRotation_conj hu hI hk
  obtain ⟨-, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by rw [mem_normalForms_iff, hT'])
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  let C₁ : BorderEquiv (U0 : Set (S → E)) (T1 : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (pointForms S E) U0 T1 (pointForms S E) := fieldEquiv hk.extend hCU fun f => by
    simp only [SetLike.mem_coe, hT1', hT', hk.comp_extend_mem_bundleForms_iff hu.contMDiff hπ]
    refine and_congr_right fun _ => Filter.eventually_congr (.of_forall fun p => ?_)
    simp [ContinuousLinearMap.ext_iff]
  have hD (r : ℝ) (w : S → E) (hw : w ∈ U0) :
      bundleOperator J u π (fun p => B p + r • A₁ p) (C.unknown w) =
        C.rhs (normalOperator J u I r w) := by
    have h1 : w ∈ normalSections u i I := hU ▸ hw
    have h2 : w ∈ bundleSections i u π := hsec ▸ h1
    have h3 : C.unknown w = fun p => k p (w p) :=
      funext fun p => (hk.extend_apply (h2.2.1 p)).1
    have h4 : (fun p => r • A p) ∈ bundlePotentials J u π := fun w hw =>
      (hT' _).1 (T0.smul_mem r ((hT' _).2 (hA w hw)))
    rw [h3, hA₁' r w h2, hA' r w h1]
    exact funext fun p => ContinuousLinearMap.ext fun v =>
      (hk.extend_apply ((bundleOperator_mem hu hπ h4 h2.1).2 p v).1).1.symm
  obtain ⟨c, hc, h⟩ := h
  rw [← hU, ← hT1] at hc
  rw [← hU, ← hT] at h
  have h1 := C.transportSign_push_on (fun w hw w' hw' => T0.sub_mem hw hw') T0.zero_mem hD h
  have hturn (p : S) (e : E) : I' p (hk.extend p e) = hk.extend p (I p e) := by
    have h2 : I p (I p (I p e)) = -I p e := (hI.1.2 p e).2.1
    have h3 : π p (I p e) = I p e := neg_eq_iff_eq_neg.2 h2
    rw [(hk.extend_apply h3).1]
    exact congrArg (k p) ((congrArg (I p) (hk.apply_extend p e)).trans ((map_neg _ _).trans h3))
  have hc1 : (C.push c).IsComplexFraming (bundleOperator J u π fun p => B p + (1 : ℝ) • A₁ p)
      (fun w p => I' p (w p)) (fun f p => (I' p).comp (f p)) U0 T1 (pointForms S E) :=
    C₁.isComplexFraming_push (hD 1) (fun w => funext fun p => hturn p (w p))
      (fun f => funext fun p => ContinuousLinearMap.ext fun v => hturn p (f p v)) hc
  -- the triangle
  let Λ (q : ℝ × ℝ) (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    ((1 - q.2) * q.1 + q.2) • B p + q.2 • A₁ p
  have hΛ : Continuous fun q => L ⟨Λ q, hmem hA₁ _ _⟩ := hL hA₁ (by fun_prop) (by fun_prop)
  have hΛ1 (t : ℝ) : Λ (1, t) = fun p => B p + t • A₁ p := funext fun p => by simp only [Λ]; module
  have hΛ0 (t : ℝ) : Λ (0, t) = fun p => t • (B p + (1 : ℝ) • A₁ p) := funext fun p => by
    simp only [Λ]; module
  have hΛ2 (a : ℝ) : Λ (a, 1) = fun p => B p + (1 : ℝ) • A₁ p := funext fun p => by
    simp only [Λ]; module
  have hΛ3 (a : ℝ) : Λ (a, 0) = fun p => a • B p + (0 : ℝ) • B p := funext fun p => by
    simp only [Λ]; module
  have h2 (w : S → E) (hw : w ∈ (U0 : Set (S → E))) :
      normalOperator J u I 0 w = bundleOperator J u π (Λ (0, 0)) w := by
    rw [hA' 0 w (hU ▸ hw), hΛ0]
    exact congrArg (bundleOperator J u π · w) (funext fun p => (zero_smul ℝ (A p)).trans
      (zero_smul ℝ (B p + (1 : ℝ) • A₁ p)).symm)
  have hf : b.IsFraming (bundleOperator J u π (Λ (0, 0))) U0 T0 (pointForms S E) :=
    (isFraming_congr h2 b).1 (h.isFraming σ.ne_zero).1
  have hg : (C.push b).IsFraming (bundleOperator J u π (Λ (1, 0))) U0 T0 (pointForms S E) := by
    rw [hΛ1]
    exact (h1.isFraming σ.ne_zero).1
  have hh (a : ℝ) :
      (C.push c).IsFraming (bundleOperator J u π (Λ (a, 1))) U0 T0 (pointForms S E) := by
    rw [hΛ2]
    exact (h1.isFraming σ.ne_zero).2
  obtain ⟨t, ht⟩ := R.exists_transportSign (Dt := fun t => bundleOperator J u π (Λ (0, t)))
    (fun t _ => (hR ⟨Λ (0, t), hmem hA₁ _ _⟩).1) (fun t _ => (hR _).2)
    (hΛ.comp (Continuous.prodMk_right 0)).continuousOn b (C.push c)
  have h3 := R.transportSign_eq_mul (D := fun q => bundleOperator J u π (Λ q))
    (fun q _ => (hR ⟨Λ q, hmem hA₁ _ _⟩).1) (fun q _ => (hR _).2) hΛ.continuousOn hf hg
    (fun a _ => hh a) (by simpa only [hΛ3] using hs) (by simpa only [hΛ1] using h1) ht
  obtain ⟨τ, rfl⟩ := ht.isUnit (fun t _ => (hR ⟨Λ (0, t), hmem hA₁ _ _⟩).1.isLinearMap) hf (hh 0)
  refine ⟨τ, h3, ?_⟩
  have hsec' : normalSections u i I' = U0 := by simp [hU, normalSections, hII]
  have hform' : normalForms J u I' = T1 := by simp [hT1, normalForms, hII]
  have hπ' : (fun p => -(I' p).comp (I' p)) = π :=
    funext fun p => ContinuousLinearMap.ext fun e => congrArg Neg.neg (hII p e)
  refine hasBorderSign_of_commute hu hI' (A := fun p => B p + (1 : ℝ) • A₁ p) (c := C.push c)
    ?_ ?_ ?_ ?_
  · rw [hπ', ← hΛ2 0]
    exact hmem hA₁ _ _
  · rwa [hπ', hsec', hform']
  · rw [hπ', hsec']
    intro w hw p
    obtain ⟨w, rfl⟩ := C.unknown.surjective w
    replace hw := (C.mem_unknown w).1 hw
    have hw' : w ∈ normalSections u i I := hU ▸ hw
    have h4 : (fun q => I' q (C.unknown w q)) = C.unknown fun q => I q (w q) :=
      funext fun q => hturn q (w q)
    rw [h4, hD 1 w hw, hD 1 _ ((Set.ext_iff.1 hU _).2 (hI.2 w hw')),
      funext (normalOperator_one_rotate hI.1 hw'.2.1)]
    exact ContinuousLinearMap.ext fun v => (hturn p _).symm
  · simp only [hΛ0] at ht
    rwa [hπ', hsec', ← hT]

/-- **Conjugation by the square** of an automorphism of the planes keeps the sign. -/
theorem HasBorderSign.conj_square (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (hk : IsPlaneAutomorphism J i u (fun p => -(I p).comp (I p)) k k')
    {b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} {σ : ℤˣ}
    (h : HasBorderSign J i u I b σ) : HasBorderSign J i u
      (fun p => (k p).comp ((k p).comp ((I p).comp ((k' p).comp (k' p))))) b σ := by
  obtain ⟨s, hs⟩ := exists_forall_hasBorderSign hu (isSubbundle_normal hu hI.1).1 hk b
  obtain ⟨hI', hII⟩ := isBoundaryRotation_conj hu hI hk
  obtain ⟨τ, h1, h2⟩ := hs I hI rfl σ h
  obtain ⟨σ', h3, h4⟩ := hs _ hI' (funext fun p => ContinuousLinearMap.ext fun e =>
    congrArg Neg.neg (hII p e)) τ h2
  obtain rfl : σ' = σ := Units.ext (by
    rw [h3, h1, ← mul_assoc, Int.isUnit_mul_self (isUnit_of_mul_isUnit_left (h1 ▸ τ.isUnit)),
      one_mul])
  exact h4

end BareCurves

end
