/-
The signs of a curve for two rotations of its normal planes that commute.
-/
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.BareCurves.Linear.RotationSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ConjugateSummand
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex

/-!
# Signs for commuting rotations

Let two rotations of the normal planes of a curve commute, and let them be equal or opposite at the
boundary.  The planes are the sum of the part where the rotations agree and the part where they are
opposite.  The signs of the curve along the rotations differ by `(-1) ^ (n / 2)`, where `n` is the
index of the Cauchy-Riemann operators of the second part.

## Main definitions

* `BareCurves.agreement K I`: the projections to the part where the rotations `K` and `I` agree.
* `BareCurves.IsRotationPair J u K I`: such pairs of rotations.

## Main results

* `BareCurves.exists_isFraming_bundleOperator`: framings of the operators of a bundle.
* `BareCurves.HasRotationSign.of_pair`: **the signs along the two rotations**.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} {K I : S → E →L[ℝ] E}

/-- The projections to the parts of the normal planes where the rotations `K` and `I` agree. -/
def agreement (K I : S → E →L[ℝ] E) (p : S) : E →L[ℝ] E :=
  -(1 / 2 : ℝ) • (K p).comp (K p + I p)

theorem agreement_apply (p : S) (e : E) :
    agreement K I p e = -(1 / 2 : ℝ) • (K p (K p e) + K p (I p e)) := by
  simp [agreement]

/-- The parts where the rotations agree and where they are opposite are the whole. -/
theorem agreement_add_agreement_neg (p : S) (e : E) :
    agreement K I p e + agreement K (fun p => -I p) p e = -K p (K p e) := by
  simp only [agreement_apply, neg_apply, map_neg]
  module

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The rotations `K` and `I` of the same normal planes commute, and at the boundary they are equal
or opposite. -/
structure IsRotationPair (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : S → X) (K I : S → E →L[ℝ] E) : Prop where
  left : IsNormalRotation J u K
  right : IsNormalRotation J u I
  apply_apply : ∀ p e, I p (I p e) = K p (K p e)
  comm : ∀ p e, I p (K p e) = K p (I p e)
  boundary : ∀ p ∈ (𝓡∂ 2).boundary S, I p = K p ∨ I p = -K p

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The opposite rotation. -/
theorem isNormalRotation_neg (hI : IsNormalRotation J u I) :
    IsNormalRotation J u fun p => -I p := by
  refine ⟨fun w hw => ?_, fun p e => ⟨?_, ?_, ?_⟩⟩
  · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 w hw)
  · simpa using (hI.2 p e).1
  · simpa using congrArg Neg.neg (hI.2 p e).2.1
  · simpa using (hI.2 p e).2.2

namespace IsRotationPair

variable (h : IsRotationPair J u K I)

include h

/-- The opposite rotation. -/
theorem neg : IsRotationPair J u K fun p => -I p where
  left := h.left
  right := isNormalRotation_neg h.right
  apply_apply p e := by simpa using h.apply_apply p e
  comm p e := by simp [h.comm]
  boundary p hp := (h.boundary p hp).symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]

theorem left_agreement (p : S) (e : E) : K p (agreement K I p e) = agreement K I p (K p e) := by
  simp only [agreement_apply, map_smul, map_add, h.comm]

theorem right_agreement (p : S) (e : E) : I p (agreement K I p e) = K p (agreement K I p e) := by
  simp only [agreement_apply, map_smul, map_add, h.comm, h.apply_apply]
  rw [add_comm]

theorem left_left_agreement (p : S) (e : E) :
    K p (K p (agreement K I p e)) = -agreement K I p e := by
  simp only [agreement_apply, map_smul, map_add, map_neg, (h.left.2 p _).2.1]
  module

theorem agreement_agreement (p : S) (e : E) :
    agreement K I p (agreement K I p e) = agreement K I p e := by
  rw [agreement_apply p (agreement K I p e), h.right_agreement, h.left_left_agreement]
  module

theorem agreement_structure (p : S) (e : E) : agreement K I p (structureAt J (u p) e) =
    structureAt J (u p) (agreement K I p e) := by
  simp only [agreement_apply, map_smul, map_add, (h.left.2 p _).2.2, (h.right.2 p _).2.2]

/-- At the boundary all is agreement or nothing. -/
theorem agreement_boundary {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    (∀ e, agreement K I p e = -K p (K p e)) ∨ ∀ e, agreement K I p e = 0 := by
  refine (h.boundary p hp).imp (fun h e => ?_) fun h e => ?_
  · rw [agreement_apply, h]
    module
  · rw [agreement_apply, h]
    simp

/-- The planes where the rotations agree are a bundle. -/
theorem isSubbundle [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) : IsSubbundle J i u (agreement K I) where
  isSmoothAlong w hw := by
    simp only [agreement_apply]
    exact contMDiff_field_smul _ (contMDiff_field_add (h.left.1 _ (h.left.1 _ hw))
      (h.left.1 _ (h.right.1 _ hw)))
  apply_apply := h.agreement_agreement
  map_structure := h.agreement_structure
  isTotallyReal p hp m hm v w hvw := by
    obtain h1 | h1 := h.agreement_boundary hp
    · simp only [h1] at hvw ⊢
      exact (isSubbundle_normal hu h.left).1.isTotallyReal p hp m hm v w hvw
    · exact h1 _

/-- The sections of the planes where the rotations agree. -/
theorem mem_bundleSections_iff {w : S → E} : w ∈ bundleSections i u (agreement K I) ↔
      w ∈ normalSections u i K ∧ ∀ p, agreement K I p (w p) = w p := by
  refine ⟨fun hw => ⟨⟨hw.1, fun p => ?_, fun p hp => ?_⟩, hw.2.1⟩, fun hw =>
    ⟨hw.1.1, hw.2, fun p hp => ?_⟩⟩
  · rw [← hw.2.1 p, h.left_left_agreement]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    obtain h1 | h1 := h.agreement_boundary hp
    · exact ⟨m, hm, v, hv.trans (h1 _)⟩
    · exact ⟨m, hm, 0, by simp [hv, h1]⟩
  · obtain ⟨m, hm, v, hv⟩ := hw.1.2.2 p hp
    obtain h1 | h1 := h.agreement_boundary hp
    · exact ⟨m, hm, v, hv.trans (h1 _).symm⟩
    · exact ⟨m, hm, 0, by rw [← hw.2, h1, h1]⟩

/-- Forms with values in the planes where the rotations agree. -/
theorem mem_bundleForms_iff [BorderedRiemannSurface S]
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} : f ∈ bundleForms J u (agreement K I) ↔
      f ∈ bundleForms J u (fun p => -(K p).comp (K p)) ∧
        ∀ p v, agreement K I p (f p v) = f p v := by
  refine ⟨fun hf => ⟨⟨hf.1, fun p v => ⟨?_, (hf.2 p v).2⟩⟩, fun p v => (hf.2 p v).1⟩, fun hf =>
    ⟨hf.1.1, fun p v => ⟨hf.2 p v, (hf.1.2 p v).2⟩⟩⟩
  change -K p (K p (f p v)) = f p v
  rw [← (hf.2 p v).1, h.left_left_agreement, neg_neg]

/-- **An operator that commutes with both rotations.** -/
theorem exists_potential [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) :
    ∃ A ∈ bundlePotentials J u (fun p => -(K p).comp (K p)), ∀ w ∈ normalSections u i K, ∀ p,
      bundleOperator J u (fun p => -(K p).comp (K p)) A (fun q => K q (w q)) p =
          (K p).comp (bundleOperator J u (fun p => -(K p).comp (K p)) A w p) ∧
        bundleOperator J u (fun p => -(K p).comp (K p)) A (fun q => I q (w q)) p =
          (I p).comp (bundleOperator J u (fun p => -(K p).comp (K p)) A w p) := by
  obtain ⟨A₁, hA₁, hA₁', -⟩ := exists_normalPotential hu h.left
  obtain ⟨A₂, hA₂, hA₂', -⟩ := exists_normalPotential hu h.right
  have hπ : (fun p => -(I p).comp (I p)) = fun p => -(K p).comp (K p) :=
    funext fun p => ContinuousLinearMap.ext fun e => congrArg Neg.neg (h.apply_apply p e)
  rw [hπ] at hA₂
  let A (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E := A₁ p + (1 / 2 : ℝ) • (A₂ p -
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E (K p)).comp (A₂ p)).comp (K p))
  have hA (p : S) (e : E) : A p e = A₁ p e +
      (1 / 2 : ℝ) • (A₂ p e - (K p).comp (A₂ p (K p e))) := rfl
  have key {w : S → E} (hw : IsSmoothAlong u w) (hw' : ∀ p, K p (K p (w p)) = -w p) (p : S) (v) :
      bundleOperator J u (fun p => -(K p).comp (K p)) A w p v = (1 / 4 : ℝ) •
        (-K p (K p (linearisedEquation J u w p v)) -
          K p (linearisedEquation J u (fun q => K q (w q)) p v) -
          I p (linearisedEquation J u (fun q => I q (w q)) p v) +
          K p (I p (linearisedEquation J u (fun q => I q (K q (w q))) p v))) := by
    change -K p (K p _) + A p (w p) v = _
    rw [hA, hA₁' w hw, hA₂' w hw, hA₂' _ (h.left.1 w hw)]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul, map_sub,
      h.apply_apply, (h.left.2 p _).2.1]
    module
  have hneg {w : S → E} (hw : IsSmoothAlong u w) (p : S) (v) :
      linearisedEquation J u (fun q => -w q) p v = -linearisedEquation J u w p v := by
    have h1 := linearisedEquation_smul (J := J) hw (-1) p
    rw [neg_one_smul, neg_one_smul] at h1
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h1
  have h1 (p : S) (e : E) : K p (K p (I p e)) = -I p e := by
    rw [← h.apply_apply, (h.right.2 p e).2.1]
  refine ⟨A, fun w hw => ?_, fun w hw p => ⟨ContinuousLinearMap.ext fun v => ?_,
    ContinuousLinearMap.ext fun v => ?_⟩⟩
  · exact (formSpace hu _).add_mem (hA₁ w hw) ((formSpace hu _).smul_mem _
      ((formSpace hu _).sub_mem (hA₂ w hw) (comp_mem_bundleForms hu.contMDiff h.left
        (fun _ _ => rfl) (hA₂ _ (h.left.1 w hw)))))
  · rw [key (h.left.1 w hw.1) fun q => by rw [hw.2.1, map_neg], ContinuousLinearMap.comp_apply,
      key hw.1 hw.2.1]
    simp only [hw.2.1, map_neg, hneg hw.1, hneg (h.right.1 w hw.1), h.comm, (h.left.2 p _).2.1,
      h1, map_smul, map_sub, map_add]
    module
  · rw [key (h.right.1 w hw.1) fun q => by rw [← h.comm, ← h.comm, hw.2.1, map_neg],
      ContinuousLinearMap.comp_apply, key hw.1 hw.2.1]
    simp only [h.comm, h.apply_apply, hw.2.1, map_neg, hneg hw.1, hneg (h.left.1 w hw.1),
      (h.left.2 p _).2.1, h1, map_smul, map_sub, map_add]
    module

end IsRotationPair

/-- Both rotations keep the boundary condition. -/
theorem IsRotationPair.apply_mem_normalSections (h : IsRotationPair J u K I)
    (hK : IsBoundaryRotation J i u K) {w : S → E} (hw : w ∈ normalSections u i K) :
    (fun p => I p (w p)) ∈ normalSections u i K := by
  refine ⟨h.right.1 w hw.1, fun p => by rw [← h.comm, ← h.comm, hw.2.1, map_neg], fun p hp => ?_⟩
  obtain ⟨m, hm, v, hv⟩ := (hK.2 w hw).2.2 p hp
  obtain h1 | h1 := h.boundary p hp
  · exact ⟨m, hm, v, (congrArg (fun L : E →L[ℝ] E => L (w p)) h1).trans hv⟩
  · refine ⟨m, hm, -v, (congrArg (fun L : E →L[ℝ] E => L (w p)) h1).trans ?_⟩
    rw [neg_apply, map_neg, map_neg, map_neg]
    exact congrArg Neg.neg hv

theorem IsRotationPair.isBoundaryRotation (h : IsRotationPair J u K I)
    (hK : IsBoundaryRotation J i u K) : IsBoundaryRotation J i u I := by
  have h1 : normalSections u i I = normalSections u i K := by
    simp only [normalSections, h.apply_apply]
  exact ⟨h.right, fun w hw => h1 ▸ h.apply_mem_normalSections hK (h1 ▸ hw)⟩

/-- A curve with a sign has a bijective normal operator. -/
theorem HasRotationSign.isFraming [BorderedRiemannSurface S] {σ : ℤˣ}
    (h : HasRotationSign J i u I σ) :
    Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
        Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E) := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨⟨U0, hU, -⟩, T0, hT⟩ := h.1 0 (left_mem_Icc.2 zero_le_one)
  rw [← hU, ← hT] at h ⊢
  exact not_not.1 fun h' => Units.ne_zero σ (h.eq_zero_left h')

variable [BorderedRiemannSurface S] [CompactSpace S] [FiniteDimensional ℝ E]
  {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **Framings of the operators of a bundle** by forms that vanish near the boundary. -/
theorem exists_isFraming_bundleOperator (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) {T1 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT1 : ∀ f, f ∈ T1 ↔ f ∈ bundleForms J u π ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0) :
    ∃ b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      b.IsFraming (bundleOperator J u π A) (sectionSpace hu π) T1 (pointForms S E) ∧
        (operatorMap hu hπ hA).index = (b.n : ℤ) - b.m := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  obtain ⟨h1, h2⟩ := hR ⟨A, hA⟩
  have hd' (y : V) (η : ℝ) (hη : 0 < η) : ∃ f : formSpace hu π, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η := by
    obtain ⟨f, hf, hfy⟩ := hd y η hη
    exact ⟨f, (hT1 _).2 ⟨f.2, hf⟩, hfy⟩
  obtain ⟨b, hb, hbψ, -⟩ := Realisation.exists_isFraming_of_dense (Ψ := T1) h1 h2
    (fun y => Metric.mem_closure_iff.2 fun η hη => by
      obtain ⟨f, hf, hfy⟩ := hd' y η hη
      exact ⟨_, ⟨f, hf, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩) subset_rfl R.forms_separate
  refine ⟨b, ((R.transportSign_iff_of_dense (fun f hf => ((hT1 f).1 hf).1) hd'
    (D := fun _ => bundleOperator J u π A) (fun _ _ => h1) (fun _ _ => h2) continuousOn_const hbψ
      hbψ).1 0 (left_mem_Icc.2 zero_le_one)).2 hb, ?_⟩
  exact (FarTopology.InstantonClosed.Cylinder.index_eq_of_isFraming h1.isLinearMap
    (fun w hw => (operatorMap hu hπ hA ⟨w, hw⟩).2) hb).2.2

/-- Complex framings on the part where the rotations agree. -/
theorem IsRotationPair.exists_isComplexFraming (h : IsRotationPair J u K I)
    (hu : IsBorderedCurve J i u) (hK : IsBoundaryRotation J i u K)
    {D : (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    {B : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hB : B ∈ bundlePotentials J u fun p => -(K p).comp (K p))
    (hD : ∀ w ∈ normalSections u i K, D w = bundleOperator J u (fun p => -(K p).comp (K p)) B w)
    (hDK : ∀ w ∈ normalSections u i K, ∀ p, D (fun q => K q (w q)) p = (K p).comp (D w p))
    (hDI : ∀ w ∈ normalSections u i K, (∀ p, agreement K I p (w p) = w p) →
      ∀ p v, agreement K I p (D w p v) = D w p v)
    {U1 : Submodule ℝ (S → E)}
    (hU1 : ∀ w, w ∈ U1 ↔ w ∈ normalSections u i K ∧ ∀ p, agreement K I p (w p) = w p)
    {T1 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT1 : ∀ f, f ∈ T1 ↔ f ∈ normalForms J u K ∧ ∀ p v, agreement K I p (f p v) = f p v) :
    ∃ c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      c.IsComplexFraming D (fun w p => K p (w p)) (fun f p => (K p).comp (f p)) U1 T1
        (pointForms S E) ∧ ∀ {A} (hA : A ∈ bundlePotentials J u (agreement K I)),
          (operatorMap hu (h.isSubbundle hu) hA).index = (c.n : ℤ) - c.m := by
  have hT1' (f) : f ∈ T1 ↔ f ∈ bundleForms J u (agreement K I) ∧
      ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 := by
    rw [hT1, mem_normalForms_iff, h.mem_bundleForms_iff]
    tauto
  -- the term of order zero of the part
  let A' (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E (agreement K I p)).comp (B p)
  have hA' : A' ∈ bundlePotentials J u (agreement K I) := fun w hw =>
    ⟨contMDiff_field_apply hu.contMDiff (h.isSubbundle hu).isSmoothAlong (Bundle.contMDiff_proj _)
      (hB w hw).1, fun p v => ⟨h.agreement_agreement _ _, by
        exact (congrArg (agreement K I p) ((hB w hw).2 p v).2).trans
          ((map_neg _ _).trans (congrArg Neg.neg (h.agreement_structure _ _)))⟩⟩
  obtain ⟨b, hb, hbi, hlin⟩ : ∃ b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      b.IsFraming D U1 T1 (pointForms S E) ∧
        (operatorMap hu (h.isSubbundle hu) hA').index = (b.n : ℤ) - b.m ∧
          IsLinearMap ℝ fun w : U1 => D w := by
    obtain rfl : U1 = sectionSpace hu (agreement K I) :=
      Submodule.ext fun w => (hU1 w).trans (h.mem_bundleSections_iff).symm
    have hop (w) (hw : w ∈ sectionSpace hu (agreement K I)) :
        bundleOperator J u (agreement K I) A' w = D w := funext fun p =>
      ContinuousLinearMap.ext fun v => by
        have h1 := (hU1 w).1 hw
        rw [← hDI w h1.1 h1.2, hD w h1.1]
        change agreement K I p _ + agreement K I p (B p (w p) v) =
          agreement K I p (-K p (K p _) + B p (w p) v)
        rw [map_add, map_neg, ← h.left_agreement, ← h.left_agreement, h.left_left_agreement,
          neg_neg]
    obtain ⟨b, hb, hbi⟩ := exists_isFraming_bundleOperator hu (h.isSubbundle hu) hA' hT1'
    refine ⟨b, (isFraming_congr hop b).1 hb, hbi, fun w w' => ?_, fun a w => ?_⟩
    · rw [← hop _ w.2, ← hop _ w'.2, ← hop _ (w + w').2]
      exact congrArg Subtype.val (map_add (operatorMap hu (h.isSubbundle hu) hA') w w')
    · rw [← hop _ w.2, ← hop _ (a • w).2]
      exact congrArg Subtype.val (map_smul (operatorMap hu (h.isSubbundle hu) hA') a w)
  have hJT (f) (hf : f ∈ T1) : (fun p => (K p).comp (f p)) ∈ T1 :=
    (hT1 _).2 ⟨comp_mem_normalForms hu.contMDiff h.left ((hT1 f).1 hf).1, fun p v => by
      rw [ContinuousLinearMap.comp_apply, ← h.left_agreement, ((hT1 f).1 hf).2]⟩
  obtain ⟨c, hc, -⟩ := FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming (Ψ := T1)
    (J := fun w p => K p (w p)) (J' := fun f p => (K p).comp (f p)) hb hb.1 hlin
    ⟨fun _ _ => funext fun _ => map_add _ _ _, fun _ _ => funext fun _ => map_smul _ _ _⟩
    (fun w hw => (hU1 _).2 ⟨hK.2 w ((hU1 w).1 hw).1, fun p => by
      rw [← h.left_agreement, ((hU1 w).1 hw).2]⟩)
    (fun w hw => funext fun p => ((hU1 w).1 hw).1.2.1 p)
    ⟨fun _ _ => funext fun _ => ContinuousLinearMap.comp_add _ _ _,
      fun _ _ => funext fun _ => ContinuousLinearMap.comp_smul _ _ _⟩ hJT
    (fun f hf => funext fun p => ContinuousLinearMap.ext fun v => (((hT1 f).1 hf).1.2.1 p v).1) hJT
    (fun w hw => funext (hDK w ((hU1 w).1 hw).1))
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨fun _ _ => map_add _ _ _, fun _ _ => map_smul _ _ _⟩)
    (fun w _ h => funext fun p =>
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun a => h _ ⟨p, a, rfl⟩)
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨p, -a.comp (K p), rfl⟩)
  obtain ⟨-, -, -, -, -, -, -, hc'⟩ := id hc
  refine ⟨c, hc, fun hA => ?_⟩
  have h1 := hb.index_eq hlin hc'
  rw [index_operatorMap_eq hu (h.isSubbundle hu) hA hA', hbi]
  omega

theorem IsRotationPair.exists_isComplexFraming_conjugate (h : IsRotationPair J u K I)
    (hu : IsBorderedCurve J i u) (hK : IsBoundaryRotation J i u K)
    {D : (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    {B : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hB : B ∈ bundlePotentials J u fun p => -(K p).comp (K p))
    (hD : ∀ w ∈ normalSections u i K, D w = bundleOperator J u (fun p => -(K p).comp (K p)) B w)
    (hDK : ∀ w ∈ normalSections u i K, ∀ p, D (fun q => K q (w q)) p = (K p).comp (D w p) ∧
      D (fun q => I q (w q)) p = (I p).comp (D w p))
    {U0 : Submodule ℝ (S → E)} (hU : ∀ w, w ∈ U0 ↔ w ∈ normalSections u i K)
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT : ∀ f, f ∈ T0 ↔ f ∈ normalForms J u K) (hlin : IsLinearMap ℝ fun w : U0 => D w) :
    ∃ f g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      f.IsComplexFraming D (fun w p => K p (w p)) (fun f p => (K p).comp (f p)) U0 T0
        (pointForms S E) ∧
      g.IsComplexFraming D (fun w p => I p (w p)) (fun f p => (I p).comp (f p)) U0 T0
        (pointForms S E) ∧
      ∀ {A} (hA : A ∈ bundlePotentials J u (agreement K fun p => -I p)),
        relSign D (U0 : Set (S → E)) T0 (pointForms S E) f g =
          ((-1 : ℤˣ) ^ ((operatorMap hu (h.neg.isSubbundle hu) hA).index / 2) : ℤˣ) := by
  let P : (S → E) →ₗ[ℝ] S → E :=
    LinearMap.pi fun p => (agreement K I p).toLinearMap ∘ₗ LinearMap.proj p
  let R : (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →ₗ[ℝ] S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    LinearMap.pi fun p => (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E
      (agreement K I p)).toLinearMap ∘ₗ LinearMap.proj p
  have hP (w p) : P w p = agreement K I p (w p) := rfl
  have hR (f p) : R f p = (agreement K I p).comp (f p) := rfl
  have hUK {w} (hw : w ∈ U0) : (fun p => K p (w p)) ∈ U0 := (hU _).2 (hK.2 w ((hU w).1 hw))
  have hUI {w} (hw : w ∈ U0) : (fun p => I p (w p)) ∈ U0 :=
    (hU _).2 (h.apply_mem_normalSections hK ((hU w).1 hw))
  have hPU (w) (hw : w ∈ U0) : P w ∈ U0 := by
    convert U0.smul_mem (-(1 / 2)) (U0.add_mem (hUK (hUK hw)) (hUK (hUI hw))) using 1
    exact funext fun p => agreement_apply p (w p)
  have hDP (w) (hw : w ∈ U0) : D (P w) = R (D w) := by
    have h1 := (congrArg D (funext fun p => agreement_apply p (w p) : P w =
      (-(1 / 2) : ℝ) • ((fun p => K p (K p (w p))) + fun p => K p (I p (w p))))).trans
      ((hlin.map_smul _ ⟨_, U0.add_mem (hUK (hUK hw)) (hUK (hUI hw))⟩).trans
        (congrArg _ (hlin.map_add ⟨_, hUK (hUK hw)⟩ ⟨_, hUK (hUI hw)⟩)))
    rw [h1]
    refine funext fun p => ContinuousLinearMap.ext fun v => ?_
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
      ((hDK _ ((hU _).1 (hUK hw)) p).1.trans (congrArg (K p).comp (hDK w ((hU w).1 hw) p).1))
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
      ((hDK _ ((hU _).1 (hUI hw)) p).1.trans (congrArg (K p).comp (hDK w ((hU w).1 hw) p).2))
    exact (congrArg ((-(1 / 2) : ℝ) • ·) (congrArg₂ (· + ·) h2 h3)).trans
      (agreement_apply p (D w p v)).symm
  have hDπ (w) (hw : w ∈ U0) (p v) : K p (K p (D w p v)) = -D w p v := by
    have h1 : (fun q => K q (K q (w q))) = -w := funext ((hU w).1 hw).2.1
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
      ((hDK _ ((hU _).1 (hUK hw)) p).1.trans (congrArg (K p).comp (hDK w ((hU w).1 hw) p).1))
    rw [h1, show D (-w) = -D w from hlin.map_neg ⟨w, hw⟩] at h2
    exact h2.symm
  have hKT {f} (hf : f ∈ T0) : (fun p => (K p).comp (f p)) ∈ T0 :=
    (hT _).2 (comp_mem_normalForms hu.contMDiff h.left ((hT f).1 hf))
  have hIT {f} (hf : f ∈ T0) : (fun p => (I p).comp (f p)) ∈ T0 := by
    have h1 : normalForms J u I = normalForms J u K := by simp only [normalForms, h.apply_apply]
    exact (hT _).2 (h1 ▸ comp_mem_normalForms hu.contMDiff h.right (h1 ▸ (hT f).1 hf))
  have hRT (f) (hf : f ∈ T0) : R f ∈ T0 := by
    convert T0.smul_mem (-(1 / 2)) (T0.add_mem (hKT (hKT hf)) (hKT (hIT hf))) using 1
    exact funext fun p => ContinuousLinearMap.ext fun v => agreement_apply p (f p v)
  let U1 := U0 ⊓ LinearMap.eqLocus P LinearMap.id
  let U2 := U0 ⊓ LinearMap.ker P
  let T1 := T0 ⊓ LinearMap.eqLocus R LinearMap.id
  let T2 := T0 ⊓ LinearMap.ker R
  have hU1 (w) : w ∈ U1 ↔ w ∈ U0 ∧ P w = w := Iff.rfl
  have hU2 (w) : w ∈ U2 ↔ w ∈ U0 ∧ P w = 0 := Iff.rfl
  have hT1 (f) : f ∈ T1 ↔ f ∈ T0 ∧ R f = f := Iff.rfl
  have hT2 (f) : f ∈ T2 ↔ f ∈ T0 ∧ R f = 0 := Iff.rfl
  -- the second part in terms of the opposite rotation
  have hneg (p) (e : E) (he : K p (K p e) = -e) :
      agreement K I p e = 0 ↔ agreement K (fun p => -I p) p e = e := by
    rw [eq_sub_of_add_eq (agreement_add_agreement_neg (K := K) (I := I) p e), he, neg_neg,
      sub_eq_zero, eq_comm]
  have hagree (p) (e : E) (he : agreement K I p e = e) : I p e = K p e := by
    rw [← he, h.right_agreement]
  have hopp (p) (e : E) (he : K p (K p e) = -e) (he' : agreement K I p e = 0) : I p e = -K p e := by
    have h1 := h.neg.right_agreement p e
    rw [(hneg p e he).1 he'] at h1
    rw [← h1, neg_apply, neg_neg]
  obtain ⟨b, hb, -⟩ := h.exists_isComplexFraming hu hK hB hD (fun w hw p => (hDK w hw p).1)
    (fun w hw hw' p v => congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p v)
      ((hDP w ((hU w).2 hw)).symm.trans (congrArg D (funext hw'))))
    (U1 := U1) (fun w => (hU1 w).trans (and_congr (hU w) funext_iff)) (T1 := T1)
    (fun f => (hT1 f).trans (and_congr (hT f) (by
      rw [funext_iff]
      exact forall_congr' fun p => ContinuousLinearMap.ext_iff)))
  obtain ⟨c, hc, hci⟩ := h.neg.exists_isComplexFraming hu hK hB hD (fun w hw p => (hDK w hw p).1)
    (fun w hw hw' p v => (hneg p _ (hDπ w ((hU w).2 hw) p v)).1 (by
      have h1 : P w = 0 := funext fun p => (hneg p _ (hw.2.1 p)).2 (hw' p)
      have h2 := hDP w ((hU w).2 hw)
      rw [h1, show D 0 = 0 from hlin.map_zero] at h2
      exact (congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p v) h2).symm))
    (U1 := U2) (fun w => (hU2 w).trans (by
      rw [hU, funext_iff]
      exact and_congr_right fun hw => forall_congr' fun p => hneg p _ (hw.2.1 p))) (T1 := T2)
    (fun f => (hT2 f).trans (by
      rw [hT, funext_iff]
      exact and_congr_right fun hf => forall_congr' fun p => ContinuousLinearMap.ext_iff.trans
        (forall_congr' fun v => hneg p _ (hf.2.1 p v).1)))
  obtain ⟨f, g, hf, hg, -, -, hfg⟩ := FloerAnalysis.Orientation.exists_isComplexFraming_conjugate
    (P := P) (R := R) hlin hU1 hU2 hT1 hT2
    (fun w hw => ⟨hPU w hw, funext fun p => h.agreement_agreement p (w p)⟩)
    (fun f hf => ⟨hRT f hf, funext fun p => ContinuousLinearMap.ext fun v =>
      h.agreement_agreement p (f p v)⟩) hDP
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨p, a.comp (agreement K I p), rfl⟩)
    (by
      rintro - ⟨p, a, rfl⟩
      exact ⟨p, a - a.comp (agreement K I p), funext fun w => map_sub a _ _⟩)
    (K := LinearMap.pi fun p => (K p).toLinearMap ∘ₗ LinearMap.proj p)
    (I := LinearMap.pi fun p => (I p).toLinearMap ∘ₗ LinearMap.proj p)
    (K' := fun f p => (K p).comp (f p)) (I' := fun f p => (I p).comp (f p))
    (fun w hw => funext fun p => (h.left_agreement p (w p)).symm)
    (fun w hw => funext fun p => hagree p _ (congrFun hw.2 p))
    (fun w hw => funext fun p => hopp p _ (((hU w).1 hw.1).2.1 p) (congrFun hw.2 p))
    (fun f hf => funext fun p => ContinuousLinearMap.ext fun v => hagree p _
      (congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p v) hf.2))
    (fun f hf => funext fun p => ContinuousLinearMap.ext fun v => hopp p _
      (((hT f).1 hf.1).2.1 p v).1
        (congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p v) hf.2))
    (fun f hf => funext fun p => ContinuousLinearMap.ext fun v => (((hT f).1 hf.1).2.1 p v).1) hb hc
  refine ⟨f, g, hf, hg, fun hA => ?_⟩
  rw [relSign_comm hlin, hfg, hci hA]
  obtain ⟨k, l, -, -, -, rfl, -⟩ := hc
  have h1 : ((l * 2 : ℕ) - (k * 2 : ℕ) : ℤ) / 2 = l - k := by push_cast; omega
  have h2 : (k * 2 + l * 2) / 2 = l + k := by omega
  change (-1) ^ ((k * 2 + l * 2) / 2) =
    (((-1 : ℤˣ) ^ (((l * 2 : ℕ) - (k * 2 : ℕ) : ℤ) / 2) : ℤˣ) : ℤ)
  rw [h1, h2, zpow_sub, zpow_natCast, zpow_natCast, Int.units_inv_eq_self, ← pow_add]
  simp

/-- **Signs for commuting rotations.** -/
theorem HasRotationSign.of_pair (hu : IsBorderedCurve J i u) (hK : IsBoundaryRotation J i u K)
    (h : IsRotationPair J u K I) (hA : A ∈ bundlePotentials J u (agreement K fun p => -I p))
    {σ : ℤˣ} (hσ : HasRotationSign J i u K σ) : HasRotationSign J i u I
      (σ * (-1) ^ ((operatorMap hu (h.neg.isSubbundle hu) hA).index / 2) : ℤˣ) := by
  obtain ⟨hπ, hsec, A₀, hA₀, hop⟩ := isSubbundle_normal hu h.left
  obtain ⟨B, hB, hBc⟩ := h.exists_potential hu
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := K) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i K := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(K p).comp (K p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by rw [mem_normalForms_iff, hT'])
  -- the path of operators
  have hr (r : ℝ) : (fun p => r • B p) ∈ bundlePotentials J u fun p => -(K p).comp (K p) :=
    fun w hw => (hT' _).1 (T0.smul_mem r ((hT' _).2 (hB w hw)))
  have hc : Continuous fun r : ℝ => L ⟨_, hr r⟩ := hcont (fun r : ℝ => ⟨_, hr r⟩) fun w hw =>
    continuous_field_smul (by fun_prop) ((hB w hw).1.continuous.comp continuous_snd)
  have hR' (r : ℝ) : R.Realises
      (bundleOperator J u (fun p => -(K p).comp (K p)) fun p => r • B p) (L ⟨_, hr r⟩) :=
    (hR ⟨_, hr r⟩).1
  have hle : T1 ≤ T0 := fun f hf => ((hT1' f).1 hf).1
  have hd' (y : V) (η : ℝ) (hη : 0 < η) : ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η := by
    obtain ⟨f, hf, hfy⟩ := hd y η hη
    exact ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩
  -- the framings at the end
  have hB1 : (fun p => (1 : ℝ) • B p) = B := funext fun p => one_smul ℝ (B p)
  have hlin := hB1 ▸ (hR' 1).isLinearMap
  obtain ⟨f, g, hf, hg, hfg⟩ := h.exists_isComplexFraming_conjugate hu hK hB (fun _ _ => rfl) hBc
    (Set.ext_iff.1 hU) (Set.ext_iff.1 hT1) hlin
  have hf' : f.IsFraming (bundleOperator J u (fun p => -(K p).comp (K p)) B) U0 T1
      (pointForms S E) := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hf
    exact h
  have hg' : g.IsFraming (bundleOperator J u (fun p => -(K p).comp (K p)) B) U0 T1
      (pointForms S E) := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hg
    exact h
  -- the sign of the path
  have h0 : Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
      Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (bundleOperator J u (fun p => -(K p).comp (K p)) fun p => (0 : ℝ) • B p) U0 T1
        (pointForms S E) := by
    refine (isFraming_congr (fun w hw => ?_) _).1 (hU ▸ hT1 ▸ hσ.isFraming)
    rw [hop 0 w (hU ▸ hw)]
    exact congrArg (bundleOperator J u _ · w)
      (funext fun p => (zero_smul ℝ (A₀ p)).trans (zero_smul ℝ (B p)).symm)
  obtain ⟨s, hs⟩ := R.exists_transportSign (fun r _ => hR' r) (fun r _ => (hR ⟨_, hr r⟩).2)
    hc.continuousOn ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ f
  replace hs := ((R.transportSign_iff_of_dense hle hd' (fun r _ => hR' r)
    (fun r _ => (hR ⟨_, hr r⟩).2) hc.continuousOn (fun j => j.elim0) hf'.1).2 s).2 hs
  obtain ⟨τ, rfl⟩ := hs.isUnit (fun r _ => (hR' r).isLinearMap) h0 (by
    beta_reduce
    rwa [hB1])
  have hI : (fun p => -(I p).comp (I p)) = fun p => -(K p).comp (K p) :=
    funext fun p => ContinuousLinearMap.ext fun e => congrArg Neg.neg (h.apply_apply p e)
  have hI1 : normalSections u i I = normalSections u i K := by
    simp only [normalSections, h.apply_apply]
  have hI2 : normalForms J u I = normalForms J u K := by simp only [normalForms, h.apply_apply]
  have h2 := transportSign_change_right (D := fun r : ℝ =>
    bundleOperator J u (fun p => -(K p).comp (K p)) fun p => r • B p) (hR' 1).isLinearMap (by
      beta_reduce
      rwa [hB1]) (by
      beta_reduce
      rwa [hB1]) hs
  beta_reduce at h2
  rw [hB1, hfg hA, ← Units.val_mul] at h2
  rw [hU, hT1] at hf hg hs h2
  obtain rfl := (hasRotationSign_of_commute hu hK hB hf (fun w hw p => (hBc w hw p).1) hs).unique
    hu.isAlmostComplexStructure hK hσ
  refine hasRotationSign_of_commute hu (h.isBoundaryRotation hK) (A := B) ?_ (c := g) ?_ ?_ ?_
  · rwa [hI]
  · rwa [hI, hI1, hI2]
  · rw [hI, hI1]
    exact fun w hw p => (hBc w hw p).2
  · rwa [hI, hI1, hI2]

end BareCurves
