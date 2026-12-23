/-
Signs of curves with all forms as right-hand sides.
-/
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Signs with all forms as right-hand sides

The sign of a curve is defined with forms that vanish near the boundary, and with one complex
framing of an operator that commutes with the rotation.  It may be computed with all forms and with
any complex framing.

## Main results

* `BareCurves.HasRotationSign.transportSign`: the sign along the normal operators.
* `BareCurves.hasRotationSign_of_transportSign`: the sign along other paths of operators.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- Signs against complex framings may be computed with all forms in place of those that vanish near
the boundary, and with any other complex framing. -/
private theorem transportSign_isComplexFraming_iff (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I)
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)))
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p))
    {c g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hc : c.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (normalForms J u I) (pointForms S E))
    (hg : g.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) {σ : ℤ} :
    TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
      (normalSections u i I) (normalForms J u I) (pointForms S E) noBorder c σ ↔
    TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        noBorder g σ := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -⟩ := exists_bundleRealisation hu hπ
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  let B (r : ℝ) : bundlePotentials J u fun p => -(I p).comp (I p) :=
    ⟨fun p => r • A p, fun w hw => (hT' _).1 (T0.smul_mem r ((hT' _).2 (hA w hw)))⟩
  have hB1 : (B 1).1 = A := funext fun p => one_smul ℝ (A p)
  -- all forms
  obtain ⟨k, l, ψ, Q, M, h1, h2, h3⟩ := hc
  have h4 := (transportSign_bundleForms_iff hu hI.1 hA h3.1 h3.1).1 1 (right_mem_Icc.2 zero_le_one)
  have hsign := (transportSign_bundleForms_iff hu hI.1 hA (f := noBorder) (fun j => j.elim0)
    h3.1).2 σ
  rw [show (fun p => (1 : ℝ) • A p) = A from hB1] at h4
  replace h4 := h4.1 h3
  rw [← hU] at h2
  rw [← hU, ← hT] at hg h4 hsign ⊢
  -- the other framing
  obtain ⟨K, hK, hK2⟩ := hI.1.exists_structure fun p v =>
    congrArg (fun T : E →L[ℝ] E => T v) (hu.isAlmostComplexStructure.comp_self (u p))
  have h5 (f) (hf : f ∈ T0) : (fun p => (I p).comp (f p)) = fun p => (K p).comp (f p) :=
    funext fun p => ContinuousLinearMap.ext fun v =>
      hK p _ (neg_eq_iff_eq_neg.1 (((hT' f).1 hf).2 p v).1)
  have h6 := hB1 ▸ (hR (B 1)).1
  have key {b b' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
      (hb : b.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
        (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) U0 T0 (pointForms S E))
      (hb' : b'.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
        (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) U0 T0 (pointForms S E))
      (h : TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) (B r).1)
        (U0 : Set (S → E)) T0 (pointForms S E) noBorder b σ) :
      TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) (B r).1)
        (U0 : Set (S → E)) T0 (pointForms S E) noBorder b' σ := by
    obtain ⟨-, -, -, -, -, -, -, h7⟩ := id hb
    obtain ⟨-, -, -, -, -, -, -, h8⟩ := id hb'
    have h9 := transportSign_change_right (hR (B 1)).1.isLinearMap (hB1.symm ▸ h7) (hB1.symm ▸ h8) h
    rwa [hB1, relSign_complexFramings h6.isLinearMap
      (fun w hw => (hU' _).2 (hI.2 w ((hU' w).1 hw))) (K := {
        toFun := fun g p => (K p).comp (g p)
        map_add' := fun g g' => funext fun p => ContinuousLinearMap.comp_add _ _ _
        map_smul' := fun a g => funext fun p => ContinuousLinearMap.comp_smul _ _ _ })
      h5 (fun w hw => (funext (hcomm w ((hU' w).1 hw))).trans (h5 _ (h6.mapsTo ⟨w, hw⟩)))
      (fun g => funext fun p => ContinuousLinearMap.ext fun v => hK2 p _) hb hb'
      (h7.index_eq h6.isLinearMap h8), mul_one] at h9
  exact hsign.trans ⟨key ⟨k, l, ψ, Q, M, h1, h2, h4⟩ hg, key hg ⟨k, l, ψ, Q, M, h1, h2, h4⟩⟩

/-- **The sign of a curve** is the sign along its normal operators, with all forms and any complex
framing of the last operator. -/
theorem HasRotationSign.transportSign {σ : ℤ} (h : HasRotationSign J i u I σ)
    (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    {g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p))
      (fun h p => (I p).comp (h p)) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) :
    TransportSign (normalOperator J u I) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) noBorder g σ := by
  obtain ⟨A, hA, -, hA'⟩ := exists_normalPotential hu hI.1
  have hone (w) (hw : w ∈ normalSections u i I) :
      normalOperator J u I 1 w = bundleOperator J u (fun p => -(I p).comp (I p)) A w := by
    rw [hA' 1 w hw]
    exact congrArg (bundleOperator J u _ · w) (funext fun p => one_smul ℝ (A p))
  obtain ⟨c, ⟨k, l, ψ, Q, M, h1, h2, h3⟩, h⟩ := h
  obtain ⟨k', l', ψ', Q', M', h1', h2', h3'⟩ := hg
  refine transportSign_congr (fun r _ w hw => (hA' r w hw).symm)
    ((transportSign_isComplexFraming_iff hu hI hA (fun w hw p => ?_)
      ⟨k, l, ψ, Q, M, h1, h2, (isFraming_congr hone c).1 h3⟩
      ⟨k', l', ψ', Q', M', h1', h2', (isFraming_congr hone g).1 h3'⟩).1
        (transportSign_congr (fun r _ w hw => hA' r w hw) h))
  rw [← hone w hw, ← hone _ (hI.2 w hw)]
  exact normalOperator_one_rotate hI.1 hw.2.1 p

/-- **The sign from other operators.**  The sign may be read off any operator that commutes with the
rotation, with all forms, along any path of operators that begins without a term of order zero. -/
theorem hasRotationSign_of_transportSign (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) {A : ℝ → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ t, A t ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hAc : ∀ w, IsSmoothAlong u w → Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, A q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (hA0 : A 0 = 0)
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) (A 1) (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) (A 1) w p))
    {g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) (A 1))
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) {σ : ℤˣ}
    (h : TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p)) (A t))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        noBorder g σ) : HasRotationSign J i u I σ := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by
      rw [hT']
      simp [normalForms, bundleForms, neg_eq_iff_eq_neg, and_assoc])
  -- the homotopy to the straight path
  let C (q : ℝ × ℝ) : bundlePotentials J u fun p => -(I p).comp (I p) :=
    ⟨fun p => (1 - q.1) • A q.2 p + (q.1 * q.2) • A 1 p, fun w hw => (hT' _).1 (T0.add_mem
      (T0.smul_mem (1 - q.1) ((hT' _).2 (hA q.2 w hw)))
      (T0.smul_mem (q.1 * q.2) ((hT' _).2 (hA 1 w hw))))⟩
  have hC : Continuous fun q => L (C q) := hcont C fun w hw => continuous_field_add
    (continuous_field_smul (by fun_prop) ((hAc w hw).comp
      (g := fun q : ℝ × TangentBundle (𝓡∂ 2) S => _)
      (f := fun q : (ℝ × ℝ) × TangentBundle (𝓡∂ 2) S => (q.1.2, q.2)) (by fun_prop)))
    (continuous_field_smul (by fun_prop) ((hA 1 w hw).1.continuous.comp continuous_snd))
  have hC0 (t : ℝ) : (C (0, t)).1 = A t := funext fun p => by simp only [C]; module
  have hC1 (t : ℝ) : (C (1, t)).1 = fun p => t • A 1 p := funext fun p => by simp only [C]; module
  have hC2 (s : ℝ) : (C (s, 0)).1 = 0 := funext fun p => by
    simp only [C, hA0, Pi.zero_apply]; module
  have hC3 (s : ℝ) : (C (s, 1)).1 = A 1 := funext fun p => by simp only [C]; module
  rw [← hU, ← hT] at h
  have h1 := h.isFraming σ.ne_zero
  rw [hA0] at h1
  obtain ⟨s, hs⟩ := R.exists_transportSign (Dt := fun t => bundleOperator J u _ (C (1, t)).1)
    (fun t _ => (hR _).1) (fun t _ => (hR _).2) (hC.comp (by fun_prop)).continuousOn noBorder g
  have h2 := R.transportSign_eq_of_square (D := fun q => bundleOperator J u _ (C q).1)
    (fun q _ => (hR _).1) (fun q _ => (hR _).2) hC.continuousOn (fun s _ => by rw [hC2]; exact h1.1)
    (fun s _ => by rw [hC3]; exact h1.2) (by simpa only [hC0] using h) hs
  subst h2
  -- a complex framing by forms that vanish near the boundary
  have hd' (y : V) (η : ℝ) (hη : 0 < η) : ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η := by
    obtain ⟨f, hf, hfy⟩ := hd y η hη
    exact ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩
  obtain ⟨b, hb, hbψ, -⟩ := Realisation.exists_isFraming_of_dense (Ψ := T1) (hR ⟨A 1, hA 1⟩).1
    (hR _).2 (fun y => Metric.mem_closure_iff.2 fun η hη => by
      obtain ⟨f, hf, hfy⟩ := hd' y η hη
      exact ⟨_, ⟨f, hf, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩) subset_rfl R.forms_separate
  obtain ⟨c, hc⟩ := hI.exists_isComplexFraming hu.contMDiff hU (hR ⟨A 1, hA 1⟩).1.isLinearMap hcomm
    (b := b) (by
      rw [← hU, ← hT1]
      exact ((R.transportSign_iff_of_dense (fun f hf => ((hT1' f).1 hf).1) hd'
        (fun _ _ => (hR ⟨A 1, hA 1⟩).1) (fun _ _ => (hR _).2) continuousOn_const hbψ hbψ).1 0
          (left_mem_Icc.2 zero_le_one)).2 hb)
  refine hasRotationSign_of_commute hu hI (hA 1) hc hcomm
    ((transportSign_isComplexFraming_iff hu hI (hA 1) hcomm hc hg).2 ?_)
  simpa only [hC1, hU, hT] using hs

end BareCurves

end
