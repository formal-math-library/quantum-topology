/-
The sign of a curve along a path of rotations of its normal planes.
-/
import Canon.Lemmas.BareCurves.Linear.BorderSign
import Canon.Lemmas.BareCurves.Linear.BundleRealisation
import Canon.Lemmas.BareCurves.Linear.FamilyEquation
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.BareCurves.Linear.Rotation
import Canon.Lemmas.BareCurves.Linear.SignUnique
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ComplexPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.DenseTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings

/-!
# The sign along a path of rotations

The sign of a curve is read off a rotation of its normal planes and a normal operator that commutes
with it.  Such operators are joined by a path, and so are the rotations of a path: along a path the
operators which commute with the rotations are Fredholm, and their complex framings form a path,
which has the sign one.

## Main results

* `BareCurves.exists_transportSign_of_path`: the sign is constant along a path of rotations and of
  operators that commute with them.
* `BareCurves.HasBorderSign.of_path`: **the sign is constant along a path of rotations** of the same
  planes.
* `BareCurves.hasBorderSign_of_commute`, `BareCurves.hasRotationSign_of_commute`: the sign may be
  read off every operator that commutes with the rotation.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  [CompactSpace S]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- A rotation of the normal planes extends to complex structures on the tangent spaces. -/
theorem _root_.SkeinCount.IsNormalRotation.exists_structure {I : S → E →L[ℝ] E}
    (hI : IsNormalRotation J u I)
    (hJ : ∀ p v, structureAt J (u p) (structureAt J (u p) v) = -v) :
    ∃ K : S → E →L[ℝ] E, (∀ p v, I p (I p v) = -v → I p v = K p v) ∧ ∀ p v, K p (K p v) = -v := by
  let K (p : S) : E →L[ℝ] E := I p + (structureAt J (u p)).comp (.id ℝ E + (I p).comp (I p))
  have hK (p : S) (v : E) : K p v = I p v + structureAt J (u p) (v + I p (I p v)) := rfl
  refine ⟨K, fun p v hv => by simp [hK, hv], fun p v => ?_⟩
  have h1 : I p (K p v) = I p (I p v) := by
    rw [hK, map_add, (hI.2 p _).2.2, map_add, (hI.2 p v).2.1, add_neg_cancel, map_zero, add_zero]
  rw [hK p (K p v), h1, (hI.2 p v).2.1, hK, add_neg_cancel_comm, hJ]
  abel

omit [CompactSpace S] in
/-- The forms with values in the planes of a rotation are turned. -/
theorem comp_mem_bundleForms {I I' : S → E →L[ℝ] E} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : IsNormalRotation J u I) (hp : ∀ p e, I p (I p e) = I' p (I' p e))
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : f ∈ bundleForms J u (fun p => -(I' p).comp (I' p))) :
    (fun p => (I p).comp (f p)) ∈ bundleForms J u (fun p => -(I' p).comp (I' p)) := by
  refine ⟨contMDiff_field_apply hu hI.1 (Bundle.contMDiff_proj _) hf.1, fun p v => ⟨?_, ?_⟩⟩
  · simp only [neg_apply, ContinuousLinearMap.comp_apply, ← hp, (hI.2 p _).2.1, neg_neg]
  · simp only [ContinuousLinearMap.comp_apply, (hf.2 p v).2, map_neg, (hI.2 p _).2.2]

omit [FiniteDimensional ℝ E] in
/-- The product of a continuous field along a map and a continuous function. -/
theorem continuous_field_smul {Θ : Type*} [TopologicalSpace Θ] {g : Θ → X} {w : Θ → E} {r : Θ → ℝ}
    (hr : Continuous r) (hw : Continuous fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    Continuous fun q => (⟨g q, r q • w q⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨h1, h2⟩ := (FiberBundle.continuousAt_totalSpace E _).1 (hw.continuousAt (x := q))
  exact (FiberBundle.continuousAt_totalSpace E _).2 ⟨h1, (hr.continuousAt.smul h2).congr
    (.of_forall fun z => (map_smul (tangentCoordChange 𝓘(ℝ, E) (g z) (g q) (g z)) _ _).symm)⟩

omit [FiniteDimensional ℝ E] in
/-- The sum of two continuous fields along a map. -/
theorem continuous_field_add {Θ : Type*} [TopologicalSpace Θ] {g : Θ → X} {w w' : Θ → E}
    (hw : Continuous fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hw' : Continuous fun q => (⟨g q, w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    Continuous fun q => (⟨g q, w q + w' q⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨h1, h2⟩ := (FiberBundle.continuousAt_totalSpace E _).1 (hw.continuousAt (x := q))
  obtain ⟨-, h3⟩ := (FiberBundle.continuousAt_totalSpace E _).1 (hw'.continuousAt (x := q))
  exact (FiberBundle.continuousAt_totalSpace E _).2 ⟨h1, (h2.add h3).congr
    (.of_forall fun z => (map_add (tangentCoordChange 𝓘(ℝ, E) (g z) (g q) (g z)) _ _).symm)⟩

/-- Framings and signs may be computed with all forms with values in the planes, in place of those
that vanish near the boundary. -/
theorem transportSign_bundleForms_iff (hu : IsBorderedCurve J i u) {I : S → E →L[ℝ] E}
    (hI : IsNormalRotation J u I) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)))
    {f g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hf : ∀ j, f.ψ j ∈ normalForms J u I) (hg : ∀ j, g.ψ j ∈ normalForms J u I) :
    (∀ r ∈ Icc (0 : ℝ) 1,
      (f.IsFraming (bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
        (normalSections u i I) (normalForms J u I) (pointForms S E) ↔
      f.IsFraming (bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
        (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E))) ∧
    ∀ σ : ℤ,
      TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
        (normalSections u i I) (normalForms J u I) (pointForms S E) f g σ ↔
      TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
        (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
          f g σ := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by rw [mem_normalForms_iff, hT'])
  let B (r : ℝ) : bundlePotentials J u fun p => -(I p).comp (I p) :=
    ⟨fun p => r • A p, fun w hw => (hT' _).1 (T0.smul_mem r ((hT' _).2 (hA w hw)))⟩
  have hL : Continuous fun r => L (B r) := hcont B fun w hw =>
    continuous_field_smul (by fun_prop) ((hA w hw).1.continuous.comp continuous_snd)
  rw [hsec, ← hU, ← hT, ← hT1]
  exact (R.transportSign_iff_of_dense (fun f hf => ((hT1' f).1 hf).1)
    (fun y η hη => let ⟨f, hf, hfy⟩ := hd y η hη; ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩)
    (fun t _ => (hR (B t)).1) (fun t _ => (hR (B t)).2) hL.continuousOn
    (fun j => (Set.ext_iff.1 hT1 _).2 (hf j)) fun j => (Set.ext_iff.1 hT1 _).2 (hg j))

variable {I : ℝ → S → E →L[ℝ] E} {A : ℝ → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **Signs along a path of rotations.** -/
theorem exists_transportSign_of_path (hu : IsBorderedCurve J i u)
    (hI : ∀ t, IsBoundaryRotation J i u (I t)) (hp : ∀ t p e, I t p (I t p e) = I 0 p (I 0 p e))
    (hIc : ∀ f ∈ bundleForms J u (fun p => -(I 0 p).comp (I 0 p)),
      Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, I q.1 q.2.1 (f q.2.1 q.2.2)⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hIp : ∀ p, Continuous fun t => I t p)
    (hA : ∀ t, A t ∈ bundlePotentials J u (fun p => -(I 0 p).comp (I 0 p)))
    (hAc : ∀ w, IsSmoothAlong u w → Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, A q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hcomm : ∀ t, ∀ w ∈ normalSections u i (I 0), ∀ p,
      bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t) (fun q => I t q (w q)) p =
        (I t p).comp (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t) w p))
    {b c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hc : c.IsComplexFraming (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A 0))
      (fun w p => I 0 p (w p)) (fun h p => (I 0 p).comp (h p)) (normalSections u i (I 0))
      (normalForms J u (I 0)) (pointForms S E)) {σ : ℤˣ}
    (h : TransportSign (fun r => bundleOperator J u (fun p => -(I 0 p).comp (I 0 p))
        fun p => r • A 0 p) (normalSections u i (I 0))
      (bundleForms J u fun p => -(I 0 p).comp (I 0 p)) (pointForms S E) b c σ) :
    ∃ c' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      c'.IsComplexFraming (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A 1))
        (fun w p => I 1 p (w p)) (fun h p => (I 1 p).comp (h p)) (normalSections u i (I 0))
        (normalForms J u (I 0)) (pointForms S E) ∧
      TransportSign (fun r => bundleOperator J u (fun p => -(I 0 p).comp (I 0 p))
          fun p => r • A 1 p) (normalSections u i (I 0))
        (bundleForms J u fun p => -(I 0 p).comp (I 0 p)) (pointForms S E) b c' σ := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu (hI 0).1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, hd, htgt, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I 0) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i (I 0) := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I 0 p).comp (I 0 p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by
      rw [hT']
      simp [normalForms, bundleForms, neg_eq_iff_eq_neg, and_assoc])
  have hle : T1 ≤ T0 := fun f hf => ((hT1' f).1 hf).1
  have hd' (y : V) (η : ℝ) (hη : 0 < η) : ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η := by
    obtain ⟨f, hf, hfy⟩ := hd y η hη
    exact ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩
  -- the same signs with forms that vanish near the boundary
  have hsign {B : ℝ → bundlePotentials J u fun p => -(I 0 p).comp (I 0 p)}
      (hB : Continuous fun t => L (B t))
      {f g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} (hf : ∀ j, f.ψ j ∈ T1)
      (hg : ∀ j, g.ψ j ∈ T1) := R.transportSign_iff_of_dense hle hd' (fun t _ => (hR (B t)).1)
    (fun t _ => (hR (B t)).2) hB.continuousOn hf hg
  have hL : Continuous fun t => L ⟨A t, hA t⟩ := hcont (fun t => ⟨A t, hA t⟩) hAc
  have hsec' (t : ℝ) : normalSections u i (I t) = normalSections u i (I 0) := by
    simp [normalSections, hp t]
  have hform' (t : ℝ) : normalForms J u (I t) = normalForms J u (I 0) := by
    simp [normalForms, hp t]
  -- complex framings
  have hex (t : ℝ) : ∃ c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      c.IsComplexFraming (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t))
        (fun w p => I t p (w p)) (fun h p => (I t p).comp (h p)) U0 T1 (pointForms S E) := by
    obtain ⟨b, hb1, hbψ, -⟩ := Realisation.exists_isFraming_of_dense (Ψ := T1) (hR ⟨A t, hA t⟩).1
      (hR ⟨A t, hA t⟩).2 (fun y => Metric.mem_closure_iff.2 fun η hη => by
        obtain ⟨f, hf, hfy⟩ := hd' y η hη
        exact ⟨_, ⟨f, hf, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩) subset_rfl R.forms_separate
    obtain ⟨c, hc⟩ := (hI t).exists_isComplexFraming hu.contMDiff (hU.trans (hsec' t).symm)
      (hR ⟨A t, hA t⟩).1.isLinearMap (fun w hw => hcomm t w (hsec' t ▸ hw)) (b := b) (by
        rw [hsec', hform', ← hU, ← hT1]
        exact ((hsign (B := fun _ => ⟨A t, hA t⟩) continuous_const hbψ hbψ).1 0
          (left_mem_Icc.2 zero_le_one)).2 hb1)
    rw [hsec', hform', ← hU, ← hT1] at hc
    exact ⟨c, hc⟩
  rw [← hU, ← hT1] at hc
  rw [← hU, ← hT] at h ⊢
  rw [← hT1]
  classical
  let f (t : ℝ) : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
    if t = 0 then c else (hex t).choose
  have hf (t : ℝ) : (f t).IsComplexFraming
      (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t))
      (fun w p => I t p (w p)) (fun h p => (I t p).comp (h p)) U0 T1 (pointForms S E) := by
    by_cases ht : t = 0
    · subst ht
      simpa only [f, if_true] using hc
    · simpa only [f, ht, if_false] using (hex t).choose_spec
  have hf0 : f 0 = c := if_pos rfl
  -- the vectors and forms of complex framings move continuously
  have hQ (q : (S → E) → ℝ) (hq : q ∈ pointForms S E) : ∃ ℓ : ℝ → W →L[ℝ] ℝ,
      ContinuousOn ℓ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (fun w => -q fun p => I t p (w p)) ∈ pointForms S E ∧
          ∀ w : U0, -(q fun p => I t p (w.1 p)) = ℓ t (R.emb w) := by
    obtain ⟨p, a, rfl⟩ := hq
    set b := Module.finBasis ℝ E
    choose ℓ hℓ using fun j => R.exists_form (fun w => (b.coord j).toContinuousLinearMap (w p))
      ⟨p, _, rfl⟩
    refine ⟨fun t => -∑ j, a (I t p (b j)) • ℓ j, ?_, fun t _ => ⟨⟨p, -a.comp (I t p), rfl⟩,
      fun w => ?_⟩⟩
    · exact (continuous_finsetSum _ fun j _ => (a.continuous.comp
        ((hIp p).clm_apply continuous_const)).smul continuous_const).neg.continuousOn
    · simp only [neg_apply, sum_apply, smul_apply, ← hℓ, neg_inj]
      refine (congrArg (fun e => a (I t p e)) (b.sum_repr (w.1 p)).symm).trans ?_
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hpath : TransportSign (fun t => bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t))
      (U0 : Set (S → E)) T0 (pointForms S E) c (f 1) 1 := by
    rw [← hf0]
    refine R.transportSign_of_isComplexFraming (fun t _ => (hR ⟨A t, hA t⟩).1)
      (fun t _ => (hR ⟨A t, hA t⟩).2) hL.continuousOn (J := fun t w p => I t p (w p))
      (JT := fun t h p => (I t p).comp (h p)) (fun t _ w hw => ?_) (fun t _ => ?_) (fun g hg => ?_)
      hQ (fun t _ => ?_)
    · have hw' : w ∈ normalSections u i (I 0) := hU ▸ hw
      rw [← hsec' t] at hw'
      exact ⟨(Set.ext_iff.1 (hU.trans (hsec' t).symm) _).2 ((hI t).2 w hw'), funext hw'.2.1,
        funext (hcomm t w (hU ▸ hw))⟩
    · obtain ⟨K, hK, hK2⟩ := (hI t).1.exists_structure fun p v =>
        congrArg (fun T : E →L[ℝ] E => T v) (hu.isAlmostComplexStructure.comp_self (u p))
      refine ⟨{
        toFun := fun g p => (K p).comp (g p)
        map_add' := fun g g' => funext fun p => ContinuousLinearMap.comp_add _ _ _
        map_smul' := fun a g => funext fun p => ContinuousLinearMap.comp_smul _ _ _ },
        fun g hg => funext fun p => ContinuousLinearMap.ext fun v => hK p _ ?_,
        fun g => funext fun p => ContinuousLinearMap.ext fun v => hK2 p _⟩
      have h1 := (((hT' g).1 hg).2 p v).1
      rw [hp]
      exact neg_eq_iff_eq_neg.1 h1
    · have h1 (t : ℝ) : (fun p => (I t p).comp (g p)) ∈ T0 :=
        (hT' _).2 (comp_mem_bundleForms hu.contMDiff (hI t).1 (hp t) ((hT' g).1 hg))
      exact ⟨fun t => R.tgt ⟨_, h1 t⟩,
        (htgt (fun t => ⟨_, h1 t⟩) (hIc g ((hT' g).1 hg))).continuousOn,
        fun t _ => ⟨h1 t, rfl⟩⟩
    · obtain ⟨k, l, ψ, Q, M, h1, h2, h3⟩ := hf t
      exact ⟨k, l, ψ, Q, M, h1, h2, ((hsign (B := fun _ => ⟨A t, hA t⟩) continuous_const h3.1
        h3.1).1 0 (left_mem_Icc.2 zero_le_one)).1 h3⟩
  -- the triangle of the path and the operator without the term of order zero
  let B (q : ℝ × ℝ) : bundlePotentials J u fun p => -(I 0 p).comp (I 0 p) :=
    ⟨fun p => q.2 • A q.1 p, fun w hw => (hT' _).1 (T0.smul_mem q.2 ((hT' _).2 (hA q.1 w hw)))⟩
  have hB : Continuous fun q => L (B q) := hcont B fun w hw => continuous_field_smul (by fun_prop)
    ((hAc w hw).comp (g := fun q : ℝ × TangentBundle (𝓡∂ 2) S => _)
      (f := fun q : (ℝ × ℝ) × TangentBundle (𝓡∂ 2) S => (q.1.1, q.2)) (by fun_prop))
  have hB1 (t : ℝ) : Continuous fun r => L (B (t, r)) := hB.comp (by fun_prop)
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := id hc
  obtain ⟨-, -, -, -, -, -, -, h2⟩ := id (hf 1)
  have h4 := h.reverse fun r _ => (hR (B (0, r))).1.isLinearMap
  let D (q : ℝ × ℝ) := bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (B (q.1, 1 - q.2)).1
  have hc1 : Continuous fun q : ℝ × ℝ => L (B (q.1, 1 - q.2)) := hB.comp (by fun_prop)
  obtain ⟨s, hs⟩ := R.exists_transportSign (Dt := fun r => D (1, r)) (fun r _ => (hR _).1)
    (fun r _ => (hR _).2) (hc1.comp (Continuous.prodMk_right 1)).continuousOn (f 1) b
  have hD (t : ℝ) : D (t, 0) = bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t) :=
    congrArg (bundleOperator J u _) (funext fun p => by simp [B])
  have hF (t : ℝ) {b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
      (hb : b.IsFraming (bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (A t)) U0 T1
        (pointForms S E)) : b.IsFraming (D (t, 0)) U0 T0 (pointForms S E) := by
    rw [hD]
    exact ((hsign (B := fun _ => ⟨A t, hA t⟩) continuous_const hb.1 hb.1).1 0
      (left_mem_Icc.2 zero_le_one)).1 hb
  have h5 := R.transportSign_eq_mul (D := D) (fun q _ => (hR _).1) (fun q _ => (hR _).2)
    hc1.continuousOn (hF 0 h1) (hF 1 h2) (fun t _ => ?_) (by simpa only [hD] using hpath) hs h4
  · rw [one_mul] at h5
    have h6 := hs.reverse fun r _ => (hR (B (1, 1 - r))).1.isLinearMap
    refine ⟨f 1, hf 1, ?_⟩
    simpa only [D, sub_sub_cancel, ← h5] using h6
  · have h6 := (h.isFraming σ.ne_zero).1
    have h7 : D (t, 1) = bundleOperator J u (fun p => -(I 0 p).comp (I 0 p)) (B (0, 0)).1 :=
      congrArg (bundleOperator J u _) (funext fun p => by
        simp only [B, sub_self]
        exact (zero_smul ℝ (A t p)).trans (zero_smul ℝ (A 0 p)).symm)
    rwa [h7]

/-- **The sign is constant along a path of rotations** of the same planes. -/
theorem HasBorderSign.of_path (hu : IsBorderedCurve J i u) {I : ℝ → S → E →L[ℝ] E}
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, IsBoundaryRotation J i u (I s))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p e, I s p (I s p e) = I 0 p (I 0 p e))
    (hs : ∀ w, IsSmoothAlong u w → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      fun q : ℝ × S => (⟨u q.2, I q.1 q.2 (w q.2)⟩ : TangentBundle 𝓘(ℝ, E) X))
    {b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} {σ : ℤˣ}
    (h : HasBorderSign J i u (I 0) b σ) : HasBorderSign J i u (I 1) b σ := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let I' (t : ℝ) : S → E →L[ℝ] E := I (projIcc 0 1 h01 t)
  have hI' (t : ℝ) : IsBoundaryRotation J i u (I' t) := hI _ (projIcc 0 1 h01 t).2
  have hI0 : I' 0 = I 0 := by simp [I']
  have hI1 : I' 1 = I 1 := by simp [I']
  have hp' (t : ℝ) (p : S) (e : E) : I' t p (I' t p e) = I' 0 p (I' 0 p e) := by
    rw [hI0]
    exact hp _ (projIcc 0 1 h01 t).2 p e
  have hπ (t : ℝ) : (fun p => -(I' t p).comp (I' t p)) = fun p => -(I' 0 p).comp (I' 0 p) :=
    funext fun p => ContinuousLinearMap.ext fun e => congrArg Neg.neg (hp' t p e)
  have hsec (t : ℝ) : normalSections u i (I' t) = normalSections u i (I' 0) := by
    simp [normalSections, hp' t]
  have hform (t : ℝ) : normalForms J u (I' t) = normalForms J u (I' 0) := by
    simp [normalForms, hp' t]
  choose A hA hA1 hA2 using fun t => exists_normalPotential hu (hI' t).1
  simp only [hπ, hsec] at hA hA2
  -- the path is continuous
  have hproj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2).tangent) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
      fun q : ℝ × TangentBundle (𝓡∂ 2) S => (q.1, q.2.1) :=
    contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  have hIs {w : ℝ × TangentBundle (𝓡∂ 2) S → E} (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2).tangent)
      𝓘(ℝ, E).tangent ∞ fun q => (⟨u q.2.1, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞
        fun q => (⟨u q.2.1, I q.1 q.2.1 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    contMDiff_field_apply_family hu.contMDiff (contMDiff_snd.comp hproj)
      (fun w hw => (hs w hw).comp hproj) hw
  have hclip {w : ℝ × TangentBundle (𝓡∂ 2) S → E} (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2).tangent)
      𝓘(ℝ, E).tangent ∞ fun q => (⟨u q.2.1, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
      Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, w (projIcc 0 1 h01 q.1, q.2)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    hw.continuous.comp (g := fun q => (⟨u q.2.1, w q⟩ : TangentBundle 𝓘(ℝ, E) X))
      (f := fun q : ℝ × TangentBundle (𝓡∂ 2) S => ((projIcc 0 1 h01 q.1 : ℝ), q.2))
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
  have hIp (p : S) : Continuous fun t => I' t p := by
    refine continuous_clm_apply.2 fun e => ?_
    obtain ⟨w, hw, he⟩ := exists_isSmoothAlong hu.contMDiff p e
    have h1 := contMDiff_field_iff.1 ((hs w hw).comp
      (contMDiff_id.prodMk (contMDiff_const (c := p)) : ContMDiff 𝓘(ℝ, ℝ) _ ∞ fun t : ℝ => (t, p)))
    have h2 (t : ℝ) (v : E) : tangentCoordChange 𝓘(ℝ, E) (u p) (u p) (u p) v = v :=
      tangentCoordChange_self (mem_extChartAt_source (u p))
    have h3 : w p = e := he.self_of_nhds.trans (h2 0 e)
    have h4 : Continuous fun t => I t p e := continuous_iff_continuousAt.2 fun t => by
      simpa only [Function.comp_apply, id_eq, h2 0, h3] using (h1 t).2.continuousAt
    exact h4.comp (continuous_subtype_val.comp continuous_projIcc)
  have hAc (w : S → E) (hw : IsSmoothAlong u w) : Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, A q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    have h1 := hclip (contMDiff_field_smul (-(1 / 2)) (hIs (contMDiff_field_add
      (contMDiff_linearisedEquation_family (u := fun _ => u) (w := fun t p => I t p (w p))
        hu.isAlmostComplexStructure (hs w hw) fun _ => hu.isHolomorphic)
      (contMDiff_field_smul (-1) (hIs ((contMDiff_linearisedEquation hu.isAlmostComplexStructure hw
        hu.isHolomorphic).comp contMDiff_snd))))))
    refine h1.congr fun q => congrArg (Bundle.TotalSpace.mk _) ?_
    rw [hA1 q.1 w hw]
    simp only [neg_smul, one_smul, ← sub_eq_add_neg]
    rfl
  have hone (t : ℝ) (w : S → E) (hw : w ∈ normalSections u i (I' 0)) :
      normalOperator J u (I' t) 1 w =
        bundleOperator J u (fun p => -(I' 0 p).comp (I' 0 p)) (A t) w := by
    rw [hA2 t 1 w hw]
    exact congrArg (bundleOperator J u _ · w) (funext fun p => one_smul ℝ (A t p))
  obtain ⟨c, ⟨k, l, ψ, Q, M, h1, h2, h3⟩, h4⟩ := h
  rw [← hI0] at h1 h2 h3 h4
  obtain ⟨c', ⟨k', l', ψ', Q', M', h1', h2', h3'⟩, h4'⟩ := exists_transportSign_of_path hu hI' hp'
    (fun f hf => hclip (hIs (hf.1.comp contMDiff_snd))) hIp hA hAc
    (fun t w hw p => by
      rw [← hone t w hw, ← hone t _ (hsec t ▸ (hI' t).2 w (hsec t ▸ hw))]
      exact normalOperator_one_rotate (hI' t).1 (fun q => (hp' t q _).trans (hw.2.1 q)) p)
    ⟨k, l, ψ, Q, M, h1, h2, (isFraming_congr (hone 0) c).1 h3⟩
    (transportSign_congr (fun r _ w hw => hA2 0 r w hw) h4)
  rw [← hI1]
  rw [← hsec 1] at h2' h3' h4'
  rw [← hform 1] at h3'
  have h5 := transportSign_congr (fun r _ w hw => (hA2 1 r w (hsec 1 ▸ hw)).symm) h4'
  rw [← hπ 1] at h5
  exact ⟨c', ⟨k', l', ψ', Q', M', h1', h2',
    (isFraming_congr (fun w hw => hone 1 w (hsec 1 ▸ hw)) c').2 h3'⟩, h5⟩

/-- The sign with a border may be read off any operator that commutes with the rotation. -/
theorem hasBorderSign_of_commute (hu : IsBorderedCurve J i u) {I : S → E →L[ℝ] E}
    (hI : IsBoundaryRotation J i u I) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)))
    {b c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hc : c.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (normalForms J u I) (pointForms S E))
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p)) {σ : ℤˣ}
    (h : TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) b c σ) :
    HasBorderSign J i u I b σ := by
  obtain ⟨A₁, hA₁, -, hA'⟩ := exists_normalPotential hu hI.1
  let π (p : S) : E →L[ℝ] E := -(I p).comp (I p)
  let B (t : ℝ) (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E := (1 - t) • A p + t • A₁ p
  have hB (t : ℝ) (w : S → E) (p : S) : bundleOperator J u π (B t) w p =
      (1 - t) • bundleOperator J u π A w p + t • bundleOperator J u π A₁ w p := by
    simp only [bundleOperator, B, add_apply, smul_apply]
    module
  have hB0 : B 0 = A := by
    funext p
    simp only [B, sub_zero]
    exact (congrArg₂ _ (one_smul ℝ (A p)) (zero_smul ℝ (A₁ p))).trans (add_zero _)
  have hB1 : B 1 = A₁ := by
    funext p
    simp only [B, sub_self]
    exact (congrArg₂ _ (zero_smul ℝ (A p)) (one_smul ℝ (A₁ p))).trans (zero_add _)
  have hone (w : S → E) (hw : w ∈ normalSections u i I) :
      normalOperator J u I 1 w = bundleOperator J u π A₁ w := by
    rw [hA' 1 w hw]
    exact congrArg (bundleOperator J u _ · w) (funext fun p => one_smul ℝ (A₁ p))
  have hBA (t : ℝ) : B t ∈ bundlePotentials J u π := fun w hw => by
    obtain ⟨h1, h2⟩ := hA w hw
    obtain ⟨h3, h4⟩ := hA₁ w hw
    refine ⟨contMDiff_field_add (contMDiff_field_smul (1 - t) h1) (contMDiff_field_smul t h3),
      fun p v => ⟨?_, ?_⟩⟩
    · simp only [B, add_apply, smul_apply, map_add, map_smul, (h2 p v).1, (h4 p v).1, π]
    · simp only [B, add_apply, smul_apply, map_add, map_smul, (h2 p v).2, (h4 p v).2]
      module
  have hBc (w : S → E) (hw : IsSmoothAlong u w) : Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, B q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    continuous_field_add
      (continuous_field_smul (by fun_prop) ((hA w hw).1.continuous.comp continuous_snd))
      (continuous_field_smul (by fun_prop) ((hA₁ w hw).1.continuous.comp continuous_snd))
  obtain ⟨c', ⟨k, l, ψ, Q, M, h1, h2, h3⟩, h4⟩ := exists_transportSign_of_path (I := fun _ => I) hu
    (fun _ => hI) (fun _ _ _ => rfl) (fun f hf => (contMDiff_field_apply hu.contMDiff hI.1.1
      (Bundle.contMDiff_proj _) hf.1).continuous.comp continuous_snd) (fun _ => continuous_const)
    hBA hBc (fun t w hw p => by
      rw [hB, hB, hcomm w hw, ← hone w hw, ← hone _ (hI.2 w hw),
        normalOperator_one_rotate hI.1 hw.2.1, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]) (hB0 ▸ hc) (hB0 ▸ h)
  rw [hB1] at h3 h4
  exact ⟨c', ⟨k, l, ψ, Q, M, h1, h2, (isFraming_congr hone c').2 h3⟩,
    transportSign_congr (fun r _ w hw => (hA' r w hw).symm) h4⟩

/-- The sign may be read off any operator that commutes with the rotation. -/
theorem hasRotationSign_of_commute (hu : IsBorderedCurve J i u) {I : S → E →L[ℝ] E}
    (hI : IsBoundaryRotation J i u I) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)))
    {c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hc : c.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (normalForms J u I) (pointForms S E))
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p)) {σ : ℤˣ}
    (h : TransportSign (fun r => bundleOperator J u (fun p => -(I p).comp (I p)) fun p => r • A p)
      (normalSections u i I) (normalForms J u I) (pointForms S E) noBorder c σ) :
    HasRotationSign J i u I σ := by
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := id hc
  exact (hasRotationSign_iff hu hI).2 (hasBorderSign_of_commute hu hI hA hc hcomm
    (((transportSign_bundleForms_iff hu hI.1 hA (fun j => j.elim0) h1.1).2 σ).1 h))

end BareCurves
