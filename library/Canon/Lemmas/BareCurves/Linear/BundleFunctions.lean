/-
Sections and forms of a bundle along a holomorphic curve as functions and forms.
-/
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.BareCurves.Linear.Summand

/-!
# Bundles along a curve in terms of functions

The bundle of the projections `π` along a curve is a summand of the trivial bundle `ℂ ^ n`.  So its
sections and forms are functions and forms with values in `ℂ ^ n`, and its operators are
Cauchy-Riemann operators on functions.

## Main definitions

* `BareCurves.sectionSpace`, `BareCurves.formSpace`: the vector spaces of sections and of forms.
* `BareCurves.IsSummand J i u π a b`: the bundle is a summand of the trivial bundle.
* `BareCurves.IsSummand.toFunction`, `BareCurves.IsSummand.toSection`: sections as functions.
* `BareCurves.IsSummand.toForm`, `BareCurves.IsSummand.toBundleForm`: the same for forms.

## Main results

* `BareCurves.dbar_mem_antilinearForms`, `BareCurves.bundleOperator_mem`: values of the operators.
* `BareCurves.IsSummand.exists_potential`: the operators of the bundle on functions.
-/

open SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The sections of a bundle along a curve with the boundary condition. -/
def sectionSpace (hu : IsBorderedCurve J i u) (π : S → E →L[ℝ] E) : Submodule ℝ (S → E) where
  carrier := bundleSections i u π
  add_mem' := by
    rintro w w' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨contMDiff_field_add h1 h1', fun p => ?_, fun p hp => ?_⟩
    · rw [Pi.add_apply, map_add, h2, h2']
    · obtain ⟨m, hm, v, hv⟩ := h3 p hp
      obtain ⟨m', hm', v', hv'⟩ := h3' p hp
      obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm.trans hm'.symm)
      exact ⟨m, hm, v + v', by rw [Pi.add_apply, hv, hv', map_add, map_add]⟩
  zero_mem' := by
    refine ⟨contMDiff_field_zero hu.contMDiff, fun p => map_zero _, fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := hu.mapsTo hp
    exact ⟨m, hm, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨h1, h2, h3⟩
    refine ⟨contMDiff_field_smul c h1, fun p => ?_, fun p hp => ?_⟩
    · rw [Pi.smul_apply, map_smul, h2]
    · obtain ⟨m, hm, v, hv⟩ := h3 p hp
      exact ⟨m, hm, c • v, by rw [Pi.smul_apply, hv, map_smul, map_smul]⟩

variable [BorderedRiemannSurface S]

/-- The antilinear forms with values in a bundle along a curve. -/
def formSpace (hu : IsBorderedCurve J i u) (π : S → E →L[ℝ] E) :
    Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) where
  carrier := bundleForms J u π
  add_mem' := by
    rintro f f' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨contMDiff_field_add h1 h1', fun p v => ⟨?_, ?_⟩⟩
    · simp [(h2 p v).1, (h2' p v).1]
    · simp [(h2 p v).2, (h2' p v).2, add_comm]
  zero_mem' := ⟨contMDiff_field_zero (hu.contMDiff.comp (Bundle.contMDiff_proj _)),
    fun p v => by simp⟩
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    refine ⟨contMDiff_field_smul c h1, fun p v => ⟨?_, ?_⟩⟩
    · simp [(h2 p v).1]
    · simp [(h2 p v).2]

/-- The fields `a` and `b` of linear maps make the bundle of the projections `π` a summand of the
trivial bundle `ℂ ^ n` with its real form. -/
structure IsSummand (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
    (u : S → X) (π : S → E →L[ℝ] E) {n : ℕ} (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) : Prop where
  contMDiff : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)
  isSmoothAlong : ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)
  apply_apply : ∀ p e, b p (a p e) = π p e ∧ a p (π p e) = a p e ∧
    a p (structureAt J (u p) e) = Complex.I • a p e
  proj_apply : ∀ p z, π p (b p z) = b p z ∧ b p (Complex.I • z) = structureAt J (u p) (b p z)
  real : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
    (∀ v k, (a p (threefoldDeriv i m v) k).im = 0) ∧
      ∀ x : Fin n → ℝ, ∃ v, b p (fun k => x k) = π p (threefoldDeriv i m v)

namespace IsSummand

variable {π : S → E →L[ℝ] E} {n : ℕ} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  (h : IsSummand J i u π a b) (hu : IsBorderedCurve J i u)

/-- Sections as functions. -/
def toFunction : sectionSpace hu π →ₗ[ℝ] realFunctions S n where
  toFun w := ⟨fun p => a p (w.1 p), h.contMDiff _ w.2.1, fun p hp k => by
    obtain ⟨m, hm, v, hv⟩ := w.2.2.2 p hp
    beta_reduce
    rw [hv, (h.apply_apply p _).2.1]
    exact (h.real p hp m hm).1 v k⟩
  map_add' w w' := Subtype.ext (funext fun p => map_add _ _ _)
  map_smul' c w := Subtype.ext (funext fun p => map_smul _ _ _)

/-- Functions give sections. -/
def toSection : realFunctions S n →ₗ[ℝ] sectionSpace hu π where
  toFun z := ⟨fun p => b p (z.1 p), h.isSmoothAlong _ z.2.1, fun p => (h.proj_apply p _).1,
    fun p hp => by
      obtain ⟨m, hm⟩ := hu.mapsTo hp
      obtain ⟨v, hv⟩ := (h.real p hp m hm).2 fun k => (z.1 p k).re
      refine ⟨m, hm, v, hv ▸ congrArg (b p) (funext fun k => ?_)⟩
      exact Complex.ext rfl (z.2.2 p hp k)⟩
  map_add' z z' := Subtype.ext (funext fun p => map_add _ _ _)
  map_smul' c z := Subtype.ext (funext fun p => (b p).map_smul c (z.1 p))

variable [FiniteDimensional ℝ E]

/-- Forms with values in the bundle as forms with values in `ℂ ^ n`. -/
def toForm : formSpace hu π →ₗ[ℝ] antilinearForms S n where
  toFun f := ⟨fun p => (a p).comp (f.1 p), contMDiff_apply_field hu.contMDiff h.contMDiff
    (Bundle.contMDiff_proj _) f.2.1, fun p v => by
      rw [ContinuousLinearMap.comp_apply, (f.2.2 p v).2, map_neg, (h.apply_apply p _).2.2, neg_smul]
      rfl⟩
  map_add' f f' := Subtype.ext (funext fun p => ContinuousLinearMap.comp_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun p => ContinuousLinearMap.comp_smul _ _ _)

/-- Forms with values in `ℂ ^ n` give forms with values in the bundle. -/
def toBundleForm : antilinearForms S n →ₗ[ℝ] formSpace hu π where
  toFun g := ⟨fun p => (b p).comp (g.1 p), contMDiff_field_of_apply
    (fun z => h.isSmoothAlong _ contMDiff_const) (Bundle.contMDiff_proj _) g.2.1, fun p v =>
      ⟨(h.proj_apply p _).1, by
        rw [ContinuousLinearMap.comp_apply, g.2.2 p v, neg_smul, map_neg, (h.proj_apply p _).2]
        rfl⟩⟩
  map_add' f f' := Subtype.ext (funext fun p => ContinuousLinearMap.comp_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun p => ContinuousLinearMap.comp_smul _ _ _)

end IsSummand

variable {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {n : ℕ}

/-- The Cauchy-Riemann operator carries smooth functions to smooth antilinear forms. -/
theorem dbar_mem_antilinearForms {z : S → Fin n → ℂ}
    (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) : dbar z ∈ antilinearForms S n := by
  refine ⟨fun v => ?_, fun p v => ?_⟩
  · have h1 := contMDiffAt_mfderiv (v := v) (hz v.1)
    have h2 := (contMDiffAt_mfderiv (v := ⟨v.1, turn v.2⟩) (hz v.1)).comp v
      contMDiff_turn.contMDiffAt
    exact h1.add ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp v h2)
  · let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := mvfderiv (𝓡∂ 2) z p
    change d (turn v) + Complex.I • d (turn (turn v)) =
      -Complex.I • (d v + Complex.I • d (turn v))
    rw [turn_turn, map_neg, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      smul_neg, neg_smul, add_comm]

variable [FiniteDimensional ℝ E]

/-- The operators of a bundle carry smooth fields to forms with values in the bundle. -/
theorem bundleOperator_mem (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) {w : S → E} (hw : IsSmoothAlong u w) :
    bundleOperator J u π A w ∈ bundleForms J u π := by
  refine (formSpace hu π).add_mem (x := fun p => (π p).comp (linearisedEquation J u w p))
    ⟨?_, fun p v => ⟨hπ.apply_apply p _, ?_⟩⟩ (hA w hw)
  · exact contMDiff_field_apply hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _)
      (contMDiff_linearisedEquation hu.isAlmostComplexStructure hw hu.isHolomorphic)
  · rw [ContinuousLinearMap.comp_apply, linearisedEquation_turn hu.isAlmostComplexStructure
      (hu.isHolomorphic p), map_neg, hπ.map_structure]
    rfl

variable {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

/-- The operators of a summand are operators on functions. -/
theorem IsSummand.exists_potential (h : IsSummand J i u π a b) (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hA : A ∈ bundlePotentials J u π) :
    ∃ B ∈ potentials S n, (∀ p z, B p z = (a p).comp (bundleOperator J u π A (fun q => b q z) p) -
        (dbar (fun q => a q (b q z)) p - ((a p).comp (b p)).comp (dbar (fun q => a q (b q z)) p))) ∧
      (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → ∀ p v,
        b p (dbar z p v + B p (z p) v) = bundleOperator J u π A (fun q => b q (z q)) p v) ∧
      ∀ w, IsSmoothAlong u w → (∀ p, π p (w p) = w p) → ∀ p v,
        dbar (fun q => a q (w q)) p v + B p (a p (w p)) v =
          a p (bundleOperator J u π A w p v) := by
  have hD (c : Fin n → ℂ) : IsSmoothAlong u fun p => b p c := h.isSmoothAlong _ contMDiff_const
  have hP (c : Fin n → ℂ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (b p c) :=
    h.contMDiff _ (hD c)
  have hab (p e) := (h.apply_apply p e).1
  have hπb (p z) := (h.proj_apply p z).1
  have hbI (p z) := (h.proj_apply p z).2
  have hAπ (p v c) : π p (A p (b p c) v) = A p (b p c) v := ((hA _ (hD c)).2 p v).1
  let L (p : S) := (isLinearMap_linearisedEquation (J := J) hD p).mk'
  let K (p : S) := (isLinearMap_dbar (A := fun p => (a p).comp (b p)) hP p).mk'
  let B (p : S) : (Fin n → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    { toFun z := (a p).comp ((π p).comp (L p z) + A p (b p z)) -
        (K p z - ((a p).comp (b p)).comp (K p z))
      map_add' z z' := by
        simp only [map_add, ContinuousLinearMap.comp_add]
        abel
      map_smul' c z := by
        simp only [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply, smul_sub,
          ← smul_add] }
  have hd (z : S → Fin n → ℂ) (p v) : dbar z p v =
      mvfderiv (𝓡∂ 2) z p v + Complex.I • mvfderiv (𝓡∂ 2) z p (turn v) := rfl
  have hB (p v c) : B p c v =
      a p (π p (L p c v) + A p (b p c) v) - (K p c v - a p (b p (K p c v))) := rfl
  have hL (p v c) : L p c v = linearisedEquation J u (fun q => b q c) p v := rfl
  have key (z : S → Fin n → ℂ) (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (p v) :
      b p (dbar z p v + B p (z p) v) = bundleOperator J u π A (fun q => b q (z q)) p v := by
    have h3 : bundleOperator J u π A (fun q => b q (z q)) p v =
      π p (linearisedEquation J u (fun q => b q (z q)) p v) + A p (b p (z p)) v := rfl
    rw [hd, hB, h3, hL, linearisedEquation_clm_apply hD (hz.mdifferentiable (by simp) p)]
    simp only [map_add, map_sub, hab, hbI, hπb, hπ.map_structure, hπ.apply_apply, hAπ, sub_self]
    abel
  refine ⟨fun p => LinearMap.toContinuousLinearMap (B p), fun z => ?_, fun p z => rfl, key,
    fun w hw hπw p v => ?_⟩
  · have h1 := dbar_mem_antilinearForms (hP z)
    exact sub_mem (h.toForm hu ⟨_, bundleOperator_mem hu hπ hA (hD z)⟩).2
      (sub_mem h1 (h.toForm hu (h.toBundleForm hu ⟨_, h1⟩)).2)
  · have haπ (p e) := (h.apply_apply p e).2.1
    have haJ (p e) := (h.apply_apply p e).2.2
    have hz := h.contMDiff w hw
    have h1 := dbar_clm_apply (A := fun p => (a p).comp (b p)) hP
      (hz.mdifferentiable (by simp) p) v
    simp only [ContinuousLinearMap.comp_apply, hab, hπw] at h1
    have h2 := key _ hz p v
    simp only [hab, hπw] at h2
    rw [LinearMap.coe_toContinuousLinearMap', ← h2, h1, hB]
    have h3 (c) : K p c v = dbar (fun q => a q (b q c)) p v := rfl
    simp only [map_add, map_sub, hab, haπ, hbI, haJ, ← h3]
    abel

end BareCurves
