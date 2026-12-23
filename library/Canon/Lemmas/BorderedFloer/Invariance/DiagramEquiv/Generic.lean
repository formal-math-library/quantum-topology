/-
Admissible and generic structures along an identification of bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.BorderedFloer.Invariance.DiagramEquiv.Curves
import Canon.Lemmas.FloerAnalysis.CONT.Pullback

/-!
# Generic structures along an identification

An identification of diagrams is holomorphic over the chart at the puncture, so it carries the
admissible structures split over a neighbourhood of the puncture to those split over the image,
homeomorphically in the `C^∞` topology.  So a generic property of structures of the second diagram
gives one of the first.

## Main definitions

* `BorderedFloer.DiagramEquiv.pushStructure`: the structure carried along.

## Main results

* `BorderedFloer.DiagramEquiv.mem_structuresSplitOver`: admissibility is carried along.
* `BorderedFloer.DiagramEquiv.holdsForGenericStructure`: genericity is carried along.
* `BorderedFloer.DiagramEquiv.isTypeAModule_pushStructure`: so are the type A modules.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DiagramEquiv

open AnalyticBorderedDiagram ModuliTransport

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : DiagramEquiv H H') {V : Set H.Surface}

/-- The derivative of the diffeomorphism in the model plane. -/
def derivative (a : H.Surface) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a

/-- The structure carried along. -/
def pushStructure (J : H.StructureFamily) : H'.StructureFamily := fun s b =>
  (e.derivative (e.map.symm b)).comp
    ((J s (e.map.symm b) : ℂ →L[ℝ] ℂ).comp (e.symm.derivative b))

/-- The derivative of the inverse is the inverse derivative. -/
theorem symm_derivative_derivative (a : H.Surface) (v : ℂ) :
    e.symm.derivative (e.map a) (e.derivative a v) = v :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a => L v)
    ((e.map.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := a)
      (Set.mem_univ _))

/-- **The diffeomorphism carries a structure to the structure carried along.** -/
theorem intertwines_pushStructure (J : H.StructureFamily) :
    Intertwines e.map J (e.pushStructure J) := by
  intro s a v
  have key : ∀ (c : H.Surface) (_ : c = a) (w : ℂ),
      e.derivative c (J s c w) = e.derivative a (J s a w) := by
    rintro c rfl w
    rfl
  exact (congrArg (e.derivative a) (congrArg (J s a) (e.symm_derivative_derivative a v).symm)).trans
    (key _ (e.map.symm_apply_apply a) (e.symm.derivative (e.map a) (e.derivative a v))).symm

/-- Carrying back undoes carrying along. -/
theorem symm_pushStructure (J : H.StructureFamily) :
    e.symm.pushStructure (e.pushStructure J) = J := by
  funext s a
  refine ContinuousLinearMap.ext fun v => mfderiv_injective e.map a ?_
  rw [e.intertwines_pushStructure J s a v]
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm (e.map a)
      (e.pushStructure J s (e.map a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a v)) =
      e.symm.pushStructure (e.pushStructure J) s (e.map.symm (e.map a))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm (e.map a)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a v)) :=
    e.symm.intertwines_pushStructure (e.pushStructure J) s (e.map a) _
  have key : ∀ (c : H.Surface) (_ : c = a) (w w' : ℂ), w = w' →
      (e.symm.pushStructure (e.pushStructure J) s c w : ℂ) =
        e.symm.pushStructure (e.pushStructure J) s a w' := by
    rintro c rfl w w' rfl
    rfl
  have h' := h.trans (key _ (e.map.symm_apply_apply a) _ _ (e.symm_derivative_derivative a v))
  refine (congrArg (e.derivative a) h'.symm).trans ?_
  have key' : ∀ (c : H.Surface) (_ : c = a) (w : ℂ), e.derivative c w = e.derivative a w := by
    rintro c rfl w
    rfl
  exact (key' _ (e.map.symm_apply_apply a) _).symm.trans
    (mfderiv_mfderiv_symm e.map (e.map a) _)

/-- Over the chart at the puncture the derivative commutes with `i`. -/
theorem derivative_mul_I {a : H.Surface} (ha : a ∈ H.endChart.source) (v : ℂ) :
    e.derivative a (Complex.I * v) = Complex.I * e.derivative a v := by
  obtain ⟨-, -, -, h1, -⟩ := H.endChart_spec
  obtain ⟨-, -, -, -, h2⟩ := H'.endChart_spec
  have hev : ⇑e.map =ᶠ[𝓝 a] H'.endChart.symm ∘ H.endChart := by
    filter_upwards [H.endChart.open_source.mem_nhds ha] with b hb
    rw [Function.comp_apply, ← e.chart_eq b hb,
      H'.endChart.left_inv (e.map_mem_source_iff.2 hb)]
  have ht : H.endChart a ∈ H'.endChart.target := by
    rw [← e.chart_eq a ha]
    exact H'.endChart.map_source (e.map_mem_source_iff.2 ha)
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (⇑e.map) a :=
    ((h2.mdifferentiableAt (H'.endChart.open_target.mem_nhds ht)).comp a
      (h1.mdifferentiableAt (H.endChart.open_source.mem_nhds ha))).congr_of_eventuallyEq hev
  exact mfderiv_real_smul_I hd v

/-- A linear map of the plane multiplies the area form by its determinant. -/
theorem im_conj_mul_map (L : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    ((starRingEnd ℂ) (L v) * L w).im = L.det * ((starRingEnd ℂ) v * w).im := by
  have hL : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, show (z.re : ℂ) = z.re • (1 : ℂ) by simp,
      show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp, map_smul, map_smul]
  rw [DomainCount.det_eq_im, hL v, hL w]
  simp
  ring

/-- **Admissibility is carried along.** -/
theorem mem_structuresSplitOver (hV : V ⊆ H.endChart.source) {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    (e.pushStructure J : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈
      H'.structuresSplitOver (e.map '' V) := by
  refine ⟨isAlmostComplexPath_of_intertwines (e.intertwines_pushStructure J) hJ.1,
    fun s hs => ⟨fun b w => ?_, fun b hb w => ?_⟩⟩
  all_goals
    obtain ⟨a, rfl⟩ : ∃ a, e.map a = b := ⟨_, e.map.apply_symm_apply b⟩
    obtain ⟨v, rfl⟩ : ∃ v, e.derivative a v = w := mfderiv_surjective e.map a w
    have hval : (e.pushStructure J s (e.map a) (e.derivative a v) : ℂ) =
        e.derivative a (J s a v) := (e.intertwines_pushStructure J s a v).symm
  · intro w hne
    exact (lt_of_lt_of_eq
      (mul_pos (e.positive a) ((hJ.2 s hs).1 a v fun h => hne (by rw [h, map_zero])))
      (im_conj_mul_map (e.derivative a) v (J s a v)).symm).trans_eq
      (congrArg (fun q : ℂ => ((starRingEnd ℂ) (e.derivative a v) * q).im) hval).symm
  · intro w
    show (e.pushStructure J s (e.map a) (e.derivative a v) : ℂ) = _
    have ha : a ∈ V := e.injective_map.mem_set_image.1 hb
    rw [hval, show (J s a v : ℂ) = Complex.I * v from (hJ.2 s hs).2 a ha v,
      e.derivative_mul_I (hV ha)]

/-- The structures split over a region and over its image are homeomorphic. -/
def admissibleHomeo (hV : V ⊆ H.endChart.source) :
    H.structuresSplitOver V ≃ₜ H'.structuresSplitOver (e.map '' V) where
  toFun J := ⟨e.pushStructure J.1, e.mem_structuresSplitOver hV J.2⟩
  invFun J := ⟨e.symm.pushStructure J.1, by
    have h := e.symm.mem_structuresSplitOver
      (V := e.map '' V) ((image_mono hV).trans e.chart_image.subset) J.2
    rwa [e.symm_map_image] at h⟩
  left_inv J := Subtype.ext (e.symm_pushStructure J.1)
  right_inv J := Subtype.ext (e.symm.symm_pushStructure J.1)
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun J₀ => tendsto_subtype_rng.2 ?_
    exact FloerAnalysis.tendsto_of_intertwines (Φ := e.map.symm)
      (Eventually.of_forall fun J => J.2.1) J₀.2.1
      (Eventually.of_forall fun J => (e.intertwines_pushStructure J.1).symm)
      (e.intertwines_pushStructure J₀.1).symm continuous_subtype_val.continuousAt
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun J₀ => tendsto_subtype_rng.2 ?_
    exact FloerAnalysis.tendsto_of_intertwines (Φ := e.map)
      (Eventually.of_forall fun J => J.2.1) J₀.2.1
      (Eventually.of_forall fun J => (e.symm.intertwines_pushStructure J.1).symm)
      (e.symm.intertwines_pushStructure J₀.1).symm continuous_subtype_val.continuousAt

/-- **Generic properties are carried along.** -/
theorem holdsForGenericStructure {Q : H'.StructureFamily → Prop}
    (hQ : H'.HoldsForGenericStructure Q) :
    H.HoldsForGenericStructure fun J => Q (e.pushStructure J) := by
  intro V hV hp hcl
  have hVs : V ⊆ H.endChart.source := subset_closure.trans hcl
  obtain ⟨G, hG, hGd, hGQ⟩ := hQ (e.map '' V) (e.homeo.isOpenMap V hV)
    ⟨_, hp, e.map_puncture⟩ (by
      have h := e.homeo.image_closure V
      simp only [show ⇑e.homeo = ⇑e.map from rfl] at h
      rw [← h, ← e.chart_image]
      exact image_mono hcl)
  exact ⟨e.admissibleHomeo hVs ⁻¹' G, hG.preimage (e.admissibleHomeo hVs).continuous,
    hGd.preimage (e.admissibleHomeo hVs).isOpenMap, fun J hJ => hGQ _ hJ⟩

/-- **The type A module of the structure carried along.** -/
theorem isTypeAModule_pushStructure {J : H.StructureFamily}
    {M : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M) :
    H'.IsTypeAModule (e.pushStructure J) M := by
  obtain ⟨V, hV, hJ⟩ := hM.1
  refine e.isTypeAModule (e.intertwines_pushStructure J) ⟨e.map '' (V ∩ H.endChart.source),
    ?_, e.mem_structuresSplitOver inter_subset_right
      ⟨hJ.1, fun s hs => ⟨(hJ.2 s hs).1, fun a ha => (hJ.2 s hs).2 a ha.1⟩⟩⟩ hM
  rw [← e.map_puncture]
  exact e.homeo.isOpenMap.image_mem_nhds
    (inter_mem hV (H.endChart.open_source.mem_nhds H.endChart_spec.1))

end BorderedFloer.DiagramEquiv
