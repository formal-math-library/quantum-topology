import Canon.Geometry.Manifold.Bordism.Collar

open Set Topology Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace CollaredManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The reflection `t ↦ -t` of the interval `(−ε, ε)`, as a smooth map of the open subset.
Catalogue: qt-def-collar-collared-manifold. -/
theorem contMDiff_negInterval (ε : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ) =>
      (⟨-(t : ℝ), ⟨neg_lt_neg t.2.2, by linarith [t.2.1]⟩⟩ :
        (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ))) := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_subtype_val.neg.subtype_mk _).continuousAt, ?_⟩
  exact (contDiff_neg.contMDiff.comp contMDiff_subtype_val).contMDiffAt

/-- The reflection `t ↦ -t` of the interval `(−ε, ε)`, a diffeomorphism of the open subset.
Catalogue: qt-def-collar-collared-manifold. -/
def negInterval (ε : ℝ) :
    Diffeomorph 𝓘(ℝ) 𝓘(ℝ) (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ)
      (⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ) ∞ where
  toFun t := ⟨-(t : ℝ), ⟨neg_lt_neg t.2.2, by linarith [t.2.1]⟩⟩
  invFun t := ⟨-(t : ℝ), ⟨neg_lt_neg t.2.2, by linarith [t.2.1]⟩⟩
  left_inv t := Subtype.ext (neg_neg (t : ℝ))
  right_inv t := Subtype.ext (neg_neg (t : ℝ))
  contMDiff_toFun := contMDiff_negInterval ε
  contMDiff_invFun := contMDiff_negInterval ε

/-- The flip of a collared manifold: the same `Y` and `Ŷ`, the collar precomposed with the
reflection `t ↦ -t` of `(−ε, ε)`, and the arrow of time negated. It names the same side of `Y` in
`Ŷ` as the future.
Catalogue: qt-def-collar-collared-manifold. -/
def flip (C : CollaredManifold.{u} I) : CollaredManifold.{u} I :=
  { C with
    collar := (Diffeomorph.prodCongr (negInterval C.ε) (Diffeomorph.refl I C.Y ∞)).trans C.collar
    collar_zero := fun y => by
      refine Eq.trans ?_ (C.collar_zero y)
      exact congrArg C.collar (Prod.ext (Subtype.ext (neg_zero (G := ℝ))) rfl)
    arrow := fun y => -C.arrow y
    isLocallyConstant_arrow := C.isLocallyConstant_arrow.comp fun s => -s }

/-- The flip keeps the embedding `Y ↪ Ŷ` and the future side of `Y`: precomposing the collar with
`t ↦ -t` and negating the arrow of time change neither.
Catalogue: qt-def-collar-collared-manifold. -/
theorem flip_incl_and_future (C : CollaredManifold.{u} I) :
    C.flip.incl = C.incl ∧ C.flip.future = C.future := by
  have hneg : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) = -((s : ℤ) : ℝ) := fun s => by
    push_cast [Units.val_neg]; rfl
  refine ⟨rfl, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t, y⟩, h, rfl⟩
      refine ⟨(negInterval C.ε t, y), ?_, rfl⟩
      change 0 < (t : ℝ) * (((-C.arrow y : ℤˣ) : ℤ) : ℝ) at h
      change 0 < -(t : ℝ) * (((C.arrow y : ℤ)) : ℝ)
      rw [hneg] at h
      linarith
    · rintro ⟨⟨t, y⟩, h, rfl⟩
      refine ⟨(negInterval C.ε t, y), ?_, ?_⟩
      · change 0 < (t : ℝ) * (((C.arrow y : ℤ)) : ℝ) at h
        change 0 < -(t : ℝ) * (((-C.arrow y : ℤˣ) : ℤ) : ℝ)
        rw [hneg]
        linarith
      · change C.collar (negInterval C.ε (negInterval C.ε t), y) = C.collar (t, y)
        exact congrArg C.collar (Prod.ext (Subtype.ext (neg_neg (t : ℝ))) rfl)

/-- The embedding `Y ↪ Ŷ`, `y ↦ collar (0, y)`, is a smooth embedding: a topological embedding,
and an immersion, in the chart of `Y` at `y` and the chart of `(−ε, ε) × Y` at `(0, y)` carried
to `Ŷ` by the collar, where it reads `u ↦ (0, u)`.
Catalogue: qt-def-collar-collared-manifold. -/
theorem isSmoothEmbedding_incl (C : CollaredManifold.{u} I) :
    IsSmoothEmbedding I (𝓘(ℝ).prod I) ∞ C.incl := by
  set t0 : (⟨Ioo (-C.ε) C.ε, isOpen_Ioo⟩ : Opens ℝ) :=
    ⟨0, ⟨by linarith [C.ε_pos], C.ε_pos⟩⟩ with ht0
  have hincl : C.incl = C.collar ∘ Prod.mk t0 := funext fun y => (C.collar_zero y).symm
  rw [hincl]
  refine ⟨?_, C.collar.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight t0)⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) fun y => ?_
  let e := chartAt (ModelProd ℝ H) (t0, y)
  let ψ := C.collar.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod I) ∞ _ := IsManifold.chart_mem_maximalAtlas _
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod I) ∞ C.thickening := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas he).comp C.collar.symm.contMDiff.contMDiffOn
        fun z hz => hz.2
    · exact C.collar.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz => hz.1)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (C.collar.continuous.comp (Continuous.prodMk_right t0)).continuousAt
    (ContinuousLinearEquiv.prodComm ℝ E ℝ) (chartAt H y) ψ (mem_chart_source H y) ?_
    (IsManifold.chart_mem_maximalAtlas y) hψ ?_
  · refine ⟨mem_univ _, ?_⟩
    change C.collar.symm (C.collar (t0, y)) ∈ e.source
    rw [Diffeomorph.symm_apply_apply]
    exact mem_chart_source _ _
  · intro u hu
    have hinv := ((chartAt H y).extend I).right_inv hu
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      Function.comp_apply] at hinv
    simp only [ψ, e, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.trans_apply]
    change (𝓘(ℝ).prod I) (chartAt (ModelProd ℝ H) (t0, y)
      (C.collar.symm (C.collar (t0, (chartAt H y).symm (I.symm u))))) = _
    rw [Diffeomorph.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · rfl
    · exact hinv

end CollaredManifold

