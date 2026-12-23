import Canon.Geometry.Manifold.ChernSimons.SigmaModel
import Canon.QT.Witnesses.Geometry.Manifold.ChernSimons.SigmaModel

open Set Filter Topology Polynomial ComplexConjugate
open scoped Manifold ContDiff MatrixGroups

noncomputable section

universe u v

namespace SigmaModelSanity

/-- `!![0, -1; 1, 0] ∈ SL(2, ℂ)`, acting by `z ↦ -1/z`. -/
def sInv : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem mobius_sInv (z : ℂ) :
    (sInv 0 0 * z + sInv 0 1) / (sInv 1 0 * z + sInv 1 1) = -z⁻¹ := by
  simp [sInv, Matrix.SpecialLinearGroup.coe_mk, neg_div]

/-- The chart `z ↦ -1/z` of `ℂ` on `ℂ \ {0}`. -/
def negInvChart : OpenPartialHomeomorph ℂ ℂ where
  toFun z := -z⁻¹
  invFun z := -z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' z hz := by simpa using hz
  map_target' z hz := by simpa using hz
  left_inv' z _ := by simp
  right_inv' z _ := by simp
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_inv₀.neg
  continuousOn_invFun := continuousOn_inv₀.neg

@[simp] theorem negInvChart_apply (z : ℂ) : negInvChart z = -z⁻¹ := rfl

@[simp] theorem negInvChart_symm_apply (z : ℂ) : negInvChart.symm z = -z⁻¹ := rfl

/-- The atlas `{z, -1/z}` of `ℂ` is projective: its transition `z ↦ -1/z` is the Möbius map of
`!![0, -1; 1, 0]` (and is not affine). -/
theorem isProjectiveAtlas_refl_negInv :
    IsProjectiveAtlas
      ({OpenPartialHomeomorph.refl ℂ, negInvChart} : Set (OpenPartialHomeomorph ℂ ℂ)) := by
  refine ⟨fun x => ⟨OpenPartialHomeomorph.refl ℂ, Or.inl rfl, mem_univ x⟩, ?_⟩
  rintro e (rfl | rfl) e' (rfl | rfl) w -
  · exact ⟨1, Eventually.of_forall fun z => by simp⟩
  · exact ⟨sInv, Eventually.of_forall fun z => by simp [mobius_sInv]⟩
  · exact ⟨sInv, Eventually.of_forall fun z => by simp [mobius_sInv]⟩
  · exact ⟨1, Eventually.of_forall fun z => by simp⟩

theorem hasStrictFDerivAt_sq :
    HasStrictFDerivAt (fun z : ℂ => z ^ 2)
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (2 : ℂ) two_ne_zero) : ℂ ≃L[ℂ] ℂ) :
        ℂ →L[ℂ] ℂ) 1 := by
  have h := (hasStrictDerivAt_pow 2 (1 : ℂ)).hasStrictFDerivAt
  have e : ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (2 : ℂ) two_ne_zero) :
      ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (((2 : ℕ) : ℂ) * (1 : ℂ) ^ (2 - 1)) := by
    ext
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  rw [e]
  exact h

/-- A holomorphic chart of `ℂ` near `1` on which it is `z ↦ z²` (inverse function theorem). -/
def squareChart : OpenPartialHomeomorph ℂ ℂ :=
  hasStrictFDerivAt_sq.toOpenPartialHomeomorph _

theorem squareChart_coe : (squareChart : ℂ → ℂ) = fun z => z ^ 2 :=
  HasStrictFDerivAt.toOpenPartialHomeomorph_coe _

theorem one_mem_squareChart_source : (1 : ℂ) ∈ squareChart.source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- The atlas `{z, z²}` (the second chart near `1`) is not projective: `z ↦ z²` agrees near `1`
with no Möbius transformation. -/
theorem not_isProjectiveAtlas_refl_square :
    ¬ IsProjectiveAtlas
      ({OpenPartialHomeomorph.refl ℂ, squareChart} : Set (OpenPartialHomeomorph ℂ ℂ)) := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := h squareChart (Or.inr rfl) (OpenPartialHomeomorph.refl ℂ) (Or.inl rfl) 1
    (by simp [one_mem_squareChart_source])
  let p : ℂ[X] := C (g 1 0) * X ^ 3 + C (g 1 1) * X ^ 2 - C (g 0 0) * X - C (g 0 1)
  have hroot : ∀ᶠ z in 𝓝 (1 : ℂ), p.IsRoot z := by
    filter_upwards [hg, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz hz0
    simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, squareChart_coe, Function.comp_apply, id_eq] at hz
    have hden : g 1 0 * z + g 1 1 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hz
      exact hz0 ((pow_eq_zero_iff two_ne_zero).mp hz)
    rw [eq_div_iff hden] at hz
    simp only [p, IsRoot.def, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hz
  have hp : p = 0 := eq_zero_of_infinite_isRoot p (infinite_of_mem_nhds 1 hroot)
  have hc : g 1 0 = 0 := by simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 3) hp
  have hd : g 1 1 = 0 := by simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 2) hp
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

/-- Complex conjugation as a chart of `ℂ`. -/
def conjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

theorem conjChart_coe : (conjChart : ℂ → ℂ) = conj := by
  funext z
  simp [conjChart]

theorem conjChart_source : conjChart.source = univ := by
  simp [conjChart]

theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    have := Complex.conjCLE.hasFDerivAt (x := z)
    rwa [show (⇑Complex.conjCLE : ℂ → ℂ) = conj from funext Complex.conjCLE_apply] at this
  have h3 := (h.hasFDerivAt.restrictScalars ℝ).unique h2
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h3
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_one] at hI h1
  have hlin := (fderiv ℂ (conj : ℂ → ℂ) z).map_smul Complex.I 1
  simp only [smul_eq_mul, mul_one] at hlin
  rw [hI, h1, mul_one] at hlin
  have him := congrArg Complex.im hlin
  norm_num at him

/-- The antiholomorphic chart `z ↦ z̄` lies in no projective atlas of `ℂ`, although alone it covers
`ℂ` and has identity transitions with itself: projective charts must be holomorphic. -/
theorem not_exists_projectiveAtlas_conj : ¬ ∃ A : ProjectiveAtlas ℂ, conjChart ∈ A.charts := by
  rintro ⟨A, hA⟩
  have h := contMDiffOn_of_mem_maximalAtlas (A.subset_maximalAtlas hA)
  rw [conjChart_source, contMDiffOn_iff_contDiffOn, conjChart_coe] at h
  exact not_differentiableAt_conj 0 ((h.differentiableOn (by simp)).differentiableAt univ_mem)

/-- The identity chart restricted to the unit disc. -/
def discChart : OpenPartialHomeomorph ℂ ℂ :=
  (OpenPartialHomeomorph.refl ℂ).restr (Metric.ball 0 1)

theorem isProjectiveAtlas_of_id (A : Set (OpenPartialHomeomorph ℂ ℂ))
    (hA : ∀ e ∈ A, (e : ℂ → ℂ) = id ∧ (e.symm : ℂ → ℂ) = id)
    (hcov : ∀ x : ℂ, ∃ e ∈ A, x ∈ e.source) : IsProjectiveAtlas A := by
  refine ⟨hcov, fun e he e' he' w _ => ⟨1, Eventually.of_forall fun z => ?_⟩⟩
  simp [(hA e he).1, (hA e' he').2]

theorem refl_discChart_id :
    ∀ e ∈ ({OpenPartialHomeomorph.refl ℂ, discChart} : Set (OpenPartialHomeomorph ℂ ℂ)),
      (e : ℂ → ℂ) = id ∧ (e.symm : ℂ → ℂ) = id := by
  rintro e (rfl | rfl) <;> simp [discChart]

/-- The one-chart atlas `{z}` of `ℂ`: a genuine projective atlas of the Riemann surface `ℂ` (its
standard affine coordinate, all transitions the identity of `SL(2, ℂ)`). -/
def reflAtlas : ProjectiveAtlas ℂ where
  charts := {OpenPartialHomeomorph.refl ℂ}
  subset_maximalAtlas := by
    rintro e rfl
    simpa [chartAt_self_eq] using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
  isProjectiveAtlas := isProjectiveAtlas_of_id _ (by rintro e rfl; simp)
    fun x => ⟨_, rfl, mem_univ x⟩

/-- The two-chart atlas `{z, z|_{|z|<1}}` of `ℂ`. -/
def reflDiscAtlas : ProjectiveAtlas ℂ where
  charts := {OpenPartialHomeomorph.refl ℂ, discChart}
  subset_maximalAtlas := by
    have hr : OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
      simpa [chartAt_self_eq] using
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
    rintro e (rfl | rfl)
    · exact hr
    · exact restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ)) hr Metric.isOpen_ball
  isProjectiveAtlas := isProjectiveAtlas_of_id _ refl_discChart_id
    fun x => ⟨_, Or.inl rfl, mem_univ x⟩

/-- Two different atlases of `ℂ`, `{z}` and `{z, z|_{|z|<1}}`, define the same projective
structure: a projective structure is a class of atlases, not an atlas. -/
theorem reflAtlas_projectiveStructure_eq :
    reflAtlas.projectiveStructure = reflDiscAtlas.projectiveStructure := by
  refine Quot.sound (isProjectiveAtlas_of_id _ ?_ fun x => ⟨_, Or.inl rfl, mem_univ x⟩)
  rintro e (rfl | he)
  · simp
  · exact refl_discChart_id e he

/-- On the empty space the empty atlas is projective: it covers `∅` and has no transitions. -/
theorem isProjectiveAtlas_empty_pempty :
    IsProjectiveAtlas (∅ : Set (OpenPartialHomeomorph PEmpty.{u + 1} ℂ)) :=
  ⟨fun x => x.elim, fun _ he => he.elim⟩

/-- On `ℂ` the empty atlas is not projective: it does not cover `ℂ`. -/
theorem not_isProjectiveAtlas_empty :
    ¬ IsProjectiveAtlas (∅ : Set (OpenPartialHomeomorph ℂ ℂ)) := by
  rintro ⟨h, -⟩
  obtain ⟨e, he, -⟩ := h 0
  exact he

instance emptyCurve : ChartedSpace ℂ PEmpty.{u + 1} :=
  ChartedSpace.empty _ _

/-- The empty space has at most one projective structure (and it has one, the class of the empty
atlas): there is no chart `PEmpty → ℂ`, since its inverse would send `0` into `PEmpty`. -/
theorem subsingleton_projectiveStructure_pempty :
    Subsingleton (ProjectiveStructure PEmpty.{u + 1}) := by
  have hA : ∀ A B : ProjectiveAtlas PEmpty.{u + 1}, A = B := by
    rintro ⟨A, -, -⟩ ⟨B, -, -⟩
    have : A = B := Set.ext fun e => (e.symm 0).elim
    subst this
    rfl
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact congrArg _ (hA _ _)

instance emptySurface : ChartedSpace (EuclideanHalfSpace 2) PEmpty.{u + 1} :=
  ChartedSpace.empty _ _

instance emptyThreefold : ChartedSpace (EuclideanHalfSpace 3) PEmpty.{u + 1} :=
  ChartedSpace.empty _ _

/-- The (unique) orientation of an empty manifold. -/
def emptyOrientation (n : ℕ) [NeZero n] [ChartedSpace (EuclideanHalfSpace n) PEmpty.{u + 1}] :
    HQFT.ManifoldOrientation (𝓡∂ n) PEmpty.{u + 1} where
  sign x := x.elim
  eventually_coherent x := x.elim

/-- The empty map out of `PEmpty`. -/
def emptyMap (Z : Type*) [TopologicalSpace Z] : C(PEmpty.{u + 1}, Z) :=
  ⟨fun x => x.elim, continuous_of_discreteTopology⟩

/-- Every topological action vanishes on the empty worldsheet (it is the boundary of the empty
3-manifold, over which every map extends). -/
theorem toFun_empty {M : Type v} [TopologicalSpace M] (I : WorldsheetTopologicalAction.{u} M)
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) PEmpty.{u + 1}) (X : C(PEmpty.{u + 1}, M)) :
    I.toFun PEmpty o X = 0 := by
  apply I.eq_zero PEmpty o X PEmpty (emptyOrientation 3) (emptyMap _)
  all_goals first
    | exact eq_empty_of_isEmpty _
    | exact (IsOpenEmbedding.of_isEmpty _).1
    | exact (eq_empty_of_isEmpty _).trans (eq_empty_of_isEmpty _).symm
    | exact fun x => x.elim
    | exact ContinuousMap.ext fun x => x.elim
    | exact emptyMap M

/-- Topological actions are invariant under orientation preserving diffeomorphisms (surjective
orientation preserving open embeddings) of worldsheets. -/
theorem toFun_eq_of_range_eq_univ {M : Type v} [TopologicalSpace M]
    (I : WorldsheetTopologicalAction.{u} M)
    (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S)
    (S'' : Type u) [TopologicalSpace S''] [T2Space S''] [CompactSpace S'']
    [ChartedSpace (EuclideanHalfSpace 2) S'']
    [IsManifold (𝓡∂ 2) ∞ S''] (o'' : HQFT.ManifoldOrientation (𝓡∂ 2) S'')
    (i : C(S, S'')) (X'' : C(S'', M)) (hi : IsOpenEmbedding i) (hio : o.IsPreserving o'' i)
    (hr : range i = univ) : I.toFun S'' o'' X'' = I.toFun S o (X''.comp i) := by
  have hc : IsCompl (range i) (range (emptyMap.{u} S'')) := by
    rw [hr, range_eq_empty]
    exact isCompl_top_bot
  rw [I.add S o PEmpty (emptyOrientation 2) S'' o'' i (emptyMap S'') X'' hi
    (IsOpenEmbedding.of_isEmpty _) hio (fun x => x.elim) hc, toFun_empty, add_zero]

/-- Vanishing (ii) is symmetric under reversing both orientations: if `(S, o)` is the oriented
boundary of `(Y, oY)` and `X` extends over `Y`, then `I` also vanishes on `(S, -o)`, the oriented
boundary of `(Y, -oY)`. It uses both the orientation compatibility and the extension `X̂` of
(ii). -/
theorem toFun_reverse_eq_zero {M : Type v} [TopologicalSpace M]
    (I : WorldsheetTopologicalAction.{u} M)
    (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (X : C(S, M))
    (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    (oY : HQFT.ManifoldOrientation (𝓡∂ 3) Y) (j : C(S, Y)) (Xhat : C(Y, M))
    (hS : (𝓡∂ 2).boundary S = ∅) (hj : IsEmbedding j) (hr : range j = (𝓡∂ 3).boundary Y)
    (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ j)
    (ho : ∀ x, 0 < (((oY.sign (j x) * o.sign x : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet (n := 2) (mfderiv (𝓡∂ 2) (𝓡∂ 3) j x))
    (hX : Xhat.comp j = X) : I.toFun S o.reverse X = 0 :=
  I.eq_zero S o.reverse X Y oY.reverse j Xhat hS hj hr hs
    (fun x => by simpa [HQFT.ManifoldOrientation.reverse] using ho x) hX

/-- The identity of an oriented manifold preserves its orientation. -/
theorem isPreserving_id {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) : o.IsPreserving o id := by
  intro m
  have h : LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (id : S → S) m).toLinearMap = 1 := by
    rw [show (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (id : S → S) m) = ContinuousLinearMap.id ℝ _ from mfderiv_id]
    simp
  rw [h, id, Int.units_mul_self]
  norm_num

/-- Equivalent actions differ, on a closed worldsheet, by a functional independent of the map. -/
theorem Equiv.sub_eq_of_boundary_eq_empty {M : Type v} [TopologicalSpace M]
    {I I' : WorldsheetTopologicalAction.{u} M} (h : I.Equiv I')
    (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (hS : (𝓡∂ 2).boundary S = ∅) (X X' : C(S, M)) :
    I.toFun S o X - I'.toFun S o X = I.toFun S o X' - I'.toFun S o X' :=
  h S o X S o X' S o (ContinuousMap.id S) (ContinuousMap.id S) IsOpenEmbedding.id
    IsOpenEmbedding.id (isPreserving_id o) (isPreserving_id o) (image_id _) (image_id _)
    (by simp [hS])

/-- `WorldsheetTopologicalAction.Equiv` in unfolded form. The
difference of equivalent actions takes the same value on two worldsheets with the same oriented
boundary data (a common collar `C`, maps agreeing on `∂C`). -/
theorem Equiv.sub_eq_of_collar {M : Type v} [TopologicalSpace M]
    {I I' : WorldsheetTopologicalAction.{u} M} (h : I.Equiv I')
    (S₁ : Type u) [TopologicalSpace S₁] [T2Space S₁] [CompactSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    (o₁ : HQFT.ManifoldOrientation (𝓡∂ 2) S₁) (X₁ : C(S₁, M))
    (S₂ : Type u) [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    (o₂ : HQFT.ManifoldOrientation (𝓡∂ 2) S₂) (X₂ : C(S₂, M))
    (C : Type u) [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 2) C]
    [IsManifold (𝓡∂ 2) ∞ C] (oC : HQFT.ManifoldOrientation (𝓡∂ 2) C)
    (c₁ : C(C, S₁)) (c₂ : C(C, S₂)) (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    (ho₁ : oC.IsPreserving o₁ c₁) (ho₂ : oC.IsPreserving o₂ c₂)
    (hb₁ : c₁ '' (𝓡∂ 2).boundary C = (𝓡∂ 2).boundary S₁)
    (hb₂ : c₂ '' (𝓡∂ 2).boundary C = (𝓡∂ 2).boundary S₂)
    (hX : ∀ b ∈ (𝓡∂ 2).boundary C, X₁ (c₁ b) = X₂ (c₂ b)) :
    I.toFun S₁ o₁ X₁ - I'.toFun S₁ o₁ X₁ = I.toFun S₂ o₂ X₂ - I'.toFun S₂ o₂ X₂ :=
  h S₁ o₁ X₁ S₂ o₂ X₂ C oC c₁ c₂ hc₁ hc₂ ho₁ ho₂ hb₁ hb₂ fun b hb => hX b hb

/-- Equivalent actions agree on closed worldsheets: a closed worldsheet and the empty one share the
empty collar, and every action vanishes on the empty worldsheet. -/
theorem Equiv.toFun_eq_of_boundary_eq_empty {M : Type v} [TopologicalSpace M]
    {I I' : WorldsheetTopologicalAction.{u} M} (h : I.Equiv I')
    (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (hS : (𝓡∂ 2).boundary S = ∅) (X : C(S, M)) :
    I.toFun S o X = I'.toFun S o X := by
  have e := h S o X PEmpty (emptyOrientation 2) (emptyMap M) PEmpty (emptyOrientation 2)
    (emptyMap S) (emptyMap PEmpty) (IsOpenEmbedding.of_isEmpty _) (IsOpenEmbedding.of_isEmpty _)
    (fun x => x.elim) (fun x => x.elim)
    ((image_eq_empty.2 (eq_empty_of_isEmpty _)).trans hS.symm)
    ((image_eq_empty.2 (eq_empty_of_isEmpty _)).trans (eq_empty_of_isEmpty _).symm)
    (fun x => x.elim)
  rwa [toFun_empty, toFun_empty, sub_zero, sub_eq_zero] at e

/-- Equivalence of topological actions is an equivalence relation. -/
theorem equivalence_equiv {M : Type v} [TopologicalSpace M] :
    Equivalence (WorldsheetTopologicalAction.Equiv.{u, v} (M := M)) := by
  refine ⟨fun I S₁ _ _ _ _ _ o₁ X₁ S₂ _ _ _ _ _ o₂ X₂ C _ _ _ oC c₁ c₂ _ _ _ _ _ _ _ => by simp,
    fun h S₁ _ _ _ _ _ o₁ X₁ S₂ _ _ _ _ _ o₂ X₂ C _ _ _ oC c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_,
    fun h h' S₁ _ _ _ _ _ o₁ X₁ S₂ _ _ _ _ _ o₂ X₂ C _ _ _ oC c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · simpa [neg_sub] using
      congrArg Neg.neg (h S₁ o₁ X₁ S₂ o₂ X₂ C oC c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  · simpa [sub_add_sub_cancel] using congrArg₂ (· + ·)
      (h S₁ o₁ X₁ S₂ o₂ X₂ C oC c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇)
      (h' S₁ o₁ X₁ S₂ o₂ X₂ C oC c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇)

/-- The zero topological action on the one-point target `PUnit` (degenerate witness: the fields
of `WorldsheetTopologicalAction` are jointly satisfiable). -/
def zeroAction : WorldsheetTopologicalAction.{0, 0} PUnit where
  toFun _ _ _ _ _ _ _ := 0
  homotopic := by intros; rfl
  add := by intros; simp
  eq_zero := by intros; rfl

/-- On a closed worldsheet a topological action depends only on the homotopy class of the map. -/
theorem toFun_eq_of_homotopic {M : Type v} [TopologicalSpace M]
    (I : WorldsheetTopologicalAction.{u} M)
    (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : HQFT.ManifoldOrientation (𝓡∂ 2) S) (hS : (𝓡∂ 2).boundary S = ∅) {X X' : C(S, M)}
    (h : X.Homotopic X') : I.toFun S o X = I.toFun S o X' :=
  I.homotopic S o X X' (by rw [hS]; exact h.map fun H ↦ ⟨H, fun _ _ hx ↦ hx.elim⟩)

section BoundaryValues

open Function QT.Witnesses.Geometry.Manifold.ChernSimons.SigmaModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace (EuclideanHalfSpace 2) S'']
  {M : Type*} [TopologicalSpace M]

/-- The boundary circles of a surface that the map `X` contracts to the point `m`. -/
def circlesOver (m : M) (X : C(S, M)) : Set (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
  {c | ∀ b : (𝓡∂ 2).boundary S, (b : ConnectedComponents ((𝓡∂ 2).boundary S)) = c → X b = m}

/-- A clopen embedding `S → S''` induces an injection of boundary circles, and the circles of `S`
that a map contracts are those of `S''` that it contracts. -/
theorem exists_circles_injective [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'']
    {o : HQFT.ManifoldOrientation (𝓡∂ 2) S} {o'' : HQFT.ManifoldOrientation (𝓡∂ 2) S''}
    {i : C(S, S'')} (hi : IsOpenEmbedding i) (hio : o.IsPreserving o'' i)
    (hc : IsClosed (range i)) (m : M) (X : C(S'', M)) :
    ∃ F : ConnectedComponents ((𝓡∂ 2).boundary S) → ConnectedComponents ((𝓡∂ 2).boundary S''),
      Injective F ∧ F ⁻¹' circlesOver m X = circlesOver m (X.comp i) ∧
        ∀ b : (𝓡∂ 2).boundary S'', (b : ConnectedComponents ((𝓡∂ 2).boundary S'')) ∈ range F ↔
          (b : S'') ∈ range i := by
  have hb : MapsTo i ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S'') := fun z hz ↦
    (mem_boundary_iff_of_isPreserving hi hio z).2 hz
  let f := hb.restrict i _ _
  have hf : Continuous f := i.continuous.restrict hb
  let U : Set ((𝓡∂ 2).boundary S'') := Subtype.val ⁻¹' range i
  have hU : IsClopen U := ⟨hc.preimage continuous_subtype_val,
    hi.isOpen_range.preimage continuous_subtype_val⟩
  have hfU : range f = U := by
    ext ⟨w, hw⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z, (mem_boundary_iff_of_isPreserving hi hio z).1 hw⟩, rfl⟩
  have hfe : IsOpenEmbedding f := by
    refine ⟨?_, hfU ▸ hU.isOpen⟩
    exact (IsEmbedding.subtypeVal.of_comp_iff (f := f)).1
      (hi.isEmbedding.comp IsEmbedding.subtypeVal)
  -- points of one component of the boundary of `S''`
  have key (b : (𝓡∂ 2).boundary S) (b'' : (𝓡∂ 2).boundary S'')
      (h : (b'' : ConnectedComponents ((𝓡∂ 2).boundary S'')) = f b) :
      ∃ b₁ : (𝓡∂ 2).boundary S, f b₁ = b'' ∧ (b₁ : ConnectedComponents ((𝓡∂ 2).boundary S)) = b := by
    have h1 : b'' ∈ connectedComponent (f b) := ConnectedComponents.coe_eq_coe'.1 h
    have h2 : connectedComponent (f b) ⊆ range f := by
      rw [hfU]
      exact hU.connectedComponent_subset (hfU ▸ mem_range_self b)
    obtain ⟨b₁, rfl⟩ := h2 h1
    refine ⟨b₁, rfl, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have h3 : IsPreconnected (f ⁻¹' connectedComponent (f b)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap hfe.injective hfe.isOpenMap h2
    exact h3.subset_connectedComponent mem_connectedComponent h1
  refine ⟨hf.connectedComponentsMap, ?_, ?_, ?_⟩
  · intro c d h
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b', rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨b₁, h1, h2⟩ := key b' (f b) h
    rw [← h2, hfe.injective h1]
  · ext c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨fun h b₁ hb₁ ↦ h (f b₁) ?_, fun h b'' hb'' ↦ ?_⟩
    · exact congrArg hf.connectedComponentsMap hb₁
    · obtain ⟨b₁, rfl, h2⟩ := key b b'' hb''
      exact h b₁ h2
  · intro b''
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨d, hd⟩
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
      obtain ⟨b₁, rfl, -⟩ := key b b'' hd.symm
      exact mem_range_self _
    · have h1 : b'' ∈ range f := hfU ▸ h
      obtain ⟨b, rfl⟩ := h1
      exact ⟨b, rfl⟩

/-- The number of boundary circles contracted to `m` is additive over oriented disjoint unions. -/
theorem ncard_circlesOver_add [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S']
    [CompactSpace S'] [IsManifold (𝓡∂ 2) ∞ S''] {o : HQFT.ManifoldOrientation (𝓡∂ 2) S}
    {o' : HQFT.ManifoldOrientation (𝓡∂ 2) S'} {o'' : HQFT.ManifoldOrientation (𝓡∂ 2) S''}
    {i : C(S, S'')} {i' : C(S', S'')} (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (hio : o.IsPreserving o'' i) (hio' : o'.IsPreserving o'' i')
    (hc : IsCompl (range i) (range i')) (m : M) (X : C(S'', M)) :
    (circlesOver m X).ncard =
      (circlesOver m (X.comp i)).ncard + (circlesOver m (X.comp i')).ncard := by
  obtain ⟨F, hF, hFX, hFr⟩ := exists_circles_injective hi hio
    (by rw [← hc.symm.compl_eq]; exact hi'.isOpen_range.isClosed_compl) m X
  obtain ⟨F', hF', hFX', hFr'⟩ := exists_circles_injective hi' hio'
    (by rw [← hc.compl_eq]; exact hi.isOpen_range.isClosed_compl) m X
  have := finite_connectedComponents_boundary (S := S)
  have := finite_connectedComponents_boundary (S := S')
  have hd : Disjoint (range F) (range F') := by
    refine Set.disjoint_left.2 fun c h h' ↦ ?_
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    exact Set.disjoint_left.1 hc.disjoint ((hFr b).1 h) ((hFr' b).1 h')
  have hu : range F ∪ range F' = univ := by
    refine eq_univ_of_forall fun c ↦ ?_
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (codisjoint_iff_le_sup.1 hc.codisjoint (mem_univ (b : S''))).imp (hFr b).2 (hFr' b).2
  rw [← hFX, ← hFX', ← ncard_image_of_injective _ hF, ← ncard_image_of_injective _ hF',
    image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← ncard_union_eq
    (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left, hu, inter_univ]

/-- A topological action that depends on the boundary values: `α` times the number of boundary
circles of the worldsheet that are contracted to the point `m`. -/
def contractedCirclesAction (M : Type v) [TopologicalSpace M] (m : M) (α : AddCircle (1 : ℝ)) :
    WorldsheetTopologicalAction.{u} M where
  toFun _ _ _ _ _ _ _ X := (circlesOver m X).ncard • α
  homotopic S _ _ _ _ _ _ X X' h := by
    have : circlesOver m X = circlesOver m X' := by
      ext c
      exact forall₂_congr fun b _ ↦ by rw [h.some.fst_eq_snd b.2]
    rw [this]
  add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X'' hi hi' hio hio' hc := by
    rw [ncard_circlesOver_add hi hi' hio hio' hc, add_nsmul]
  eq_zero S _ _ _ _ _ _ X _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ := by
    have : IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
      ⟨fun c ↦ by
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
        exact (hS ▸ b.2 : (b : S) ∈ (∅ : Set S))⟩
    rw [eq_empty_of_isEmpty (circlesOver m X), ncard_empty, zero_nsmul]

open AnnuliModel in
/-- A topological action can tell homotopic maps apart if their boundary values differ: on three
annuli the action `contractedCirclesAction` has different values at the constant maps to `0` and to
`1` in the line. -/
theorem exists_homotopic_toFun_ne :
    ∃ (I : WorldsheetTopologicalAction.{0} ℝ) (X X' : C(Annuli, ℝ)), X.Homotopic X' ∧
      I.toFun Annuli annuliOrientation X ≠ I.toFun Annuli annuliOrientation X' := by
  refine ⟨contractedCirclesAction ℝ 0 ((1 / 4 : ℝ) : AddCircle (1 : ℝ)), .const _ 0, .const _ 1,
    ⟨⟨⟨fun p ↦ p.1, by fun_prop⟩, fun x ↦ by simp, fun x ↦ by simp⟩⟩, ?_⟩
  have h0 : circlesOver (0 : ℝ) (.const Annuli 0) = univ := eq_univ_of_forall fun c b _ ↦ rfl
  have h1 : circlesOver (0 : ℝ) (.const Annuli 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun c h ↦ ?_
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    exact one_ne_zero (h b rfl)
  have h2 := quarterBoundaryAction_annuli_ne_zero (.const Annuli 0)
  change (circlesOver (0 : ℝ) (.const Annuli 0)).ncard • _ ≠
    (circlesOver (0 : ℝ) (.const Annuli 1)).ncard • _
  rw [h0, h1, ncard_univ, ncard_empty, zero_nsmul]
  exact h2

end BoundaryValues
end SigmaModelSanity
