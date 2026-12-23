/-
The open cells of smooth admissible data tile hyperbolic space.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightData
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The tiling by the open cells

The lifts of the open tetrahedra of admissible data are open sets, disjoint and with disjoint
translates. When the lifts are smooth the points off all their translates form a set of measure
zero, as they lie on translates of smooth images of triangles; so the union of the cells is a
fundamental domain.

## Main results

* `Hyperbolic.AdmissibleData.cell`: the lifted open tetrahedra.
* `Hyperbolic.AdmissibleData.eq_of_mem_cell`: cells and their translates are disjoint.
* `Hyperbolic.AdmissibleData.IsSmooth.isFundamentalDomain`
-/

noncomputable section

open Set Topology Filter MeasureTheory TopManifold FiniteTypeFoundations.LocalDegree
open Hyperbolic.UpperHalfSpace (coords isOpenEmbedding_coords)
open scoped MatrixGroups

namespace Hyperbolic.AdmissibleData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The lift of the open tetrahedron `t`. -/
def cell (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) : Set UpperHalfSpace :=
  (fun u => D.idealization.lift t (simplexRetract u)) '' openSimplex

/-- A cell in coordinates. -/
theorem coords_image_cell (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) :
    coords '' D.cell t = (fun u => spaceCoords.symm (D.coordLift t u)) '' openSimplex := by
  rw [cell, image_image]
  exact image_congr fun u _ => (spaceCoords.symm_apply_apply _).symm

/-- **Cells and their translates are disjoint.** -/
theorem eq_of_mem_cell (D : AdmissibleData S.Γ) {t t' : Fin D.gluing.numTet}
    {p : UpperHalfSpace} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (hp : p ∈ D.cell t) (hp' : γ p ∈ D.cell t') : t' = t ∧ γ = 1 := by
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, hvp⟩ := hp'
  beta_reduce at hvp
  have e : D.gluing.toSpace t (simplexRetract u) = D.gluing.toSpace t' (simplexRetract v) := by
    apply D.homeo.injective
    rw [← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hu),
      ← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hv), hvp]
    exact (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ, hγ, rfl⟩
  obtain ⟨rfl, huv⟩ := OrderedGluing.eq_of_toSpace_eq_of_pos (simplexRetract_pos hu) e
  rw [huv] at hvp
  exact ⟨rfl, S.free γ hγ _ hvp.symm⟩

/-- The lift is injective in coordinates on the open tetrahedron. -/
theorem injOn_coordLift (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) :
    InjOn (D.coordLift t) openSimplex := by
  intro u hu v hv e
  have e' := (OrderedGluing.eq_of_toSpace_eq_of_pos (simplexRetract_pos hu)
    (D.homeo.injective (by rw [← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hu),
      ← D.idealization.lift_spec _ _ (simplexRetract_ne_vertex hv), coordinates_injective e]) :
      D.gluing.toSpace t (simplexRetract u) = D.gluing.toSpace t (simplexRetract v))).2
  ext k
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => z k.succ) e'
  simp only [simplexRetract_apply (fun k => ((mem_openSimplex_iff.1 hu) k).le),
    simplexRetract_apply (fun k => ((mem_openSimplex_iff.1 hv) k).le), bary, Fin.cons_succ] at this
  exact this.symm

/-- The cells are open. -/
theorem isOpen_cell (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) : IsOpen (D.cell t) := by
  have hc : ContinuousOn (D.coordLift t) openSimplex := fun u hu =>
    (D.continuousAt_coordLift t (show (0 : Fin 4) ≠ 1 by decide) (simplexRetract_pos hu 0).ne'
      (simplexRetract_pos hu 1).ne').continuousWithinAt
  rw [isOpenEmbedding_coords.isOpen_iff_image_isOpen, coords_image_cell,
    ← Set.image_image (fun v => spaceCoords.symm v)]
  exact spaceCoords.symm.toHomeomorph.isOpenMap _
    (Brouwer.isOpen_image_of_injOn isOpen_openSimplex hc (injOn_coordLift D t))

/-- The lifts of the proper faces of the tetrahedra. -/
def facePoints (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (D : AdmissibleData S.Γ) :
    Set UpperHalfSpace :=
  {p | ∃ (t : Fin D.gluing.numTet) (x : stdSimplex ℝ (Fin 4)), (∃ k, x k = 0) ∧
    h.closedLift hΓ D.homeo.continuous D.idealization t x = CuspidalHalfSpace.ofPoint p}

/-- Every orbit meets a cell or a lifted face. -/
theorem exists_apply_mem_cell_or_facePoints (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (p : UpperHalfSpace) :
    ∃ γ ∈ S.Γ, γ p ∈ (⋃ t, D.cell t) ∪ D.facePoints hΓ h := by
  obtain ⟨z, hz⟩ := D.homeo.surjective (CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨γ, hγ, hp⟩ := CompleteStructure.exists_ofPoint_eq_of_mk_eq (x := p)
    (hz.symm.trans (h.mk_closedLift hΓ D.homeo.continuous D.idealization t x).symm)
  refine ⟨γ, hγ, ?_⟩
  by_cases hx : ∃ k, x k = 0
  · exact .inr ⟨t, x, hx, hp.symm⟩
  push Not at hx
  obtain ⟨u, hu, rfl⟩ := exists_mem_openSimplex
    fun k => lt_of_le_of_ne (stdSimplex.zero_le x k) (hx k).symm
  rw [h.closedLift_eq hΓ _ _ _ _ (simplexRetract_ne_vertex hu)] at hp
  exact .inl (mem_iUnion.2 ⟨t, u, hu, (Sum.inl_injective hp).symm⟩)

/-- The weights of the side opposite the vertex `k` with two of them given. -/
def faceWeights (k : Fin 4) (y : ℂ × ℝ) : Fin 4 → ℝ :=
  k.insertNth 0 ![y.1.re, y.1.im, 1 - y.1.re - y.1.im]

namespace IsSmooth

variable {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {D : AdmissibleData S.Γ}
  {Ω : Fin D.gluing.numTet → Set (Fin 4 → ℝ)} {Λ : Fin D.gluing.numTet → (Fin 4 → ℝ) → ℂ × ℝ}

/-- The lifted faces have measure zero. -/
theorem volume_facePoints (hD : D.IsSmooth hΓ h Ω Λ) :
    (volume : Measure UpperHalfSpace) (D.facePoints hΓ h) = 0 := by
  let s : Fin D.gluing.numTet → Fin 4 → Set (ℂ × ℝ) := fun t k =>
    {y | y.2 = 0 ∧ faceWeights k y ∈ Ω t}
  have hsub : coords '' D.facePoints hΓ h ⊆
      ⋃ t, ⋃ k, (fun y => Λ t (faceWeights k y)) '' s t k := by
    rintro _ ⟨p, ⟨t, x, ⟨k, hk⟩, hp⟩, rfl⟩
    obtain ⟨hx, hxp⟩ := hD.eq_lift t x p hp
    have hw : faceWeights k (⟨x (k.succAbove 0), x (k.succAbove 1)⟩, (0 : ℝ)) = x.1 := by
      have h1 := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succAbove _ k, hk, zero_add, Fin.sum_univ_three] at h1
      funext j
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
      · simp only [faceWeights, Fin.insertNth_apply_same]
        exact hk.symm
      · simp only [faceWeights, Fin.insertNth_apply_succAbove]
        fin_cases i
        · rfl
        · rfl
        · show (1 : ℝ) - x (k.succAbove 0) - x (k.succAbove 1) = x (k.succAbove 2)
          linarith
    exact mem_iUnion₂.2 ⟨t, k, _, ⟨rfl, hw.symm ▸ hx⟩, by simp only [hw, hxp]⟩
  have hnull : (volume : Measure (ℂ × ℝ)) (coords '' D.facePoints hΓ h) = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun t => measure_iUnion_null fun k => ?_)
    have : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun y hy => ?_) ?_
    · have hw : Differentiable ℝ (faceWeights k) := by
        refine differentiable_pi.2 fun j => ?_
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
        · simp [faceWeights]
        · simp only [faceWeights, Fin.insertNth_apply_succAbove]
          have hre : Differentiable ℝ fun y : ℂ × ℝ => y.1.re :=
            Complex.reCLM.differentiable.comp differentiable_fst
          have him : Differentiable ℝ fun y : ℂ × ℝ => y.1.im :=
            Complex.imCLM.differentiable.comp differentiable_fst
          fin_cases i
          exacts [hre, him, ((differentiable_const _).sub hre).sub him]
      exact (((hD.contDiffOn t).contDiffAt ((hD.isOpen t).mem_nhds hy.2)).differentiableAt
        (by norm_num) |>.comp y (hw y)).differentiableWithinAt
    · refine measure_mono_null (t := (univ : Set ℂ) ×ˢ ({0} : Set ℝ))
        (fun y hy => ⟨trivial, hy.1⟩) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have h := FiniteTypeFoundations.map_coords_restrict (D.facePoints hΓ h)
  rw [Measure.restrict_eq_zero.2 hnull, withDensity_zero_left,
    Measure.map_eq_zero_iff isOpenEmbedding_coords.continuous.measurable.aemeasurable,
    Measure.restrict_eq_zero] at h
  exact h

/-- **The cells form a fundamental domain.** -/
theorem isFundamentalDomain (hD : D.IsSmooth hΓ h Ω Λ) :
    IsFundamentalDomain S.Γ (⋃ t, D.cell t) (volume : Measure UpperHalfSpace) := by
  have := FiniteTypeFoundations.countable_group S
  refine ⟨(isOpen_iUnion fun t => isOpen_cell D t).measurableSet.nullMeasurableSet, ?_, ?_⟩
  · have h0 : (volume : Measure UpperHalfSpace)
        (⋃ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' D.facePoints hΓ h) = 0 :=
      measure_iUnion_null fun γ =>
        (UpperHalfSpace.measurePreserving_isometryEquiv γ.1).quasiMeasurePreserving.preimage_null
          hD.volume_facePoints
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
    obtain ⟨γ, hγ, h | h⟩ := D.exists_apply_mem_cell_or_facePoints hΓ h p
    · exact ⟨⟨γ, hγ⟩, h⟩
    · exact absurd (mem_iUnion.2 ⟨⟨γ, hγ⟩, h⟩) hp
  · intro γ δ hne
    refine Disjoint.aedisjoint (disjoint_left.2 fun p hp hp' => hne ?_)
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨q', hq', e⟩ := hp'
    obtain ⟨t, ht⟩ := mem_iUnion.1 hq
    obtain ⟨t', ht'⟩ := mem_iUnion.1 hq'
    have hq'' : (δ⁻¹ * γ : S.Γ) • q = q' := by
      rw [mul_smul, inv_smul_eq_iff]
      exact e.symm
    have hmem : (δ⁻¹ * γ : S.Γ) • q ∈ D.cell t' := by
      rw [hq'']
      exact ht'
    have h := (D.eq_of_mem_cell (δ⁻¹ * γ).2 ht hmem).2
    exact (inv_mul_eq_one.1 (Subtype.ext h)).symm

end IsSmooth

end Hyperbolic.AdmissibleData

end
