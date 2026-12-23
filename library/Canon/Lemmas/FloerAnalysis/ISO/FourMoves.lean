/-
Isotopic admissible diagrams have the same hat complex when short steps keep it.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.ISO.Segment
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# The four moves of an isotopy

An isotopy between admissible diagrams is replaced by four witnessed moves of one family each on
one surface.  A move of the upper circles keeps the hat complex as soon as short steps do, and a
move of the lower circles is one of the upper circles of the diagram with the families
interchanged.  So isotopic admissible diagrams have the same hat complex; the same holds for
every relation that can be traced through an isotopy.

## Main results

* `FloerAnalysis.Isotopy.isMoveRelation_sameHat`: the hat complex can be traced through isotopies.
* `FloerAnalysis.Isotopy.IsMoveRelation.of_isIsotopic`: isotopic admissible diagrams are related.
* `FloerAnalysis.Isotopy.sameHat_of_isIsotopic`: they have the same hat complex.
-/

noncomputable section

open Set HeegaardFloer Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

open BP (MarkedDiagram)

/-- A nonzero complex linear map of the plane has positive real determinant. -/
private theorem det_restrictScalars_pos (L : ℂ →L[ℂ] ℂ) (hL : L 1 ≠ 0) :
    0 < (L.restrictScalars ℝ).det := by
  have hI : L Complex.I = Complex.I * L 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hdet : (L.restrictScalars ℝ).det = Complex.normSq (L 1) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hI, Complex.normSq_apply]
  rw [hdet]
  exact Complex.normSq_pos.2 hL

/-- A map with injective complex derivative has positive real Jacobian determinant. -/
private theorem det_mfderiv_pos_of_injective {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] {f : S → S'} {x : S}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hinj : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f) L (range 𝓘(ℂ))
      (extChartAt 𝓘(ℂ) x x) := hf.hasMFDerivAt.2
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (L.restrictScalars ℝ) :=
    ⟨hf.continuousAt, h2.restrictScalars ℝ⟩
  have hne : L 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) ((show Function.Injective L from hinj) (h.trans (map_zero L).symm))
  exact lt_of_lt_of_eq (b := (L.restrictScalars ℝ).det) (det_restrictScalars_pos L hne)
    (congrArg ContinuousLinearMap.det h3.mfderiv).symm

/-- The relation passes from the diagrams with the families interchanged. -/
theorem sameHat_of_dual {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}
    (h : SameHat ⟨Duality.dual D, z⟩ ⟨Duality.dual D', z'⟩) : SameHat ⟨D, z⟩ ⟨D', z'⟩ where
  equiv data data' := Duality.areEquivalentForGenericPaths_of_dual
    (h.equiv (Duality.dualData data) (Duality.dualData data'))
  vanishes_iff := (Duality.vanishesOnPeriodic_dual_iff D z).symm.trans
    (h.vanishes_iff.trans (Duality.vanishesOnPeriodic_dual_iff D' z'))

variable {R : MarkedDiagram → MarkedDiagram → Prop}

/-- A witnessed move of the lower circles keeps a relation if short steps do. -/
theorem IsMoveRelation.of_witnessedMove_lower (hR : IsMoveRelation R) (hstep : IsStepInvariant R)
    {D : PointedDiagram} {z : Finset D.Surface} {a c c' : Fin D.d → Circle → D.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet a) (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses c a)
    (hx' : CurveFamily.Crosses c' a) (h : IsWitnessedMove D (↑z : Set D.Surface) a c c') :
    R ⟨withCircles hc ha hx, z⟩ ⟨withCircles hc' ha hx', z⟩ :=
  hR.dual (hR.of_witnessedMove hstep
    (D := Duality.dual (withCircles hc ha hx)) hz
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩
    ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩
    (crosses_swap hx) (crosses_swap hx') h)

/-- A witnessed move of the upper circles keeps a relation if short steps do. -/
theorem IsMoveRelation.of_witnessedMove_upper (hR : IsMoveRelation R) (hstep : IsStepInvariant R)
    {D : PointedDiagram} {z : Finset D.Surface} {a c c' : Fin D.d → Circle → D.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet a) (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a c') (h : IsWitnessedMove D (↑z : Set D.Surface) a c c') :
    R ⟨withCircles ha hc hx, z⟩ ⟨withCircles ha hc' hx', z⟩ :=
  hR.of_witnessedMove hstep (D := withCircles ha hc hx) hz
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩
    ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hx hx' h

/-- An isotopy keeps the number of circles when those of both ends are disjoint. -/
theorem card_eq_of_isSmoothCircleIsotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {A : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothCircleIsotopy A γ γ')
    (hd' : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) : n = m := by
  obtain ⟨F, -, -, h1, ht⟩ := h
  obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint (γ := fun i u => F i (1, u))
      (ht 1 (right_mem_Icc.2 zero_le_one)).2)
    (Transport.injective_range_of_disjoint hd') h1
  simpa using (Fintype.card_congr τ).symm

/-- An isotopy whose numbers of circles agree can be undone. -/
theorem isSmoothCircleIsotopy_symm_cast {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {A : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothCircleIsotopy A γ γ') (hnm : n = m) :
    IsSmoothCircleIsotopy A γ' fun i => γ (Fin.cast hnm.symm i) := by
  subst hnm
  exact MOV.isSmoothCircleIsotopy_symm h

/-- Diagrams matched by a biholomorphism have the same hat complex. -/
theorem sameHat_of_biholomorphism (I : IsoInputs) {D D' : PointedDiagram}
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : e '' range D.w = range D'.w) {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface)) (hD : D.IsAdmissible)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) :
    SameHat ⟨D, z⟩ ⟨D', z'⟩ := by
  have he : D.IsPointedDiffeomorphism D' (Transport.realMap e) :=
    ⟨fun x _ => det_mfderiv_pos_of_injective (e.contMDiff.mdifferentiable (by simp) x)
      (e.mfderivToContinuousLinearEquiv (by simp) x).injective, hl, hu, hw⟩
  have hmap : z.map (Transport.realMap e).toEquiv.toEmbedding = z' :=
    Finset.coe_injective (by rw [Finset.coe_map]; exact hez)
  refine ⟨?_, fun hv => ?_, fun hv => ?_⟩
  · have := I.diffeomorphism D D' (Transport.realMap e) z he hD hz
    rwa [hmap] at this
  · have := Transport.vanishesOnPeriodic_map (σ := e) hl hu hw hv
    rwa [show z.map e.toEquiv.toEmbedding = z' from hmap] at this
  · have := Transport.vanishesOnPeriodic_map (σ := e.symm) (Transport.range_symm_eq hl)
      (Transport.range_symm_eq (D := Duality.dual D) (D' := Duality.dual D') hu)
      (by rw [← hw, image_image]; simp) hv
    rwa [show z'.map e.symm.toEquiv.toEmbedding = z from Finset.coe_injective (by
      rw [Finset.coe_map, ← hez, image_image]; simp)] at this

/-- The hat complex can be traced through isotopies. -/
theorem isMoveRelation_sameHat (I : IsoInputs) : IsMoveRelation SameHat where
  symm := SameHat.symm
  trans := SameHat.trans I
  biholomorphism e hl hu hw _ _ hez hD hz := sameHat_of_biholomorphism I e hl hu hw hez hD hz
  dual := sameHat_of_dual

/-- **Isotopic admissible diagrams are related** if short steps keep the relation. -/
theorem IsMoveRelation.of_isIsotopic (hR : IsMoveRelation R) (hstep : IsStepInvariant R)
    {D D' : PointedDiagram}
    {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    R ⟨D, z⟩ ⟨D', z'⟩ := by
  obtain ⟨e, hw, hez, Hl, Hu⟩ := h
  have hdd : D.d = D'.d := card_eq_of_isSmoothCircleIsotopy Hl D'.lower_disjoint
  -- the circles of `D` carried to the surface of `D'`
  set a : Fin D'.d → Circle → D'.Surface := fun i => e ∘ D.lower (Fin.cast hdd.symm i) with ha_def
  set c : Fin D'.d → Circle → D'.Surface := fun i => e ∘ D.upper (Fin.cast hdd.symm i) with hc_def
  have hal : range (fun i => range (e ∘ D.lower i)) = range (range ∘ a) :=
    ((finCongr hdd.symm).surjective.range_comp fun i => range (e ∘ D.lower i)).symm
  have hcu : range (fun i => range (e ∘ D.upper i)) = range (range ∘ c) :=
    ((finCongr hdd.symm).surjective.range_comp fun i => range (e ∘ D.upper i)).symm
  have hA : IsClosed (range D'.w ∪ (z' : Set D'.Surface)) :=
    ((finite_range D'.w).union z'.finite_toSet).isClosed
  have Hla : IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.lower a :=
    isSmoothCircleIsotopy_symm_cast Hl hdd
  have Huc : IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper c :=
    isSmoothCircleIsotopy_symm_cast Hu hdd
  have hdis : ∀ {γ : Fin D.d → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Pairwise fun i j => Disjoint (range (e ∘ γ (Fin.cast hdd.symm i)))
        (range (e ∘ γ (Fin.cast hdd.symm j))) := fun {γ} hγ i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective e.injective
      (hγ fun he => hij (Fin.cast_injective _ he))
  have hfa : IsDiagramFamily D' a := (isDiagramFamily_lower D').move hA subset_union_left Hla
    (fun i => (D.lower_isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e))
    (hdis D.lower_disjoint)
  have hfc : IsDiagramFamily D' c := (isDiagramFamily_upper D').move hA subset_union_left Huc
    (fun i => (D.upper_isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e))
    (hdis D.upper_disjoint)
  have hx : CurveFamily.Crosses a c := fun i j =>
    MOV.crosses_comp (Transport.realMap e) (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun j => (D.upper_isSmoothEmbedding j).contMDiff) D.transverse _ _
  have hzD : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i) :=
    fun p hp i => not_or.1 (hz p hp i)
  refine hR.trans (hR.biholomorphism (D' := withCircles hfa hfc hx) e hal hcu hw hez hD hzD)
    (hR.symm ?_)
  -- four witnessed moves from `D'` to the carried circles
  have hzD' : Disjoint (z' : Set D'.Surface) (circleSet D'.lower ∪ circleSet D'.upper) :=
    disjoint_union_right.2
      ⟨(disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Hla)).mono_left subset_union_right,
        (disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Huc)).mono_left subset_union_right⟩
  obtain ⟨a', c', ha', hc', hx₁, hx₂, hx₃, M₁, M₂, M₃, M₄⟩ :=
    exists_witnessed_segments hD' z'.finite_toSet hzD' hfa hfc hx
      (Transport.isAdmissible_map (D' := withCircles hfa hfc hx) (σ := e) hal hcu hw hD) Hla Huc
  have hoff : ∀ {s : Fin D'.d → Circle → D'.Surface}, IsDiagramFamily D' s →
      Disjoint (z' : Set D'.Surface) (circleSet s) → ∀ p ∈ z', p ∉ circleSet s :=
    fun _ hd p hp => disjoint_left.1 hd hp
  have hend : ∀ {x y s : Fin D'.d → Circle → D'.Surface},
      IsWitnessedMove D' (z' : Set D'.Surface) x y s →
      Disjoint (z' : Set D'.Surface) (circleSet s) := fun {x y s} ⟨_, _, _, hiso⟩ =>
    (disjoint_of_isotopy hiso).mono_left (subset_union_right.trans subset_union_left)
  have h₁ := hR.of_witnessedMove_lower hstep
    (hoff (isDiagramFamily_upper D') (disjoint_union_right.1 hzD').2) (isDiagramFamily_upper D')
    (isDiagramFamily_lower D') ha' D'.transverse hx₁ M₁
  have h₂ := hR.of_witnessedMove_upper hstep (hoff ha' (hend M₁)) ha'
    (isDiagramFamily_upper D') hc' hx₁ hx₂ M₂
  have h₃ := hR.of_witnessedMove_lower hstep (hoff hc' (hend M₂)) hc' ha' hfa hx₂ hx₃ M₃
  have h₄ := hR.of_witnessedMove_upper hstep (hoff hfa (hend M₃)) hfa hc' hfc hx₃ hx M₄
  exact hR.trans (hR.trans (hR.trans h₁ h₂) h₃) h₄

/-- **Isotopic admissible diagrams have the same hat complex** if short steps keep it. -/
theorem sameHat_of_isIsotopic (I : IsoInputs) (hstep : StepInvariance) {D D' : PointedDiagram}
    {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    SameHat ⟨D, z⟩ ⟨D', z'⟩ :=
  (isMoveRelation_sameHat I).of_isIsotopic hstep hz hD hD' h

end FloerAnalysis.Isotopy
