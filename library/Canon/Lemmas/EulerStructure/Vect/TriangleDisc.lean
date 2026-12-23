/-
The triangles of a triangulation as framed discs.
-/
import Canon.Lemmas.EulerStructure.Vect.FaceBody
import Canon.Lemmas.EulerStructure.Vect.FramedDisc
import Canon.Lemmas.EulerStructure.Vect.SingularField

/-!
# Triangles as framed discs

A triangle of a `C¹` triangulation is a disc on which the differential of a neighbouring
tetrahedron gives frames; they can be rotated so that a given field without zeros is the first
vector.  In a chart at the centre the disc is, to first order, a plane.

## Main definitions and results

* `EulerVect.faceSplit`, `EulerVect.facePoint`: coordinates adapted to the face `z 2 = 0`.
* `EulerVect.exists_triangleDisc`: the framed disc of a triangle.
-/

open Set Metric Function Filter AbstractSimplicialComplex Asymptotics
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

/-- The linear coordinates in which the face `z 2 = 0` is `{0} × ℂ`. -/
def faceSplit : (ℝ × ℂ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2.re, p.2.im, p.1]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp
      map_smul' := fun t p => by
        ext i; fin_cases i <;> simp
      invFun := fun z => (z 2, ⟨z 0, z 1⟩)
      left_inv := fun p => by simp
      right_inv := fun z => by
        ext i; fin_cases i <;> simp }

/-- The point of the face `z 2 = 0` at the position `w` from its centre. -/
def facePoint (w : ℂ) : E3 :=
  !₂[1 / 3, 1 / 3, 0] + faceSplit (0, w)

/-- The coordinates of a point of the face. -/
theorem facePoint_apply (w : ℂ) :
    facePoint w 0 = 1 / 3 + w.re ∧ facePoint w 1 = 1 / 3 + w.im ∧ facePoint w 2 = 0 := by
  simp [facePoint, faceSplit]

variable {n : ℕ} {v : Fin 4 → Fin n}

/-- The value of the parametrisation at a vertex. -/
theorem corner_apply_vertex (hv : Injective v) (z : E3) :
    corner v z (v 0) = 1 - ∑ i, z i ∧ ∀ i : Fin 3, corner v z (v i.succ) = z i := by
  refine ⟨?_, fun i => ?_⟩
  · simp [corner, cornerLin_apply, hv.eq_iff, Fin.succ_ne_zero, sub_eq_add_neg]
  · have h := cornerCoord_apply v (corner v z) i
    rw [cornerCoord_corner hv] at h
    exact h.symm

/-- The barycentric coordinates of the points of the face `z 2 = 0`. -/
theorem corner_facePoint (hv : Injective v) (w : ℂ) :
    corner v (facePoint w) (v 0) = 1 / 3 - (w.re + w.im) ∧
      corner v (facePoint w) (v 1) = 1 / 3 + w.re ∧
      corner v (facePoint w) (v 2) = 1 / 3 + w.im ∧ corner v (facePoint w) (v 3) = 0 := by
  obtain ⟨h0, h⟩ := corner_apply_vertex hv (facePoint w)
  obtain ⟨a0, a1, a2⟩ := facePoint_apply w
  refine ⟨?_, (h 0).trans a0, (h 1).trans a1, (h 2).trans a2⟩
  rw [h0, Fin.sum_univ_three, a0, a1, a2]
  ring

/-- The points of the face `{v 0, v 1, v 2}` are the rescaled disc, and the boundary circle goes
to the sides. -/
theorem corner_facePoint_mem_iff (hv : Injective v) (w : ℂ) :
    (corner v (facePoint w) ∈ closedFace ({v 0, v 1, v 2} : Finset (Fin n)) ↔
        triangleGauge w ≤ 1) ∧
      (triangleGauge w = 1 → ∃ i ∈ ({v 0, v 1, v 2} : Finset (Fin n)),
        corner v (facePoint w) i = 0) ∧
      (triangleGauge w < 1 → ∀ i ∈ ({v 0, v 1, v 2} : Finset (Fin n)),
        0 < corner v (facePoint w) i) := by
  obtain ⟨b0, b1, b2, b3⟩ := corner_facePoint hv w
  have hle : triangleGauge w ≤ 1 ↔
      0 ≤ 1 / 3 - (w.re + w.im) ∧ 0 ≤ 1 / 3 + w.re ∧ 0 ≤ 1 / 3 + w.im := by
    simp only [triangleGauge, max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hout : ∀ j, j ∉ Finset.univ.image v → corner v (facePoint w) j = 0 := fun j hj => by
    have h : j ≠ v 0 := fun e => hj (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
    simp [corner, cornerLin_eq_zero_of_notMem _ hj, h]
  refine ⟨⟨fun h => hle.2 ⟨b0 ▸ h.1.1 _, b1 ▸ h.1.1 _, b2 ▸ h.1.1 _⟩, fun h => ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hle.1 h
    refine ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
    · by_cases hj : j ∈ Finset.univ.image v
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        fin_cases i <;> simp_all
      · rw [hout j hj]
    · simp [corner, Finset.sum_add_distrib, sum_cornerLin]
    · by_cases hj' : j ∈ Finset.univ.image v
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj'
        fin_cases i <;> simp_all
      · exact hout j hj'
  · intro h
    rcases max_choice (max (-3 * w.re) (-3 * w.im)) (3 * (w.re + w.im)) with e | e
    · rcases max_choice (-3 * w.re) (-3 * w.im) with e' | e'
      · exact ⟨v 1, by simp, b1.trans (by rw [triangleGauge, e, e'] at h; linarith)⟩
      · exact ⟨v 2, by simp, b2.trans (by rw [triangleGauge, e, e'] at h; linarith)⟩
    · exact ⟨v 0, by simp, b0.trans (by rw [triangleGauge, e] at h; linarith)⟩
  · intro h i hi
    simp only [triangleGauge, max_lt_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [b0]; linarith
    · rw [b1]; linarith
    · rw [b2]; linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M] [Nonempty M] {T : TriangulationB M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [T2Space M] in
/-- **The framed disc of a triangle.**  For a tetrahedron with the vertices `v` and a field `u`
without zeros on its face `{v 0, v 1, v 2}`, this face is a framed disc in which `u` is the
positive pole and which is a plane to first order at the centre. -/
theorem exists_triangleDisc (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1)
    {v : Fin 4 → Fin T.numVertices} (hv : Injective v)
    (hvT : Finset.univ.image v ∈ T.complex.faces) {u : M → E3}
    (hu : Continuous fun x => ambient ι x (u x))
    (hu0 : ∀ x ∈ T.simplex ({v 0, v 1, v 2} : Finset (Fin T.numVertices)), u x ≠ 0) :
    ∃ (d : FramedDisc ι) (P : E3 ≃L[ℝ] ℝ × ℂ),
      (∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
        a • (P (extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun ζ) -
          extChartAt 𝓘(ℝ, E3) (d.toFun 0) (d.toFun 0))).2 + b • ζ ≠ 0) ∧
      d.toFun '' closedBall 0 1 = T.simplex ({v 0, v 1, v 2} : Finset (Fin T.numVertices)) ∧
      (∀ ζ, ‖ζ‖ = 1 → ∃ i ∈ ({v 0, v 1, v 2} : Finset (Fin T.numVertices)),
        d.toFun ζ ∈ T.simplex (({v 0, v 1, v 2} : Finset (Fin T.numVertices)).erase i)) ∧
      (∀ ζ, ‖ζ‖ < 1 → ∀ y : T.complex.stdRealization, T.toHomeomorph y = d.toFun ζ →
        ∀ i ∈ ({v 0, v 1, v 2} : Finset (Fin T.numVertices)),
          0 < (y : Fin T.numVertices → ℝ) i) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, d.coord u ζ = (1, 0) := by
  classical
  set t := ({v 0, v 1, v 2} : Finset (Fin T.numVertices))
  have htv : t ⊆ Finset.univ.image v := by
    intro i hi
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp
  set δ : ℂ → M := fun ζ => simplexParam T v (facePoint (triangleMap ζ))
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      corner v (facePoint (triangleMap ζ)) ∈ closedFace t := fun ζ hζ =>
    (corner_facePoint_mem_iff hv _).1.2 (bijOn_triangleMap.mapsTo hζ)
  have hreal : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) = corner v (facePoint (triangleMap ζ)) ∧
        T.toHomeomorph y = δ ζ := fun ζ hζ =>
    ⟨⟨_, closedFace_subset_realization _ hvT (closedFace_mono htv (hmem ζ hζ))⟩, rfl,
      (extendMap_apply T _).symm⟩
  have hfp : ∀ ζ ∈ closedBall (0 : ℂ) 1, facePoint (triangleMap ζ) ∈ cornerSimplex v :=
    fun ζ hζ => ⟨_, closedFace_mono htv (hmem ζ hζ), cornerCoord_corner hv _⟩
  have hfc : Continuous fun ζ => facePoint (triangleMap ζ) :=
    continuous_const.add (faceSplit.continuous.comp
      (continuous_const.prodMk continuous_triangleMap))
  have hδc : ContinuousOn δ (closedBall 0 1) :=
    (contMDiffOn_simplexParam hT hv hvT).continuousOn.comp hfc.continuousOn hfp
  have hδi : InjOn δ (closedBall 0 1) := fun ζ hζ ζ' hζ' h => by
    obtain ⟨y, hy, hyζ⟩ := hreal ζ hζ
    obtain ⟨y', hy', hyζ'⟩ := hreal ζ' hζ'
    have e : y = y' := T.toHomeomorph.injective (hyζ.trans (h.trans hyζ'.symm))
    have e2 := congrArg (cornerCoord v) (hy.symm.trans ((congrArg Subtype.val e).trans hy'))
    rw [cornerCoord_corner hv, cornerCoord_corner hv, facePoint, facePoint] at e2
    exact bijOn_triangleMap.injOn hζ hζ'
      (congrArg Prod.snd (faceSplit.injective (add_left_cancel e2)))
  set A₀ : ℂ → (ℝ × ℂ) →L[ℝ] E3 := fun ζ =>
    simplexDeriv T v (facePoint (triangleMap ζ)) ∘L (faceSplit : (ℝ × ℂ) →L[ℝ] E3)
  have hA₀b : ∀ ζ ∈ closedBall (0 : ℂ) 1, Bijective (A₀ ζ) := fun ζ hζ =>
    (bijective_simplexDeriv hT hv hvT (hfp ζ hζ)).comp faceSplit.bijective
  have hA₀c : ContinuousOn (fun ζ => ambient ι (δ ζ) ∘L A₀ ζ) (closedBall 0 1) :=
    ((continuousOn_ambient_simplexDeriv hι hT hv hvT).comp hfc.continuousOn hfp).clm_comp
      continuousOn_const
  set d₀ : FramedDisc ι := ⟨δ, A₀, hδc, hδi, hA₀b, hA₀c⟩
  have hδt : ∀ ζ ∈ closedBall (0 : ℂ) 1, δ ζ ∈ T.simplex t := fun ζ hζ => by
    obtain ⟨y, hy, hyζ⟩ := hreal ζ hζ
    exact ⟨y, show (y : Fin T.numVertices → ℝ) ∈ closedFace t from hy ▸ hmem ζ hζ, hyζ⟩
  obtain ⟨R, hR, hRx⟩ := exists_frame_of_ne_zero
    (d₀.continuousOn_coord hι (hu.comp_continuousOn hδc))
    fun ζ hζ => d₀.coord_ne_zero hι hζ (hu0 _ (hδt ζ hζ))
  set d : FramedDisc ι := ⟨δ, fun ζ => A₀ ζ ∘L R ζ, hδc, hδi,
    fun ζ hζ => (hA₀b ζ hζ).comp (hRx ζ hζ).1, hA₀c.clm_comp hR⟩
  have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  set z₀ : E3 := facePoint 0
  have hz₀ : z₀ ∈ cornerSimplex v := by simpa [z₀, triangleMap_zero] using hfp 0 h0b
  have hp0 : simplexParam T v z₀ = δ 0 := by simp [δ, z₀, triangleMap_zero]
  set p := δ 0
  set c := extChartAt 𝓘(ℝ, E3) p
  set D : E3 →L[ℝ] E3 := chartDeriv p p ∘L simplexDeriv T v z₀
  have hDb : Bijective D :=
    (bijective_chartDeriv (mem_extChartAt_source p)).comp (bijective_simplexDeriv hT hv hvT hz₀)
  set De : E3 ≃L[ℝ] E3 := (LinearEquiv.ofBijective D.toLinearMap hDb).toContinuousLinearEquiv
  refine ⟨d, De.symm.trans faceSplit.symm, ?_, ?_, fun ζ hζ => ?_, fun ζ hζ y hy i hi => ?_,
    fun ζ hζ => ?_⟩
  · have hlit : (fun z => c (simplexParam T v z) - c p - D (z - z₀))
        =o[𝓝[cornerSimplex v] z₀] fun z => z - z₀ := by
      have h1 : HasFDerivWithinAt (c ∘ simplexParam T v) D (cornerSimplex v) z₀ := by
        have hc : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) c (simplexParam T v z₀) := by
          rw [hp0]
          exact mdifferentiableAt_extChartAt (mem_chart_source E3 p)
        have e : D = chartDeriv p (simplexParam T v z₀) ∘L simplexDeriv T v z₀ := by
          rw [hp0]
        rw [e]
        exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
          (hc.hasMFDerivAt.comp_hasMFDerivWithinAt z₀
            (hasMFDerivWithinAt_simplexParam hT hv hvT hz₀))
      refine h1.isLittleO.congr_left fun z => ?_
      simp [hp0, map_sub]
    set Q := De.symm.trans faceSplit.symm
    have ht : Tendsto (fun ζ => facePoint (triangleMap ζ)) (𝓝 (0 : ℂ))
        (𝓝[cornerSimplex v] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [z₀, triangleMap_zero] using hfc.tendsto 0
      · filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with ζ hζ using hfp ζ hζ
    have hS : (fun ζ => facePoint (triangleMap ζ) - z₀) =O[𝓝 (0 : ℂ)] triangleMap := by
      refine (((faceSplit : (ℝ × ℂ) →L[ℝ] E3).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)).isBigO_comp triangleMap _).congr_left fun ζ => ?_
      simp [z₀, facePoint, Prod.mk_zero_zero]
    have hlit' : (fun ζ => (Q (c (δ ζ) - c p)).2 - triangleMap ζ) =o[𝓝 (0 : ℂ)] triangleMap := by
      refine ((((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (Q : E3 →L[ℝ] ℝ × ℂ)).isBigO_comp _ _
        ).trans_isLittleO ((hlit.comp_tendsto ht).trans_isBigO hS)).congr_left fun ζ => ?_
      have e : facePoint (triangleMap ζ) - z₀ = faceSplit (0, triangleMap ζ) := by
        simp [z₀, facePoint, Prod.mk_zero_zero]
      have e2 : ∀ x, De.symm (D x) = x := fun x => De.symm_apply_apply x
      simp only [comp_apply, ContinuousLinearMap.comp_apply]
      rw [e]
      simp [Q, e2, δ, c, p, map_sub]
    filter_upwards [hlit'.def (show (0 : ℝ) < 1 / 2 by norm_num)] with ζ hζb hζ0 a b ha hb hab hzero
    have hg := triangleGauge_pos hζ0
    have hn := norm_pos_iff.2 hζ0
    set l := ‖ζ‖ / triangleGauge ζ
    have hl : 0 < l := div_pos hn hg
    have hT : triangleMap ζ = l • ζ := rfl
    set q := (Q (c (δ ζ) - c p)).2
    have h1 : a • (q - triangleMap ζ) = -((a * l + b) • ζ) := by
      rw [hT, smul_sub, smul_smul, eq_neg_iff_add_eq_zero, add_smul]
      rw [← hzero]
      abel
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg (add_nonneg (mul_nonneg ha hl.le) hb)] at h2
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at hζb
    rw [hT] at h2
    have h3 := mul_le_mul_of_nonneg_left hζb ha
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_pos (mul_pos ha' hl) hn, mul_nonneg hb hn.le]
    · simp only [zero_mul, zero_add] at h2 hab
      nlinarith
  · refine subset_antisymm (fun x ⟨ζ, hζ, hx⟩ => hx ▸ hδt ζ hζ) ?_
    rintro x ⟨y, hy, rfl⟩
    set z := cornerCoord v (y : Fin T.numVertices → ℝ)
    have hz : corner v z = y := corner_cornerCoord hv (closedFace_mono htv hy)
    set w : ℂ := ⟨z 0 - 1 / 3, z 1 - 1 / 3⟩
    have hz2 : z 2 = 0 := by
      rw [show z 2 = (y : Fin T.numVertices → ℝ) (v (Fin.succ 2)) from cornerCoord_apply v _ 2]
      refine hy.2 _ ?_
      simp [t, hv.eq_iff]
    have hzw : facePoint w = z := by
      ext i
      obtain ⟨a0, a1, a2⟩ := facePoint_apply w
      fin_cases i
      · simpa [w] using a0
      · simpa [w] using a1
      · simpa [hz2] using a2
    obtain ⟨ζ, hζ, hζw⟩ := bijOn_triangleMap.surjOn (show triangleGauge w ≤ 1 from
      (corner_facePoint_mem_iff hv w).1.1 (by rw [hzw, hz]; exact hy))
    refine ⟨ζ, hζ, ?_⟩
    show simplexParam T v (facePoint (triangleMap ζ)) = _
    rw [hζw, hzw, simplexParam, hz]
    exact extendMap_apply T y
  · have hζ' : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    obtain ⟨y, hy, hyζ⟩ := hreal ζ hζ'
    obtain ⟨i, hi, hi0⟩ := (corner_facePoint_mem_iff hv (triangleMap ζ)).2.1
      (by rw [triangleGauge_triangleMap, hζ])
    refine ⟨i, hi, y, show (y : Fin T.numVertices → ℝ) ∈ closedFace (t.erase i) from ?_, hyζ⟩
    rw [hy]
    refine ⟨(hmem ζ hζ').1, ?_⟩
    intro j hj
    by_cases hji : j = i
    · exact hji ▸ hi0
    · exact (hmem ζ hζ').2 j fun hjt => hj (Finset.mem_erase.2 ⟨hji, hjt⟩)
  · obtain ⟨y', hy', hy'ζ⟩ := hreal ζ (mem_closedBall_zero_iff.2 hζ.le)
    obtain rfl : y = y' := T.toHomeomorph.injective (hy.trans hy'ζ.symm)
    rw [hy']
    exact (corner_facePoint_mem_iff hv _).2.2 (by rwa [triangleGauge_triangleMap]) i hi
  · refine d.coord_eq hι hζ ?_
    show A₀ ζ (R ζ (1, 0)) = _
    rw [(hRx ζ hζ).2]
    exact d₀.frame_coord hι u hζ

end EulerVect
