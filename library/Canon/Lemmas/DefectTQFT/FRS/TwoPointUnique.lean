/-
The world sheet of the two-point correlator on the disc is unique.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.Checks.WorldSheetSegments
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetMaps
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Chart

/-!
# Uniqueness of the sheet of the two-point correlator on the disc

Two world sheets of the two-point correlator on the disc with the same fields are isomorphic by the
map that keeps the coordinates.

## Main results

* `DefectTQFT.FRS.exists_diffeomorph_of_coord`: oriented surfaces with the same coordinates.
* `DefectTQFT.FRS.TwoPointDisc.exists_iso`: uniqueness of the sheet.
-/

open CategoryTheory RibbonGraphB Set Topology
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Surfaces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
  [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) T} {f : S → E} {g : T → E}
  {β : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- Coordinates whose derivatives read off the orientation are immersions. -/
theorem injective_mfderiv_of_pos
    (ho : ∀ x u v, IsPositivePair o x u v →
      0 < β (f x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f x u) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f x v)) (x : S) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  obtain ⟨u, hu, -⟩ := exists_isPositivePair o x hv0
  have h := ho x u v hu
  rw [hv] at h
  exact (h.trans_eq (map_zero _)).false

/-- Compact oriented surfaces with the same coordinates, which read off the orientation, are
isomorphic by the map that keeps the coordinates. -/
theorem exists_diffeomorph_of_coord [FiniteDimensional ℝ E] [CompactSpace S] [CompactSpace T]
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (hfi : Function.Injective f)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ g) (hgi : Function.Injective g) (h : range f = range g)
    (hβ : ∀ p, (β p).IsAlt)
    (ho : ∀ x u v, IsPositivePair o x u v →
      0 < β (f x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f x u) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f x v))
    (ho' : ∀ x u v, IsPositivePair o' x u v →
      0 < β (g x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g x u) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g x v)) :
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T, o.Preserves o' e ∧ g ∘ e = f := by
  obtain ⟨e, rfl⟩ := BareCurves.exists_diffeomorph_of_range_eq hf hfi
    (injective_mfderiv_of_pos ho) hg hgi (injective_mfderiv_of_pos ho') h
  have hd (x : S) (u : TangentSpace (𝓡∂ 2) x) :
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (g ∘ e) x u : E) =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g (e x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x u) :=
    mfderiv_comp_apply x (hg.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _) u
  refine ⟨e, fun x => ?_, rfl⟩
  refine (Manifold.Orientation.preservesAt_or_neg o o'
    ((e.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right
    fun hn => ?_
  obtain ⟨u, v, huv⟩ : ∃ u v : TangentSpace (𝓡∂ 2) x, IsPositivePair o x u v := by
    obtain ⟨u, hu, -⟩ := exists_isPositivePair o x (v := show TangentSpace (𝓡∂ 2) x from
      EuclideanSpace.single 0 (1 : ℝ)) (by
        change (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0
        simp)
    exact ⟨u, _, hu⟩
  have h1 := ho' _ _ _ (isPositivePair_neg_iff.1 ((isPositivePair_mfderiv_iff hn).2 huv))
  have h2 := ho x u v huv
  rw [hd, hd] at h2
  exact h1.not_gt (neg_pos.1 (h2.trans_eq ((hβ _).neg _ _).symm))

end Surfaces

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

namespace TwoPointDisc

variable {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T T' : TwoPointDisc A M N U U' ψ ψ')

/-- The area of two vectors of the plane, with clockwise pairs positive. -/
def areaForm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => a.2 * b.1 - a.1 * b.2) (fun a b c => by simp; ring)
    (fun r a b => by simp; ring) (fun a b c => by simp; ring) (fun r a b => by simp; ring)

theorem areaForm_isAlt : areaForm.IsAlt := fun v => by
  simp only [areaForm, LinearMap.mk₂_apply]
  ring

theorem areaForm_pos {x : T.sheet.carrier} {u v : TangentSpace (𝓡∂ 2) x}
    (h : IsPositivePair T.sheet.orientation x u v) :
    0 < areaForm (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord x u)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord x v) :=
  sub_pos.2 (by linarith [T.coord_positive x u v h])

/-- The flat disc is the sheet, with its coordinates and its orientation. -/
theorem exists_flat : ∃ g : FlatDisc.Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T.sheet.carrier,
    BordismB.planarDisc.orientation.Preserves T.sheet.orientation g ∧
      T.coord ∘ g = FlatDisc.flatCoord :=
  exists_diffeomorph_of_coord (β := fun _ => areaForm) FlatDisc.contMDiff_flatCoord
    FlatDisc.flatCoord_injective T.coord_smooth T.coord_injective
    (FlatDisc.range_flatCoord.trans T.coord_range.symm) (fun _ => areaForm_isAlt)
    (fun _ u v h => sub_pos.2 (sub_neg.1 ((FlatDisc.isPositivePair_iff u v).1 h)))
    fun _ _ _ => T.areaForm_pos

/-- The half of the boundary after an insertion has the source of its field as label. -/
theorem segmentLabel_eq_bdrySource (b : Bool)
    (x : ↥((𝓡∂ 2).boundary T.sheet.carrier \ range T.sheet.bdryPt))
    (hx : side b * (T.coord x).1 < 0) :
    T.sheet.segmentLabel x = T.sheet.bdrySource (T.bdryEquiv b) := by
  obtain ⟨g, hg, hc⟩ := T.exists_flat
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  -- the boundary, run through from the insertion
  let f : ℝ → T.sheet.carrier := fun t => g (rimPath (FlatDisc.endAngle b - t))
  have hf (t : ℝ) : T.coord (f t) = (-(side b * Real.sin t), side b * Real.cos t) := by
    refine (congrFun hc _).trans ((FlatDisc.flatCoord_rimPath _).trans ?_)
    cases b <;> simp [FlatDisc.endAngle, RoundSphere.heightSign, side, Real.cos_sub, Real.sin_sub]
  have h0 : f 0 = T.sheet.bdryPt (T.bdryEquiv b) :=
    T.coord_injective ((hf 0).trans (by simp [T.bdry_pole b]))
  let p₀ := rimPath (FlatDisc.endAngle b - 0)
  let v : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) g p₀
    (show TangentSpace (𝓡∂ 2) p₀ from -rimVel (FlatDisc.endAngle b - 0))
  have hv : IsBoundaryPositive T.sheet.orientation (f 0) v := by
    refine (isBoundaryPositive_mfderiv_iff (g.isLocalDiffeomorph _) (hg _)
      (rimPath_mem_boundary _)).2 ?_
    rw [sub_zero]
    exact FlatDisc.isBoundaryPositive_endVec b
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => FlatDisc.endAngle b - t) 0
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id 0).const_sub _).hasMFDerivAt
    have h2 := hasMFDerivAt_rimPath (FlatDisc.endAngle b - 0)
    have h3 := ((g.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp _ h2).comp 0 h1
    refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv (𝓡∂ 2) (𝓡∂ 2) g p₀ ((-1 : ℝ) • rimVel (FlatDisc.endAngle b - 0)) = (1 : ℝ) • v
    rw [one_smul, neg_one_smul]
  have hseg : ∀ t ∈ Ioo 0 Real.pi,
      f t ∈ (𝓡∂ 2).boundary T.sheet.carrier \ range T.sheet.bdryPt := fun t ht => by
    refine ⟨(T.mem_boundary_iff _).2 ?_, ?_⟩
    · rw [hf]
      linear_combination (Real.sin t ^ 2 + Real.cos t ^ 2) * hs + Real.sin_sq_add_cos_sq t
    · rintro ⟨c, hc⟩
      obtain ⟨b', rfl⟩ := T.bdryEquiv.surjective c
      have h1 := congrArg Prod.fst ((hf t).symm.trans
        ((congrArg T.coord hc.symm).trans (T.bdry_pole b').1))
      have h2 := Real.sin_pos_of_mem_Ioo ht
      refine (mul_ne_zero (left_ne_zero_of_mul_eq_one hs) h2.ne') (neg_eq_zero.1 h1)
  obtain ⟨s, hs0, hxs⟩ : ∃ s ∈ Ioo 0 Real.pi, f s = x := by
    have h1 := (T.mem_boundary_iff _).1 x.2.1
    set q := T.coord x
    have h2 : (side b * q.2) ^ 2 = 1 - (side b * q.1) ^ 2 := by
      linear_combination (q.1 ^ 2 + q.2 ^ 2) * hs + h1
    have h3 : |side b * q.2| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, h2]
      nlinarith
    refine ⟨Real.arccos (side b * q.2), ⟨Real.arccos_pos.2 (abs_lt.1 h3).2,
      lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_⟩, T.coord_injective ((hf _).trans ?_)⟩
    · exact (abs_lt.1 h3).1.not_ge (Real.arccos_eq_pi.1 h)
    · rw [Real.cos_arccos (abs_lt.1 h3).1.le (abs_lt.1 h3).2.le, Real.sin_arccos, h2,
        sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_neg hx]
      exact Prod.ext (by linear_combination q.1 * hs) (by linear_combination q.2 * hs)
  have hδ : Continuous fun t : Ioo 0 Real.pi => (⟨f t, hseg t t.2⟩ :
      ↥((𝓡∂ 2).boundary T.sheet.carrier \ range T.sheet.bdryPt)) := by
    refine Continuous.subtype_mk ?_ _
    exact g.continuous.comp (contMDiff_rimPath.continuous.comp (by fun_prop))
  obtain ⟨t, ht, ht'⟩ := ((Checks.WorldSheetSegments.eventually_segmentLabel T.sheet _ h0 hv
    hm).1.and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have : PreconnectedSpace (Ioo 0 Real.pi) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  refine Eq.trans ?_ (ht (hseg t ht'))
  refine Eq.trans (congrArg _ (Subtype.ext hxs.symm))
    ((T.sheet.isLocallyConstant_segmentLabel.comp_continuous hδ).apply_eq_of_preconnectedSpace
      ⟨s, hs0⟩ ⟨t, ht'⟩)

/-- Each point of the boundary off the insertions lies after one of them. -/
theorem exists_side_mul_neg (x : ↥((𝓡∂ 2).boundary T.sheet.carrier \ range T.sheet.bdryPt)) :
    ∃ b, side b * (T.coord x).1 < 0 := by
  rcases lt_trichotomy (T.coord x).1 0 with h | h | h
  · exact ⟨true, by simpa [side] using h⟩
  · have h1 := (T.mem_boundary_iff _).1 x.2.1
    rw [h, zero_pow two_ne_zero, zero_add] at h1
    obtain ⟨b, hb⟩ : ∃ b, (T.coord x).2 = side b :=
      (sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm)).elim
        (fun h => ⟨true, by simpa [side] using h⟩) fun h => ⟨false, by simpa [side] using h⟩
    exact (x.2.2 ⟨T.bdryEquiv b, T.coord_injective ((T.bdry_pole b).1.trans
      (Prod.ext h.symm hb.symm))⟩).elim
  · exact ⟨false, by simpa [side] using h⟩

/-- **Uniqueness of the two-point disc.**  Two world sheets of the two-point correlator on the disc
with the same fields are isomorphic by the map that keeps the coordinates. -/
theorem exists_iso :
    ∃ e : WorldSheet.Iso T.sheet T'.sheet, T'.coord ∘ e.toDiffeomorph = T.coord := by
  obtain ⟨e, he, hc⟩ := exists_diffeomorph_of_coord (β := fun _ => areaForm) T.coord_smooth
    T.coord_injective T'.coord_smooth T'.coord_injective (T.coord_range.trans T'.coord_range.symm)
    (fun _ => areaForm_isAlt) (fun _ _ _ => T.areaForm_pos) fun _ _ _ => T'.areaForm_pos
  have h0 := T.isEmpty_bulk
  have h0' := T'.isEmpty_bulk
  have hpt (b : Bool) : e (T.sheet.bdryPt (T.bdryEquiv b)) = T'.sheet.bdryPt (T'.bdryEquiv b) :=
    T'.coord_injective ((congrFun hc _).trans ((T.bdry_pole b).1.trans (T'.bdry_pole b).1.symm))
  have hb (b : Bool) : (T.bdryEquiv.symm.trans T'.bdryEquiv) (T.bdryEquiv b) = T'.bdryEquiv b := by
    simp
  refine ⟨{
    toDiffeomorph := e
    preserves := he
    bulkEquiv := Equiv.equivOfIsEmpty _ _
    map_bulkPt := isEmptyElim
    map_bulkVec := isEmptyElim
    bulkLeft_eq := isEmptyElim
    bulkRight_eq := isEmptyElim
    bulkField_eq := isEmptyElim
    bdryEquiv := T.bdryEquiv.symm.trans T'.bdryEquiv
    map_bdryPt := T.bdryEquiv.forall_congr_right.1 fun b => by rw [hb, hpt]
    map_bdryVec := T.bdryEquiv.forall_congr_right.1 fun b => ?_
    bdryColour_eq := T.bdryEquiv.forall_congr_right.1 fun b => ?_
    bdrySource_eq := T.bdryEquiv.forall_congr_right.1 fun b => ?_
    bdryTarget_eq := T.bdryEquiv.forall_congr_right.1 fun b => ?_
    bdryField_eq := T.bdryEquiv.forall_congr_right.1 fun b => ?_
    segmentLabel_eq := fun x y hxy => ?_ }, hc⟩
  · rw [hb]
    have key (y : T'.sheet.carrier) (hy : y = T'.sheet.bdryPt (T'.bdryEquiv b))
        (w : EuclideanSpace ℝ (Fin 2)) (hw : IsBoundaryPositive T'.sheet.orientation y w) :
        ∃ c > (0 : ℝ), w = c • tangentCoord (T'.sheet.bdryVec (T'.bdryEquiv b)) := by
      subst hy
      obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive T'.sheet.orientation
        (T'.sheet.bdryPt (T'.bdryEquiv b))
      obtain ⟨h1, h2⟩ := (hσ _).1 hw
      obtain ⟨h3, h4⟩ := (hσ _).1 (T'.bdry_pole b).2
      set w' := tangentCoord (T'.sheet.bdryVec (T'.bdryEquiv b))
      replace h1 : w 0 = 0 := h1
      replace h2 : 0 < σ * w 1 := h2
      have h5 : w' 1 ≠ 0 := right_ne_zero_of_mul h4.ne'
      refine ⟨w 1 / w' 1, ?_, PiLp.ext fun i => ?_⟩
      · have := div_pos h2 h4
        rwa [mul_div_mul_left _ _ (left_ne_zero_of_mul h4.ne')] at this
      · fin_cases i
        · simp [h1, h3]
        · simp [h5]
    exact key _ (hpt b) _ ((isBoundaryPositive_mfderiv_iff (e.isLocalDiffeomorph _) (he _)
      (T.sheet.bdryPt_boundary _)).2 (T.bdry_pole b).2)
  · rw [hb]
    cases b
    exacts [T'.lower_field.1.trans T.lower_field.1.symm,
      T'.upper_field.1.trans T.upper_field.1.symm]
  · rw [hb]
    cases b
    exacts [T'.lower_field.2.1.trans T.lower_field.2.1.symm,
      T'.upper_field.2.1.trans T.upper_field.2.1.symm]
  · rw [hb]
    cases b
    exacts [T'.lower_field.2.2.1.trans T.lower_field.2.2.1.symm,
      T'.upper_field.2.2.1.trans T.upper_field.2.2.1.symm]
  · rw [hb]
    cases b
    exacts [T'.lower_field.2.2.2.trans T.lower_field.2.2.2.symm,
      T'.upper_field.2.2.2.trans T.upper_field.2.2.2.symm]
  · obtain ⟨b, hx⟩ := T.exists_side_mul_neg x
    have hy : side b * (T'.coord y).1 < 0 := by
      rwa [← hxy, show T'.coord (e x) = T.coord x from congrFun hc x]
    rw [T.segmentLabel_eq_bdrySource b x hx, T'.segmentLabel_eq_bdrySource b y hy]
    cases b
    exacts [T'.lower_field.2.1.trans T.lower_field.2.1.symm,
      T'.upper_field.2.1.trans T.upper_field.2.1.symm]

end TwoPointDisc

end DefectTQFT.FRS

end
