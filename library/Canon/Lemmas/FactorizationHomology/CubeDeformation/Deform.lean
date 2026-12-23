import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Coordinates
import Canon.Lemmas.FactorizationHomology.CubeAtPoint

/-!
# Deforming embeddings of cubes in cubes to rectilinear ones

With radii that are small against the room around the centres, an embedding of cubes in cubes is
deformed in two steps to a rectilinear one with the same centres: first the cubes shrink, then
the embedding is linearised at the centres and the matrices there run back along the paths.  Both
steps keep rectilinear embeddings rectilinear.

## Main definitions and results

* `FactorizationHomology.CubeDeformation.IsSmall`: radii small against the room.
* `FactorizationHomology.CubeDeformation.shrunk`, `linearised`: the two deformations.
* `FactorizationHomology.CubeDeformation.isRect_linearised_of_eq_zero`: the end is rectilinear.
-/

open Topology Set Metric
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.CubeDeformation

variable {n k l : ℕ}

/-- How far from its centre a cube of radius `r` can reach during the linearisation. -/
def reach (e : CubeEmb n k l) (r : Fin k → ℝ) (c : Fin k) : ℝ := r c * (bound e c + 1)

/-- The radii `r` are small for `e`: the cubes of these radii stay in the cubes and apart. -/
def IsSmall (e : CubeEmb n k l) (r : Fin k → ℝ) : Prop :=
  ∀ c, (0 < r c ∧ r c ≤ 1 / 2) ∧ ‖centre e c‖ + reach e r c ≤ 1 ∧
    ∀ c', c' ≠ c → target e c' = target e c →
      reach e r c + reach e r c' ≤ dist (centre e c) (centre e c')

/-- Embeddings with small radii. -/
abbrev Small (n k l : ℕ) : Type := {q : CubeEmb n k l × (Fin k → ℝ) // IsSmall q.1 q.2}

/-- The reach is positive. -/
theorem reach_pos (q : Small n k l) (c : Fin k) : 0 < reach q.1.1 q.1.2 c :=
  mul_pos (q.2 c).1.1 (by linarith [bound_nonneg q.1.1 c])

/-! ### Shrinking -/

/-- The scale of the cube `c` at the time `τ` of the shrinking. -/
def factor (r : Fin k → ℝ) (τ : I) (c : Fin k) : ℝ := 1 - (τ : ℝ) * (1 - r c)

/-- The scales lie between the radius and one. -/
theorem factor_mem {r : Fin k → ℝ} {c : Fin k} (h0 : 0 < r c) (h1 : r c ≤ 1 / 2) (τ : I) :
    0 < factor r τ c ∧ factor r τ c ≤ 1 := by
  unfold factor
  constructor <;> nlinarith [τ.2.1, τ.2.2]

/-- The rectilinear map that shrinks the cube `c` at the time `τ`. -/
def scaling (q : Small n k l) (τ : I) (c : Fin k) : RectMap n :=
  RectMap.homothety (factor q.1.2 τ c) 0 (factor_mem (q.2 c).1.1 (q.2 c).1.2 τ).1
    (by simpa using (factor_mem (q.2 c).1.1 (q.2 c).1.2 τ).2)

/-- The shrinking maps multiply the coordinates by their factors. -/
theorem scaling_apply (q : Small n k l) (τ : I) (c : Fin k) (y : Cube n) :
    ((scaling q τ c).apply y).1 = factor q.1.2 τ c • y.1 := by
  funext i
  rw [scaling, RectMap.apply_homothety]
  simp

/-- The shrinking maps depend continuously on the radii and the time. -/
theorem continuous_scaling (c : Fin k) :
    Continuous fun q : Small n k l × I => scaling q.1 q.2 c := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) ?_) _
  · show Continuous fun q : Small n k l × I => factor q.1.1.2 q.2 c
    unfold factor
    fun_prop
  · exact continuous_const

/-- The shrinking of `k` cubes as a rectilinear embedding with its path. -/
def shrink (q : Small n k l) (τ : I) : Emb1 (Sum.inl k : Piece n) (Sum.inl k) :=
  ⟨(rectMap id (scaling q τ), rectPath (scaling q τ)),
    (isRectPair_iff.2 ⟨fun p p' h => by
        rw [rectMap_apply, rectMap_apply] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨c, y⟩ := p
        obtain ⟨c', y'⟩ := p'
        obtain rfl : c = c' := h1
        exact Prod.ext rfl ((scaling q τ c).apply_injective h2),
      fun c => ⟨c, scaling q τ c, fun y => ⟨rectMap_apply id (scaling q τ) (c, y),
        fun t => rectPath_apply (scaling q τ) ((c, y), t)⟩⟩⟩ : IsRectPair _ _).isEmb1⟩

/-- The shrinking is rectilinear. -/
theorem isRectPair_shrink (q : Small n k l) (τ : I) :
    IsRectPair (shrink q τ).map (shrink q τ).path :=
  isRectPair_iff.2 ⟨(shrink q τ).injective_map, fun c => ⟨c, scaling q τ c, fun y =>
    ⟨rectMap_apply id (scaling q τ) (c, y), fun t => rectPath_apply (scaling q τ) ((c, y), t)⟩⟩⟩

/-- The embedding shrunk at the time `τ`. -/
def shrunk (q : Small n k l) (τ : I) : CubeEmb n k l := q.1.1.comp (shrink q τ)

/-- The shrinking depends continuously on the data. -/
theorem continuous_shrunk : Continuous fun q : Small n k l × I => shrunk q.1 q.2 := by
  refine (Emb1.continuous_comp _ _ _).comp
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_)
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun p : ((Small n k l × I) × Cube n) × Fin k =>
        ((p.2, (scaling p.1.1.1 p.1.1.2 p.2).apply p.1.2) : Fin k × Cube n) :=
      continuous_prod_of_discrete_right.2 fun c => continuous_const.prodMk
        (RectMap.continuous_apply_uncurry.comp
          (((continuous_scaling c).comp continuous_fst).prodMk continuous_snd))
    exact h.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun p : ((Small n k l × I) × I) × Fin k =>
        (scaling p.1.1.1 p.1.1.2 p.2).twist (p.1.2 : ℝ) :=
      continuous_prod_of_discrete_right.2 fun c => RectMap.continuous_twist.comp
        (((continuous_scaling c).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    have hg : Continuous fun q : (Small n k l × I) × ((Fin k × Cube n) × I) =>
        ((q.1, q.2.2), q.2.1.1) := by fun_prop
    exact (h.comp hg).congr fun q => (rectPath_apply (scaling q.1.1 q.1.2) q.2).symm

/-- At the time zero nothing has shrunk. -/
theorem shrunk_zero (q : Small n k l) : shrunk q 0 = q.1.1 := by
  have h : shrink q 0 = Emb1.id _ := by
    have hs : ∀ c, scaling q 0 c = RectMap.one := fun c => RectMap.eq_of_apply_eq fun y =>
      Subtype.ext (by rw [scaling_apply, RectMap.apply_one]; simp [factor])
    refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
    · refine (rectMap_apply id (scaling q 0) p).trans ?_
      rw [hs, RectMap.apply_one]
      rfl
    · refine (rectPath_apply (scaling q 0) p).trans ?_
      rw [hs, RectMap.twist_one]
      rfl
  rw [shrunk, h, Emb1.comp_id]

/-- A shrunk embedding maps into the image of the embedding. -/
theorem range_shrunk_subset (q : Small n k l) (τ : I) :
    range (shrunk q τ).map ⊆ range q.1.1.map := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

/-- Shrinking keeps rectilinear embeddings rectilinear. -/
theorem isRect_shrunk {q : Small n k l} (h : q.1.1.IsRect) (τ : I) : (shrunk q τ).IsRect :=
  (isRectPair_shrink q τ).comp h

/-! ### Linearising -/

/-- The point of norm below one half at which the cube `c` is read. -/
def radial (r : Fin k → ℝ) (c : Fin k) (y : Fin n → ℝ) : Fin n → ℝ := r c • y

/-- The points that are read have norm at most one half. -/
theorem norm_radial_le (q : Small n k l) (c : Fin k) (y : Cube n) :
    ‖radial q.1.2 c y.1‖ ≤ 1 / 2 := by
  rw [radial, norm_smul, Real.norm_of_nonneg (q.2 c).1.1.le]
  exact (mul_le_of_le_one_right (q.2 c).1.1.le (norm_lt_one_of_mem_cube y).le).trans (q.2 c).1.2

/-- The coordinate of the linearised embedding. -/
def linPoint (q : Small n k l) (p : Stage) (c : Fin k) (y : Fin n → ℝ) : Fin n → ℝ :=
  centre q.1.1 c + slope q.1.1 c p (radial q.1.2 c y) (radial q.1.2 c y)

/-- A linearised cube stays within its reach. -/
theorem norm_linPoint_sub_lt (q : Small n k l) (p : Stage) (c : Fin k) (y : Cube n) :
    ‖linPoint q p c y.1 - centre q.1.1 c‖ < reach q.1.1 q.1.2 c := by
  rw [linPoint, add_sub_cancel_left]
  have hr : ‖radial q.1.2 c y.1‖ ≤ q.1.2 c := by
    rw [radial, norm_smul, Real.norm_of_nonneg (q.2 c).1.1.le]
    exact mul_le_of_le_one_right (q.2 c).1.1.le (norm_lt_one_of_mem_cube y).le
  calc ‖slope q.1.1 c p (radial q.1.2 c y.1) (radial q.1.2 c y.1)‖
      ≤ ‖slope q.1.1 c p (radial q.1.2 c y.1)‖ * ‖radial q.1.2 c y.1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ bound q.1.1 c * q.1.2 c :=
        mul_le_mul (norm_slope_le _ _ _ _) hr (norm_nonneg _) (bound_nonneg _ _)
    _ < reach q.1.1 q.1.2 c := by rw [reach]; linarith [(q.2 c).1.1]

/-- A linearised cube stays in the cube. -/
theorem linPoint_mem_cube (q : Small n k l) (p : Stage) (c : Fin k) (y : Cube n) :
    linPoint q p c y.1 ∈ Cube n := mem_cube_of_norm_lt <| by
  have := norm_linPoint_sub_lt q p c y
  have := norm_le_norm_add_norm_sub' (linPoint q p c y.1) (centre q.1.1 c)
  linarith [(q.2 c).2.1]

/-- The linearised map of points. -/
def linMapFun (q : Small n k l) (p : Stage) (z : Fin k × Cube n) : Fin l × Cube n :=
  (target q.1.1 z.1, ⟨linPoint q p z.1 z.2.1, linPoint_mem_cube q p z.1 z.2⟩)

/-- The linearised maps are continuous in all data. -/
theorem continuous_linMapFun :
    Continuous fun z : (Small n k l × Stage) × (Fin k × Cube n) =>
      linMapFun z.1.1 z.1.2 z.2 := by
  have h : Continuous fun z : ((Small n k l × Stage) × Cube n) × Fin k =>
      linMapFun z.1.1.1 z.1.1.2 (z.2, z.1.2) := by
    refine continuous_prod_of_discrete_right.2 fun c => ?_
    have he : Continuous fun z : (Small n k l × Stage) × Cube n => z.1.1.1.1 := by fun_prop
    have hr : Continuous fun z : (Small n k l × Stage) × Cube n =>
        radial z.1.1.1.2 c z.2.1 := by unfold radial; fun_prop
    refine ((continuous_target c).comp he).prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_centre c).comp he).add (((continuous_slope c).comp (he.prodMk
      ((continuous_snd.comp continuous_fst).prodMk hr))).clm_apply hr)
  exact h.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
    (continuous_fst.comp continuous_snd))

/-- The path of the linearised embedding. -/
def linPath (q : Small n k l) (p : Stage) (z : (Fin k × Cube n) × I) : GLn n :=
  q.1.1.path ((z.1.1, half ((p.1.1 : ℝ) • radial q.1.2 z.1.1 z.1.2.1)), p.1.2 * z.2) *
    (scaling q 1 z.1.1).twist (z.2 : ℝ)

/-- The linearised paths are continuous in all data. -/
theorem continuous_linPath :
    Continuous fun z : (Small n k l × Stage) × ((Fin k × Cube n) × I) =>
      linPath z.1.1 z.1.2 z.2 := by
  have h : Continuous fun z : ((Small n k l × Stage) × (Cube n × I)) × Fin k =>
      linPath z.1.1.1 z.1.1.2 ((z.2, z.1.2.1), z.1.2.2) := by
    refine continuous_prod_of_discrete_right.2 fun c => ?_
    refine Continuous.mul (continuous_eval.comp (((Emb1.continuous_path _ _).comp
      (show Continuous fun z : (Small n k l × Stage) × (Cube n × I) => z.1.1.1.1 by
        fun_prop)).prodMk ((continuous_const.prodMk (continuous_half.comp ?_)).prodMk ?_)))
      (RectMap.continuous_twist.comp (((continuous_scaling c).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_const)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    · dsimp only [radial]
      fun_prop
    · dsimp only
      fun_prop
  exact h.comp ((continuous_fst.prodMk ((continuous_snd.comp (continuous_fst.comp
    continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_snd)))

/-- The matrix at the end of a linearised path. -/
theorem linPath_one_apply (q : Small n k l) (p : Stage) (c : Fin k) (y : Cube n)
    (v : Fin n → ℝ) :
    ((linPath q p ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
      matrixAt q.1.1 c ((p.1.1 : ℝ) • radial q.1.2 c y.1) p.1.2 (radial q.1.2 c v) := by
  rw [linPath, mul_one, Units.val_mul]
  refine congrArg (matrixAt q.1.1 c _ p.1.2) (funext fun i => ?_)
  simp [scaling, radial, factor, RectMap.scale_homothety]

/-- The linearised coordinates are smooth, injective and have the matrices as differentials. -/
theorem linPoint_spec (q : Small n k l) (p : Stage) (c : Fin k) :
    ContDiffOn ℝ ∞ (linPoint q p c) (Cube n) ∧ InjOn (linPoint q p c) (Cube n) ∧
      ∀ y : Cube n, HasFDerivAt (linPoint q p c)
        ((linPath q p ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y.1 := by
  have hr0 : q.1.2 c ≠ 0 := (q.2 c).1.1.ne'
  by_cases ha : p.1.1 = 0
  · set M := matrixAt q.1.1 c 0 p.1.2
    have hM : linPoint q p c =
        fun y => centre q.1.1 c + (M.comp (q.1.2 c • ContinuousLinearMap.id ℝ _)) y := by
      funext y
      simp [linPoint, slope_of_eq_zero _ _ ha, radial, M]
    refine ⟨hM ▸ (contDiff_const.add (ContinuousLinearMap.contDiff _)).contDiffOn,
      fun x _ y _ h => ?_, fun y => ?_⟩
    · rw [hM] at h
      have h' := (ContinuousLinearEquiv.unitsEquiv ℝ _
        (q.1.1.path ((c, half (0 : Fin n → ℝ)), p.1.2))).injective
          (show M (q.1.2 c • x) = M (q.1.2 c • y) by simpa using add_left_cancel h)
      exact smul_right_injective _ hr0 h'
    · rw [hM]
      refine ((ContinuousLinearMap.hasFDerivAt _).const_add _).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      rw [linPath_one_apply, ha]
      simp [radial, M]
  · have hb : p.1.2 = 1 := p.2.resolve_right ha
    have ha' : (p.1.1 : ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨g, hgs, hg⟩ := exists_coord q.1.1 c
    set F : (Fin n → ℝ) → Fin n → ℝ := fun y =>
      centre q.1.1 c + (p.1.1 : ℝ)⁻¹ • (g (((p.1.1 : ℝ) * q.1.2 c) • y) - centre q.1.1 c)
    have hin : ∀ y ∈ Cube n, ((p.1.1 : ℝ) * q.1.2 c) • y ∈ Cube n := fun y hy =>
      mem_cube_of_norm_lt <| by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg p.1.1.2.1 (q.2 c).1.1.le)]
        exact (mul_le_of_le_one_left (norm_nonneg y)
          (mul_le_one₀ p.1.1.2.2 (q.2 c).1.1.le ((q.2 c).1.2.trans (by norm_num)))).trans_lt
          (norm_lt_one_of_mem_cube ⟨y, hy⟩)
    have hF : EqOn (linPoint q p c) F (Cube n) := fun y hy => by
      have h := smul_slope_apply q.1.1 c hb hg (norm_radial_le q c ⟨y, hy⟩)
      have h' := congrArg ((p.1.1 : ℝ)⁻¹ • ·) h
      simp only [inv_smul_smul₀ ha', radial, smul_smul] at h'
      simp only [linPoint, F, radial]
      rw [← h']
    have hFs : ContDiffOn ℝ ∞ F (Cube n) :=
      contDiffOn_const.add (((hgs.comp (contDiff_const_smul _).contDiffOn hin).sub
        contDiffOn_const).const_smul _)
    refine ⟨hFs.congr hF, fun x hx y hy h => ?_, fun y => ?_⟩
    · rw [hF hx, hF hy] at h
      have h1 := sub_left_inj.1 (smul_right_injective _ (inv_ne_zero ha') (add_left_cancel h))
      have h2 : q.1.1.map (c, ⟨_, hin x hx⟩) = q.1.1.map (c, ⟨_, hin y hy⟩) :=
        Prod.ext ((fst_map_eq_target _ _ _).trans (fst_map_eq_target _ _ _).symm)
          (Subtype.ext ((hg ⟨_, hin x hx⟩).1.trans (h1.trans (hg ⟨_, hin y hy⟩).1.symm)))
      exact smul_right_injective _ (mul_ne_zero ha' hr0)
        (congrArg Subtype.val (Prod.mk.inj (q.1.1.injective_map h2)).2)
    · have hd := ((((hg ⟨_, hin y.1 y.2⟩).2.comp y.1 ((hasFDerivAt_id y.1).const_smul
        ((p.1.1 : ℝ) * q.1.2 c))).sub_const (centre q.1.1 c)).const_smul
          (p.1.1 : ℝ)⁻¹).const_add (centre q.1.1 c)
      refine (hd.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((RectMap.isOpen_cube n).mem_nhds y.2) hF)).congr_fderiv
          (ContinuousLinearMap.ext fun v => ?_)
      rw [linPath_one_apply, hb]
      have hh : half (((p.1.1 : ℝ) * q.1.2 c) • y.1) = ⟨_, hin y.1 y.2⟩ :=
        Subtype.ext (half_of_norm_le (by
          rw [← smul_smul, norm_smul, Real.norm_of_nonneg p.1.1.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) p.1.1.2.2).trans
            (norm_radial_le q c y)))
      simp [matrixAt, hh, radial, smul_smul, ha']

/-- The map of points of the linearised embedding is injective. -/
theorem injective_linMapFun (q : Small n k l) (p : Stage) :
    Function.Injective (linMapFun q p) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  obtain ⟨ht, hx⟩ := Prod.mk.inj h
  have hx' : linPoint q p c y.1 = linPoint q p c' y'.1 := congrArg Subtype.val hx
  by_cases hc : c = c'
  · subst hc
    exact Prod.ext rfl (Subtype.ext ((linPoint_spec q p c).2.1 y.2 y'.2 hx'))
  · exfalso
    have h1 := (q.2 c).2.2 c' (Ne.symm hc) ht.symm
    have h2 := norm_linPoint_sub_lt q p c y
    have h3 := norm_linPoint_sub_lt q p c' y'
    have h4 := dist_triangle_left (centre q.1.1 c) (centre q.1.1 c') (linPoint q p c y.1)
    rw [dist_eq_norm (linPoint q p c y.1), dist_eq_norm (linPoint q p c y.1)] at h4
    rw [hx'] at h4 h2
    linarith

/-- The linearised map of points. -/
def linMapC (q : Small n k l) (p : Stage) : C(Fin k × Cube n, Fin l × Cube n) :=
  ⟨linMapFun q p, continuous_linMapFun.comp (Continuous.prodMk_right (q, p))⟩

/-- The linearised path of matrices. -/
def linPathC (q : Small n k l) (p : Stage) : C((Fin k × Cube n) × I, GLn n) :=
  ⟨linPath q p, continuous_linPath.comp (Continuous.prodMk_right (q, p))⟩

/-- The linearised map with its path is a framed embedding. -/
theorem isEmb1_linearised (q : Small n k l) (p : Stage) :
    IsEmb1 (Sum.inl k) (Sum.inl l) (linMapC q p) (linPathC q p) := by
  refine isEmb1_inl_iff.2 ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (linMapC q p).continuous (injective_linMapFun q p)
    (isOpenMap_prod_of_discrete_left.2 fun c => ?_), fun z => ?_, fun c => ?_⟩
  · intro U hU
    obtain ⟨hs, hi, -⟩ := linPoint_spec q p c
    have hV : IsOpen ((Subtype.val : Cube n → Fin n → ℝ) '' U) :=
      (RectMap.isOpen_cube n).isOpenEmbedding_subtypeVal.isOpenMap U hU
    have hsub : (Subtype.val : Cube n → Fin n → ℝ) '' U ⊆ Cube n := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hW := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hV
      (hs.continuousOn.mono hsub) (hi.mono hsub)
    have he : (fun y : Cube n => linMapC q p (c, y)) '' U =
        {target q.1.1 c} ×ˢ (Subtype.val ⁻¹'
          (linPoint q p c '' ((Subtype.val : Cube n → Fin n → ℝ) '' U))) := by
      ext ⟨j, x⟩
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, y.1, mem_image_of_mem _ hy, rfl⟩
      · rintro ⟨rfl, _, ⟨y, hy, rfl⟩, h⟩
        exact ⟨y, hy, Prod.ext rfl (Subtype.ext h)⟩
    rw [he]
    exact (isOpen_discrete _).prod (hW.preimage continuous_subtype_val)
  · show linPath q p (z, 0) = 1
    rw [linPath, mul_zero, Emb1.path_zero, one_mul]
    exact RectMap.twist_zero _
  · obtain ⟨hs, -, hd⟩ := linPoint_spec q p c
    refine ⟨1, fun y => ((fun _ : Fin 1 => (target q.1.1 c : ℝ)), linPoint q p c y),
      contDiffOn_const.prodMk hs, fun y => ⟨rfl, fun v => ⟨linMapFun q p (c, y),
        ((linPath q p ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v, ?_⟩⟩⟩
    rw [((hasFDerivAt_const (fun _ : Fin 1 => (target q.1.1 c : ℝ)) y.1).prodMk (hd y)).fderiv]
    rfl

/-- The linearised embedding. -/
def linearised (q : Small n k l) (p : Stage) : CubeEmb n k l :=
  ⟨(linMapC q p, linPathC q p), isEmb1_linearised q p⟩

/-- The linearised embedding depends continuously on the data. -/
theorem continuous_linearised : Continuous fun q : Small n k l × Stage => linearised q.1 q.2 :=
  Continuous.subtype_mk (Continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_linMapFun)
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_linPath)) _

/-- A linearised cube lies within its reach of its centre, in the cube of the centre. -/
theorem mem_range_linearised {q : Small n k l} {p : Stage} {z : Fin l × Cube n}
    (hz : z ∈ range (linearised q p).map) :
    ∃ c, z.1 = target q.1.1 c ∧ dist z.2.1 (centre q.1.1 c) < reach q.1.1 q.1.2 c := by
  obtain ⟨⟨c, y⟩, rfl⟩ := hz
  exact ⟨c, rfl, (dist_eq_norm _ _).trans_lt (norm_linPoint_sub_lt q p c y)⟩

/-- The linearisation starts where the shrinking ends. -/
theorem shrunk_one (q : Small n k l) : shrunk q 1 = linearised q ⟨(1, 1), Or.inl rfl⟩ := by
  have hy : ∀ (c : Fin k) (y : Cube n),
      (scaling q 1 c).apply y = half ((1 : ℝ) • radial q.1.2 c y.1) := fun c y =>
    Subtype.ext (by
      rw [scaling_apply, one_smul, half_of_norm_le (norm_radial_le q c y)]
      simp [factor, radial])
  refine Emb1.ext (ContinuousMap.ext fun ⟨c, y⟩ => ?_) (ContinuousMap.ext fun ⟨⟨c, y⟩, t⟩ => ?_)
  · obtain ⟨g, -, hg⟩ := exists_coord q.1.1 c
    show q.1.1.map (rectMap id (scaling q 1) (c, y)) = linMapFun q ⟨(1, 1), _⟩ (c, y)
    rw [rectMap_apply]
    refine Prod.ext (fst_map_eq_target _ _ _) (Subtype.ext ?_)
    have h := smul_slope_apply q.1.1 c (p := ⟨(1, 1), Or.inl rfl⟩) rfl hg
      (norm_radial_le q c y)
    simp only [Set.Icc.coe_one, one_smul] at h
    show _ = linPoint q ⟨(1, 1), _⟩ c y.1
    rw [linPoint, h, add_sub_cancel]
    refine (hg ((scaling q 1 c).apply y)).1.trans (congrArg g ?_)
    rw [scaling_apply]
    simp [factor, radial]
  · show q.1.1.path (rectMap id (scaling q 1) (c, y), t) * rectPath (scaling q 1) ((c, y), t) = _
    rw [rectMap_apply, rectPath_apply]
    show _ = linPath q ⟨(1, 1), _⟩ ((c, y), t)
    simp only [linPath, id, hy, one_mul, Set.Icc.coe_one]

/-- An embedding whose linearisation has diagonal matrices with the entries `a` is rectilinear
after it. -/
theorem isRect_linearised_of_diag (q : Small n k l) (p : Stage)
    (h : ∀ c, ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ (x : Fin n → ℝ) (t : I),
      matrixAt q.1.1 c x (p.1.2 * t) = RectMap.diagCLM fun i => a i ^ (t : ℝ)) :
    (linearised q p).IsRect := by
  refine isRectPair_iff.2 ⟨(linearised q p).injective_map, fun c => ?_⟩
  obtain ⟨a, ha, hat⟩ := h c
  have hr := (q.2 c).1.1
  have hm : ∀ x, matrixAt q.1.1 c x p.1.2 = RectMap.diagCLM a := fun x => by
    simpa using hat x 1
  have hv : ∀ y : Fin n → ℝ,
      linPoint q p c y = fun i => (a i * q.1.2 c) * y i + centre q.1.1 c i := fun y => by
    funext i
    simp [linPoint, slope, hm, radial]
    ring
  have ha' : ∀ i, 0 < a i * q.1.2 c := fun i => mul_pos (ha i) hr
  refine ⟨target q.1.1 c, RectMap.ofBounds _ (centre q.1.1 c) ha' (fun y i => by
    simpa [hv] using linPoint_mem_cube q p c y i), fun y => ⟨Prod.ext rfl (Subtype.ext
      ((hv y.1).trans (funext fun i => (RectMap.apply_ofBounds _ _ ha' _ y i).symm))), fun t => ?_⟩⟩
  refine Units.ext ?_
  show ((linPath q p ((c, y), t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = _
  rw [linPath, Units.val_mul, RectMap.twist_val, RectMap.twist_val]
  refine (congrArg (· * _) (hat _ t)).trans ?_
  rw [RectMap.diagCLM_mul]
  refine congrArg RectMap.diagCLM (funext fun i => ?_)
  simp only [Pi.mul_apply]
  rw [show (RectMap.ofBounds _ (centre q.1.1 c) ha' _).scale i = a i * q.1.2 c from rfl,
    Real.mul_rpow (ha i).le hr.le]
  simp [scaling, RectMap.scale_homothety, factor]

/-- When the matrices have run back the embedding is rectilinear. -/
theorem isRect_linearised_of_eq_zero (q : Small n k l) {p : Stage} (h : p.1.2 = 0) :
    (linearised q p).IsRect :=
  isRect_linearised_of_diag q p fun c => ⟨1, fun _ => one_pos, fun x t => by
    rw [h, zero_mul, matrixAt_zero]
    exact (RectMap.diagCLM_eq_one fun i => Real.one_rpow _).symm⟩

/-- Linearising keeps rectilinear embeddings rectilinear. -/
theorem isRect_linearised {q : Small n k l} (h : q.1.1.IsRect) (p : Stage) :
    (linearised q p).IsRect :=
  isRect_linearised_of_diag q p fun c => by
    obtain ⟨c', ρ, hρ⟩ := h.1.exists_rectMap c
    refine ⟨fun i => ρ.scale i ^ (p.1.2 : ℝ), fun i => Real.rpow_pos_of_pos (ρ.scale_pos i) _,
      fun x t => ?_⟩
    rw [matrixAt, h.2 c c' ρ hρ _ _, RectMap.twist_val]
    refine congrArg RectMap.diagCLM (funext fun i => ?_)
    rw [Set.Icc.coe_mul, Real.rpow_mul (ρ.scale_pos i).le]

end FactorizationHomology.CubeDeformation
