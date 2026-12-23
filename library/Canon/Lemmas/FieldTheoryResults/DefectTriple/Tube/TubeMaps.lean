/-
The tube around the subspace and the collar inside it.
-/
import Canon.Lemmas.ChainFactorization.CollarEmbedding
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.OpenParts

/-!
# Tubes and collars

The tube is the set of points of `(-1, 1)^d × ℝ^(n-d)` at distance less than one from the
subspace.  A half open cube stands for it, the distance being affine in the first coordinate and
zero at the end: a rectilinear map keeping the end scales the distance, so it is linear.  The
collar of an open cube goes onto the tube without the subspace by this change of the radial
coordinate, compatibly with the paths of matrices of both.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.tube h`, `tubeScale h ρ`: the tube and its embeddings.
* `FieldTheoryResults.DefectTriple.collarScale h ρ`: the embeddings of the collar of one cube.
* `FieldTheoryResults.DefectTriple.collarToTube h`: the collar in the tube.
* `FieldTheoryResults.DefectTriple.tubeScale_comp_collarToTube`: naturality at maps keeping the end.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension ChainFactorization.Collar
open scoped unitInterval ContDiff

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-! ### Diagonal matrices by their logarithms -/

/-- The diagonal matrix with the exponentials of given entries. -/
def diagExp {m : ℕ} (a : Fin m → ℝ) : GLn m where
  val := RectMap.diagCLM fun i => Real.exp (a i)
  inv := RectMap.diagCLM fun i => Real.exp (-a i)
  val_inv := by ext v i; simp [← mul_assoc, ← Real.exp_add]
  inv_val := by ext v i; simp [← mul_assoc, ← Real.exp_add]

/-- A diagonal matrix on a vector. -/
@[simp]
theorem diagExp_apply {m : ℕ} (a v : Fin m → ℝ) (i : Fin m) :
    (diagExp a : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) v i = Real.exp (a i) * v i :=
  rfl

/-- The exponentials turn sums into products. -/
theorem diagExp_add {m : ℕ} (a b : Fin m → ℝ) : diagExp (a + b) = diagExp a * diagExp b :=
  Units.ext (ContinuousLinearMap.ext fun v => funext fun i => by simp [Real.exp_add, mul_assoc])

/-- The matrix of zero is the identity. -/
theorem diagExp_zero {m : ℕ} : diagExp (0 : Fin m → ℝ) = 1 :=
  Units.ext (ContinuousLinearMap.ext fun v => funext fun i => by simp)

/-- The matrix depends continuously on the entries. -/
theorem continuous_diagExp (m : ℕ) : Continuous (diagExp : (Fin m → ℝ) → GLn m) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_clm_apply.2 fun v => continuous_pi fun i =>
      ((Real.continuous_exp.comp (continuous_apply i)).mul continuous_const).congr fun _ => rfl
  · exact continuous_clm_apply.2 fun v => continuous_pi fun i =>
      ((Real.continuous_exp.comp (continuous_apply i).neg).mul continuous_const).congr fun _ => rfl

/-- The matrices of a rectilinear map by their logarithms. -/
theorem twist_eq_diagExp {m : ℕ} (ρ : RectMap m) (t : ℝ) :
    ρ.twist t = diagExp fun i => t * Real.log (ρ.scale i) :=
  Units.ext (ContinuousLinearMap.ext fun v => funext fun i => by
    simp [Real.rpow_def_of_pos (ρ.scale_pos i), mul_comm t])

variable (h : d ≤ n)

/-- A diagonal matrix along the first coordinates, at a direction. -/
theorem radialGL_diagExp_apply {u : Fin n → ℝ} (hu : normalInner d u u = 1) (b : Fin d → ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    (radialGL h hu (diagExp (Fin.cons 0 b)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v i =
      if hi : (i : ℕ) < d then Real.exp (b ⟨i, hi⟩) * v i else v i := by
  change radialCLM h u (diagExp (Fin.cons 0 b) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) v i = _
  rw [radialCLM_apply, Pi.add_apply, ofRadial_apply, Pi.add_apply, Pi.smul_apply, pad_apply,
    rest_apply]
  have h₀ : ((diagExp (Fin.cons 0 b) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))
      (toRadial h u v) - toRadial h u v) 0 = 0 := by simp
  rw [h₀]
  split_ifs with hi
  · have e : ∀ w : Fin (d + 1) → ℝ, w ⟨(i : ℕ) + 1, by omega⟩ = w (Fin.succ ⟨i, hi⟩) :=
      fun _ => rfl
    simp only [smul_zero, add_zero, neg_zero]
    rw [Pi.sub_apply, diagExp_apply, Fin.cons_succ, toRadial_succ, SliceExtension.restrict_apply,
      show Fin.castLE h ⟨(i : ℕ), hi⟩ = i from rfl]
    ring
  · simp

/-! ### The linear maps of the tube -/

/-- A rectilinear map of the `(d + 1)`-cube, the first coordinate scaling the last ones. -/
def extendHalf (ρ : RectMap (d + 1)) : RectMap n :=
  ⟨(fun i => if hi : (i : ℕ) < d then ρ.scale (Fin.succ ⟨i, hi⟩) else ρ.scale 0,
    fun i => if hi : (i : ℕ) < d then ρ.shift (Fin.succ ⟨i, hi⟩) else 0), fun i => by
    dsimp only
    split_ifs with hi
    · exact ρ.2 _
    · refine ⟨ρ.scale_pos 0, ?_⟩
      rw [abs_zero, zero_add]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (ρ.2 0).2⟩

/-- The scaling factors of the extension. -/
theorem scale_extendHalf (ρ : RectMap (d + 1)) (i : Fin n) :
    (extendHalf ρ : RectMap n).scale i =
      if hi : (i : ℕ) < d then ρ.scale (Fin.succ ⟨i, hi⟩) else ρ.scale 0 :=
  rfl

/-- The translation of the extension. -/
theorem shift_extendHalf (ρ : RectMap (d + 1)) (i : Fin n) :
    (extendHalf ρ : RectMap n).shift i =
      if hi : (i : ℕ) < d then ρ.shift (Fin.succ ⟨i, hi⟩) else 0 :=
  rfl

/-- Extension keeps composition. -/
theorem extendHalf_comp (ρ ρ' : RectMap (d + 1)) :
    (extendHalf (ρ.comp ρ') : RectMap n) = (extendHalf ρ).comp (extendHalf ρ') := by
  refine RectMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [RectMap.scale_comp, RectMap.shift_comp, scale_extendHalf, shift_extendHalf] <;>
    split_ifs <;> simp

/-- Extension keeps the identity. -/
theorem extendHalf_one : (extendHalf (RectMap.one : RectMap (d + 1)) : RectMap n) = RectMap.one := by
  refine RectMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [scale_extendHalf, shift_extendHalf]

/-- Extension is continuous. -/
theorem continuous_extendHalf :
    Continuous (extendHalf : RectMap (d + 1) → RectMap n) := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _ <;> by_cases hi : (i : ℕ) < d <;>
    simp only [hi, dif_pos, dif_neg, not_false_eq_true]
  · exact (continuous_apply _).comp RectMap.continuous_scale
  · exact (continuous_apply _).comp RectMap.continuous_scale
  · exact (continuous_apply _).comp RectMap.continuous_shift
  · exact continuous_const

/-- The matrices of an extension are a scaling of the normal coordinates and a diagonal matrix
along the first ones at any direction, in either order. -/
theorem twist_extendHalf {u : Fin n → ℝ} (hu : normalInner d u u = 1) (ρ : RectMap (d + 1))
    (t : ℝ) :
    ((extendHalf ρ).twist t : GLn n) = scaleGL d n (t * Real.log (ρ.scale 0)) *
        radialGL h hu (diagExp (Fin.cons 0 fun j => t * Real.log (ρ.scale j.succ))) ∧
      ∀ s, Commute (scaleGL d n s)
        (radialGL h hu (diagExp (Fin.cons 0 fun j => t * Real.log (ρ.scale j.succ)))) := by
  have hs : ∀ (s : ℝ) (v : Fin n → ℝ) (i : Fin n),
      (scaleGL d n s : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v i =
        if (i : ℕ) < d then v i else Real.exp s * v i := fun s v i => by
    change scaleCLM d n s v i = _
    rw [scaleCLM_apply, Pi.add_apply, Pi.smul_apply, rest_apply, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨Units.ext (ContinuousLinearMap.ext fun v => funext fun i => ?_),
    fun s => Units.ext (ContinuousLinearMap.ext fun v => funext fun i => ?_)⟩
  · rw [twist_eq_diagExp, diagExp_apply, Units.val_mul, mul_apply_eq_comp, hs,
      radialGL_diagExp_apply, scale_extendHalf]
    split_ifs <;> simp
  · simp only [Units.val_mul, mul_apply_eq_comp, hs, radialGL_diagExp_apply]
    split_ifs <;> ring

/-! ### The tube -/

/-- The points over the cube at distance less than one from the subspace. -/
def tubeRegion : Set (Fin n → ℝ) :=
  {x | SliceExtension.restrict h x ∈ Cube d ∧ radiusSq d x < 1}

/-- The tube is open. -/
theorem isOpen_tubeRegion : IsOpen (tubeRegion h) :=
  ((RectMap.isOpen_cube d).preimage (SliceExtension.restrict h).continuous).inter
    (isOpen_lt continuous_radiusSq continuous_const)

/-- The tube as a framed manifold. -/
abbrev tube : FramedManifold n :=
  openPart (isOpen_tubeRegion h)

/-- The collar of one cube, as an open part. -/
abbrev collarPart : FramedManifold n :=
  openPart (Collar.isOpen_region h 1)

/-- The normal coordinates after a map of the tube. -/
theorem rest_extendHalf_affine (ρ : RectMap (d + 1)) (x : Fin n → ℝ) :
    rest d n ((extendHalf ρ).affine x) = ρ.scale 0 • rest d n x := by
  funext i
  simp only [rest_apply, RectMap.affine, scale_extendHalf, shift_extendHalf, Pi.smul_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- The first coordinates after a map of the tube. -/
theorem restrict_extendHalf_affine (ρ : RectMap (d + 1)) (x : Fin n → ℝ) (j : Fin d) :
    SliceExtension.restrict h ((extendHalf ρ).affine x) j =
      ρ.scale j.succ * SliceExtension.restrict h x j + ρ.shift j.succ := by
  simp only [SliceExtension.restrict_apply, RectMap.affine, scale_extendHalf, shift_extendHalf]
  rw [dif_pos (by simp), dif_pos (by simp)]
  rfl

/-- A map of the tube keeps the tube. -/
theorem extendHalf_affine_mem (ρ : RectMap (d + 1)) {x : Fin n → ℝ} (hx : x ∈ tubeRegion h) :
    (extendHalf ρ).affine x ∈ tubeRegion h := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [restrict_extendHalf_affine]
    have h₁ := mul_lt_mul_of_pos_left (hx.1 j) (ρ.scale_pos j.succ)
    have h₂ : |ρ.shift j.succ| + ρ.scale j.succ ≤ 1 := (ρ.2 j.succ).2
    calc |ρ.scale j.succ * SliceExtension.restrict h x j + ρ.shift j.succ|
        ≤ ρ.scale j.succ * |SliceExtension.restrict h x j| + |ρ.shift j.succ| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (ρ.scale_pos j.succ)])
      _ < 1 := by linarith
  · have h₁ : radiusSq d ((extendHalf ρ).affine x) = ρ.scale 0 ^ 2 * radiusSq d x := by
      simp only [radiusSq, normalInner, rest_extendHalf_affine, Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h₂ : ρ.scale 0 ≤ 1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (ρ.2 0).2
    rw [h₁]
    refine mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (ρ.scale_pos 0).le h₂) ?_ hx.2
    rw [radiusSq, normalInner]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (rest d n x i)

/-- The points of a map of the tube. -/
def tubeScaleMap (ρ : RectMap (d + 1)) : C((tube h).support, (tube h).support) where
  toFun p := partPoint _ ⟨(extendHalf ρ).affine (coord p),
    extendHalf_affine_mem h ρ (coord_mem p)⟩
  continuous_toFun := continuous_partPoint.comp
    (((extendHalf ρ).affineHomeomorph.continuous.comp continuous_coord).subtype_mk _)

/-- The paths of a map of the tube. -/
def tubeScalePath (ρ : RectMap (d + 1)) : C((tube h).support × I, GLn n) :=
  ⟨fun q => (extendHalf ρ).twist (q.2 : ℝ), RectMap.continuous_twist.comp
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))⟩

/-- A map of the tube is an embedding. -/
def tubeScale (ρ : RectMap (d + 1)) : Emb1 (Sum.inr (tube h) : Piece n) (Sum.inr (tube h)) :=
  ⟨(tubeScaleMap h ρ, tubeScalePath h ρ), isEmb1_openPart (extendHalf ρ).affine (fun _ => rfl)
    (fun _ _ hpq => coord_injective ((extendHalf ρ).affineHomeomorph.injective
      (congrArg coord hpq)))
    (fun _ => (contDiff_pi.2 fun i =>
      ((contDiff_apply ℝ ℝ i).const_smul ((extendHalf ρ).scale i)).add contDiff_const).contDiffAt)
    (fun _ => RectMap.twist_zero _) fun _ => ((extendHalf ρ).hasFDerivAt_affine _).congr_fderiv
      (ContinuousLinearMap.ext fun v => funext fun i =>
        (RectMap.diagCLM_apply _ _ _).trans ((RectMap.twist_apply_one _ v i).symm.trans rfl))⟩

/-- Maps of the tube compose. -/
theorem tubeScale_comp (ρ ρ' : RectMap (d + 1)) :
    tubeScale h (ρ.comp ρ') = (tubeScale h ρ).comp (tubeScale h ρ') := by
  refine Emb1.ext (ContinuousMap.ext fun p => coord_injective ?_) (ContinuousMap.ext fun q => ?_)
  · change (extendHalf (ρ.comp ρ')).affine (coord p) = (extendHalf ρ).affine
      ((extendHalf ρ').affine (coord p))
    funext i
    simp only [extendHalf_comp, RectMap.affine, RectMap.scale_comp, RectMap.shift_comp]
    ring
  · change (extendHalf (ρ.comp ρ')).twist (q.2 : ℝ) =
      (extendHalf ρ).twist (q.2 : ℝ) * (extendHalf ρ').twist (q.2 : ℝ)
    rw [extendHalf_comp, RectMap.twist_comp]

/-- The identity of the tube. -/
theorem tubeScale_one : tubeScale h RectMap.one = Emb1.id _ := by
  refine Emb1.ext (ContinuousMap.ext fun p => coord_injective ?_) (ContinuousMap.ext fun q => ?_)
  · change (extendHalf RectMap.one).affine (coord p) = coord p
    rw [extendHalf_one]
    exact funext fun i => by simp [RectMap.affine]
  · change (extendHalf RectMap.one).twist (q.2 : ℝ) = 1
    rw [extendHalf_one, RectMap.twist_one]

/-- Maps of the tube depend continuously on the coefficients. -/
theorem continuous_tubeScale : Continuous (tubeScale h) := by
  refine Continuous.subtype_mk (Continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
  · refine continuous_partPoint.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    exact ((((continuous_apply i).comp RectMap.continuous_scale).comp
      (continuous_extendHalf.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_coord.comp continuous_snd))).add
      (((continuous_apply i).comp RectMap.continuous_shift).comp
        (continuous_extendHalf.comp continuous_fst))
  · exact RectMap.continuous_twist.comp ((continuous_extendHalf.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-! ### The collar in the tube -/

/-- The embedding of the collar of one cube of a rectilinear map. -/
def collarScale (ρ : RectMap (d + 1)) :
    Emb1 (Sum.inr (collarPart h) : Piece n) (Sum.inr (collarPart h)) :=
  collarEmbedding h (Emb1.ofRect ρ)

/-- The radial coordinate that a first coordinate stands for. -/
def endCoord (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (-Real.log ((1 - w 0) / 2)) (Fin.tail w)

/-- The first cube is not moved. -/
theorem shift_zero (c : Fin 1) : shift d ((c : ℕ) : ℝ) = 0 := by
  funext j
  induction j using Fin.cases <;> simp [shift, Fin.val_eq_zero]

/-- The cube under a point of the collar of one cube. -/
theorem cubePoint_collarPart (p : (collarPart h).support) :
    ((cubePoint h 1 p).2 : Fin (d + 1) → ℝ) = coords h (coord p) := by
  have e := shift_add_cubePoint (h := h) p
  have e₀ : shift d (((cubePoint h 1 p).1 : ℕ) : ℝ) = 0 :=
    shift_zero _
  rwa [e₀, zero_add] at e

/-- The coordinates of a point of the collar of one cube lie in the cube. -/
theorem coords_mem_cube (p : (collarPart h).support) : coords h (coord p) ∈ Cube (d + 1) :=
  cubePoint_collarPart h p ▸ (cubePoint h 1 p).2.2

/-- A point of the collar of one cube in the tube, by coordinates. -/
def toTube (x : Fin n → ℝ) : Fin n → ℝ :=
  place (endCoord (coords h x)) x

/-- The logarithm of the distance in the tube. -/
theorem logRadius_toTube {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    logRadius d (toTube h x) = Real.log ((1 - coords h x 0) / 2) :=
  (logRadius_place _ hx).trans (by simp [endCoord])

/-- The collar goes into the tube. -/
theorem toTube_mem (p : (collarPart h).support) : toTube h (coord p) ∈ tubeRegion h := by
  have hx : rest d n (coord p) ≠ 0 := (coord_mem p).1
  have hw := coords_mem_cube h p
  refine ⟨fun j => ?_, ?_⟩
  · have e := congrFun (coords_place h (endCoord (coords h (coord p))) hx) j.succ
    simp only [coords, Fin.cons_succ, endCoord, Fin.tail] at e
    rw [show SliceExtension.restrict h (toTube h (coord p)) j =
      SliceExtension.restrict h (coord p) j from e]
    simpa [coords] using hw j.succ
  · rw [← exp_two_logRadius (x := toTube h (coord p)) (rest_place_ne_zero _ hx),
      Real.exp_lt_one_iff]
    have hl := Real.log_neg (x := (1 - coords h (coord p) 0) / 2)
      (by linarith [(abs_lt.1 (hw 0)).2]) (by linarith [(abs_lt.1 (hw 0)).1])
    linarith [logRadius_toTube h hx]

/-- The inclusion of the collar in the tube is continuous. -/
theorem continuous_toTube : Continuous fun p : (collarPart h).support => toTube h (coord p) := by
  have hc : Continuous fun p : (collarPart h).support => coords h (coord p) :=
    (continuousOn_coords h).comp_continuous continuous_coord fun p => (coord_mem p).1
  refine continuousOn_place.comp_continuous
    (f := fun p : (collarPart h).support => (endCoord (coords h (coord p)), coord p))
    ((Continuous.finCons ?_ (continuous_pi fun j => (continuous_apply j.succ).comp hc)).prodMk
      continuous_coord) fun p => (coord_mem p).1
  refine (Continuous.log ((continuous_const.sub ((continuous_apply 0).comp hc)).div_const _)
    fun p => ?_).neg
  exact (half_pos (sub_pos.2 (abs_lt.1 (coords_mem_cube h p 0)).2)).ne'

/-- The points of the collar in the tube. -/
def collarToTubeMap : C((collarPart h).support, (tube h).support) :=
  ⟨fun p => partPoint _ ⟨toTube h (coord p), toTube_mem h p⟩,
    continuous_partPoint.comp ((continuous_toTube h).subtype_mk _)⟩

/-- The logarithms of the matrices of the change of the radial coordinate at a point. -/
def endLog (w : Fin (d + 1) → ℝ) (t : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (-(t * Real.log (1 - w 0))) 0

/-- The paths of the collar in the tube. -/
def collarToTubePath : C((collarPart h).support × I, GLn n) where
  toFun q := scaleGL d n ((q.2 : ℝ) * logRadius d (toTube h (coord q.1))) *
    radialAt h 1 q.1 (diagExp (endLog (coords h (coord q.1)) q.2)) *
      (scaleGL d n ((q.2 : ℝ) * logRadius d (coord q.1)))⁻¹
  continuous_toFun := by
    have ht : Continuous fun q : (collarPart h).support × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun q : (collarPart h).support × I => coord q.1 :=
      continuous_coord.comp continuous_fst
    have hw : Continuous fun q : (collarPart h).support × I => coords h (coord q.1) :=
      (continuousOn_coords h).comp_continuous hx fun q => (coord_mem q.1).1
    have h₁ : Continuous fun q : (collarPart h).support × I =>
        logRadius d (toTube h (coord q.1)) :=
      continuousOn_logRadius.comp_continuous ((continuous_toTube h).comp continuous_fst)
        fun q => rest_place_ne_zero _ (coord_mem q.1).1
    have h₂ : Continuous fun q : (collarPart h).support × I => logRadius d (coord q.1) :=
      continuousOn_logRadius.comp_continuous hx fun q => (coord_mem q.1).1
    have h₃ : Continuous fun q : (collarPart h).support × I =>
        (q.1, diagExp (endLog (coords h (coord q.1)) q.2)) := by
      refine continuous_fst.prodMk ((continuous_diagExp _).comp
        (Continuous.finCons (ht.mul (Continuous.log (continuous_const.sub
          ((continuous_apply 0).comp hw)) fun q => ?_)).neg continuous_const))
      exact (sub_pos.2 (abs_lt.1 (coords_mem_cube h q.1 0)).2).ne'
    exact (((continuous_scaleGL.comp (ht.mul h₁)).mul (continuous_radialAt.comp h₃)).mul
      (continuous_scaleGL.comp (ht.mul h₂)).inv)

/-- The differential of the change of the radial coordinate. -/
theorem hasFDerivAt_endCoord {w : Fin (d + 1) → ℝ} (hw : w 0 < 1) :
    HasFDerivAt endCoord
      ((diagExp (endLog w 1) : GLn (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) w := by
  refine hasFDerivAt_pi'.2 fun j => ?_
  induction j using Fin.cases with
  | zero =>
    simp only [endCoord, Fin.cons_zero]
    let π : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hd : HasFDerivAt (fun z : Fin (d + 1) → ℝ => (1 - π z) * 2⁻¹)
        ((2⁻¹ : ℝ) • -π) w := (π.hasFDerivAt.const_sub 1).mul_const (2⁻¹ : ℝ)
    have hne : (1 - π w) * 2⁻¹ ≠ 0 := (mul_pos (sub_pos.2 hw) (by norm_num)).ne'
    refine ((hd.log hne).fun_neg.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [π, div_eq_mul_inv])
    have h₁ : (1 - w 0) ≠ 0 := (sub_pos.2 hw).ne'
    simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, diagExp_apply,
      endLog, Fin.cons_zero, neg_apply, smul_apply, smul_eq_mul, one_mul, Real.exp_neg,
      Real.exp_log (sub_pos.2 hw)]
    field_simp
  | succ j =>
    simp only [endCoord, Fin.cons_succ, Fin.tail]
    exact (ContinuousLinearMap.proj j.succ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [endLog])

/-- The collar in the tube is an embedding. -/
theorem isEmb1_collarToTube :
    IsEmb1 (Sum.inr (collarPart h)) (Sum.inr (tube h)) (collarToTubeMap h)
      (collarToTubePath h) := by
  refine isEmb1_openPart (toTube h) (fun _ => rfl) (fun p q hpq => ?_) (fun p => ?_) (fun p => ?_)
    fun p => ?_
  · have e : toTube h (coord p) = toTube h (coord q) := congrArg coord hpq
    have hp := (coord_mem p).1
    have hq := (coord_mem q).1
    have hw : endCoord (coords h (coord p)) = endCoord (coords h (coord q)) := by
      exact (coords_place h _ hp).symm.trans ((congrArg (coords h) e).trans (coords_place h _ hq))
    have hw' : coords h (coord p) = coords h (coord q) := by
      funext j
      induction j using Fin.cases with
      | zero =>
        have e₀ := congrFun hw 0
        simp only [endCoord, Fin.cons_zero, neg_inj] at e₀
        have hp₀ := (abs_lt.1 (coords_mem_cube h p 0)).2
        have hq₀ := (abs_lt.1 (coords_mem_cube h q 0)).2
        have := Real.log_injOn_pos (mem_Ioi.2 (by linarith : (0 : ℝ) < (1 - coords h (coord p) 0) / 2))
          (mem_Ioi.2 (by linarith : (0 : ℝ) < (1 - coords h (coord q) 0) / 2)) e₀
        linarith
      | succ j => simpa [endCoord, Fin.tail] using congrFun hw j.succ
    refine coord_injective ?_
    rw [← place_coords h (coord p), ← place_coords h (coord q), hw',
      ← place_place (coords h (coord q)) (endCoord (coords h (coord p))) hp,
      ← place_place (coords h (coord q)) (endCoord (coords h (coord q))) hq]
    exact congrArg (place _) e
  · have hx := (coord_mem p).1
    have hc := contDiffAt_coords h hx
    refine contDiffAt_place hx (contDiffAt_pi.2 fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      simp only [endCoord, Fin.cons_zero]
      exact (((contDiffAt_const.sub (contDiffAt_pi.1 hc 0)).div_const 2).log
        (half_pos (sub_pos.2 (abs_lt.1 (coords_mem_cube h p 0)).2)).ne').neg
    | succ j => simpa [endCoord, Fin.tail] using contDiffAt_pi.1 hc j.succ
  · change scaleGL d n (((0 : I) : ℝ) * _) * radialAt h 1 p (diagExp _) *
      (scaleGL d n (((0 : I) : ℝ) * _))⁻¹ = 1
    have e : endLog (coords h (coord p)) ((0 : I) : ℝ) = 0 := by
      funext j; induction j using Fin.cases <;> simp [endLog]
    rw [e, diagExp_zero, map_one]
    simp [scaleGL_zero]
  · have hx := (coord_mem p).1
    have hp₀ := (abs_lt.1 (coords_mem_cube h p 0)).2
    have hW := hasFDerivAt_endCoord hp₀
    have e : -endCoord (coords h (coord p)) 0 = logRadius d (toTube h (coord p)) :=
      (logRadius_place _ hx).symm
    refine (hasFDerivAt_place (h := h) hx (hW.comp (coord p) (hasFDerivAt_coords h hx))
      ).congr_fderiv ?_
    change scaleCLM d n _ * radialCLM h (direction d (coord p)) _ * scaleCLM d n _ =
      scaleCLM d n (((1 : I) : ℝ) * _) * radialCLM h (direction d (coord p)) _ *
        scaleCLM d n (-(((1 : I) : ℝ) * _))
    rw [Set.Icc.coe_one, one_mul, one_mul]
    rw [Function.comp_apply, e]

/-- The collar in the tube. -/
def collarToTube : Emb1 (Sum.inr (collarPart h) : Piece n) (Sum.inr (tube h)) :=
  ⟨(collarToTubeMap h, collarToTubePath h), isEmb1_collarToTube h⟩

/-- The collar in the tube misses the subspace. -/
theorem rest_collarToTube_ne_zero (p : (collarPart h).support) :
    rest d n (coord ((collarToTube h).map p)) ≠ 0 :=
  rest_place_ne_zero _ (coord_mem p).1

/-- The first coordinate after a map keeping the end. -/
theorem one_sub_affine_zero {ρ : RectMap (d + 1)} (hρ : ρ.scale 0 + ρ.shift 0 = 1)
    (w : Fin (d + 1) → ℝ) : 1 - ρ.affine w 0 = ρ.scale 0 * (1 - w 0) := by
  change 1 - (ρ.scale 0 * w 0 + ρ.shift 0) = _
  linear_combination -hρ

/-- **The collar in the tube is natural for the maps keeping the end.** -/
theorem tubeScale_comp_collarToTube {ρ : RectMap (d + 1)}
    (hρ : ρ.scale 0 + ρ.shift 0 = 1) :
    (tubeScale h ρ).comp (collarToTube h) = (collarToTube h).comp (collarScale h ρ) := by
  have key : ∀ p : (collarPart h).support,
      coords h (coord ((collarScale h ρ).map p)) = ρ.affine (coords h (coord p)) ∧
      toTube h (coord ((collarScale h ρ).map p)) =
        place (endCoord (ρ.affine (coords h (coord p)))) (coord p) ∧
      (extendHalf ρ).affine (toTube h (coord p)) =
        place (endCoord (ρ.affine (coords h (coord p)))) (coord p) := by
    intro p
    have hx := (coord_mem p).1
    have h₁ : coord ((collarScale h ρ).map p) = place (ρ.affine (coords h (coord p))) (coord p) := by
      refine (val_mk _ p).trans ?_
      have e₀ : shift d (((cubePoint h 1 p).1 : ℕ) : ℝ) = 0 := shift_zero _
      rw [show (((Emb1.ofRect ρ).map (cubePoint h 1 p)).1 : ℕ) = ((cubePoint h 1 p).1 : ℕ) from rfl,
        e₀, zero_add]
      exact congrArg (fun w => place (ρ.affine w) (coord p)) (cubePoint_collarPart h p)
    have h₂ : coords h (coord ((collarScale h ρ).map p)) = ρ.affine (coords h (coord p)) := by
      rw [h₁, coords_place h _ hx]
    refine ⟨h₂, ?_, ?_⟩
    · change place (endCoord (coords h (coord ((collarScale h ρ).map p)))) _ = _
      rw [h₂, h₁, place_place _ _ hx]
    · rw [← place_coords h ((extendHalf ρ).affine (toTube h (coord p)))]
      have hr : rest d n ((extendHalf ρ).affine (toTube h (coord p))) =
          ρ.scale 0 • rest d n (toTube h (coord p)) := rest_extendHalf_affine ρ _
      have hw₀ := (abs_lt.1 (coords_mem_cube h p 0)).2
      have hc : coords h ((extendHalf ρ).affine (toTube h (coord p))) =
          endCoord (ρ.affine (coords h (coord p))) := by
        funext j
        induction j using Fin.cases with
        | zero =>
          simp only [coords, endCoord, Fin.cons_zero, one_sub_affine_zero hρ, neg_inj]
          rw [logRadius_eq_of_rest (x := toTube h (coord p)) (t := Real.log (ρ.scale 0))
            (rest_place_ne_zero _ hx) (by rw [Real.exp_log (ρ.scale_pos 0), hr]),
            logRadius_toTube h hx, ← Real.log_mul (ρ.scale_pos 0).ne'
              (half_pos (sub_pos.2 hw₀)).ne']
          simp only [coords, Fin.cons_zero]
          ring_nf
        | succ j =>
          simp only [coords, endCoord, Fin.cons_succ, Fin.tail, RectMap.affine]
          rw [restrict_extendHalf_affine]
          have e := congrFun (coords_place h (endCoord (coords h (coord p))) hx) j.succ
          simp only [coords, Fin.cons_succ, endCoord, Fin.tail] at e
          rw [show SliceExtension.restrict h (toTube h (coord p)) j =
            SliceExtension.restrict h (coord p) j from e]
      rw [hc]
      have hd : direction d ((extendHalf ρ).affine (toTube h (coord p))) =
          direction d (coord p) :=
        (direction_eq_of_rest (rest_place_ne_zero _ hx) (ρ.scale_pos 0) hr).trans
          (direction_place _ hx)
      generalize endCoord (ρ.affine (coords h (coord p))) = W
      generalize (extendHalf ρ).affine (toTube h (coord p)) = y at hd
      rw [place, place, Real.exp_sub, Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg,
        ← Real.exp_neg, mul_smul, mul_smul]
      exact congrArg (fun z => pad (fun j => W j.succ) + Real.exp (-W 0) • z) hd
  refine Emb1.ext (ContinuousMap.ext fun p => coord_injective ?_)
    (ContinuousMap.ext fun q => ?_)
  · exact (key p).2.2.trans (key p).2.1.symm
  obtain ⟨p, t⟩ := q
  obtain ⟨hc, h₂, h₃⟩ := key p
  have hx := (coord_mem p).1
  have hw₀ := (abs_lt.1 (coords_mem_cube h p 0)).2
  have hl : logRadius d (toTube h (coord ((collarScale h ρ).map p))) =
      Real.log (ρ.scale 0) + logRadius d (toTube h (coord p)) := by
    rw [logRadius_toTube h (coord_mem ((collarScale h ρ).map p)).1, logRadius_toTube h hx, hc, one_sub_affine_zero hρ,
      mul_div_assoc, Real.log_mul (ρ.scale_pos 0).ne' (half_pos (sub_pos.2 hw₀)).ne']
  rw [Emb1.comp_path_apply, Emb1.comp_path_apply]
  change (extendHalf ρ).twist (t : ℝ) * (scaleGL d n ((t : ℝ) * logRadius d (toTube h (coord p))) *
      radialAt h 1 p (diagExp (endLog (coords h (coord p)) t)) *
      (scaleGL d n ((t : ℝ) * logRadius d (coord p)))⁻¹) =
    scaleGL d n ((t : ℝ) * logRadius d (toTube h (coord ((collarScale h ρ).map p)))) *
      radialAt h 1 ((collarScale h ρ).map p)
        (diagExp (endLog (coords h (coord ((collarScale h ρ).map p))) t)) *
      (scaleGL d n ((t : ℝ) * logRadius d (coord ((collarScale h ρ).map p))))⁻¹ *
    (scaleGL d n ((t : ℝ) * logRadius d (coord ((collarScale h ρ).map p))) *
      radialAt h 1 p (ρ.twist (t : ℝ)) * (scaleGL d n ((t : ℝ) * logRadius d (coord p)))⁻¹)
  rw [show radialAt h 1 ((collarScale h ρ).map p) = radialAt h 1 p from radialAt_mk _ p, hc, hl,
    mul_add]
  obtain ⟨hT, hcomm⟩ := twist_extendHalf h (normalInner_direction_val p) ρ (t : ℝ)
  rw [hT]
  have hsc : ∀ a b : ℝ, scaleGL d n (a + b) = scaleGL d n a * scaleGL d n b := fun a b =>
    Units.ext (scaleCLM_add a b)
  have hD : radialAt h 1 p (diagExp (endLog (ρ.affine (coords h (coord p))) t)) *
      radialAt h 1 p (ρ.twist (t : ℝ)) =
      radialAt h 1 p (diagExp (Fin.cons 0 fun j => (t : ℝ) * Real.log (ρ.scale j.succ))) *
        radialAt h 1 p (diagExp (endLog (coords h (coord p)) t)) := by
    rw [← map_mul, ← map_mul, twist_eq_diagExp, ← diagExp_add, ← diagExp_add]
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    induction j using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, endLog, Fin.cons_zero, one_sub_affine_zero hρ,
        Real.log_mul (ρ.scale_pos 0).ne' (sub_pos.2 hw₀).ne']
      ring
    | succ j => simp [endLog]
  rw [hsc]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (radialGL h (normalInner_direction_val p) _) (scaleGL d n _),
    ← (hcomm _).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (radialAt h 1 p (diagExp (endLog (ρ.affine _) _))), hD, mul_assoc]
  rfl

end FieldTheoryResults.DefectTriple

end
