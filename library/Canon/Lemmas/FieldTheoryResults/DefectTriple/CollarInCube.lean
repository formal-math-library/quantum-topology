/-
The collar of the axis as an open part of the cube.
-/
import Canon.ChainFactorization.Collar
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.OpenConfigurations

/-!
# The collar inside a marked cube

Scaling the normal coordinates by `e⁻¹` takes the collar over one cube onto an open part of the
cube off the axis, the window.  So the embeddings of cubes in the collar are the embeddings of
plain cubes in a marked cube with values over the window, by composition with this embedding.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collarWindow`: the window.
* `FieldTheoryResults.DefectTriple.collarEmb`: the embedding of the collar in the cube.
* `FieldTheoryResults.DefectTriple.collarHomeomorph`: the identification of the spaces of embeddings.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension
open scoped unitInterval ContDiff

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (h : d ≤ n)

/-- The part of the cube onto which the scaled collar falls. -/
def collarWindow : Set (Fin n → ℝ) :=
  {x | x ∈ Cube n ∧ Collar.scaleCLM d n 1 x ∈ Collar.region h 1}

/-- The window is open. -/
theorem isOpen_collarWindow : IsOpen (collarWindow h) :=
  (RectMap.isOpen_cube n).inter
    ((Collar.isOpen_region h 1).preimage (Collar.scaleCLM d n 1).continuous)

/-- Scaling keeps a point off the axis. -/
theorem rest_scaleCLM (s : ℝ) (x : Fin n → ℝ) :
    rest d n (Collar.scaleCLM d n s x) = Real.exp s • rest d n x := by
  rw [Collar.scaleCLM_apply, map_add, map_smul, rest_rest, sub_smul, one_smul, add_sub_cancel]

/-- Scalings in opposite senses cancel. -/
theorem scaleCLM_neg_apply (s : ℝ) (x : Fin n → ℝ) :
    Collar.scaleCLM d n s (Collar.scaleCLM d n (-s) x) = x := by
  have h := Collar.scaleCLM_add (d := d) (n := n) s (-s)
  rw [add_neg_cancel, Collar.scaleCLM_zero] at h
  exact (DFunLike.congr_fun h x).symm

/-- The window avoids the axis. -/
theorem collarWindow_notMem_axis (x : Fin n → ℝ) (hx : x ∈ collarWindow h) : x ∉ axis d n :=
  fun ha => hx.2.1 (by rw [rest_scaleCLM, (mem_axis_iff _).1 ha, smul_zero])

variable {h}

/-- The scaled points of the collar lie in the cube. -/
theorem scaleCLM_mem_cube {x : Fin n → ℝ} (hx : x ∈ Collar.region h 1) :
    Collar.scaleCLM d n (-1) x ∈ Cube n := by
  obtain ⟨hx0, c, hc⟩ := hx
  intro i
  rw [Collar.scaleCLM_apply, Pi.add_apply, Pi.smul_apply, rest_apply, smul_eq_mul]
  split_ifs with hi
  · have h1 := hc (Fin.succ ⟨(i : ℕ), hi⟩)
    simp only [Collar.coords, Collar.shift, Pi.sub_apply, Fin.cons_succ, Pi.zero_apply,
      SliceExtension.restrict_apply, Fin.castLE_mk, Fin.eta, sub_zero] at h1
    simpa using h1
  · have h1 : |Collar.logRadius d x| < 1 := by
      have := hc 0
      simpa [Collar.coords, Collar.shift, Fin.val_eq_zero] using this
    have h2 : x i * x i ≤ Collar.radiusSq d x := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => rest d n x j * rest d n x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
      rw [rest_apply, if_neg hi]
    rw [← Collar.exp_two_logRadius hx0] at h2
    have h3 : x i * x i < Real.exp 1 ^ 2 :=
      h2.trans_lt (by
        rw [← Real.exp_nat_mul, Real.exp_lt_exp]
        push_cast
        linarith [(abs_lt.1 h1).2])
    have h4 : |x i| < Real.exp 1 := by
      rw [← abs_of_pos (Real.exp_pos 1), ← sq_lt_sq]
      rwa [sq]
    have h5 : x i + (Real.exp (-1) - 1) * x i = Real.exp (-1) * x i := by ring
    rw [h5, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact h4

/-- The scaled points of the collar lie in the window. -/
theorem scaleCLM_mem_window {x : Fin n → ℝ} (hx : x ∈ Collar.region h 1) :
    Collar.scaleCLM d n (-1) x ∈ collarWindow h :=
  ⟨scaleCLM_mem_cube hx, by rwa [scaleCLM_neg_apply]⟩

variable (h)

/-- The points of the collar in the cube. -/
def collarPoint : C((collar h 1).support, Fin 1 × Cube n) where
  toFun p := (0, ⟨Collar.scaleCLM d n (-1) (Collar.val h 1 p),
    scaleCLM_mem_cube (Collar.val_mem p)⟩)
  continuous_toFun := continuous_const.prodMk
    (((Collar.scaleCLM d n (-1)).continuous.comp Collar.continuous_val).subtype_mk _)

/-- The collar is embedded openly. -/
theorem isOpenEmbedding_collarPoint : IsOpenEmbedding (collarPoint h) := by
  let e₁ : (collar h 1).support ≃ₜ Collar.region h 1 :=
    { toFun := fun p => ⟨Collar.val h 1 p, Collar.val_mem p⟩
      invFun := fun x => ⟨(0, x.1), Collar.mem_support_collar.2 ⟨rfl, x.2⟩⟩
      left_inv := fun _ => Collar.ext_val rfl
      right_inv := fun _ => rfl
      continuous_toFun := Collar.continuous_val.subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let e₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := Collar.scaleCLM d n (-1)
      invFun := Collar.scaleCLM d n 1
      left_inv := fun x => scaleCLM_neg_apply 1 x
      right_inv := fun x => by simpa using scaleCLM_neg_apply (d := d) (-1) x
      continuous_toFun := (Collar.scaleCLM d n (-1)).continuous
      continuous_invFun := (Collar.scaleCLM d n 1).continuous }
  refine IsOpenEmbedding.of_comp (g := fun q : Fin 1 × Cube n => q.2.1) _ ?_ ?_
  · exact (RectMap.isOpen_cube n).isOpenEmbedding_subtypeVal.comp
      (Homeomorph.uniqueProd (Fin 1) (Cube n)).isOpenEmbedding
  · exact e₂.isOpenEmbedding.comp
      ((Collar.isOpen_region h 1).isOpenEmbedding_subtypeVal.comp e₁.isOpenEmbedding)

/-- The paths of the embedding of the collar. -/
def collarPointPath : C((collar h 1).support × I, GLn n) :=
  ⟨fun q => Collar.scaleGL d n (-(q.2 : ℝ)),
    Collar.continuous_scaleGL.comp (continuous_subtype_val.comp continuous_snd).neg⟩

/-- Scaling is a framed embedding of the collar in the cube. -/
theorem isEmb1_collarPoint :
    IsEmb1 (Sum.inr (collar h 1)) (Sum.inl 1) (collarPoint h) (collarPointPath h) := by
  refine ⟨isOpenEmbedding_collarPoint h, fun p => ?_, fun r U f g hU hf hg => ?_⟩
  · simp [collarPointPath, Collar.scaleGL_zero]
  have hx : ∀ y : U, Collar.val h 1 (g y) = (f y).2 := fun y => congrArg Prod.snd (hg y)
  refine ⟨1, fun y => ((fun _ => 0), Collar.scaleCLM d n (-1) (f y).2),
    contDiffOn_const.prodMk ((Collar.scaleCLM d n (-1)).contDiff.comp_contDiffOn hf.snd),
    fun y => ⟨?_, fun v w hw => ?_⟩⟩
  · change toInf 1 n ((fun _ => (((0 : Fin 1) : ℕ) : ℝ)),
      Collar.scaleCLM d n (-1) (Collar.val h 1 (g y))) = _
    rw [hx]
    simp
  have hw2 : w = (fderiv ℝ f y v).2 := (Collar.mem_graph_collar.1 hw).1.2.2
  refine ⟨collarPoint h (g y), Collar.scaleCLM d n (-1) w, ?_⟩
  have hd : HasFDerivAt (fun y => ((fun _ : Fin 1 => (0 : ℝ)),
      Collar.scaleCLM d n (-1) (f y).2))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod ((Collar.scaleCLM d n (-1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y.1 :=
    (hasFDerivAt_const _ y.1).prodMk ((Collar.scaleCLM d n (-1)).hasFDerivAt.comp y.1
      ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd)
  rw [hd.fderiv, hw2]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change Collar.scaleCLM d n (-((1 : I) : ℝ)) _ = _
  rw [Set.Icc.coe_one]

/-- The collar embedded in the cube. -/
def collarEmb : Emb1 (Sum.inr (collar h 1) : Piece n) (Sum.inl 1) :=
  ⟨(collarPoint h, collarPointPath h), isEmb1_collarPoint h⟩

/-- The embedded collar lies in the window. -/
theorem collarEmb_mem (p : (collar h 1).support) :
    ((collarEmb h).map p).2.1 ∈ collarWindow h :=
  scaleCLM_mem_window (Collar.val_mem p)

variable {h} {k : ℕ} (e : Emb1 (Sum.inl k : Piece n) (Sum.inl 1))
  (he : ∀ p, (e.map p).2.1 ∈ collarWindow h)

/-- The points of the collar over an embedding in the window. -/
def collarLiftPoint : C(Fin k × Cube n, (collar h 1).support) where
  toFun p := ⟨(0, Collar.scaleCLM d n 1 (e.map p).2.1),
    Collar.mem_support_collar.2 ⟨rfl, (he p).2⟩⟩
  continuous_toFun := (continuous_const.prodMk ((Collar.scaleCLM d n 1).continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp e.map.continuous)))).subtype_mk _

/-- The paths over an embedding in the window. -/
def liftPath : C((Fin k × Cube n) × I, GLn n) :=
  ⟨fun q => Collar.scaleGL d n (q.2 : ℝ) * e.path q,
    (Collar.continuous_scaleGL.comp (continuous_subtype_val.comp continuous_snd)).mul
      e.path.continuous⟩

/-- An embedding in the window comes from the collar. -/
theorem collarPoint_liftPoint (p : Fin k × Cube n) :
    collarPoint h (collarLiftPoint e he p) = e.map p :=
  Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by
    change Collar.scaleCLM d n (-1) (Collar.scaleCLM d n 1 (e.map p).2.1) = _
    simpa using scaleCLM_neg_apply (d := d) (-1) (e.map p).2.1))

/-- The lift is a framed embedding. -/
theorem isEmb1_lift : IsEmb1 (Sum.inl k) (Sum.inr (collar h 1)) (collarLiftPoint e he)
    (liftPath (d := d) e) := by
  refine isEmb1_inl_iff.2 ⟨IsOpenEmbedding.of_comp _ (isOpenEmbedding_collarPoint h)
    (by rw [show collarPoint h ∘ collarLiftPoint e he = e.map from
      funext (collarPoint_liftPoint e he)]; exact e.isOpenEmbedding_map), fun p => ?_, fun c => ?_⟩
  · change Collar.scaleGL d n ((0 : I) : ℝ) * e.path (p, 0) = 1
    rw [Emb1.path_zero, Set.Icc.coe_zero, Collar.scaleGL_zero, one_mul]
  obtain ⟨r, f, hf, hF⟩ := (isEmb1_inl_iff.1 e.2).2.2 c
  refine ⟨0, fun y => (0, Collar.scaleCLM d n 1 (f y).2),
    contDiffOn_const.prodMk ((Collar.scaleCLM d n 1).contDiff.comp_contDiffOn hf.snd),
    fun y => ?_⟩
  have hy : (e.map (c, y)).2.1 = (f y).2 := congrArg Prod.snd (hF y).1
  have hp : Piece.incl (Sum.inr (collar h 1)) (collarLiftPoint e he (c, y)) =
      toInf 0 n ((0 : Fin 0 → ℝ), Collar.scaleCLM d n 1 (f y).2) := by
    rw [toInf_zero]
    change ((0 : ℕ → ℝ), Collar.scaleCLM d n 1 (e.map (c, y)).2.1) = _
    rw [hy]
  refine ⟨hp, fun v => Collar.mem_graph_collar.2 ⟨⟨?_, ?_, ?_⟩,
    (Collar.mem_support_collar.1 (collarLiftPoint e he (c, y)).2).2⟩⟩
  · exact (Collar.mem_support_collar.1 (collarLiftPoint e he (c, y)).2).1
  · rw [toInf_zero]
  · have hd : HasFDerivAt (fun y => ((0 : Fin 0 → ℝ), Collar.scaleCLM d n 1 (f y).2))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod ((Collar.scaleCLM d n 1).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y.1 :=
      (hasFDerivAt_const _ y.1).prodMk ((Collar.scaleCLM d n 1).hasFDerivAt.comp y.1
        ((hf.contDiffAt ((RectMap.isOpen_cube n).mem_nhds y.2)).differentiableAt
          (by simp)).hasFDerivAt.snd)
    obtain ⟨q, v', hq⟩ := (hF y).2 v
    have hw : ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
        (fderiv ℝ f y v).2 :=
      (congrArg (fun z => z.2.2) hq).trans (congrArg (fun z => z.2.1.2) hq).symm
    rw [hd.fderiv, toInf_zero]
    change Collar.scaleCLM d n ((1 : I) : ℝ)
      (((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) = _
    rw [hw, Set.Icc.coe_one]
    rfl

/-- An embedding in the window as an embedding in the collar. -/
def collarLift : Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)) :=
  ⟨(collarLiftPoint e he, liftPath (d := d) e), isEmb1_lift e he⟩

/-- Scalings in opposite senses cancel as invertible maps. -/
theorem scaleGL_neg_mul (s : ℝ) : Collar.scaleGL d n (-s) * Collar.scaleGL d n s = 1 :=
  Units.ext ((Collar.scaleCLM_add (-s) s).symm.trans
    (by rw [neg_add_cancel, Collar.scaleCLM_zero]; rfl))

/-- The lift followed by the embedding of the collar is the embedding. -/
theorem collarEmb_comp_lift : (collarEmb h).comp (collarLift e he) = e :=
  Emb1.ext (ContinuousMap.ext (collarPoint_liftPoint e he)) (ContinuousMap.ext fun q => by
    obtain ⟨p, t⟩ := q
    rw [Emb1.comp_path_apply]
    change Collar.scaleGL d n (-(t : ℝ)) * (Collar.scaleGL d n (t : ℝ) * e.path (p, t)) = _
    rw [← mul_assoc, scaleGL_neg_mul, one_mul])

variable (d n k) in
/-- A union of plain cubes and one marked cube. -/
abbrev plainUnion : MarkedCubes d n := ⟨k, fun _ => false⟩

variable (d n) in
/-- One marked cube. -/
abbrev markedOne : MarkedCubes d n := ⟨1, fun _ => true⟩

variable (h k) in
/-- The window is open off the axis, for plain cubes. -/
theorem isPlainOpen_collarWindow : IsPlainOpen (plainUnion d n k) (collarWindow h) :=
  ⟨fun _ => rfl, isOpen_collarWindow h, collarWindow_notMem_axis h⟩

variable (h k) in
/-- **Cubes in the collar are plain cubes in a marked cube over the window.** -/
def collarHomeomorph : Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)) ≃ₜ
    EmbeddingsIn (plainUnion d n k) (markedOne d n) (collarWindow h) where
  toFun g := ⟨⟨(collarEmb h).comp g,
      (isPlainOpen_collarWindow h k).isMarkedEmbedding fun p => collarEmb_mem h (g.map p)⟩,
    fun p => collarEmb_mem h (g.map p)⟩
  invFun e := collarLift e.1.1 e.2
  left_inv g := Emb1.ext
    (ContinuousMap.ext fun p => (collarEmb h).injective_map
      (collarPoint_liftPoint ((collarEmb h).comp g) (fun p => collarEmb_mem h (g.map p)) p))
    (ContinuousMap.ext fun q => by
      obtain ⟨p, t⟩ := q
      change Collar.scaleGL d n (t : ℝ) * ((collarEmb h).comp g).path (p, t) = _
      rw [Emb1.comp_path_apply]
      change Collar.scaleGL d n (t : ℝ) * (Collar.scaleGL d n (-(t : ℝ)) * g.path (p, t)) = _
      rw [← mul_assoc, ← inv_eq_of_mul_eq_one_left (scaleGL_neg_mul (d := d) (n := n) (t : ℝ)),
        mul_inv_cancel, one_mul])
  right_inv e := Subtype.ext (Subtype.ext (collarEmb_comp_lift e.1.1 e.2))
  continuous_toFun := (((Emb1.continuous_comp _ _ _).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hv : Continuous fun e : EmbeddingsIn (plainUnion d n k) (markedOne d n) (collarWindow h) =>
        e.1.1 := continuous_subtype_val.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_const.prodMk
        ((Collar.scaleCLM d n 1).continuous.comp ?_)).subtype_mk _)
      exact continuous_subtype_val.comp (continuous_snd.comp
        (continuous_eval.comp ((((Emb1.continuous_map _ _).comp hv).comp continuous_fst).prodMk
          continuous_snd)))
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ((Collar.continuous_scaleGL.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul ?_)
      exact continuous_eval.comp ((((Emb1.continuous_path _ _).comp hv).comp
        continuous_fst).prodMk continuous_snd)

end FieldTheoryResults.DefectTriple

end
