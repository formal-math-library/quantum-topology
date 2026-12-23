import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Framed embeddings between standard pieces

Framed embeddings of `ℝ^n` in itself and in the cube, and the open cube as a framed manifold.

## Main definitions and results

* `FactorizationHomology.Emb1.path_zero`, `Emb1.det_path_one_pos`,
  `Emb1.path_one_apply_of_hasFDerivAt`: the homotopy of a framed embedding starts at the
  identity and ends at the differential, which preserves the orientation of the framing.
* `FactorizationHomology.Emb1.translate`: the translations of `ℝ^n`.
* `FactorizationHomology.Emb1.squash`: the diffeomorphism `x ↦ (xᵢ / √(1 + xᵢ²))ᵢ` of `ℝ^n`
  onto the cube.
* `FactorizationHomology.FramedManifold.cube`, `Emb1.cubeToManifold`, `Emb1.manifoldToCube`:
  the open cube as a framed manifold, isomorphic to the piece of one cube.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace Emb1

/-- The homotopy of a framed embedding starts at the identity. -/
theorem path_zero {P Q : Piece n} (e : Emb1 P Q) (p : P.pts) : e.path (p, 0) = 1 := e.2.2.1 p

/-- The end of the homotopy of a framed embedding has positive determinant. -/
theorem det_path_one_pos {P Q : Piece n} (e : Emb1 P Q) (p : P.pts) :
    0 < ((e.path (p, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det :=
  det_pos_of_path (u := fun t => e.path (p, t))
    (e.path.continuous.comp (continuous_const.prodMk continuous_id)) (e.path_zero p) 1

/-- For cubes in cubes the homotopy of a framed embedding ends at the differential. -/
theorem path_one_apply_of_hasFDerivAt {k l : ℕ} (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (c : Fin k) {g : (Fin n → ℝ) → Fin n → ℝ} {g' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (y : Cube n)
    (hg : HasFDerivAt g g' y.1) (h : ∀ x : Cube n, (e.map (c, x)).2.1 = g x.1)
    (v : Fin n → ℝ) :
    ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = g' v := by
  obtain ⟨r, f, hf, hF⟩ := (isEmb1_inl_iff.1 e.2).2.2 c
  obtain ⟨p, v', he⟩ := (hF y).2 v
  have hw : ((e.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = v' :=
    congrArg (fun z => z.2.2) he
  have hu : (fderiv ℝ f y.1 v).2 = v' := congrArg (fun z => z.2.1.2) he
  rw [hw, ← hu]
  exact snd_fderiv_eq hf y hg
    (fun x hx => (congrArg Prod.snd (hF ⟨x, hx⟩).1).symm.trans (h ⟨x, hx⟩)) v

/-- A rectilinear embedding with its path is determined by its map. -/
theorem eq_of_isRect_of_map_eq {k l : ℕ} {e e' : Emb1 (Sum.inl k : Piece n) (Sum.inl l)}
    (h : e.IsRect) (h' : e'.IsRect) (hm : e.map = e'.map) : e = e' := by
  refine Emb1.ext hm (ContinuousMap.ext fun p => ?_)
  obtain ⟨⟨c, y⟩, t⟩ := p
  obtain ⟨c', ρ, hρ⟩ := h.1.exists_rectMap c
  rw [h.2 c c' ρ hρ y t, h'.2 c c' ρ (hm ▸ hρ) y t]

theorem isRect_ofRect (ρ : RectMap n) : (ofRect ρ).IsRect :=
  isRectPair_iff.2 ⟨(ofRect ρ).injective_map, fun c => ⟨c, ρ, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

end Emb1

/-- The translation of `ℝ^n` by `c`, as a map of the points of the framed manifold `ℝ^n`. -/
def translateHomeomorph (c : Fin n → ℝ) :
    (FramedManifold.lin (1 : GLn n)).support ≃ₜ (FramedManifold.lin (1 : GLn n)).support :=
  ((FrGraph.linHomeomorph ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm.trans
    (Homeomorph.addRight c)).trans (FrGraph.linHomeomorph _)

theorem isEmb1_translate (c : Fin n → ℝ) :
    IsEmb1 (Sum.inr (FramedManifold.lin (1 : GLn n))) (Sum.inr (FramedManifold.lin 1))
      (translateHomeomorph c :
        C((FramedManifold.lin (1 : GLn n)).support, (FramedManifold.lin (1 : GLn n)).support))
      1 := by
  refine ⟨Homeomorph.isOpenEmbedding _, fun _ => rfl, fun r U f g hU hf hg => ?_⟩
  have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((0 : Fin 0 → ℝ), (f y).2 + c))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y))) y := fun y hy =>
    (hasFDerivAt_const _ y).prodMk
      (((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.snd.add_const c)
  refine ⟨0, fun y => (0, (f y).2 + c), contDiffOn_const.prodMk (hf.snd.add contDiffOn_const),
    fun y => ⟨?_, fun v w hw => ?_⟩⟩
  · refine Prod.ext (toInf_zero ((0 : Fin 0 → ℝ), (f y).2 + c) ▸ rfl) ?_
    change ((g y : Inf n)).2 + c = (f y).2 + c
    exact congrArg (· + c) (congrArg Prod.snd (hg y) :)
  · rw [(hd y y.2).fderiv]
    exact ⟨rfl, toInf_zero _ ▸ rfl, hw.2.2⟩

/-- The translation of `ℝ^n` by `c` as a framed embedding of `ℝ^n` in itself. -/
def Emb1.translate (c : Fin n → ℝ) :
    Emb1 (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n) (Sum.inr (FramedManifold.lin 1)) :=
  ⟨((translateHomeomorph c :
      C((FramedManifold.lin (1 : GLn n)).support, (FramedManifold.lin (1 : GLn n)).support)), 1),
    isEmb1_translate c⟩

theorem Emb1.translate_map_coe (c : Fin n → ℝ) (p : (FramedManifold.lin (1 : GLn n)).support) :
    ((Emb1.translate c).map p).1.2 = p.1.2 + c := rfl

/-! ### The diffeomorphism of `ℝ^n` onto the cube -/

/-- The number `√(1 + t²)⁻¹`. -/
def invSqrt (t : ℝ) : ℝ := (√(1 + t ^ 2))⁻¹

theorem invSqrt_pos (t : ℝ) : 0 < invSqrt t := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem invSqrt_le_one (t : ℝ) : invSqrt t ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t]))

theorem abs_mul_invSqrt_lt (t : ℝ) : |t * invSqrt t| < 1 := by
  rw [abs_mul, abs_of_pos (invSqrt_pos t), invSqrt, mul_inv_lt_iff₀
    (Real.sqrt_pos.2 (by positivity)), one_mul, Real.lt_sqrt (abs_nonneg t), sq_abs]
  linarith

theorem hasDerivAt_mul_invSqrt (t : ℝ) :
    HasDerivAt (fun t => t * invSqrt t) (invSqrt t ^ 3) t := by
  have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hs : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hadd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  refine ((hasDerivAt_id t).mul ((hadd.sqrt h0.ne').inv hs)).congr_deriv ?_
  simp only [id_eq, invSqrt, Pi.inv_apply]
  field_simp
  rw [Real.sq_sqrt h0.le]
  ring

theorem contDiff_mul_invSqrt : ContDiff ℝ ∞ fun t => t * invSqrt t :=
  contDiff_id.mul (((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun t => (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne').inv
      fun t => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + t ^ 2 by positivity)).ne')

/-- The diffeomorphism `x ↦ (xᵢ / √(1 + xᵢ²))ᵢ` of `ℝ^n` onto the cube. -/
def squashHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ Cube n where
  toFun x := ⟨fun i => x i * invSqrt (x i), fun i => abs_mul_invSqrt_lt _⟩
  invFun y i := y.1 i / √(1 - y.1 i ^ 2)
  left_inv x := funext fun i => by
    have h0 : (0 : ℝ) < 1 + x i ^ 2 := by positivity
    have h1 : 1 - (x i * invSqrt (x i)) ^ 2 = invSqrt (x i) ^ 2 := by
      rw [mul_pow, invSqrt, inv_pow, Real.sq_sqrt h0.le]
      field_simp
      ring
    change x i * invSqrt (x i) / √(1 - (x i * invSqrt (x i)) ^ 2) = x i
    rw [h1, Real.sqrt_sq (invSqrt_pos _).le]
    exact mul_div_cancel_right₀ _ (invSqrt_pos _).ne'
  right_inv y := Subtype.ext (funext fun i => by
    have h2 : 0 < 1 - y.1 i ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (y.2 i))
    change y.1 i / √(1 - y.1 i ^ 2) * invSqrt (y.1 i / √(1 - y.1 i ^ 2)) = y.1 i
    have h3 : 1 + (y.1 i / √(1 - y.1 i ^ 2)) ^ 2 = (√(1 - y.1 i ^ 2))⁻¹ ^ 2 := by
      rw [div_pow, inv_pow, Real.sq_sqrt h2.le]
      field_simp
      ring
    rw [invSqrt, h3, Real.sqrt_sq (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_inv,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 h2).ne'])
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => contDiff_mul_invSqrt.continuous.comp (continuous_apply i)) _
  continuous_invFun := continuous_pi fun i => by
    have hy : Continuous fun y : Cube n => y.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact hy.div (Real.continuous_sqrt.comp (continuous_const.sub (hy.pow 2)))
      fun y => (Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (y.2 i)))).ne'

/-- The rescaling by the differential of the squashing map at `x`. -/
def squashScale (x : Fin n → ℝ) : RectMap n :=
  ⟨(fun i => invSqrt (x i) ^ 3, 0), fun i => ⟨pow_pos (invSqrt_pos _) 3, by
    simpa using pow_le_one₀ (invSqrt_pos (x i)).le (invSqrt_le_one (x i))⟩⟩

theorem continuous_squashScale : Continuous (squashScale : (Fin n → ℝ) → RectMap n) :=
  Continuous.subtype_mk ((continuous_pi fun i =>
    ((((contDiff_const.add (contDiff_id.pow 2)).sqrt
      fun t => (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne').inv
        fun t => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + t ^ 2 by positivity)).ne').continuous
          (n := (∞ : WithTop ℕ∞)) |>.comp (continuous_apply i)).pow 3).prodMk continuous_const) _

/-- The squashing map as a map of the points. -/
def squashMap (n : ℕ) :
    C(Piece.pts (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n), Fin 1 × Cube n) :=
  ⟨fun p => (0, squashHomeomorph n p.1.2),
    continuous_const.prodMk ((squashHomeomorph n).continuous.comp
      (continuous_snd.comp continuous_subtype_val))⟩

/-- The path of diagonal matrices from the identity to the differential of the squashing
map. -/
def squashPath (n : ℕ) :
    C(Piece.pts (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n) × I, GLn n) :=
  ⟨fun p => (squashScale p.1.1.2).twist p.2, RectMap.continuous_twist.comp
    ((continuous_squashScale.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩

theorem isEmb1_squash (n : ℕ) :
    IsEmb1 (Sum.inr (FramedManifold.lin (1 : GLn n))) (Sum.inl 1) (squashMap n) (squashPath n) := by
  refine ⟨?_, fun p => RectMap.twist_zero _, fun r U f g hU hf hg => ?_⟩
  · exact ((FrGraph.linHomeomorph _).symm.trans
      ((squashHomeomorph n).trans (Homeomorph.uniqueProd (Fin 1) _).symm)).isOpenEmbedding
  let s : (Fin n → ℝ) → Fin n → ℝ := fun x i => x i * invSqrt (x i)
  have hs : ∀ x, HasFDerivAt s (RectMap.diagCLM fun i => invSqrt (x i) ^ 3) x := fun x => by
    refine hasFDerivAt_pi'.2 fun i => ?_
    have hi : HasFDerivAt (fun y : Fin n → ℝ => y i)
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply i x
    refine ((hasDerivAt_mul_invSqrt (x i)).comp_hasFDerivAt x hi).congr_fderiv ?_
    ext v
    simp
  have hs' : ContDiff ℝ ∞ s :=
    contDiff_pi.2 fun i => contDiff_mul_invSqrt.comp (contDiff_apply ℝ ℝ i)
  have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((fun _ : Fin 1 => (0 : ℝ)), s (f y).2))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod
        ((RectMap.diagCLM fun i => invSqrt ((f y).2 i) ^ 3).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y := fun y hy =>
    (hasFDerivAt_const _ y).prodMk ((hs _).comp y
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.snd)
  refine ⟨1, fun y => (fun _ => 0, s (f y).2),
    contDiffOn_const.prodMk (hs'.comp_contDiffOn hf.snd), fun y => ?_⟩
  have hx : ((g y : Inf n)).2 = (f y).2 := (congrArg Prod.snd (hg y) :)
  have hval : Piece.incl (Sum.inl 1) (squashMap n (g y)) =
      toInf 1 n ((fun _ => 0), s (f y).2) := by
    change toInf 1 n ((fun _ => (((0 : Fin 1) : ℕ) : ℝ)), s (g y : Inf n).2) = _
    rw [hx]
    simp
  refine ⟨hval, fun v w hw => ?_⟩
  have hw2 : w = (fderiv ℝ f y v).2 := hw.2.2
  refine ⟨squashMap n (g y),
    RectMap.diagCLM (fun i => invSqrt ((f y).2 i) ^ 3) (fderiv ℝ f y v).2, ?_⟩
  rw [(hd y y.2).fderiv, hw2]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change (((squashScale (g y : Inf n).2).twist ((1 : I) : ℝ) : GLn n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) _ i = _
  rw [hx]
  exact RectMap.twist_apply_one _ _ i

/-- The diffeomorphism `x ↦ (xᵢ / √(1 + xᵢ²))ᵢ` as a framed embedding of `ℝ^n` in the cube,
with the path of diagonal matrices to its differential. -/
def Emb1.squash (n : ℕ) :
    Emb1 (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n) (Sum.inl 1) :=
  ⟨(squashMap n, squashPath n), isEmb1_squash n⟩

theorem Emb1.squash_map_apply (n : ℕ) (p : (FramedManifold.lin (1 : GLn n)).support) (i : Fin n) :
    ((Emb1.squash n).map p).2.1 i = p.1.2 i * invSqrt (p.1.2 i) := rfl

/-! ### The cube as a framed manifold -/

/-- The open cube in `ℝ^n`, at the origin of `ℝ^∞`, as a framed manifold. -/
def FramedManifold.cube (n : ℕ) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | y.2 ∈ Cube n}
    ((RectMap.isOpen_cube n).preimage continuous_snd)

/-- The points of the cube as those of the framed manifold. -/
def cubeHomeomorph (n : ℕ) : Fin 1 × Cube n ≃ₜ (FramedManifold.cube n).support where
  toFun p := ⟨(0, p.2.1), 0, 0, ⟨rfl, rfl, (map_zero _).symm⟩, p.2.2⟩
  invFun y := (0, ⟨y.1.2, by obtain ⟨_, _, -, h⟩ := y.2; exact h⟩)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv y := Subtype.ext (Prod.ext (by obtain ⟨_, _, h, -⟩ := y.2; exact h.1.symm) rfl)
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)) _
  continuous_invFun :=
    continuous_const.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem incl_cubeHomeomorph (p : Fin 1 × Cube n) :
    Piece.incl (Sum.inl 1) p = (cubeHomeomorph n p : Inf n) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change HigherBord.extendZero 1 (fun _ => ((p.1 : ℕ) : ℝ)) i = (0 : ℕ → ℝ) i
  simp [HigherBord.extendZero, Fin.val_eq_zero]

theorem mem_graph_cube_iff (p : Fin 1 × Cube n) (u : Inf n) (w : Fin n → ℝ) :
    ((cubeHomeomorph n p : Inf n), u, w) ∈ (FramedManifold.cube n).graph ↔
      (Piece.incl (Sum.inl 1) p, u, w) ∈ Piece.graph (Sum.inl 1 : Piece n) := by
  constructor
  · rintro ⟨⟨-, hu, hw⟩, -⟩
    refine ⟨p, w, Prod.ext rfl (Prod.ext ?_ rfl)⟩
    refine Prod.ext (hu.trans (funext fun i => ?_)) hw.symm
    simp [toInf, HigherBord.extendZero]
  · rintro ⟨q, v, h⟩
    have hu : u = toInf 1 n (0, v) := congrArg (fun z => z.2.1) h
    have hw : w = v := congrArg (fun z => z.2.2) h
    refine ⟨⟨rfl, ?_, ?_⟩, p.2.2⟩
    · rw [hu]
      funext i
      simp [toInf, HigherBord.extendZero]
    · rw [hu, hw]
      rfl

/-- The piece of one cube embedded onto the cube as a framed manifold. -/
def Emb1.cubeToManifold (n : ℕ) :
    Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.cube n)) :=
  ⟨((cubeHomeomorph n : C(Fin 1 × Cube n, (FramedManifold.cube n).support)), 1),
    (cubeHomeomorph n).isOpenEmbedding, fun _ => rfl, fun r _ f g _ hf hg =>
      ⟨r, f, hf, fun y => ⟨(incl_cubeHomeomorph (g y)).symm.trans (hg y), fun _ _ hw =>
        (mem_graph_cube_iff (g y) _ _).2 hw⟩⟩⟩

/-- The cube as a framed manifold embedded onto the piece of one cube. -/
def Emb1.manifoldToCube (n : ℕ) :
    Emb1 (Sum.inr (FramedManifold.cube n) : Piece n) (Sum.inl 1) :=
  ⟨(((cubeHomeomorph n).symm : C((FramedManifold.cube n).support, Fin 1 × Cube n)), 1),
    (cubeHomeomorph n).symm.isOpenEmbedding, fun _ => rfl, fun r _ f g _ hf hg =>
      ⟨r, f, hf, fun y => by
        have h : ((cubeHomeomorph n ((cubeHomeomorph n).symm (g y))) : Inf n) = (g y : Inf n) :=
          congrArg Subtype.val ((cubeHomeomorph n).apply_symm_apply (g y))
        refine ⟨(incl_cubeHomeomorph _).trans (h.trans (hg y)), fun v w hw => ?_⟩
        refine (mem_graph_cube_iff _ _ _).1 ?_
        change ((cubeHomeomorph n ((cubeHomeomorph n).symm (g y)) : Inf n), _, _) ∈ _
        rw [h]
        exact hw⟩⟩

theorem Emb1.manifoldToCube_comp_cubeToManifold (n : ℕ) :
    (Emb1.manifoldToCube n).comp (Emb1.cubeToManifold n) = Emb1.id _ :=
  Emb1.ext (ContinuousMap.ext (cubeHomeomorph n).symm_apply_apply)
    (ContinuousMap.ext fun _ => one_mul _)

theorem Emb1.cubeToManifold_comp_manifoldToCube (n : ℕ) :
    (Emb1.cubeToManifold n).comp (Emb1.manifoldToCube n) = Emb1.id _ :=
  Emb1.ext (ContinuousMap.ext (cubeHomeomorph n).apply_symm_apply)
    (ContinuousMap.ext fun _ => one_mul _)

end FactorizationHomology
