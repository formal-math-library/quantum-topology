import Canon.ChainFactorization.Collar
import Canon.Lemmas.ChainFactorization.CollarEmbedding

/-!
# Tests for collars of `ℝ^d` in `ℝ^n`

* Around the line in the plane one collar is the open set of the points `(a, b)` with `|a| < 1`
  and `|log |b|| < 1`, on both sides of the line; the second one is nearer to the line; around
  `ℝ^n` itself there is none.  The framing is the one of `ℝ^n`.
* The embedding of the cube into its upper half moves a collar towards the line, the move along
  the line being that of the cube, and keeps each side; scaling of the cube gives at a point at
  unit distance in `ℝ^3` a homotopy that fixes the vector normal to the line and to the point.
-/

noncomputable section

namespace ChainFactorization.CollarSanity

open FactorizationHomology
open scoped unitInterval

theorem logRadius_line (x : Fin 2 → ℝ) : Collar.logRadius 1 x = Real.log |x 1| := by
  have h : Collar.radiusSq 1 x = x 1 ^ 2 := by
    simp [Collar.radiusSq, Collar.normalInner, Fin.sum_univ_two, SliceExtension.rest_apply, sq]
  rw [Collar.logRadius, h, Real.log_pow, Real.log_abs]
  push_cast
  ring

theorem rest_line_ne_zero_iff (x : Fin 2 → ℝ) : SliceExtension.rest 1 2 x ≠ 0 ↔ x 1 ≠ 0 := by
  simp [Function.ne_iff, Fin.exists_fin_two, SliceExtension.rest_apply]

/-- The collar around the line in the plane over the cube with the number zero. -/
theorem mem_collar_one (x : Fin 2 → ℝ) :
    (((0 : ℕ → ℝ), x) : Inf 2) ∈ (collar (d := 1) one_le_two 1).support ↔
      x 1 ≠ 0 ∧ |Real.log (|x 1|)| < 1 ∧ |x 0| < 1 := by
  refine Collar.mem_support_collar.trans ⟨?_, ?_⟩
  · rintro ⟨-, h₁, c, hc⟩
    obtain rfl := Fin.fin_one_eq_zero c
    have h₀ := hc 0
    have h₂ := hc (Fin.succ 0)
    simp [Collar.coords, Collar.shift, logRadius_line, SliceExtension.restrict_apply] at h₀ h₂
    exact ⟨(rest_line_ne_zero_iff x).1 h₁, by simpa using h₀, h₂⟩
  · rintro ⟨h₁, h₀, h₂⟩
    refine ⟨rfl, (rest_line_ne_zero_iff x).2 h₁, 0, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simpa [Collar.coords, Collar.shift, logRadius_line] using h₀
    | succ j =>
      obtain rfl := Fin.fin_one_eq_zero j
      simpa [Collar.coords, Collar.shift, SliceExtension.restrict_apply] using h₂

/-- Both sides of the line belong to the collar. -/
theorem both_sides :
    (((0 : ℕ → ℝ), ![0, 1]) : Inf 2) ∈ (collar (d := 1) one_le_two 1).support ∧
      (((0 : ℕ → ℝ), ![0, -1]) : Inf 2) ∈ (collar (d := 1) one_le_two 1).support ∧
      (((0 : ℕ → ℝ), ![0, 0]) : Inf 2) ∉ (collar (d := 1) one_le_two 1).support := by
  refine ⟨(mem_collar_one _).2 ?_, (mem_collar_one _).2 ?_, fun h => ?_⟩
  · simp
  · simp
  · simpa using ((mem_collar_one _).1 h).1

/-- The second cube is nearer to the line, and none is far away. -/
theorem second_collar :
    (((0 : ℕ → ℝ), ![0, Real.exp (-4)]) : Inf 2) ∈ (collar (d := 1) one_le_two 2).support ∧
      (((0 : ℕ → ℝ), ![0, Real.exp (-4)]) : Inf 2) ∉ (collar (d := 1) one_le_two 1).support ∧
      (((0 : ℕ → ℝ), ![0, Real.exp 4]) : Inf 2) ∉ (collar (d := 1) one_le_two 2).support := by
  refine ⟨Collar.mem_support_collar.2 ⟨rfl, (rest_line_ne_zero_iff _).2 (by simp), 1,
    fun i => ?_⟩, fun h => ?_, fun h => ?_⟩
  · induction i using Fin.cases with
    | zero => simp [Collar.coords, Collar.shift, logRadius_line]
    | succ j =>
      obtain rfl := Fin.fin_one_eq_zero j
      simp [Collar.coords, Collar.shift, SliceExtension.restrict_apply]
  · have h₁ := ((mem_collar_one _).1 h).2.1
    norm_num at h₁
  · obtain ⟨-, -, c, hc⟩ := Collar.mem_support_collar.1 h
    have h₁ := abs_lt.1 (hc 0)
    simp [Collar.coords, Collar.shift, logRadius_line] at h₁
    linarith [(Nat.cast_nonneg (c : ℕ) : (0 : ℝ) ≤ _)]

/-- Around `ℝ^n` itself the sphere and the collar are empty. -/
theorem collar_self (n k : ℕ) (y : Inf n) : y ∉ (collar (le_refl n) k).support := fun h =>
  (Collar.mem_support_collar.1 h).2.1 (funext fun i => by simp [SliceExtension.rest_apply])

/-- The collar over `k` cubes is the product of the cubes with the unit sphere of the normal
space: over each point of the cubes and each unit normal vector lies exactly one point. -/
theorem collar_product {d n : ℕ} (h : d ≤ n) (k : ℕ) (a : Fin k × Cube (d + 1)) (θ : Fin n → ℝ)
    (hθ : SliceExtension.rest d n θ = θ) (hθ' : Collar.normalInner d θ θ = 1) :
    ∃! p : (collar h k).support,
      Collar.cubePoint h k p = a ∧ Collar.direction d (Collar.val h k p) = θ := by
  have hθ₀ : SliceExtension.rest d n θ ≠ 0 := fun h0 => by
    simp [Collar.normalInner, h0] at hθ'
  have hdir : Collar.direction d θ = θ := by
    rw [Collar.direction, Collar.logRadius, Collar.radiusSq, hθ', Real.log_one, zero_div, neg_zero,
      Real.exp_zero, one_smul, hθ]
  let w : Fin (d + 1) → ℝ := Collar.shift d (a.1 : ℕ) + (a.2 : Fin (d + 1) → ℝ)
  have hp : (((0 : ℕ → ℝ), Collar.place w θ) : Inf n) ∈ (collar h k).support :=
    Collar.mem_support_collar.2 ⟨rfl, Collar.rest_place_ne_zero _ hθ₀, a.1, by
      rw [Collar.coords_place h _ hθ₀, add_sub_cancel_left]; exact a.2.2⟩
  refine ⟨⟨_, hp⟩, ⟨Collar.cubePoint_eq (Collar.coords_place h _ hθ₀), ?_⟩, fun q hq => ?_⟩
  · exact (Collar.direction_place w hθ₀).trans hdir
  · obtain ⟨hq₁, hq₂⟩ := hq
    refine Collar.ext_val ?_
    change Collar.val h k q = Collar.place w θ
    have hw : w = Collar.coords h (Collar.val h k q) := by
      rw [← Collar.shift_add_cubePoint q, hq₁]
    rw [hw, ← hq₂]
    have hr : Collar.logRadius d (Collar.direction d (Collar.val h k q)) = 0 := by
      rw [Collar.logRadius, Collar.radiusSq, Collar.normalInner_direction (Collar.rest_val_ne_zero q),
        Real.log_one, zero_div]
    conv_lhs => rw [← Collar.place_coords h (Collar.val h k q)]
    rw [Collar.place, Collar.place, Collar.rest_direction, hr, Collar.direction, smul_smul,
      ← Real.exp_add]
    congr 2
    ring_nf

/-- No cubes give no collar. -/
theorem collar_zero {d n : ℕ} (h : d ≤ n) (y : Inf n) : y ∉ (collar h 0).support := fun hy =>
  (Collar.mem_support_collar.1 hy).2.2.choose.elim0

/-- The framing is the one of `ℝ^n`. -/
theorem collar_framing {d n : ℕ} (h : d ≤ n) (k : ℕ) (y : Inf n)
    (hy : y ∈ (collar h k).support) (u : Inf n) (w : Fin n → ℝ) :
    (y, u, w) ∈ (collar h k).graph ↔ u = ((0 : ℕ → ℝ), w) :=
  ⟨fun h₁ => Prod.ext (Collar.mem_graph_collar.1 h₁).1.2.1
      (Collar.mem_graph_collar.1 h₁).1.2.2.symm,
    fun h₁ => Collar.mem_graph_collar.2 ⟨⟨(Collar.mem_support_collar.1 hy).1,
      congrArg Prod.fst h₁, (congrArg Prod.snd h₁).symm⟩, (Collar.mem_support_collar.1 hy).2⟩⟩

/-- The identity of cubes gives the identity of collars. -/
theorem collarEmbedding_id {d n : ℕ} (h : d ≤ n) (k : ℕ) :
    collarEmbedding h (Emb1.id (Sum.inl k : Piece (d + 1))) = Emb1.id _ :=
  Collar.emb_id k

/-- A composite of embeddings of cubes gives the composite of those of collars, homotopies of
framings included. -/
theorem collarEmbedding_comp {d n : ℕ} (h : d ≤ n) {k l m : ℕ}
    (e' : Emb1 (Sum.inl l : Piece (d + 1)) (Sum.inl m))
    (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) :
    collarEmbedding h (e'.comp e) = (collarEmbedding h e').comp (collarEmbedding h e) :=
  Collar.emb_comp e' e

/-- Embeddings of cubes with disjoint images give embeddings of collars with disjoint images. -/
theorem collarEmbedding_disjoint {d n : ℕ} (h : d ≤ n) {k k' l : ℕ}
    {e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)}
    {e' : Emb1 (Sum.inl k' : Piece (d + 1)) (Sum.inl l)}
    (he : Disjoint (Set.range e.map) (Set.range e'.map)) :
    Disjoint (Set.range (collarEmbedding h e).map) (Set.range (collarEmbedding h e').map) :=
  Collar.disjoint_range_emb he

/-- The embedding of the cube into its upper half moves a collar towards the line and keeps each
side of it. -/
theorem collarEmbedding_upper : ∀ p : (collar (d := 1) one_le_two 1).support,
    let x := (p : Inf 2).2
    let x' := (((collarEmbedding one_le_two (Emb1.ofRect RectMap.upper)).map p :
      (collar (d := 1) one_le_two 1).support) : Inf 2).2
    Real.log |x' 1| = Real.log |x 1| / 2 - 1 / 2 ∧ x' 0 = x 0 / 2 + 1 / 2 ∧
      (0 < x' 1 ↔ 0 < x 1) := by
  intro (p : (collar (d := 1) one_le_two 1).support) x x'
  have hx : SliceExtension.rest 1 2 x ≠ 0 := Collar.rest_val_ne_zero p
  have hx' : x' = Collar.place (Collar.shift 1 ((0 : Fin 1) : ℕ) +
      ((RectMap.upper.apply (Collar.cubePoint one_le_two 1 p).2 : Cube 2) : Fin 2 → ℝ)) x := by
    change Collar.val one_le_two 1 (Collar.map _ p) = _
    rw [Collar.map_apply, Collar.val_mk, Emb1.ofRect_map_apply,
      Fin.fin_one_eq_zero (Collar.cubePoint one_le_two 1 p).1]
    rfl
  have hz := Collar.shift_add_cubePoint p
  rw [Fin.fin_one_eq_zero (Collar.cubePoint one_le_two 1 p).1] at hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz (Fin.succ 0)
  simp [Collar.shift, Collar.coords, logRadius_line, SliceExtension.restrict_apply] at h₀ h₁
  refine ⟨?_, ?_, ?_⟩
  · rw [← logRadius_line, hx', Collar.logRadius_place _ hx]
    simp [Collar.shift, RectMap.upper, RectMap.apply_homothety, h₀, x, Collar.val]
    ring
  · rw [hx', Collar.place]
    simp [Collar.shift, RectMap.upper, RectMap.apply_homothety, SliceExtension.pad_apply,
      SliceExtension.rest_apply, h₁, x, Collar.val]
    ring
  · rw [hx', Collar.place]
    simp [SliceExtension.pad_apply, SliceExtension.rest_apply, Real.exp_pos]

/-- Scaling of the cube gives at a point at unit distance from the line in `ℝ^3` a homotopy of
framings that scales along the line and towards it and fixes the vector normal to both. -/
theorem collarEmbedding_half_path : ∀ p : (collar (d := 1) (by norm_num : 1 ≤ 3) 1).support,
    (p : Inf 3).2 = ![0, 1, 0] → ∀ (t : I) (v : Fin 3 → ℝ),
    (((collarEmbedding _ (Emb1.ofRect RectMap.half)).path (p, t) : GLn 3) :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v =
        ![(1 / 2 : ℝ) ^ (t : ℝ) * v 0, (1 / 2 : ℝ) ^ (t : ℝ) * v 1, v 2] := by
  intro (p : (collar (d := 1) (by norm_num : 1 ≤ 3) 1).support) hp t v
  have hv : Collar.val (by norm_num : 1 ≤ 3) 1 p = ![0, 1, 0] := hp
  have hr : Collar.logRadius 1 (![0, 1, 0] : Fin 3 → ℝ) = 0 := by
    simp [Collar.logRadius, Collar.radiusSq, Collar.normalInner, Fin.sum_univ_three,
      SliceExtension.rest_apply]
  have hc : Collar.cubePoint _ 1 p = ((0 : Fin 1), ⟨0, fun _ => by simp⟩) := by
    refine Collar.cubePoint_eq ?_
    rw [hv]
    funext i
    induction i using Fin.cases with
    | zero => simp [Collar.coords, Collar.shift, hr]
    | succ j =>
      obtain rfl := Fin.fin_one_eq_zero j
      simp [Collar.coords, Collar.shift, SliceExtension.restrict_apply]
  have hm : Collar.logRadius 1 (Collar.val _ 1 (Collar.map (h := (by norm_num : 1 ≤ 3))
      (Emb1.ofRect (RectMap.half : RectMap (1 + 1))).map p)) = 0 := by
    rw [Collar.map_apply, Collar.val_mk, Collar.logRadius_place _ (Collar.rest_val_ne_zero p), hc,
      Emb1.ofRect_map_apply]
    simp [Collar.shift, RectMap.half, RectMap.apply_homothety]
  change ((Collar.path _ _ (p, t) : GLn 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v = _
  rw [Collar.path_apply, hm, hv, hr, mul_zero, Collar.scaleGL_zero, inv_one, one_mul, mul_one,
    Emb1.ofRect_path_apply]
  change Collar.radialCLM _ (Collar.direction 1 (Collar.val _ 1 p)) _ v = _
  rw [hv, Collar.radialCLM_apply, Collar.ofRadial_apply, RectMap.twist_val]
  funext i
  fin_cases i <;>
    simp [Collar.toRadial, Collar.direction, hr, Fin.sum_univ_three,
      RectMap.diagCLM_apply, RectMap.half, RectMap.scale_homothety, SliceExtension.pad_apply,
      SliceExtension.rest_apply, SliceExtension.restrict_apply]

/-- At the distance `exp (1/2)` from the line the same scaling also brings in the scalings of the
normal coordinates by the two distances, linearly in the time. -/
theorem collarEmbedding_half_path_off : ∀ p : (collar (d := 1) (by norm_num : 1 ≤ 3) 1).support,
    (p : Inf 3).2 = ![0, Real.exp 2⁻¹, 0] → ∀ (t : I) (v : Fin 3 → ℝ),
    (((collarEmbedding _ (Emb1.ofRect RectMap.half)).path (p, t) : GLn 3) :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v =
        ![(1 / 2 : ℝ) ^ (t : ℝ) * v 0, (1 / 2 : ℝ) ^ (t : ℝ) * Real.exp (-(t : ℝ) / 4) * v 1,
          Real.exp (-(t : ℝ) / 4) * v 2] := by
  intro (p : (collar (d := 1) (by norm_num : 1 ≤ 3) 1).support) hp t v
  have hv : Collar.val (by norm_num : 1 ≤ 3) 1 p = ![0, Real.exp 2⁻¹, 0] := hp
  have hr : Collar.logRadius 1 (![0, Real.exp 2⁻¹, 0] : Fin 3 → ℝ) = 2⁻¹ := by
    simp [Collar.logRadius, Collar.radiusSq, Collar.normalInner, Fin.sum_univ_three,
      SliceExtension.rest_apply, ← Real.exp_add]
  have hz : (![-1 / 2, 0] : Fin 2 → ℝ) ∈ Cube 2 := fun i => by
    fin_cases i <;> norm_num
  have hc : Collar.cubePoint _ 1 p = ((0 : Fin 1), ⟨_, hz⟩) := by
    refine Collar.cubePoint_eq ?_
    rw [hv]
    funext i
    induction i using Fin.cases with
    | zero => simp [Collar.coords, Collar.shift, hr]; norm_num
    | succ j =>
      obtain rfl := Fin.fin_one_eq_zero j
      simp [Collar.coords, Collar.shift, SliceExtension.restrict_apply]
  have hm : Collar.logRadius 1 (Collar.val _ 1 (Collar.map (h := (by norm_num : 1 ≤ 3))
      (Emb1.ofRect (RectMap.half : RectMap (1 + 1))).map p)) = 1 / 4 := by
    rw [Collar.map_apply, Collar.val_mk, Collar.logRadius_place _ (Collar.rest_val_ne_zero p), hc,
      Emb1.ofRect_map_apply]
    simp [Collar.shift, RectMap.half, RectMap.apply_homothety]
    norm_num
  have hdir : Collar.direction 1 (![0, Real.exp 2⁻¹, 0] : Fin 3 → ℝ) = ![0, 1, 0] := by
    funext i
    fin_cases i <;>
      simp [Collar.direction, hr, SliceExtension.rest_apply, ← Real.exp_add]
  change ((Collar.path _ _ (p, t) : GLn 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v = _
  rw [Collar.path_apply, hm, hv, hr, Emb1.ofRect_path_apply]
  change Collar.scaleCLM 1 3 _ (Collar.radialCLM _ (Collar.direction 1 (Collar.val _ 1 p)) _
    (Collar.scaleCLM 1 3 _ v)) = _
  have he : Real.exp (-(t : ℝ) / 4) =
      Real.exp ((t : ℝ) * (1 / 4)) * Real.exp (-((t : ℝ) * (1 / 2))) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hv, hdir, Collar.radialCLM_apply, Collar.ofRadial_apply, RectMap.twist_val, he]
  funext i
  fin_cases i <;>
    simp [Collar.toRadial, Collar.scaleCLM_apply, Fin.sum_univ_three,
      RectMap.diagCLM_apply, RectMap.half, RectMap.scale_homothety, SliceExtension.pad_apply,
      SliceExtension.rest_apply, SliceExtension.restrict_apply] <;>
    ring

end ChainFactorization.CollarSanity

end
