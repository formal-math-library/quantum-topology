/-
Tracks of lanes with one ribbon whose framing turns once.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.PointTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turns
import Canon.DefectTQFT.Proofs.RT.Handlebody.PairTurn
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue
import Canon.Lemmas.RibbonGraph.LaneBraid

/-!
# Tracks with a turning ribbon

When the framing of one of the ribbons over the tracks of lanes makes a full turn, at whatever
heights and with whatever positive scale, the value of the tracks is preceded by the twist of that
end of the bottom row.

## Main definitions

* `FieldTheoryResults.DGGPR.IsTurning`: a scale and an angle of a full turn.
* `FieldTheoryResults.DGGPR.turnedTracks`: the tracks with one turning framing.

## Main results

* `FieldTheoryResults.DGGPR.presentedVal_turnedTracks`: their value.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle centrePoint pointTurn)
open DefectTQFT.HandlebodyModel (rowTurn turn_middle)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

/-- A positive scale and an angle which rests near the two ends and makes one full turn. -/
structure IsTurning (b φ : ℝ → ℝ) : Prop where
  contDiff_scale : ContDiff ℝ ∞ b
  scale_pos : ∀ t, 0 < b t
  resting : IsRestingAngle φ
  angle_zero : φ 0 = 0
  angle_one : φ 1 = 2 * Real.pi

/-- The framing vector of a turn. -/
def turnFrame (b φ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (Real.cos (φ t), b t * Real.sin (φ t))

theorem turnFrame_ne_zero {b φ : ℝ → ℝ} {t : ℝ} (hb : 0 < b t) : turnFrame b φ t ≠ 0 := by
  intro e
  simp only [turnFrame, Prod.mk_eq_zero, mul_eq_zero, hb.ne', false_or] at e
  simpa [e.1, e.2] using Real.sin_sq_add_cos_sq (φ t)

theorem IsTurning.turnFrame_rest {b φ : ℝ → ℝ} (h : IsTurning b φ) : ∃ δ > (0 : ℝ), ∀ t,
    (t ≤ δ → turnFrame b φ t = (1, 0) ∧ φ t = 0) ∧
      (1 - δ ≤ t → turnFrame b φ t = (1, 0) ∧ φ t = 2 * Real.pi) := by
  obtain ⟨δ, hδ, hr⟩ := h.resting.2
  exact ⟨δ, hδ, fun t => ⟨fun ht => ⟨by simp [turnFrame, ((hr t).1 ht).2],
    ((hr t).1 ht).1.trans h.angle_zero⟩, fun ht => ⟨by simp [turnFrame, ((hr t).2 ht).2],
    ((hr t).2 ht).1.trans h.angle_one⟩⟩⟩

/-- A turn run in the first or in the second half of the time. -/
theorem IsTurning.comp_half {b φ : ℝ → ℝ} (h : IsTurning b φ) (top : Bool) :
    IsTurning (fun t => b (2 * t - level top)) (fun t => φ (2 * t - level top)) := by
  obtain ⟨δ, hδ, hr⟩ := h.turnFrame_rest
  have hl : ContDiff ℝ ∞ fun t : ℝ => 2 * t - level top := by fun_prop
  have hc : ∀ t, t ≤ min (δ / 2) (1 / 2) → φ (2 * t - level top) = 0 := fun t ht =>
    ((hr _).1 (by cases top <;> simp [level] <;>
      linarith [ht.trans (min_le_left _ _), ht.trans (min_le_right _ _)])).2
  have hd : ∀ t, 1 - min (δ / 2) (1 / 2) ≤ t → φ (2 * t - level top) = 2 * Real.pi := fun t ht =>
    ((hr _).2 (by cases top <;> simp [level] <;>
      linarith [min_le_left (δ / 2) (1 / 2 : ℝ), min_le_right (δ / 2) (1 / 2 : ℝ)])).2
  have hm : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  refine ⟨h.contDiff_scale.comp hl, fun t => h.scale_pos _, ⟨h.resting.1.comp hl, _, hm,
    fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, hc 0 hm.le, hd 1 (by linarith)⟩
  · exact ⟨(hc t ht).trans (hc 0 hm.le).symm, by simp [hc t ht]⟩
  · exact ⟨(hd t ht).trans (hd 1 (by linarith)).symm, by simp [hd t ht]⟩

variable {V : Type u} {k : ℕ}

/-- The tracks of lanes in which the framing of the point `i₀` turns. -/
def turnedTracks (L : Lanes k) (col : Fin k → V) (dir : Fin k → Bool) (i₀ : Fin k)
    {b φ : ℝ → ℝ} (h : IsTurning b φ) : MovingPoints (Fin k) V where
  pos := L.pos
  frame i t := if i = i₀ then turnFrame b φ t else (1, 0)
  colour := col
  dir := dir
  pos_contDiff := L.contDiff_pos
  frame_contDiff i := by
    by_cases hi : i = i₀
    · simp only [hi, if_true]
      exact (Real.contDiff_cos.comp h.resting.1).prodMk
        (h.contDiff_scale.mul (Real.contDiff_sin.comp h.resting.1))
    · simp only [hi, if_false]
      exact contDiff_const
  pos_mem := L.pos_mem
  frame_ne_zero i t := by
    split_ifs
    · exact turnFrame_ne_zero (h.scale_pos t)
    · simp
  pos_injective := L.pos_injective
  const_near := by
    obtain ⟨δ, hδ, hp⟩ := L.const_near
    obtain ⟨δ', hδ', hr⟩ := h.turnFrame_rest
    refine ⟨min δ δ', lt_min hδ hδ', fun i t => ⟨fun ht => ⟨(hp i t).1
      (ht.trans (min_le_left _ _)), ?_⟩, fun ht => ⟨(hp i t).2
      (by linarith [min_le_left δ δ']), ?_⟩⟩⟩
    · rw [((hr t).1 (ht.trans (min_le_right _ _))).1, ((hr 0).1 hδ'.le).1]
    · rw [((hr t).2 (by linarith [min_le_right δ δ'])).1, ((hr 1).2 (by linarith)).1]

variable (col : Fin k → V) (dir : Fin k → Bool) (i₀ : Fin k) {b φ : ℝ → ℝ}

/-- A turn does not change the ends. -/
theorem boundary_turnedTracks (L : Lanes k) (h : IsTurning b φ) :
    (turnedTracks L col dir i₀ h).boundary 0 = (L.tracks col dir).boundary 0 ∧
      (turnedTracks L col dir i₀ h).boundary 1 = (L.tracks col dir).boundary 1 := by
  obtain ⟨δ, hδ, hr⟩ := h.turnFrame_rest
  constructor <;> refine Boundary.eq_of_pts_eq ?_
  · simp [MovingPoints.boundary, turnedTracks, Lanes.tracks, ((hr 0).1 hδ.le).1]
  · simp [MovingPoints.boundary, turnedTracks, Lanes.tracks, ((hr 1).2 (by linarith)).1]

/-- The lanes at rest at the bottom of lanes. -/
def restLanes (L : Lanes k) : Lanes k where
  pos i _ := L.pos i 0
  contDiff_pos _ := contDiff_const
  pos_mem i _ := L.pos_mem i 0
  pos_injective i j _ := L.pos_injective i j 0
  const_near := ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  fst_zero := L.fst_zero
  fst_one := L.fst_zero

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Moving points whose halves are two families of moving points sweep out the two figures, one
after the other. -/
theorem figure_eq_halves {ι : Type*} {W P Q : MovingPoints ι V} (hP : P.colour = W.colour)
    (hP' : P.dir = W.dir) (hQ : Q.colour = W.colour) (hQ' : Q.dir = W.dir)
    (h₀ : ∀ i, ∀ t ≤ 1 / 2, W.pos i t = P.pos i (2 * t) ∧ W.frame i t = P.frame i (2 * t))
    (h₁ : ∀ i, ∀ t, 1 / 2 ≤ t → W.pos i t = Q.pos i (2 * t - 1) ∧
      W.frame i t = Q.frame i (2 * t - 1)) :
    W.figure = P.figure.map (squeeze false) ⊔ Q.figure.map (squeeze true) := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure,
    MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup, Figure.map_iSup, ← iSup_sup_eq,
    hP, hP', hQ, hQ']
  refine iSup_congr fun i => ?_
  have hd : ∀ R : MovingPoints ι V, Differentiable ℝ (R.curve i) := fun R =>
    (R.contDiff_curve i).differentiable (by simp)
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have e₁ : (fun s : ℝ => 1 / 2 * s + 0) '' Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have e₂ : (fun s : ℝ => 1 / 2 * s + 1 / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2) 1 := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  conv_lhs => rw [curveFigure, e, curveFigureOn_union]
  congr 1
  · rw [← e₁, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze false (hd P)]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact (hd W).comp (by fun_prop)
    · exact fun s => (hasDerivAt_squeeze_comp false (hd P s).hasDerivAt).differentiableAt
    · intro s hs
      obtain ⟨a, -⟩ := h₀ i (1 / 2 * s + 0) (by linarith [hs.2])
      simp only [Function.comp_apply, squeeze, MovingPoints.curve, level, a]
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> ring_nf
    · intro s hs
      obtain ⟨-, a⟩ := h₀ i (1 / 2 * s + 0) (by linarith [hs.2])
      simp only [MovingPoints.normal, a]
      norm_num
      refine ⟨?_, ?_⟩ <;> ring_nf
  · rw [← e₂, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze true (hd Q)]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact (hd W).comp (by fun_prop)
    · exact fun s => (hasDerivAt_squeeze_comp true (hd Q s).hasDerivAt).differentiableAt
    · intro s hs
      obtain ⟨a, -⟩ := h₁ i (1 / 2 * s + 1 / 2) (by linarith [hs.1])
      simp only [Function.comp_apply, squeeze, MovingPoints.curve, level, a]
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> ring_nf
    · intro s hs
      obtain ⟨-, a⟩ := h₁ i (1 / 2 * s + 1 / 2) (by linarith [hs.1])
      simp only [MovingPoints.normal, a]
      norm_num
      refine ⟨?_, ?_⟩ <;> ring_nf

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- Moving points of which some are moving points in the left half and the others in the right
half sweep out the juxtaposition of the figures. -/
theorem figure_eq_beside {ι κ : Type*} {a : ℕ} {W : MovingPoints (Fin a) V}
    {P : MovingPoints ι V} {Q : MovingPoints κ V} (e : ι ⊕ κ ≃ Fin a)
    (hP : ∀ i, W.colour (e (Sum.inl i)) = P.colour i ∧ W.dir (e (Sum.inl i)) = P.dir i ∧
      ∀ t, W.pos (e (Sum.inl i)) t = Block.lHalf.app (P.pos i t) ∧
        W.frame (e (Sum.inl i)) t = Block.lHalf.lin (P.frame i t))
    (hQ : ∀ i, W.colour (e (Sum.inr i)) = Q.colour i ∧ W.dir (e (Sum.inr i)) = Q.dir i ∧
      ∀ t, W.pos (e (Sum.inr i)) t = Block.rHalf.app (Q.pos i t) ∧
        W.frame (e (Sum.inr i)) t = Block.rHalf.lin (Q.frame i t)) :
    W.figure = P.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      Q.figure.map (Block.tube fun _ => Block.rHalf) ∧
    ∀ [Finite ι] [Finite κ] (t : ℝ),
      (W.boundary t).pts = ((P.boundary t).tensor (Q.boundary t)).pts := by
  constructor
  · rw [MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure,
      MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup, Figure.map_iSup,
      ← e.iSup_comp, iSup_sum]
    congr 1 <;> refine iSup_congr fun i => ?_
    · obtain ⟨hc, hd, h⟩ := hP i
      rw [curveFigure, curveFigure, curveFigureOn_map_tube_const _
        ((P.contDiff_curve i).differentiable (by simp)), hc, hd]
      congr 1 <;> funext s <;>
        simp [MovingPoints.curve, MovingPoints.normal, Block.tube, (h s).1, (h s).2]
    · obtain ⟨hc, hd, h⟩ := hQ i
      rw [curveFigure, curveFigure, curveFigureOn_map_tube_const _
        ((Q.contDiff_curve i).differentiable (by simp)), hc, hd]
      congr 1 <;> funext s <;>
        simp [MovingPoints.curve, MovingPoints.normal, Block.tube, (h s).1, (h s).2]
  · intro _ _ t
    refine Set.ext fun z => ?_
    simp only [Boundary.tensor, MovingPoints.boundary, Boundary.movePt, mem_union, mem_image,
      mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨l, rfl⟩
      obtain ⟨l | l, rfl⟩ := e.surjective l
      · exact Or.inl ⟨l, by rw [((hP l).2.2 t).1, ((hP l).2.2 t).2, (hP l).1, (hP l).2.1]⟩
      · exact Or.inr ⟨l, by rw [((hQ l).2.2 t).1, ((hQ l).2.2 t).2, (hQ l).1, (hQ l).2.1]⟩
    · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨_, by rw [((hP l).2.2 t).1, ((hP l).2.2 t).2, (hP l).1, (hP l).2.1]⟩
      · exact ⟨_, by rw [((hQ l).2.2 t).1, ((hQ l).2.2 t).2, (hQ l).1, (hQ l).2.1]⟩

/-- The objects of the bottom ends of increasing lanes. -/
theorem map_ptObj_tracks (L : Lanes k) (h0 : StrictMono fun i => (L.pos i 0).2) :
    ((L.tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      (List.ofFn fun i => (col i, dir i)).map endColour := by
  have hl : List.ofFn (fun i => (L.pos i 0, ((1 : ℝ), (0 : ℝ)), col i, dir i)) =
      ((L.tracks col dir).boundary 0).pointList :=
    Boundary.eq_pointList _ (List.pairwise_ofFn.2 fun i j hij => Or.inl (h0 hij)) fun z => by
      rw [List.mem_ofFn]
      rfl
  rw [← hl, List.map_ofFn, List.map_ofFn]
  rfl

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

/-- Homotopic lanes with turns of the same point have the same value. -/
theorem presentedVal_turnedTracks_congr (L M : Lanes k) (p : Fin k → ℝ × ℝ → ℝ × ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) ∈ openSquare)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) = p j (u, t) → i = j)
    (hrest : ∃ δ > 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t ≤ δ → p i (u, t) = p i (0, 0)) ∧ (1 - δ ≤ t → p i (u, t) = p i (0, 1)))
    (hL : ∀ i t, L.pos i t = p i (0, t)) (hM : ∀ i t, M.pos i t = p i (1, t))
    {b' φ' : ℝ → ℝ} (h : IsTurning b φ) (h' : IsTurning b' φ') {A B : Boundary V}
    (hA : A.IsCentred) (hB : B.IsCentred) (hAp : A.pts = ((L.tracks col dir).boundary 0).pts)
    (hBp : B.pts = ((L.tracks col dir).boundary 1).pts) {D D' : Diagram A B}
    (hD : D.figure = (turnedTracks L col dir i₀ h).figure)
    (hD' : D'.figure = (turnedTracks M col dir i₀ h').figure) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  obtain ⟨δ, hδ, hr⟩ := hrest
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.resting.2
  obtain ⟨δ₂, hδ₂, h₂⟩ := h'.resting.2
  set m := min δ (min δ₁ δ₂)
  have hm : 0 < m := lt_min hδ (lt_min hδ₁ hδ₂)
  have m1 : m ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : m ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  set s : ℝ × ℝ → ℝ := fun z => (1 - z.1) * φ z.2 + z.1 * φ' z.2
  have hs0 : ∀ u t, t ≤ m → s (u, t) = 0 := fun u t ht => by
    simp only [s]
    rw [((h₁ t).1 (ht.trans m1)).1, ((h₂ t).1 (ht.trans m2)).1, h.angle_zero, h'.angle_zero]
    ring
  have hs1 : ∀ u t, 1 - m ≤ t → s (u, t) = 2 * Real.pi := fun u t ht => by
    simp only [s]
    rw [((h₁ t).2 (by linarith)).1, ((h₂ t).2 (by linarith)).1, h.angle_one, h'.angle_one]
    ring
  have hs : ContDiff ℝ ∞ s :=
    ((contDiff_const.sub contDiff_fst).mul (h.resting.1.comp contDiff_snd)).add
      (contDiff_fst.mul (h'.resting.1.comp contDiff_snd))
  set ν : Fin k → ℝ × ℝ → ℝ × ℝ := fun i z => if i = i₀ then
    (Real.cos (s z), ((1 - z.1) * b z.2 + z.1 * b' z.2) * Real.sin (s z)) else (1, 0)
  obtain ⟨e0, e1⟩ := boundary_turnedTracks col dir i₀ L h
  refine MovingPoints.presentedVal_eq_of_homotopy hθ p ν hp (fun i => ?_) hmem
    (fun i u hu t => ?_) hinj ⟨m, hm, fun i u hu t => ⟨fun ht =>
      ⟨(hr i u hu t).1 (ht.trans (min_le_left _ _)), ?_⟩, fun ht =>
      ⟨(hr i u hu t).2 (by linarith [min_le_left δ (min δ₁ δ₂)]), ?_⟩⟩⟩
    (turnedTracks L col dir i₀ h) (turnedTracks M col dir i₀ h') rfl rfl
    (fun i t => ⟨hL i t, by simp [ν, s, turnedTracks, turnFrame]⟩)
    (fun i t => ⟨hM i t, by simp [ν, s, turnedTracks, turnFrame]⟩) hA hB
    (hAp.trans (congrArg Boundary.pts e0).symm) (hBp.trans (congrArg Boundary.pts e1).symm) hD hD'
  · by_cases hi : i = i₀
    · simp only [ν, hi, if_true]
      exact (Real.contDiff_cos.comp hs).prodMk ((((contDiff_const.sub contDiff_fst).mul
        (h.contDiff_scale.comp contDiff_snd)).add (contDiff_fst.mul
          (h'.contDiff_scale.comp contDiff_snd))).mul (Real.contDiff_sin.comp hs))
    · simp only [ν, hi, if_false]
      exact contDiff_const
  · simp only [ν]
    split_ifs
    · refine turnFrame_ne_zero (b := fun t => (1 - u) * b t + u * b' t) (φ := fun t => s (u, t)) ?_
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simpa using h'.scale_pos t
      · nlinarith [h.scale_pos t, h'.scale_pos t, hu.1]
    · simp
  · simp [ν, hs0 u t ht, hs0 0 0 hm.le]
  · simp [ν, hs1 u t ht, hs1 0 1 (by linarith)]

/-- A turn of one of the points at rest in the middle of their parts, and its value. -/
theorem exists_turnedLayout (a c : ℕ) (col : Fin (a + (1 + c)) → V) (dir : Fin (a + (1 + c)) → Bool)
    (hdir : dir (Fin.natAdd a (Fin.castAdd c 0)) = true) :
    ∃ (N : Lanes (a + (1 + c))) (b φ : ℝ → ℝ) (h : IsTurning b φ),
      (∀ i t, N.pos i t = N.pos i 0) ∧ StrictMono (fun i => (N.pos i 0).2) ∧
      ∀ {A : Boundary V} (hA : A.IsCentred), A.pts = ((N.tracks col dir).boundary 0).pts →
        ∀ (D : Diagram A A),
          D.figure = (turnedTracks N col dir (Fin.natAdd a (Fin.castAdd c 0)) h).figure →
          ∀ e : A.evalObj = rowObj (List.ofFn fun i => (col i, dir i)),
            D.presentedVal hθ hA hA =
              eqToHom e ≫ rowTurn θ (List.ofFn fun i => (col i, dir i)) a 1 ≫ eqToHom e.symm := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  set N := (Lanes.straight a).juxtapose ((Lanes.straight 1).juxtapose (Lanes.straight c)) with hN
  obtain ⟨ψ, hψ, h0, h1⟩ : ∃ ψ, IsRestingAngle ψ ∧ ψ 0 = 0 ∧ ψ 1 = 2 * Real.pi := by
    set f : ℝ → ℝ := fun t => 2 * Real.pi * smoothStep (1 / 3) (2 / 3) t with hf
    have hl : ∀ t ≤ (1 / 3 : ℝ), f t = 0 := fun t ht => by
      rw [hf]
      simp only
      rw [smoothStep_of_le (by norm_num) ht, mul_zero]
    have hu : ∀ t, (2 / 3 : ℝ) ≤ t → f t = 2 * Real.pi := fun t ht => by
      rw [hf]
      simp only
      rw [smoothStep_of_ge (by norm_num) ht, mul_one]
    exact ⟨f, ⟨contDiff_const.mul (contDiff_smoothStep _ _), 1 / 3, by norm_num, fun t =>
      ⟨fun ht => by simp [hl t ht, hl 0 (by norm_num)],
        fun ht => by simp [hu t (by linarith), hu 1 (by norm_num)]⟩⟩, hl 0 (by norm_num),
      hu 1 (by norm_num)⟩
  have hquarter : IsTurning (fun _ => (1 / 4 : ℝ)) ψ :=
    ⟨contDiff_const, fun _ => by norm_num, hψ, h0, h1⟩
  refine ⟨N, _, _, hquarter, fun i t => ?_, ?_, fun {A} hA hAp D hD e => ?_⟩
  · induction i using Fin.addCases with
    | left i => simp [hN, Lanes.juxtapose, Lanes.straight_pos]
    | right i =>
      induction i using Fin.addCases with
      | left i => simp [hN, Lanes.juxtapose, Lanes.straight_pos]
      | right i => simp [hN, Lanes.juxtapose, Lanes.straight_pos]
  · intro i j hij
    have hb : ∀ (n : ℕ) (l : Fin n), 0 < Lanes.evenPos n l ∧ Lanes.evenPos n l < 1 :=
      fun n l => Lanes.evenPos_mem n l
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have := Lanes.strictMono_evenPos a (show i < j from hij)
        simp [hN, Lanes.juxtapose, Lanes.straight_pos, Block.lHalf, Block.app_rect]
        linarith
      | right j =>
        induction j using Fin.addCases with
        | left j =>
          simp [hN, Lanes.juxtapose, Lanes.straight_pos, Block.lHalf, Block.rHalf, Block.app_rect]
          linarith [hb a i, hb 1 j]
        | right j =>
          simp [hN, Lanes.juxtapose, Lanes.straight_pos, Block.lHalf, Block.rHalf, Block.app_rect]
          linarith [hb a i, hb c j]
    | right i =>
      induction j using Fin.addCases with
      | left j => exact absurd hij (by simp [Fin.lt_def]; omega)
      | right j =>
        induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j => exact absurd hij (by simp [Fin.lt_def])
          | right j =>
            simp [hN, Lanes.juxtapose, Lanes.straight_pos, Block.lHalf, Block.rHalf,
              Block.app_rect]
            linarith [hb 1 i, hb c j]
        | right i =>
          induction j using Fin.addCases with
          | left j => exact absurd hij (by simp [Fin.lt_def])
          | right j =>
            have := Lanes.strictMono_evenPos c
              (show i < j from Nat.lt_of_add_lt_add_left (Nat.lt_of_add_lt_add_left hij))
            simp [hN, Lanes.juxtapose, Lanes.straight_pos, Block.rHalf, Block.app_rect]
            linarith
  set i₀ := Fin.natAdd a (Fin.castAdd c (0 : Fin 1)) with hi₀
  set P := (Lanes.straight a).tracks (fun i => col (Fin.castAdd _ i))
    fun i => dir (Fin.castAdd _ i)
  set S := (Lanes.straight c).tracks (fun i => col (Fin.natAdd a (Fin.natAdd 1 i)))
    fun i => dir (Fin.natAdd a (Fin.natAdd 1 i))
  set T := pointTurn (col i₀) hψ
  have hhalf : IsTurning (fun _ => (1 / 2 : ℝ)) ψ :=
    ⟨contDiff_const, fun _ => by norm_num, hψ, h0, h1⟩
  set M := turnedTracks ((Lanes.straight 1).juxtapose (Lanes.straight c))
    (fun i => col (Fin.natAdd a i)) (fun i => dir (Fin.natAdd a i)) (Fin.castAdd c 0) hhalf
  have hM := figure_eq_beside (W := M) (P := T) (Q := S) finSumFinEquiv (fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      refine ⟨rfl, by simpa [M, turnedTracks, hi₀, T, pointTurn] using hdir, fun t => ⟨?_, ?_⟩⟩
      · simp [M, turnedTracks, T, pointTurn, Lanes.juxtapose, Lanes.straight_pos, Lanes.evenPos,
          Block.lHalf, Block.app_rect]
        norm_num
      · simp [M, turnedTracks, T, pointTurn, turnFrame, Block.lHalf, Block.lin_rect])
    fun i => ⟨rfl, rfl, fun t => ⟨by
      simp [M, turnedTracks, S, Lanes.tracks, Lanes.juxtapose], by
      have hne : (Fin.natAdd 1 i : Fin (1 + c)) ≠ Fin.castAdd c 0 := fun h => by
        simpa using congrArg Fin.val h
      simp [M, turnedTracks, S, Lanes.tracks, Block.rHalf, Block.lin_rect, hne]⟩⟩
  have hW := figure_eq_beside (W := turnedTracks N col dir i₀ hquarter) (P := P) (Q := M)
    finSumFinEquiv (fun i => ⟨rfl, rfl, fun t => ⟨by
      simp [turnedTracks, P, Lanes.tracks, hN, Lanes.juxtapose], by
      have hne : (Fin.castAdd (1 + c) i : Fin (a + (1 + c))) ≠ i₀ := by
        simp [hi₀, Fin.ext_iff]; omega
      simp [turnedTracks, P, Lanes.tracks, hne, Block.lHalf, Block.lin_rect]⟩⟩)
    fun i => ⟨rfl, rfl, fun t => ⟨by
      simp [turnedTracks, M, hN, Lanes.juxtapose], by
      by_cases hi : i = Fin.castAdd c 0
      · simp [turnedTracks, M, hi, hi₀, turnFrame, Block.rHalf, Block.lin_rect]
        ring
      · have hne : (Fin.natAdd a i : Fin (a + (1 + c))) ≠ i₀ := fun h =>
          hi (Fin.natAdd_injective _ _ h)
        simp [turnedTracks, M, hi, hne, Block.rHalf, Block.lin_rect]⟩⟩
  obtain ⟨b0, b1⟩ := boundary_turnedTracks col dir i₀ N hquarter
  have hP0 : P.boundary 1 = P.boundary 0 := Boundary.eq_of_pts_eq (by
    simp [MovingPoints.boundary, P, Lanes.tracks, Lanes.straight_pos])
  have hS0 : S.boundary 1 = S.boundary 0 := Boundary.eq_of_pts_eq (by
    simp [MovingPoints.boundary, S, Lanes.tracks, Lanes.straight_pos])
  obtain ⟨hT0, hT1⟩ := DefectTQFT.RT.pts_boundary_pointTurn (col i₀) hψ
  have hPc : (P.boundary 0).IsCentred := (Lanes.straight a).isCentred_tracks_zero _ _
  have hSc : (S.boundary 0).IsCentred := (Lanes.straight c).isCentred_tracks_zero _ _
  have hcp := DefectTQFT.RT.isCentred_centrePoint (col i₀)
  -- the objects at both ends
  have hMb : (M.boundary 0).pts = ((centrePoint (col i₀)).tensor (S.boundary 0)).pts ∧
      (M.boundary 1).pts = ((centrePoint (col i₀)).tensor (S.boundary 0)).pts := by
    rw [hM.2 0, hM.2 1, Boundary.eq_of_pts_eq hT0, hS0, ← Boundary.eq_of_pts_eq hT1,
      Boundary.eq_of_pts_eq hT0]
    exact ⟨rfl, rfl⟩
  have hWb : A = (P.boundary 0).tensor ((centrePoint (col i₀)).tensor (S.boundary 0)) :=
    Boundary.eq_of_pts_eq (hAp.trans ((congrArg Boundary.pts b0).symm.trans ((hW.2 0).trans (by
      rw [Boundary.eq_of_pts_eq hMb.1]))))
  obtain ⟨DP, hDP⟩ := P.exists_diagram (P.boundary 0) (P.boundary 0) rfl
    (congrArg Boundary.pts hP0).symm
  obtain ⟨DT, hDT⟩ := T.exists_diagram (centrePoint (col i₀)) (centrePoint (col i₀)) hT0 hT1
  obtain ⟨DS, hDS⟩ := S.exists_diagram (S.boundary 0) (S.boundary 0) rfl
    (congrArg Boundary.pts hS0).symm
  obtain ⟨DM, hDM⟩ := M.exists_diagram _ _ hMb.1.symm hMb.2.symm
  have hTensM : DT.IsTensor DS DM := by
    show DM.figure = _
    rw [hDM, hM.1, hDT, hDS]
  subst hWb
  have hTensW : DP.IsTensor DM D := by
    show D.figure = _
    rw [hD, hW.1, hDP, hDM]
  have hrest : ∀ (n : ℕ) (cl : Fin n → V) (dr : Fin n → Bool)
      (hc : (((Lanes.straight n).tracks cl dr).boundary 0).IsCentred)
      (E : Diagram (((Lanes.straight n).tracks cl dr).boundary 0)
        (((Lanes.straight n).tracks cl dr).boundary 0)),
      E.figure = ((Lanes.straight n).tracks cl dr).figure →
        E.presentedVal hθ hc hc = 𝟙 _ := by
    intro n cl dr hc E hE
    refine (isCentredEvaluation_presentedVal hθ).upright hc hc E rfl rfl (by rw [hE]; rfl) ?_
    rw [hE]
    rintro z ⟨i, t, -, x, hx, y, hy, w, rfl⟩
    have hv : deriv (((Lanes.straight n).tracks cl dr).pos i) t = 0 := by
      rw [show ((Lanes.straight n).tracks cl dr).pos i = fun _ => ((1 : ℝ) / 2, Lanes.evenPos n i)
        from funext fun t => Lanes.straight_pos n i t]
      exact deriv_const t _
    refine ⟨by simp [MovingPoints.curve, Lanes.tracks, Lanes.straight_pos], ?_, ?_⟩
    · cases hd : dr i <;>
        simp [MovingPoints.velocity, Lanes.tracks, hd, outward, hx.ne']
    · simp only [Lanes.tracks] at hv
      simpa [MovingPoints.velocity, MovingPoints.normal, Lanes.tracks, hv] using hy
  rw [Diagram.IsTensor.presentedVal_eq ℤ hθ hTensW hPc hPc (hcp.tensor hSc) (hcp.tensor hSc),
    Diagram.IsTensor.presentedVal_eq ℤ hθ hTensM hcp hcp hSc hSc, hrest a _ _ hPc DP hDP,
    hrest c _ _ hSc DS hDS, id_tensorHom, tensorHom_id,
    DefectTQFT.RT.presentedVal_pointTurn hθ (col i₀) hψ hDT h0 h1]
  refine turn_middle (θ := θ) ?_ ?_ ?_ e
  · rw [map_ptObj_tracks _ _ _ (by
      intro i j hij
      simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos a hij)]
    exact congrArg (List.map endColour) (List.ext_getElem (by simp) fun m h₁ h₂ => by
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl)
  · rw [Boundary.pointList_of_pts_eq_singleton (A := centrePoint (col i₀)) rfl]
    refine List.ext_getElem (by simp) fun m h₁ h₂ => ?_
    obtain rfl : m = 0 := by simpa using h₁
    have ha : ∀ l : Fin (a + (1 + c)), (l : ℕ) = a → l = i₀ :=
      fun l hl => Fin.ext (by simpa [hi₀] using hl)
    simp only [List.map_cons, List.map_nil, List.getElem_cons_zero, List.getElem_map,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, Boundary.ptObj, endColour, if_true]
    rw [ha ⟨_, _⟩ (by simp), hdir, if_pos rfl]
  · rw [map_ptObj_tracks _ _ _ (by
      intro i j hij
      simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos c hij)]
    exact congrArg (List.map endColour) (List.ext_getElem (by simp; omega) fun m h₁ h₂ => by
      simp only [List.getElem_drop, List.getElem_ofFn]
      congr 2)

/-- A stack of moving points has the composite of the values as value. -/
theorem presentedVal_halves {n : ℕ} {W P Q : MovingPoints (Fin n) V} (hP : P.colour = W.colour)
    (hP' : P.dir = W.dir) (hQ : Q.colour = W.colour) (hQ' : Q.dir = W.dir)
    (h₀ : ∀ i, ∀ t ≤ 1 / 2, W.pos i t = P.pos i (2 * t) ∧ W.frame i t = P.frame i (2 * t))
    (h₁ : ∀ i, ∀ t, 1 / 2 ≤ t → W.pos i t = Q.pos i (2 * t - 1) ∧
      W.frame i t = Q.frame i (2 * t - 1))
    {A M B : Boundary V} (hA : A.IsCentred) (hM : M.IsCentred) (hB : B.IsCentred)
    {D : Diagram A B} (hD : D.figure = W.figure) {DP : Diagram A M} (hDP : DP.figure = P.figure)
    {DQ : Diagram M B} (hDQ : DQ.figure = Q.figure) :
    D.presentedVal hθ hA hB = DP.presentedVal hθ hA hM ≫ DQ.presentedVal hθ hM hB := by
  have e : D.figure = DP.figure.map (squeeze false) ⊔ DQ.figure.map (squeeze true) := by
    rw [hD, hDP, hDQ, figure_eq_halves hP hP' hQ hQ' h₀ h₁]
  exact Diagram.IsStack.presentedVal_eq hθ hA hM hB (F := DP) (G := DQ)
    ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

variable {col dir i₀}

include hθ in
/-- A full turn of one of resting points is the twist of that end. -/
theorem presentedVal_turnedRest (hdir : dir i₀ = true) (L : Lanes k)
    (hL : ∀ i t, L.pos i t = L.pos i 0) (h : IsTurning b φ)
    (h0 : StrictMono fun i => (L.pos i 0).2) {A : Boundary V} (hA : A.IsCentred)
    (hAp : A.pts = ((L.tracks col dir).boundary 0).pts) {D : Diagram A A}
    (hD : D.figure = (turnedTracks L col dir i₀ h).figure)
    (e : A.evalObj = rowObj (List.ofFn fun i => (col i, dir i))) :
    D.presentedVal hθ hA hA =
      eqToHom e ≫ rowTurn θ (List.ofFn fun i => (col i, dir i)) (i₀ : ℕ) 1 ≫ eqToHom e.symm := by
  obtain ⟨a, c, rfl, hi⟩ : ∃ (a c : ℕ) (hk : k = a + (1 + c)),
      i₀.cast hk = Fin.natAdd a (Fin.castAdd c 0) :=
    ⟨i₀, k - (i₀ + 1), by have := i₀.2; omega, Fin.ext (by simp)⟩
  simp only [Fin.cast_eq_self] at hi
  subst hi
  obtain ⟨N, b₁, φ₁, h', hN, hN0, hval⟩ := exists_turnedLayout hθ a c col dir hdir
  have hab : ∀ i j, (L.pos i 0).2 < (L.pos j 0).2 → (N.pos i 0).2 < (N.pos j 0).2 :=
    fun i j hij => hN0 (h0.lt_iff_lt.1 hij)
  set S := Lanes.slide (fun i => (L.pos i 0).2) (fun i => (N.pos i 0).2)
    (fun i => (L.pos_mem i 0).2) (fun i => (N.pos_mem i 0).2)
    (Lanes.snd_injective_of_fst L.fst_zero) hab with hS
  have hS0 : ∀ i, S.pos i 0 = L.pos i 0 := fun i =>
    (Lanes.slide_pos_zero ..).trans (Prod.ext (L.fst_zero i).symm rfl)
  have hS1 : ∀ i, S.pos i 1 = N.pos i 0 := fun i =>
    (Lanes.slide_pos_one ..).trans (Prod.ext (N.fst_zero i).symm rfl)
  have hSN : ∀ i, S.pos i 1 = N.pos i 0 := hS1
  have hLS : ∀ i, L.pos i 1 = S.pos i 0 := fun i => (hL i 1).trans (hS0 i).symm
  -- turn and then slide, or slide and then turn
  set B := (N.tracks col dir).boundary 0
  have hB : B.IsCentred := N.isCentred_tracks_zero col dir
  have eB : B.evalObj = rowObj (List.ofFn fun i => (col i, dir i)) :=
    congrArg RibbonGraphB.tensorList (map_ptObj_tracks col dir N hN0)
  obtain ⟨DS, hDS⟩ := (S.tracks col dir).exists_diagram A B (by
      rw [hAp]; simp [MovingPoints.boundary, Lanes.tracks, hS0]) (by
      simp [B, MovingPoints.boundary, Lanes.tracks, hS1])
  have hvS : DS.presentedVal hθ hA hB = eqToHom (e.trans eB.symm) := by
    refine (isCentredEvaluation_presentedVal hθ).upright hA hB DS _ ?_ (by rw [hDS]; rfl) ?_
    · rw [Boundary.eq_of_pts_eq hAp, map_ptObj_tracks col dir L h0,
        map_ptObj_tracks col dir N hN0]
    rw [hDS]
    rintro z ⟨i, t, -, x, hx, y, hy, w, rfl⟩
    have hd : (deriv ((S.tracks col dir).pos i) t).1 = 0 := by
      have h : HasDerivAt ((S.tracks col dir).pos i) (deriv ((S.tracks col dir).pos i) t) t :=
        ((S.contDiff_pos i).differentiable (by simp) t).hasDerivAt
      exact HasDerivAt.unique h.fst (hasDerivAt_const t _)
    refine ⟨rfl, ?_, ?_⟩
    · cases hi : dir i <;> simp [MovingPoints.velocity, Lanes.tracks, hi, outward, hx.ne']
    · simp only [Lanes.tracks] at hd
      simpa [MovingPoints.velocity, MovingPoints.normal, Lanes.tracks, hd] using hy
  obtain ⟨DN, hDN⟩ :=
    (turnedTracks N col dir (Fin.natAdd a (Fin.castAdd c 0)) h').exists_diagram B B
    (congrArg Boundary.pts (boundary_turnedTracks col dir _ N h').1).symm
    (by rw [(boundary_turnedTracks col dir _ N h').2]; simp [B, MovingPoints.boundary,
      Lanes.tracks, hN])
  obtain ⟨δ, hδ, hr⟩ := h.turnFrame_rest
  obtain ⟨δ', hδ', hr'⟩ := h'.turnFrame_rest
  obtain ⟨b0, b1⟩ := boundary_turnedTracks col dir (Fin.natAdd a (Fin.castAdd c 0))
    (L.concat S hLS) (h.comp_half false)
  have hBp : B.pts = (((L.concat S hLS).tracks col dir).boundary 1).pts := by
    simp [B, MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_one, hS1]
  have hAp' : A.pts = (((L.concat S hLS).tracks col dir).boundary 0).pts := by
    simp [hAp, MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_zero]
  obtain ⟨E₁, hE₁⟩ := (turnedTracks (L.concat S hLS) col dir (Fin.natAdd a (Fin.castAdd c 0))
    (h.comp_half false)).exists_diagram A B (hAp'.trans (congrArg Boundary.pts b0).symm)
    (hBp.trans (congrArg Boundary.pts b1).symm)
  obtain ⟨c0, c1⟩ := boundary_turnedTracks col dir (Fin.natAdd a (Fin.castAdd c 0))
    (S.concat N hSN) (h'.comp_half true)
  obtain ⟨E₂, hE₂⟩ := (turnedTracks (S.concat N hSN) col dir (Fin.natAdd a (Fin.castAdd c 0))
    (h'.comp_half true)).exists_diagram A B (by
      rw [c0]; simp [hAp, MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_zero, hS0]) (by
      rw [c1]; simp [B, MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_one, hN])
  have k₁ : E₁.presentedVal hθ hA hB =
      D.presentedVal hθ hA hA ≫ DS.presentedVal hθ hA hB := by
    refine presentedVal_halves (W := turnedTracks (L.concat S hLS) col dir _ (h.comp_half false))
      (P := turnedTracks L col dir _ h) (Q := S.tracks col dir) hθ rfl rfl rfl rfl
      (fun i t ht => ⟨?_, ?_⟩)
      (fun i t ht => ⟨?_, ?_⟩) hA hA hB hE₁ hD hDS
    · exact L.concat_pos_of_le S hLS i ht
    · simp [turnedTracks, turnFrame, level]
    · exact L.concat_pos_of_ge S hLS i ht
    · by_cases hi : i = Fin.natAdd a (Fin.castAdd c 0)
      · have := ((hr (2 * t)).2 (by linarith)).1
        simp only [turnedTracks, Lanes.tracks, hi, if_true, turnFrame, level] at this ⊢
        simpa using this
      · simp [turnedTracks, Lanes.tracks, hi]
  have k₂ : E₂.presentedVal hθ hA hB =
      DS.presentedVal hθ hA hB ≫ DN.presentedVal hθ hB hB := by
    refine presentedVal_halves (W := turnedTracks (S.concat N hSN) col dir _ (h'.comp_half true))
      (P := S.tracks col dir) (Q := turnedTracks N col dir _ h') hθ rfl rfl rfl rfl
      (fun i t ht => ⟨?_, ?_⟩)
      (fun i t ht => ⟨?_, ?_⟩) hA hB hB hE₂ hDS hDN
    · exact S.concat_pos_of_le N hSN i ht
    · by_cases hi : i = Fin.natAdd a (Fin.castAdd c 0)
      · have := ((hr' (2 * t - 1)).1 (by linarith)).1
        simp only [turnedTracks, Lanes.tracks, hi, if_true, turnFrame, level] at this ⊢
        simpa using this
      · simp [turnedTracks, Lanes.tracks, hi]
    · exact S.concat_pos_of_ge N hSN i ht
    · simp [turnedTracks, turnFrame, level]
  have k₃ : E₁.presentedVal hθ hA hB = E₂.presentedVal hθ hA hB := by
    obtain ⟨δ₀, hδ₀, hrS⟩ := S.const_near
    refine presentedVal_turnedTracks_congr col dir _ hθ (L.concat S hLS) (S.concat N hSN)
      (fun i z => S.pos i (2 * z.2 - 1 + z.1))
      (fun i => (S.contDiff_pos i).comp
        (((contDiff_const.mul contDiff_snd).sub contDiff_const).add contDiff_fst))
      (fun i u _ t => S.pos_mem i _) (fun i j u _ t => S.pos_injective i j _)
      ⟨δ₀ / 2, by linarith, fun i u hu t => ⟨fun ht => ?_, fun ht => ?_⟩⟩ (fun i t => ?_)
      (fun i t => ?_) (h.comp_half false) (h'.comp_half true) hA hB hAp' hBp hE₁ hE₂
    · simp only
      rw [(hrS i (2 * t - 1 + u)).1 (by linarith [hu.2]),
        (hrS i (2 * 0 - 1 + 0)).1 (by linarith)]
    · simp only
      rw [(hrS i (2 * t - 1 + u)).2 (by linarith [hu.1]),
        (hrS i (2 * 1 - 1 + 0)).2 (by linarith)]
    · show L.pos i (2 * t) + S.pos i (2 * t - 1) - L.pos i 1 = _
      rw [hL i (2 * t), hL i 1, add_sub_cancel_left, add_zero]
    · show S.pos i (2 * t) + N.pos i (2 * t - 1) - S.pos i 1 = _
      rw [hN i (2 * t - 1), hS1, add_sub_cancel_right, sub_add_cancel]
  rw [k₁, k₂, hvS, hval hB rfl DN hDN eB] at k₃
  have := congrArg (· ≫ eqToHom (eB.trans e.symm)) k₃
  simpa using this

include hθ in
/-- **The tracks of lanes with a turning ribbon**: the twist of that end, then the tracks. -/
theorem presentedVal_turnedTracks (hdir : dir i₀ = true) (L : Lanes k) (h : IsTurning b φ)
    (h0 : StrictMono fun i => (L.pos i 0).2) {A B : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hAp : A.pts = ((L.tracks col dir).boundary 0).pts)
    (hBp : B.pts = ((L.tracks col dir).boundary 1).pts) {D D' : Diagram A B}
    (hD : D.figure = (turnedTracks L col dir i₀ h).figure)
    (hD' : D'.figure = (L.tracks col dir).figure)
    (e : A.evalObj = rowObj (List.ofFn fun i => (col i, dir i))) :
    D.presentedVal hθ hA hB = eqToHom e ≫ rowTurn θ (List.ofFn fun i => (col i, dir i)) (i₀ : ℕ) 1 ≫
      eqToHom e.symm ≫ D'.presentedVal hθ hA hB := by
  have hR : ∀ i, (restLanes L).pos i 1 = L.pos i 0 := fun _ => rfl
  obtain ⟨r0, r1⟩ := boundary_turnedTracks col dir i₀ (restLanes L) h
  obtain ⟨DR, hDR⟩ := (turnedTracks (restLanes L) col dir i₀ h).exists_diagram A A
    (hAp.trans (congrArg Boundary.pts r0).symm) (hAp.trans (congrArg Boundary.pts r1).symm)
  obtain ⟨c0, c1⟩ := boundary_turnedTracks col dir i₀ ((restLanes L).concat L hR)
    (h.comp_half false)
  obtain ⟨E, hE⟩ := (turnedTracks ((restLanes L).concat L hR) col dir i₀
    (h.comp_half false)).exists_diagram A B
    (by rw [c0]; simpa [MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_zero, restLanes]
      using hAp)
    (by rw [c1]; simpa [MovingPoints.boundary, Lanes.tracks, Lanes.concat_pos_one] using hBp)
  obtain ⟨δ, hδ, hr⟩ := h.turnFrame_rest
  have k₁ : E.presentedVal hθ hA hB =
      DR.presentedVal hθ hA hA ≫ D'.presentedVal hθ hA hB := by
    refine presentedVal_halves
      (W := turnedTracks ((restLanes L).concat L hR) col dir i₀ (h.comp_half false))
      (P := turnedTracks (restLanes L) col dir i₀ h) (Q := L.tracks col dir) hθ rfl rfl rfl rfl
      (fun i t ht => ⟨?_, ?_⟩)
      (fun i t ht => ⟨?_, ?_⟩) hA hA hB hE hDR hD'
    · exact (restLanes L).concat_pos_of_le L hR i ht
    · simp [turnedTracks, turnFrame, level]
    · exact (restLanes L).concat_pos_of_ge L hR i ht
    · by_cases hi : i = i₀
      · have := ((hr (2 * t)).2 (by linarith)).1
        simp only [turnedTracks, Lanes.tracks, hi, if_true, turnFrame, level] at this ⊢
        simpa using this
      · simp [turnedTracks, Lanes.tracks, hi]
  have k₂ : D.presentedVal hθ hA hB = E.presentedVal hθ hA hB := by
    obtain ⟨δ₀, hδ₀, hrL⟩ := L.const_near
    refine presentedVal_turnedTracks_congr col dir i₀ hθ L ((restLanes L).concat L hR)
      (fun i z => L.pos i ((1 - z.1) * z.2 + z.1 * (2 * z.2 - 1)))
      (fun i => (L.contDiff_pos i).comp (((contDiff_const.sub contDiff_fst).mul
        contDiff_snd).add
          (contDiff_fst.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const))))
      (fun i u _ t => L.pos_mem i _) (fun i j u _ t => L.pos_injective i j _)
      ⟨min (δ₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun i u hu t =>
        ⟨fun ht => ?_, fun ht => ?_⟩⟩ (fun i t => by simp) (fun i t => ?_) h
      (h.comp_half false) hA hB hAp hBp hD hE
    · have h1 := ht.trans (min_le_left _ _)
      have h2 := ht.trans (min_le_right _ _)
      simp only
      rw [(hrL i _).1 (show (1 - u) * t + u * (2 * t - 1) ≤ δ₀ by nlinarith [hu.1, hu.2]),
        (hrL i _).1 (show (1 - 0) * 0 + 0 * (2 * 0 - 1) ≤ δ₀ by linarith)]
    · have h1 := min_le_left (δ₀ / 2) (1 / 2 : ℝ)
      have h2 := min_le_right (δ₀ / 2) (1 / 2 : ℝ)
      simp only
      rw [(hrL i _).2 (show 1 - δ₀ ≤ (1 - u) * t + u * (2 * t - 1) by nlinarith [hu.1, hu.2]),
        (hrL i _).2 (show 1 - δ₀ ≤ (1 - 0) * 1 + 0 * (2 * 1 - 1) by linarith)]
    · show L.pos i 0 + L.pos i (2 * t - 1) - L.pos i 0 = _
      rw [add_sub_cancel_left]
      congr 1
      ring
  rw [k₂, k₁, presentedVal_turnedRest hθ hdir (restLanes L) (fun _ _ => rfl) h h0 hA hAp hDR e]
  simp only [Category.assoc]

end FieldTheoryResults.DGGPR

end
