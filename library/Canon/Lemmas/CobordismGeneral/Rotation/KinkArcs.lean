import Canon.Lemmas.CobordismGeneral.Rotation.Kink
import Canon.Lemmas.CobordismGeneral.Rotation.KinkHalves
import Canon.Lemmas.CobordismGeneral.Rotation.StraightArc

/-!
# The straight pieces of a kink

The strands of a kink below and above its two folds, and the bands of the folds on their way to
two halves of a round circle, are pieces of straight arcs: over the intervals that see them the
increasing extensions of the heights give the same bordisms.

## Main definitions

* `CobordismGeneral.Rotation.lowStraight`, `highStraight`, `bandArc`: the straight arcs.

## Main results

* `CobordismGeneral.Rotation.graph_eq_straightFamily_of_window`: an arc family that is straight
  where it meets the boxes has the graph of a straight family.
* `CobordismGeneral.Rotation.band_zero_graph_eq_straight`, `band_two_graph_eq_straight`,
  `lowArc_graph_eq_straight`, `highArc_graph_eq_straight`: this for the pieces of the kink.
-/

open HigherBord Filter

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l : ℕ} {k : Fin (n + 2) → ℕ}

/-- Mixing values that depend affinely on numbers mixes the numbers. -/
theorem mix_add_mul (s : ExtSimplex l) (w : Fin (l + 1) → ℝ) (p q : ℝ) :
    mix s.1 (fun i => p + w i * q) = p + mix s.1 w * q := by
  simp only [mix, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight, one_mul,
    ← mul_assoc]

/-- A mean of numbers at most `1` is at most `1`. -/
theorem mix_le_one (s : ExtSimplex l) {w : Fin (l + 1) → ℝ} (hw : ∀ i, w i ≤ 1) :
    mix s.1 w ≤ 1 :=
  (mix_mono s.1 hw).trans_eq (mix_const s 1)

/-! ### Mixing positions, angles and heights -/

/-- Mixing the positions mixes the weights. -/
theorem mix_arcPos (s : ExtSimplex l) (w : Fin (l + 1) → ℝ) (a : ℝ) (c : Fin 2) :
    mix s.1 (fun i => arcPos (w i) a c) = arcPos (mix s.1 w) a c := by
  fin_cases c
  · have h := mix_add_mul s w 0 (-(Real.cos a / 4))
    simp only [zero_add] at h
    calc mix s.1 (fun i => arcPos (w i) a 0) = mix s.1 fun i => w i * -(Real.cos a / 4) :=
          congrArg (mix s.1) (funext fun i => by
            simp [arcPos]
            ring)
      _ = _ := by rw [h]; simp only [arcPos, Matrix.cons_val_zero, Fin.zero_eta]; ring
  · calc mix s.1 (fun i => arcPos (w i) a 1) = mix s.1 fun i => a + w i * -a :=
          congrArg (mix s.1) (funext fun i => by
            simp only [arcPos, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring)
      _ = _ := by
          rw [mix_add_mul]
          simp only [arcPos, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring

/-- Mixing the angles mixes the weights. -/
theorem mix_arcAngle (s : ExtSimplex l) (w : Fin (l + 1) → ℝ) (a : ℝ) :
    mix s.1 (fun i => arcAngle (w i) a) = arcAngle (mix s.1 w) a := by
  calc mix s.1 (fun i => arcAngle (w i) a)
      = mix s.1 fun i => kinkAngle a + w i * (-kinkAngle a - a) :=
        congrArg (mix s.1) (funext fun i => by simp only [arcAngle, ContinuousMap.coe_mk]; ring)
    _ = _ := by rw [mix_add_mul]; simp only [arcAngle, ContinuousMap.coe_mk]; ring

/-- Mixing the extended heights mixes the weights. -/
theorem mix_bandHeight (s : ExtSimplex l) (m : ℝ) (w : Fin (l + 1) → ℝ) (a : ℝ) :
    mix s.1 (fun i => bandHeight m (w i) a) = bandHeight m (mix s.1 w) a := by
  calc mix s.1 (fun i => bandHeight m (w i) a)
      = mix s.1 fun i => bandHeight m 0 a + w i * -kinkBend a :=
        congrArg (mix s.1) (funext fun i => by simp only [bandHeight, kinkMix]; ring)
    _ = _ := by rw [mix_add_mul]; simp only [bandHeight, kinkMix]; ring

/-! ### The straight arcs -/

/-- The strand below the folds. -/
def lowStraight : StraightArc 2 where
  pos := arcPos 0
  height := lowHeight
  angle := arcAngle 0
  contDiff_pos := contDiff_arcPos 0
  contDiff_height := contDiff_lowHeight
  deriv_height_pos := deriv_lowHeight_pos
  tendsto_atTop := tendsto_lowHeight.1
  tendsto_atBot := tendsto_lowHeight.2

/-- The strand above the folds. -/
def highStraight : StraightArc 2 where
  pos := arcPos 0
  height := highHeight
  angle := arcAngle 0
  contDiff_pos := contDiff_arcPos 0
  contDiff_height := contDiff_highHeight
  deriv_height_pos := deriv_highHeight_pos
  tendsto_atTop := tendsto_highHeight.1
  tendsto_atBot := tendsto_highHeight.2

/-- The straight arc of the band around `m`, which is `0` or `2π`, at the weight `w`. -/
def bandArc {m : ℝ} (hm : m = 0 ∨ m = 2 * Real.pi) {w : ℝ} (hw : w ≤ 1) : StraightArc 2 where
  pos := arcPos w
  height := bandHeight m w
  angle := arcAngle w
  contDiff_pos := contDiff_arcPos w
  contDiff_height := ContDiff.comp (g := fun p : ℝ × ℝ => bandHeight m p.1 p.2)
    (f := fun a : ℝ => (w, a)) (contDiff_bandHeight m) (contDiff_const.prodMk contDiff_id)
  deriv_height_pos := deriv_bandHeight_pos
    (by rcases hm with rfl | rfl <;> simp [Real.cos_sub_two_pi]) hw
  tendsto_atTop := (tendsto_bandHeight
    (by rcases hm with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]) hw).1
  tendsto_atBot := (tendsto_bandHeight
    (by rcases hm with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]) hw).2

/-! ### Pieces as straight families -/

/-- An arc family that over the boxes runs in an open set of parameters, where it is the mixture
of straight arcs which themselves meet the boxes only there, has their graph. -/
theorem graph_eq_straightFamily_of_window {I : ∀ i, IntSimplex (k i) l} (A : ArcFamily I r)
    (D : Fin (l + 1) → StraightArc r) (hI : HasBoundedCuts I) {V : Set ℝ} (hV : IsOpen V)
    (hVA : V ⊆ A.window)
    (hA : ∀ a ∈ A.window, ∀ s : ExtSimplex l,
      (∃ t, t 0 = A.height (a, s.1) ∧ (t, s) ∈ boxFamily I) → a ∈ V)
    (hD : ∀ a, ∀ s : ExtSimplex l,
      (∃ t, t 0 = mix s.1 (fun i => (D i).height a) ∧ (t, s) ∈ boxFamily I) → a ∈ V)
    (hp : ∀ a ∈ V, ∀ s : ExtSimplex l, ∀ c,
      A.pos (a, s.1) c = mix s.1 fun i => (D i).pos a c)
    (hh : ∀ a ∈ V, ∀ s : ExtSimplex l, A.height (a, s.1) = mix s.1 fun i => (D i).height a)
    (hθ : ∀ a ∈ V, ∀ s : ExtSimplex l,
      A.angle (a, s) = mix s.1 fun i => (D i).angle a) :
    A.graph = (straightFamily D I hI).graph := by
  refine Set.Subset.antisymm (ArcFamily.graph_subset_of_translation 0 fun a ha s hs => ?_)
    (ArcFamily.graph_subset_of_translation 0 fun a _ s hs => ?_)
  · have hev : ∀ᶠ b in 𝓝 a, b ∈ V := hV.mem_nhds (hA a ha s hs)
    rw [add_zero]
    exact ⟨Set.mem_univ a,
      hev.mono fun b hb => funext fun c => by simp only [add_zero]; exact hp b hb s c,
      hev.mono fun b hb => by simp only [add_zero]; exact hh b hb s,
      congrArg (planeRotation n) (hθ a (hA a ha s hs) s)⟩
  · have hev : ∀ᶠ b in 𝓝 a, b ∈ V := hV.mem_nhds (hD a s hs)
    rw [add_zero]
    exact ⟨hVA (hD a s hs),
      hev.mono fun b hb => funext fun c => by simp only [add_zero]; exact (hp b hb s c).symm,
      hev.mono fun b hb => by simp only [add_zero]; exact (hh b hb s).symm,
      congrArg (planeRotation n) (hθ a (hD a s hs) s).symm⟩

variable {I : ∀ i, IntSimplex (k i) l}

/-- A piece of a fold around the band `m` is, over boxes within `1/16` of the middle, the
mixture of the straight arcs of the band. -/
theorem graph_eq_straightFamily_band (A : ArcFamily I 2) (hI : HasBoundedCuts I) {m : ℝ}
    (hm : m = 0 ∨ m = 2 * Real.pi) {w : Fin (l + 1) → ℝ} (hw : ∀ i, w i ≤ 1)
    (hbox : ∀ t s, (t, s) ∈ boxFamily I → |t 0| ≤ 1 / 16)
    (hwin : Set.Ioo (m - 1 / 2) (m + 1 / 2) ⊆ A.window)
    (hsmall : ∀ a ∈ A.window, ∀ v ≤ 1, |kinkMix v a| ≤ 1 / 16 →
      a ∈ Set.Ioo (m - 1 / 2) (m + 1 / 2))
    (hp : ∀ a, ∀ s : ExtSimplex l, A.pos (a, s.1) = arcPos (mix s.1 w) a)
    (hh : ∀ a, ∀ s : ExtSimplex l, A.height (a, s.1) = kinkMix (mix s.1 w) a)
    (hθ : ∀ a, ∀ s : ExtSimplex l, A.angle (a, s) = arcAngle (mix s.1 w) a) :
    A.graph = (straightFamily (fun i => bandArc hm (hw i)) I hI).graph := by
  refine graph_eq_straightFamily_of_window A _ hI isOpen_Ioo hwin
    (fun a ha s ⟨t, ht, hts⟩ => hsmall a ha _ (mix_le_one s hw)
      (hh a s ▸ ht ▸ hbox t s hts))
    (fun a s ⟨t, ht, hts⟩ => ?_) (fun a _ s c => ?_) (fun a ha s => ?_) fun a _ s => ?_
  · have h : |bandHeight m (mix s.1 w) a| ≤ 1 / 16 := by
      rw [← mix_bandHeight]
      exact ht ▸ hbox t s hts
    exact ⟨(eq_of_abs_bandHeight_le hm (mix_le_one s hw) h).1,
      (eq_of_abs_bandHeight_le hm (mix_le_one s hw) h).2.1⟩
  · rw [hp]
    exact (mix_arcPos s w a c).symm
  · rw [hh, ← bandHeight_eq ha.1.le ha.2.le]
    exact (mix_bandHeight s m w a).symm
  · rw [hθ]
    exact (mix_arcAngle s w a).symm

/-- The lowest strand of the kink is, over boxes below `1/16`, its straight arc. -/
theorem graph_eq_straightFamily_low (A : ArcFamily I 2) (hI : HasBoundedCuts I)
    (hbox : ∀ t s, (t, s) ∈ boxFamily I → t 0 ≤ 1 / 16)
    (hwin : A.window = Set.Iio (Real.pi / 2))
    (hp : ∀ a, ∀ s : ExtSimplex l, A.pos (a, s.1) = arcPos 0 a)
    (hh : ∀ a, ∀ s : ExtSimplex l, A.height (a, s.1) = kinkHeight a)
    (hθ : ∀ a, ∀ s : ExtSimplex l, A.angle (a, s) = arcAngle 0 a) :
    A.graph = (straightFamily (fun _ => lowStraight) I hI).graph := by
  refine graph_eq_straightFamily_of_window A _ hI (V := Set.Iio (1 / 2)) isOpen_Iio ?_
    (fun a ha s ⟨t, ht, hts⟩ => ?_) (fun a s ⟨t, ht, hts⟩ => ?_) (fun a _ s c => ?_)
    (fun a ha s => ?_) fun a _ s => ?_
  · rw [hwin]
    exact Set.Iio_subset_Iio (by linarith [Real.pi_gt_three])
  · rw [hwin] at ha
    exact lt_half_of_kinkHeight_le ha.le (hh a s ▸ ht ▸ hbox t s hts)
  · rw [mix_const] at ht
    exact (eq_of_lowHeight_le (a := a) (ht.symm.trans_le (hbox t s hts))).1
  · rw [hp, mix_const]
    rfl
  · rw [hh, mix_const]
    exact (lowHeight_eq (Set.mem_Iio.1 ha).le).symm
  · rw [hθ, mix_const]
    rfl

/-- The highest strand of the kink is, over boxes above `-1/16`, its straight arc. -/
theorem graph_eq_straightFamily_high (A : ArcFamily I 2) (hI : HasBoundedCuts I)
    (hbox : ∀ t s, (t, s) ∈ boxFamily I → -(1 / 16) ≤ t 0)
    (hwin : A.window = Set.Ioi (3 * Real.pi / 2))
    (hp : ∀ a, ∀ s : ExtSimplex l, A.pos (a, s.1) = arcPos 0 a)
    (hh : ∀ a, ∀ s : ExtSimplex l, A.height (a, s.1) = kinkHeight a)
    (hθ : ∀ a, ∀ s : ExtSimplex l, A.angle (a, s) = arcAngle 0 a) :
    A.graph = (straightFamily (fun _ => highStraight) I hI).graph := by
  refine graph_eq_straightFamily_of_window A _ hI (V := Set.Ioi (2 * Real.pi - 1 / 2)) isOpen_Ioi
    ?_ (fun a ha s ⟨t, ht, hts⟩ => ?_) (fun a s ⟨t, ht, hts⟩ => ?_) (fun a _ s c => ?_)
    (fun a ha s => ?_) fun a _ s => ?_
  · rw [hwin]
    exact Set.Ioi_subset_Ioi (by linarith [Real.pi_gt_three])
  · rw [hwin] at ha
    exact sub_half_lt_of_le_kinkHeight ha.le (hh a s ▸ ht ▸ hbox t s hts)
  · rw [mix_const] at ht
    exact (eq_of_le_highHeight (a := a) ((hbox t s hts).trans_eq ht)).1
  · rw [hp, mix_const]
    rfl
  · rw [hh, mix_const]
    exact (highHeight_eq (Set.mem_Ioi.1 ha).le).symm
  · rw [hθ, mix_const]
    rfl

/-! ### The pieces of the kink -/

/-- The intervals of the cut circle are bounded. -/
theorem hasBoundedCuts_cutIntervals (n l : ℕ) : HasBoundedCuts (cutIntervals n l) :=
  ⟨1, fun (j : Fin 3) s => by
    change |(middleIntervals l).a j s| ≤ 1 ∧ |(middleIntervals l).b j s| ≤ 1
    fin_cases j <;> simp [middleIntervals] <;> norm_num⟩

/-- The intervals of the bands are within `1/16` of the middle. -/
theorem abs_le_of_mem_bandIntervals {t : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (h : (t, s) ∈ boxFamily (bandIntervals n l)) : |t 0| ≤ 1 / 16 := by
  have h1 : -1 / 16 < t 0 := (h 0).1
  have h2 : t 0 < 1 / 16 := (h 0).2
  exact abs_le.2 ⟨by linarith, h2.le⟩

/-- The band at the start of the period, at a weight that mixes values at the vertices, is a
straight family. -/
theorem band_zero_graph_eq_straight (w : FoldWeight l) {v : Fin (l + 1) → ℝ}
    (hv : ∀ i, v i ≤ 1) (hw : ∀ s : ExtSimplex l, w.toFun s.1 = mix s.1 v) :
    (band n w 0).graph = (straightFamily (fun i => bandArc (Or.inl rfl : (0 : ℝ) = 0 ∨ _) (hv i))
      (bandIntervals n l) (((hasBoundedCuts_cutIntervals n l).reindex _).reindex _)).graph := by
  refine graph_eq_straightFamily_band _ _ (Or.inl rfl) hv
    (fun t s h => abs_le_of_mem_bandIntervals h) ?_ (fun a ha u hu h => ?_)
    (fun a s => ?_) (fun a s => ?_) fun a s => ?_
  · rintro a ⟨h1, h2⟩
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  · obtain ⟨h1, h2⟩ := kinkMix_band hu ha.1.le ha.2.le h
    exact ⟨by linarith, by linarith⟩
  · show arcPos (w.toFun s.1) a = _
    rw [hw s]
  · show kinkMix (w.toFun s.1) a = _
    rw [hw s]
  · show (1 - w.toFun s.1) * kinkAngle a - w.toFun s.1 * a = _
    rw [hw s]
    rfl

/-- The band at the end of the period, at a weight that mixes values at the vertices, is a
straight family. -/
theorem band_two_graph_eq_straight (w : FoldWeight l) {v : Fin (l + 1) → ℝ}
    (hv : ∀ i, v i ≤ 1) (hw : ∀ s : ExtSimplex l, w.toFun s.1 = mix s.1 v) :
    (band n w 2).graph = (straightFamily
      (fun i => bandArc (Or.inr rfl : 2 * Real.pi = 0 ∨ _) (hv i))
      (bandIntervals n l) (((hasBoundedCuts_cutIntervals n l).reindex _).reindex _)).graph := by
  refine graph_eq_straightFamily_band _ _ (Or.inr rfl) hv
    (fun t s h => abs_le_of_mem_bandIntervals h) ?_ (fun a ha u hu h => ?_)
    (fun a s => ?_) (fun a s => ?_) fun a s => ?_
  · rintro a ⟨h1, h2⟩
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  · exact kinkMix_band_two_pi hu ha.1.le ha.2.le h
  · show arcPos (w.toFun s.1) a = _
    rw [hw s]
  · show kinkMix (w.toFun s.1) a = _
    rw [hw s]
  · show (1 - w.toFun s.1) * kinkAngle a - w.toFun s.1 * a = _
    rw [hw s]
    rfl

/-- The arc next to the fold of the lower half is a straight family. -/
theorem lowArc_graph_eq_straight (n l : ℕ) :
    (lowArc n l).graph = (straightFamily (fun _ => lowStraight) (lowerIntervals n l)
      ((hasBoundedCuts_cutIntervals n l).reindex _)).graph := by
  refine graph_eq_straightFamily_low _ _ (fun t s h => ?_) rfl (fun a s => ?_) (fun a s => rfl)
    fun a s => rfl
  · have h2 : t 0 < 1 / 16 := (h 0).2
    exact h2.le
  · rfl

/-- The arc next to the fold of the upper half is a straight family. -/
theorem highArc_graph_eq_straight (n l : ℕ) :
    (highArc n l).graph = (straightFamily (fun _ => highStraight) (upperIntervals n l)
      ((hasBoundedCuts_cutIntervals n l).reindex _)).graph := by
  refine graph_eq_straightFamily_high _ _ (fun t s h => ?_) rfl (fun a s => ?_) (fun a s => rfl)
    fun a s => rfl
  · have h1 : -1 / 16 < t 0 := (h 0).1
    linarith
  · rfl

end CobordismGeneral.Rotation

end
