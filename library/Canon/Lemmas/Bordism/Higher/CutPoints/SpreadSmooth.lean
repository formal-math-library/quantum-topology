import Canon.Lemmas.Bordism.Higher.CutPoints.Spread
import Canon.Lemmas.Bordism.Higher.CutPoints.TimeChange
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.TangleGeneral.StepTime

/-!
# Smooth families of spread intervals

The lines bent towards a box, their inverses and the intervals and cut points in between depend
smoothly on the end points of the given intervals and on the time.

## Main definitions

* `HigherBord.IntSimplex.spread I w`: the family of intervals in between.
* `HigherBord.spreadMap I w`, `HigherBord.spreadRate I w`: the bent lines and their derivatives.

## Main results

* `HigherBord.isTimeChange_spreadMap`: the bent lines form a change of the times.
* `ContDiffAt.boxBend`, `ContDiffAt.boxUnbend`: the lines and their inverses.
* `ContDiffAt.midCut`, `ContDiffAt.leftEnd`, `ContDiffAt.rightEnd`: the intervals in between.
* `HigherBord.ExtSimplex.IsSmooth.comp_contDiffAt`: functions that are smooth at all values of a
  smooth function on an extended simplex.
-/

open HigherBord TangleGeneral
open scoped ContDiff

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {x : E} {τ y : E → ℝ}
  {a b : E → Fin (k + 1) → ℝ}

/-- The centre of the box depends smoothly on the intervals. -/
theorem ContDiffAt.boxCentre (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun x => boxCentre (a x) (b x)) x :=
  ((contDiffAt_pi.1 ha 0).add (contDiffAt_pi.1 hb (Fin.last k))).div_const 2

/-- The radius of the box depends smoothly on the intervals. -/
theorem ContDiffAt.boxRadius (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun x => boxRadius (a x) (b x)) x :=
  ((contDiffAt_pi.1 hb (Fin.last k)).sub (contDiffAt_pi.1 ha 0)).div_const 2

/-- The rate depends smoothly on the intervals. -/
theorem ContDiffAt.boxRate (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (h : IsOrderedIntervals (a x) (b x)) : ContDiffAt ℝ ∞ (fun x => boxRate (a x) (b x)) x :=
  ((contDiffAt_const.add ((ha.boxCentre hb).pow 2)).add (ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.1 hb (Fin.last k)).sub (contDiffAt_pi.1 ha 0)).div
      ((contDiffAt_pi.1 hb j).sub (contDiffAt_pi.1 ha j)) (sub_pos.2 (h.lt j)).ne')).inv
        h.rate_inv_pos.ne'

/-- The factor of the bent line depends smoothly on the intervals and the time. -/
theorem ContDiffAt.boxScale (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (h : IsOrderedIntervals (a x) (b x)) : ContDiffAt ℝ ∞
      (fun x => bendScale (τ x) (HigherBord.boxRadius (a x) (b x))
        (HigherBord.boxRate (a x) (b x))) x :=
  (contDiffAt_const.sub hτ).add (hτ.mul ((ha.boxRadius hb).mul (ha.boxRate hb h)))

/-- The bent line depends smoothly on the intervals, the time and the point. -/
theorem ContDiffAt.boxBend (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (hy : ContDiffAt ℝ ∞ y x) (h : IsOrderedIntervals (a x) (b x)) :
    ContDiffAt ℝ ∞ (fun x => boxBend (a x) (b x) (τ x) (y x)) x :=
  (hτ.mul (ha.boxCentre hb)).add ((hτ.boxScale ha hb h).mul
    (contDiff_squashLine.contDiffAt.comp x ((hτ.mul (ha.boxRate hb h)).prodMk hy)))

/-- The inverse depends smoothly on the intervals, the time and the point, where the point lies in
the box. -/
theorem ContDiffAt.boxUnbend (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (hy : ContDiffAt ℝ ∞ y x) (h : IsOrderedIntervals (a x) (b x))
    (h0 : τ x ∈ Set.Icc (0 : ℝ) 1) (hm : a x 0 ≤ y x ∧ y x ≤ b x (Fin.last k))
    (h1 : τ x = 1 → a x 0 < y x ∧ y x < b x (Fin.last k)) :
    ContDiffAt ℝ ∞ (fun x => boxUnbend (a x) (b x) (τ x) (y x)) x := by
  have h2 := sq_lt_one_of_mem h0 h.boxRadius_pos h.boxRate_pos h.boxRate_mul_lt
    (IsOrderedIntervals.abs_sub_boxCentre_le.2 hm)
    fun h3 => IsOrderedIntervals.abs_sub_boxCentre_lt.2 (h1 h3)
  exact (contDiffAt_unsquashLine (p := (_, _)) h2).comp x ((hτ.mul (ha.boxRate hb h)).prodMk
    ((hy.sub (hτ.mul (ha.boxCentre hb))).div (hτ.boxScale ha hb h)
      (bendScale_pos h0 h.boxRadius_pos h.boxRate_pos).ne'))

/-- The cut points depend smoothly on the intervals. -/
theorem ContDiffAt.midCut (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (h : IsOrderedIntervals (a x) (b x)) (j : Fin (k + 1)) :
    ContDiffAt ℝ ∞ (fun x => midCut (a x) (b x) j) x := by
  have h1 : a x 0 < (a x j + b x j) / 2 ∧ (a x j + b x j) / 2 < b x (Fin.last k) :=
    ⟨by linarith [h.lt j, h.left_le j], by linarith [h.lt j, h.le_right j]⟩
  exact contDiffAt_const.boxUnbend ha hb
    (((contDiffAt_pi.1 ha j).add (contDiffAt_pi.1 hb j)).div_const 2) h
    (Set.right_mem_Icc.2 zero_le_one) ⟨h1.1.le, h1.2.le⟩ fun _ => h1

/-- The left end points depend smoothly on the intervals and the time. -/
theorem ContDiffAt.leftEnd (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (h : IsOrderedIntervals (a x) (b x))
    (h0 : τ x ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    ContDiffAt ℝ ∞ (fun x => leftEnd (a x) (b x) (τ x) j) x := by
  obtain ⟨h1, h2⟩ := IsOrderedIntervals.mix_mem h0 ⟨h.left_le j, (h.lt j).le.trans (h.le_right j)⟩
    (h.boxBend_one_mem (HigherBord.midCut (a x) (b x) j - 1))
  exact hτ.boxUnbend ha hb (((contDiffAt_const.sub hτ).mul (contDiffAt_pi.1 ha j)).add
    (hτ.mul (contDiffAt_const.boxBend ha hb ((ha.midCut hb h j).sub contDiffAt_const) h))) h h0
      h1 h2

/-- The right end points depend smoothly on the intervals and the time. -/
theorem ContDiffAt.rightEnd (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (h : IsOrderedIntervals (a x) (b x))
    (h0 : τ x ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    ContDiffAt ℝ ∞ (fun x => rightEnd (a x) (b x) (τ x) j) x := by
  obtain ⟨h1, h2⟩ := IsOrderedIntervals.mix_mem h0 ⟨(h.left_le j).trans (h.lt j).le, h.le_right j⟩
    (h.boxBend_one_mem (HigherBord.midCut (a x) (b x) j + 1))
  exact hτ.boxUnbend ha hb (((contDiffAt_const.sub hτ).mul (contDiffAt_pi.1 hb j)).add
    (hτ.mul (contDiffAt_const.boxBend ha hb ((ha.midCut hb h j).add contDiffAt_const) h))) h h0
      h1 h2

/-- The points between cut points depend smoothly on the cut points and the time. -/
theorem ContDiffAt.cutAt (hτ : ContDiffAt ℝ ∞ τ x) (ha : ContDiffAt ℝ ∞ a x)
    (h : Monotone (a x)) (h0 : τ x ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    ContDiffAt ℝ ∞ (fun x => cutAt (a x) (τ x) j) x := by
  have h1 : a x 0 - 1 < a x j ∧ a x j < a x (Fin.last k) + 1 :=
    ⟨by linarith [h (Fin.zero_le j)], by linarith [h (Fin.le_last j)]⟩
  exact hτ.boxUnbend (contDiffAt_pi.2 fun j => (contDiffAt_pi.1 ha j).sub contDiffAt_const)
    (contDiffAt_pi.2 fun j => (contDiffAt_pi.1 ha j).add contDiffAt_const) (contDiffAt_pi.1 ha j)
    (isOrderedIntervals_of_monotone h) h0 ⟨h1.1.le, h1.2.le⟩ fun _ => h1

end Points

namespace HigherBord

noncomputable section

variable {k l m : ℕ}

section Smooth

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A function that is smooth at all values of a smooth function on an extended simplex is smooth
after it. -/
theorem ExtSimplex.IsSmooth.comp_contDiffAt {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g)
    {f : F → G} (hf : ∀ s, ContDiffAt ℝ ∞ f (g s)) : ExtSimplex.IsSmooth fun s => f (g s) := by
  obtain ⟨H, hH, hHg, hr⟩ := hg.exists_extension_mem_range
  refine ⟨f ∘ H, contDiff_iff_contDiffAt.2 fun x => ?_, fun s => congrArg f (hHg s)⟩
  obtain ⟨s, hs⟩ := hr x
  exact (hs ▸ hf s : ContDiffAt ℝ ∞ f (H x)).comp x hH.contDiffAt

/-- Pairs of smooth functions are smooth. -/
theorem ExtSimplex.IsSmooth.prodMk {f : ExtSimplex l → F} {g : ExtSimplex l → G}
    (hf : ExtSimplex.IsSmooth f) (hg : ExtSimplex.IsSmooth g) :
    ExtSimplex.IsSmooth fun s => (f s, g s) := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => (F x, G x), hF.prodMk hG, fun s => Prod.ext (hFf s) (hGg s)⟩

/-- Tuples of smooth functions are smooth. -/
theorem ExtSimplex.isSmooth_pi {f : Fin (k + 1) → ExtSimplex l → ℝ}
    (hf : ∀ j, ExtSimplex.IsSmooth (f j)) : ExtSimplex.IsSmooth fun s j => f j s := by
  choose F hF hFf using hf
  exact ⟨fun x j => F j x, contDiff_pi.2 hF, fun s => funext fun j => hFf j s⟩

end Smooth

namespace IntSimplex

variable (I : IntSimplex k l) (w : Fin (l + 1) → ℝ)

/-- The intervals of a family are ordered at every parameter. -/
theorem isOrderedIntervals (s : ExtSimplex l) :
    IsOrderedIntervals (fun j => I.a j s) fun j => I.b j s :=
  ⟨fun j => I.lt j s, fun i j hij => I.a_mono i j hij s, fun i j hij => I.b_mono i j hij s⟩

/-- The time given by values at the vertices and the end points of a family are smooth. -/
theorem isSmooth_ends : ExtSimplex.IsSmooth fun s =>
    (ExtSimplex.stepTime w s, ((fun j => I.a j s), fun j => I.b j s)) :=
  (isSmooth_stepTime w).prodMk
    ((ExtSimplex.isSmooth_pi I.smooth_a).prodMk (ExtSimplex.isSmooth_pi I.smooth_b))

/-- The family of intervals on the way from a family of intervals to intervals of length two, at
the time given by values at the vertices. -/
def spread : IntSimplex k l where
  a j s := leftEnd (fun j => I.a j s) (fun j => I.b j s) (ExtSimplex.stepTime w s) j
  b j s := rightEnd (fun j => I.a j s) (fun j => I.b j s) (ExtSimplex.stepTime w s) j
  smooth_a j := (I.isSmooth_ends w).comp_contDiffAt
    (f := fun p => leftEnd p.2.1 p.2.2 p.1 j) fun s => contDiffAt_fst.leftEnd
      (contDiffAt_fst.comp _ contDiffAt_snd) (contDiffAt_snd.comp _ contDiffAt_snd)
        (I.isOrderedIntervals s) (stepTime_mem w s) j
  smooth_b j := (I.isSmooth_ends w).comp_contDiffAt
    (f := fun p => rightEnd p.2.1 p.2.2 p.1 j) fun s => contDiffAt_fst.rightEnd
      (contDiffAt_fst.comp _ contDiffAt_snd) (contDiffAt_snd.comp _ contDiffAt_snd)
        (I.isOrderedIntervals s) (stepTime_mem w s) j
  lt j s := ((I.isOrderedIntervals s).isOrderedIntervals_ends (stepTime_mem w s)).lt j
  a_mono _ _ hij s :=
    ((I.isOrderedIntervals s).isOrderedIntervals_ends (stepTime_mem w s)).mono_left hij
  b_mono _ _ hij s :=
    ((I.isOrderedIntervals s).isOrderedIntervals_ends (stepTime_mem w s)).mono_right hij

variable {I w}

/-- With the value zero at all vertices the intervals are the given ones. -/
theorem spread_zero : I.spread (fun _ => 0) = I :=
  IntSimplex.ext (funext₂ fun j s => by simp [spread, ExtSimplex.stepTime_zero])
    (funext₂ fun j s => by simp [spread, ExtSimplex.stepTime_zero])

/-- The intervals in between are compatible with maps of extended simplices. -/
theorem spatial_spread (f : Fin (m + 1) → Fin (l + 1)) :
    (I.spread w).spatial f = (I.spatial f).spread (w ∘ f) :=
  IntSimplex.ext (funext₂ fun j s => by simp [spread, ExtSimplex.stepTime_map])
    (funext₂ fun j s => by simp [spread, ExtSimplex.stepTime_map])

end IntSimplex

section Times

variable {d : ℕ} {k : Fin d → ℕ} (I : ∀ i, IntSimplex (k i) l) (w : Fin (l + 1) → ℝ)

/-- The change of the times that bends every time towards its box, at the time given by values at
the vertices. -/
def spreadMap (i : Fin d) (t : ℝ) (s : ExtSimplex l) : ℝ :=
  boxBend (fun j => (I i).a j s) (fun j => (I i).b j s) (ExtSimplex.stepTime w s) t

/-- The derivative of the change of the times. -/
def spreadRate (i : Fin d) (t : ℝ) (s : ExtSimplex l) : ℝ :=
  boxBendRate (fun j => (I i).a j s) (fun j => (I i).b j s) (ExtSimplex.stepTime w s) t

/-- Bending every time towards its box is a change of the times. -/
theorem isTimeChange_spreadMap : IsTimeChange (spreadMap I w) (spreadRate I w) where
  smooth i := by
    obtain ⟨G, hG, hGg, hr⟩ := ((I i).isSmooth_ends w).exists_extension_mem_range
    refine ⟨fun p => boxBend (G p.2).2.1 (G p.2).2.2 (G p.2).1 p.1,
      contDiff_iff_contDiffAt.2 fun p => ?_, fun t s => by simp only [hGg]; rfl⟩
    have h2 := hG.comp (contDiff_snd (E := ℝ))
    obtain ⟨s, hs⟩ := hr p.2
    refine h2.fst.contDiffAt.boxBend h2.snd.fst.contDiffAt h2.snd.snd.contDiffAt contDiffAt_fst ?_
    simp only [hs]
    exact (I i).isOrderedIntervals s
  hasDerivAt i t s := hasDerivAt_bend t
  pos i t s := bendRate_pos (stepTime_mem w s) ((I i).isOrderedIntervals s).boxRadius_pos
    ((I i).isOrderedIntervals s).boxRate_pos t

variable {I w}

/-- The bent lines are increasing. -/
theorem strictMono_spreadMap (i : Fin d) (s : ExtSimplex l) :
    StrictMono fun x => spreadMap I w i x s :=
  ((I i).isOrderedIntervals s).strictMono_boxBend (stepTime_mem w s)

/-- The bent lines send the intervals in between into the given intervals. -/
theorem le_spreadMap {i : Fin d} {j : Fin (k i + 1)} {s : ExtSimplex l} {x : ℝ}
    (hx : ((I i).spread w).a j s ≤ x) : (I i).a j s ≤ spreadMap I w i x s :=
  (((I i).isOrderedIntervals s).le_boxBend_leftEnd (stepTime_mem w s) j).trans
    ((strictMono_spreadMap i s).monotone hx)

/-- The bent lines send the intervals in between into the given intervals. -/
theorem spreadMap_le {i : Fin d} {j : Fin (k i + 1)} {s : ExtSimplex l} {x : ℝ}
    (hx : x ≤ ((I i).spread w).b j s) : spreadMap I w i x s ≤ (I i).b j s :=
  ((strictMono_spreadMap i s).monotone hx).trans
    (((I i).isOrderedIntervals s).boxBend_rightEnd_le (stepTime_mem w s) j)

/-- With the value one at all vertices the bent lines lie in the open boxes. -/
theorem timeBase_spreadMap_one_mem (q : (Fin d → ℝ) × ExtSimplex l) :
    timeBase (spreadMap I fun _ => 1) q ∈ boxFamily I := fun i => by
  simp only [timeBase, spreadMap, ExtSimplex.stepTime_one]
  exact ((I i).isOrderedIntervals q.2).boxBend_one_mem _

/-- With the value zero at all vertices the lines are not bent. -/
theorem spreadMap_zero (i : Fin d) (x : ℝ) (s : ExtSimplex l) :
    spreadMap I (fun _ => 0) i x s = x := by
  simp [spreadMap, ExtSimplex.stepTime_zero]

/-- With the value zero at all vertices the derivatives are one. -/
theorem spreadRate_zero (i : Fin d) (x : ℝ) (s : ExtSimplex l) :
    spreadRate I (fun _ => 0) i x s = 1 := by
  simp [spreadRate, ExtSimplex.stepTime_zero]

/-- With the value zero at all vertices graphs are not moved. -/
theorem timeGraph_spread_zero {X F : Type} {E : X → Type} (z : GraphInf F E d l) :
    timeGraph (spreadMap I fun _ => 0) (spreadRate I fun _ => 0) z = z := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
    (Prod.ext rfl (funext fun i => ?_))) rfl
  · exact spreadMap_zero i _ _
  · exact (congrArg (· * _) (spreadRate_zero i _ _)).trans (one_mul _)

/-- The moves of graphs are compatible with maps of extended simplices. -/
theorem map_timeGraph_spread {X F : Type} {E : X → Type} (f : Fin (m + 1) → Fin (l + 1))
    (z : GraphInf F E d m) :
    GraphInf.map f (timeGraph (spreadMap (fun i => (I i).spatial f) (w ∘ f))
      (spreadRate (fun i => (I i).spatial f) (w ∘ f)) z) =
        timeGraph (spreadMap I w) (spreadRate I w) (GraphInf.map f z) := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
    (Prod.ext rfl (funext fun i => ?_))) rfl
  · simp only [GraphInf.map, TotalInf.map, timeGraph, timeBase, spreadMap, ExtSimplex.stepTime_map,
      IntSimplex.spatial_a, IntSimplex.spatial_b]
  · simp only [GraphInf.map, TotalInf.map, timeGraph, spreadRate, ExtSimplex.stepTime_map,
      IntSimplex.spatial_a, IntSimplex.spatial_b]

end Times

end

end HigherBord
