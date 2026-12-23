import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDoubles
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The rays near the wall of a class configuration

Below a width which can be taken smooth in time and parameter, the double of the stratum next to
the wall and the classes of frames over it do not depend on the coordinate of the rays.  Folding
this coordinate and shrinking it to zero near the wall, smoothly, keeps the double and the classes.

## Main definitions

* `CobordismSingularities.Collar.simplexCoords`, `simplexRetract`: the parameters in `ℝ^l`.
* `CobordismSingularities.Collar.IsWallWidth σ c`: a width below which the rays change nothing.
* `CobordismSingularities.Collar.collapseRadial`: folding and shrinking near zero.
* `CobordismSingularities.Collar.collapsePoint c`, `collapseChart c`: on points and in a chart.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.exists_wallWidth_le`: widths exist below local
  bounds.
* `CobordismSingularities.Collar.IsWallWidth.collapsePoint_mem`, `pointClasses_collapsePoint`:
  collapsing keeps the double and the classes.
-/

open Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-! ### Parameters in `ℝ^l` -/

/-- The coordinates of a point of the simplex without the first. -/
def simplexCoords {l : ℕ} (s : Canon.TopologicalSimplex l) : Fin l → ℝ :=
  fun i ↦ s.1 i.succ

/-- The retraction of `ℝ^l` onto the simplex. -/
def simplexRetract {l : ℕ} (w : Fin l → ℝ) : Canon.TopologicalSimplex l :=
  let T := max 1 (∑ i, max (w i) 0)
  ⟨Fin.cons (1 - (∑ i, max (w i) 0) / T) fun i ↦ max (w i) 0 / T, fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact sub_nonneg.2 (div_le_one_of_le₀ (le_max_right _ _)
        (zero_le_one.trans (le_max_left _ _)))
    · exact div_nonneg (le_max_right _ _) (zero_le_one.trans (le_max_left _ _)), by
    simp [Fin.sum_univ_succ, ← Finset.sum_div]⟩

/-- The retraction fixes the simplex. -/
theorem simplexRetract_simplexCoords {l : ℕ} (s : Canon.TopologicalSimplex l) :
    simplexRetract (simplexCoords s) = s := by
  have h1 : s.1 0 + ∑ i : Fin l, s.1 i.succ = 1 := (Fin.sum_univ_succ _).symm.trans s.2.2
  have h0 := s.2.1 0
  have hp : ∀ i : Fin l, max (s.1 i.succ) 0 = s.1 i.succ := fun i ↦ max_eq_left (s.2.1 _)
  refine Subtype.ext (funext fun j ↦ ?_)
  simp only [simplexRetract, simplexCoords, hp]
  rw [max_eq_left (by linarith : ∑ i : Fin l, s.1 i.succ ≤ 1)]
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  linarith

/-- The retraction is continuous. -/
theorem continuous_simplexRetract {l : ℕ} : Continuous (simplexRetract (l := l)) := by
  have hS : Continuous fun w : Fin l → ℝ ↦ ∑ i, max (w i) 0 := by fun_prop
  have hT : Continuous fun w : Fin l → ℝ ↦ max 1 (∑ i, max (w i) 0) := by fun_prop
  have hne : ∀ w : Fin l → ℝ, max 1 (∑ i, max (w i) 0) ≠ 0 := fun w ↦
    (zero_lt_one.trans_le (le_max_left _ _)).ne'
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact continuous_const.sub (hS.div hT hne)
  · simp only [Fin.cons_succ]
    exact ((continuous_apply i).max continuous_const).div hT hne

/-! ### Collapsing near zero -/

/-- Folding, and shrinking to zero below half of a width. -/
def collapseRadial (c r : ℝ) : ℝ :=
  r * (Real.smoothTransition (4 * (r / c) - 2) - Real.smoothTransition (-4 * (r / c) - 2))

/-- Collapsing does not see the sign. -/
theorem collapseRadial_neg (c r : ℝ) : collapseRadial c (-r) = collapseRadial c r := by
  simp only [collapseRadial, neg_div, mul_neg, neg_mul, neg_neg]
  ring

/-- Collapsing folds and shrinks. -/
theorem collapseRadial_abs (c r : ℝ) : collapseRadial c |r| = collapseRadial c r := by
  rcases abs_choice r with h | h <;> rw [h]
  exact collapseRadial_neg c r

/-- Within half of the width everything collapses to zero. -/
theorem collapseRadial_eq_zero {c r : ℝ} (hc : 0 < c) (hr : |r| ≤ c / 2) :
    collapseRadial c r = 0 := by
  have h : |r / c| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [collapseRadial, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self, mul_zero]

/-- From three quarters of the width on collapsing folds. -/
theorem collapseRadial_eq_abs {c r : ℝ} (hc : 0 < c) (hr : 3 * c / 4 ≤ |r|) :
    collapseRadial c r = |r| := by
  rw [← collapseRadial_abs]
  have h : 3 / 4 ≤ |r| / c := by
    rw [le_div_iff₀ hc]
    linarith
  rw [collapseRadial, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- Collapsing only shrinks. -/
theorem abs_collapseRadial_le (c r : ℝ) : |collapseRadial c r| ≤ |r| := by
  rw [collapseRadial, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [Real.smoothTransition.nonneg (4 * (r / c) - 2),
      Real.smoothTransition.le_one (4 * (r / c) - 2),
      Real.smoothTransition.nonneg (-4 * (r / c) - 2),
      Real.smoothTransition.le_one (-4 * (r / c) - 2)]

/-- Collapsing is smooth in the width and the coordinate, the width not being zero. -/
theorem contDiffAt_collapseRadial {x : ℝ × ℝ} (hc : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ collapseRadial x.1 x.2) x := by
  have hdiv : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ x.2 / x.1) x :=
    contDiffAt_snd.div contDiffAt_fst hc
  exact contDiffAt_snd.mul <|
    (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul hdiv).sub contDiffAt_const)).sub
    (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul hdiv).sub contDiffAt_const))

variable {n k m N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)

/-- The times and parameters in `ℝ^n × ℝ^l` over the intervals. -/
def chartBox : Set ((Fin n → ℝ) × (Fin a.len → ℝ)) :=
  {q | (q.1, simplexRetract q.2) ∈ σ.family.intervals.box}

/-- A point with the radial coordinate changed. -/
def setRadial {l : ℕ} (x : Point n l) (r : ℝ) : Point n l :=
  ((Function.update x.1.1 0 r, x.1.2), x.2)

/-- A smooth positive width over the intervals below which the radial coordinate changes neither
the doubles of the stratum next to the wall nor their classes of frames. -/
structure IsWallWidth (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ c (chartBox σ)
  pos : ∀ q ∈ chartBox σ, 0 < c q
  rays : ∀ x : Point n a.len, timeParam x ∈ σ.family.intervals.box →
    |x.1.1 0| < c (x.1.2, simplexCoords x.2) → ∀ r : ℝ, |r| < c (x.1.2, simplexCoords x.2) →
      (∀ β, setRadial x r ∈ classDouble σ β k ↔ x ∈ classDouble σ β k) ∧
        pointClasses σ (setRadial x r) = pointClasses σ x

/-- A point with the radial coordinate collapsed below the width. -/
def collapsePoint (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ) (x : Point n a.len) : Point n a.len :=
  setRadial x (collapseRadial (c (x.1.2, simplexCoords x.2)) (x.1.1 0))

/-- The chart with the radial coordinate collapsed below the width. -/
def collapseChart (hN : 0 < N) (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ)) :
    ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) :=
  ((Function.update q.1.1 ⟨0, hN⟩ (collapseRadial (c (q.1.2, q.2)) (q.1.1 ⟨0, hN⟩)), q.1.2), q.2)

variable {σ}

/-- The parameters in `ℝ^n × ℝ^l` over the intervals form an open set. -/
theorem isOpen_chartBox : IsOpen (chartBox σ) :=
  σ.family.intervals.isOpen_box.preimage
    (continuous_fst.prodMk (continuous_simplexRetract.comp continuous_snd))

/-- The times and parameters of a point over the intervals. -/
theorem mem_chartBox {x : Point n a.len} (hx : timeParam x ∈ σ.family.intervals.box) :
    (x.1.2, simplexCoords x.2) ∈ chartBox σ := by
  show (x.1.2, simplexRetract (simplexCoords x.2)) ∈ σ.family.intervals.box
  rw [simplexRetract_simplexCoords]
  exact hx

/-- Changing the radial coordinate to its absolute value folds. -/
theorem setRadial_abs {l : ℕ} (x : Point n l) : setRadial x |x.1.1 0| = foldOne x := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  cases q <;> simp [setRadial, foldOne, fold]

/-- Collapsing does not see folding. -/
theorem collapsePoint_foldOne (c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ) (x : Point n a.len) :
    collapsePoint c (foldOne x) = collapsePoint c x := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  cases q <;> simp [collapsePoint, setRadial, foldOne, fold, collapseRadial_abs]

namespace IsWallWidth

variable {c : (Fin n → ℝ) × (Fin a.len → ℝ) → ℝ} (hc : IsWallWidth σ c)
include hc

/-- A collapsed point is folded or differs from the point below the width. -/
theorem eq_foldOne_or_lt {x : Point n a.len} (hx : timeParam x ∈ σ.family.intervals.box) :
    collapsePoint c x = foldOne x ∨ (|x.1.1 0| < c (x.1.2, simplexCoords x.2) ∧
      |collapseRadial (c (x.1.2, simplexCoords x.2)) (x.1.1 0)| <
        c (x.1.2, simplexCoords x.2)) := by
  rcases lt_or_ge |x.1.1 0| (c (x.1.2, simplexCoords x.2)) with h | h
  · exact Or.inr ⟨h, (abs_collapseRadial_le _ _).trans_lt h⟩
  · left
    have := hc.pos _ (mem_chartBox hx)
    rw [collapsePoint, collapseRadial_eq_abs this (by linarith), setRadial_abs]

/-- **Collapsing keeps the doubles.** -/
theorem collapsePoint_mem (hk : k ≤ n) (hσ : IsClassConfig σ) {x : Point n a.len}
    (hx : timeParam x ∈ σ.family.intervals.box) (β : Fin m) :
    collapsePoint c x ∈ classDouble σ β k ↔ x ∈ classDouble σ β k := by
  rcases hc.eq_foldOne_or_lt hx with h | ⟨h, h'⟩
  · have hfold : fold (k + 1 - k) (foldOne x).1.1 = fold (k + 1 - k) x.1.1 := funext fun q ↦ by
      simp only [foldOne, fold, Nat.add_sub_cancel_left]
      split_ifs <;> simp
    rw [h]
    exact ⟨fun hm ↦ (hσ β).mem_classDouble_of_fold hk hm rfl rfl hfold.symm,
      fun hm ↦ (hσ β).mem_classDouble_of_fold hk hm rfl rfl hfold⟩
  · exact (hc.rays x hx h _ h').1 β

/-- **Collapsing keeps the classes of frames.** -/
theorem pointClasses_collapsePoint {x : Point n a.len}
    (hx : timeParam x ∈ σ.family.intervals.box) :
    pointClasses σ (collapsePoint c x) = pointClasses σ x := by
  rcases hc.eq_foldOne_or_lt hx with h | ⟨h, h'⟩
  · have hfold : foldOne (foldOne x) = foldOne x :=
      Prod.ext (Prod.ext (funext fun q ↦ by simp only [foldOne, fold]; split_ifs <;> simp) rfl) rfl
    simp only [h, pointClasses, hfold]
  · exact (hc.rays x hx h _ h').2

/-- The collapse of a chart is smooth. -/
theorem contDiffOn_collapseChart (hN : 0 < N) :
    ContDiffOn ℝ ∞ (collapseChart hN c)
      {q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) | (q.1.2, q.2) ∈ chartBox σ} := by
  intro q hq
  have hb : ContDiffAt ℝ ∞
      (fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) ↦ c (q.1.2, q.2)) q :=
    (hc.smooth.contDiffAt (isOpen_chartBox.mem_nhds hq)).comp q
      ((contDiffAt_snd.comp q contDiffAt_fst).prodMk contDiffAt_snd)
  have hr := ((contDiff_apply ℝ ℝ (⟨0, hN⟩ : Fin N)).comp
    (contDiff_fst.comp contDiff_fst :
      ContDiff ℝ ∞ fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin a.len → ℝ) ↦ q.1.1)).contDiffAt
    (x := q)
  refine (((contDiffAt_pi.2 fun i ↦ ?_).prodMk (contDiffAt_snd.comp q contDiffAt_fst)).prodMk
    contDiffAt_snd).contDiffWithinAt
  simp only [Function.update_apply]
  split_ifs
  · exact (contDiffAt_collapseRadial (hc.pos _ hq).ne').comp q (hb.prodMk hr)
  · exact ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_fst)).contDiffAt

end IsWallWidth

/-- The classes near the wall are those of the points of the wall below. -/
theorem IsClassConfigPart.exists_lift_ray (hk : k < n) {β : Fin m} (hσ : IsClassConfigPart σ β)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : Point n a.len, timeParam x ∈ O →
      |x.1.1 0| < c → ∀ u,
        ((∃ v, Excision.codim v = k ∧ (foldOne x, (v, u)) ∈ liftStrata σ β) ↔
          ∃ w, Excision.codim w = k + 1 ∧ (setRadial x 0, (w, u)) ∈ liftStrata σ β) := by
  obtain ⟨O, hO, hmem, c, hc, hiff⟩ := hσ.collar (Fin.last k) q₀ hq₀
  refine ⟨O, hO, hmem, c, hc, fun x hxO hxc u ↦ ?_⟩
  have hrad : radialCoord (k + 1) (Fin.last k) = 0 := Nat.sub_self _
  have hsmall : (foldOne x).1.1 (radialCoord (k + 1) (Fin.last k)) < c := by
    rw [hrad]
    simpa [foldOne, fold] using hxc
  have hzero : ∀ {zW : Point n a.len × Excision.ConfigValue (pointShape n k)},
      zW ∈ classSlice σ β u → Excision.codim zW.2 = k + 1 → zW.1.1.1 0 = 0 := fun h hc ↦
    hσ.classDouble_support
      (hσ.mem_classDouble_of_mem_liftStrata (by omega) (z := (_, (_, u))) h hc).1
      fun h' ↦ by rcases h' with h' | h' <;> omega
  constructor
  · rintro ⟨v, hv, hl⟩
    obtain ⟨-, zW, hW, hcW, b, -, h₁, -⟩ := (mem_coneSet_pointShape_iff hk).1
      ((hiff (foldOne x, (v, u)) hxO (by simp [hv]) hsmall).1 hl)
    refine ⟨zW.2, hcW, ?_⟩
    have h0 := hzero hW hcW
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hx, ht⟩, hs⟩ := h₁
    convert (show (zW.1, (zW.2, u)) ∈ liftStrata σ β from hW) using 2
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) ht) hs
    rcases q with _ | q
    · simpa [setRadial] using h0.symm
    · simpa [setRadial, foldOne, fold] using congrFun hx (q + 1)
  · rintro ⟨w, hw, hl⟩
    let v : Excision.ConfigValue (pointShape n k) :=
      (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, coneFrame k w.2)
    refine ⟨v, rfl, (hiff (foldOne x, (v, u)) hxO le_rfl hsmall).2
      ((mem_coneSet_pointShape_iff hk).2
        ⟨rfl, (setRadial x 0, w), hl, hw, |x.1.1 0|, abs_nonneg _, ?_, rfl⟩)⟩
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    rcases q with _ | q <;> simp [setRadial, foldOne, fold]

/-- Near the wall the doubles and classes do not depend on the radial coordinate. -/
theorem IsClassConfig.exists_rays_nhd (hk : k < n) (hσ : IsClassConfig σ)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : Point n a.len, timeParam x ∈ O →
      |x.1.1 0| < c → ∀ r : ℝ, |r| < c →
        (∀ β, setRadial x r ∈ classDouble σ β k ↔ x ∈ classDouble σ β k) ∧
          pointClasses σ (setRadial x r) = pointClasses σ x := by
  choose O hO hmem c hc hlift using fun β ↦ (hσ β).exists_lift_ray hk hq₀
  refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
    Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hc, fun x hxO hxc r hr ↦ ?_⟩
  have hle : ∀ β, Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c) ≤
      c β := fun β ↦ Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))
  have hset : setRadial (setRadial x r) 0 = setRadial x 0 := by simp [setRadial]
  have key : ∀ β u, (∃ v, Excision.codim v = k ∧
        (foldOne (setRadial x r), (v, u)) ∈ liftStrata σ β) ↔
      ∃ v, Excision.codim v = k ∧ (foldOne x, (v, u)) ∈ liftStrata σ β := fun β u ↦ by
    rw [hlift β x (mem_iInter.1 hxO β) (hxc.trans_le (hle β)) u,
      hlift β (setRadial x r) (mem_iInter.1 hxO β) (by simpa [setRadial] using hr.trans_le (hle β))
        u, hset]
  have hmem' : ∀ (β : Fin m) (y : Point n a.len), y ∈ classDouble σ β k ↔
      ∃ u v, Excision.codim v = k ∧ (foldOne y, (v, u)) ∈ liftStrata σ β := fun β y ↦ by
    constructor
    · intro hy
      obtain ⟨v, u, hl, hv⟩ := (hσ β).exists_mem_liftStrata hy
      rw [Nat.add_sub_cancel_left] at hl
      exact ⟨u, v, hv, hl⟩
    · rintro ⟨u, v, hv, hl⟩
      refine (hσ β).mem_classDouble_of_fold hk.le
        ((hσ β).mem_classDouble_of_mem_liftStrata hk.le hl hv).1 rfl rfl (funext fun q ↦ ?_)
      simp only [foldOne, fold, Nat.add_sub_cancel_left]
      split_ifs <;> simp
  refine ⟨fun β ↦ ?_, Set.ext fun b ↦ ?_⟩
  · rw [hmem', hmem']
    exact exists_congr (key β)
  · constructor <;> rintro ⟨β, ⟨y, v, u⟩, hl, hv, rfl, rfl⟩
    · obtain ⟨v', hv', hl'⟩ := (key β u).1 ⟨v, hv, hl⟩
      exact ⟨β, (foldOne x, (v', u)), hl', hv', rfl, rfl⟩
    · obtain ⟨v', hv', hl'⟩ := (key β u).2 ⟨v, hv, hl⟩
      exact ⟨β, (foldOne (setRadial x r), (v', u)), hl', hv', rfl, rfl⟩

/-- **Smooth widths below local bounds.** A condition which holds near every point of the intervals
for some positive width holds for a width above some smooth positive one. -/
theorem exists_smooth_le (P : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → ℝ → Prop)
    (hP : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ q ∈ O, q ∈ σ.family.intervals.box → P q c₀) :
    ∃ c, ContDiffOn ℝ ∞ c (chartBox σ) ∧ ∀ q ∈ chartBox σ, 0 < c q ∧
      ∃ c₀, c q ≤ c₀ ∧ P (q.1, simplexRetract q.2) c₀ := by
  choose O hO hmem c hc hP using fun p : chartBox σ ↦ hP (p.1.1, simplexRetract p.1.2) p.2
  let U : chartBox σ → Set ((Fin n → ℝ) × (Fin a.len → ℝ)) := fun p ↦
    (fun q ↦ (q.1, simplexRetract q.2)) ⁻¹' O p
  have hU : ∀ p, IsOpen (U p) := fun p ↦
    (hO p).preimage (continuous_fst.prodMk (continuous_simplexRetract.comp continuous_snd))
  obtain ⟨ρ, hρ⟩ := HigherBord.exists_smoothPartition isOpen_chartBox U hU
    fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hmem ⟨q, hq⟩⟩
  let A : (Fin n → ℝ) × (Fin a.len → ℝ) → Set ℝ := fun q ↦
    {c | 0 < c ∧ ∃ c₀, c ≤ c₀ ∧ P (q.1, simplexRetract q.2) c₀}
  have hA : ∀ q, Convex ℝ (A q) := fun q ↦ Set.OrdConnected.convex
    ⟨fun c₁ h₁ c₂ h₂ c' hc' ↦ ⟨h₁.1.trans_le hc'.1,
      let ⟨c₀, hle, hc₀⟩ := h₂.2; ⟨c₀, hc'.2.trans hle, hc₀⟩⟩⟩
  refine ⟨fun q ↦ ∑ᶠ p, ρ p q • c p, ?_, fun q hq ↦
    hρ.glue_mem_convex (fun p _ ↦ c p) hq (hA q) fun p hp ↦ ⟨hc p, c p, le_rfl, hP p _ hp hq⟩⟩
  simpa using hρ.contDiffOn_glue (g := fun p _ ↦ c p) isOpen_univ hU fun p ↦ contDiffOn_const

/-- **Wall widths exist below any local bounds.** -/
theorem IsClassConfig.exists_wallWidth_le (hk : k < n) (hσ : IsClassConfig σ)
    (P : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → ℝ → Prop)
    (hP : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ q ∈ O, q ∈ σ.family.intervals.box → P q c₀) :
    ∃ c, IsWallWidth σ c ∧
      ∀ q ∈ chartBox σ, ∃ c₀, c q ≤ c₀ ∧ P (q.1, simplexRetract q.2) c₀ := by
  let R : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → ℝ → Prop := fun q c ↦
    ∀ x : Point n a.len, timeParam x = q → |x.1.1 0| < c → ∀ r : ℝ, |r| < c →
      (∀ β, setRadial x r ∈ classDouble σ β k ↔ x ∈ classDouble σ β k) ∧
        pointClasses σ (setRadial x r) = pointClasses σ x
  obtain ⟨c, hs, hc⟩ := exists_smooth_le (σ := σ)
    (fun q c ↦ R q c ∧ ∃ c₀, c ≤ c₀ ∧ P q c₀) fun q₀ hq₀ ↦ by
      obtain ⟨O, hO, hmem, c₁, hc₁, hrays⟩ := hσ.exists_rays_nhd hk hq₀
      obtain ⟨O', hO', hmem', c₂, hc₂, hP'⟩ := hP q₀ hq₀
      exact ⟨O ∩ O', hO.inter hO', ⟨hmem, hmem'⟩, min c₁ c₂, lt_min hc₁ hc₂, fun q hq hqb ↦
        ⟨fun x hx hxc r hr ↦ hrays x (hx ▸ hq.1) (hxc.trans_le (min_le_left _ _)) r
          (hr.trans_le (min_le_left _ _)), c₂, min_le_right _ _, hP' q hq.2 hqb⟩⟩
  refine ⟨c, ⟨hs, fun q hq ↦ (hc q hq).1, fun x hx hxc r hr ↦ ?_⟩, fun q hq ↦ ?_⟩
  · obtain ⟨-, c₀, hle, hR, -⟩ := hc _ (mem_chartBox hx)
    refine hR x ?_ (hxc.trans_le hle) r (hr.trans_le hle)
    rw [simplexRetract_simplexCoords]
    rfl
  · obtain ⟨-, c₀, hle, -, c₁, hle', hP'⟩ := hc q hq
    exact ⟨c₁, hle.trans hle', hP'⟩

end CobordismSingularities.Collar
