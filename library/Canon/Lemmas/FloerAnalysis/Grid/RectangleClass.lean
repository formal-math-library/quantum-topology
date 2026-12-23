/-
The class of Whitney discs of an empty rectangle of the grid.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Grid.ClassDomain
import Canon.Lemmas.FloerAnalysis.Grid.DomainIndexOne
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Lemmas.Grid.Arc

/-!
# The disc of a rectangle

An empty rectangle from the state `x` to the state `y` carries a Whitney disc from `x` to `y`: a
point `-ζ²` of the disc goes to the two points of the rectangle that correspond to `ζ` and `-ζ`
under an odd homeomorphism of the disc with the rectangle, and the other points of `x` stand
still.  Its multiplicity vanishes outside the rectangle and the corners of its domain are those
from `x` to `y`, so its domain is the chain of the rectangle (Manolescu, Ozsváth and Sarkar,
proof of Theorem 1.1).

## Main results

* `FloerAnalysis.Grid.exists_class_vanishing_outside`: the class, and where its domain vanishes.
* `FloerAnalysis.Grid.exists_class_cellValue_eq_chain`: its domain.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer Metric
open _root_.Grid (EmptyRectB InArc State not_inArc_right)

variable {n : ℕ}

/-- The number of steps from `a` upwards to `b` around the circle. -/
def stepCount (a b : Fin n) : ℕ :=
  if a < b then (b : ℕ) - a else (b : ℕ) + n - a

/-- Walking the steps from `a` ends at `b`. -/
theorem gridAngle_add_stepCount (hn : n ≠ 0) (a b : Fin n) :
    gridAngle n ((a : ℕ) + (stepCount a b : ℝ)) = gridAngle n ((b : ℕ) : ℝ) := by
  rw [gridAngle_eq_iff hn]
  unfold stepCount
  split_ifs with h
  · exact ⟨0, by rw [Nat.cast_sub (Fin.lt_def.1 h).le]; ring⟩
  · exact ⟨1, by
      rw [Nat.cast_sub (a.2.le.trans (Nat.le_add_left _ _)), Nat.cast_add]
      push_cast
      ring⟩

/-- A cell with an inner point on the walk from `a` to `b` belongs to the arc. -/
theorem inArc_of_gridAngle_eq (hn : n ≠ 0) {a b i : Fin n} (hab : a ≠ b) {x t : ℝ}
    (hx : x ∈ Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1))
    (ht : t ∈ Icc ((a : ℕ) : ℝ) ((a : ℕ) + (stepCount a b : ℝ)))
    (h : gridAngle n x = gridAngle n t) : InArc a b i := by
  obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 h
  have h1 : (((a : ℕ) : ℤ) : ℝ) < (((i : ℕ) - m * n + 1 : ℤ) : ℝ) := by
    push_cast; linarith [ht.1, hx.2]
  have h2 : (((i : ℕ) - m * n : ℤ) : ℝ) < (((a : ℕ) + stepCount a b : ℤ) : ℝ) := by
    push_cast; linarith [ht.2, hx.1]
  rw [Int.cast_lt] at h1 h2
  have ha := a.2
  have hb := b.2
  have hi := i.2
  have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  have hs : stepCount a b < n := by
    unfold stepCount
    split_ifs with hlt <;> rw [Fin.lt_def] at hlt <;> omega
  have hm1 : -1 ≤ m := by
    by_contra hc
    have : m * n ≤ -2 * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hm2 : m ≤ 0 := by
    by_contra hc
    have : 1 * (n : ℤ) ≤ m * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  unfold InArc
  simp only [Fin.lt_def, Fin.le_def]
  unfold stepCount at h2
  simp only [Fin.lt_def] at h2
  interval_cases m <;> split_ifs at h2 <;> omega

/-- The odd map of the plane that takes the unit disc onto the square `[-1, 1]²`. -/
def squareMap (z : ℂ) : ℝ × ℝ :=
  (‖z‖ / ‖((z.re, z.im) : ℝ × ℝ)‖) • (z.re, z.im)

/-- The map onto the square keeps the size, measured by the two norms. -/
theorem norm_squareMap (z : ℂ) : ‖squareMap z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [squareMap, hz]
  · have h : ‖((z.re, z.im) : ℝ × ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
      hz (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rw [squareMap, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]

/-- The map onto the square is continuous. -/
theorem continuous_squareMap : Continuous squareMap := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, show squareMap 0 = 0 by simp [squareMap], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_squareMap]
    exact (continuous_norm.tendsto' _ _ norm_zero)
  · have h : ‖((z.re, z.im) : ℝ × ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
      hz (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hc : ContinuousAt (fun z : ℂ => ((z.re, z.im) : ℝ × ℝ)) z := by fun_prop
    exact (continuous_norm.continuousAt.div hc.norm h).smul hc

/-- The map onto the square is odd. -/
theorem squareMap_neg (z : ℂ) : squareMap (-z) = -squareMap z := by
  simp [squareMap, Prod.norm_def]

/-- The map onto the square takes the disc into it. -/
theorem abs_squareMap_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(squareMap z).1| ≤ 1 ∧ |(squareMap z).2| ≤ 1 := by
  have h := (norm_squareMap z).trans_le hz
  rw [Prod.norm_def, max_le_iff] at h
  exact h

/-- On the unit circle the larger coordinate goes to `1` or `-1`. -/
theorem squareMap_eq_of_le {z : ℂ} (hz : ‖z‖ = 1) :
    (|z.im| ≤ |z.re| → (0 ≤ z.re → (squareMap z).1 = 1) ∧ (z.re ≤ 0 → (squareMap z).1 = -1)) ∧
      (|z.re| ≤ |z.im| → (0 ≤ z.im → (squareMap z).2 = 1) ∧ (z.im ≤ 0 → (squareMap z).2 = -1)) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [Complex.ext (z := z) (w := 0) h.1 h.2, norm_zero] at hz
    exact zero_ne_one hz
  constructor <;> intro h <;>
    simp only [squareMap, hz, Prod.norm_def, Real.norm_eq_abs, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
  · rw [max_eq_left h]
    have h0 : z.re ≠ 0 := fun h0 => hne.elim (· h0) fun h1 => h1 (by
      rw [h0, abs_zero] at h; exact abs_nonpos_iff.1 h)
    exact ⟨fun h1 => by rw [abs_of_nonneg h1]; field_simp,
      fun h1 => by rw [abs_of_nonpos h1]; field_simp⟩
  · rw [max_eq_right h]
    have h0 : z.im ≠ 0 := fun h0 => hne.elim (fun h1 => h1 (by
      rw [h0, abs_zero] at h; exact abs_nonpos_iff.1 h)) (· h0)
    exact ⟨fun h1 => by rw [abs_of_nonneg h1]; field_simp,
      fun h1 => by rw [abs_of_nonpos h1]; field_simp⟩

/-- The point of the rectangle of `r` that corresponds to a point of the disc. -/
def rectPoint (r : EmptyRectB n) (ζ : ℂ) : AngleTorus :=
  gridPoint n
    ((r.rect.left : ℕ) + (stepCount r.rect.left r.rect.right : ℝ) * ((1 + (squareMap ζ).1) / 2),
      (r.rect.bottom : ℕ) + (stepCount r.rect.bottom r.rect.top : ℝ) * ((1 + (squareMap ζ).2) / 2))

/-- The tuple of the disc of `r` over the two points `ζ` and `-ζ`. -/
def rectTuple (r : EmptyRectB n) (ζ : ℂ) (i : Fin n) : AngleTorus :=
  if i = r.rect.left then rectPoint r ζ
  else if i = r.rect.right then rectPoint r (-ζ)
  else stateTuple n r.src i

/-- Exchanging `ζ` and `-ζ` exchanges the two moving points. -/
theorem rectTuple_neg (r : EmptyRectB n) (ζ : ℂ) :
    rectTuple r (-ζ) = rectTuple r ζ ∘ Equiv.swap r.rect.left r.rect.right := by
  have hlr := r.rect.left_ne_right
  funext i
  by_cases hl : i = r.rect.left
  · subst hl
    simp [rectTuple, hlr.symm]
  by_cases hr : i = r.rect.right
  · subst hr
    simp [rectTuple, hlr.symm]
  · simp [rectTuple, hl, hr, Equiv.swap_apply_of_ne_of_ne hl hr]

/-- The tuple depends continuously on the point of the disc. -/
theorem continuous_rectTuple (r : EmptyRectB n) : Continuous (rectTuple r) := by
  have h : Continuous (rectPoint r) := by
    unfold rectPoint
    refine continuous_gridPoint.comp ?_
    have := continuous_squareMap
    generalize squareMap = f at this ⊢
    fun_prop
  refine continuous_pi fun i => ?_
  unfold rectTuple
  split_ifs
  · exact h
  · exact h.comp continuous_neg
  · exact continuous_const

/-- The first coordinate of the rectangle point on a vertical side. -/
theorem rectPoint_fst (r : EmptyRectB n) {ζ : ℂ} :
    ((squareMap ζ).1 = 1 → (rectPoint r ζ).1 = gridAngle n ((r.rect.right : ℕ) : ℝ)) ∧
      ((squareMap ζ).1 = -1 → (rectPoint r ζ).1 = gridAngle n ((r.rect.left : ℕ) : ℝ)) := by
  constructor <;> intro h <;> show gridAngle n _ = _ <;> rw [h]
  · rw [← gridAngle_add_stepCount (fun e => (e ▸ r.rect.left).elim0) r.rect.left r.rect.right]
    congr 1; ring
  · congr 1; ring

/-- The second coordinate of the rectangle point on a horizontal side. -/
theorem rectPoint_snd (r : EmptyRectB n) {ζ : ℂ} :
    ((squareMap ζ).2 = 1 → (rectPoint r ζ).2 = gridAngle n ((r.rect.top : ℕ) : ℝ)) ∧
      ((squareMap ζ).2 = -1 → (rectPoint r ζ).2 = gridAngle n ((r.rect.bottom : ℕ) : ℝ)) := by
  constructor <;> intro h <;> show gridAngle n _ = _ <;> rw [h]
  · rw [← gridAngle_add_stepCount (fun e => (e ▸ r.rect.left).elim0) r.rect.bottom r.rect.top]
    congr 1; ring
  · congr 1; ring

/-- The unordered tuples over `ζ` and `-ζ` are equal. -/
theorem mk_rectTuple_neg (r : EmptyRectB n) (ζ : ℂ) :
    SymmetricProductSpace.mk (rectTuple r (-ζ)) = SymmetricProductSpace.mk (rectTuple r ζ) :=
  ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨_, rectTuple_neg r ζ⟩).symm

/-- On the top and bottom sides the tuple lies on the torus of the horizontal circles. -/
theorem mk_rectTuple_mem_horizontal (r : EmptyRectB n) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h : |ζ.re| ≤ |ζ.im|) :
    SymmetricProductSpace.mk (rectTuple r ζ) ∈ torus (range ∘ horizontal n) := by
  wlog h0 : 0 ≤ ζ.im generalizing ζ with H
  · rw [← mk_rectTuple_neg]
    exact H (by rwa [norm_neg]) (by simpa using h) (by simpa using (not_le.1 h0).le)
  refine ⟨rectTuple r ζ ∘ r.tgt.symm, fun k => mem_range_horizontal.2 ?_,
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨r.tgt.symm, rfl⟩).symm⟩
  obtain ⟨i, rfl⟩ := r.tgt.surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply, rectTuple]
  split_ifs with hl hr
  · subst hl
    rw [r.tgt_left]
    exact (rectPoint_snd r).1 (((squareMap_eq_of_le hζ).2 h).1 h0)
  · subst hr
    rw [r.tgt_right]
    refine (rectPoint_snd r).2 ?_
    rw [squareMap_neg, Prod.snd_neg, ((squareMap_eq_of_le hζ).2 h).1 h0]
  · rw [r.agree i hl hr]
    rfl

/-- On the left and right sides the tuple lies on the torus of the vertical circles. -/
theorem mk_rectTuple_mem_vertical (r : EmptyRectB n) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h : |ζ.im| ≤ |ζ.re|) :
    SymmetricProductSpace.mk (rectTuple r ζ) ∈ torus (range ∘ vertical n) := by
  wlog h0 : ζ.re ≤ 0 generalizing ζ with H
  · rw [← mk_rectTuple_neg]
    exact H (by rwa [norm_neg]) (by simpa using h) (by simpa using (not_le.1 h0).le)
  refine ⟨rectTuple r ζ, fun k => mem_range_vertical.2 ?_, rfl⟩
  unfold rectTuple
  split_ifs with hl hr
  · subst hl
    exact (rectPoint_fst r).2 (((squareMap_eq_of_le hζ).1 h).2 h0)
  · subst hr
    refine (rectPoint_fst r).1 ?_
    rw [squareMap_neg, Prod.fst_neg, ((squareMap_eq_of_le hζ).1 h).2 h0, neg_neg]
  · rfl

/-- At the corners the tuple is one of the two states. -/
theorem mk_rectTuple_corner (r : EmptyRectB n) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (ζ.re = ζ.im → SymmetricProductSpace.mk (rectTuple r ζ) =
        SymmetricProductSpace.mk (stateTuple n r.src)) ∧
      (ζ.re = -ζ.im → SymmetricProductSpace.mk (rectTuple r ζ) =
        SymmetricProductSpace.mk (stateTuple n r.tgt)) := by
  constructor <;> intro h
  · wlog h0 : ζ.re ≤ 0 generalizing ζ with H
    · rw [← mk_rectTuple_neg]
      exact H (by rwa [norm_neg]) (by simpa using h) (by simpa using (not_le.1 h0).le)
    have habs : |ζ.im| = |ζ.re| := by rw [h]
    have h1 := ((squareMap_eq_of_le hζ).1 habs.le).2 h0
    have h2 := ((squareMap_eq_of_le hζ).2 habs.ge).2 (h ▸ h0)
    congr 1
    funext i
    unfold rectTuple
    split_ifs with hl hr
    · subst hl
      refine Prod.ext ((rectPoint_fst r).2 h1) (((rectPoint_snd r).2 h2).trans ?_)
      rw [← r.src_left]; rfl
    · subst hr
      refine Prod.ext ((rectPoint_fst r).1 ?_) (((rectPoint_snd r).1 ?_).trans ?_)
      · rw [squareMap_neg, Prod.fst_neg, h1, neg_neg]
      · rw [squareMap_neg, Prod.snd_neg, h2, neg_neg]
      · rw [← r.src_right]; rfl
    · rfl
  · wlog h0 : ζ.re ≤ 0 generalizing ζ with H
    · rw [← mk_rectTuple_neg]
      refine H (by rwa [norm_neg]) ?_ (by simpa using (not_le.1 h0).le)
      simp only [Complex.neg_re, Complex.neg_im]
      linarith
    have habs : |ζ.im| = |ζ.re| := by rw [h, abs_neg]
    have h1 := ((squareMap_eq_of_le hζ).1 habs.le).2 h0
    have h2 := ((squareMap_eq_of_le hζ).2 habs.ge).1 (by linarith)
    congr 1
    funext i
    unfold rectTuple
    split_ifs with hl hr
    · subst hl
      refine Prod.ext ((rectPoint_fst r).2 h1) (((rectPoint_snd r).1 h2).trans ?_)
      rw [← r.tgt_left]; rfl
    · subst hr
      refine Prod.ext ((rectPoint_fst r).1 ?_) (((rectPoint_snd r).2 ?_).trans ?_)
      · rw [squareMap_neg, Prod.fst_neg, h1, neg_neg]
      · rw [squareMap_neg, Prod.snd_neg, h2]
      · rw [← r.tgt_right]; rfl
    · show gridPoint n _ = gridPoint n _
      rw [r.agree i hl hr]

/-- The disc is stable under `ζ ↦ -ζ²`. -/
theorem neg_sq_mem_closedBall (ζ : closedBall (0 : ℂ) 1) :
    -((ζ : ℂ) ^ 2) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.2)

/-- The map `ζ ↦ -ζ²` of the closed disc onto itself. -/
def branchMap : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun ζ => ⟨-((ζ : ℂ) ^ 2), neg_sq_mem_closedBall ζ⟩,
    (by fun_prop : Continuous fun ζ : closedBall (0 : ℂ) 1 => -((ζ : ℂ) ^ 2)).subtype_mk
      neg_sq_mem_closedBall⟩

/-- The map `ζ ↦ -ζ²` of the disc is onto. -/
theorem branchMap_surjective : Function.Surjective branchMap := by
  intro z
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-(z : ℂ)) two_pos
  have hn : ‖ζ‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hζ, norm_neg]; exact mem_closedBall_zero_iff.1 z.2
  refine ⟨⟨ζ, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext (neg_eq_iff_eq_neg.2 hζ)⟩
  nlinarith [norm_nonneg ζ]

/-- The map `ζ ↦ -ζ²` is a quotient map of the disc onto itself. -/
theorem isQuotientMap_branchMap : Topology.IsQuotientMap branchMap :=
  branchMap.continuous.isClosedMap.isQuotientMap branchMap.continuous branchMap_surjective

/-- **The class of an empty rectangle.**  An empty rectangle from `x` to `y` has a class of discs
from `x` to `y` whose domain vanishes at the middle of every square outside it. -/
theorem exists_class_vanishing_outside (r : EmptyRectB n) :
    ∃ φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
        (gridGenerators n r.src : SymmetricProductSpace AngleTorus n) (gridGenerators n r.tgt),
      ∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
        ∀ i j, ¬ (InArc r.rect.left r.rect.right i ∧ InArc r.rect.bottom r.rect.top j) →
          f (squareCentre n i j) = 0 := by
  have hn : n ≠ 0 := fun e => (e ▸ r.rect.left).elim0
  let G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus n) :=
    ⟨fun ζ => SymmetricProductSpace.mk (rectTuple r ζ),
      SymmetricProductSpace.mk.continuous.comp
        ((continuous_rectTuple r).comp continuous_subtype_val)⟩
  have hfac : Function.FactorsThrough G branchMap := by
    intro ζ ξ h
    have h' : (ζ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 := neg_injective (congrArg Subtype.val h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h'' | h''
    · exact congrArg G (Subtype.ext h'')
    · show SymmetricProductSpace.mk (rectTuple r ζ) = SymmetricProductSpace.mk (rectTuple r ξ)
      rw [h'', mk_rectTuple_neg]
  let u := isQuotientMap_branchMap.lift G hfac
  have hu : ∀ ζ, u (branchMap ζ) = SymmetricProductSpace.mk (rectTuple r ζ) := fun ζ =>
    DFunLike.congr_fun (isQuotientMap_branchMap.lift_comp G hfac) ζ
  have hnorm : ∀ ζ : closedBall (0 : ℂ) 1, ‖(branchMap ζ : ℂ)‖ = 1 → ‖(ζ : ℂ)‖ = 1 := by
    intro ζ h
    have h' : ‖(ζ : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← norm_neg]; exact h
    exact (sq_eq_one_iff.1 h').resolve_right fun e => by linarith [norm_nonneg (ζ : ℂ)]
  have hcomp : ∀ ζ : closedBall (0 : ℂ) 1,
      (branchMap ζ : ℂ).re = (ζ : ℂ).im ^ 2 - (ζ : ℂ).re ^ 2 ∧
        (branchMap ζ : ℂ).im = -2 * ((ζ : ℂ).re * (ζ : ℂ).im) := fun ζ => by
    refine ⟨?_, ?_⟩
    · simp [branchMap, pow_two]
    · simp [branchMap, pow_two]
      ring
  have hdisk : IsWhitneyDisk (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
      (gridGenerators n r.src : SymmetricProductSpace AngleTorus n) (gridGenerators n r.tgt) u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩ <;>
      obtain ⟨ζ, rfl⟩ := branchMap_surjective z <;> obtain ⟨h1, h2⟩ := hcomp ζ <;> rw [hu]
    · refine (mk_rectTuple_corner r (hnorm ζ (by simp [hz]))).1 ?_
      rw [hz] at h1 h2
      simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, neg_zero] at h1 h2
      nlinarith [sq_nonneg ((ζ : ℂ).re - (ζ : ℂ).im)]
    · refine (mk_rectTuple_corner r (hnorm ζ (by simp [hz]))).2 ?_
      rw [hz] at h1 h2
      simp only [Complex.I_re, Complex.I_im] at h1 h2
      nlinarith [sq_nonneg ((ζ : ℂ).re + (ζ : ℂ).im)]
    · exact mk_rectTuple_mem_horizontal r (hnorm ζ hz) (sq_le_sq.1 (by linarith))
    · exact mk_rectTuple_mem_vertical r (hnorm ζ hz) (sq_le_sq.1 (by linarith))
  refine ⟨Quot.mk _ ⟨u, hdisk⟩, fun f hf i j hij => ?_⟩
  have hoff : squareCentre n i j ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) :=
    squareCentre_notMem i j
  refine ((hf _ hoff 0).1 ⟨u, hdisk, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩).symm
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨p, hp, k, hk⟩
  obtain ⟨ζ, hζ⟩ := branchMap_surjective ⟨z, hz⟩
  rw [diskExtension, dif_pos hz, ← hζ, hu] at hp
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p _).1 hp
  have hmem : rectTuple r (ζ : ℂ) (σ.symm k) = squareCentre n i j := by
    rw [hσ]
    simpa using hk
  have hin : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → rectPoint r ξ ≠ squareCentre n i j := by
    intro ξ hξ he
    obtain ⟨h1, h2⟩ := abs_squareMap_le hξ
    rw [abs_le] at h1 h2
    refine hij ⟨inArc_of_gridAngle_eq hn r.rect.left_ne_right (x := (i : ℕ) + 1 / 2)
        ⟨by linarith, by linarith⟩ ?_ (congrArg Prod.fst he).symm,
      inArc_of_gridAngle_eq hn r.rect.bottom_ne_top (x := (j : ℕ) + 1 / 2)
        ⟨by linarith, by linarith⟩ ?_ (congrArg Prod.snd he).symm⟩
    · refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith)), ?_⟩
      exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
    · refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith)), ?_⟩
      exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  unfold rectTuple at hmem
  split_ifs at hmem
  · exact hin _ (mem_closedBall_zero_iff.1 ζ.2) hmem
  · exact hin _ (by rw [norm_neg]; exact mem_closedBall_zero_iff.1 ζ.2) hmem
  · have h0 : stateTuple n r.src (σ.symm k) ∈ Manifold3.circleSet (horizontal n) :=
      mem_circleSet_horizontal.2 ⟨_, rfl⟩
    exact squareCentre_notMem i j (Or.inl (hmem ▸ h0))

/-- **The domain of the class of an empty rectangle is its chain.** -/
theorem exists_class_cellValue_eq_chain (r : EmptyRectB n) :
    ∃ φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
        (gridGenerators n r.src : SymmetricProductSpace AngleTorus n) (gridGenerators n r.tgt),
      ∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
        cellValue n f = r.rect.chain := by
  obtain ⟨φ, hφ⟩ := exists_class_vanishing_outside r
  refine ⟨φ, fun f hf => ?_⟩
  have h0 : ∀ i j, cornerDiff (fun p => cellValue n f p - r.rect.chain p) i j = 0 := fun i j => by
    have h1 := cornerDiff_cellValue_eq hf i j
    have h2 := cornerDiff_chain r i j
    simp only [cornerDiff] at h1 h2 ⊢
    linarith
  obtain ⟨g, k, hgk⟩ := exists_add_of_cornerDiff_eq_zero h0
  have hz : ∀ i j, ¬ (InArc r.rect.left r.rect.right i ∧ InArc r.rect.bottom r.rect.top j) →
      g i + k j = 0 := fun i j h => by
    rw [← hgk, Grid.RectB.chain, if_neg h, sub_zero]
    exact hφ f hf i j h
  funext p
  have h1 := hz p.1 r.rect.top fun h => not_inArc_right h.2
  have h2 := hz r.rect.right p.2 fun h => not_inArc_right h.1
  have h3 := hz r.rect.right r.rect.top fun h => not_inArc_right h.1
  have h4 := hgk p.1 p.2
  linarith

end FloerAnalysis.Grid
