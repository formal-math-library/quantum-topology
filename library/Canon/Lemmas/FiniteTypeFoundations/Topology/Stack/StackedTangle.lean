/-
The product of two tangles with straight tubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedFollowing
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedPoints

/-!
# The product of two tangles with straight tubes

Two framed tangles in boxes of width `2` and the same height, with straight tubes of matching
speeds and framings constant near the ends, have a product in the box of twice the height: its
components are the cores of the tubes in the two halves of the cube, those of the inner arcs
closed up to circles.

## Main results

* `FiniteTypeFoundations.StackData`: the hypotheses of a stack.
* `FiniteTypeFoundations.StackData.exists_isStack`: the stacked framed tangle.
* `FiniteTypeFoundations.StackData.isProduct`: it is a product of the two tangles.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {h g f l k : ℕ}

/-- The numbering of the circles of a stack: those formed at the seam first, then those of the
upper and of the lower tangle. -/
def stackCircleEquiv (g l k : ℕ) : Fin g ⊕ (Fin l ⊕ Fin k) ≃ Fin (g + (l + k)) :=
  ((Equiv.refl (Fin g)).sumCongr finSumFinEquiv).trans finSumFinEquiv

/-- The framings along the components of a stack. -/
def stackFrames (SA : FramedTangleB (h + g) l) (SB : FramedTangleB (g + f) k) :
    StackIndex h g f l k → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (Sum.elim (fun i => SA.arcFrame (finSumFinEquiv (.inl i)))
      fun i => SB.arcFrame (finSumFinEquiv (.inr i)))
    (Sum.elim (fun j s => periodicGlue (endClamp (SA.arcFrame (finSumFinEquiv (.inr j))))
        (endClamp (SB.arcFrame (finSumFinEquiv (.inl j)))) (s, 0))
      (Sum.elim SA.circleFrame SB.circleFrame))

/-- Two tangles ready to be stacked: boxes of width `2` and one height, straight tubes of equal
speeds at the seam, framings constant near the ends. -/
structure StackData (SA : FramedTangleB (h + g) l) (SB : FramedTangleB (g + f) k)
    (KA : ArcIndex h g → ℝ × ℂ → Space) (JA : Fin l → ℝ × ℂ → Space)
    (KB : ArcIndex g f → ℝ × ℂ → Space) (JB : Fin k → ℝ × ℂ → Space)
    (cA : ArcIndex h g → ℝ) (cB : ArcIndex g f → ℝ) (δ : ℝ) : Prop where
  width_left : SA.width = 2
  width_right : SB.width = 2
  height_eq : SB.height = SA.height
  pos : 0 < δ
  le_half : δ ≤ 1 / 2
  tubes_left : AreTubesOf SA KA JA
  tubes_right : AreTubesOf SB KB JB
  straight_left : TubesStraight KA cA δ
  straight_right : TubesStraight KB cB δ
  frame_left : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → SA.arcFrame i t = (0, -1, 0)
  frame_right : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → SB.arcFrame i t = (0, -1, 0)
  speed : ∀ j, cA (.inr j) = cB (.inl j)

namespace StackData

variable {SA : FramedTangleB (h + g) l} {SB : FramedTangleB (g + f) k}
  {KA : ArcIndex h g → ℝ × ℂ → Space} {JA : Fin l → ℝ × ℂ → Space}
  {KB : ArcIndex g f → ℝ × ℂ → Space} {JB : Fin k → ℝ × ℂ → Space}
  {cA : ArcIndex h g → ℝ} {cB : ArcIndex g f → ℝ} {δ : ℝ}
  (D : StackData SA SB KA JA KB JB cA cB δ)
include D

theorem continues (j : Fin g) :
    Continues (upperHalf ∘ KA (.inr j)) (lowerHalf ∘ KB (.inl j)) δ :=
  continues_seam D.straight_left D.straight_right j (D.speed j) D.pos le_rfl le_rfl D.le_half

theorem continuesFrame (j : Fin g) :
    Continues (endClamp (SA.arcFrame (finSumFinEquiv (.inr j))))
      (endClamp (SB.arcFrame (finSumFinEquiv (.inl j)))) δ :=
  continues_endClamp D.pos D.le_half (D.frame_left _) (D.frame_right _)

theorem contDiff_upper (i : ArcIndex h g) : ContDiff ℝ ∞ (upperHalf ∘ KA i) :=
  contDiff_upperHalf.comp (D.tubes_left.1 i).1

theorem contDiff_lower (i : ArcIndex g f) : ContDiff ℝ ∞ (lowerHalf ∘ KB i) :=
  contDiff_lowerHalf.comp (D.tubes_right.1 i).1

theorem contDiff_tubes : ∀ x, ContDiff ℝ ∞ (stackTubes KA JA KB JB x)
  | .inl (.inl _) => D.contDiff_upper _
  | .inl (.inr _) => D.contDiff_lower _
  | .inr (.inl j) => (D.continues j).contDiff_periodicGlue (D.contDiff_upper _) (D.contDiff_lower _)
  | .inr (.inr (.inl j)) => contDiff_upperHalf.comp (D.tubes_left.2.1 j).1
  | .inr (.inr (.inr j)) => contDiff_lowerHalf.comp (D.tubes_right.2.1 j).1

theorem contDiff_frames : ∀ x, ContDiff ℝ ∞ (stackFrames SA SB x)
  | .inl (.inl _) => SA.arcFrame_contDiff _
  | .inl (.inr _) => SB.arcFrame_contDiff _
  | .inr (.inl j) => ((D.continuesFrame j).contDiff_periodicGlue
      (contDiff_endClamp (SA.arcFrame_contDiff _) D.pos (D.frame_left _))
      (contDiff_endClamp (SB.arcFrame_contDiff _) D.pos (D.frame_right _))).comp
      (contDiff_id.prodMk contDiff_const)
  | .inr (.inr (.inl j)) => SA.circleFrame_contDiff j
  | .inr (.inr (.inr j)) => SB.circleFrame_contDiff j

theorem tubes_periodic : ∀ (x : Fin g ⊕ (Fin l ⊕ Fin k)) (s : ℝ) (w : ℂ), ‖w‖ ≤ 2 →
    stackTubes KA JA KB JB (.inr x) (s + 1, w) = stackTubes KA JA KB JB (.inr x) (s, w)
  | .inl _, s, w, _ => periodicGlue_periodic _ _ s w
  | .inr (.inl j), s, w, hw => congrArg upperHalf (D.tubes_left.2.2.2.2.1 j s w hw).2
  | .inr (.inr j), s, w, hw => congrArg lowerHalf (D.tubes_right.2.2.2.2.1 j s w hw).2

theorem tubes_fract (x : Fin g ⊕ (Fin l ⊕ Fin k)) {w : ℂ} (hw : ‖w‖ ≤ 2) (s : ℝ) :
    stackTubes KA JA KB JB (.inr x) (s, w) =
      stackTubes KA JA KB JB (.inr x) (Int.fract s, w) := by
  have hp : Function.Periodic (fun u => stackTubes KA JA KB JB (.inr x) (u, w)) 1 :=
    fun u => D.tubes_periodic x u w hw
  have e := hp.sub_int_mul_eq (x := s) ⌊s⌋
  rw [mul_one] at e
  exact e.symm

theorem upperFollows_arc (i : ArcIndex h g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TubeFollowsAt SA.height SA (0, 0, SA.height) (upperHalf ∘ KA i)
      (SA.arcFrame (finSumFinEquiv i)) t := by
  have e := tubeFollowsAt_arc D.width_left D.tubes_left 1 i ht
  rwa [show SA.height * (1 + 1) / 2 = SA.height by ring, ← upperHalf_eq_halfMap] at e

theorem lowerFollows_arc (i : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TubeFollowsAt SA.height SB 0 (lowerHalf ∘ KB i) (SB.arcFrame (finSumFinEquiv i)) t := by
  have e := tubeFollowsAt_arc D.width_right D.tubes_right (-1) i ht
  rwa [show SB.height * (-1 + 1) / 2 = 0 by ring, ← lowerHalf_eq_halfMap, D.height_eq] at e

/-- **Every point of the stack follows one of the two tangles.** -/
theorem follows : ∀ (x : StackIndex h g f l k) (s : ℝ),
    (∀ a, x = .inl a → s ∈ Icc (0 : ℝ) 1) →
    TubeFollowsAt SA.height SA (0, 0, SA.height) (stackTubes KA JA KB JB x)
        (stackFrames SA SB x) s ∨
      TubeFollowsAt SA.height SB 0 (stackTubes KA JA KB JB x) (stackFrames SA SB x) s := by
  rintro ((i | i) | j | j | j) s hs
  · exact .inl (D.upperFollows_arc _ (hs _ rfl))
  · exact .inr (D.lowerFollows_arc _ (hs _ rfl))
  · rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
    · exact .inl ((D.upperFollows_arc _ ht).glue_left (D.continues j) (D.continuesFrame j)
        (D.contDiff_upper _) ht n)
    · exact .inr ((D.lowerFollows_arc _ ht).glue_right (D.continues j) (D.continuesFrame j)
        (D.contDiff_lower _) ht n)
  · refine .inl ?_
    have e := tubeFollowsAt_circle D.width_left D.tubes_left 1 j s
    rwa [show SA.height * (1 + 1) / 2 = SA.height by ring, ← upperHalf_eq_halfMap] at e
  · refine .inr ?_
    have e := tubeFollowsAt_circle D.width_right D.tubes_right (-1) j s
    rwa [show SB.height * (-1 + 1) / 2 = 0 by ring, ← lowerHalf_eq_halfMap, D.height_eq] at e

theorem upperCurve_arc (i : ArcIndex h g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stackCurve SA.height (upperHalf ∘ KA i) t =
        SA.arc (finSumFinEquiv i) t + (0, 0, SA.height) ∧
      deriv (stackCurve SA.height (upperHalf ∘ KA i)) t = deriv (SA.arc (finSumFinEquiv i)) t := by
  obtain ⟨e1, e2, -⟩ := stackPiece_spec (T := SA.toTangleB) D.width_left 1
    (SA.arc_contDiff (finSumFinEquiv i)) (uniqueDiffOn_Icc zero_lt_one) (D.tubes_left.1 i) ht
  rw [upperHalf_eq_halfMap]
  exact ⟨by rw [e1, show SA.height * (1 + 1) / 2 = SA.height by ring], e2⟩

theorem lowerCurve_arc (i : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stackCurve SA.height (lowerHalf ∘ KB i) t = SB.arc (finSumFinEquiv i) t ∧
      deriv (stackCurve SA.height (lowerHalf ∘ KB i)) t = deriv (SB.arc (finSumFinEquiv i)) t := by
  obtain ⟨e1, e2, -⟩ := stackPiece_spec (T := SB.toTangleB) D.width_right (-1)
    (SB.arc_contDiff (finSumFinEquiv i)) (uniqueDiffOn_Icc zero_lt_one) (D.tubes_right.1 i) ht
  rw [lowerHalf_eq_halfMap, ← D.height_eq]
  exact ⟨by rw [e1, show SB.height * (-1 + 1) / 2 = 0 by ring, Prod.mk_zero_zero,
    Prod.mk_zero_zero, add_zero], e2⟩

/-- **The two tangles agree at the seam**, with their velocities. -/
theorem seam (j : Fin g) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    SA.arc (finSumFinEquiv (.inr j)) t + (0, 0, SA.height) =
        SB.arc (finSumFinEquiv (.inl j)) (1 - t) ∧
      deriv (SA.arc (finSumFinEquiv (.inr j))) t =
        deriv (SB.arc (finSumFinEquiv (.inl j))) (1 - t) := by
  obtain ⟨hm, hm', n, hn⟩ : t ∈ Icc (0 : ℝ) 1 ∧ 1 - t ∈ Icc (0 : ℝ) 1 ∧
      ∃ n : ℤ, t / 2 + ((0 : ℤ) : ℝ) = (1 - t + 1) / 2 + n := by
    rcases ht with rfl | rfl
    · exact ⟨by simp, by simp, -1, by norm_num⟩
    · exact ⟨by simp, by simp, 0, by norm_num⟩
  obtain ⟨a1, a2⟩ := stackCurve_glue_left SA.height (D.continues j) (D.contDiff_upper _) hm 0
  obtain ⟨b1, b2⟩ := stackCurve_glue_right SA.height (D.continues j) (D.contDiff_lower _) hm' n
  rw [hn] at a1 a2
  rw [← (D.upperCurve_arc _ hm).1, ← (D.upperCurve_arc _ hm).2, ← (D.lowerCurve_arc _ hm').1,
    ← (D.lowerCurve_arc _ hm').2]
  refine ⟨a1.symm.trans b1, smul_right_injective (ℝ × ℝ × ℝ) (two_ne_zero (α := ℝ)) ?_⟩
  exact a2.symm.trans b2

omit D in
/-- A framed tangle with these components. -/
def IsStack (H : ℝ) (KA : ArcIndex h g → ℝ × ℂ → Space) (JA : Fin l → ℝ × ℂ → Space)
    (KB : ArcIndex g f → ℝ × ℂ → Space) (JB : Fin k → ℝ × ℂ → Space)
    (SA : FramedTangleB (h + g) l) (SB : FramedTangleB (g + f) k)
    (S : FramedTangleB (h + f) (g + (l + k))) : Prop :=
  S.width = 2 ∧ S.height = 2 * H ∧
    (∀ a, S.arc (finSumFinEquiv a) = stackCurve H (stackTubes KA JA KB JB (.inl a)) ∧
      S.arcFrame (finSumFinEquiv a) = stackFrames SA SB (.inl a)) ∧
    ∀ x, S.circle (stackCircleEquiv g l k x) = stackCurve H (stackTubes KA JA KB JB (.inr x)) ∧
      S.circleFrame (stackCircleEquiv g l k x) = stackFrames SA SB (.inr x)

/-- **The stacked tangle.** -/
theorem exists_isStack : ∃ S, IsStack SA.height KA JA KB JB SA SB S := by
  have hH := SA.height_pos
  have hA := D.tubes_left
  have hB := D.tubes_right
  have hend : ∀ (a : ArcIndex h f) (b : Bool),
      stackCurve SA.height (stackTubes KA JA KB JB (.inl a)) (if b then 1 else 0) ∈
        TangleB.endLines 2 (2 * SA.height) := by
    intro a b
    have key : ∀ (q : Space) (top : Bool), |q 0| < 1 → q 1 = 0 → q 2 = faceHeight top →
        stackPoint SA.height q ∈ TangleB.endLines 2 (2 * SA.height) := by
      intro q top h0 h1 h2
      rw [abs_lt] at h0
      refine ⟨by simp only [stackPoint]; linarith, by simp only [stackPoint]; linarith, h1, ?_⟩
      cases top <;> simp [stackPoint, h2, faceHeight]
      exact .inr (by ring)
    have hy : ∀ {g' f' : ℕ} (a : ArcIndex g' f'), (endPoint a b 0 : Space) 1 = 0 := fun a => by
      rw [← flatEnd_eq a b (by simp)]
      simp [flatEnd]
    rcases a with i | i
    · obtain ⟨e0, -, e2⟩ := abs_endPoint_lt (.inl i : ArcIndex h g) b (w := 0) (by simp)
      have e : KA (.inl i) (if b then 1 else 0, 0) =
          (endPoint (.inl i : ArcIndex h g) b 0 : Space) := by
        cases b
        exacts [(hA.2.2.1 _ 0 (by simp)).1, (hA.2.2.1 _ 0 (by simp)).2]
      refine key _ true ?_ ?_ ?_ <;> simp [stackTubes, e, upperHalf, e0, hy, e2, ArcIndex.isTop,
        faceHeight]
    · obtain ⟨e0, -, e2⟩ := abs_endPoint_lt (.inr i : ArcIndex g f) b (w := 0) (by simp)
      have e : KB (.inr i) (if b then 1 else 0, 0) =
          (endPoint (.inr i : ArcIndex g f) b 0 : Space) := by
        cases b
        exacts [(hB.2.2.1 _ 0 (by simp)).1, (hB.2.2.1 _ 0 (by simp)).2]
      refine key _ false ?_ ?_ ?_ <;> simp [stackTubes, e, lowerHalf, e0, hy, e2, ArcIndex.isTop,
        faceHeight]
      norm_num
  have hfol := fun x s hs => (D.follows x s hs).imp (·.1) (·.1)
  have hdom : ∀ (x : StackIndex h g f l k) (s : ℝ),
      Sum.elim (fun _ => s ∈ Icc (0 : ℝ) 1) (fun _ => s ∈ Ico (0 : ℝ) 1) x →
      (x, s, (0 : ℂ)) ∈ tubeParams := fun x s hs => ⟨by simp, hs⟩
  have hinj := injOn_stackPoints hA hB
  have hsp := stackPoint_injective hH.ne'
  have hmem : ∀ (x : Fin g ⊕ (Fin l ⊕ Fin k)) (s : ℝ),
      stackCurve SA.height (stackTubes KA JA KB JB (.inr x)) s ∈
        TangleB.openBox 2 (2 * SA.height) := fun x s => by
    refine stackPoint_mem_openBox hH ?_
    rw [D.tubes_fract x (by simp) s]
    exact stackPoint_mem_openCube hA hB
      (hdom (.inr x) _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩) fun a e => by simp at e
  let E : Fin (h + f) ≃ ArcIndex h f := finSumFinEquiv.symm
  let Ec : Fin (g + (l + k)) ≃ Fin g ⊕ (Fin l ⊕ Fin k) := (stackCircleEquiv g l k).symm
  refine ⟨{
    width := 2
    height := 2 * SA.height
    width_pos := two_pos
    height_pos := by linarith
    arc := fun i => stackCurve SA.height (stackTubes KA JA KB JB (.inl (E i)))
    circle := fun j => stackCurve SA.height (stackTubes KA JA KB JB (.inr (Ec j)))
    arc_contDiff := fun i => contDiff_stackCurve _ (D.contDiff_tubes _)
    circle_contDiff := fun j => contDiff_stackCurve _ (D.contDiff_tubes _)
    circle_periodic := fun j s =>
      congrArg (stackPoint SA.height) (D.tubes_periodic _ s 0 (by simp))
    arc_deriv_ne_zero := fun i t ht =>
      (hfol (.inl (E i)) t fun _ _ => ht).elim FollowsAt.ne_zero FollowsAt.ne_zero
    circle_deriv_ne_zero := fun j t =>
      (hfol (.inr (Ec j)) t fun _ e => by simp at e).elim FollowsAt.ne_zero FollowsAt.ne_zero
    arc_injective := fun i i' t ht t' ht' e => by
      have := hinj (hdom (.inl (E i)) t ht) (hdom (.inl (E i')) t' ht') (hsp e)
      simpa using this
    circle_injective := fun j j' t ht t' ht' e => by
      have := hinj (hdom (.inr (Ec j)) t ht) (hdom (.inr (Ec j')) t' ht') (hsp e)
      simpa using this
    arc_ne_circle := fun i j t ht t' e => by
      have e' := hsp e
      rw [D.tubes_fract _ (by simp) t'] at e'
      have := hinj (hdom (.inl (E i)) t ht)
        (hdom (.inr (Ec j)) _ ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩) e'
      simp at this
    arc_mem_openBox := fun i t ht => stackPoint_mem_openBox hH
      (stackPoint_mem_openCube hA hB (hdom (.inl (E i)) t (Ioo_subset_Icc_self ht))
        fun _ _ => ht)
    circle_mem_openBox := fun j t => hmem (Ec j) t
    arc_zero_mem := fun i => by simpa using hend (E i) false
    arc_one_mem := fun i => by simpa using hend (E i) true
    arcFrame := fun i => stackFrames SA SB (.inl (E i))
    circleFrame := fun j => stackFrames SA SB (.inr (Ec j))
    arcFrame_not_tangent := fun i t ht => (hfol (.inl (E i)) t fun _ _ => ht).elim
      FollowsAt.not_tangent FollowsAt.not_tangent
    arcFrame_zero := fun i => ?_
    arcFrame_one := fun i => ?_
    arcFrame_contDiff := fun i => D.contDiff_frames _
    circleFrame_not_tangent := fun j t => (hfol (.inr (Ec j)) t fun _ e => by simp at e).elim
      FollowsAt.not_tangent FollowsAt.not_tangent
    circleFrame_periodic := fun j => ?_
    circleFrame_contDiff := fun j => D.contDiff_frames _ },
    rfl, rfl, fun a => by simp [E], fun x => by simp [Ec]⟩
  · rcases E i with a | a
    exacts [SA.arcFrame_zero _, SB.arcFrame_zero _]
  · rcases E i with a | a
    exacts [SA.arcFrame_one _, SB.arcFrame_one _]
  · rcases Ec j with a | a | a
    exacts [fun s => periodicGlue_periodic _ _ s 0, SA.circleFrame_periodic a,
      SB.circleFrame_periodic a]

variable {S : FramedTangleB (h + f) (g + (l + k))}

omit D in
/-- The components of a stacked tangle. -/
theorem component (hS : IsStack SA.height KA JA KB JB SA SB S) :
    ∀ (x : StackIndex h g f l k) (s : ℝ), (∀ a, x = .inl a → s ∈ Icc (0 : ℝ) 1) →
      IsComponentAt S (stackCurve SA.height (stackTubes KA JA KB JB x)) (stackFrames SA SB x) s
  | .inl a, _, hs => .inl ⟨_, hs a rfl, (hS.2.2.1 a).1.symm, (hS.2.2.1 a).2.symm⟩
  | .inr x, _, _ => .inr ⟨_, (hS.2.2.2 x).1.symm, (hS.2.2.2 x).2.symm⟩

/-- Every point of the upper tangle, moved up, is on the stack. -/
theorem covers_left (hS : IsStack SA.height KA JA KB JB SA SB S) {γ ν : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hc : IsComponentAt SA γ ν t) :
    FollowsAt S 0 (γ t + (0, 0, SA.height)) (deriv γ t) (ν t) := by
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨e1, e2⟩ := D.upperCurve_arc a ht
    rcases a with a | a
    · exact ⟨_, _, t, component hS (.inl (.inl a)) t fun _ _ => ht, by rw [add_zero]; exact e1.symm,
        rfl, 1, one_pos, by rw [one_smul]; exact e2.symm⟩
    · obtain ⟨g1, g2⟩ := stackCurve_glue_left SA.height (D.continues a) (D.contDiff_upper _) ht 0
      refine ⟨_, _, t / 2 + ((0 : ℤ) : ℝ), component hS (.inr (.inl a)) _ fun _ e => by simp at e,
        by rw [add_zero]; exact (g1.trans e1).symm, ?_, 1 / 2, by norm_num, ?_⟩
      · exact ((endClamp_of_mem _ ht 0).symm.trans (congrArg _ (by ring_nf))).trans
          ((D.continuesFrame a).eventuallyEq_left ht 0 (0 : ℂ)).eq_of_nhds.symm
      · rw [← e2]
        exact (by rw [g2, smul_smul]; norm_num :
          deriv (stackCurve SA.height (upperHalf ∘ KA (.inr a))) t = (1 / 2 : ℝ) •
            deriv (stackCurve SA.height (periodicGlue (upperHalf ∘ KA (.inr a))
              (lowerHalf ∘ KB (.inl a)))) (t / 2 + ((0 : ℤ) : ℝ)))
  · obtain ⟨e1, e2, -⟩ := stackPiece_spec (T := SA.toTangleB) D.width_left 1
      (SA.circle_contDiff j) uniqueDiffOn_univ (D.tubes_left.2.1 j) (mem_univ t)
    rw [← upperHalf_eq_halfMap, show SA.height * (1 + 1) / 2 = SA.height by ring] at e1
    rw [← upperHalf_eq_halfMap] at e2
    exact ⟨_, _, t, component hS (.inr (.inr (.inl j))) t fun _ e => by simp at e,
      by rw [add_zero]; exact e1.symm, rfl, 1, one_pos, by rw [one_smul]; exact e2.symm⟩

/-- Every point of the lower tangle is on the stack. -/
theorem covers_right (hS : IsStack SA.height KA JA KB JB SA SB S) {γ ν : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hc : IsComponentAt SB γ ν t) : FollowsAt S 0 (γ t) (deriv γ t) (ν t) := by
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨e1, e2⟩ := D.lowerCurve_arc a ht
    rcases a with a | a
    · obtain ⟨g1, g2⟩ := stackCurve_glue_right SA.height (D.continues a) (D.contDiff_lower _) ht 0
      refine ⟨_, _, (t + 1) / 2 + ((0 : ℤ) : ℝ),
        component hS (.inr (.inl a)) _ fun _ e => by simp at e,
        by rw [add_zero]; exact (g1.trans e1).symm, ?_, 1 / 2, by norm_num, ?_⟩
      · exact ((endClamp_of_mem _ ht 0).symm.trans (congrArg _ (by ring_nf))).trans
          ((D.continuesFrame a).eventuallyEq_right ht 0 (0 : ℂ)).eq_of_nhds.symm
      · rw [← e2]
        exact (by rw [g2, smul_smul]; norm_num :
          deriv (stackCurve SA.height (lowerHalf ∘ KB (.inl a))) t = (1 / 2 : ℝ) •
            deriv (stackCurve SA.height (periodicGlue (upperHalf ∘ KA (.inr a))
              (lowerHalf ∘ KB (.inl a)))) ((t + 1) / 2 + ((0 : ℤ) : ℝ)))
    · exact ⟨_, _, t, component hS (.inl (.inr a)) t fun _ _ => ht,
        by rw [add_zero]; exact e1.symm, rfl, 1, one_pos, by rw [one_smul]; exact e2.symm⟩
  · obtain ⟨e1, e2, -⟩ := stackPiece_spec (T := SB.toTangleB) D.width_right (-1)
      (SB.circle_contDiff j) uniqueDiffOn_univ (D.tubes_right.2.1 j) (mem_univ t)
    rw [← lowerHalf_eq_halfMap, D.height_eq, show SA.height * (-1 + 1) / 2 = 0 by ring,
      Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero] at e1
    rw [← lowerHalf_eq_halfMap, D.height_eq] at e2
    exact ⟨_, _, t, component hS (.inr (.inr (.inr j))) t fun _ e => by simp at e,
      by rw [add_zero]; exact e1.symm, rfl, 1, one_pos, by rw [one_smul]; exact e2.symm⟩

/-- **The stack follows the two tangles at each of its points.** -/
theorem follows_of_isStack (hS : IsStack SA.height KA JA KB JB SA SB S)
    {γ ν : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hc : IsComponentAt S γ ν t) :
    FollowsAt SA (0, 0, SA.height) (γ t) (deriv γ t) (ν t) ∨
      FollowsAt SB 0 (γ t) (deriv γ t) (ν t) := by
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [(hS.2.2.1 a).1, (hS.2.2.1 a).2]
    exact (D.follows (.inl a) t fun _ _ => ht).imp (·.1) (·.1)
  · obtain ⟨x, rfl⟩ := (stackCircleEquiv g l k).surjective j
    rw [(hS.2.2.2 x).1, (hS.2.2.2 x).2]
    exact (D.follows (.inr x) t fun _ e => by simp at e).imp (·.1) (·.1)

omit D in
theorem exists_componentAt {n m : ℕ} {T : FramedTangleB n m} {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T.toTangleB.orientedCarrier) :
    ∃ γ ν t, IsComponentAt T γ ν t ∧ ∃ r : ℝ, 0 < r ∧ q = (γ t, r • deriv γ t) := by
  rcases hq with ⟨i, t, ht, r, hr, e⟩ | ⟨j, t, r, hr, e⟩
  exacts [⟨_, _, t, .inl ⟨i, ht, rfl, rfl⟩, r, hr, e⟩, ⟨_, _, t, .inr ⟨j, rfl, rfl⟩, r, hr, e⟩]

omit D in
theorem exists_componentAt_framing {n m : ℕ} {T : FramedTangleB n m}
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) :
    ∃ γ ν t, IsComponentAt T γ ν t ∧ q = (γ t, ν t) := by
  rcases hq with ⟨i, t, ht, e⟩ | ⟨j, t, e⟩
  exacts [⟨_, _, t, .inl ⟨i, ht, rfl, rfl⟩, e⟩, ⟨_, _, t, .inr ⟨j, rfl, rfl⟩, e⟩]

omit D in
/-- An arc reaches a face of the box only at an end, and there only the face of its kind. -/
theorem exists_end_of_height {a b c : ℕ} {T : FramedTangleB (a + b) c} {K}
    {J : Fin c → ℝ × ℂ → Space} (hT : AreTubesOf T K J) {i : Fin (a + b)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (top : Bool)
    (hz : (T.arc i t).2.2 = if top then T.height else 0) :
    ∃ x : ArcIndex a b, i = finSumFinEquiv x ∧ ArcIndex.isTop x = top ∧ (t = 0 ∨ t = 1) := by
  have hh := T.height_pos
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  have he : t = 0 ∨ t = 1 := by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨-, -, -, -, h1, h2⟩ :=
      T.arc_mem_openBox _ t ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩
    cases top <;> simp at hz <;> linarith
  refine ⟨x, rfl, ?_, he⟩
  have hk : K x (t, 0) = boxToCube T.toTangleB (T.arc (finSumFinEquiv x) t) := ((hT.1 x).2 t ht).1
  obtain ⟨b', hb⟩ : ∃ b' : Bool, K x (t, 0) = (endPoint x b' 0 : Space) := by
    rcases he with rfl | rfl
    exacts [⟨false, (hT.2.2.1 x 0 (by simp)).1⟩, ⟨true, (hT.2.2.1 x 0 (by simp)).2⟩]
  have e2 := (abs_endPoint_lt x b' (w := 0) (by simp)).2.2
  rw [← hb, hk] at e2
  simp only [boxToCube, Matrix.cons_val, hz] at e2
  revert e2
  cases top <;> cases ArcIndex.isTop x <;> simp [faceHeight, hh.ne']
  norm_num

/-- **The stack is a product of the two tangles.** -/
theorem isProduct (hS : IsStack SA.height KA JA KB JB SA SB S) : SA.IsProduct SB S := by
  have hid : ∀ (s : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))), (fun q => (q.1 + 0, q.2)) '' s = s :=
    fun s => by simp
  refine ⟨⟨D.width_left.trans D.width_right.symm, hS.1.trans D.width_right.symm,
    by rw [hS.2.1, D.height_eq]; ring, fun x v => ⟨fun hv => ?_, fun hv => ?_⟩, ?_⟩, ?_⟩
  · rcases hv with ⟨i, t, ht, r, hr, e⟩ | ⟨j, t, r, hr, e⟩
    · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
      dsimp only at e1
      obtain ⟨a, rfl, hz, he⟩ := exists_end_of_height (i := i) D.tubes_left ht
        false (by simp [← e1])
      rcases a with a | a
      · simp [ArcIndex.isTop] at hz
      · obtain ⟨s1, s2⟩ := D.seam a he
        refine .inl ⟨finSumFinEquiv (.inl a), 1 - t, ?_, r, hr, ?_⟩
        · rcases he with rfl | rfl <;> simp
        · rw [← s1, ← e1, ← s2]
          simp [D.height_eq]
    · obtain ⟨e1, -⟩ := Prod.ext_iff.1 e
      have h2 := (SA.circle_mem_openBox j t).2.2.2.2.1
      simp [show SA.circle j t = (x, 0, 0) from e1.symm] at h2
  · rcases hv with ⟨i, t, ht, r, hr, e⟩ | ⟨j, t, r, hr, e⟩
    · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
      dsimp only at e1
      obtain ⟨a, rfl, hz, he⟩ := exists_end_of_height (i := i) D.tubes_right ht
        true (by simp [← e1])
      rcases a with a | a
      · have he' : 1 - t = 0 ∨ 1 - t = 1 := by rcases he with rfl | rfl <;> norm_num
        obtain ⟨s1, s2⟩ := D.seam a he'
        rw [sub_sub_cancel, ← e1] at s1
        rw [sub_sub_cancel] at s2
        refine .inl ⟨finSumFinEquiv (.inr a), 1 - t, ?_, r, hr, ?_⟩
        · rcases he with rfl | rfl <;> simp
        · have e3 : SA.arc (finSumFinEquiv (.inr a)) (1 - t) = (x, 0, 0) := by
            rw [eq_sub_of_add_eq s1]
            simp [D.height_eq, Prod.ext_iff]
          rw [e3, s2]
      · simp [ArcIndex.isTop] at hz
    · obtain ⟨e1, -⟩ := Prod.ext_iff.1 e
      have h2 := (SB.circle_mem_openBox j t).2.2.2.2.2
      simp [show SB.circle j t = (x, 0, SB.height) from e1.symm] at h2
  · rw [D.height_eq]
    refine Subset.antisymm (fun q hq => ?_) (union_subset (fun q hq => ?_) ?_)
    · obtain ⟨γ, ν, t, hc, r, hr, rfl⟩ := exists_componentAt hq
      rcases D.follows_of_isStack hS hc with hf | hf
      · exact .inr (hf.mem_orientedCarrier hr)
      · exact .inl ((hid _).subset (hf.mem_orientedCarrier hr))
    · obtain ⟨γ, ν, t, hc, r, hr, rfl⟩ := exists_componentAt hq
      exact (hid _).subset ((D.covers_right hS hc).mem_orientedCarrier hr)
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨γ, ν, t, hc, r, hr, rfl⟩ := exists_componentAt hq
      exact (hid _).subset ((D.covers_left hS hc).mem_orientedCarrier hr)
  · rw [D.height_eq]
    refine Subset.antisymm (fun q hq => ?_) (union_subset (fun q hq => ?_) ?_)
    · obtain ⟨γ, ν, t, hc, rfl⟩ := exists_componentAt_framing hq
      rcases D.follows_of_isStack hS hc with hf | hf
      · exact .inr hf.mem_framing
      · exact .inl ((hid _).subset hf.mem_framing)
    · obtain ⟨γ, ν, t, hc, rfl⟩ := exists_componentAt_framing hq
      exact (hid _).subset (D.covers_right hS hc).mem_framing
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨γ, ν, t, hc, rfl⟩ := exists_componentAt_framing hq
      exact (hid _).subset (D.covers_left hS hc).mem_framing

end StackData

end FiniteTypeFoundations

end
