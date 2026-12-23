import Canon.HigherFusion.Ribbon.Proofs.EndsBlocks
import Canon.HigherFusion.Ribbon.Proofs.EndsMotion
import Canon.HigherFusion.Ribbon.Proofs.EndsTensor

/-!
# Stacking families with straightened ends

Two configurations squeezed into the lower and the upper half of the square are stacked.  The lower
one slides to the left and the upper one to the right, and then both stretch: this moves the stack
to the juxtaposition.  For straightenings preceded by this motion a family that keeps away from the
middle plane has as class the tensor product of the classes of its halves.

## Main definitions

* `HigherFusion.Ribbon.stackMoves`, `HigherFusion.Ribbon.PointConfig.stack`,
  `HigherFusion.Ribbon.Straightening.stack`.

## Main results

* `HigherFusion.Ribbon.isMotion_stackMoves`, `HigherFusion.Ribbon.Straightening.word_stack`.
* `HigherFusion.Ribbon.IsEndsClass.eq_stack`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- How far the blocks have slid apart. -/
def slideAmount (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u)

/-- How far the blocks have stretched: nothing before they have slid apart. -/
def stretchAmount (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u - 1)

/-- The factors of both blocks on the way from a stack to a juxtaposition. -/
def stackScale (u : ℝ) : ℝ × ℝ :=
  (1 - slideAmount u / 2, (1 + stretchAmount u) / 2)

/-- The amounts are smooth and lie between zero and one. -/
theorem slide_stretch_spec :
    (ContDiff ℝ ∞ slideAmount ∧ ContDiff ℝ ∞ stretchAmount) ∧
      ∀ u, slideAmount u ∈ Icc (0 : ℝ) 1 ∧ stretchAmount u ∈ Icc (0 : ℝ) 1 ∧
        (stretchAmount u = 0 ∨ slideAmount u = 1) := by
  refine ⟨⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)⟩,
    fun u => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩⟩
  rcases le_or_gt (2 * u) 1 with h | h
  · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact .inr (Real.smoothTransition.one_of_one_le h.le)

/-- The factors are smooth and positive. -/
theorem stackScale_spec :
    ContDiff ℝ ∞ stackScale ∧ ∀ u, 0 < (stackScale u).1 ∧ 0 < (stackScale u).2 := by
  obtain ⟨⟨h₁, h₂⟩, h⟩ := slide_stretch_spec
  exact ⟨(contDiff_const.sub (h₁.div_const _)).prodMk ((contDiff_const.add h₂).div_const _),
    fun u => ⟨by simp only [stackScale]; linarith [(h u).1.2],
      by simp only [stackScale]; linarith [(h u).2.1.1]⟩⟩

/-- The block of the lower configuration at the places `e`. -/
def lowerBlock (e : ℝ → ℝ) (he : ContDiff ℝ ∞ e) : BlockMove where
  shift u := (0, -((1 - stretchAmount (e u)) / 2))
  scale u := stackScale (e u)
  smooth_shift := contDiff_const.prodMk
    (((contDiff_const.sub (slide_stretch_spec.1.2.comp he)).div_const _).neg)
  smooth_scale := stackScale_spec.1.comp he
  scale_pos _ := stackScale_spec.2 _

/-- The block of the upper configuration at the places `e`. -/
def upperBlock (e : ℝ → ℝ) (he : ContDiff ℝ ∞ e) : BlockMove where
  shift u := (slideAmount (e u) / 2, (1 - stretchAmount (e u)) / 2)
  scale u := stackScale (e u)
  smooth_shift := ((slide_stretch_spec.1.1.comp he).div_const _).prodMk
    ((contDiff_const.sub (slide_stretch_spec.1.2.comp he)).div_const _)
  smooth_scale := stackScale_spec.1.comp he
  scale_pos _ := stackScale_spec.2 _

variable {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e)

/-- The two blocks stay in the square and apart. -/
theorem stackBlocks_spec (u : ℝ) {p q : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    (lowerBlock e he).apply u p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      (upperBlock e he).apply u q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      (lowerBlock e he).apply u p ≠ (upperBlock e he).apply u q := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, h⟩ := slide_stretch_spec.2 (e u)
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := hp
  obtain ⟨⟨q0, q1⟩, q2, q3⟩ := hq
  simp only [BlockMove.apply, lowerBlock, upperBlock, stackScale, mem_prod, mem_Ioo]
  refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩,
    ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, fun hpq => ?_⟩
  rw [Prod.mk.injEq] at hpq
  rcases h with h | h
  · rw [h] at hpq
    linarith [hpq.2]
  · rw [h] at hpq
    linarith [hpq.1]

variable {m n m' n' : ℕ} (P : PointConfig m) (Q : PointConfig n)

/-- The first configuration below and the second above, moving to the juxtaposition. -/
def stackMoves : EndMoves (m + n) where
  point i q := Fin.addCases (motive := fun _ => ℝ × ℝ)
    (fun i => (lowerBlock id contDiff_id).apply q.2 (P.point i))
    (fun j => (upperBlock id contDiff_id).apply q.2 (Q.point j)) i
  frame i q := Fin.addCases (motive := fun _ => ℝ × ℝ)
    (fun i => ((stackScale q.2).1 * (P.frame i).1, (stackScale q.2).2 * (P.frame i).2))
    (fun j => ((stackScale q.2).1 * (Q.frame j).1, (stackScale q.2).2 * (Q.frame j).2)) i
  speed i u := (stackScale u).2 * Fin.addCases (motive := fun _ => ℝ) P.speed Q.speed i
  point_contDiff i := by
    have h : ∀ (A : BlockMove) (p : ℝ × ℝ), ContDiff ℝ ∞ fun q : ℝ × ℝ => A.apply q.2 p :=
      fun A p => ((A.smooth_shift.comp contDiff_snd).fst.add
        ((A.smooth_scale.comp contDiff_snd).fst.mul contDiff_const)).prodMk
        ((A.smooth_shift.comp contDiff_snd).snd.add
          ((A.smooth_scale.comp contDiff_snd).snd.mul contDiff_const))
    induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
      exact h _ _
  frame_continuous i := by
    have h := stackScale_spec.1.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
    induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
      exact (h.fst.mul continuous_const).prodMk (h.snd.mul continuous_const)
  speed_continuous _ := stackScale_spec.1.continuous.snd.mul continuous_const
  frame_ne i q := by
    obtain ⟨h1, h2⟩ := stackScale_spec.2 q.2
    induction i using Fin.addCases with
    | left i =>
      simpa [Prod.ext_iff, h1.ne', h2.ne'] using P.frame_ne i
    | right j =>
      simpa [Prod.ext_iff, h1.ne', h2.ne'] using Q.frame_ne j
  speed_ne i u := by
    refine mul_ne_zero (stackScale_spec.2 u).2.ne' ?_
    induction i using Fin.addCases with
    | left i => simpa using P.speed_ne i
    | right j => simpa using Q.speed_ne j
  point_injective q i j h := by
    have hne : ∀ i j, (lowerBlock id contDiff_id).apply q.2 (P.point i) ≠
        (upperBlock id contDiff_id).apply q.2 (Q.point j) := fun i j =>
      (stackBlocks_spec contDiff_id q.2 (mk_mem_prod (P.point_mem i).1 (P.point_mem i).2)
        (mk_mem_prod (Q.point_mem j).1 (Q.point_mem j).2)).2.2
    have inj : ∀ A : BlockMove, Injective (A.apply q.2) := fun A =>
      LeftInverse.injective (g := A.back q.2) (A.back_apply q.2)
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at h
        rw [P.point_injective (inj _ h)]
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (hne i j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (hne j i)
      | right j =>
        simp only [Fin.addCases_right] at h
        rw [Q.point_injective (inj _ h)]
  point_mem i q := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact mem_prod.1 (stackBlocks_spec contDiff_id q.2
        (mk_mem_prod (P.point_mem i).1 (P.point_mem i).2)
        (mk_mem_prod (P.point_mem i).1 (P.point_mem i).2)).1
    | right j =>
      simp only [Fin.addCases_right]
      exact mem_prod.1 (stackBlocks_spec contDiff_id q.2
        (mk_mem_prod (Q.point_mem j).1 (Q.point_mem j).2)
        (mk_mem_prod (Q.point_mem j).1 (Q.point_mem j).2)).2.1

/-- The first configuration in the lower half and the second in the upper half. -/
def PointConfig.stack : PointConfig (m + n) where
  point i := (stackMoves P Q).point i (0, 0)
  frame i := (stackMoves P Q).frame i (0, 0)
  speed i := (stackMoves P Q).speed i 0
  point_injective := (stackMoves P Q).point_injective _
  point_mem i := (stackMoves P Q).point_mem i _
  frame_ne i := (stackMoves P Q).frame_ne i _
  speed_ne i := (stackMoves P Q).speed_ne i _

/-- The blocks move the stack to the juxtaposition. -/
theorem isMotion_stackMoves : IsMotion (stackMoves P Q) (P.stack Q) (P.juxtapose Q) := by
  have h1 : slideAmount 1 = 1 ∧ stretchAmount 1 = 1 :=
    ⟨Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)⟩
  refine ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun i h => ?_, fun _ => rfl,
    fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      simp [stackMoves, PointConfig.juxtapose, BlockMove.apply, lowerBlock, halfPoint, stackScale,
        h1]
      constructor <;> ring
    | right j =>
      simp [stackMoves, PointConfig.juxtapose, BlockMove.apply, upperBlock, halfPoint, stackScale,
        h1]
      constructor <;> ring
  · induction i using Fin.addCases <;> simp [stackMoves, PointConfig.juxtapose, stackScale, h1]

variable {P Q} {P' : PointConfig m'} {Q' : PointConfig n'} {S : Straightening P}
  {T : Straightening Q} {S' : Straightening P'} {T' : Straightening Q'}

/-- The straightening of a stack: the motion to the juxtaposition and then both straightenings. -/
def Straightening.stack (S : Straightening P) (T : Straightening Q) :
    Straightening (P.stack Q) :=
  (S.juxtapose T).precede (isMotion_stackMoves P Q)

/-- Its word is the concatenation of the two words. -/
theorem Straightening.word_stack (S : Straightening P) (T : Straightening Q) :
    (S.stack T).word = S.word ++ T.word :=
  ((S.juxtapose T).word_precede (isMotion_stackMoves P Q)).trans (S.word_juxtapose T)

/-! ### The family of the blocks -/

/-- The points of the square. -/
def squareSet : Set (EuclideanThree × ℝ) :=
  {y | (toBox y.1).1 ∈ Ioo (0 : ℝ) 1 ∧ (toBox y.1).2.1 ∈ Ioo (-1 : ℝ) 1}

/-- A member of each of two families, in the two blocks. -/
def blockFamily (M₁ M₂ : Set (EuclideanThree × ℝ)) (u₁ u₂ : ℝ) : Set (EuclideanThree × ℝ) :=
  (lowerBlock e he).family (fun _ => u₁) M₁ ∪ (upperBlock e he).family (fun _ => u₂) M₂

open Classical in
/-- A tangent field of the blocks, with the speeds scaled like the second coordinate, or a
framing. -/
def blockField (c : ℝ → ℝ) (f₁ f₂ : EuclideanThree × ℝ → EuclideanThree) (u₁ u₂ : ℝ)
    (y : EuclideanThree × ℝ) : EuclideanThree :=
  if y ∈ (lowerBlock e he).pre (fun _ => u₁) ⁻¹' squareSet then
    (lowerBlock e he).pushField (fun _ => u₁) c f₁ y
  else (upperBlock e he).pushField (fun _ => u₂) c f₂ y

variable {M₁ M₂ : Set (EuclideanThree × ℝ)} {v₁ ν₁ v₂ ν₂ : EuclideanThree × ℝ → EuclideanThree}
  {u₁ u₂ : ℝ}

/-- The blocks at a value depend only on their place there. -/
theorem mem_blockFamily_congr {e' : ℝ → ℝ} (he' : ContDiff ℝ ∞ e') {u : ℝ} (h : e u = e' u)
    (x : EuclideanThree) :
    (x, u) ∈ blockFamily he M₁ M₂ u₁ u₂ ↔ (x, u) ∈ blockFamily he' M₁ M₂ u₁ u₂ := by
  simp only [blockFamily, BlockMove.family, mem_union, mem_preimage, BlockMove.pre, BlockMove.back,
    lowerBlock, upperBlock, h]

/-- The fields of the blocks at a value depend only on their place there. -/
theorem blockField_congr {e' c c' : ℝ → ℝ} (he' : ContDiff ℝ ∞ e') {u : ℝ} (h : e u = e' u)
    (hc : c u = c' u) (f₁ f₂ : EuclideanThree × ℝ → EuclideanThree) (x : EuclideanThree) :
    blockField he c f₁ f₂ u₁ u₂ (x, u) = blockField he' c' f₁ f₂ u₁ u₂ (x, u) := by
  have hm : (x, u) ∈ (lowerBlock e he).pre (fun _ => u₁) ⁻¹' squareSet ↔
      (x, u) ∈ (lowerBlock e' he').pre (fun _ => u₁) ⁻¹' squareSet := by
    simp only [mem_preimage, BlockMove.pre, BlockMove.back, lowerBlock, h]
  classical
  refine if_congr hm ?_ ?_ <;>
    simp only [BlockMove.pushField, BlockMove.pre, BlockMove.stretch, BlockMove.back, lowerBlock,
      upperBlock, h, hc]

/-- The points of the lower block are not in the upper block. -/
theorem disjoint_blocks : Disjoint ((lowerBlock e he).pre (fun _ => u₁) ⁻¹' squareSet)
    ((upperBlock e he).pre (fun _ => u₂) ⁻¹' squareSet) := by
  refine Set.disjoint_left.2 fun y hl hr => ?_
  simp only [squareSet, mem_preimage, mem_ofPred_eq, BlockMove.pre,
    toBox.apply_symm_apply] at hl hr
  refine (stackBlocks_spec he y.2 (p := (lowerBlock e he).back y.2 ((toBox y.1).1, (toBox y.1).2.1))
    (q := (upperBlock e he).back y.2 ((toBox y.1).1, (toBox y.1).2.1)) ⟨hl.1, hl.2⟩
    ⟨hr.1, hr.2⟩).2.2 ?_
  rw [BlockMove.apply_back, BlockMove.apply_back]

/-- The blocks of two families are a family. -/
theorem isRawFamily_blockFamily (h₁ : IsRawFamily M₁ v₁ ν₁) (h₂ : IsRawFamily M₂ v₂ ν₂) :
    IsRawFamily (blockFamily he M₁ M₂ u₁ u₂)
      (blockField he (fun u => (stackScale (e u)).2) v₁ v₂ u₁ u₂)
      (blockField he (fun _ => 1) ν₁ ν₂ u₁ u₂) := by
  have hc : Continuous fun u => (stackScale (e u)).2 :=
    (stackScale_spec.1.continuous.comp he.continuous).snd
  have hopen : ∀ (A : BlockMove) (w : ℝ), IsOpen (A.pre (fun _ => w) ⁻¹' squareSet) := fun A w =>
    ((isOpen_Ioo.preimage (continuous_fst.comp (toBox.continuous.comp continuous_fst))).inter
      (isOpen_Ioo.preimage (continuous_fst.comp (continuous_snd.comp
        (toBox.continuous.comp continuous_fst))))).preimage
        (A.contDiff_pre contDiff_const).continuous
  have hA := (lowerBlock e he).isRawFamily (g := fun _ => u₁) h₁ contDiff_const hc
    (fun u => (stackScale_spec.2 _).2.ne') fun u p hp => (stackBlocks_spec he u hp hp).1
  have hB := (upperBlock e he).isRawFamily (g := fun _ => u₂) h₂ contDiff_const hc
    (fun u => (stackScale_spec.2 _).2.ne') fun u p hp => (stackBlocks_spec he u hp hp).2.1
  classical
  exact hA.union hB (hopen _ u₁) (hopen _ u₂) (disjoint_blocks he)
    (fun y hy => h₁.inside _ hy) fun y hy => h₂.inside _ hy

/-- **Blocks of vertical lines.**  Where the two families are the vertical lines over two
configurations, the blocks are the lines over the moving stack. -/
theorem blockFamily_lines {J : Set ℝ} (hP : P.IsAlong J M₁ v₁ ν₁) (hQ : Q.IsAlong J M₂ v₂ ν₂)
    {y : EuclideanThree × ℝ} (hy : height y.1 ∈ J) :
    (y ∈ blockFamily he M₁ M₂ u₁ u₂ ↔
      ∃ i, y.1 = ((stackMoves P Q).lift i (height y.1, e y.2)).1) ∧
    ∀ i, y.1 = ((stackMoves P Q).lift i (height y.1, e y.2)).1 →
      blockField he (fun u => (stackScale (e u)).2) v₁ v₂ u₁ u₂ y =
          (stackMoves P Q).speed i (e y.2) • toBox.symm (0, 0, 1) ∧
        blockField he (fun _ => 1) ν₁ ν₂ u₁ u₂ y =
          toBox.symm (((stackMoves P Q).frame i (height y.1, e y.2)).1,
            ((stackMoves P Q).frame i (height y.1, e y.2)).2, 0) := by
  -- one block
  have one : ∀ (A : BlockMove) {k : ℕ} (R : PointConfig k) {N : Set (EuclideanThree × ℝ)}
      {v ν : EuclideanThree × ℝ → EuclideanThree} (w : ℝ), R.IsAlong J N v ν →
      (y ∈ A.family (fun _ => w) N ↔
        ∃ i, y.1 = toBox.symm ((A.apply y.2 (R.point i)).1, (A.apply y.2 (R.point i)).2,
          height y.1)) ∧
      ∀ i, y.1 = toBox.symm ((A.apply y.2 (R.point i)).1, (A.apply y.2 (R.point i)).2,
          height y.1) →
        A.pre (fun _ => w) y ∈ squareSet ∧
        (∀ c : ℝ → ℝ, A.pushField (fun _ => w) c v y =
          (c y.2 * R.speed i) • toBox.symm (0, 0, 1)) ∧
        A.pushField (fun _ => w) (fun _ => 1) ν y =
          toBox.symm ((A.scale y.2).1 * (R.frame i).1, (A.scale y.2).2 * (R.frame i).2, 0) := by
    intro A k R N v ν w hR
    have hpre : height (A.pre (fun _ => w) y).1 ∈ J := by rwa [A.height_pre]
    have back : ∀ i, (A.pre (fun _ => w) y).1 = R.above i (height (A.pre (fun _ => w) y).1) ↔
        y.1 = toBox.symm ((A.apply y.2 (R.point i)).1, (A.apply y.2 (R.point i)).2,
          height y.1) := by
      intro i
      rw [A.height_pre]
      simp only [BlockMove.pre, PointConfig.above, toBox.symm.injective.eq_iff, Prod.mk.injEq,
        and_true]
      constructor
      · rintro ⟨a, b⟩
        refine toBox.injective ?_
        rw [toBox.apply_symm_apply, ← Prod.ext (x := A.back y.2 _) a b, A.apply_back]
        exact Prod.ext rfl (Prod.ext rfl (toBox_snd_snd _))
      · intro h
        have h' := congrArg toBox h
        rw [toBox.apply_symm_apply] at h'
        rw [h']
        simp [A.back_apply]
    refine ⟨(hR.1 _ hpre).trans (exists_congr back), fun i hi => ?_⟩
    have hi' := (back i).2 hi
    have hmem : A.pre (fun _ => w) y ∈ N := (hR.1 _ hpre).2 ⟨i, hi'⟩
    obtain ⟨e1, e2⟩ := hR.2 _ hmem hpre i hi'
    refine ⟨?_, fun c => ?_, ?_⟩
    · rw [squareSet, mem_ofPred_eq, hi', PointConfig.above, toBox.apply_symm_apply]
      exact R.point_mem i
    · simp only [BlockMove.pushField, e1, BlockMove.stretch, map_smul, toBox.apply_symm_apply,
        Prod.smul_fst, Prod.smul_snd, mul_zero, ← toBox_snd_snd, smul_eq_mul, mul_one]
      rw [mul_smul, show toBox.symm ((0 : ℝ), (0 : ℝ), R.speed i) =
        R.speed i • toBox.symm (0, 0, 1) by simp [← map_smul]]
    · simp only [BlockMove.pushField, e2, BlockMove.stretch, toBox.apply_symm_apply, one_smul,
        ← toBox_snd_snd]
  obtain ⟨mA, fA⟩ := one (lowerBlock e he) P u₁ hP
  obtain ⟨mB, fB⟩ := one (upperBlock e he) Q u₂ hQ
  have hl : ∀ i, ((stackMoves P Q).lift (Fin.castAdd n i) (height y.1, e y.2)).1 =
      toBox.symm (((lowerBlock e he).apply y.2 (P.point i)).1,
        ((lowerBlock e he).apply y.2 (P.point i)).2, height y.1) := fun i => by
    simp [stackMoves, EndMoves.lift, BlockMove.apply, lowerBlock]
  have hr : ∀ j, ((stackMoves P Q).lift (Fin.natAdd m j) (height y.1, e y.2)).1 =
      toBox.symm (((upperBlock e he).apply y.2 (Q.point j)).1,
        ((upperBlock e he).apply y.2 (Q.point j)).2, height y.1) := fun j => by
    simp [stackMoves, EndMoves.lift, BlockMove.apply, upperBlock]
  refine ⟨(or_congr mA mB).trans ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd n i, hi.trans (hl i).symm⟩
    · exact ⟨Fin.natAdd m j, hj.trans (hr j).symm⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, hi.trans (hl i)⟩
    | right j => exact .inr ⟨j, hi.trans (hr j)⟩
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨hs, hv, hν⟩ := fA i (hi.trans (hl i))
      have hs' : y ∈ (lowerBlock e he).pre (fun _ => u₁) ⁻¹' squareSet := hs
      constructor
      · rw [blockField, if_pos hs', hv]
        simp [stackMoves]
      · rw [blockField, if_pos hs', hν]
        simp [stackMoves, lowerBlock]
    | right j =>
      obtain ⟨hs, hv, hν⟩ := fB j (hi.trans (hr j))
      have hn : ¬ y ∈ (lowerBlock e he).pre (fun _ => u₁) ⁻¹' squareSet :=
        fun h => (disjoint_blocks he (u₁ := u₁) (u₂ := u₂)).notMem_of_mem_left h hs
      constructor
      · rw [blockField, if_neg hn, hv]
        simp [stackMoves]
      · rw [blockField, if_neg hn, hν]
        simp [stackMoves, upperBlock]

/-- Blocks at a fixed place of vertical lines are the vertical lines over that place of the
moving stack. -/
theorem isAlong_blockFamily {c : ℝ} {J : Set ℝ} (hP : P.IsAlong J M₁ v₁ ν₁)
    (hQ : Q.IsAlong J M₂ v₂ ν₂) {R : PointConfig (m + n)}
    (hR : ∀ i, R.point i = (stackMoves P Q).point i (0, c) ∧
      R.frame i = (stackMoves P Q).frame i (0, c) ∧ R.speed i = (stackMoves P Q).speed i c) :
    R.IsAlong J (blockFamily (contDiff_const (c := c)) M₁ M₂ u₁ u₂)
      (blockField (contDiff_const (c := c)) (fun _ => (stackScale c).2) v₁ v₂ u₁ u₂)
      (blockField (contDiff_const (c := c)) (fun _ => 1) ν₁ ν₂ u₁ u₂) := by
  have hl : ∀ i h, ((stackMoves P Q).lift i (h, c)).1 = R.above i h := fun i h => by
    simp only [EndMoves.lift, PointConfig.above, (hR i).1]
    rfl
  refine ⟨fun y hy => ?_, fun y _ hh i hi => ?_⟩
  · rw [(blockFamily_lines contDiff_const hP hQ hy).1]
    simp only [hl]
  · obtain ⟨e1, e2⟩ := (blockFamily_lines (contDiff_const (c := c)) (u₁ := u₁) (u₂ := u₂) hP hQ
      hh).2 i (hi.trans (hl i _).symm)
    rw [(hR i).2.2, (hR i).2.1]
    exact ⟨e1, e2⟩

/-- **Stacking.**  A member between stacked straightenings that consists of two members squeezed
into the lower and the upper half has as class the tensor product of their classes. -/
theorem IsEndsClass.eq_stack {M : Set (EuclideanThree × ℝ)}
    {v ν : EuclideanThree × ℝ → EuclideanThree} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {f : FramedHom (S.stack T).word (S'.stack T').word}
    (hf : IsEndsClass M v ν (S.stack T) (S'.stack T') u f) {f₁ : FramedHom S.word S'.word}
    (h₁ : IsEndsClass M₁ v₁ ν₁ S S' u₁ f₁) {f₂ : FramedHom T.word T'.word}
    (h₂ : IsEndsClass M₂ v₂ ν₂ T T' u₂ f₂)
    (hmem : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      ((x, u) ∈ M ↔ (x, 0) ∈ blockFamily contDiff_id M₁ M₂ u₁ u₂))
    (hfield : ∀ x, (x, 0) ∈ blockFamily contDiff_id M₁ M₂ u₁ u₂ →
      height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧ v (x, u) =
          c • blockField contDiff_id (fun w => (stackScale w).2) v₁ v₂ u₁ u₂ (x, 0)) ∧
        ∃ s : ℝ, ν (x, u) = blockField contDiff_id (fun _ => 1) ν₁ ν₂ u₁ u₂ (x, 0) +
          s • blockField contDiff_id (fun w => (stackScale w).2) v₁ v₂ u₁ u₂ (x, 0)) :
    HEq f (FramedHom.tensor f₁ f₂) := by
  set N := blockFamily contDiff_id M₁ M₂ u₁ u₂
  set vN := blockField contDiff_id (fun w => (stackScale w).2) v₁ v₂ u₁ u₂
  set νN := blockField contDiff_id (fun _ => (1 : ℝ)) ν₁ ν₂ u₁ u₂
  have hN : IsRawFamily N vN νN :=
    isRawFamily_blockFamily contDiff_id h₁.1.toIsRawFamily h₂.1.toIsRawFamily
  -- the ends of the moving blocks
  have hends : ∀ {k l : ℕ} (R : PointConfig k) (U : PointConfig l) {J : Set ℝ} {a b : ℝ},
      Ioo a b ⊆ J → R.IsAlong J M₁ v₁ ν₁ → U.IsAlong J M₂ v₂ ν₂ →
      N ∩ {y | height y.1 ∈ Ioo a b} = (stackMoves R U).graphSet (Ioo a b) ∧
      ∀ y ∈ N, height y.1 ∈ Ioo a b →
        (stackMoves R U).field (stackMoves R U).velocity y = vN y ∧
          (stackMoves R U).field (stackMoves R U).normalVector y = νN y := by
    intro k l R U J a b hsub hR hU
    have hlift : ∀ i (y : EuclideanThree × ℝ),
        ((stackMoves R U).lift i (height y.1, y.2)).2 = y.2 := fun _ _ => rfl
    refine ⟨Set.ext fun y => ⟨fun ⟨hy, hh⟩ => ?_, fun ⟨hh, i, hi⟩ => ?_⟩, fun y hy hh => ?_⟩
    · obtain ⟨i, hi⟩ := (blockFamily_lines contDiff_id hR hU (hsub hh)).1.1 hy
      exact ⟨hh, i, Prod.ext hi (hlift i y).symm⟩
    · exact ⟨(blockFamily_lines contDiff_id hR hU (hsub hh)).1.2 ⟨i, congrArg Prod.fst hi⟩, hh⟩
    · obtain ⟨hm, hf⟩ := blockFamily_lines (u₁ := u₁) (u₂ := u₂) contDiff_id hR hU (hsub hh)
      obtain ⟨i, hi⟩ := hm.1 hy
      obtain ⟨e1, e2⟩ := hf i hi
      have hy' : y = (stackMoves R U).lift i (height y.1, y.2) := Prod.ext hi (hlift i y).symm
      refine ⟨Eq.trans ?_ e1.symm, Eq.trans ?_ e2.symm⟩ <;>
        conv_lhs => rw [hy', EndMoves.field_lift]
      · exact EndMoves.velocity_of_const (Γ := stackMoves R U)
          (c := (stackMoves R U).point i (0, y.2)) (fun _ => rfl) _
      · rfl
  obtain ⟨hb, fb⟩ := hends P Q (a := 1 / 9) (b := 1 / 4) (Ioo_subset_Ioo (by norm_num) le_rfl)
    h₁.1.along₀ h₂.1.along₀
  obtain ⟨ht, ft⟩ := hends P' Q' (a := 3 / 4) (b := 8 / 9) (Ioo_subset_Ioo le_rfl (by norm_num))
    h₁.1.along₁ h₂.1.along₁
  -- the last member
  set L := blockFamily (contDiff_const (c := (1 : ℝ))) M₁ M₂ u₁ u₂
  set vL := blockField (contDiff_const (c := (1 : ℝ))) (fun _ => (stackScale 1).2) v₁ v₂ u₁ u₂
  set νL := blockField (contDiff_const (c := (1 : ℝ))) (fun _ => (1 : ℝ)) ν₁ ν₂ u₁ u₂
  have hjux : ∀ {k l : ℕ} (R : PointConfig k) (U : PointConfig l) i,
      (R.juxtapose U).point i = (stackMoves R U).point i (0, 1) ∧
      (R.juxtapose U).frame i = (stackMoves R U).frame i (0, 1) ∧
      (R.juxtapose U).speed i = (stackMoves R U).speed i 1 := fun R U i =>
    ⟨((isMotion_stackMoves R U).stop i 0).1.symm, ((isMotion_stackMoves R U).stop i 0).2.symm,
      ((isMotion_stackMoves R U).stop_speed i).symm⟩
  have hL : IsEnded L vL νL (P.juxtapose Q) (P'.juxtapose Q') :=
    ⟨isRawFamily_blockFamily contDiff_const h₁.1.toIsRawFamily h₂.1.toIsRawFamily,
      isAlong_blockFamily h₁.1.along₀ h₂.1.along₀ (hjux P Q),
      isAlong_blockFamily h₁.1.along₁ h₂.1.along₁ (hjux P' Q')⟩
  have hst : IsStill L vL νL := ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨f', hf'⟩ := hL.exists_isEndsClass (S.juxtapose T) (S'.juxtapose T') (u := 1) (by simp)
  have hscale : stackScale 1 = (1 / 2, 1) := by
    simp [stackScale, slideAmount, stretchAmount, Real.smoothTransition.one_of_one_le]
    norm_num
  obtain ⟨g, hg, hgf⟩ := IsEndsClass.exists_precede (isMotion_stackMoves P Q)
    (isMotion_stackMoves P' Q') hN hb fb ht ft hf' hst
    (fun x _ => mem_blockFamily_congr contDiff_const contDiff_id rfl x)
    (fun x _ _ => ⟨⟨1, one_pos, (blockField_congr contDiff_id contDiff_const rfl rfl v₁ v₂ x).trans
      (one_smul _ _).symm⟩, 0, (blockField_congr contDiff_id contDiff_const rfl rfl ν₁ ν₂ x).trans
        (by rw [zero_smul, add_zero])⟩)
    hf.1 hu (fun x hx => (hmem x hx).symm) hfield
  rw [hf.unique hg]
  -- the halves of the last member
  have hsl : slideAmount 1 = 1 ∧ stretchAmount 1 = 1 :=
    ⟨Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)⟩
  set A := lowerBlock (fun _ => (1 : ℝ)) contDiff_const
  set B := upperBlock (fun _ => (1 : ℝ)) contDiff_const
  have hlow : ∀ x w, A.pre (fun _ => u₁) (boxScale (1 / 2) 1 x, w) = (x, u₁) ∧
      ∀ z, A.stretch w z = boxScale (1 / 2) 1 z := fun x w => by
    refine ⟨Prod.ext (toBox.injective ?_) rfl, fun z => toBox.injective ?_⟩
    · simp only [A, BlockMove.pre, BlockMove.back, lowerBlock, toBox.apply_symm_apply,
        toBox_boxScale, hscale, hsl.2, ← toBox_snd_snd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num
    · simp only [A, BlockMove.stretch, lowerBlock, toBox.apply_symm_apply, toBox_boxScale, hscale,
        ← toBox_snd_snd, one_mul]
  have hupp : ∀ x w, B.pre (fun _ => u₂) (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), w) =
      (x, u₂) ∧ ∀ z, B.stretch w z = boxScale (1 / 2) 1 z := fun x w => by
    refine ⟨Prod.ext (toBox.injective ?_) rfl, fun z => toBox.injective ?_⟩
    · simp only [B, BlockMove.pre, BlockMove.back, upperBlock, toBox.apply_symm_apply, map_add,
        toBox_boxScale, hscale, hsl, ← toBox_snd_snd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num
    · simp only [B, BlockMove.stretch, upperBlock, toBox.apply_symm_apply, toBox_boxScale, hscale,
        ← toBox_snd_snd, one_mul]
  have hside : ∀ y : EuclideanThree × ℝ,
      (A.pre (fun _ => u₁) y ∈ squareSet → (toBox y.1).1 < 1 / 2) ∧
      (B.pre (fun _ => u₂) y ∈ squareSet → 1 / 2 < (toBox y.1).1) := fun y => by
    constructor <;> intro h <;>
      simp only [A, B, squareSet, mem_ofPred_eq, BlockMove.pre, BlockMove.back, lowerBlock,
        upperBlock, toBox.apply_symm_apply, hscale, hsl, mem_Ioo] at h <;>
      linarith [h.1.1, h.1.2]
  have hin₁ := h₁.1.inside
  have hin₂ := h₂.1.inside
  refine hgf.trans (hf'.eq_tensor ?_ h₁ h₂ (fun x hx hx1 => ?_) fun x hx hx1 => ?_)
  · rintro x (h | h) - e
    · exact absurd e ((hside _).1 (hin₁ _ h)).ne
    · exact absurd e ((hside _).2 (hin₂ _ h)).ne'
  · obtain ⟨hp, hs⟩ := hlow x (1 : ℝ)
    refine ⟨⟨fun h => .inl (show A.pre _ _ ∈ M₁ by rwa [hp]), fun h => ?_⟩, fun h => ?_⟩
    · rcases h with h | h
      · rwa [BlockMove.family, mem_preimage, hp] at h
      · have := (hside _).2 (hin₂ _ h)
        simp only [toBox_boxScale] at this
        linarith [hx1.2]
    · have hA : A.pre (fun _ => u₁) (boxScale (1 / 2) 1 x, 1) ∈ squareSet := by
        rw [hp]; exact hin₁ _ h
      have hA' : (boxScale (1 / 2) 1 x, (1 : ℝ)) ∈ A.pre (fun _ => u₁) ⁻¹' squareSet := hA
      have e : ∀ (c : ℝ → ℝ) g₁ g₂, blockField (e := fun _ => (1 : ℝ)) contDiff_const c g₁ g₂ u₁ u₂
          (boxScale (1 / 2) 1 x, 1) = A.pushField (fun _ => u₁) c g₁
            (boxScale (1 / 2) 1 x, 1) := fun _ _ _ => if_pos hA'
      simp only [vL, νL, e, BlockMove.pushField, hs, hp, hscale, one_smul]
      exact ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 0, by rw [zero_smul, add_zero]⟩
  · obtain ⟨hp, hs⟩ := hupp x (1 : ℝ)
    have hnot : ∀ {w : ℝ}, ¬ A.pre (fun _ => u₁)
        (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), w) ∈ squareSet := fun h => by
      have := (hside _).1 h
      simp only [map_add, toBox_boxScale, toBox.apply_symm_apply, Prod.fst_add] at this
      linarith [hx1.1]
    refine ⟨⟨fun h => .inr (show B.pre _ _ ∈ M₂ by rwa [hp]), fun h => ?_⟩, fun h => ?_⟩
    · rcases h with h | h
      · exact absurd (hin₁ _ h) hnot
      · rwa [BlockMove.family, mem_preimage, hp] at h
    · have hA' : (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), (1 : ℝ)) ∉
          A.pre (fun _ => u₁) ⁻¹' squareSet := hnot
      have e : ∀ (c : ℝ → ℝ) g₁ g₂, blockField (e := fun _ => (1 : ℝ)) contDiff_const c g₁ g₂ u₁ u₂
          (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), 1) = B.pushField (fun _ => u₂) c g₂
            (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), 1) := fun _ _ _ => if_neg hA'
      simp only [vL, νL, e, BlockMove.pushField, hs, hp, hscale, one_smul]
      exact ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 0, by rw [zero_smul, add_zero]⟩

end HigherFusion.Ribbon
