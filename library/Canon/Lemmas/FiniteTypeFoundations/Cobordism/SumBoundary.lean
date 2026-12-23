/-
The model surface of a sum along the side, cut at the seam.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SideFace
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique

/-!
# The boundary of a sum along the side

The part of the model surface of a summand outside the open face at the seam maps to the model
surface of the sum.  On all three parts of it the first coordinate is changed by one increasing
interpolation of the two reparametrisations, so two points of the cut pieces have one image
exactly when they are equal or are corresponding points of the seam faces.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- A point of `F_g` off the square lies on a tube, low, narrow and inside. -/
theorem standardSurface_height {q : Space} (hq : q ∈ standardSurface g) :
    q 2 ≤ 1 / 3 ∧ (|q 0| = 1 ∨ |q 1| = 1 → q 2 = 0) := by
  obtain ⟨hx, hy, hz, ⟨h0, -⟩ | ⟨i, hi⟩⟩ := hq
  · exact ⟨h0.le.trans (by norm_num), fun _ => h0⟩
  · have hd := abs_le.1 (abs_handleCoord_le hi.le)
    have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hs : (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [← hi, coreDistSq]; linarith [sq_nonneg (q 1)]
    have hy2 : q 1 ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [← hi, coreDistSq]; linarith [sq_nonneg (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4)]
    have hle : |q 2| ≤ √(handleCoord g i q ^ 2 + q 2 ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (handleCoord g i q)]))
    refine ⟨by linarith [le_abs_self (q 2), (abs_le.1 (abs_le_of_sq_le_sq hs (by norm_num))).2],
      fun h => ?_⟩
    rcases h with h | h
    · rw [handleCoord] at hd
      rcases (abs_eq zero_le_one).1 h with e | e <;> rw [e] at hd <;> linarith
    · have := abs_le_of_sq_le_sq hy2 (by norm_num)
      linarith

/-- The weight of the top reparametrisation at a point of the model with second coordinate `y`
and height `z`. -/
def sumWeight (y z : ℝ) : ℝ :=
  if |y| < 1 then (if 0 ≤ z then 1 else 0) else (1 + z) / 2

/-- The interpolation of a top and a bottom reparametrisation at a point of the model. -/
def mixCoord (top bottom : ℝ → ℝ) (y z x : ℝ) : ℝ :=
  sumWeight y z * top x + (1 - sumWeight y z) * bottom x

/-- The interpolation increases. -/
theorem strictMono_mixCoord {top bottom : ℝ → ℝ} (h1 : StrictMono top) (h2 : StrictMono bottom)
    {y z : ℝ} (h : |y| < 1 ∨ |z| ≤ 1) : StrictMono (mixCoord top bottom y z) := fun a b hab => by
  have := h1 hab
  have := h2 hab
  have ht : 0 ≤ sumWeight y z ∧ sumWeight y z ≤ 1 := by
    unfold sumWeight
    split_ifs with hy hz
    · norm_num
    · norm_num
    · have hz := abs_le.1 (h.resolve_left hy)
      constructor <;> linarith
  simp only [mixCoord]
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [ht.2]

/-- The cut side of sign `σ`: the side without the inside of the face of that sign. -/
def cutSide (σ : ℝ) : Set sideFaces :=
  {q | (q : Space) 0 = -σ ∨ |(q : Space) 1| = 1}

/-- Top, cut side and bottom of one piece. -/
abbrev CutPiece (g f : ℕ) (σ : ℝ) : Type :=
  standardSurface g ⊕ (cutSide σ ⊕ standardSurface f)

/-- A cut piece in its model surface. -/
def cutIncl (g f : ℕ) (σ : ℝ) : C(CutPiece g f σ, modelSurface g f) :=
  ⟨Sum.elim (modelTop g f) (Sum.elim (fun q => modelSide g f q.1) (modelBottom g f)),
    (modelTop g f).continuous.sumElim
      (((modelSide g f).continuous.comp continuous_subtype_val).sumElim
        (modelBottom g f).continuous)⟩

/-- A point of the model surface lies in the slab of the square and, at its edges, in the cube. -/
theorem modelSurface_bounds (p : modelSurface g f) :
    |(p : Space) 0| ≤ 1 ∧ |(p : Space) 1| ≤ 1 ∧
      (|(p : Space) 0| = 1 ∨ |(p : Space) 1| = 1 → |(p : Space) 2| ≤ 1) := by
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨e0, e1, e2⟩ := coe_modelTop (f := f) x
    rw [e0, e1, e2]
    exact ⟨x.2.1, x.2.2.1, fun h => by rw [(standardSurface_height x.2).2 h]; simp⟩
  · exact ⟨(le_max_left _ _).trans x.2.1.le, (le_max_right _ _).trans x.2.1.le, fun _ => x.2.2⟩
  · obtain ⟨e0, e1, e2⟩ := coe_modelBottom (g := g) x
    rw [e0, e1, e2]
    exact ⟨x.2.1, x.2.2.1, fun h => by rw [(standardSurface_height x.2).2 h]; simp⟩

/-- The points of a cut piece fill the model surface outside the inside of the face. -/
theorem range_cutIncl (g f : ℕ) {σ : ℝ} (hσ : |σ| = 1) :
    range (cutIncl g f σ) =
      {p : modelSurface g f | ¬((p : Space) 0 = σ ∧ |(p : Space) 1| < 1 ∧ |(p : Space) 2| < 1)} := by
  refine Set.ext fun p => ?_
  constructor
  · rintro ⟨x | x | x, rfl⟩ ⟨h0, h1, h2⟩
    · obtain ⟨e0, -, e2⟩ := coe_modelTop (f := f) x
      change (modelTop g f x : Space) 0 = σ at h0
      change |(modelTop g f x : Space) 2| < 1 at h2
      rw [e2, (standardSurface_height x.2).2 (Or.inl (by rw [← e0, h0, hσ]))] at h2
      simp at h2
    · rcases x.2 with e | e
      · change (x.1 : Space) 0 = σ at h0
        have : σ = 0 := by linarith [h0.symm.trans e]
        simp [this] at hσ
      · exact h1.ne e
    · obtain ⟨e0, -, e2⟩ := coe_modelBottom (g := g) x
      change (modelBottom g f x : Space) 0 = σ at h0
      change |(modelBottom g f x : Space) 2| < 1 at h2
      rw [e2, (standardSurface_height x.2).2 (Or.inl (by rw [← e0, h0, hσ]))] at h2
      simp at h2
  · intro hp
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · by_cases hx : x ∈ cutSide σ
      · exact ⟨Sum.inr (Sum.inl ⟨x, hx⟩), rfl⟩
      · have h0 : (x : Space) 0 = σ := by
          simp only [cutSide, mem_ofPred_eq, not_or] at hx
          have hm := x.2.1
          rcases max_choice |(x : Space) 0| |(x : Space) 1| with m | m <;> rw [m] at hm
          · rw [← hσ] at hm
            exact ((abs_eq_abs).1 hm).resolve_right hx.1
          · exact absurd hm hx.2
        have h1 : |(x : Space) 1| < 1 :=
          ((le_max_right _ _).trans x.2.1.le).lt_of_ne fun e => hx (Or.inr e)
        have h2 : |(x : Space) 2| = 1 := le_antisymm x.2.2
          (not_lt.1 fun hlt => hp ⟨h0, h1, hlt⟩)
        have h01 : |(x : Space) 0| = 1 := by rw [h0, hσ]
        have hflat : ∀ n, !₂[(x : Space) 0, (x : Space) 1, 0] ∈ standardSurface n := fun n =>
          edge_mem_standardSurface h01.le h1.le rfl (Or.inl h01)
        rcases (abs_eq zero_le_one).1 h2 with e | e
        · exact ⟨Sum.inl ⟨_, hflat g⟩, Subtype.ext (space_ext (coe_modelTop _).1
            (coe_modelTop _).2.1 ((coe_modelTop _).2.2.trans (by simp [e, modelSide])))⟩
        · exact ⟨Sum.inr (Sum.inr ⟨_, hflat f⟩), Subtype.ext (space_ext (coe_modelBottom _).1
            (coe_modelBottom _).2.1 ((coe_modelBottom _).2.2.trans (by simp [e, modelSide])))⟩
    · exact ⟨Sum.inr (Sum.inr x), rfl⟩

/-- The side of the left summand in the side of the sum. -/
def sideSumLeft (g f h k : ℕ) : C(cutSide (1 : ℝ), sideFaces) :=
  ⟨fun q => ⟨!₂[sideLeftCoord g f h k (q.1.1 0) (q.1.1 2), q.1.1 1, q.1.1 2], by
    have hx : |q.1.1 0| ≤ 1 := (le_max_left _ _).trans q.1.2.1.le
    refine ⟨le_antisymm (max_le (abs_sideLeftCoord_le hx q.1.2.2)
      ((le_max_right _ _).trans q.1.2.1.le)) ?_, q.1.2.2⟩
    show (1 : ℝ) ≤ max |sideLeftCoord g f h k (q.1.1 0) (q.1.1 2)| |q.1.1 1|
    rcases q.2 with e | e
    · rw [e, sideLeftCoord_neg_one]; simp
    · rw [e]; exact le_max_right _ _⟩,
    Continuous.subtype_mk (by simp only [sideLeftCoord]; fun_prop) _⟩

/-- The side of the right summand in the side of the sum. -/
def sideSumRight (g f h k : ℕ) : C(cutSide (-1 : ℝ), sideFaces) :=
  ⟨fun q => ⟨!₂[sideRightCoord g f h k (q.1.1 0) (q.1.1 2), q.1.1 1, q.1.1 2], by
    have hx : |q.1.1 0| ≤ 1 := (le_max_left _ _).trans q.1.2.1.le
    refine ⟨le_antisymm (max_le (abs_sideRightCoord_le hx q.1.2.2)
      ((le_max_right _ _).trans q.1.2.1.le)) ?_, q.1.2.2⟩
    show (1 : ℝ) ≤ max |sideRightCoord g f h k (q.1.1 0) (q.1.1 2)| |q.1.1 1|
    rcases q.2 with e | e
    · rw [e, neg_neg, sideRightCoord_one]; simp
    · rw [e]; exact le_max_right _ _⟩,
    Continuous.subtype_mk (by simp only [sideRightCoord]; fun_prop) _⟩

/-- The cut left piece in the model of the sum. -/
def cutLeft (g f h k : ℕ) : C(CutPiece g f 1, modelSurface (g + h) (f + k)) :=
  ⟨Sum.elim ((modelTop _ _).comp (sumLeft g h))
      (Sum.elim ((modelSide _ _).comp (sideSumLeft g f h k))
        ((modelBottom _ _).comp (sumLeft f k))),
    (ContinuousMap.continuous _).sumElim
      ((ContinuousMap.continuous _).sumElim (ContinuousMap.continuous _))⟩

/-- The cut right piece in the model of the sum. -/
def cutRight (g f h k : ℕ) : C(CutPiece h k (-1), modelSurface (g + h) (f + k)) :=
  ⟨Sum.elim ((modelTop _ _).comp (sumRight g h))
      (Sum.elim ((modelSide _ _).comp (sideSumRight g f h k))
        ((modelBottom _ _).comp (sumRight f k))),
    (ContinuousMap.continuous _).sumElim
      ((ContinuousMap.continuous _).sumElim (ContinuousMap.continuous _))⟩

/-- The weights on the top and on the bottom. -/
theorem sumWeight_top_bottom (x : standardSurface g) :
    sumWeight (x.1 1) (x.1 2 + 1) = 1 ∧ sumWeight (x.1 1) (x.1 2 - 1) = 0 := by
  obtain ⟨hx, hy, hz, -⟩ := x.2
  obtain ⟨hh, he⟩ := standardSurface_height x.2
  unfold sumWeight
  by_cases h1 : |x.1 1| < 1
  · rw [if_pos h1, if_pos h1, if_pos (by linarith), if_neg (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg h1, if_neg h1, he (Or.inr (le_antisymm hy (not_lt.1 h1)))]
    norm_num

/-- The weight on the side over the edges of the square. -/
theorem sumWeight_side {q : Space} (h : |q 1| = 1) : sumWeight (q 1) (q 2) = (1 + q 2) / 2 := by
  rw [sumWeight, if_neg (by rw [h]; exact lt_irrefl _)]

/-- **The left piece moves the first coordinate by one interpolation.** -/
theorem cutLeft_apply (a : CutPiece g f 1) :
    (cutLeft g f h k a : Space) =
      !₂[mixCoord (leftCoord g h) (leftCoord f k) ((cutIncl g f 1 a : Space) 1)
          ((cutIncl g f 1 a : Space) 2) ((cutIncl g f 1 a : Space) 0),
        (cutIncl g f 1 a : Space) 1, (cutIncl g f 1 a : Space) 2] := by
  rcases a with x | q | x
  · obtain ⟨e0, e1, e2⟩ := coe_modelTop (f := f) x
    obtain ⟨d0, d1, d2⟩ := coe_modelTop (f := f + k) (sumLeft g h x)
    change (modelTop (g + h) (f + k) (sumLeft g h x) : Space) =
      !₂[mixCoord _ _ ((modelTop g f x : Space) 1) ((modelTop g f x : Space) 2)
        ((modelTop g f x : Space) 0), (modelTop g f x : Space) 1, (modelTop g f x : Space) 2]
    rw [e0, e1, e2]
    refine space_ext (d0.trans ?_) d1 d2
    show leftCoord g h (x.1 0) = mixCoord _ _ _ _ _
    rw [mixCoord, (sumWeight_top_bottom x).1]
    ring
  · refine space_ext ?_ rfl rfl
    show sideLeftCoord g f h k (q.1.1 0) (q.1.1 2) = mixCoord _ _ (q.1.1 1) (q.1.1 2) (q.1.1 0)
    rcases q.2 with e | e
    · rw [e, sideLeftCoord_neg_one, mixCoord, leftCoord_neg_one, leftCoord_neg_one]
      ring
    · rw [mixCoord, sumWeight_side e, sideLeftCoord]
      ring
  · obtain ⟨e0, e1, e2⟩ := coe_modelBottom (g := g) x
    obtain ⟨d0, d1, d2⟩ := coe_modelBottom (g := g + h) (sumLeft f k x)
    change (modelBottom (g + h) (f + k) (sumLeft f k x) : Space) =
      !₂[mixCoord _ _ ((modelBottom g f x : Space) 1) ((modelBottom g f x : Space) 2)
        ((modelBottom g f x : Space) 0), (modelBottom g f x : Space) 1,
        (modelBottom g f x : Space) 2]
    rw [e0, e1, e2]
    refine space_ext (d0.trans ?_) d1 d2
    show leftCoord f k (x.1 0) = mixCoord _ _ _ _ _
    rw [mixCoord, (sumWeight_top_bottom x).2]
    ring

/-- **The right piece moves the first coordinate by one interpolation.** -/
theorem cutRight_apply (a : CutPiece h k (-1)) :
    (cutRight g f h k a : Space) =
      !₂[mixCoord (rightCoord g h) (rightCoord f k) ((cutIncl h k (-1) a : Space) 1)
          ((cutIncl h k (-1) a : Space) 2) ((cutIncl h k (-1) a : Space) 0),
        (cutIncl h k (-1) a : Space) 1, (cutIncl h k (-1) a : Space) 2] := by
  rcases a with x | q | x
  · obtain ⟨e0, e1, e2⟩ := coe_modelTop (f := k) x
    obtain ⟨d0, d1, d2⟩ := coe_modelTop (f := f + k) (sumRight g h x)
    change (modelTop (g + h) (f + k) (sumRight g h x) : Space) =
      !₂[mixCoord _ _ ((modelTop h k x : Space) 1) ((modelTop h k x : Space) 2)
        ((modelTop h k x : Space) 0), (modelTop h k x : Space) 1, (modelTop h k x : Space) 2]
    rw [e0, e1, e2]
    refine space_ext (d0.trans ?_) d1 d2
    show rightCoord g h (x.1 0) = mixCoord _ _ _ _ _
    rw [mixCoord, (sumWeight_top_bottom x).1]
    ring
  · refine space_ext ?_ rfl rfl
    show sideRightCoord g f h k (q.1.1 0) (q.1.1 2) = mixCoord _ _ (q.1.1 1) (q.1.1 2) (q.1.1 0)
    rcases q.2 with e | e
    · rw [e, neg_neg, sideRightCoord_one, mixCoord, rightCoord_one, rightCoord_one]
      ring
    · rw [mixCoord, sumWeight_side e, sideRightCoord]
      ring
  · obtain ⟨e0, e1, e2⟩ := coe_modelBottom (g := h) x
    obtain ⟨d0, d1, d2⟩ := coe_modelBottom (g := g + h) (sumRight f k x)
    change (modelBottom (g + h) (f + k) (sumRight f k x) : Space) =
      !₂[mixCoord _ _ ((modelBottom h k x : Space) 1) ((modelBottom h k x : Space) 2)
        ((modelBottom h k x : Space) 0), (modelBottom h k x : Space) 1,
        (modelBottom h k x : Space) 2]
    rw [e0, e1, e2]
    refine space_ext (d0.trans ?_) d1 d2
    show rightCoord f k (x.1 0) = mixCoord _ _ _ _ _
    rw [mixCoord, (sumWeight_top_bottom x).2]
    ring

/-- The interpolation applies at every point of a model surface. -/
theorem strictMono_mixCoord_of_mem {top bottom : ℝ → ℝ} (h1 : StrictMono top)
    (h2 : StrictMono bottom) (p : modelSurface g f) :
    StrictMono (mixCoord top bottom ((p : Space) 1) ((p : Space) 2)) := by
  refine strictMono_mixCoord h1 h2 ?_
  obtain ⟨-, hy, hz⟩ := modelSurface_bounds p
  exact hy.lt_or_eq.imp_right fun e => hz (Or.inr e)

/-- Two points of the left piece have one image exactly when they are one point. -/
theorem cutLeft_eq_iff (a b : CutPiece g f 1) :
    cutLeft g f h k a = cutLeft g f h k b ↔ cutIncl g f 1 a = cutIncl g f 1 b := by
  constructor
  · intro e
    have e' := (cutLeft_apply (h := h) (k := k) a).symm.trans
      ((congrArg Subtype.val e).trans (cutLeft_apply b))
    have h1 : (cutIncl g f 1 a : Space) 1 = (cutIncl g f 1 b : Space) 1 :=
      (congrArg (fun s : Space => s 1) e' : _)
    have h2 : (cutIncl g f 1 a : Space) 2 = (cutIncl g f 1 b : Space) 2 :=
      (congrArg (fun s : Space => s 2) e' : _)
    have h0 := congrArg (fun s : Space => s 0) e'
    simp only [Matrix.cons_val_zero] at h0
    rw [← h1, ← h2] at h0
    exact Subtype.ext (space_ext ((strictMono_mixCoord_of_mem (strictMono_leftCoord g h)
      (strictMono_leftCoord f k) (cutIncl g f 1 a)).injective h0) h1 h2)
  · exact fun e => Subtype.ext (by rw [cutLeft_apply, cutLeft_apply, e])

/-- Two points of the right piece have one image exactly when they are one point. -/
theorem cutRight_eq_iff (a b : CutPiece h k (-1)) :
    cutRight g f h k a = cutRight g f h k b ↔ cutIncl h k (-1) a = cutIncl h k (-1) b := by
  constructor
  · intro e
    have e' := (cutRight_apply (g := g) (f := f) a).symm.trans
      ((congrArg Subtype.val e).trans (cutRight_apply b))
    have h1 : (cutIncl h k (-1) a : Space) 1 = (cutIncl h k (-1) b : Space) 1 :=
      (congrArg (fun s : Space => s 1) e' : _)
    have h2 : (cutIncl h k (-1) a : Space) 2 = (cutIncl h k (-1) b : Space) 2 :=
      (congrArg (fun s : Space => s 2) e' : _)
    have h0 := congrArg (fun s : Space => s 0) e'
    simp only [Matrix.cons_val_zero] at h0
    rw [← h1, ← h2] at h0
    exact Subtype.ext (space_ext ((strictMono_mixCoord_of_mem (strictMono_rightCoord g h)
      (strictMono_rightCoord f k) (cutIncl h k (-1) a)).injective h0) h1 h2)
  · exact fun e => Subtype.ext (by rw [cutRight_apply, cutRight_apply, e])

/-- **The two pieces meet exactly in corresponding points of the seam faces.** -/
theorem cutLeft_eq_cutRight_iff (a : CutPiece g f 1) (b : CutPiece h k (-1)) :
    cutLeft g f h k a = cutRight g f h k b ↔
      ∃ y z, cutIncl g f 1 a = modelSide g f (rightFace y z) ∧
        cutIncl h k (-1) b = modelSide h k (leftFace y z) := by
  constructor
  · intro e
    have e' := (cutLeft_apply (h := h) (k := k) a).symm.trans
      ((congrArg Subtype.val e).trans (cutRight_apply b))
    have h1 : (cutIncl g f 1 a : Space) 1 = (cutIncl h k (-1) b : Space) 1 :=
      (congrArg (fun s : Space => s 1) e' : _)
    have h2 : (cutIncl g f 1 a : Space) 2 = (cutIncl h k (-1) b : Space) 2 :=
      (congrArg (fun s : Space => s 2) e' : _)
    have h0 := congrArg (fun s : Space => s 0) e'
    simp only [Matrix.cons_val_zero] at h0
    rw [← h1, ← h2] at h0
    obtain ⟨bx, by', bz⟩ := modelSurface_bounds (cutIncl g f 1 a)
    obtain ⟨cx, -, -⟩ := modelSurface_bounds (cutIncl h k (-1) b)
    have mL := strictMono_mixCoord_of_mem (strictMono_leftCoord g h) (strictMono_leftCoord f k)
      (cutIncl g f 1 a)
    have mR := strictMono_mixCoord_of_mem (strictMono_rightCoord g h) (strictMono_rightCoord f k)
      (cutIncl g f 1 a)
    have hseam : mixCoord (leftCoord g h) (leftCoord f k) ((cutIncl g f 1 a : Space) 1)
        ((cutIncl g f 1 a : Space) 2) 1 = mixCoord (rightCoord g h) (rightCoord f k)
        ((cutIncl g f 1 a : Space) 1) ((cutIncl g f 1 a : Space) 2) (-1) := by
      simp only [mixCoord, leftCoord_one_eq]
    have la := mL.monotone (abs_le.1 bx).2
    have lb := mR.monotone (abs_le.1 cx).1
    have ha : (cutIncl g f 1 a : Space) 0 = 1 := mL.injective (by linarith)
    have hb : (cutIncl h k (-1) b : Space) 0 = -1 := mR.injective (by linarith)
    refine ⟨⟨_, abs_le.1 by'⟩, ⟨_, abs_le.1 (bz (Or.inl (by rw [ha, abs_one])))⟩,
      Subtype.ext (space_ext ha rfl rfl), Subtype.ext (space_ext hb h1.symm h2.symm)⟩
  · rintro ⟨y, z, ha, hb⟩
    refine Subtype.ext ?_
    rw [cutLeft_apply, cutRight_apply, ha, hb]
    refine space_ext ?_ rfl rfl
    show mixCoord _ _ (y : ℝ) (z : ℝ) 1 = mixCoord _ _ (y : ℝ) (z : ℝ) (-1)
    simp only [mixCoord, leftCoord_one_eq]

/-- **The two pieces cover the model of the sum.** -/
theorem range_cutLeft_union_range_cutRight (g f h k : ℕ) :
    range (cutLeft g f h k) ∪ range (cutRight g f h k) = univ := by
  refine eq_univ_of_forall fun p => ?_
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [Or.inl ⟨Sum.inl y, rfl⟩, Or.inr ⟨Sum.inl y, rfl⟩]
  · have hseam : ∀ z : ℝ, |z| ≤ 1 → |sideLeftCoord g f h k 1 z| < 1 := fun z hz => by
      have l := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) hz
        (by norm_num : (-1 : ℝ) < 1)
      have r := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) hz
        (by norm_num : (-1 : ℝ) < 1)
      simp only [sideLeftCoord_neg_one, sideRightCoord_one, ← sideLeftCoord_one_eq] at l r
      exact abs_lt.2 ⟨l, r⟩
    have hmem : ∀ (σ : ℝ) (q : sideFaces), |σ| = 1 → ((q : Space) 0 = σ → |(x : Space) 0| < 1) →
        (x : Space) 1 = (q : Space) 1 → q ∈ cutSide σ := fun σ q hσ hq h1 => by
      have hm := q.2.1
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with m | m <;> rw [m] at hm
      · rw [← hσ] at hm
        rcases abs_eq_abs.1 hm with e | e
        · refine Or.inr (h1 ▸ le_antisymm ((le_max_right _ _).trans x.2.1.le) (not_lt.1 fun hlt => ?_))
          exact (max_lt (hq e) hlt).ne x.2.1
        · exact Or.inl e
      · exact Or.inr hm
    rcases exists_sideLeftCoord_or_sideRightCoord g f h k x with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · refine Or.inl ⟨Sum.inr (Sum.inl ⟨q, hmem 1 q (by simp) (fun e => ?_) h1⟩),
        congrArg (modelSide _ _) (Subtype.ext (space_ext h0.symm h1.symm h2.symm))⟩
      rw [h0, e]
      exact hseam _ q.2.2
    · refine Or.inr ⟨Sum.inr (Sum.inl ⟨q, hmem (-1) q (by simp) (fun e => ?_) h1⟩),
        congrArg (modelSide _ _) (Subtype.ext (space_ext h0.symm h1.symm h2.symm))⟩
      rw [h0, e, ← sideLeftCoord_one_eq]
      exact hseam _ q.2.2
  · rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [Or.inl ⟨Sum.inr (Sum.inr y), rfl⟩, Or.inr ⟨Sum.inr (Sum.inr y), rfl⟩]

end FiniteTypeFoundations

end
