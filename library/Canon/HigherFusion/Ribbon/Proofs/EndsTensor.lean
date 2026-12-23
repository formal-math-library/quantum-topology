import Canon.Lemmas.HigherFusion.Ribbon.EndsComp
import Canon.Lemmas.HigherFusion.Ribbon.LineEnds

/-!
# Juxtaposing families with straightened ends

Two configurations squeezed into the left and the right half of the square make one, and so do
their straightenings, whose word is then the concatenation of the two words.  A family between
such juxtapositions that keeps away from the plane between the halves has as class the tensor
product of the classes of its halves stretched to the whole box.

## Main definitions

* `HigherFusion.Ribbon.EndMoves.juxtapose`, `HigherFusion.Ribbon.PointConfig.juxtapose`,
  `HigherFusion.Ribbon.Straightening.juxtapose`.
* `HigherFusion.Ribbon.EndMoves.IsHalf`: moving points are others squeezed into a half.

## Main results

* `HigherFusion.Ribbon.Straightening.word_juxtapose`.
* `HigherFusion.Ribbon.IsEndsClass.eq_tensor`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n k : ℕ}

/-- The point of the half of the square that begins at the width `a`. -/
def halfPoint (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a + p.1 / 2, p.2)

/-- A squeezed point is in its half. -/
theorem halfPoint_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) :
    (halfPoint a p).1 ∈ Ioo (0 : ℝ) 1 ∧ (halfPoint a p).2 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨⟨by simp only [halfPoint]; linarith [ha.1, hp.1.1],
    by simp only [halfPoint]; linarith [ha.2, hp.1.2]⟩, hp.2⟩

/-- Squeezing is injective. -/
theorem halfPoint_injective (a : ℝ) : Injective (halfPoint a) := fun p q h => by
  simp only [halfPoint, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) h.2

/-- A point of the left half is no point of the right half. -/
theorem halfPoint_ne {p q : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    halfPoint 0 p ≠ halfPoint (1 / 2) q := fun h => by
  simp only [halfPoint, Prod.mk.injEq] at h
  linarith [hp.2, hq.1, h.1]

/-! ### Juxtaposition -/

/-- The first moving points in the left half and the second in the right half. -/
def EndMoves.juxtapose (Γ : EndMoves m) (Γ' : EndMoves n) : EndMoves (m + n) where
  point i q := Fin.addCases (motive := fun _ => ℝ × ℝ) (fun i => halfPoint 0 (Γ.point i q))
    (fun j => halfPoint (1 / 2) (Γ'.point j q)) i
  frame i q := Fin.addCases (motive := fun _ => ℝ × ℝ) (fun i => halfPoint 0 (Γ.frame i q))
    (fun j => halfPoint 0 (Γ'.frame j q)) i
  speed i u := Fin.addCases (motive := fun _ => ℝ) (fun i => Γ.speed i u)
    (fun j => Γ'.speed j u) i
  point_contDiff i := by
    have hh : ∀ a, ContDiff ℝ ∞ (halfPoint a) := fun a =>
      (contDiff_const.add (contDiff_fst.div_const _)).prodMk contDiff_snd
    induction i using Fin.addCases with
    | left i => simpa [comp_def] using (hh 0).comp (Γ.point_contDiff i)
    | right j => simpa [comp_def] using (hh (1 / 2)).comp (Γ'.point_contDiff j)
  frame_continuous i := by
    have hh : Continuous (halfPoint 0) :=
      (continuous_const.add (continuous_fst.div_const _)).prodMk continuous_snd
    induction i using Fin.addCases with
    | left i => simpa only [Fin.addCases_left, comp_def] using hh.comp (Γ.frame_continuous i)
    | right j => simpa only [Fin.addCases_right, comp_def] using hh.comp (Γ'.frame_continuous j)
  speed_continuous i := by
    induction i using Fin.addCases with
    | left i => simpa using Γ.speed_continuous i
    | right j => simpa using Γ'.speed_continuous j
  frame_ne i q := by
    have h0 : halfPoint 0 (0 : ℝ × ℝ) = 0 := by simp [halfPoint]
    induction i using Fin.addCases with
    | left i => simpa [h0] using (halfPoint_injective 0).ne (Γ.frame_ne i q)
    | right j => simpa [h0] using (halfPoint_injective 0).ne (Γ'.frame_ne j q)
  speed_ne i u := by
    induction i using Fin.addCases with
    | left i => simpa using Γ.speed_ne i u
    | right j => simpa using Γ'.speed_ne j u
  point_injective q i j h := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at h
        rw [Γ.point_injective q (halfPoint_injective 0 h)]
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (halfPoint_ne (Γ.point_mem i q).1 (Γ'.point_mem j q).1)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (halfPoint_ne (Γ.point_mem j q).1 (Γ'.point_mem i q).1)
      | right j =>
        simp only [Fin.addCases_right] at h
        rw [Γ'.point_injective q (halfPoint_injective _ h)]
  point_mem i q := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact halfPoint_mem ⟨le_rfl, by norm_num⟩ (Γ.point_mem i q)
    | right j =>
      simp only [Fin.addCases_right]
      exact halfPoint_mem ⟨by norm_num, le_rfl⟩ (Γ'.point_mem j q)

/-- The first configuration in the left half and the second in the right half. -/
def PointConfig.juxtapose (P : PointConfig m) (Q : PointConfig n) : PointConfig (m + n) where
  point i := Fin.addCases (motive := fun _ => ℝ × ℝ) (fun i => halfPoint 0 (P.point i))
    (fun j => halfPoint (1 / 2) (Q.point j)) i
  frame i := Fin.addCases (motive := fun _ => ℝ × ℝ) (fun i => halfPoint 0 (P.frame i))
    (fun j => halfPoint 0 (Q.frame j)) i
  speed i := Fin.addCases (motive := fun _ => ℝ) (fun i => P.speed i) (fun j => Q.speed j) i
  point_injective i j h := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at h
        rw [P.point_injective (halfPoint_injective 0 h)]
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (halfPoint_ne (P.point_mem i).1 (Q.point_mem j).1)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (halfPoint_ne (P.point_mem j).1 (Q.point_mem i).1)
      | right j =>
        simp only [Fin.addCases_right] at h
        rw [Q.point_injective (halfPoint_injective _ h)]
  point_mem i := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact halfPoint_mem ⟨le_rfl, by norm_num⟩ (P.point_mem i)
    | right j =>
      simp only [Fin.addCases_right]
      exact halfPoint_mem ⟨by norm_num, le_rfl⟩ (Q.point_mem j)
  frame_ne i := by
    have h0 : halfPoint 0 (0 : ℝ × ℝ) = 0 := by simp [halfPoint]
    induction i using Fin.addCases with
    | left i => simpa [h0] using (halfPoint_injective 0).ne (P.frame_ne i)
    | right j => simpa [h0] using (halfPoint_injective 0).ne (Q.frame_ne j)
  speed_ne i := by
    induction i using Fin.addCases with
    | left i => simpa using P.speed_ne i
    | right j => simpa using Q.speed_ne j

variable {P : PointConfig m} {Q : PointConfig n}

/-- Straightening both halves at once. -/
def Straightening.juxtapose (S : Straightening P) (T : Straightening Q) :
    Straightening (P.juxtapose Q) where
  moves := S.moves.juxtapose T.moves
  base i := Fin.addCases (motive := fun _ => ℝ) (fun i => 0 + S.base i / 2)
    (fun j => 1 / 2 + T.base j / 2) i
  speed_eq i u := by
    induction i using Fin.addCases <;>
      simp [EndMoves.juxtapose, PointConfig.juxtapose, S.speed_eq, T.speed_eq]
  still i s u u' := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨e, e'⟩ := S.still i s u u'
      simp [EndMoves.juxtapose, e, e']
    | right j =>
      obtain ⟨e, e'⟩ := T.still j s u u'
      simp [EndMoves.juxtapose, e, e']
  fixed i s u hs := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨e, e'⟩ := S.fixed i s u hs
      simp [EndMoves.juxtapose, PointConfig.juxtapose, e, e']
    | right j =>
      obtain ⟨e, e'⟩ := T.fixed j s u hs
      simp [EndMoves.juxtapose, PointConfig.juxtapose, e, e']
  standard i s u hs := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨e, e'⟩ := S.standard i s u hs
      simp [EndMoves.juxtapose, e, e', halfPoint]
    | right j =>
      obtain ⟨e, e'⟩ := T.standard j s u hs
      simp [EndMoves.juxtapose, e, e', halfPoint]

/-- A straightening begins and ends in the square. -/
theorem Straightening.base_mem (S : Straightening P) (i : Fin m) : S.base i ∈ Ioo (0 : ℝ) 1 := by
  have h := (S.moves.point_mem i (0, 0)).1
  rwa [(S.standard i 0 0 le_rfl).1] at h

/-- **The word of a juxtaposition** is the concatenation of the words. -/
theorem Straightening.word_juxtapose (S : Straightening P) (T : Straightening Q) :
    (S.juxtapose T).word = S.word ++ T.word := by
  classical
  let φ : ℝ → Lex (ℝ × Bool) → Lex (ℝ × Bool) := fun a p =>
    toLex (a + (ofLex p).1 / 2, (ofLex p).2)
  have hmono : ∀ a, ∀ p q, p < q → φ a p < φ a q := fun a p q h => by
    rcases Prod.Lex.lt_iff.1 h with h | ⟨h1, h2⟩
    · exact Prod.Lex.lt_iff.2 (.inl (by simp [φ]; linarith))
    · exact Prod.Lex.lt_iff.2 (.inr ⟨by simp [φ, h1], by simpa [φ] using h2⟩)
  set A := (Finset.univ : Finset (Fin m)).image fun i => toLex (S.base i, decide (P.speed i < 0))
  set B := (Finset.univ : Finset (Fin n)).image fun j => toLex (T.base j, decide (Q.speed j < 0))
  have hl : (A.sort.map (φ 0) ++ B.sort.map (φ (1 / 2))).Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨A.sortedLT_sort.pairwise.map _ (hmono 0),
      B.sortedLT_sort.pairwise.map _ (hmono _), fun p hp q hq => ?_⟩
    simp only [List.mem_map, Finset.mem_sort, A, B, Finset.mem_image, Finset.mem_univ,
      true_and] at hp hq
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hp
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hq
    exact Prod.Lex.lt_iff.2 (.inl (by simp [φ]; linarith [(S.base_mem i).2, (T.base_mem j).1]))
  have key : ((Finset.univ : Finset (Fin (m + n))).image fun i =>
      toLex ((S.juxtapose T).base i, decide ((P.juxtapose Q).speed i < 0))).sort =
      A.sort.map (φ 0) ++ B.sort.map (φ (1 / 2)) := by
    refine (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff hl fun p => ?_
    simp only [List.mem_append, List.mem_map, Finset.mem_sort, A, B, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨_, ⟨i, rfl⟩,
          by simp [φ, Straightening.juxtapose, PointConfig.juxtapose]⟩
      | right j => exact .inr ⟨_, ⟨j, rfl⟩,
          by simp [φ, Straightening.juxtapose, PointConfig.juxtapose]⟩
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd n i, by simp [φ, Straightening.juxtapose, PointConfig.juxtapose]⟩
      · exact ⟨Fin.natAdd m j, by simp [φ, Straightening.juxtapose, PointConfig.juxtapose]⟩
  rw [Straightening.word, key, List.map_append, List.map_map, List.map_map]
  rfl

/-! ### The halves of a juxtaposition -/

/-- The points of `Γ'` over `u'` are, squeezed, those of `Γ` over `u` in the half that begins at
the width `a`. -/
def EndMoves.IsHalf (Γ' : EndMoves m) (u' : ℝ) (Γ : EndMoves k) (u a : ℝ) : Prop :=
  ∃ ι : Fin m → Fin k,
    (∀ i h, Γ.point (ι i) (h, u) = halfPoint a (Γ'.point i (h, u')) ∧
      Γ.frame (ι i) (h, u) = halfPoint 0 (Γ'.frame i (h, u')) ∧
      Γ.speed (ι i) u = Γ'.speed i u') ∧
    ∀ j h, (Γ.point j (h, u)).1 ∈ Ioo a (a + 1 / 2) → ∃ i, ι i = j

section Half

variable {Γ' : EndMoves m} {Γ : EndMoves k} {u u' a : ℝ}

/-- In a half the graphs are the squeezed graphs. -/
theorem EndMoves.IsHalf.lift_iff (hh : Γ'.IsHalf u' Γ u a) (x : EuclideanThree) :
    (((toBox x).1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ j, (boxScale (1 / 2) 1 x + toBox.symm (a, 0, 0), u) =
      Γ.lift j (height x, u)) ↔ ∃ i, (x, u') = Γ'.lift i (height x, u')) ∧
    ∀ i, (x, u') = Γ'.lift i (height x, u') → ∃ j,
      (boxScale (1 / 2) 1 x + toBox.symm (a, 0, 0), u) = Γ.lift j (height x, u) ∧
      Γ.velocity j (height x, u) = boxScale (1 / 2) 1 (Γ'.velocity i (height x, u')) ∧
      Γ.normalVector j (height x, u) = boxScale (1 / 2) 1 (Γ'.normalVector i (height x, u')) := by
  obtain ⟨ι, hι, honto⟩ := hh
  have hz : toBox (boxScale (1 / 2) 1 x + toBox.symm (a, 0, 0)) =
      (a + (toBox x).1 / 2, (toBox x).2.1, height x) := by
    rw [map_add, toBox_boxScale, toBox.apply_symm_apply]
    simp [toBox_snd_snd]
    ring
  have hl : ∀ j, (boxScale (1 / 2) 1 x + toBox.symm (a, 0, 0), u) = Γ.lift j (height x, u) ↔
      Γ.point j (height x, u) = halfPoint a ((toBox x).1, (toBox x).2.1) := fun j => by
    simp only [EndMoves.lift, and_true, ← toBox.injective.eq_iff, hz,
      toBox.apply_symm_apply, halfPoint, Prod.ext_iff, eq_comm]
  have hl' : ∀ i, (x, u') = Γ'.lift i (height x, u') ↔
      Γ'.point i (height x, u') = ((toBox x).1, (toBox x).2.1) := fun i => by
    simp only [EndMoves.lift, and_true, ← toBox.injective.eq_iff,
      toBox.apply_symm_apply, Prod.ext_iff, ← toBox_snd_snd]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  refine ⟨⟨?_, fun ⟨i, hi⟩ => ?_⟩, fun i hi => ⟨ι i, (hl _).2 ?_, ?_, ?_⟩⟩
  · rintro ⟨hx, j, hj⟩
    obtain ⟨i, rfl⟩ := honto j (height x) (by
      rw [(hl j).1 hj]
      exact ⟨by simp only [halfPoint]; linarith [hx.1], by simp only [halfPoint]; linarith [hx.2]⟩)
    refine ⟨i, (hl' i).2 (halfPoint_injective a ?_)⟩
    rw [← (hι i (height x)).1, (hl (ι i)).1 hj]
  · refine ⟨?_, ι i, (hl _).2 ?_⟩
    · have := (Γ'.point_mem i (height x, u')).1
      rwa [(hl' i).1 hi] at this
    · rw [(hι i (height x)).1, (hl' i).1 hi]
  · rw [(hι i (height x)).1, (hl' i).1 hi]
  · have hd := (Γ.hasDerivAt_point (ι i) (height x) u).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ((hι i t).1).symm)
    obtain ⟨h1, h2⟩ : HasDerivAt (fun t => (Γ'.point i (t, u')).1)
        (fderiv ℝ (Γ'.point i) (height x, u') (1, 0)).1 (height x) ∧
        HasDerivAt (fun t => (Γ'.point i (t, u')).2)
          (fderiv ℝ (Γ'.point i) (height x, u') (1, 0)).2 (height x) :=
      ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
          (Γ'.hasDerivAt_point i (height x) u'),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
          (Γ'.hasDerivAt_point i (height x) u')⟩
    have he := hd.unique (((h1.div_const 2).const_add a).prodMk h2)
    refine toBox.injective ?_
    simp [EndMoves.velocity, he, (hι i (height x)).2.2, toBox_boxScale, div_eq_inv_mul,
      mul_left_comm]
  · refine toBox.injective ?_
    simp [EndMoves.normalVector, (hι i (height x)).2.1, halfPoint, toBox_boxScale]
    ring

/-- The left half of a juxtaposition. -/
theorem EndMoves.isHalf_left (Γ : EndMoves m) (Γ' : EndMoves n) {u u₁ : ℝ}
    (h : ∀ i t, Γ.point i (t, u) = Γ.point i (t, u₁) ∧ Γ.frame i (t, u) = Γ.frame i (t, u₁) ∧
      Γ.speed i u = Γ.speed i u₁) :
    Γ.IsHalf u₁ (Γ.juxtapose Γ') u 0 := by
  refine ⟨Fin.castAdd n, fun i t => ?_, fun j t hj => ?_⟩
  · simp [EndMoves.juxtapose, (h i t).1, (h i t).2.1, (h i t).2.2]
  · induction j using Fin.addCases with
    | left i => exact ⟨i, rfl⟩
    | right j =>
      simp [EndMoves.juxtapose, halfPoint] at hj
      linarith [(Γ'.point_mem j (t, u)).1.1, hj.2]

/-- The right half of a juxtaposition. -/
theorem EndMoves.isHalf_right (Γ : EndMoves m) (Γ' : EndMoves n) {u u₂ : ℝ}
    (h : ∀ i t, Γ'.point i (t, u) = Γ'.point i (t, u₂) ∧
      Γ'.frame i (t, u) = Γ'.frame i (t, u₂) ∧ Γ'.speed i u = Γ'.speed i u₂) :
    Γ'.IsHalf u₂ (Γ.juxtapose Γ') u (1 / 2) := by
  refine ⟨Fin.natAdd m, fun i t => ?_, fun j t hj => ?_⟩
  · simp [EndMoves.juxtapose, (h i t).1, (h i t).2.1, (h i t).2.2]
  · induction j using Fin.addCases with
    | left i =>
      simp [EndMoves.juxtapose, halfPoint] at hj
      linarith [(Γ.point_mem i (t, u)).1.2, hj.1]
    | right j => exact ⟨j, rfl⟩

end Half

/-- Collars of straightenings read at any parameter. -/
theorem Straightening.comap_still (S : Straightening P) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1) (u u' : ℝ) (i : Fin m) (t : ℝ) :
    (S.moves.comap _ hσ).point i (t, u) = (S.moves.comap _ hσ).point i (t, u') ∧
      (S.moves.comap _ hσ).frame i (t, u) = (S.moves.comap _ hσ).frame i (t, u') ∧
      (S.moves.comap _ hσ).speed i u = (S.moves.comap _ hσ).speed i u' :=
  ⟨(S.still i (σ t) u u').1, (S.still i (σ t) u u').2,
    (S.speed_eq i u).trans (S.speed_eq i u').symm⟩

namespace IsEndsClass

variable {P' : PointConfig k} {l : ℕ} {Q' : PointConfig l} {S : Straightening P}
  {S' : Straightening P'} {T : Straightening Q} {T' : Straightening Q'}
  {M M₁ M₂ : Set (EuclideanThree × ℝ)} {v ν v₁ ν₁ v₂ ν₂ : EuclideanThree × ℝ → EuclideanThree}

/-- The part in a half of a collared member whose collars are there those of another member has
the class of that member, when it is the member squeezed into the half. -/
theorem half_width {p q : ℕ} {Γ₀ : EndMoves p} {Γ₁ : EndMoves q}
    (hC : IsCollared M v ν Γ₀ Γ₁) {u u₁ a : ℝ} {f : FramedHom S.word S'.word}
    (h₁ : IsEndsClass M₁ v₁ ν₁ S S' u₁ f) (hb : S.bottom.IsHalf u₁ Γ₀ u a)
    (ht : S'.top.IsHalf u₁ Γ₁ u a)
    (hmid : ∀ x, height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) → (toBox x).1 ∈ Ioo (0 : ℝ) 1 →
      let z := (boxScale (1 / 2) 1 x + toBox.symm (a, 0, 0), u)
      ((x, u₁) ∈ M₁ ↔ z ∈ M) ∧ ((x, u₁) ∈ M₁ →
        (∃ c : ℝ, 0 < c ∧ v z = c • boxScale (1 / 2) 1 (v₁ (x, u₁))) ∧
        ∃ s : ℝ, ν z = boxScale (1 / 2) 1 (ν₁ (x, u₁)) + s • boxScale (1 / 2) 1 (v₁ (x, u₁)))) :
    IsCurveClass ((· + toBox.symm (a, 0, 0)) ⁻¹'
        (slice (collared M Γ₀ Γ₁) u ∩ {x | (toBox x).1 ∈ Ioo a (a + 1 / 2)})) (1 / 2) 1
      (fun x => collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x + toBox.symm (a, 0, 0), u))
      (fun x => collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector
        (x + toBox.symm (a, 0, 0), u)) f := by
  have hC' : IsCollared M₁ v₁ ν₁ S.bottom S'.top :=
    h₁.1.isCollared _ isBottomFn_standard _ isTopFn_standard S S'
  have hv := hC'.isBoxFamily.toIsCurveFamily.isTangentField_slice hC'.isFibreField u₁
  have hr := h₁.2.rescale hv (one_half_pos : (0 : ℝ) < 1 / 2) (one_pos : (0 : ℝ) < 1)
  have hv' := IsTangentField.boxScale hv (one_half_pos : (0 : ℝ) < 1 / 2).ne'
    (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [inv_one, one_div, inv_inv, mul_one] at hr hv'
  rw [one_div]
  set e := toBox.symm (a, (0 : ℝ), (0 : ℝ)) with he
  have hsc : ∀ x, height (boxScale (1 / 2) 1 x + e) = height x ∧
      (toBox (boxScale (1 / 2) 1 x + e)).1 = a + (toBox x).1 / 2 := fun x => by
    rw [← toBox_snd_snd, map_add, toBox_boxScale, he, toBox.apply_symm_apply]
    simp [toBox_snd_snd]
    ring
  have zone : ∀ x, height x ∈ Icc (0 : ℝ) 1 →
      let z := (boxScale (1 / 2) 1 x + e, u)
      ((x, u₁) ∈ collared M₁ S.bottom S'.top ↔
        z ∈ collared M Γ₀ Γ₁ ∧ (toBox z.1).1 ∈ Ioo a (a + 1 / 2)) ∧
      ((x, u₁) ∈ collared M₁ S.bottom S'.top →
        (∃ c : ℝ, 0 < c ∧ collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity z = c • boxScale (1 / 2) 1
          (collaredField S.bottom S'.top v₁ S.bottom.velocity S'.top.velocity (x, u₁))) ∧
        ∃ s : ℝ, collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector z = boxScale (1 / 2) 1
          (collaredField S.bottom S'.top ν₁ S.bottom.normalVector S'.top.normalVector (x, u₁)) +
          s • boxScale (1 / 2) 1
          (collaredField S.bottom S'.top v₁ S.bottom.velocity S'.top.velocity (x, u₁))) := by
    intro x hx z
    obtain ⟨hz, hz1⟩ := hsc x
    have hside : (toBox x).1 ∈ Ioo (0 : ℝ) 1 ↔ (toBox z.1).1 ∈ Ioo a (a + 1 / 2) := by
      simp only [z, hz1, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rcases le_or_gt (height x) (1 / 6) with h | h
    · have hzI : height z.1 ∈ Icc (0 : ℝ) (1 / 6) := by simp only [z, hz]; exact ⟨hx.1, h⟩
      have hm := hC.mem_bottom hzI
      obtain ⟨hl, hf⟩ := hb.lift_iff x
      refine ⟨(hC'.mem_bottom (y := (x, u₁)) ⟨hx.1, h⟩).trans (hl.symm.trans
        (by rw [← hside, hm, and_comm]; simp only [z, hz]; simp only [he])), fun hin => ?_⟩
      obtain ⟨i, hi⟩ := (hC'.mem_bottom (y := (x, u₁)) ⟨hx.1, h⟩).1 hin
      obtain ⟨j, hj, e1, e2⟩ := hf i hi
      have hj' : z = Γ₀.lift j (height z.1, z.2) := by simp only [z, hz]; exact hj
      rw [collaredField_bottom Γ₀ Γ₁ v _ _ hzI.2 hj', collaredField_bottom Γ₀ Γ₁ ν _ _ hzI.2 hj',
        collaredField_bottom S.bottom S'.top v₁ _ _ h hi,
        collaredField_bottom S.bottom S'.top ν₁ _ _ h hi]
      simp only [z, hz]
      exact ⟨⟨1, one_pos, by rw [one_smul, e1]⟩, 0, by rw [zero_smul, add_zero, e2]⟩
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · have hzI : height z.1 ∈ Icc (5 / 6 : ℝ) 1 := by simp only [z, hz]; exact ⟨h', hx.2⟩
      have hm := hC.mem_top hzI
      obtain ⟨hl, hf⟩ := ht.lift_iff x
      refine ⟨(hC'.mem_top (y := (x, u₁)) ⟨h', hx.2⟩).trans (hl.symm.trans
        (by rw [← hside, hm, and_comm]; simp only [z, hz]; simp only [he])), fun hin => ?_⟩
      obtain ⟨i, hi⟩ := (hC'.mem_top (y := (x, u₁)) ⟨h', hx.2⟩).1 hin
      obtain ⟨j, hj, e1, e2⟩ := hf i hi
      have hj' : z = Γ₁.lift j (height z.1, z.2) := by simp only [z, hz]; exact hj
      rw [collaredField_top Γ₀ Γ₁ v _ _ hzI.1 hj', collaredField_top Γ₀ Γ₁ ν _ _ hzI.1 hj',
        collaredField_top S.bottom S'.top v₁ _ _ h' hi,
        collaredField_top S.bottom S'.top ν₁ _ _ h' hi]
      simp only [z, hz]
      exact ⟨⟨1, one_pos, by rw [one_smul, e1]⟩, 0, by rw [zero_smul, add_zero, e2]⟩
    · have hzI : height z.1 ∈ Ioo (1 / 6 : ℝ) (5 / 6) := by simp only [z, hz]; exact ⟨h, h'⟩
      have hxI : height (x, u₁).1 ∈ Ioo (1 / 6 : ℝ) (5 / 6) := ⟨h, h'⟩
      rw [hC.mem_middle hzI, hC'.mem_middle hxI, collaredField_middle Γ₀ Γ₁ v _ _ hzI,
        collaredField_middle Γ₀ Γ₁ ν _ _ hzI, collaredField_middle S.bottom S'.top v₁ _ _ hxI,
        collaredField_middle S.bottom S'.top ν₁ _ _ hxI]
      refine ⟨⟨fun hm => ?_, fun ⟨hm, hs⟩ => (hmid x ⟨h, h'⟩ (hside.2 hs)).1.2 hm⟩, fun hm =>
        (hmid x ⟨h, h'⟩ (hC'.inside _ hm).1).2 hm⟩
      exact ⟨(hmid x ⟨h, h'⟩ (hC'.inside _ hm).1).1.1 hm, hside.1 (hC'.inside _ hm).1⟩
  have hback : ∀ x, boxScale (1 / 2) 1 (boxScale 2 1 x) = x := fun x => by
    rw [boxScale_boxScale]; norm_num [boxScale_one_one]
  have hh : ∀ x, height (boxScale 2 1 x) = height x := fun x => by
    rw [← toBox_snd_snd, toBox_boxScale, toBox_snd_snd, one_mul]
  refine hr.congr_mod hv' ?_ (fun x hx hx' => ?_) fun x hx hx' => ?_
  · ext x
    refine and_congr_left fun hx => ?_
    have := (zone (boxScale 2 1 x) (by rw [hh]; exact hx)).1
    simp only [hback] at this
    simp only [one_div] at this
    exact this
  · have := ((zone (boxScale 2 1 x) (by rw [hh]; exact hx')).2 hx).1
    simp only [hback] at this
    simpa using this
  · have := ((zone (boxScale 2 1 x) (by rw [hh]; exact hx')).2 hx).2
    simp only [hback] at this
    simpa using this

/-- **Tensor product.**  A member between juxtapositions that avoids the plane between the halves
has as class the tensor product of the classes of families that are its halves stretched to the
whole box. -/
theorem eq_tensor {u u₁ u₂ : ℝ} {f : FramedHom (S.juxtapose T).word (S'.juxtapose T').word}
    (hf : IsEndsClass M v ν (S.juxtapose T) (S'.juxtapose T') u f)
    (hsep : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) → (toBox x).1 ≠ 1 / 2)
    {f₁ : FramedHom S.word S'.word} (h₁ : IsEndsClass M₁ v₁ ν₁ S S' u₁ f₁)
    {f₂ : FramedHom T.word T'.word} (h₂ : IsEndsClass M₂ v₂ ν₂ T T' u₂ f₂)
    (hleft : ∀ x, height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) → (toBox x).1 ∈ Ioo (0 : ℝ) 1 →
      let z := (boxScale (1 / 2) 1 x, u)
      ((x, u₁) ∈ M₁ ↔ z ∈ M) ∧ ((x, u₁) ∈ M₁ →
        (∃ c : ℝ, 0 < c ∧ v z = c • boxScale (1 / 2) 1 (v₁ (x, u₁))) ∧
        ∃ s : ℝ, ν z = boxScale (1 / 2) 1 (ν₁ (x, u₁)) + s • boxScale (1 / 2) 1 (v₁ (x, u₁))))
    (hright : ∀ x, height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) → (toBox x).1 ∈ Ioo (0 : ℝ) 1 →
      let z := (boxScale (1 / 2) 1 x + toBox.symm (1 / 2, 0, 0), u)
      ((x, u₂) ∈ M₂ ↔ z ∈ M) ∧ ((x, u₂) ∈ M₂ →
        (∃ c : ℝ, 0 < c ∧ v z = c • boxScale (1 / 2) 1 (v₂ (x, u₂))) ∧
        ∃ s : ℝ, ν z = boxScale (1 / 2) 1 (ν₂ (x, u₂)) + s • boxScale (1 / 2) 1 (v₂ (x, u₂)))) :
    HEq f (FramedHom.tensor f₁ f₂) := by
  set Γ₀ := (S.juxtapose T).bottom with hΓ₀
  set Γ₁ := (S'.juxtapose T').top with hΓ₁
  have hC : IsCollared M v ν Γ₀ Γ₁ :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard _ _
  suffices ∀ {a b : List Bool} (g : FramedHom a b),
      IsCurveClass (slice (collared M Γ₀ Γ₁) u) 1 1
        (fun x => collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, u))
        (fun x => collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, u)) g →
      a = S.word ++ T.word → b = S'.word ++ T'.word → HEq g (FramedHom.tensor f₁ f₂) from
    this f hf.2 (S.word_juxtapose T) (S'.word_juxtapose T')
  intro a b g hg ha hb
  subst ha hb
  refine heq_of_eq ?_
  have hσ₀ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 18 * q.1 - 1 :=
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  have hσ₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 18 * (1 - q.1) - 1 :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const
  have h0 : toBox.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : EuclideanThree) := map_zero toBox.symm
  have g₁ := half_width hC h₁ (a := 0)
    (S.bottom.isHalf_left T.bottom fun i t => S.comap_still (σ := fun h => 18 * h - 1) hσ₀ _ _ i t)
    (S'.top.isHalf_left T'.top fun i t =>
      S'.comap_still (σ := fun h => 18 * (1 - h) - 1) hσ₁ _ _ i t)
    (fun x hx hx1 => by simpa [h0] using hleft x hx hx1)
  have g₂ := half_width hC h₂ (a := 1 / 2)
    (S.bottom.isHalf_right T.bottom fun i t =>
      T.comap_still (σ := fun h => 18 * h - 1) hσ₀ _ _ i t)
    (S'.top.isHalf_right T'.top fun i t =>
      T'.comap_still (σ := fun h => 18 * (1 - h) - 1) hσ₁ _ _ i t) hright
  have hbox := hC.isBoxFamily
  have hin : ∀ x, x ∈ slice (collared M Γ₀ Γ₁) u → height x ∈ Icc (0 : ℝ) 1 →
      (toBox x).1 ∈ Ioo (0 : ℝ) 1 := fun x hx hh => (hbox.inside (x, u) hx hh).1
  have hhe : ∀ (x : EuclideanThree) (r : ℝ), height (x + toBox.symm (r, 0, 0)) = height x :=
    fun x r => by simp [← toBox_snd_snd]
  rw [h0] at g₁
  simp only [add_zero] at g₁
  refine IsCurveClass.eq_tensor (W₁ := 1 / 2) (W₂ := 1 / 2)
    (hbox.isFramedCurve hC.isFibreField hC.isFramingField u) (fun x hx hh => ?_)
    (by rw [add_halves]; exact hg) (g₁.congr ?_ (fun _ _ _ => rfl) fun _ _ _ => rfl)
    (g₂.congr ?_ (fun _ _ _ => rfl) fun _ _ _ => rfl)
  · intro e
    rcases le_or_gt (height x) (1 / 6) with h | h
    · obtain ⟨i, hi⟩ := (hC.mem_bottom (y := (x, u)) ⟨hh.1, h⟩).1 hx
      have h' : (toBox x).1 = (Γ₀.point i (height x, u)).1 := by
        have := congrArg (fun y : EuclideanThree × ℝ => (toBox y.1).1) hi
        simpa [EndMoves.lift] using this
      rw [e, hΓ₀] at h'
      induction i using Fin.addCases with
      | left i =>
        simp [Straightening.bottom, Straightening.juxtapose, EndMoves.juxtapose, EndMoves.comap,
          halfPoint] at h'
        linarith [(S.moves.point_mem i (18 * height x - 1, u)).1.2]
      | right j =>
        simp [Straightening.bottom, Straightening.juxtapose, EndMoves.juxtapose, EndMoves.comap,
          halfPoint] at h'
        linarith [(T.moves.point_mem j (18 * height x - 1, u)).1.1]
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · obtain ⟨i, hi⟩ := (hC.mem_top (y := (x, u)) ⟨h', hh.2⟩).1 hx
      have h'' : (toBox x).1 = (Γ₁.point i (height x, u)).1 := by
        have := congrArg (fun y : EuclideanThree × ℝ => (toBox y.1).1) hi
        simpa [EndMoves.lift] using this
      rw [e, hΓ₁] at h''
      induction i using Fin.addCases with
      | left i =>
        simp [Straightening.top, Straightening.juxtapose, EndMoves.juxtapose, EndMoves.comap,
          halfPoint] at h''
        linarith [(S'.moves.point_mem i (18 * (1 - height x) - 1, u)).1.2]
      | right j =>
        simp [Straightening.top, Straightening.juxtapose, EndMoves.juxtapose, EndMoves.comap,
          halfPoint] at h''
        linarith [(T'.moves.point_mem j (18 * (1 - height x) - 1, u)).1.1]
    · exact hsep x ((hC.mem_middle (y := (x, u)) ⟨h, h'⟩).1 hx) ⟨h, h'⟩ e
  · ext x
    simp only [preimage_id', mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo, zero_add]
    exact ⟨fun ⟨⟨hx, h⟩, hh⟩ => ⟨⟨hx, h.2⟩, hh⟩,
      fun ⟨⟨hx, h⟩, hh⟩ => ⟨⟨hx, (hin x hx hh).1, h⟩, hh⟩⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo, add_halves]
    exact ⟨fun ⟨⟨hx, h⟩, hh⟩ => ⟨⟨hx, h.1⟩, hh⟩, fun ⟨⟨hx, h⟩, hh⟩ =>
      ⟨⟨hx, h, (hin _ hx (by rw [hhe]; exact hh)).2⟩, hh⟩⟩

end IsEndsClass

end HigherFusion.Ribbon
