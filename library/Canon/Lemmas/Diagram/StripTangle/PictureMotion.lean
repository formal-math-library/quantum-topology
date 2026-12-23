/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Drawn
import Canon.Lemmas.Tangle.HeightMotion
import Canon.Lemmas.Tangle.MotionStack
import Canon.Lemmas.Tangle.WordStack

/-!
# Moving pictures inside a diagram

A picture that moves without a cusp may do so inside a larger diagram: between vertical strands, and
between other pictures below and above it.

## Main definitions

* `Diagram.StripTangle.Shows`: the pictures of the diagram of a tangle.
* `Diagram.StripTangle.PicturesMove`: pictures that move to each other.

## Main results

* `Diagram.StripTangle.PicturesMove.inside`: pictures may move inside a diagram.
-/

open Autonomous.WordCat
open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle
open Set TangleB

namespace Diagram.StripTangle

variable {a c a₁ c₁ a₂ c₂ k m n : ℕ} {P P' Q : List (ℕ × (Bool ⊕ Bool) × ℕ)}

/-- The diagram of `T`, with `m` ends at the bottom and `n` at the top, shows the pictures `P`, read
from below. -/
def Shows (m n : ℕ) (P : List (ℕ × (Bool ⊕ Bool) × ℕ)) (T : TangleB a c) : Prop :=
  (T.botWord.length = m ∧ T.topWord.length = n) ∧ ∃ W, T.IsMorseWord W ∧ W.map slabPicture = P

namespace Shows

variable {T : TangleB a c}

/-- A tangle whose diagram shows pictures has an immersed projection. -/
theorem isProjImmersed (h : Shows m n P T) : T.IsProjImmersed := by
  obtain ⟨-, W, hW, -⟩ := h
  exact fun j hj => hW.proj_ne_zero hj

/-- The pictures of a diagram do not depend on the parametrisation. -/
theorem congr {T' : TangleB a c} (h : Shows m n P T) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (e : T.orientedCarrier = T'.orientedCarrier) : Shows m n P T' := by
  obtain ⟨hl, W, hW, hP⟩ := h
  have e' := isReparam_of_orientedCarrier_eq hw hh e
  exact ⟨⟨e'.botWord_eq ▸ hl.1, e'.topWord_eq ▸ hl.2⟩, W, hW.of_orientedCarrier_eq hw hh e, hP⟩

/-- Some components may be reversed. -/
theorem reverse (h : Shows m n P T) (s : Fin a → Bool) (r : Fin c → Bool) :
    Shows m n P (T.reverse s r) := by
  obtain ⟨⟨rfl, rfl⟩, W, hW, rfl⟩ := h
  obtain ⟨W', hW', e⟩ := hW.exists_reverse s r
  have hl := hW.length_botWord_reverse s r
  have e' := map_slabPicture_eq hW'.isPath hW.isPath hl (e true)
  exact ⟨⟨hl, length_eq_of_map_eq hW'.isPath hW.isPath hl e'⟩, W', hW', e'⟩

/-- The box may be rescaled. -/
theorem rescale (h : Shows m n P T) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : Shows m n P (T.rescale f g hf hg hf0 hg0) := by
  obtain ⟨⟨rfl, rfl⟩, W, hW, rfl⟩ := h
  have e : T.IsRescaling (T.rescale f g hf hg hf0 hg0) :=
    ⟨f, g, isRescalingVia_rescale T hf hg hf0 hg0⟩
  exact ⟨⟨congrArg _ e.botWord_eq.symm, congrArg _ e.topWord_eq.symm⟩, W,
    hW.rescale hf hg hf0 hg0, rfl⟩

/-- The pictures of two stacked tangles: first those of the lower one. -/
theorem isProduct {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} (h : IsProduct T₁ T₂ T)
    (h₁ : Shows k n Q T₁) (h₂ : Shows m k P T₂) : Shows m n (P ++ Q) T := by
  obtain ⟨⟨-, rfl⟩, W, hW, rfl⟩ := h₁
  obtain ⟨⟨rfl, -⟩, W', hW', rfl⟩ := h₂
  exact ⟨⟨congrArg _ h.botWord_eq, congrArg _ h.topWord_eq⟩, _, h.isMorseWord hW hW', by simp⟩

/-- The pictures of a tangle on the right of vertical strands. -/
theorem isTensor_right {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} (h : IsTensor T₁ T₂ T)
    (h₁ : Shows k k [] T₁) (h₂ : Shows m n P T₂) :
    Shows (k + m) (k + n) (P.map (wider k 0)) T := by
  obtain ⟨⟨e, e'⟩, W, hW, h0⟩ := h₁
  obtain rfl := List.map_eq_nil_iff.1 h0
  obtain ⟨⟨rfl, rfl⟩, W', hW', rfl⟩ := h₂
  exact ⟨⟨by simp [h.botWord_eq, e], by simp [h.topWord_eq, e']⟩, _, h.isMorseWord_of_left hW hW',
    by simp [slabPicture, wider, Slab.addLeft, e]⟩

/-- The pictures of a tangle on the left of vertical strands. -/
theorem isTensor_left {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} (h : IsTensor T₁ T₂ T)
    (h₁ : Shows m n P T₁) (h₂ : Shows k k [] T₂) :
    Shows (m + k) (n + k) (P.map (wider 0 k)) T := by
  obtain ⟨⟨e, e'⟩, W, hW, h0⟩ := h₂
  obtain rfl := List.map_eq_nil_iff.1 h0
  obtain ⟨⟨rfl, rfl⟩, W', hW', rfl⟩ := h₁
  exact ⟨⟨by simp [h.botWord_eq, e], by simp [h.topWord_eq, e']⟩, _, h.isMorseWord_of_right hW' hW,
    by simp [slabPicture, wider, Slab.addRight, e]⟩

end Shows

/-- A diagram in rows is the diagram of a tangle with vertical ends. -/
theorem exists_shows {w : List (List Elementary)} (h : IsSliced w m n) :
    ∃ (a c : ℕ) (T : TangleB a c), T.HasVerticalEnds ∧ Shows m n (pictures w) T := by
  obtain ⟨u, v, W, hW, e, rfl, rfl⟩ := exists_slabs h
  obtain ⟨a, c, T, -, hv, ⟨rfl, rfl⟩, hT⟩ := exists_isMorseWord_of_isPath W hW
  exact ⟨a, c, T.toTangleB, hv, ⟨rfl, rfl⟩, W, hT, e⟩

/-- Vertical strands of any height. -/
theorem exists_shows_nil (k : ℕ) {h : ℝ} (hh : 0 < h) : ∃ (a c : ℕ) (T : TangleB a c),
    T.HasVerticalEnds ∧ T.height = h ∧ Shows k k [] T := by
  let v : List Bool := .replicate k true
  have hv : Shows k k [] (strands v) :=
    ⟨by simp [strands_botWord, strands_topWord, v], [], isMorseWord_strands v, rfl⟩
  have hg := isIncrDiffeo_mul_left hh
  exact ⟨_, _, (strands v).rescale (fun x => x) (h * ·) isIncrDiffeo_id hg rfl (mul_zero h),
    (strands_hasVerticalEnds v).rescale _ _ _ _, mul_one h, hv.rescale _ _ _ _⟩

/-- The pictures `P` **move to** the pictures `P'`, between `m` ends at the bottom and `n` at the
top: a tangle whose diagram shows `P` moves in its box, without a cusp, to one that shows `P'`. -/
def PicturesMove (m n : ℕ) (P P' : List (ℕ × (Bool ⊕ Bool) × ℕ)) : Prop :=
  ∃ (a c : ℕ) (S S' : TangleB a c), S.HasVerticalEnds ∧ S'.width = S.width ∧
    S'.height = S.height ∧
    MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier ∧
    Shows m n P S ∧ Shows m n P' S'

namespace PicturesMove

/-- A motion of a tangle in its box keeps the numbers of ends. -/
theorem of_movesIn {S S' : TangleB a c} (hv : S.HasVerticalEnds)
    (hw : S'.width = S.width) (hh : S'.height = S.height)
    (hm : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    (h : Shows m n P S) {W : List (Slab RibbonCat.sig)} (hW : S'.IsMorseWord W) :
    PicturesMove m n P (W.map slabPicture) := by
  obtain ⟨F, _, _, hF, hE, -, hi, h0, h1⟩ := hm.exists_family hv subset_rfl
  have e : S.FixedEndIsotopic S' := ⟨F, hF, hE,
    isReparam_of_orientedCarrier_eq (hi 0).2.1.symm (hi 0).2.2.symm h0.symm,
    isReparam_of_orientedCarrier_eq ((hi 1).2.1.trans hw.symm) ((hi 1).2.2.trans hh.symm) h1⟩
  exact ⟨a, c, S, S', hv, hw, hh, hm, h, ⟨e.botWord_eq ▸ h.1.1, e.topWord_eq ▸ h.1.2⟩, W, hW, rfl⟩

/-- Pictures may move on the right of vertical strands. -/
theorem right (h : PicturesMove m n P P') (k : ℕ) :
    PicturesMove (k + m) (k + n) (P.map (wider k 0)) (P'.map (wider k 0)) := by
  obtain ⟨a, c, S, S', hv, hw, hh, hm, hS, hS'⟩ := h
  obtain ⟨a', c', R, hR, e, hR'⟩ := exists_shows_nil k S.height_pos
  have hT := isTensor_tensor R S e
  obtain ⟨T', h', hv', hw', hh', hm'⟩ := hm.isTensor_right hw hh hT
    (tensor_hasVerticalEnds e hR hv) hR'.isProjImmersed
  exact ⟨_, _, _, T', tensor_hasVerticalEnds e hR hv, hw', hh', hm', hR'.isTensor_right hT hS,
    hR'.isTensor_right h' hS'⟩

/-- Pictures may move on the left of vertical strands. -/
theorem left (h : PicturesMove m n P P') (k : ℕ) :
    PicturesMove (m + k) (n + k) (P.map (wider 0 k)) (P'.map (wider 0 k)) := by
  obtain ⟨a, c, S, S', hv, hw, hh, hm, hS, hS'⟩ := h
  obtain ⟨a', c', R, hR, e, hR'⟩ := exists_shows_nil k S.height_pos
  have hT := isTensor_tensor S R e.symm
  obtain ⟨T', h', hv', hw', hh', hm'⟩ := hm.isTensor_left hw hh hT
    (tensor_hasVerticalEnds e.symm hv hR) hR'.isProjImmersed
  exact ⟨_, _, _, T', tensor_hasVerticalEnds e.symm hv hR, hw', hh', hm', hS.isTensor_left hT hR',
    hS'.isTensor_left h' hR'⟩

/-- Pictures may move below others. -/
theorem below (h : PicturesMove m k P P') {T : TangleB a c} (hT : T.HasVerticalEnds)
    (hQ : Shows k n Q T) : PicturesMove m n (P ++ Q) (P' ++ Q) := by
  obtain ⟨a', c', S, S', hv, hw, hh, hm, hS, hS'⟩ := h
  obtain ⟨f, hf, h0, hfw, hx⟩ := exists_rescale_match T S false true
    (hQ.1.1.trans hS.1.2.symm)
  have hT' := hT.rescale hf isIncrDiffeo_id h0 rfl
  have hQ' := hQ.rescale hf isIncrDiffeo_id h0 rfl
  obtain ⟨s₁, s₂, m', n', R, hR⟩ := exists_isProduct_reverse hfw hT' hv (by simpa using hx)
  obtain ⟨s', r', hm'⟩ := hm.exists_reverse le_rfl hw hh s₂ fun _ => false
  have hRv := hR.hasVerticalEnds (hT'.reverse _ _) (hv.reverse _ _)
  obtain ⟨R', h', hv', hw', hh', hmR⟩ := MovesIn.isProduct_right (S := S.reverse _ _)
    (S' := S'.reverse _ _) hm' hw hh hR hRv (hQ'.reverse _ _).isProjImmersed
  exact ⟨_, _, R, R', hRv, hw', hh', hmR, (hQ'.reverse _ _).isProduct hR (hS.reverse _ _),
    (hQ'.reverse _ _).isProduct h' (hS'.reverse _ _)⟩

/-- Pictures may move on top of others. -/
theorem above (h : PicturesMove k n P P') {T : TangleB a c} (hT : T.HasVerticalEnds)
    (hQ : Shows m k Q T) : PicturesMove m n (Q ++ P) (Q ++ P') := by
  obtain ⟨a', c', S, S', hv, hw, hh, hm, hS, hS'⟩ := h
  obtain ⟨f, hf, h0, hfw, hx⟩ := exists_rescale_match T S true false
    (hQ.1.2.trans hS.1.1.symm)
  have hT' := hT.rescale hf isIncrDiffeo_id h0 rfl
  have hQ' := hQ.rescale hf isIncrDiffeo_id h0 rfl
  obtain ⟨s₂, s₁, m', n', R, hR⟩ := exists_isProduct_reverse hfw.symm hv hT'
    fun x => by
      have e := (hx x).symm
      simp only [if_true, Bool.false_eq_true, if_false] at e
      exact e
  obtain ⟨s', r', hm'⟩ := hm.exists_reverse le_rfl hw hh s₂ fun _ => false
  have hRv := hR.hasVerticalEnds (hv.reverse _ _) (hT'.reverse _ _)
  obtain ⟨R', h', hv', hw', hh', hmR⟩ := MovesIn.isProduct_left (S := S.reverse _ _)
    (S' := S'.reverse _ _) hm' hw hh hR hRv (hQ'.reverse _ _).isProjImmersed
  exact ⟨_, _, R, R', hRv, hw', hh', hmR, (hS.reverse _ _).isProduct hR (hQ'.reverse _ _),
    (hS'.reverse _ _).isProduct h' (hQ'.reverse _ _)⟩

/-- **Pictures may move inside a diagram**, between vertical strands and between other pictures. -/
theorem inside (h : PicturesMove m n P P') {u v : List (List Elementary)} {l r b k : ℕ}
    (hu : IsSliced u (l + n + r) k) (hv : IsSliced v b (l + m + r)) :
    PicturesMove b k (pictures v ++ P.map (wider l r) ++ pictures u)
      (pictures v ++ P'.map (wider l r) ++ pictures u) := by
  obtain ⟨_, _, U, hU, hu⟩ := exists_shows hu
  obtain ⟨_, _, V, hV, hv⟩ := exists_shows hv
  have := (((h.right l).left r).above hV hv).below hU hu
  simpa [Function.comp_def, wider_wider] using this

/-- **Two diagrams side by side** move past each other in height. -/
theorem exchange {m' n' : ℕ} {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} (hv₁ : S₁.HasVerticalEnds)
    (hv₂ : S₂.HasVerticalEnds) (h₁ : Shows m n P S₁) (h₂ : Shows m' n' Q S₂) :
    PicturesMove (m + m') (n + n') (Q.map (wider m 0) ++ P.map (wider 0 n'))
      (P.map (wider 0 m') ++ Q.map (wider n 0)) := by
  obtain ⟨⟨rfl, rfl⟩, W₁, hW₁, rfl⟩ := h₁
  obtain ⟨⟨rfl, rfl⟩, W₂, hW₂, rfl⟩ := h₂
  obtain ⟨T₁, e₁, hm₁, hT₁, l₁, l₁'⟩ := hW₁.exists_halves hv₁
  obtain ⟨T₂, e₂, hm₂, hT₂, l₂, l₂'⟩ := hW₂.exists_halves hv₂
  have hi₁ b : (T₁ b).IsProjImmersed := fun j hj => IsMorseWord.proj_ne_zero (e₁ b).2.2.2.2.2 hj
  have hi₂ b : (T₂ b).IsProjImmersed := fun j hj => IsMorseWord.proj_ne_zero (e₂ b).2.2.2.2.2 hj
  have e : (T₁ true).height = (T₂ false).height := (e₁ _).2.2.1.trans (e₂ _).2.2.1.symm
  have hT := isTensor_tensor (T₁ true) (T₂ false) e
  have hTv := tensor_hasVerticalEnds e (e₁ true).1 (e₂ false).1
  obtain ⟨T', h', hv', hw', hh', hm'⟩ := MovesIn.isTensor_left (S := T₁ true) (S' := T₁ false)
    (by rw [(e₁ true).2.1, (e₁ true).2.2.1]; exact hm₁ true false)
    ((e₁ false).2.1.trans (e₁ true).2.1.symm) ((e₁ false).2.2.1.trans (e₁ true).2.2.1.symm) hT hTv
    (hi₂ false)
  obtain ⟨T'', h'', -, hw'', hh'', hm''⟩ := MovesIn.isTensor_right (S := T₂ false) (S' := T₂ true)
    (by rw [(e₂ false).2.1, (e₂ false).2.2.1]; exact hm₂ false true)
    ((e₂ true).2.1.trans (e₂ false).2.1.symm) ((e₂ true).2.2.1.trans (e₂ false).2.2.1.symm) h' hv'
    (hi₁ false)
  rw [hw', hh'] at hm''
  have hh : (tensor (T₁ true) (T₂ false) e).height = 2 := (e₁ true).2.2.1
  have hh2 : T''.height = 2 := hh''.trans (hh'.trans hh)
  have k := (hT.isWordIn_addLeft zero_le_one le_rfl (one_le_two.trans_eq hh.symm)
    (IsMorseWord.isLevelWord_botWord (e₁ true).2.2.2.2.2) (hT₁ true).1 (hT₂ false).1).append
    zero_le_one one_le_two (hT.isWordIn_addRight one_le_two zero_le_one hh.ge l₂' (hT₂ false).2
      (hT₁ true).2)
  have k' := (h''.isWordIn_addRight zero_le_one le_rfl (one_le_two.trans_eq hh2.symm)
    (IsMorseWord.isLevelWord_botWord (e₂ true).2.2.2.2.2) (hT₂ true).1 (hT₁ false).1).append
    zero_le_one one_le_two (h''.isWordIn_addLeft one_le_two zero_le_one hh2.ge l₁' (hT₁ false).2
      (hT₂ true).2)
  rw [← hh] at k
  rw [← hh2] at k'
  refine ⟨_, _, _, T'', hTv, hw''.trans hw', hh''.trans hh', hm'.trans hm'', ⟨⟨?_, ?_⟩, _, k, ?_⟩,
    ⟨?_, ?_⟩, _, k', ?_⟩
  · simp [hT.botWord_eq, (e₁ _).2.2.2.1, (e₂ _).2.2.2.1]
  · simp [hT.topWord_eq, (e₁ _).2.2.2.2.1, (e₂ _).2.2.2.2.1]
  · simp [Function.comp_def, slabPicture, wider, Slab.addLeft, Slab.addRight, (e₁ _).2.2.2.1]
  · simp [h''.botWord_eq, (e₁ _).2.2.2.1, (e₂ _).2.2.2.1]
  · simp [h''.topWord_eq, (e₁ _).2.2.2.2.1, (e₂ _).2.2.2.2.1]
  · simp [Function.comp_def, slabPicture, wider, Slab.addLeft, Slab.addRight, (e₂ _).2.2.2.1]

end PicturesMove

end Diagram.StripTangle
