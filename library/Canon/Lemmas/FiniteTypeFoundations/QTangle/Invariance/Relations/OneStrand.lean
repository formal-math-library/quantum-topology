import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Values
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# The values of zigzags and curls

A strand with one maximum and one minimum has the zigzag, whichever way it runs, and `ν` is its
inverse; a curl has the zigzag times half a chord on the strand, exponentiated, with the sign of
its crossing.

## Main results

* `FiniteTypeFoundations.Relations.compositeValue_zig`, `compositeValue_zag`.
* `FiniteTypeFoundations.Relations.compositeValue_curlRight`, `compositeValue_curlLeft`.
* `FiniteTypeFoundations.Relations.withNu_zig`, `withNu_zag`, `withNu_curlRight`,
  `withNu_curlLeft`.
-/

noncomputable section

namespace FiniteTypeFoundations.Relations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix)
open QTangleDecomposition (IsThreading)

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}

/-- The pieces of a zigzag, read downwards from the first. -/
abbrev zigPlace (down : Bool) : Fin 3 → Fin 1 × ℕ :=
  if down then ![(0, 0), (0, 1), (0, 2)] else ![(0, 2), (0, 1), (0, 0)]

/-- The zigzag does not depend on the direction. -/
theorem glue_zigPlace (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    glue K (zigPlace !a) ![!a, a, !a] Φ = StrandChord.zigzag K Φ := by
  cases a
  · exact glue_zigzag_turned h hG
  · rfl

/-- A strand with a maximum on the right has the zigzag. -/
theorem compositeValue_zig (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    (zig a).compositeValue Φ = StrandChord.zigzag K Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[0], [0, 1, 2], [0, 1, 2], [2]] : List (List (Fin 3))) :=
    ⟨_, rfl⟩
  have ht : (zig a).IsThreading t (zigPlace !a) ![!a, a, !a] := by
    subst ht0
    cases a <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (zigPlace !a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ, ← glue_zigPlace h hG a]
  refine congrArg _ ?_
  subst ht0
  refine (show _ = pull K _ 1 * (pull K _ _ * (pull K _ 1 * 1)) from rfl).trans ?_
  rw [map_one, map_one, one_mul, mul_one, mul_one]
  refine (pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans (pull_three ?_)
  all_goals cases a <;> decide

/-- A strand with a maximum on the left has the zigzag. -/
theorem compositeValue_zag (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    (zag a).compositeValue Φ = StrandChord.zigzag K Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[2], [0, 1, 2], [0, 1, 2], [0]] : List (List (Fin 3))) :=
    ⟨_, rfl⟩
  have ht : (zag a).IsThreading t (zigPlace a) ![!a, a, !a] := by
    subst ht0
    cases a <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (zigPlace a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ, ← glue_zigPlace h hG a]
  have e : (List.ofFn fun j => pull K ((zag a).threadPlace t j)
      ((zag a).levels[j].shape.value Φ)).prod = pull K ![some 2, some 1, some 0] Φ := by
    subst ht0
    refine (show _ = pull K _ 1 * (pull K _ _ * (pull K _ 1 * 1)) from rfl).trans ?_
    rw [map_one, map_one, one_mul, mul_one, mul_one]
    refine (pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans ?_
    · cases a <;> decide
    rw [if_pos rfl, pull_three (by decide), inverse_eq_unit h, ← pullU_skew h]
    rfl
  rw [e, CompletedChordAlgebra.glue_pull_of_injective (e := ![(2 : Fin 3), 1, 0]) (by decide) hP]
  congr 2 <;> funext s <;> revert s <;> cases a <;> decide

/-- The exponential of half a chord on one strand, with a sign. -/
def frame (p : Bool) : CompletedChordAlgebra K (Fin 1) :=
  (if p then rMatrix K (0 : Fin 1) 0 else (rMatrix K (0 : Fin 1) 0)⁻¹).val

theorem frame_mul_frame (p : Bool) :
    (frame p * frame (!p) : CompletedChordAlgebra K (Fin 1)) = 1 := by
  cases p <;> simp [frame]

omit [Algebra ℚ K] in
/-- A series on one piece that is not turned comes out of a gluing onto one strand. -/
theorem glue_beadOn_mul {P : Fin 3 → Fin 1 × ℕ} (hP : Function.Injective P) {r : Fin 3 → Bool}
    {u : Fin 3} (hu : r u = false) (x : CompletedChordAlgebra K (Fin 1))
    (v : CompletedChordAlgebra K (Fin 3)) :
    glue K P r (pull K (beadOn u) x * v) = x * glue K P r v := by
  have hq : Function.Injective fun a : Fin 3 => (a, 0) := fun a b h => (Prod.mk.inj h).1
  have key : ∀ w, glue K P r w =
      glue K P (fun _ => false) (glue K (fun a : Fin 3 => (a, 0)) r w) := fun w =>
    (CompletedChordAlgebra.glue_glue K hq hP r (fun _ => false) hP (fun _ => rfl)
      (fun _ _ _ hlt => Or.inl hlt) (fun a => (Bool.xor_false _).symm) w).symm
  rw [key, key v, CompletedChordAlgebra.glue_mul_of_last hq (S := {u}) ?_ ?_ v]
  · rw [show glue K (fun a : Fin 3 => (a, 0)) r (pull K (beadOn u) x) = pull K (singleStrand u) x
      from CompletedChordAlgebra.glue_pull_single K hq hu x,
      completed_glue_pull_single_mul hP]
    refine congrArg (· * _) ?_
    rw [show singleStrand (P u).1 = (some : Fin 1 → Option (Fin 1)) from funext fun k => by
      rw [singleStrand, if_pos (Subsingleton.elim _ _), Fin.eq_zero k],
      CompletedChordAlgebra.pull_some]
  · intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨hu, fun a ha hab => absurd hab ha⟩
  · exact CompletedChordAlgebra.supportedOn_pull_beadOn u x

/-- The factor `R` of a minimum is the frame of the strand. -/
theorem glue_mul_pairOn_rMatrix {P : Fin 3 → Fin 1 × ℕ} (hP : Function.Injective P)
    {r : Fin 3 → Bool} {u y : Fin 3} (hc : Diagram.IsCup P r u y) (p : Bool)
    (v : CompletedChordAlgebra K (Fin 3)) :
    glue K P r (v * pull K (pairOn u y)
        (if p then (rMatrix K (0 : Fin 2) 1)⁻¹ else rMatrix K (0 : Fin 2) 1).val) =
      frame p * glue K P r v := by
  rw [CompletedChordAlgebra.glue_mul_pull_pairOn_of_isCup hP hc,
    (CompletedChordAlgebra.commute_pull_beadOn u _ v).eq, glue_beadOn_mul hP hc.up]
  refine congrArg (· * _) ?_
  have e := capGlue_rMatrix (R := K) (!p)
  cases p <;> simpa [frame] using e

/-- A curl to the right has the zigzag and its frame. -/
theorem compositeValue_curlRight (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    (curlRight p a).compositeValue Φ = frame p * StrandChord.zigzag K Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[0], [0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [1]] : List (List (Fin 3))) :=
    ⟨_, rfl⟩
  obtain ⟨P, hP0⟩ : ∃ P : Fin 3 → Fin 1 × ℕ,
      P = if a then ![(0, 2), (0, 0), (0, 1)] else ![(0, 0), (0, 2), (0, 1)] := ⟨_, rfl⟩
  have ht : (curlRight p a).IsThreading t P ![!a, !a, a] := by
    subst ht0 hP0
    cases p <;> cases a <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective P := by subst hP0; cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull K ((curlRight p a).threadPlace t j)
      ((curlRight p a).levels[j].shape.value Φ)).prod =
      pairTwist K p * (pull K ![some 2, some 0, some 1] (Ring.inverse Φ) *
        (if p then (rMatrix K (0 : Fin 3) 2)⁻¹ else rMatrix K (0 : Fin 3) 2).val) := by
    subst ht0
    refine (show _ = pull K _ 1 * (pull K _ _ * (pull K _ _ * (pull K _ _ * (pull K _ 1 * 1))))
      from rfl).trans ?_
    rw [map_one, map_one, one_mul, mul_one, mul_one, ← curl_right h p]
    refine congrArg₂ (· * ·) ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans
        (pull_three ?_))
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 3 by decide) _
        (a := 0) (b := 1) ?_ ?_)
      (pull_value_move Φ _ ![some 1, some 0, some 2] ?_))
    all_goals cases p <;> cases a <;> decide
  have hR : ∀ u y : Fin 3, (u = 0 ∧ y = 2 ∨ u = 2 ∧ y = 0) →
      (if p then (rMatrix K (0 : Fin 3) 2)⁻¹ else rMatrix K (0 : Fin 3) 2).val =
        pull K (pairOn u y)
          (if p then (rMatrix K (0 : Fin 2) 1)⁻¹ else rMatrix K (0 : Fin 2) 1).val := by
    intro u y huy
    have e1 : pullU K (pairOn u y) (rMatrix K (0 : Fin 2) 1) = rMatrix K (0 : Fin 3) 2 := by
      rcases huy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pullU_rMatrix_of_filter K _ (by decide) (by decide) (by decide)
      · rw [rMatrix_comm K (i := (0 : Fin 3)) (j := 2) (by decide)]
        exact pullU_rMatrix_of_filter K _ (by decide) (by decide) (by decide)
    rw [← e1, ← map_inv]
    cases p <;> rfl
  have hskew : pull K ![some 2, some 0, some 1] (Ring.inverse Φ) =
      pull K ![some 0, some 2, some 1] Φ := by
    rw [inverse_eq_unit h, ← pullU_skew h]
    exact congrArg Units.val (pullU_pullU_eq K _ _ _ (by decide) h.unit)
  rw [e]
  subst hP0
  cases a
  · rw [glue_pairTwist_mul_of_isCap hP (u := 2) (y := 1) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide), hR 2 0 (Or.inr ⟨rfl, rfl⟩),
      glue_mul_pairOn_rMatrix hP (u := 2) (y := 0) ⟨rfl, by decide, rfl, rfl, by decide⟩, hskew,
      CompletedChordAlgebra.glue_pull_of_injective (e := ![(0 : Fin 3), 2, 1]) (by decide) hP,
      ← glue_zigPlace h hG false]
    congr 3 <;> funext s <;> revert s <;> decide
  · rw [glue_pairTwist_mul_of_isCap hP (u := 1) (y := 2) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide), hR 0 2 (Or.inl ⟨rfl, rfl⟩),
      glue_mul_pairOn_rMatrix hP (u := 0) (y := 2) ⟨rfl, by decide, rfl, rfl, by decide⟩, hskew,
      CompletedChordAlgebra.glue_pull_of_injective (e := ![(0 : Fin 3), 2, 1]) (by decide) hP,
      ← glue_zigPlace h hG true]
    congr 3 <;> funext s <;> revert s <;> decide

/-- A curl to the left has the zigzag and its frame. -/
theorem compositeValue_curlLeft (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    (curlLeft p a).compositeValue Φ = frame p * StrandChord.zigzag K Φ := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[0], [1, 2, 0], [1, 2, 0], [1, 0, 2], [1, 0, 2], [2]] : List (List (Fin 3))) :=
    ⟨_, rfl⟩
  have ht : (curlLeft p a).IsThreading t (zigPlace !a) ![!a, a, !a] := by
    subst ht0
    cases p <;> cases a <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (zigPlace !a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull K ((curlLeft p a).threadPlace t j)
      ((curlLeft p a).levels[j].shape.value Φ)).prod =
      pairTwist K p *
        (Φ * (if p then (rMatrix K (0 : Fin 3) 1)⁻¹ else rMatrix K (0 : Fin 3) 1).val) := by
    subst ht0
    refine (show _ = pull K _ 1 * (pull K _ _ * (pull K _ _ * (pull K _ _ * (pull K _ 1 * 1))))
      from rfl).trans ?_
    rw [map_one, map_one, one_mul, mul_one, mul_one, ← curl_left h p,
      rMatrix_comm K (i := (0 : Fin 3)) (j := 2) (by decide)]
    refine congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 0, some 1] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 1 + 1 < 3 by decide) _
        (a := 2) (b := 0) ?_ ?_)
      (pull_value_move Φ _ ![some 1, some 0, some 2] ?_))
    all_goals cases p <;> cases a <;> decide
  have hR : ∀ u y : Fin 3, (u = 0 ∧ y = 1 ∨ u = 1 ∧ y = 0) →
      (if p then (rMatrix K (0 : Fin 3) 1)⁻¹ else rMatrix K (0 : Fin 3) 1).val =
        pull K (pairOn u y)
          (if p then (rMatrix K (0 : Fin 2) 1)⁻¹ else rMatrix K (0 : Fin 2) 1).val := by
    intro u y huy
    have e1 : pullU K (pairOn u y) (rMatrix K (0 : Fin 2) 1) = rMatrix K (0 : Fin 3) 1 := by
      rcases huy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pullU_rMatrix_of_filter K _ (by decide) (by decide) (by decide)
      · rw [rMatrix_comm K (i := (0 : Fin 3)) (j := 1) (by decide)]
        exact pullU_rMatrix_of_filter K _ (by decide) (by decide) (by decide)
    rw [← e1, ← map_inv]
    cases p <;> rfl
  rw [e]
  cases a
  · rw [glue_pairTwist_mul_of_isCap hP (u := 1) (y := 2) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide), hR 1 0 (Or.inr ⟨rfl, rfl⟩),
      glue_mul_pairOn_rMatrix hP (u := 1) (y := 0) ⟨rfl, by decide, rfl, rfl, by decide⟩]
    exact congrArg _ (glue_zigPlace h hG false)
  · rw [glue_pairTwist_mul_of_isCap hP (u := 2) (y := 1) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide), hR 0 1 (Or.inl ⟨rfl, rfl⟩),
      glue_mul_pairOn_rMatrix hP (u := 0) (y := 1) ⟨rfl, by decide, rfl, rfl, by decide⟩]
    exact congrArg _ (glue_zigPlace h hG true)

/-- The value with powers of `ν` of a diagram with one component. -/
theorem withNu_one (D : QTangleDecomposition (Fin 1)) (n : Fin 1 → ℕ) :
    D.withNu Φ n = nu Φ ^ n 0 * D.compositeValue Φ := by
  unfold QTangleDecomposition.withNu
  rw [Finset.univ_unique, Finset.toList_singleton, List.map_singleton, List.prod_singleton,
    Fin.default_eq_zero]
  refine congrArg (· * _) ?_
  unfold QTangleDecomposition.onComponent
  rw [show (fun y : Fin 1 => if y = 0 then some (0 : Fin 1) else none) = some from
    funext fun y => by rw [Fin.eq_zero y]; rfl, CompletedChordAlgebra.pull_some]

/-- `ν` inverts the zigzag. -/
theorem nu_mul_zigzag_eq_one (h : IsAssociator K Φ) (hG : IsGroupLike Φ) :
    nu Φ * StrandChord.zigzag K Φ = 1 := by
  have e : QTangleDecomposition.zigzag.compositeValue Φ = StrandChord.zigzag K Φ :=
    compositeValue_zig h hG false
  rw [← e]
  exact QTangleDecomposition.nu_mul_zigzag Φ hG.component_zero

theorem withNu_zig (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    (zig a).withNu Φ (zig a).numMinima = 1 := by
  rw [withNu_one, compositeValue_zig h hG, show (zig a).numMinima 0 = 1 by cases a <;> decide,
    pow_one, nu_mul_zigzag_eq_one h hG]

theorem withNu_zag (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    (zag a).withNu Φ (zag a).numMinima = 1 := by
  rw [withNu_one, compositeValue_zag h hG, show (zag a).numMinima 0 = 1 by cases a <;> decide,
    pow_one, nu_mul_zigzag_eq_one h hG]

/-- The frame is central. -/
theorem commute_frame (p : Bool) (x : CompletedChordAlgebra K (Fin 1)) :
    Commute (frame p) x := by
  cases p
  · exact CompletedChordAlgebra.commute_rMatrix_self_inv K 0 x
  · exact CompletedChordAlgebra.commute_rMatrix_self K 0 x

theorem withNu_curlRight (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    (curlRight p a).withNu Φ (curlRight p a).numMinima = frame p := by
  rw [withNu_one, compositeValue_curlRight h hG,
    show (curlRight p a).numMinima 0 = 1 by cases p <;> cases a <;> decide, pow_one, ← mul_assoc,
    ← (commute_frame p _).eq, mul_assoc, nu_mul_zigzag_eq_one h hG, mul_one]

theorem withNu_curlLeft (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    (curlLeft p a).withNu Φ (curlLeft p a).numMinima = frame p := by
  rw [withNu_one, compositeValue_curlLeft h hG,
    show (curlLeft p a).numMinima 0 = 1 by cases p <;> cases a <;> decide, pow_one, ← mul_assoc,
    ← (commute_frame p _).eq, mul_assoc, nu_mul_zigzag_eq_one h hG, mul_one]

end FiniteTypeFoundations.Relations

end
