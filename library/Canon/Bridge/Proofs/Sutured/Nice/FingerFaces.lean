/-
The faces after a single finger, also when the face of the finger meets itself across the edge.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Pivot
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Push

/-!
# The faces after one finger

The edge of `t` is pushed across the edge of `a`, both in one face.  That face is cut in two, the
face beyond `a` and the face beyond `t` get one more corner pair each, and the tip of the finger
is a new bigon.  Nothing is assumed about the face beyond `a`: it may be the face of `t` itself.

## Main results

* `Sutured.Nice.sameFace_inl_of_not_sameFace`, `Sutured.Nice.half_inl_le`: the other faces.
* `Sutured.Nice.half_low_le`, `Sutured.Nice.half_high_le`: the two parts of the face.
* `Sutured.Nice.half_le_one_or_exists_inl`: every new face is an old one or a bigon.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {M : SquareMap} {t a : M.Dart}

/-- The map after the edge of `t` is pushed across the edge of `a`. -/
abbrev poked (h : M.CanPush t fun _ : Fin 1 => a) : SquareMap := M.push t _ h

/-- The dart at the tip of the finger. -/
abbrev tipDart (h : M.CanPush t fun _ : Fin 1 => a) (e k : Bool) : (poked h).Dart :=
  .inr (0, e, true, k)

attribute [local implicit_reducible] SquareMap.push

variable (h : M.CanPush t fun _ : Fin 1 => a)

/-- Across the tip. -/
theorem sB_tipDart (e k : Bool) : (poked h).sB (tipDart h e k) = tipDart h (!e) k :=
  push_sB_last h e k

/-- The outside of the tip meets the edge of `a` from beyond. -/
theorem sA_tipDart_outer (e : Bool) :
    (poked h).sA (tipDart h e false) = .inl (alphaEnd (fun _ : Fin 1 => a) (0, e, true)) := rfl

/-- The inside of the tip is a bigon. -/
theorem half_tipDart_inner (e : Bool) : (poked h).half (tipDart h e true) ≤ 1 := by
  refine half_le_of_range (M := poked h) (fun b : Bool => tipDart h b true) ?_ e (by simp)
  exact fun b => ⟨⟨!b, rfl⟩, ⟨!b, (sB_tipDart h b true).symm⟩⟩

/-- Every new face is an old one or a bigon. -/
theorem half_le_one_or_exists_inl (z : (poked h).Dart) :
    (poked h).half z ≤ 1 ∨ ∃ x, (poked h).SameFace z (.inl x) := by
  rcases z with x | ⟨i, e, f, _ | _⟩
  · exact Or.inr ⟨x, .refl _⟩
  · exact Or.inr ⟨_, push_sA_inr_outer h i e f ▸ sameFace_sA _⟩
  · rw [Fin.fin_one_eq_zero i]
    cases f
    · exact Or.inr ⟨_, push_sB_zero h e true ▸ sameFace_sB _⟩
    · exact Or.inl (half_tipDart_inner h e)

/-- The ends of the edge of `a` on its side. -/
theorem sameFace_near (e : Bool) :
    M.SameFace a (alphaEnd (fun _ : Fin 1 => a) (0, e, false)) :=
  sameFace_alphaEnd (a := fun _ : Fin 1 => a) 0 e false

/-- The ends of the edge of `a` from beyond. -/
theorem sameFace_beyond (e : Bool) :
    M.SameFace (M.fA a) (alphaEnd (fun _ : Fin 1 => a) (0, e, true)) :=
  sameFace_alphaEnd (a := fun _ : Fin 1 => a) 0 e true

variable (hs : M.SameFace t a)

include hs in
/-- Off the face of `t` the old faces stay connected. -/
theorem sameFace_inl_of_not_sameFace {x y : M.Dart} (hx : ¬ M.SameFace t x)
    (hxy : M.SameFace x y) : (poked h).SameFace (.inl x) (.inl y) := by
  refine SameFace.lift (N := poked h) _ hxy fun z hz => ⟨?_, ?_⟩
  · by_cases hr : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = z
    swap
    · exact push_sA_inl h hr ▸ sameFace_sA _
    obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
    rw [Fin.fin_one_eq_zero i] at hz ⊢
    cases f
    · exact absurd ((hs.trans (sameFace_near e)).trans hz.symm) hx
    rw [sA_alphaEnd]
    have h₁ : ∀ b, (poked h).SameFace (.inl (alphaEnd (fun _ : Fin 1 => a) (0, b, true)))
        (tipDart h b false) := fun b => by
      show (poked h).SameFace _ (.inr (0, b, true, false))
      rw [← push_sA_alphaEnd h 0 b true]
      exact sameFace_sA _
    exact (h₁ e).trans ((sB_tipDart h e false ▸ sameFace_sB _).trans (h₁ !e).symm)
  · by_cases hr : ∃ q, betaEnd t q = z
    swap
    · exact push_sB_inl h hr ▸ sameFace_sB _
    obtain ⟨⟨e, k⟩, rfl⟩ := hr
    cases k
    · exact absurd ((sameFace_betaEnd e false).trans hz.symm) hx
    rw [sB_betaEnd]
    have h₁ : ∀ b, (poked h).SameFace (.inl (betaEnd t (b, true))) (.inr (0, b, false, true)) :=
      fun b => push_sB_betaEnd h b true ▸ sameFace_sB _
    exact (h₁ e).trans ((push_sA_inr_inner h 0 e false ▸ sameFace_sA _).trans (h₁ !e).symm)

include hs in
/-- Off the face of `t` a face gets one more corner pair for the edge of `a` and one for the edge
of `t`, if they are on it from the other side. -/
theorem half_inl_le {x : M.Dart} (hx : ¬ M.SameFace t x) {k₁ k₂ : ℕ}
    (h₁ : M.SameFace x (M.fA a) → 1 ≤ k₁) (h₂ : M.SameFace x (M.fB t) → 1 ≤ k₂) :
    (poked h).half (.inl x) ≤ M.half x + k₁ + k₂ := by
  classical
  let T₁ : Set (poked h).Dart := if M.SameFace x (M.fA a) then
    {tipDart h false false, tipDart h true false} else ∅
  let T₂ : Set (poked h).Dart := if M.SameFace x (M.fB t) then
    {.inr (0, false, false, true), .inr (0, true, false, true)} else ∅
  refine half_le_of_closed (T := Sum.inl '' {y | M.SameFace x y} ∪ T₁ ∪ T₂) ?_
    (Or.inl (Or.inl ⟨x, .refl x, rfl⟩)) ?_
  · rintro z ((⟨y, hy, rfl⟩ | hz) | hz)
    · refine ⟨?_, ?_⟩
      · by_cases hr : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = y
        swap
        · exact Or.inl (Or.inl ⟨_, sameFace_sA_right.2 hy, (push_sA_inl h hr).symm⟩)
        obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
        rw [Fin.fin_one_eq_zero i] at hy ⊢
        cases f
        · exact absurd ((hs.trans (sameFace_near e)).trans hy.symm) hx
        refine Or.inl (Or.inr ?_)
        rw [push_sA_alphaEnd h 0 e true]
        have : M.SameFace x (M.fA a) := hy.trans (sameFace_beyond e).symm
        cases e <;> simp [T₁, this]
      · by_cases hr : ∃ q, betaEnd t q = y
        swap
        · exact Or.inl (Or.inl ⟨_, sameFace_sB_right.2 hy, (push_sB_inl h hr).symm⟩)
        obtain ⟨⟨e, k⟩, rfl⟩ := hr
        cases k
        · exact absurd ((sameFace_betaEnd e false).trans hy.symm) hx
        refine Or.inr ?_
        rw [push_sB_betaEnd h e true]
        have : M.SameFace x (M.fB t) := hy.trans (sameFace_betaEnd e true).symm
        cases e <;> simp [T₂, this]
    · obtain ⟨e, rfl, hE⟩ : ∃ e, z = tipDart h e false ∧ M.SameFace x (M.fA a) := by
        by_cases hE : M.SameFace x (M.fA a)
        · simp only [T₁, hE, if_true] at hz
          rcases hz with rfl | rfl
          exacts [⟨false, rfl, hE⟩, ⟨true, rfl, hE⟩]
        · simp [T₁, hE] at hz
      refine ⟨Or.inl (Or.inl ⟨_, hE.trans (sameFace_beyond e),
        (sA_tipDart_outer h e).symm⟩), Or.inl (Or.inr ?_)⟩
      rw [sB_tipDart]
      cases e <;> simp [T₁, hE]
    · obtain ⟨e, rfl, hB⟩ : ∃ e, z = (.inr (0, e, false, true) : (poked h).Dart) ∧
          M.SameFace x (M.fB t) := by
        by_cases hB : M.SameFace x (M.fB t)
        · simp only [T₂, hB, if_true] at hz
          rcases hz with rfl | rfl
          exacts [⟨false, rfl, hB⟩, ⟨true, rfl, hB⟩]
        · simp [T₂, hB] at hz
      refine ⟨Or.inr ?_, Or.inl (Or.inl ⟨_, hB.trans (sameFace_betaEnd e true),
        (push_sB_zero h e true).symm⟩)⟩
      rw [push_sA_inr_inner h 0 e false]
      cases e <;> simp [T₂, hB]
  · have hT₁ : T₁.ncard ≤ 2 * k₁ := by
      by_cases hE : M.SameFace x (M.fA a)
      · have := Set.ncard_insert_le (tipDart h false false) {tipDart h true false}
        rw [Set.ncard_singleton] at this
        have := h₁ hE
        simp only [T₁, hE, if_true]
        omega
      · simp [T₁, hE]
    have hT₂ : T₂.ncard ≤ 2 * k₂ := by
      by_cases hB : M.SameFace x (M.fB t)
      · have := Set.ncard_insert_le (.inr (0, false, false, true) : (poked h).Dart)
          {.inr (0, true, false, true)}
        rw [Set.ncard_singleton] at this
        have := h₂ hB
        simp only [T₂, hB, if_true]
        omega
      · simp [T₂, hB]
    have hT₀ := Set.ncard_image_le (f := (Sum.inl : M.Dart → (poked h).Dart))
      (s := {y | M.SameFace x y}) (Set.toFinite _)
    rw [ncard_face] at hT₀
    have := Set.ncard_union_le (Sum.inl '' {y | M.SameFace x y} ∪ T₁) T₂
    have := Set.ncard_union_le (Sum.inl '' {y | M.SameFace x y}) T₁
    omega

include hs in
/-- Faces are not joined by a finger: old darts in one new face were in one face. -/
theorem sameFace_of_inl {x y : M.Dart} (hxy : (poked h).SameFace (.inl x) (.inl y)) :
    M.SameFace x y := by
  let π : (poked h).Dart → Option M.Dart
    | .inl z => some z
    | .inr (_, _, false, false) => some a
    | .inr (_, _, true, false) => some (M.fA a)
    | .inr (_, _, false, true) => some (M.fB t)
    | .inr (_, _, true, true) => none
  let T : Set (poked h).Dart := {z | ∃ w, π z = some w ∧ M.SameFace x w}
  have hcl : ∀ z ∈ T, (poked h).sA z ∈ T ∧ (poked h).sB z ∈ T := by
    rintro (z | ⟨i, e, f, k⟩) ⟨w, hw, hxw⟩
    · obtain rfl := Option.some_injective _ hw
      refine ⟨?_, ?_⟩
      · by_cases hr : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = z
        swap
        · exact ⟨_, congrArg π (push_sA_inl h hr), sameFace_sA_right.2 hxw⟩
        obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
        rw [Fin.fin_one_eq_zero i] at hxw ⊢
        cases f
        · exact ⟨a, congrArg π (push_sA_alphaEnd h 0 e false),
            hxw.trans (sameFace_near e).symm⟩
        · exact ⟨_, congrArg π (push_sA_alphaEnd h 0 e true),
            hxw.trans (sameFace_beyond e).symm⟩
      · by_cases hr : ∃ q, betaEnd t q = z
        swap
        · exact ⟨_, congrArg π (push_sB_inl h hr), sameFace_sB_right.2 hxw⟩
        obtain ⟨⟨e, k⟩, rfl⟩ := hr
        cases k
        · exact ⟨a, congrArg π (push_sB_betaEnd h e false),
            (hxw.trans (sameFace_betaEnd e false).symm).trans hs⟩
        · exact ⟨_, congrArg π (push_sB_betaEnd h e true),
            hxw.trans (sameFace_betaEnd e true).symm⟩
    · rw [Fin.fin_one_eq_zero i] at hw ⊢
      cases f <;> cases k
      · obtain rfl := Option.some_injective _ hw
        exact ⟨⟨_, congrArg π (push_sA_inr_outer h 0 e false), hxw.trans (sameFace_near e)⟩,
          ⟨_, congrArg π (push_sB_zero h e false),
            (hxw.trans hs.symm).trans (sameFace_betaEnd e false)⟩⟩
      · obtain rfl := Option.some_injective _ hw
        exact ⟨⟨_, congrArg π (push_sA_inr_inner h 0 e false), hxw⟩,
          ⟨_, congrArg π (push_sB_zero h e true), hxw.trans (sameFace_betaEnd e true)⟩⟩
      · obtain rfl := Option.some_injective _ hw
        exact ⟨⟨_, congrArg π (push_sA_inr_outer h 0 e true), hxw.trans (sameFace_beyond e)⟩,
          ⟨_, congrArg π (sB_tipDart h e false), hxw⟩⟩
      · exact absurd hw (by simp [π])
  obtain ⟨w, hw, hxw⟩ := hxy.mem_of_closed hcl ⟨x, rfl, .refl x⟩
  exact Option.some_injective _ hw ▸ hxw

/-- The inside of the tip meets no old dart. -/
theorem not_sameFace_tipDart_inner (e : Bool) (x : M.Dart) :
    ¬ (poked h).SameFace (tipDart h e true) (.inl x) := fun hx => by
  obtain ⟨b, hb⟩ := hx.mem_of_closed (T := Set.range fun b : Bool => tipDart h b true)
    (by rintro - ⟨b, rfl⟩; exact ⟨⟨!b, rfl⟩, ⟨!b, (sB_tipDart h b true).symm⟩⟩) ⟨e, rfl⟩
  exact Sum.inr_ne_inl hb

section Parts

variable {j : ℕ} (ha : a = M.corner t j) (hj : j < M.half t) (hstar : ¬ M.SameFace t (M.fB t))

include hstar in
/-- A dart of the face of `t` on the edge of `t` is one of its ends on that side. -/
theorem betaEnd_cases {x : M.Dart} (hx : M.SameFace t x) :
    (∃ q, betaEnd t q = x) → x = M.sB t ∨ x = t := by
  rintro ⟨⟨e, k⟩, rfl⟩
  cases k
  · cases e
    exacts [Or.inl rfl, Or.inr rfl]
  · exact absurd (hx.trans (sameFace_betaEnd e true).symm) hstar

include hstar in
/-- The edge after a corner other than the last is kept. -/
theorem sB_inl_sA_corner {i : ℕ} (hi : i + 1 < M.half t) :
    (poked h).sB (.inl (M.sA (M.corner t i))) = .inl (M.corner t (i + 1)) := by
  rw [push_sB_inl h fun hq => ?_, ← sB_corner_succ, M.sB_sB]
  rcases betaEnd_cases hstar (sameFace_sA_right.2 (sameFace_corner t i)) hq with e | e
  · simpa using congrArg M.parity e
  · have := (corner_inj (by omega) (show M.half t - 1 < M.half t by omega)).1
      (M.sA_injective (e.trans (sA_corner_last t).symm))
    omega

include ha hj in
/-- The edges of the face other than that of `a` are kept, unless the face lies beyond it. -/
theorem sA_inl_corner {i : ℕ} (hi : i < M.half t) (hij : i ≠ j) :
    (poked h).sA (.inl (M.corner t i)) = .inl (M.sA (M.corner t i)) ∨
      ((M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)) ∧
        ∃ e, (poked h).sA (.inl (M.corner t i)) = tipDart h e false ∧
          (poked h).sA (.inl (M.sA (M.corner t i))) = tipDart h (!e) false) := by
  by_cases hq : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = M.corner t i
  swap
  · exact Or.inl (push_sA_inl h hq)
  obtain ⟨⟨q, e, f⟩, hq⟩ := hq
  rw [Fin.fin_one_eq_zero q] at hq
  cases f
  · cases e
    · exact absurd ((corner_inj hi hj).1 ((hq.symm.trans (show _ = a from rfl)).trans ha)) hij
    · have hp := congrArg M.parity hq
      simp [alphaEnd, ha] at hp
  · refine Or.inr ⟨?_, e, ?_, ?_⟩
    · cases e
      · exact Or.inl hq
      · exact Or.inr (by rw [← hq]; simp [alphaEnd, M.sA_fA])
    · rw [← hq]
      exact push_sA_alphaEnd h 0 e true
    · rw [← hq, sA_alphaEnd]
      exact push_sA_alphaEnd h 0 (!e) true

include ha hj hstar in
/-- The part of the face before the edge of `a` is inside a small set of darts, none of them at
a later corner. -/
theorem exists_lowSet {k : ℕ}
    (hk : (∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)) → 1 ≤ k) :
    ∃ S : Set (poked h).Dart, (∀ z ∈ S, (poked h).sA z ∈ S ∧ (poked h).sB z ∈ S) ∧
      .inl (M.sB t) ∈ S ∧ S.ncard ≤ 2 * (j + 1 + k) ∧
      ∀ i, j < i → i < M.half t →
        .inl (M.corner t i) ∉ S ∧ .inl (M.sA (M.corner t i)) ∉ S := by
  classical
  let f : Fin (j + 1) × Bool → (poked h).Dart
    | (i, false) => .inl (M.corner t i)
    | (i, true) => if (i : ℕ) < j then .inl (M.sA (M.corner t i)) else .inr (0, false, false, false)
  let T : Set (poked h).Dart :=
    if ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i) then
      {tipDart h false false, tipDart h true false} else ∅
  refine ⟨Set.range f ∪ T, ?_, Or.inl ⟨(0, false), rfl⟩, ?_, ?_⟩
  · have hzA : (poked h).sA (.inl (M.corner t j)) = .inr (0, false, false, false) := by
      rw [← ha]
      exact push_sA_alphaEnd h 0 false false
    have hzB : (poked h).sB (.inl (M.sB t)) = .inr (0, false, false, false) :=
      push_sB_betaEnd h false false
    rintro z (⟨⟨⟨i, hi⟩, b⟩, rfl⟩ | hz)
    · rcases (show i ≤ j by omega).lt_or_eq with hij | rfl
      · cases b
        · refine ⟨?_, ?_⟩
          · rcases sA_inl_corner h ha hj (i := i) (by omega) hij.ne with e | ⟨hE, e, he, -⟩
            · exact Or.inl ⟨(⟨i, hi⟩, true), by simp only [f, hij, if_true]; exact e.symm⟩
            · refine Or.inr ?_
              have hE' : ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i) :=
                ⟨i, hij, hE⟩
              simp only [f, he, T, if_pos hE']
              cases e <;> simp
          · rcases i with - | i
            · exact Or.inl ⟨(⟨j, by omega⟩, true), by simp [f]; exact hzB.symm⟩
            · refine Or.inl ⟨(⟨i, by omega⟩, true), ?_⟩
              simp only [f, show i < j by omega, if_true]
              rw [← sB_inl_sA_corner h hstar (i := i) (by omega), SquareMap.sB_sB]
        · simp only [f, hij, if_true]
          refine ⟨?_, Or.inl ⟨(⟨i + 1, by omega⟩, false),
            (sB_inl_sA_corner h hstar (i := i) (by omega)).symm⟩⟩
          rcases sA_inl_corner h ha hj (i := i) (by omega) hij.ne with e | ⟨hE, e, -, he⟩
          · exact Or.inl ⟨(⟨i, hi⟩, false), by rw [← e, SquareMap.sA_sA]⟩
          · refine Or.inr ?_
            have hE' : ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i) :=
              ⟨i, hij, hE⟩
            simp only [he, T, if_pos hE']
            cases e <;> simp
      · cases b
        · refine ⟨Or.inl ⟨(⟨i, hi⟩, true), by simp [f]; exact hzA.symm⟩, ?_⟩
          rcases i with - | i
          · exact Or.inl ⟨(⟨0, hi⟩, true), by simp [f]; exact hzB.symm⟩
          · refine Or.inl ⟨(⟨i, by omega⟩, true), ?_⟩
            simp only [f, show i < i + 1 by omega, if_true]
            rw [← sB_inl_sA_corner h hstar (i := i) (by omega), SquareMap.sB_sB]
        · simp only [f, lt_irrefl, if_false]
          exact ⟨Or.inl ⟨(⟨i, hi⟩, false), by rw [← hzA, SquareMap.sA_sA]⟩,
            Or.inl ⟨(⟨0, by omega⟩, false), by rw [← hzB, SquareMap.sB_sB]; rfl⟩⟩
    · by_cases hE : ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)
      swap
      · simp [T, hE] at hz
      obtain ⟨i, hij, hE'⟩ := id hE
      simp only [T, hE, if_true] at hz ⊢
      rcases hz with rfl | rfl <;>
        refine ⟨Or.inl ?_, Or.inr (by rw [sB_tipDart]; simp)⟩ <;> rw [sA_tipDart_outer] <;>
        rcases hE' with e | e
      · exact ⟨(⟨i, by omega⟩, false), by simp [f, alphaEnd, e]⟩
      · exact ⟨(⟨i, by omega⟩, true), by simp [f, alphaEnd, e, hij]⟩
      · exact ⟨(⟨i, by omega⟩, true), by simp [f, alphaEnd, ← M.sA_fA, e, hij]⟩
      · exact ⟨(⟨i, by omega⟩, false), by simp [f, alphaEnd, ← M.sA_fA, e]⟩
  · have h₁ : (Set.range f).ncard ≤ 2 * (j + 1) := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [mul_comm])
    have h₂ : T.ncard ≤ 2 * k := by
      by_cases hE : ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)
      · have := Set.ncard_insert_le (tipDart h false false) {tipDart h true false}
        rw [Set.ncard_singleton] at this
        have := hk hE
        simp only [T, hE, if_true]
        omega
      · simp [T, hE]
    have := Set.ncard_union_le (Set.range f) T
    omega
  · intro i hji hi
    have hT : ∀ y, (.inl y : (poked h).Dart) ∉ T := fun y hy => by
      by_cases hE : ∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i) <;>
        simp [T, hE] at hy
    refine ⟨?_, ?_⟩ <;> rintro (⟨⟨⟨l, hl⟩, b⟩, e⟩ | hy)
    · cases b
      · have := (corner_inj (by omega) hi).1 (Sum.inl_injective e)
        omega
      · by_cases hlj : l < j <;> simp only [f, hlj, if_true, if_false] at e
        · have := congrArg M.parity (Sum.inl_injective e)
          simp at this
        · exact Sum.inr_ne_inl e
    · exact hT _ hy
    · cases b
      · have := congrArg M.parity (Sum.inl_injective e)
        simp at this
      · by_cases hlj : l < j <;> simp only [f, hlj, if_true, if_false] at e
        · have := (corner_inj (by omega) hi).1 (M.sA_injective (Sum.inl_injective e))
          omega
        · exact Sum.inr_ne_inl e
    · exact hT _ hy

include ha hj hstar in
/-- The part of the face before the edge of `a`. -/
theorem half_low_le {k : ℕ}
    (hk : (∃ i < j, M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)) → 1 ≤ k) :
    (poked h).half (.inl (M.sB t)) ≤ j + 1 + k := by
  obtain ⟨S, hS, hmem, hcard, -⟩ := exists_lowSet h ha hj hstar hk
  exact half_le_of_closed hS hmem hcard

include ha hj hstar in
/-- The later corners are not in the first part. -/
theorem not_sameFace_low_part {i : ℕ} (hji : j < i) (hi : i < M.half t) {x : M.Dart}
    (hx : x = M.corner t i ∨ x = M.sA (M.corner t i)) :
    ¬ (poked h).SameFace (.inl (M.sB t)) (.inl x) := fun hsame => by
  obtain ⟨S, hS, hmem, -, hout⟩ := exists_lowSet h ha hj hstar (k := 1) fun _ => le_rfl
  have := hsame.mem_of_closed hS hmem
  rcases hx with rfl | rfl
  exacts [(hout i hji hi).1 this, (hout i hji hi).2 this]

include ha hj hstar in
/-- The part of the face after the edge of `a` is inside a small set of darts, none of them at
an earlier corner. -/
theorem exists_highSet {k : ℕ}
    (hk : (∃ i, j < i ∧ i < M.half t ∧
      (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i))) → 1 ≤ k) :
    ∃ S : Set (poked h).Dart, (∀ z ∈ S, (poked h).sA z ∈ S ∧ (poked h).sB z ∈ S) ∧
      .inl t ∈ S ∧ S.ncard ≤ 2 * (M.half t - j + k) ∧
      ∀ i, i < j → .inl (M.corner t i) ∉ S ∧ .inl (M.sA (M.corner t i)) ∉ S := by
  classical
  let f : Fin (M.half t - j) × Bool → (poked h).Dart
    | (i, true) => .inl (M.sA (M.corner t (j + i)))
    | (i, false) => if 0 < (i : ℕ) then .inl (M.corner t (j + i)) else .inr (0, true, false, false)
  let T : Set (poked h).Dart :=
    if ∃ i, j < i ∧ i < M.half t ∧ (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)) then
      {tipDart h false false, tipDart h true false} else ∅
  have hzB : (poked h).sB (.inl t) = .inr (0, true, false, false) :=
    push_sB_betaEnd h true false
  have hzA : (poked h).sA (.inl (M.sA (M.corner t j))) = .inr (0, true, false, false) := by
    rw [← ha]
    exact push_sA_alphaEnd h 0 true false
  have hlast : f (⟨M.half t - j - 1, by omega⟩, true) = .inl t := by
    simp only [f]
    rw [show j + (M.half t - j - 1) = M.half t - 1 by omega, sA_corner_last]
  refine ⟨Set.range f ∪ T, ?_, Or.inl ⟨(⟨M.half t - j - 1, by omega⟩, true), hlast⟩, ?_, ?_⟩
  · rintro z (⟨⟨⟨i, hi⟩, b⟩, rfl⟩ | hz)
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · cases b
        · simp only [f, lt_irrefl, if_false]
          refine ⟨Or.inl ⟨(⟨0, hi⟩, true), ?_⟩,
            Or.inl ⟨(⟨M.half t - j - 1, by omega⟩, true), ?_⟩⟩
          · rw [← hzA, SquareMap.sA_sA]
            rfl
          · exact hlast.trans (by rw [← hzB, SquareMap.sB_sB])
        · refine ⟨Or.inl ⟨(⟨0, hi⟩, false), by simp [f]; exact hzA.symm⟩, ?_⟩
          simp only [f, add_zero]
          by_cases hil : j + 1 < M.half t
          · refine Or.inl ⟨(⟨1, by omega⟩, false), ?_⟩
            simp only [Nat.zero_lt_one, if_true]
            exact (sB_inl_sA_corner h hstar hil).symm
          · refine Or.inl ⟨(⟨0, hi⟩, false), ?_⟩
            simp only [lt_irrefl, if_false]
            rw [show j = M.half t - 1 by omega, sA_corner_last]
            exact hzB.symm
      · cases b
        · simp only [f, hi0, if_true]
          refine ⟨?_, Or.inl ⟨(⟨i - 1, by omega⟩, true), ?_⟩⟩
          · rcases sA_inl_corner h ha hj (i := j + i) (by omega) (by omega) with e | ⟨hE, e, he, -⟩
            · exact Or.inl ⟨(⟨i, hi⟩, true), e.symm⟩
            · refine Or.inr ?_
              have hE' : ∃ l, j < l ∧ l < M.half t ∧
                  (M.fA a = M.corner t l ∨ M.fA a = M.sA (M.corner t l)) :=
                ⟨j + i, by omega, by omega, hE⟩
              simp only [he, T, if_pos hE']
              cases e <;> simp
          · rw [show j + i = (j + (i - 1)) + 1 by omega,
              ← sB_inl_sA_corner h hstar (i := j + (i - 1)) (by omega), SquareMap.sB_sB]
        · simp only [f]
          refine ⟨?_, ?_⟩
          · rcases sA_inl_corner h ha hj (i := j + i) (by omega) (by omega) with e | ⟨hE, e, -, he⟩
            · exact Or.inl ⟨(⟨i, hi⟩, false),
                by simp only [hi0, if_true]; rw [← e, SquareMap.sA_sA]⟩
            · refine Or.inr ?_
              have hE' : ∃ l, j < l ∧ l < M.half t ∧
                  (M.fA a = M.corner t l ∨ M.fA a = M.sA (M.corner t l)) :=
                ⟨j + i, by omega, by omega, hE⟩
              simp only [he, T, if_pos hE']
              cases e <;> simp
          · by_cases hil : i + 1 < M.half t - j
            · refine Or.inl ⟨(⟨i + 1, hil⟩, false), ?_⟩
              simp only [Nat.succ_pos, if_true]
              exact (sB_inl_sA_corner h hstar (i := j + i) (by omega)).symm
            · refine Or.inl ⟨(⟨0, by omega⟩, false), ?_⟩
              simp only [lt_irrefl, if_false]
              rw [show j + i = M.half t - 1 by omega, sA_corner_last]
              exact hzB.symm
    · by_cases hE : ∃ i, j < i ∧ i < M.half t ∧
          (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i))
      swap
      · simp [T, hE] at hz
      obtain ⟨i, hij, hin, hE'⟩ := id hE
      have hpos : 0 < i - j := by omega
      simp only [T, hE, if_true] at hz ⊢
      rcases hz with rfl | rfl <;>
        refine ⟨Or.inl ?_, Or.inr (by rw [sB_tipDart]; simp)⟩ <;> rw [sA_tipDart_outer] <;>
        rcases hE' with e | e
      · exact ⟨(⟨i - j, by omega⟩, false),
          by simp [f, alphaEnd, e, hij, show j + (i - j) = i by omega]⟩
      · exact ⟨(⟨i - j, by omega⟩, true),
          by simp [f, alphaEnd, e, show j + (i - j) = i by omega]⟩
      · exact ⟨(⟨i - j, by omega⟩, true),
          by simp [f, alphaEnd, ← M.sA_fA, e, show j + (i - j) = i by omega]⟩
      · exact ⟨(⟨i - j, by omega⟩, false),
          by simp [f, alphaEnd, ← M.sA_fA, e, hij, show j + (i - j) = i by omega]⟩
  · have h₁ : (Set.range f).ncard ≤ 2 * (M.half t - j) := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [mul_comm])
    have h₂ : T.ncard ≤ 2 * k := by
      by_cases hE : ∃ i, j < i ∧ i < M.half t ∧
          (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i))
      · have := Set.ncard_insert_le (tipDart h false false) {tipDart h true false}
        rw [Set.ncard_singleton] at this
        have := hk hE
        simp only [T, hE, if_true]
        omega
      · simp [T, hE]
    have := Set.ncard_union_le (Set.range f) T
    omega
  · intro i hij
    have hT : ∀ y, (.inl y : (poked h).Dart) ∉ T := fun y hy => by
      by_cases hE : ∃ i, j < i ∧ i < M.half t ∧
          (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i)) <;> simp [T, hE] at hy
    refine ⟨?_, ?_⟩ <;> rintro (⟨⟨⟨l, hl⟩, b⟩, e⟩ | hy)
    · cases b
      · by_cases hl0 : 0 < l <;> simp only [f, hl0, if_true, if_false] at e
        · have := (corner_inj (by omega) (show i < M.half t by omega)).1 (Sum.inl_injective e)
          omega
        · exact Sum.inr_ne_inl e
      · have := congrArg M.parity (Sum.inl_injective e)
        simp at this
    · exact hT _ hy
    · cases b
      · by_cases hl0 : 0 < l <;> simp only [f, hl0, if_true, if_false] at e
        · have := congrArg M.parity (Sum.inl_injective e)
          simp at this
        · exact Sum.inr_ne_inl e
      · have := (corner_inj (by omega) (show i < M.half t by omega)).1
          (M.sA_injective (Sum.inl_injective e))
        omega
    · exact hT _ hy

include ha hj hstar in
/-- The part of the face after the edge of `a`. -/
theorem half_high_le {k : ℕ}
    (hk : (∃ i, j < i ∧ i < M.half t ∧
      (M.fA a = M.corner t i ∨ M.fA a = M.sA (M.corner t i))) → 1 ≤ k) :
    (poked h).half (.inl t) ≤ M.half t - j + k := by
  obtain ⟨S, hS, hmem, hcard, -⟩ := exists_highSet h ha hj hstar hk
  exact half_le_of_closed hS hmem hcard

include ha hj hstar in
/-- The earlier corners are not in the second part. -/
theorem not_sameFace_high_part {i : ℕ} (hij : i < j) {x : M.Dart}
    (hx : x = M.corner t i ∨ x = M.sA (M.corner t i)) :
    ¬ (poked h).SameFace (.inl t) (.inl x) := fun hsame => by
  obtain ⟨S, hS, hmem, -, hout⟩ := exists_highSet h ha hj hstar (k := 1) fun _ => le_rfl
  have := hsame.mem_of_closed hS hmem
  rcases hx with rfl | rfl
  exacts [(hout i hij).1 this, (hout i hij).2 this]

include ha hj in
/-- An edge of the face other than that of `a` stays in one face, maybe around the tip. -/
theorem sameFace_inl_corner {i : ℕ} (hi : i < M.half t) (hij : i ≠ j) :
    (poked h).SameFace (.inl (M.corner t i)) (.inl (M.sA (M.corner t i))) := by
  rcases sA_inl_corner h ha hj hi hij with e | ⟨-, e, h₁, h₂⟩
  · exact e ▸ sameFace_sA _
  · have h₃ : (poked h).SameFace (tipDart h e false) (tipDart h (!e) false) :=
      sB_tipDart h e false ▸ sameFace_sB _
    rw [← h₁, ← h₂] at h₃
    exact (sameFace_sA _).trans (h₃.trans (sameFace_sA _).symm)

include ha hj hstar in
/-- The corners up to the edge of `a` are in the first part. -/
theorem sameFace_low_part {i : ℕ} (hi : i ≤ j) :
    (poked h).SameFace (.inl (M.sB t)) (.inl (M.corner t i)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans ((sameFace_inl_corner h ha hj (by omega) (by omega)).trans ?_)
    rw [← sB_inl_sA_corner h hstar (i := i) (by omega)]
    exact sameFace_sB _

include ha hj hstar in
/-- The corners from the edge of `a` on are in the second part. -/
theorem sameFace_high_part {i : ℕ} (hji : j ≤ i) (hi : i < M.half t) :
    (poked h).SameFace (.inl t) (.inl (M.sA (M.corner t i))) := by
  induction hg : M.half t - 1 - i generalizing i with
  | zero =>
    rw [show i = M.half t - 1 by omega, sA_corner_last]
    exact .refl _
  | succ g ih =>
    have hnext := sB_inl_sA_corner h hstar (i := i) (by omega)
    refine (ih (i := i + 1) (by omega) (by omega) (by omega)).trans ?_
    refine (sameFace_inl_corner h ha hj (by omega) (by omega)).symm.trans ?_
    rw [← hnext]
    exact (sameFace_sB _).symm

include ha hj hstar in
/-- Every old dart of the face is in one of the two parts. -/
theorem sameFace_part {x : M.Dart} (hx : M.SameFace t x) :
    (poked h).SameFace (.inl t) (.inl x) ∨ (poked h).SameFace (.inl (M.sB t)) (.inl x) := by
  obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hx
  · rcases le_or_gt i j with hij | hij
    · exact Or.inr (sameFace_low_part h ha hj hstar hij)
    · exact Or.inl ((sameFace_high_part h ha hj hstar hij.le hi).trans
        (sameFace_inl_corner h ha hj hi hij.ne').symm)
  · rcases le_or_gt j i with hij | hij
    · exact Or.inl (sameFace_high_part h ha hj hstar hij hi)
    · exact Or.inr ((sameFace_low_part h ha hj hstar hij.le).trans
        (sameFace_inl_corner h ha hj hi hij.ne))

end Parts

end Sutured.Nice
