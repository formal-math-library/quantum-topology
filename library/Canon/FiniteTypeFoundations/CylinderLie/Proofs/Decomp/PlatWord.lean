/-
Every word of slabs is a row of cups, a word of crossings and a row of caps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaTangle
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CurlWords

/-!
# Words as generalised plats

A word of slabs from `v` to `u` has the morphism of cups `+ -` put on the right of `v`, a word of
crossings on all the ends, and caps of ends `+ -` on the right of `u`.  A cup or a cap of the other
sign is one of these signs with crossed legs and a curl, which is a word of the same kinds; a cup
or a cap passes the strands on its right by two crossings each, and what is beside it passes it by
the exchange of disjoint blocks.  Unlike in a plat of arcs, the numbers of cups and caps are
arbitrary.

## Main definitions

* `FiniteTypeFoundations.capSlabs`: caps side by side.

## Main results

* `FiniteTypeFoundations.exists_uprightWord`, `FiniteTypeFoundations.exists_platWord`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen)

noncomputable section

namespace FiniteTypeFoundations

/-- Caps of ends `+ -` side by side, the first highest. -/
def capSlabs : ℕ → List (Slab RibbonCat.sig)
  | 0 => []
  | r + 1 => ⟨pairSigns r, .cap false, []⟩ :: capSlabs r

/-- The caps go from pairs to nothing. -/
theorem isPath_capSlabs : ∀ r, IsPath (pairSigns r) (capSlabs r) []
  | 0 => rfl
  | r + 1 => ⟨by rw [pairSigns_add r 1]; simp [Slab.src, Gen.dom, pairSigns],
      by simpa [Slab.tgt, Gen.cod] using isPath_capSlabs r⟩

/-- Further caps on the right. -/
theorem capSlabs_add (m : ℕ) : ∀ n,
    capSlabs (m + n) = (capSlabs n).map (Slab.addLeft (pairSigns m)) ++ capSlabs m
  | 0 => rfl
  | n + 1 => by
    show ⟨pairSigns (m + n), _, _⟩ :: capSlabs (m + n) = _
    rw [capSlabs_add m n, pairSigns_add]
    rfl

/-- A slab is upright when its cup or cap has the signs `+ -`. -/
def IsUpright (S : Slab RibbonCat.sig) : Prop :=
  match S.gen with
  | .box _ => True
  | .cup s => s = true
  | .cap s => s = false

private theorem exists_split {W' : List (Slab RibbonCat.sig)} {u : List Bool} :
    ∀ {W : List (Slab RibbonCat.sig)} {v : List Bool}, IsPath v (W ++ W') u →
      ∃ m, IsPath v W m ∧ IsPath m W' u
  | [], v, h => ⟨v, rfl, h⟩
  | S :: W, v, h => by
    obtain ⟨m, h₁, h₂⟩ := exists_split (W := W) h.2
    exact ⟨m, ⟨h.1, h₁⟩, h₂⟩

/-- A slab has the morphism of an upright word. -/
theorem exists_uprightSlab (S : Slab RibbonCat.sig) :
    ∃ W, (∀ T ∈ W, IsUpright T) ∧ SameHom S.src S.tgt [S] W := by
  obtain ⟨l, g, r⟩ := S
  have hcurl : ∀ (n : ℤ) (L R : List Bool), ∀ T ∈ twistSlabs n true L R, IsUpright T := by
    intro n L R T hT
    simp only [twistSlabs, List.mem_flatten, List.mem_replicate] at hT
    obtain ⟨_, ⟨-, rfl⟩, hT⟩ := hT
    simp only [curlSlabs, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> simp [IsUpright]
  have hsame : ∀ g : Gen RibbonCat.sig,
      IsPath (l ++ (g.dom ++ r)) [(⟨l, g, r⟩ : Slab RibbonCat.sig)]
      (l ++ (g.cod ++ r)) := fun g => ⟨rfl, rfl⟩
  rcases g with ⟨p, s, t⟩ | (_ | _) | (_ | _)
  · exact ⟨_, by simp [IsUpright], SameHom.refl (hsame _)⟩
  · -- a cup of signs `- +`
    have h₀ := hsame (.cup false)
    have h₁ : IsPath (l ++ r) (⟨l, .cup true, r⟩ :: (twistSlabs 1 true l (false :: r) ++
        [(⟨l, .box (true, true, false), r⟩ : Slab RibbonCat.sig)])) (l ++ false :: true :: r) :=
      ⟨rfl, (show IsPath (l ++ true :: false :: r) _ _ from
        (isPath_twistSlabs 1 true l (false :: r)).append ⟨rfl, rfl⟩)⟩
    refine ⟨_, ?_, SameHom.symm ⟨h₁, h₀, ofWord_cup_flip l true r h₁ h₀⟩⟩
    intro T hT
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | hT | rfl
    exacts [rfl, hcurl _ _ _ T hT, trivial]
  · exact ⟨_, by simp [IsUpright], SameHom.refl (hsame _)⟩
  · exact ⟨_, by simp [IsUpright], SameHom.refl (hsame _)⟩
  · -- a cap of signs `- +`
    let T₁ := twistSlabs (-1) true l (false :: r)
    let T₂ := twistSlabs 1 true l (false :: r)
    let B₁ : List (Slab RibbonCat.sig) := [⟨l, .box (false, false, true), r⟩]
    let B₂ : List (Slab RibbonCat.sig) := [⟨l, .box (true, true, false), r⟩]
    have q₁ : IsPath (l ++ false :: true :: r) B₁ (l ++ true :: false :: r) := ⟨rfl, rfl⟩
    have q₂ : IsPath (l ++ true :: false :: r) B₂ (l ++ false :: true :: r) := ⟨rfl, rfl⟩
    have t₁ : IsPath (l ++ true :: false :: r) T₁ (l ++ true :: false :: r) :=
      isPath_twistSlabs _ _ _ _
    have t₂ : IsPath (l ++ true :: false :: r) T₂ (l ++ true :: false :: r) :=
      isPath_twistSlabs _ _ _ _
    have k₀ : IsPath (S := RibbonCat.sig) (l ++ false :: true :: r) [⟨l, .cap true, r⟩] (l ++ r) :=
      ⟨rfl, rfl⟩
    have k₁ : IsPath (S := RibbonCat.sig) (l ++ true :: false :: r) [⟨l, .cap false, r⟩] (l ++ r) :=
      ⟨rfl, rfl⟩
    refine ⟨B₁ ++ T₁ ++ [⟨l, .cap false, r⟩], ?_, SameHom.symm ?_⟩
    · intro T hT
      simp only [B₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with (rfl | hT) | rfl
      exacts [trivial, hcurl _ _ _ T hT, rfl]
    · have e₁ : SameHom (l ++ true :: false :: r) (l ++ r) [⟨l, .cap false, r⟩]
          (T₂ ++ B₂ ++ [⟨l, .cap true, r⟩]) := by
        refine SameHom.symm ⟨(t₂.append q₂).append k₀, k₁, ?_⟩
        refine (ofWord_congr (by simp [T₂, B₂]) _ ?_).trans (ofWord_cap_flip l true r ?_ k₁)
        all_goals simpa [T₂, B₂, List.append_assoc] using (t₂.append q₂).append k₀
      have e₂ : SameHom (l ++ true :: false :: r) (l ++ true :: false :: r) (T₁ ++ T₂) [] :=
        ⟨t₁.append t₂, rfl, (ofWord_twist_add (-1) 1 true l (false :: r) (t₁.append t₂)
          (isPath_twistSlabs _ _ _ _)).trans (ofWord_congr (twistSlabs_zero _ _ _) _ _)⟩
      have e₃ : SameHom (l ++ false :: true :: r) (l ++ false :: true :: r) (B₁ ++ B₂) [] :=
        ⟨q₁.append q₂, rfl, ofWord_cross_cancel false l false true r _ _⟩
      have m₁ := ((SameHom.refl q₁).append (SameHom.refl t₁)).append e₁
      have m₂ := ((SameHom.refl q₁).append e₂).append ((SameHom.refl q₂).append (SameHom.refl k₀))
      have m₃ := e₃.append (SameHom.refl k₀)
      refine m₁.trans ((?_ : SameHom _ _ _ _).trans m₃)
      simpa [List.append_assoc] using m₂

/-- **Every word has the morphism of an upright word.** -/
theorem exists_uprightWord {v u : List Bool} {W : List (Slab RibbonCat.sig)} (h : IsPath v W u) :
    ∃ W', (∀ T ∈ W', IsUpright T) ∧ SameHom v u W W' := by
  induction W generalizing v with
  | nil => exact ⟨[], by simp, SameHom.refl h⟩
  | cons S W ih =>
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨A, hA, eA⟩ := exists_uprightSlab S
    obtain ⟨B, hB, eB⟩ := ih h'
    exact ⟨A ++ B, fun T hT => (List.mem_append.1 hT).elim (hA T) (hB T), eA.append eB⟩

/-- **A cup is a cup on the right end followed by crossings.** -/
theorem exists_cupSlide : ∀ (r l : List Bool) (s : Bool), ∃ w : List (ℕ × Bool),
    (∀ c ∈ w, c.1 + 1 < (l ++ r ++ [s, !s]).length) ∧
    permuteBy w (l ++ r ++ [s, !s]) = l ++ s :: (!s) :: r ∧
    (∀ {α : Type} (A B : List α) (a b : α), A.length = l.length → B.length = r.length →
      permuteBy w (A ++ B ++ [a, b]) = A ++ a :: b :: B) ∧
    SameHom (l ++ r) (l ++ s :: (!s) :: r) [⟨l, .cup s, r⟩]
      (⟨l ++ r, .cup s, []⟩ :: crossingSlabs w (l ++ r ++ [s, !s]))
  | [], l, s => ⟨[], by simp, by simp [permuteBy], fun A B a b _ hB => by
      simp [List.eq_nil_of_length_eq_zero hB, permuteBy], by
      simpa [crossingSlabs] using SameHom.refl (v := l) (w := l ++ [s, !s])
        (W := [⟨l, .cup s, []⟩]) ⟨by simp [Slab.src, Gen.dom], rfl⟩⟩
  | t :: r, l, s => by
    obtain ⟨w, hw, hp, hT, hs⟩ := exists_cupSlide r (l ++ [t]) s
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hw hp hs
    let c : List (ℕ × Bool) := [(l.length, true), (l.length + 1, true)]
    have e₁ : permuteBy c (l ++ t :: s :: (!s) :: r) = l ++ s :: (!s) :: t :: r := by
      have a := swapAt_append l t s ((!s) :: r)
      have b := swapAt_append (l ++ [s]) t (!s) r
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at b
      simp [c, permuteBy, a, b]
    have e₂ : crossingSlabs c (l ++ t :: s :: (!s) :: r) =
        [⟨l, .box (true, t, s), (!s) :: r⟩, ⟨l ++ [s], .box (true, t, !s), r⟩] := by
      have a := swapAt_append l t s ((!s) :: r)
      have b := crossingSlab_eq (l := l ++ [s]) (s := t) (t := !s) (r := r) (i := l.length + 1) true
        (by simp)
      simp only [List.append_assoc, List.singleton_append] at b
      simp [c, crossingSlabs, a, b, crossingSlab_eq true (rfl : l.length = _)]
    refine ⟨w ++ c, ?_, by rw [permuteBy_append]; simpa using hp ▸ e₁, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · have := hw d hd
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      · simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> (simp; try omega)
    · rintro α A (_ | ⟨z, B⟩) a b hA hB
      · simp at hB
      have h := hT (A ++ [z]) B a b (by simp [hA]) (by simpa using hB)
      have u := swapAt_append A z a (b :: B)
      have v := swapAt_append (A ++ [a]) z b B
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at h v
      simp only [List.append_assoc, List.cons_append] at h ⊢
      rw [permuteBy_append, h]
      simp [c, permuteBy, ← hA, u, v]
    · have hc : IsPath (S := RibbonCat.sig) (l ++ t :: s :: (!s) :: r)
          (crossingSlabs c (l ++ t :: s :: (!s) :: r)) (l ++ s :: (!s) :: t :: r) :=
        e₁ ▸ isPath_crossingSlabs c fun d hd => by
          simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> (simp; try omega)
      have h₀ : IsPath (S := RibbonCat.sig) (l ++ t :: r) [⟨l, .cup s, t :: r⟩]
          (l ++ s :: (!s) :: t :: r) := ⟨rfl, rfl⟩
      have h₁ : IsPath (S := RibbonCat.sig) (l ++ t :: r)
          (⟨l ++ [t], .cup s, r⟩ :: crossingSlabs c (l ++ t :: s :: (!s) :: r))
          (l ++ s :: (!s) :: t :: r) :=
        ⟨by simp [Slab.src, Gen.dom], by simpa [Slab.tgt, Gen.cod] using hc⟩
      refine SameHom.trans (SameHom.symm ⟨h₁, h₀, ?_⟩) ?_
      · exact (ofWord_congr (by rw [e₂]) h₁ (by rw [← e₂]; exact h₁)).trans
          (ofWord_cupRight l s t r _ h₀)
      · have h := hs.append (SameHom.refl hc)
        rw [crossingSlabs_append, List.append_assoc l, List.cons_append, hp]
        simpa using h

/-- **A cap is crossings followed by a cap on the right end.** -/
theorem exists_capSlide : ∀ (r l : List Bool) (s : Bool), ∃ w : List (ℕ × Bool),
    (∀ c ∈ w, c.1 + 1 < (l ++ (!s) :: s :: r).length) ∧
    permuteBy w (l ++ (!s) :: s :: r) = l ++ r ++ [!s, s] ∧
    (∀ {α : Type} (A B : List α) (a b : α), A.length = l.length → B.length = r.length →
      permuteBy w (A ++ a :: b :: B) = A ++ B ++ [a, b]) ∧
    SameHom (l ++ (!s) :: s :: r) (l ++ r) [⟨l, .cap s, r⟩]
      (crossingSlabs w (l ++ (!s) :: s :: r) ++ [⟨l ++ r, .cap s, []⟩])
  | [], l, s => ⟨[], by simp, by simp [permuteBy], fun A B a b _ hB => by
      simp [List.eq_nil_of_length_eq_zero hB, permuteBy], by
      simpa [crossingSlabs] using SameHom.refl (v := l ++ [!s, s]) (w := l)
        (W := [⟨l, .cap s, []⟩])
        ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩⟩
  | t :: r, l, s => by
    obtain ⟨w, hw, hp, hT, hs⟩ := exists_capSlide r (l ++ [t]) s
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hw hp hs
    let c : List (ℕ × Bool) := [(l.length + 1, true), (l.length, true)]
    have e₁ : permuteBy c (l ++ (!s) :: s :: t :: r) = l ++ t :: (!s) :: s :: r := by
      have a := swapAt_append (l ++ [!s]) s t r
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at a
      simp [c, permuteBy, a, swapAt_append]
    have e₂ : crossingSlabs c (l ++ (!s) :: s :: t :: r) =
        [⟨l ++ [!s], .box (true, s, t), r⟩, ⟨l, .box (true, !s, t), s :: r⟩] := by
      have a := swapAt_append (l ++ [!s]) s t r
      have b := crossingSlab_eq (l := l ++ [!s]) (s := s) (t := t) (r := r) (i := l.length + 1) true
        (by simp)
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at a b
      simp [c, crossingSlabs, a, b, crossingSlab_eq true (rfl : l.length = _)]
    have hlt : ∀ d ∈ c, d.1 + 1 < (l ++ (!s) :: s :: t :: r).length := fun d hd => by
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (simp; try omega)
    refine ⟨c ++ w, ?_, by rw [permuteBy_append, e₁]; simpa using hp, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · exact hlt d hd
      · have := hw d hd
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
    · rintro α A (_ | ⟨z, B⟩) a b hA hB
      · simp at hB
      have h := hT (A ++ [z]) B a b (by simp [hA]) (by simpa using hB)
      have u := swapAt_append A a z (b :: B)
      have v := swapAt_append (A ++ [a]) b z B
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at h v
      simp only [List.append_assoc, List.cons_append] at h ⊢
      have e : permuteBy c (A ++ a :: b :: z :: B) = A ++ z :: a :: b :: B := by
        simp [c, permuteBy, ← hA, u, v]
      rw [permuteBy_append, e, h]
    · have hc : IsPath (S := RibbonCat.sig) (l ++ (!s) :: s :: t :: r)
          (crossingSlabs c (l ++ (!s) :: s :: t :: r)) (l ++ t :: (!s) :: s :: r) :=
        e₁ ▸ isPath_crossingSlabs c hlt
      have h₀ : IsPath (S := RibbonCat.sig) (l ++ (!s) :: s :: t :: r)
          [⟨l, .cap s, t :: r⟩] (l ++ t :: r) := ⟨rfl, rfl⟩
      have h₁ : IsPath (S := RibbonCat.sig) (l ++ (!s) :: s :: t :: r)
          (crossingSlabs c (l ++ (!s) :: s :: t :: r) ++ [⟨l ++ [t], .cap s, r⟩])
          (l ++ t :: r) :=
        hc.append ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
      refine SameHom.trans (SameHom.symm ⟨h₁, h₀, ?_⟩) ?_
      · exact (ofWord_congr (by rw [e₂]; rfl) h₁ (by
          have := h₁; rw [e₂] at this; exact this)).trans (ofWord_capLeft l s t r _ h₀)
      · have h := (SameHom.refl hc).append hs
        rw [crossingSlabs_append, e₁, List.append_assoc (crossingSlabs c _)]
        simpa using h

/-- An upright slab on top of a word of crossings is a generalised plat. -/
theorem exists_platStep {M : List Bool} {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < M.length)
    (S : Slab RibbonCat.sig) (hS : IsUpright S) (hp : permuteBy w M = S.src) :
    ∃ (q r : ℕ) (x : List (ℕ × Bool)),
      (∀ c ∈ w ++ x, c.1 + 1 < (M ++ pairSigns q).length) ∧
      permuteBy (w ++ x) (M ++ pairSigns q) = S.tgt ++ pairSigns r ∧
      SameHom M S.tgt (crossingSlabs w M ++ [S])
        ((cupSlabs q).map (Slab.addLeft M) ++ crossingSlabs (w ++ x) (M ++ pairSigns q) ++
          (capSlabs r).map (Slab.addLeft S.tgt)) := by
  have hX : IsPath M (crossingSlabs w M) S.src := hp ▸ isPath_crossingSlabs w hw
  have hlen : M.length = S.src.length := by rw [← hp, length_permuteBy]
  have hall : IsPath M (crossingSlabs w M ++ [S]) S.tgt := hX.append ⟨rfl, rfl⟩
  obtain ⟨l, g, r⟩ := S
  rcases g with ⟨p, s, t⟩ | s | s
  · -- a crossing joins the word of crossings
    change permuteBy w M = l ++ (s :: t :: r) at hp
    change M.length = (l ++ (s :: t :: r)).length at hlen
    change IsPath M _ (l ++ t :: s :: r) at hall
    refine ⟨0, 0, [(l.length, p)], fun d hd => ?_, ?_, ?_⟩
    · show d.1 + 1 < (M ++ []).length
      rw [List.append_nil]
      rcases List.mem_append.1 hd with hd | hd
      · exact hw d hd
      · rw [List.mem_singleton.1 hd, hlen]
        simp
    · show permuteBy _ (M ++ []) = (l ++ t :: s :: r) ++ []
      rw [List.append_nil, List.append_nil, permuteBy_append, hp]
      exact swapAt_append l s t r
    · show SameHom M (l ++ t :: s :: r) _ ([] ++ crossingSlabs _ (M ++ []) ++ [])
      rw [List.append_nil, List.append_nil, List.nil_append, crossingSlabs_append, hp]
      simp only [crossingSlabs, crossingSlab_eq p (rfl : l.length = _)]
      exact SameHom.refl hall
  · -- a cup goes to the bottom
    obtain rfl : s = true := hS
    change permuteBy w M = l ++ r at hp
    change IsPath M (crossingSlabs w M) (l ++ r) at hX
    change M.length = (l ++ r).length at hlen
    obtain ⟨x, hx, hxp, -, hxs⟩ := exists_cupSlide r l true
    obtain ⟨hlift, hwp⟩ := crossingSlabs_append_right [true, false] w M hw
    rw [hp] at hwp
    refine ⟨1, 0, x, fun d hd => ?_, ?_, ?_⟩
    · show d.1 + 1 < (M ++ [true, false]).length
      rcases List.mem_append.1 hd with hd | hd
      · have := hw d hd
        simp only [List.length_append] at this ⊢
        omega
      · have := hx d hd
        simp only [List.length_append, List.length_cons, List.length_nil] at this hlen ⊢
        omega
    · show permuteBy _ (M ++ [true, false]) = (l ++ true :: false :: r) ++ []
      rw [List.append_nil, permuteBy_append, hwp]
      exact hxp
    · have hcup : IsPath (S := RibbonCat.sig) [] [⟨[], .cup true, []⟩] [true, false] := ⟨rfl, rfl⟩
      have hmove : SameHom M (l ++ r ++ [true, false])
          (crossingSlabs w M ++ [⟨l ++ r, .cup true, []⟩])
          ([⟨M, .cup true, []⟩] ++ crossingSlabs w (M ++ [true, false])) := by
        rw [hlift]
        have h := SameHom.exchange hX hcup
        erw [Slab.addRight_nil, List.map_id] at h
        simpa [Slab.addLeft] using h
      show SameHom M (l ++ true :: false :: r) _
        ([⟨M ++ [], .cup true, []⟩] ++ crossingSlabs (w ++ x) (M ++ [true, false]) ++ [])
      rw [List.append_nil, List.append_nil, crossingSlabs_append, hwp]
      refine ((SameHom.refl hX).append hxs).trans ?_
      have hxc : IsPath (l ++ r ++ [true, false]) (crossingSlabs x (l ++ r ++ [true, false]))
          (l ++ true :: false :: r) := hxp ▸ isPath_crossingSlabs x hx
      simpa [List.append_assoc] using hmove.append (SameHom.refl hxc)
  · -- a cap goes to the top
    obtain rfl : s = false := hS
    change permuteBy w M = l ++ (true :: false :: r) at hp
    change IsPath M (crossingSlabs w M) (l ++ (true :: false :: r)) at hX
    change M.length = (l ++ (true :: false :: r)).length at hlen
    obtain ⟨x, hx, hxp, -, hxs⟩ := exists_capSlide r l false
    simp only [Bool.not_false] at hx hxp hxs
    refine ⟨0, 1, x, fun d hd => ?_, ?_, ?_⟩
    · show d.1 + 1 < (M ++ []).length
      rw [List.append_nil]
      rcases List.mem_append.1 hd with hd | hd
      · exact hw d hd
      · rw [hlen]
        exact hx d hd
    · show permuteBy _ (M ++ []) = (l ++ r) ++ [true, false]
      rw [List.append_nil, permuteBy_append, hp, hxp]
    · show SameHom M (l ++ r) _
        ([] ++ crossingSlabs (w ++ x) (M ++ []) ++ [⟨l ++ r ++ [], .cap false, []⟩])
      rw [List.append_nil, List.append_nil, List.nil_append, crossingSlabs_append, hp,
        List.append_assoc]
      exact (SameHom.refl hX).append hxs

/-- **Every upright word is a generalised plat.** -/
private theorem exists_platWord_of_upright {v u : List Bool} {W : List (Slab RibbonCat.sig)}
    (hW : ∀ T ∈ W, IsUpright T) (h : IsPath v W u) :
    ∃ (q r : ℕ) (w : List (ℕ × Bool)),
      (∀ c ∈ w, c.1 + 1 < (v ++ pairSigns q).length) ∧
      permuteBy w (v ++ pairSigns q) = u ++ pairSigns r ∧
      SameHom v u W ((cupSlabs q).map (Slab.addLeft v) ++ crossingSlabs w (v ++ pairSigns q) ++
        (capSlabs r).map (Slab.addLeft u)) := by
  induction W using List.reverseRecOn generalizing u with
  | nil =>
    obtain rfl : v = u := h
    exact ⟨0, 0, [], by simp, rfl, SameHom.refl (W := []) (v := v) (w := v) rfl⟩
  | append_singleton W S ih =>
    obtain ⟨u₀, hW', rfl, htgt⟩ := exists_split h
    obtain rfl : S.tgt = u := htgt
    obtain ⟨q, r, w, hw, hp, hP⟩ := ih (fun T hT => hW T (List.mem_append_left _ hT)) hW'
    have hupS : IsUpright (S.addRight (pairSigns r)) := hW S (by simp)
    obtain ⟨q', r', x, hx, hxp, hX⟩ := exists_platStep hw (S.addRight (pairSigns r)) hupS
      (by rw [Slab.addRight_src]; exact hp)
    rw [Slab.addRight_tgt] at hxp hX
    refine ⟨q + q', r + r', w ++ x, ?_, ?_, ?_⟩
    · rw [pairSigns_add, ← List.append_assoc]
      exact hx
    · rw [pairSigns_add, pairSigns_add, ← List.append_assoc, ← List.append_assoc, hxp]
    · have hC : IsPath v ((cupSlabs q).map (Slab.addLeft v)) (v ++ pairSigns q) := by
        simpa using (isPath_cupSlabs q).addLeft v
      have hK : IsPath (S.tgt ++ pairSigns r) ((capSlabs r).map (Slab.addLeft S.tgt)) S.tgt := by
        simpa using (isPath_capSlabs r).addLeft S.tgt
      have hS : IsPath S.src [S] S.tgt := ⟨rfl, rfl⟩
      have hcross : IsPath (v ++ pairSigns q) (crossingSlabs w (v ++ pairSigns q))
          (S.src ++ pairSigns r) := hp ▸ isPath_crossingSlabs w hw
      -- the slab goes below the caps
      have hex : SameHom (S.src ++ pairSigns r) S.tgt
          ([S.addRight (pairSigns r)] ++ (capSlabs r).map (Slab.addLeft S.tgt))
          ((capSlabs r).map (Slab.addLeft S.src) ++ [S]) := by
        simpa [Slab.addRight] using SameHom.exchange hS (isPath_capSlabs r)
      have h₁ := (hP.append (SameHom.refl hS)).trans (by
        simpa [List.append_assoc] using (SameHom.refl (hC.append hcross)).append hex.symm)
      refine h₁.trans ?_
      have h₂ := ((SameHom.refl hC).append hX).append (SameHom.refl hK)
      rw [cupSlabs_add, capSlabs_add, List.map_append, List.map_append, List.map_map,
        List.map_map, Slab.addLeft_comp_addLeft, Slab.addLeft_comp_addLeft, pairSigns_add,
        ← List.append_assoc v]
      simpa [List.append_assoc] using h₂

/-- **Every word is a generalised plat**: cups on the right, crossings, caps on the right. -/
theorem exists_platWord {v u : List Bool} {W : List (Slab RibbonCat.sig)} (h : IsPath v W u) :
    ∃ (q r : ℕ) (w : List (ℕ × Bool)),
      (∀ c ∈ w, c.1 + 1 < (v ++ pairSigns q).length) ∧
      permuteBy w (v ++ pairSigns q) = u ++ pairSigns r ∧
      SameHom v u W ((cupSlabs q).map (Slab.addLeft v) ++ crossingSlabs w (v ++ pairSigns q) ++
        (capSlabs r).map (Slab.addLeft u)) := by
  obtain ⟨W', hW', e⟩ := exists_uprightWord h
  obtain ⟨q, r, w, hw, hp, hs⟩ := exists_platWord_of_upright hW' e.right
  exact ⟨q, r, w, hw, hp, e.trans hs⟩

end FiniteTypeFoundations

end
