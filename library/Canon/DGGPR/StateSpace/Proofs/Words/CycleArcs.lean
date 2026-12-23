import Canon.DGGPR.StateSpace.Proofs.Words.CycleReading
import Canon.DGGPR.StateSpace.Proofs.Words.NoClose

/-!
# The arcs of the words in the place of bichrome coupons

The word in the place of a bichrome coupon joins the two red ends of the coupon by an arc and
carries the other strands straight.  So in a word with a colour for every red cycle that is read
with these words no red minimum closes an arc on itself.

## Main results

* `DGGPR.isStraight_cycleReading`: the arcs of the words.
* `DGGPR.noClose_cycleReading`: **no red minimum closes an arc on itself**.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome Lyubashenko.Contraction
open scoped Classical

noncomputable section

namespace DGGPR

universe w v u

section Words

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {δ : κ}

/-- Choices carried along a word beside strands on the right. -/
theorem exists_of_isChain_whisker_right {r : List (TangleEnd κ)} {B : List Bool}
    (hB : B.length = r.length) : ∀ {u : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPath s u t → ∀ {S : List Bool}, S.length = s.length → ∀ {Us : List (List Bool)},
      Us ∈ chains δ (u.map (Slice.whisker · [] r)) →
      ColourSplit.IsChain (S ++ B) (u.map (Slice.whisker · [] r)) Us →
        ∃ U ∈ chains δ u, Us = U.map (· ++ B) ∧ ColourSplit.IsChain S u U
  | [], _, _, _, _, _, Us, h, _ =>
    ⟨[], Finset.mem_singleton_self _, Finset.mem_singleton.1 h, trivial⟩
  | x :: u, _, _, ⟨rfl, hp⟩, S, hS, _, h, h' => by
    obtain ⟨⟨V, Us⟩, hp', rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hV, hUs⟩ := Finset.mem_product.1 hp'
    obtain ⟨⟨A, M, N, R, e, rfl, hA, hM, hN, hc⟩, h'⟩ := h'
    have hA' : A.length = x.left.length := by simpa [Slice.whisker] using hA
    have hM' : M.length = x.gen.src.length := hM
    obtain ⟨R', rfl, rfl⟩ : ∃ R', S = A ++ (M ++ R') ∧ R = R' ++ B := by
      rw [← List.append_assoc] at e
      rcases List.append_eq_append_iff.1 e with ⟨R', e₁, e₂⟩ | ⟨R', e₁, e₂⟩
      · have h₁ := congrArg List.length e₁
        simp only [List.length_append, hS, hA', hM', Slice.src] at h₁
        obtain rfl : R' = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using e₁.symm, by simpa using e₂.symm⟩
      · exact ⟨R', by simpa using e₁, e₂⟩
    have e₁ : A ++ (N ++ (R' ++ B)) = A ++ (N ++ R') ++ B := by simp
    simp only [e₁] at hV h' ⊢
    have hR' : R'.length = x.right.length := by
      simp only [List.length_append, hA', hM', Slice.src] at hS
      omega
    have hlen : (A ++ (N ++ R')).length = x.tgt.length := by
      simp [Slice.tgt, hA', hR', show N.length = x.gen.tgt.length from hN]
    obtain ⟨U, hU, rfl, hc'⟩ := exists_of_isChain_whisker_right hB hp hlen hUs h'
    rw [Slice.tgt_whisker, List.nil_append] at hV
    obtain ⟨A₁, hA₁, B₁, hB₁, e₂⟩ := mem_patterns_append hV
    obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hlen.trans (length_of_mem_patterns hA₁).symm)
    exact ⟨(A ++ (N ++ R')) :: U,
      Finset.mem_image.2 ⟨(_, U), Finset.mem_product.2 ⟨hA₁, hU⟩, rfl⟩, rfl,
      ⟨A, M, N, R', rfl, rfl, hA', hM', hN, hc⟩, hc'⟩

theorem cons_mem_patterns {a : TangleEnd κ} {s : List (TangleEnd κ)} {b : Bool} {S : List Bool} :
    b :: S ∈ patterns δ (a :: s) ↔ (a.1 ≠ δ → b = true) ∧ S ∈ patterns δ s := by
  by_cases ha : a.1 = δ <;> simp [patterns, bits, ha, and_comm]

theorem nil_mem_patterns : ([] : List Bool) ∈ patterns δ ([] : List (TangleEnd κ)) :=
  Finset.mem_singleton_self _

variable (δ) in
/-- All choices carried along the word `u` from the line with the choices `S` end in `T`. -/
def Carries (u : List (Slice κ Coupon)) (S T : List Bool) : Prop :=
  ∀ Us ∈ chains δ u, ColourSplit.IsChain S u Us → top S Us = T

variable {u v : List (Slice κ Coupon)} {S T U : List Bool}

theorem Carries.append (h : Carries δ u S T) (h' : Carries δ v T U) : Carries δ (u ++ v) S U := by
  intro Us hU hc
  obtain ⟨U₁, hU₁, U₂, hU₂, rfl, hc₁, hc₂⟩ := exists_of_isChain_append hU hc
  rw [top_append, h U₁ hU₁ hc₁]
  exact h' U₂ hU₂ (h U₁ hU₁ hc₁ ▸ hc₂)

theorem Carries.left (h : Carries δ u S T) {l : List (TangleEnd κ)} {A : List Bool}
    (hA : A.length = l.length) :
    Carries δ (u.map (Slice.whisker · l [])) (A ++ S) (A ++ T) := by
  intro Us hU hc
  obtain ⟨U, hU', rfl, hc'⟩ := exists_of_isChain_whisker hA hU hc
  rw [top_map_append, h U hU' hc']

theorem top_map_append_right (B : List Bool) : ∀ (S : List Bool) (U : List (List Bool)),
    top (S ++ B) (U.map (· ++ B)) = top S U ++ B
  | _, [] => rfl
  | _, V :: U => top_map_append_right B V U

theorem Carries.right (h : Carries δ u S T) {s t : List (TangleEnd κ)} (hu : IsPath s u t)
    (hS : S.length = s.length) {r : List (TangleEnd κ)} {B : List Bool}
    (hB : B.length = r.length) :
    Carries δ (u.map (Slice.whisker · [] r)) (S ++ B) (T ++ B) := by
  intro Us hU hc
  obtain ⟨U, hU', rfl, hc'⟩ := exists_of_isChain_whisker_right hB hu hS hU hc
  rw [top_map_append_right, h U hU' hc']

/-- The choices above one slice. -/
theorem carries_slice {x : Slice κ Coupon} {A M N B : List Bool} (hA : A.length = x.left.length)
    (hM : M.length = x.gen.src.length) (h : ∀ N' ∈ patterns δ x.gen.tgt,
      IsCarried x.gen M N' → N' = N) :
    Carries δ [x] (A ++ (M ++ B)) (A ++ (N ++ B)) := by
  intro Us hU hc
  obtain ⟨⟨V, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
  obtain ⟨hV, hUs⟩ := Finset.mem_product.1 hp
  obtain rfl : Us = [] := Finset.mem_singleton.1 hUs
  obtain ⟨⟨A', M', N', B', e, rfl, hA', hM', hN', hcar⟩, -⟩ := hc
  obtain ⟨rfl, e₁⟩ := List.append_inj e (hA.trans hA'.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hM.trans hM'.symm)
  obtain ⟨A₁, hA₁, B₁, hB₁, e₂⟩ := mem_patterns_append (s := x.left) (t := x.gen.tgt ++ x.right) hV
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hA.trans (length_of_mem_patterns hA₁).symm)
  obtain ⟨N₁, hN₁, B₂, hB₂, e₃⟩ := mem_patterns_append hB₁
  obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (hN'.trans (length_of_mem_patterns hN₁).symm)
  rw [h N' hN₁ hcar]
  rfl

theorem carries_crossing {l r : List (TangleEnd κ)} {A B : List Bool} (hA : A.length = l.length)
    (a b : TangleEnd κ) (o p q : Bool) :
    Carries (Coupon := Coupon) δ [⟨l, .crossing a b o, r⟩] (A ++ p :: q :: B)
      (A ++ q :: p :: B) :=
  carries_slice (M := [p, q]) (N := [q, p]) hA rfl (by
    rintro N' - ⟨p', q', e, rfl⟩
    cases e
    rfl)

theorem carries_cap {l r : List (TangleEnd κ)} {A B : List Bool} (hA : A.length = l.length)
    (a : TangleEnd κ) (p q : Bool) :
    Carries (Coupon := Coupon) δ [⟨l, .cap a, r⟩] (A ++ p :: q :: B) (A ++ B) :=
  carries_slice (M := [p, q]) (N := []) hA rfl (fun N' h _ => by
    simpa [Generator.tgt, patterns] using h)

theorem eq_constPattern : ∀ {s : List (TangleEnd κ)} {S : List Bool}, S ∈ patterns δ s →
    (∀ e ∈ s, e.1 ≠ δ) → S = constPattern δ true s
  | [], S, h, _ => Finset.mem_singleton.1 h
  | a :: s, _, h, hs => by
    obtain ⟨⟨b, S⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hS⟩ := Finset.mem_product.1 hp
    have ha := hs a List.mem_cons_self
    refine List.cons_eq_cons.2 ⟨?_, eq_constPattern hS fun e he => hs e (List.mem_cons_of_mem a he)⟩
    simpa [bits, ha] using hb

theorem carries_coupon {l r s t : List (TangleEnd κ)} {A B M : List Bool}
    (hA : A.length = l.length) (f : Coupon s t) (hM : M.length = s.length)
    (ht : ∀ e ∈ t, e.1 ≠ δ) :
    Carries δ [⟨l, .coupon f, r⟩] (A ++ (M ++ B)) (A ++ (List.replicate t.length true ++ B)) :=
  carries_slice hA hM (fun N' h _ => by
    rw [eq_constPattern h ht]
    simp [constPattern, Generator.tgt, List.map_const'])

theorem carries_passRight (a : TangleEnd κ) (o p : Bool) : ∀ {s : List (TangleEnd κ)}
    {S : List Bool}, S.length = s.length →
      Carries (Coupon := Coupon) δ (passRight a o s) (p :: S) (S ++ [p])
  | [], S, hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    intro Us hU _
    obtain rfl := Finset.mem_singleton.1 hU
    rfl
  | c :: s, q :: S, hS =>
    (carries_crossing (l := []) (A := []) rfl a c o p q).append
      ((carries_passRight a o p (Nat.succ.inj hS)).left (l := [c]) (A := [q]) rfl)

theorem carries_braidWord (o : Bool) {t : List (TangleEnd κ)} {T : List Bool}
    (hT : T.length = t.length) : ∀ {s : List (TangleEnd κ)} {S : List Bool}, S.length = s.length →
      Carries (Coupon := Coupon) δ (braidWord o s t) (S ++ T) (T ++ S)
  | [], S, hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    intro Us hU _
    obtain rfl := Finset.mem_singleton.1 hU
    simp [top]
  | a :: s, p :: S, hS => by
    have h := ((carries_braidWord o hT (Nat.succ.inj hS)).left (l := [a]) (A := [p]) rfl).append
      ((carries_passRight (Coupon := Coupon) (δ := δ) a o p hT).right (isPath_passRight a o t)
        (by simp [hT]) (r := s) (B := S) (Nat.succ.inj hS))
    simpa [braidWord] using h

section Finger

variable {F G F' : κ} {p : TangleEnd κ}

theorem carries_emissionWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (hp : p.1 ≠ δ) (hG : G ≠ δ) (hF : F ≠ δ) (e : TangleEnd κ) (x : Bool) :
    Carries δ (emissionWord h e) [x, true] [x, true, true] := by
  have h₁ := carries_coupon (δ := δ) (l := [e]) (r := []) (A := [x]) (B := []) rfl h
    (M := [true]) rfl (by simp [hp, hG, hF])
  exact h₁.append ((carries_crossing (l := []) (A := []) rfl e (G, false) true x true).append
    ((carries_crossing (l := []) (A := []) rfl (G, false) e true true x).append
      (carries_cap (l := [e]) (A := [x]) rfl (G, false) true true)))

theorem carries_fingerWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (hp : p.1 ≠ δ) (hG : G ≠ δ) (hF : F ≠ δ) (e : TangleEnd κ) (x : Bool)
    {L : List (TangleEnd κ)} {S : List Bool} (hS : S.length = L.length) :
    Carries δ (fingerWord h e L) (x :: (S ++ [true])) (x :: true :: (S ++ [true])) := by
  have h₁ := (carries_braidWord (Coupon := Coupon) (δ := δ) true (t := [p]) (T := [true]) rfl
    hS).left (l := [e]) (A := [x]) rfl
  have h₂ := (carries_emissionWord h hp hG hF e x).right (isPath_emissionWord h e) rfl hS
  have h₃ := (carries_braidWord (Coupon := Coupon) (δ := δ) false hS (s := [p]) (S := [true])
    rfl).left (l := [e, (F, true)]) (A := [x, true]) rfl
  exact h₁.append (h₂.append h₃)

variable {base : κ → Prop}
  {h : ∀ p : TangleEnd κ, base p.1 → Coupon [p] [(G, false), (G, true), (F, true), p]}

theorem carries_coactionWord {M : List (TangleEnd κ)} (hM : IsBased base M) (hδ : ¬ base δ)
    (hG : G ≠ δ) (hF : F ≠ δ) (e : TangleEnd κ) (x : Bool) {S : List Bool}
    (hS : S ∈ patterns δ M) :
    Carries δ (coactionWord h e M) (x :: S) (x :: true :: S) := by
  obtain ⟨A, B, p, hp, rfl, he⟩ := exists_coactionWord_eq h e hM
  have hpδ : p.1 ≠ δ := fun h => hδ (h ▸ hp)
  obtain ⟨SA, hA, _, hpB, rfl⟩ := mem_patterns_append hS
  obtain ⟨⟨b, SB⟩, hb, rfl⟩ := Finset.mem_image.1 hpB
  obtain ⟨hb, hB⟩ := Finset.mem_product.1 hb
  obtain rfl : b = true := by simpa [bits, hpδ] using hb
  have h₁ := (carries_fingerWord (h p hp) hpδ hG hF e x (length_of_mem_patterns hA)).right
    (isPath_fingerWord (h p hp) e A) (by simp [length_of_mem_patterns hA])
    (length_of_mem_patterns hB)
  rw [he]
  simpa using h₁

end Finger

/-- A word without minima and without coupons at the colour `δ` carries the choice `true` to
itself. -/
theorem eq_constChain_of_ne_cup : ∀ {u : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPlain (· = δ) s t u → (∀ x ∈ u, ∀ a, x.gen ≠ .cup a) → ∀ {Us : List (List Bool)},
      Us ∈ chains δ u → ColourSplit.IsChain (constPattern δ true s) u Us → Us = constChain δ true u
  | [], _, _, _, _, Us, h, _ => Finset.mem_singleton.1 h
  | ⟨l, g, r⟩ :: u, _, _, ⟨⟨rfl, hp⟩, hb⟩, hu, _, h, h' => by
    obtain ⟨⟨V, Us⟩, hp', rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hV, hUs⟩ := Finset.mem_product.1 hp'
    obtain ⟨⟨A, M, N, R, e, rfl, hA, hM, hN, hc⟩, h'⟩ := h'
    have hl : ∀ {s t : List (TangleEnd κ)}, constPattern δ true (s ++ t) =
      constPattern δ true s ++ constPattern δ true t := List.map_append
    rw [Slice.src, hl, hl] at e
    obtain ⟨rfl, e₁⟩ := List.append_inj e (by simpa [constPattern] using hA.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (by simpa [constPattern] using hM.symm)
    obtain ⟨A₁, hA₁, B₁, hB₁, e₂⟩ := mem_patterns_append (s := l) (t := g.tgt ++ r) hV
    obtain ⟨-, rfl⟩ := List.append_inj e₂ (hA.trans (length_of_mem_patterns hA₁).symm)
    obtain ⟨N₁, hN₁, B₂, hB₂, e₃⟩ := mem_patterns_append hB₁
    obtain ⟨rfl, -⟩ := List.append_inj e₃ (hN.trans (length_of_mem_patterns hN₁).symm)
    obtain rfl : N = constPattern δ true g.tgt := by
      cases g with
      | crossing a b o =>
        obtain ⟨p, q, e, rfl⟩ := hc
        simp only [Generator.src, constPattern, List.map_cons, ite_self, List.map_nil,
          List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [constPattern, Generator.tgt]
      | cup a => exact absurd rfl (hu _ List.mem_cons_self a)
      | cap a => exact eq_constPattern hN₁ (by simp [Generator.tgt])
      | coupon f =>
        exact eq_constPattern hN₁ fun e he =>
          hb _ List.mem_cons_self _ _ f rfl e (List.mem_append_right _ he)
    have e₄ : constPattern δ true l ++ (constPattern δ true g.tgt ++ constPattern δ true r) =
        constPattern δ true (⟨l, g, r⟩ : Slice κ Coupon).tgt := by rw [Slice.tgt, hl, hl]
    simp only [e₄] at h' ⊢
    exact List.cons_eq_cons.2 ⟨rfl,
      eq_constChain_of_ne_cup ⟨hp, fun y hy => hb y (List.mem_cons_of_mem _ hy)⟩
        (fun y hy => hu y (List.mem_cons_of_mem _ hy)) hUs h'⟩

theorem gen_ne_cup_of_mem_braidWord (o : Bool) (t : List (TangleEnd κ)) :
    ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon}, x ∈ braidWord o s t → ∀ a, x.gen ≠ .cup a
  | [], _, h => absurd h List.not_mem_nil
  | c :: s, x, h => by
    simp only [braidWord, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact gen_ne_cup_of_mem_braidWord o t (x := y) hy
    · obtain ⟨p, q, e⟩ := gen_ne_coupon_of_mem_passRight c o hy
      simp [Slice.whisker, e]

/-- A coupon without ends of the colour `δ`. -/
theorem isStraight_coupon {s t : List (TangleEnd κ)} (f : Coupon s t) (hf : ∀ e ∈ s ++ t, e.1 ≠ δ)
    (M : List (TangleEnd κ)) : IsStraight δ s t M [⟨[], .coupon f, M⟩] := by
  refine ⟨fun S hS B _ Us hU hc => ⟨true, eq_constPattern hS fun e he =>
    hf e (List.mem_append_left _ he), ?_⟩, fun Us hU hc _ => ?_⟩
  · have h := carries_coupon (l := []) (r := M) (A := []) (B := B) rfl f (length_of_mem_patterns hS)
      (fun e he => hf e (List.mem_append_right _ he)) Us hU hc
    simpa [constPattern, List.map_const'] using h
  · refine eq_constChain_of_ne_cup (u := [(⟨[], .coupon f, M⟩ : Slice κ Coupon)]) (t := t ++ M)
      ⟨⟨rfl, rfl⟩, ?_⟩ (by simp) hU hc
    rintro y hy s' t' f' hf' a ha
    obtain rfl := List.mem_singleton.1 hy
    cases hf'
    exact hf a ha

section Legs

variable {F G F' : κ} {base : κ → Prop}
  {h : ∀ p : TangleEnd κ, base p.1 → Coupon [p] [(G, false), (G, true), (F, true), p]}

theorem isStraight_legWord {M : List (TangleEnd κ)} (hM : IsBased base M) (hδ : ¬ base δ)
    (hG : G ≠ δ) (hF : F ≠ δ) (e : TangleEnd κ) :
    IsStraight δ [e.flip, e] [(F, true)] M (legWord h e M) := by
  refine ⟨fun S hS B hB Us hU hc => ?_, fun Us hU hc _ => ?_⟩
  · obtain ⟨U₁, hU₁, U₂, hU₂, rfl, hc₁, hc₂⟩ := exists_of_isChain_append hU hc
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (length_of_mem_patterns hS)
    have e₁ := (carries_coactionWord (h := h) hM hδ hG hF e q hB).left (l := [e.flip]) (A := [p])
      rfl U₁ hU₁ hc₁
    rw [top_append]
    obtain ⟨V, U₂, ⟨⟨A, M', N, R, e₂, rfl, hA, hM', hN, b, rfl⟩, hc₃⟩, rfl⟩ :
        ∃ V U₂', (IsStep (⟨[], .cap e.flip, (F, true) :: M⟩ : Slice κ Coupon)
          (top ([p, q] ++ B) U₁) V ∧ ColourSplit.IsChain V [] U₂') ∧ U₂ = V :: U₂' := by
      cases U₂ with
      | nil => exact hc₂.elim
      | cons V U₂ => exact ⟨V, U₂, hc₂, rfl⟩
    obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
    obtain rfl : N = [] := List.length_eq_zero_iff.1 hN
    obtain ⟨hp, hq, rfl⟩ : p = b ∧ q = b ∧ R = true :: B := by
      simpa [eq_comm] using e₁.symm.trans e₂
    subst hp hq
    refine ⟨q, ?_, ?_⟩
    · have hq : e.1 ≠ δ → q = true := fun he => by
        simpa [patterns, bits, TangleEnd.flip, he] using hS
      by_cases he : e.1 = δ
      · simp [constPattern, TangleEnd.flip, he]
      · simp [constPattern, hq he]
    · obtain rfl : U₂ = [] := by
        cases U₂ with
        | nil => rfl
        | cons => exact hc₃.elim
      simp [constPattern, hF, top]
  · refine eq_constChain_of_ne_cup (isPlain_legWord h hM (by rintro x hx rfl; exact hδ hx) hG hF e)
      ?_ hU hc
    obtain ⟨A, B, p, hp, rfl, he⟩ := exists_coactionWord_eq h e hM
    simp only [legWord, he, fingerWord, List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨fun y hy => gen_ne_cup_of_mem_braidWord _ _ (x := y) hy,
      by simp [emissionWord, Slice.whisker],
      fun y hy => gen_ne_cup_of_mem_braidWord _ _ (x := y) hy⟩, by simp⟩

/-- The word of a coupon above which a strand `x` leaves and comes back joins its ends. -/
theorem isStraight_endWord {M : List (TangleEnd κ)} (hM : IsBased base M) (hδ : ¬ base δ)
    (hG : G ≠ δ) (hF : F ≠ δ) (hF' : F' ≠ δ) (ev : Coupon [(F', true), (F, true)] []) (x : κ) :
    IsStraight δ [(F', true)] [(x, true), (x, false)] M (endWord h ev x M) := by
  have hl := isStraight_legWord (h := h) (M := (x, true) :: (x, false) :: M)
    (hM.append_left [(x, true), (x, false)]) hδ hG hF (x, false)
  set w := legWord h (x, false) ((x, true) :: (x, false) :: M)
  -- the choices on the lines
  have key : ∀ (B : List Bool), B ∈ patterns δ M → ∀ Us ∈ chains δ (endWord h ev x M),
      ColourSplit.IsChain (true :: B) (endWord h ev x M) Us → ∃ p : Bool, ∃ U ∈ chains δ w,
        (x ≠ δ → p = true) ∧ ColourSplit.IsChain (p :: p :: p :: p :: B) w U ∧
        top (p :: p :: p :: p :: B) U = true :: p :: p :: B ∧
        Us = (true :: p :: p :: B) :: (true :: p :: p :: p :: p :: B) ::
          (U.map (true :: ·) ++ [p :: p :: B]) := by
    intro B hB Us hU hc
    obtain ⟨⟨V₁, Us⟩, hp₁, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hV₁, hUs₁⟩ := Finset.mem_product.1 hp₁
    obtain ⟨⟨V₂, Us⟩, hp₂, rfl⟩ := Finset.mem_image.1 hUs₁
    obtain ⟨hV₂, hUs₂⟩ := Finset.mem_product.1 hp₂
    obtain ⟨⟨A₁, M₁, N₁, R₁, e₁, rfl, hA₁, hM₁, hN₁, p, rfl⟩,
      ⟨A₂, M₂, N₂, R₂, e₂, rfl, hA₂, hM₂, hN₂, q, rfl⟩, hc₃⟩ := hc
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show A₁.length = 1 from hA₁)
    obtain rfl := List.length_eq_zero_iff.1 (show M₁.length = 0 from hM₁)
    obtain ⟨rfl, rfl⟩ : true = a ∧ B = R₁ := by simpa using e₁
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show A₂.length = 2 from hA₂)
    obtain rfl := List.length_eq_zero_iff.1 (show M₂.length = 0 from hM₂)
    obtain ⟨rfl, rfl, rfl⟩ : true = a ∧ p = b ∧ p :: B = R₂ := by simpa using e₂
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl, hc₄, hc₅⟩ := exists_of_isChain_append hUs₂ hc₃
    obtain ⟨U, hU', rfl, hc₆⟩ := exists_of_isChain_whisker (A := [true])
      (S := [p, q] ++ (q :: p :: B)) (l := [(F', true)]) rfl hU₁ hc₄
    have hV : (x ≠ δ → p = true) ∧ (x ≠ δ → q = true) := by
      have h : true :: p :: q :: q :: p :: B ∈
        patterns δ ((F', true) :: (x, true) :: (x, false) :: (x, true) :: (x, false) :: M) := hV₂
      simp only [cons_mem_patterns] at h
      exact ⟨h.2.1, h.2.2.1⟩
    obtain ⟨b, e₃, e₄⟩ := hl.carries [p, q]
      (cons_mem_patterns.2 ⟨hV.1, cons_mem_patterns.2 ⟨hV.2, nil_mem_patterns⟩⟩) (q :: p :: B)
      (cons_mem_patterns.2 ⟨hV.2, cons_mem_patterns.2 ⟨hV.1, hB⟩⟩) U hU' hc₆
    obtain rfl : p = q := by
      simp only [constPattern, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e₃
      exact e₃.1.trans e₃.2.symm
    have e₅ : top (p :: p :: p :: p :: B) U = true :: p :: p :: B := by
      simpa [constPattern, hF] using e₄
    refine ⟨p, U, hU', hV.1, hc₆, e₅, ?_⟩
    have e₆ : top ([true, p] ++ ([p, p] ++ p :: B)) (U.map ([true] ++ ·)) =
        true :: true :: p :: p :: B :=
      (top_map_append [true] (p :: p :: p :: p :: B) U).trans (by rw [e₅]; rfl)
    rw [e₆] at hc₅
    have h₇ := carries_slice (δ := δ) (x := (⟨[], .coupon ev, (x, true) :: (x, false) :: M⟩ :
      Slice κ Coupon)) (A := []) (M := [true, true]) (N := []) (B := p :: p :: B) rfl rfl
      (fun N' h _ => Finset.mem_singleton.1 h) U₂ hU₂ hc₅
    obtain ⟨⟨V, W⟩, hp₃, rfl⟩ := Finset.mem_image.1 hU₂
    obtain rfl : W = [] := Finset.mem_singleton.1 (Finset.mem_product.1 hp₃).2
    obtain rfl : V = p :: p :: B := h₇
    rfl
  refine ⟨fun S hS B hB Us hU hc => ?_, fun Us hU hc ht => ?_⟩
  · obtain rfl : S = [true] := by
      rw [eq_constPattern hS (by simpa using hF')]
      simp [constPattern]
    obtain ⟨p, U, -, hp, -, -, rfl⟩ := key B hB Us hU hc
    refine ⟨p, by simp [constPattern, hF'], ?_⟩
    have hp' : constPattern δ p [(x, true), (x, false)] = [p, p] := by
      by_cases hx : x = δ
      · simp [constPattern, hx]
      · simp [constPattern, hp hx]
    rw [hp']
    simp only [top, top_append]
    rfl
  · have hc' : constPattern δ true ([(F', true)] ++ M) = true :: constPattern δ true M := by
      simp [constPattern]
    obtain ⟨p, U, hU', -, hcU, hT, rfl⟩ := key _ (constPattern_mem true M) Us hU (hc' ▸ hc)
    obtain rfl : p = true := by
      simp only [top, top_append] at ht
      simpa [constPattern] using (List.cons.inj ht).1
    have h₁ := hl.const U hU' (by simpa [constPattern, List.replicate_succ] using hcU)
      (by simpa [constPattern, List.replicate_succ] using hT)
    have h₂ : ∀ w : List (Slice κ Coupon), (constChain δ true w).map (true :: ·) =
        constChain δ true (w.map (Slice.whisker · [(F', true)] [])) := fun w => by
      simp [constChain, constPattern, Function.comp_def, Slice.tgt_whisker, List.replicate_succ]
    have h₃ : ∀ s : List (TangleEnd κ), constPattern δ true s = List.replicate s.length true :=
      fun s => by simp [constPattern, List.map_const']
    rw [h₁, h₂, endWord]
    refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, Eq.trans ?_ List.map_append.symm⟩⟩
    · simp only [h₃]
      rfl
    · simp only [h₃]
      rfl
    · simp only [constChain, h₃]
      rfl

end Legs

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {G : C}
  {base : C → Prop} {n : ℕ}

/-- **The arcs of the words in the place of the coupons.** -/
theorem isStraight_cycleReading (j : Fin n) {s t : List (TangleEnd (C ⊕ Fin n))}
    (box : CycleBox F n s t) {M : List (TangleEnd (C ⊕ Fin n))}
    (hM : IsBased (cycleBase base n) M) :
    IsStraight (Sum.inr j) s t M (cycleReading i G base box M) := by
  cases box with
  | blue f =>
    refine isStraight_coupon _ (fun e he h => ?_) M
    have hl := f.2 e he
    simp [h] at hl
  | coend a =>
    exact isStraight_legWord (δ := Sum.inr j) (h := cycleFinger i G) hM (fun h => h) (by simp)
      (by simp) (Sum.inr a, true)
  | endLeg a =>
    exact isStraight_endWord (δ := Sum.inr j) (h := cycleFinger i G) hM (fun h => h) (by simp)
      (by simp) (by simp) (cycleEval F n) (Sum.inr a)

/-- **No red minimum closes an arc on itself** in an opened word with one colour for every cycle
whose coupons are read as plain words. -/
theorem noClose_cycleReading {V : C} (hV : base V)
    {W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]}
    (hW : IsCycleWord V W) :
    NoClose (fun c : C ⊕ Fin n => c.isRight = true)
      (readWord (cycleReading i G base) W.slices [(.inl V, false)] ++
        [⟨[], .cap (.inl V, true), []⟩]) := by
  refine noClose_readWord (by simp) hW (fun j M hM s t f =>
    isStraight_cycleReading j f ⟨_, hM, hV⟩) (isPlain_readWord W.isPath fun x _ s t f _ =>
      isPlain_cycleReading f ⟨(.inl V, false), by simp, hV⟩)

end DGGPR

end
