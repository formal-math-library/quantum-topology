import Canon.DGGPR.StateSpace.Proofs.GraphValue.Constant
import Canon.DGGPR.StateSpace.Proofs.Words.Reading

/-!
# The red minima of a word that is read with plain words

In a word that is opened at one place of each red cycle a choice carried along, which agrees at the
coupons, is constant.  When the coupons are read as plain words that join their red ends by arcs and
carry other strands straight, no red minimum of the word read in this way closes an arc on itself.

## Main definitions

* `DGGPR.IsStraight`: words that join some ends by arcs and carry the others straight.

## Main results

* `DGGPR.noClose_readWord`: no red minimum closes an arc on itself.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome Lyubashenko.Contraction
open scoped Classical

noncomputable section

namespace DGGPR

universe w v u

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {δ : κ}

section Chains

theorem top_append : ∀ (S : List Bool) (U V : List (List Bool)), top S (U ++ V) = top (top S U) V
  | _, [], _ => rfl
  | _, A :: U, V => top_append A U V

theorem top_map_append (A : List Bool) : ∀ (S : List Bool) (U : List (List Bool)),
    top (A ++ S) (U.map (A ++ ·)) = A ++ top S U
  | _, [] => rfl
  | _, B :: U => top_map_append A B U

/-- Choices carried along a word in two parts. -/
theorem exists_of_isChain_append : ∀ {p q : List (Slice κ Coupon)} {S : List Bool}
    {Us : List (List Bool)}, Us ∈ chains δ (p ++ q) → ColourSplit.IsChain S (p ++ q) Us →
      ∃ U ∈ chains δ p, ∃ V ∈ chains δ q, Us = U ++ V ∧ ColourSplit.IsChain S p U ∧
        ColourSplit.IsChain (top S U) q V
  | [], _, _, Us, h, h' => ⟨[], Finset.mem_singleton_self _, Us, h, rfl, trivial, h'⟩
  | x :: p, q, S, _, h, h' => by
    obtain ⟨⟨A, Us⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hA, hUs⟩ := Finset.mem_product.1 hp
    obtain ⟨U, hU, V, hV, rfl, hc, hc'⟩ := exists_of_isChain_append hUs h'.2
    exact ⟨A :: U, Finset.mem_image.2 ⟨(A, U), Finset.mem_product.2 ⟨hA, hU⟩, rfl⟩, V, hV, rfl,
      ⟨h'.1, hc⟩, hc'⟩

/-- Choices carried along a word beside strands on the left. -/
theorem exists_of_isChain_whisker {l : List (TangleEnd κ)} {A : List Bool}
    (hA : A.length = l.length) : ∀ {u : List (Slice κ Coupon)} {S : List Bool}
    {Us : List (List Bool)}, Us ∈ chains δ (u.map (Slice.whisker · l [])) →
      ColourSplit.IsChain (A ++ S) (u.map (Slice.whisker · l [])) Us →
        ∃ U ∈ chains δ u, Us = U.map (A ++ ·) ∧ ColourSplit.IsChain S u U
  | [], _, Us, h, _ => ⟨[], Finset.mem_singleton_self _, Finset.mem_singleton.1 h, trivial⟩
  | x :: u, S, _, h, h' => by
    obtain ⟨⟨B, Us⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hB, hUs⟩ := Finset.mem_product.1 hp
    obtain ⟨⟨A', M, N, R, hS, rfl, hA', hM, hN, hc⟩, h'⟩ := h'
    have hA'' : A'.length = A.length + x.left.length := by
      simpa [Slice.whisker, hA] using hA'
    obtain ⟨A'', rfl⟩ : ∃ A'', A' = A ++ A'' := by
      rcases List.append_eq_append_iff.1 hS with ⟨A'', rfl, -⟩ | ⟨A'', rfl, -⟩
      · exact ⟨A'', rfl⟩
      · have : A''.length = 0 := by
          simp only [List.length_append] at hA''
          omega
        rw [List.length_eq_zero_iff] at this
        exact ⟨[], by simp [this]⟩
    have hS' : S = A'' ++ (M ++ R) := List.append_cancel_left (hS.trans (List.append_assoc _ _ _))
    have e : A ++ A'' ++ (N ++ R) = A ++ (A'' ++ (N ++ R)) := List.append_assoc _ _ _
    simp only [e] at hB h' ⊢
    obtain ⟨U, hU, rfl, hc'⟩ := exists_of_isChain_whisker hA hUs h'
    rw [Slice.tgt_whisker, List.append_nil] at hB
    obtain ⟨A₁, hA₁, B₁, hB₁, e₁⟩ := mem_patterns_append hB
    obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hA.trans (length_of_mem_patterns hA₁).symm)
    exact ⟨(A'' ++ (N ++ R)) :: U,
      Finset.mem_image.2 ⟨(_, U), Finset.mem_product.2 ⟨hB₁, hU⟩, rfl⟩, rfl,
      ⟨A'', M, N, R, hS', rfl, by simpa using hA'', hM, hN, hc⟩, hc'⟩

end Chains

section Straight

/-- The word `u` from `s ++ M` to `t ++ M` joins all ends of colour `δ` of `s` and `t` with each
other, carries those of `M` straight, and has no closed arcs of colour `δ`: this is said by the
choices that are carried along `u`. -/
structure IsStraight (δ : κ) (s t M : List (TangleEnd κ)) (u : List (Slice κ Coupon)) : Prop where
  /-- The choices agree at the ends of `s` and `t` and are the same on `M`. -/
  carries : ∀ S ∈ patterns δ s, ∀ B ∈ patterns δ M, ∀ Us ∈ chains δ u,
    ColourSplit.IsChain (S ++ B) u Us →
      ∃ b, S = constPattern δ b s ∧ top (S ++ B) Us = constPattern δ b t ++ B
  /-- The choice `true` at all ends is constant. -/
  const : ∀ Us ∈ chains δ u, ColourSplit.IsChain (constPattern δ true (s ++ M)) u Us →
    top (constPattern δ true (s ++ M)) Us = constPattern δ true (t ++ M) →
      Us = constChain δ true u

variable {J : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → List (TangleEnd κ) →
  List (Slice κ Coupon)}

/-- A word is plain when its coupons are read as plain words. -/
theorem isPlain_readWord {red : κ → Prop} {N : List (TangleEnd κ)} :
    ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}, IsPath s w t →
    (∀ x ∈ w, ∀ (s t : List (TangleEnd κ)) (f : Coupon s t), x.gen = .coupon f →
      IsPlain red (s ++ (x.right ++ N)) (t ++ (x.right ++ N)) (J f (x.right ++ N))) →
        IsPlain red (s ++ N) (t ++ N) (readWord J w N)
  | [], _, _, h, _ => by
    obtain rfl := h
    exact .nil _
  | ⟨l, g, r⟩ :: w, _, _, ⟨rfl, h⟩, hJ => by
    have hg : IsPlain red (g.src ++ (r ++ N)) (g.tgt ++ (r ++ N)) (readGen J (r ++ N) g) := by
      have key : ∀ g : Generator κ Coupon, (∀ s t (f : Coupon s t), g ≠ .coupon f) →
          IsPlain red (g.src ++ (r ++ N)) (g.tgt ++ (r ++ N)) [⟨[], g, r ++ N⟩] := fun g hg =>
        .of_gen ⟨rfl, rfl⟩ (by simpa using hg)
      cases g with
      | coupon f => exact hJ _ List.mem_cons_self _ _ f rfl
      | crossing a b o => exact key _ (by simp)
      | cup a => exact key _ (by simp)
      | cap a => exact key _ (by simp)
    have h₁ := hg.left l
    have h₂ := isPlain_readWord h fun y hy => hJ y (List.mem_cons_of_mem _ hy)
    simpa [readWord_cons, Slice.src, Slice.tgt] using h₁.append (by simpa [Slice.tgt] using h₂)

/-- Choices carried along a generator that is read. -/
theorem exists_of_isChain_readGen {g : Generator κ Coupon} {M : List (TangleEnd κ)}
    (hJ : ∀ (s t : List (TangleEnd κ)) (f : Coupon s t), g = .coupon f →
      IsStraight δ s t M (J f M)) {S B : List Bool} (hS : S ∈ patterns δ g.src)
    (hB : B ∈ patterns δ M) {Us : List (List Bool)} (hU : Us ∈ chains δ (readGen J M g))
    (hc : ColourSplit.IsChain (S ++ B) (readGen J M g) Us) :
    ∃ T ∈ patterns δ g.tgt, top (S ++ B) Us = T ++ B ∧ IsCarried g S T ∧
      (∀ (s t : List (TangleEnd κ)) (f : Coupon s t), g = .coupon f →
        ∃ b, S = constPattern δ b s ∧ T = constPattern δ b t) ∧
      (S = constPattern δ true g.src → B = constPattern δ true M →
        T = constPattern δ true g.tgt → Us = constChain δ true (readGen J M g)) := by
  have key : ∀ g : Generator κ Coupon, S ∈ patterns δ g.src → (∀ s t (f : Coupon s t),
      g ≠ .coupon f) → Us ∈ chains δ [(⟨[], g, M⟩ : Slice κ Coupon)] →
      ColourSplit.IsChain (S ++ B) [(⟨[], g, M⟩ : Slice κ Coupon)] Us →
      ∃ T ∈ patterns δ g.tgt, top (S ++ B) Us = T ++ B ∧ IsCarried g S T ∧
      (∀ (s t : List (TangleEnd κ)) (f : Coupon s t), g = .coupon f →
        ∃ b, S = constPattern δ b s ∧ T = constPattern δ b t) ∧
      (S = constPattern δ true g.src → B = constPattern δ true M → T = constPattern δ true g.tgt →
        Us = constChain δ true [(⟨[], g, M⟩ : Slice κ Coupon)]) := by
    intro g hS hg hU hc
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    obtain rfl : Us = [] := Finset.mem_singleton.1 hUs
    obtain ⟨⟨A, m, T, R, e, rfl, hA, hm, hT, hcar⟩, -⟩ := hc
    obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
    obtain ⟨rfl, rfl⟩ := List.append_inj (by simpa using e)
      ((length_of_mem_patterns hS).trans hm.symm)
    obtain ⟨A₁, hA₁, B₁, hB₁, e₁⟩ := mem_patterns_append
      (s := g.tgt) (t := M) (by simpa [Slice.tgt] using hU)
    obtain ⟨rfl, rfl⟩ := List.append_inj (by simpa using e₁)
      (hT.trans (length_of_mem_patterns hA₁).symm)
    refine ⟨T, hA₁, rfl, hcar, fun s t f h => absurd h (hg s t f), ?_⟩
    rintro rfl rfl rfl
    simp [constChain, Slice.tgt, constPattern]
  cases g with
  | coupon f =>
    have h := hJ _ _ f rfl
    obtain ⟨b, rfl, e⟩ := h.carries S hS B hB Us hU hc
    refine ⟨_, constPattern_mem b _, e, trivial, ?_, fun h₁ h₂ h₃ => ?_⟩
    · rintro _ _ _ ⟨⟩
      exact ⟨b, rfl, rfl⟩
    · simp only [Generator.src, Generator.tgt] at h₁ h₃
      subst h₂
      rw [h₁] at hc e
      refine h.const Us hU (by simpa [constPattern, readGen] using hc) ?_
      rw [h₃] at e
      simpa [constPattern] using e
  | crossing a b o => exact key _ hS (by simp) hU hc
  | cup a => exact key _ hS (by simp) hU hc
  | cap a => exact key _ hS (by simp) hU hc

/-- **Choices carried along a word that is read are carried along the word**, and agree at its
coupons. -/
theorem exists_of_isChain_readWord {N : List (TangleEnd κ)} {B : List Bool}
    (hB : B ∈ patterns δ N) : ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPath s w t →
    (∀ x ∈ w, ∀ (s t : List (TangleEnd κ)) (f : Coupon s t), x.gen = .coupon f →
      IsStraight δ s t (x.right ++ N) (J f (x.right ++ N))) → ∀ {S : List Bool},
    S ∈ patterns δ s → ∀ {Us : List (List Bool)}, Us ∈ chains δ (readWord J w N) →
      ColourSplit.IsChain (S ++ B) (readWord J w N) Us →
      ∃ Vs ∈ chains δ w, ColourSplit.IsChain S w Vs ∧ AgreeAtCoupons δ S w Vs ∧
        (S = constPattern δ true s → B = constPattern δ true N → Vs = constChain δ true w →
          Us = constChain δ true (readWord J w N))
  | [], _, _, _, _, S, _, Us, hU, _ =>
    ⟨[], Finset.mem_singleton_self _, trivial, trivial, fun _ _ _ => Finset.mem_singleton.1 hU⟩
  | ⟨l, g, r⟩ :: w, _, _, ⟨rfl, h⟩, hJ, S, hS, Us, hU, hc => by
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl, hc₁, hc₂⟩ := exists_of_isChain_append hU hc
    obtain ⟨Sl, hSl, S', hS', rfl⟩ := mem_patterns_append hS
    obtain ⟨Sg, hSg, Sr, hSr, rfl⟩ := mem_patterns_append hS'
    have e : Sl ++ (Sg ++ Sr) ++ B = Sl ++ (Sg ++ (Sr ++ B)) := by simp
    rw [e] at hc₁ hc₂
    obtain ⟨U, hU', rfl, hc'⟩ := exists_of_isChain_whisker (length_of_mem_patterns hSl) hU₁ hc₁
    have hSrB : Sr ++ B ∈ patterns δ (r ++ N) := append_mem_patterns hSr hB
    obtain ⟨T, hT, e₁, hcar, hag, hconst⟩ := exists_of_isChain_readGen
      (hJ _ List.mem_cons_self) hSg hSrB hU' hc'
    have hT' : Sl ++ (T ++ Sr) ∈ patterns δ (l ++ (g.tgt ++ r)) :=
      append_mem_patterns hSl (append_mem_patterns hT hSr)
    have e₂ : Sl ++ (T ++ (Sr ++ B)) = Sl ++ (T ++ Sr) ++ B := by simp
    rw [top_map_append, e₁, e₂] at hc₂
    obtain ⟨Vs, hVs, hc₃, ha₃, hconst₃⟩ := exists_of_isChain_readWord hB h
      (fun y hy => hJ y (List.mem_cons_of_mem _ hy)) hT' hU₂ hc₂
    refine ⟨(Sl ++ (T ++ Sr)) :: Vs, Finset.mem_image.2 ⟨(_, Vs), Finset.mem_product.2
      ⟨hT', hVs⟩, rfl⟩, ⟨⟨Sl, Sg, T, Sr, rfl, rfl, length_of_mem_patterns hSl,
        length_of_mem_patterns hSg, length_of_mem_patterns hT, hcar⟩, hc₃⟩,
      ⟨fun s t f hf => ?_, ha₃⟩, fun h₁ h₂ h₃ => ?_⟩
    · obtain ⟨b, h₁, h₂⟩ := hag s t f hf
      obtain rfl : g = .coupon f := hf
      refine ⟨b, ?_, ?_⟩
      · rw [← length_of_mem_patterns hSl, List.drop_left, ← h₁, List.take_left']
        exact length_of_mem_patterns hSg
      · rw [← length_of_mem_patterns hSl, List.drop_left, ← h₂, List.take_left']
        exact length_of_mem_patterns hT
    · have h₄ : Sl ++ (T ++ Sr) = constPattern δ true (l ++ (g.tgt ++ r)) := (List.cons.inj h₃).1
      have h₅ := (List.cons.inj h₃).2
      have hl : ∀ {s t : List (TangleEnd κ)}, constPattern δ true (s ++ t) =
        constPattern δ true s ++ constPattern δ true t := List.map_append
      rw [Slice.src, hl, hl] at h₁
      rw [hl, hl] at h₄
      obtain ⟨e₃, e₄⟩ := List.append_inj h₁ (by simp [constPattern, length_of_mem_patterns hSl])
      obtain ⟨e₅, e₆⟩ := List.append_inj e₄ (by simp [constPattern, length_of_mem_patterns hSg])
      rw [e₃, e₆] at h₄
      have e₇ := List.append_cancel_right (List.append_cancel_left h₄)
      rw [hconst e₅ (by rw [e₆, h₂, hl]) e₇,
        hconst₃ (by rw [e₃, e₆, e₇, Slice.tgt, hl, hl]) h₂ h₅, readWord_cons, e₃]
      simp only [constChain, List.map_append, List.map_map, Function.comp_def, Slice.tgt_whisker,
        List.append_nil, hl]

end Straight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C} {n : ℕ}
  {J : ∀ ⦃s t : List (TangleEnd (C ⊕ Fin n))⦄, CycleBox F n s t → List (TangleEnd (C ⊕ Fin n)) →
    List (Slice (C ⊕ Fin n) (CycleBox F n))}

/-- **No red minimum closes an arc on itself** when an opened word with one colour for every cycle
is read with straight words for its coupons. -/
theorem noClose_readWord {red : C ⊕ Fin n → Prop} (hred : ∀ X : C, ¬ red (.inl X)) {V : C}
    {W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]}
    (hW : IsCycleWord V W)
    (hJ : ∀ (j : Fin n) (M : List (TangleEnd (C ⊕ Fin n))), (.inl V, false) ∈ M →
      ∀ (s t : List (TangleEnd (C ⊕ Fin n))) (f : CycleBox F n s t),
        IsStraight (.inr j) s t M (J f M))
    (hp : IsPlain red (cycleLine n V ++ [(.inl V, false)]) [(.inl V, true), (.inl V, false)]
      (readWord J W.slices [(.inl V, false)])) :
    NoClose red (readWord J W.slices [(.inl V, false)] ++ [⟨[], .cap (.inl V, true), []⟩]) := by
  refine noClose_of_forall fun b x a e c hk hcl => ?_
  have hc : red c.1 := by
    cases hg : x.gen <;> simp only [hg, keep, Option.some.injEq, reduceCtorEq] at hk
    split_ifs at hk with h
    cases hk
    exact h
  obtain ⟨X | j, o⟩ := c
  · exact hred X hc
  have hcap : IsPath (Coupon := CycleBox F n) [(.inl V, true), (.inl V, false)]
      [⟨[], .cap (.inl V, true), []⟩] [] := ⟨rfl, rfl⟩
  have hb : CouponsBlue red (b ++ x :: a) := e ▸ couponsBlue_append.2
    ⟨hp.blue, couponsBlue_of_gen (by simp)⟩
  obtain ⟨U, Ua, hU, hm, hch⟩ := exists_chain_of_mate_eq (δ := Sum.inr j) hc
    (e ▸ hp.path.append hcap) (isSeparated_iff.2 fun y hy => hb y (by simp [hy])) hk rfl hcl
  rw [← e] at hm hch
  obtain ⟨U₁, hU₁, U₂, hU₂, e₁, hc₁, -⟩ := exists_of_isChain_append hm hch
  obtain ⟨Vs, hVs, hcV, hag, hconst⟩ := exists_of_isChain_readWord
    (constPattern_mem true [(.inl V, false)]) W.isPath
    (fun y _ s t f _ => hJ j _ (by simp) s t f) (constPattern_mem true _) hU₁
    (by simpa [constPattern] using hc₁)
  have h₁ := hconst rfl rfl (hW j true Vs hVs hcV hag)
  have h₂ : U₂ = constChain (Sum.inr j) true
      [(⟨[], .cap (.inl V, true), []⟩ : Slice (C ⊕ Fin n) (CycleBox F n))] := by
    simpa [chains, patterns, constChain, constPattern, Slice.tgt, Generator.tgt] using hU₂
  have h₃ : constChain (Sum.inr j) true b ++ U :: Ua =
      constChain (Sum.inr j) true (b ++ x :: a) := by
    rw [e₁, h₁, h₂, ← e, constChain, constChain, constChain, List.map_append]
  have h₄ := List.append_cancel_left (h₃.trans List.map_append)
  rw [List.map_cons] at h₄
  rw [(List.cons.inj h₄).1] at hU
  simpa [constPattern] using List.mem_of_getElem? hU

end DGGPR

end
