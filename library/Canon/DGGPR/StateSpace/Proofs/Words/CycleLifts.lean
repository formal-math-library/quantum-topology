import Canon.DGGPR.StateSpace.Proofs.GraphValue.Constant
import Canon.DGGPR.StateSpace.Proofs.Words.CutLifts

/-!
# The cycles of isotopic cut words

Choices of a bit at the ends of one colour of a word are lifts of the word along a map of colours.
So isotopies carry them along, and when each new colour of a cut word is that of one cycle, it is so
in every isotopic cut word.

## Main definitions

* `DGGPR.BitCoupon`: coupons with one bit at the ends of a colour.

## Main results

* `DGGPR.IsCycleWord.of_equivalent`: the cycles of isotopic cut words.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome
open scoped Classical

noncomputable section

universe w v u u' v'

namespace DGGPR

section Shapes

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ' → κ)
  (g : ∀ {s t : List (TangleEnd κ')}, Coupon' s t →
    Coupon (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))) (δ : κ) (β : κ' → Bool)

/-- The bits of the colours are carried along a word. -/
theorem isChain_colourBits : ∀ {v : List (Slice κ' Coupon')} {s t : List (TangleEnd κ')},
    IsPath s v t → IsChain (colourBits f δ β s) (v.map (Slice.mapColours f g))
      (v.map fun x => colourBits f δ β x.tgt)
  | [], _, _, _ => trivial
  | ⟨l, c, r⟩ :: v, _, _, ⟨rfl, h⟩ => by
    refine ⟨⟨colourBits f δ β l, colourBits f δ β c.src, colourBits f δ β c.tgt,
      colourBits f δ β r, by simp [colourBits, Slice.src], by simp [colourBits, Slice.tgt],
      by simp [colourBits, Slice.mapColours], ?_, ?_, ?_⟩, isChain_colourBits h⟩
    · simp [colourBits, Slice.mapColours, Generator.src_mapColours]
    · simp [colourBits, Slice.mapColours, Generator.tgt_mapColours]
    cases c with
    | crossing a b o => exact ⟨_, _, rfl, rfl⟩
    | cup a => exact ⟨_, rfl⟩
    | cap a => exact ⟨_, rfl⟩
    | coupon box => trivial

theorem colourBits_mem_patterns : ∀ s : List (TangleEnd κ'),
    colourBits f δ β s ∈ patterns δ (s.map (Prod.map f _root_.id))
  | [] => Finset.mem_singleton_self _
  | a :: s => Finset.mem_image.2 ⟨(if f a.1 = δ then β a.1 else true, colourBits f δ β s),
      Finset.mem_product.2 ⟨by unfold bits; split_ifs <;> simp_all, colourBits_mem_patterns s⟩, rfl⟩

theorem colourBits_mem_chains : ∀ v : List (Slice κ' Coupon'),
    (v.map fun x => colourBits f δ β x.tgt) ∈ chains δ (v.map (Slice.mapColours f g))
  | [] => Finset.mem_singleton_self _
  | x :: v => Finset.mem_image.2 ⟨(colourBits f δ β x.tgt, v.map fun x => colourBits f δ β x.tgt),
      Finset.mem_product.2 ⟨Slice.tgt_mapColours f g x ▸ colourBits_mem_patterns f δ β x.tgt,
        colourBits_mem_chains v⟩, rfl⟩

/-- The bits agree at the coupons when those of the ends of each coupon do. -/
theorem agreeAtCoupons_colourBits : ∀ {v : List (Slice κ' Coupon')} {s t : List (TangleEnd κ')},
    IsPath s v t →
    (∀ x ∈ v, ∀ (s t : List (TangleEnd κ')) (box : Coupon' s t), x.gen = .coupon box →
      ∃ b, ∀ a ∈ s ++ t, f a.1 = δ → β a.1 = b) →
    AgreeAtCoupons δ (colourBits f δ β s) (v.map (Slice.mapColours f g))
      (v.map fun x => colourBits f δ β x.tgt)
  | [], _, _, _, _ => trivial
  | ⟨l, c, r⟩ :: v, _, _, ⟨rfl, h⟩, hb => by
    refine ⟨fun s t box e => ?_, agreeAtCoupons_colourBits h fun x hx =>
      hb x (List.mem_cons_of_mem _ hx)⟩
    cases c with
    | @coupon s' t' box' =>
      obtain ⟨b, hb⟩ := hb _ List.mem_cons_self s' t' box' rfl
      obtain ⟨rfl, rfl, -⟩ : s'.map (Prod.map f _root_.id) = s ∧
          t'.map (Prod.map f _root_.id) = t ∧ HEq (g box') box := by
        simpa [Slice.mapColours, Generator.mapColours] using e
      refine ⟨b, ?_, ?_⟩
      · rw [← (colourBits_eq_constPattern f (β := β)).2 fun a ha =>
          hb a (List.mem_append_left _ ha)]
        simp [colourBits, Slice.src, Slice.mapColours, Generator.src]
      · rw [← (colourBits_eq_constPattern f (β := β)).2 fun a ha =>
          hb a (List.mem_append_right _ ha)]
        simp [colourBits, Slice.tgt, Slice.mapColours, Generator.tgt]
    | _ => simp [Slice.mapColours, Generator.mapColours] at e

end Shapes

section Lift

variable {κ : Type u} (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) (δ : κ)

/-- A coupon whose ends have bits, the same at all ends of the colour `δ`. -/
def BitCoupon (s t : List (TangleEnd (κ × Bool))) : Type v :=
  {_box : Coupon (s.map (Prod.map Prod.fst _root_.id)) (t.map (Prod.map Prod.fst _root_.id)) //
    ∃ b, ∀ a ∈ s ++ t, a.1.1 = δ → a.1.2 = b}

variable {Coupon δ}

/-- A line with bits at its ends. -/
def addBits (s : List (TangleEnd κ)) (S : List Bool) : List (TangleEnd (κ × Bool)) :=
  List.zipWith (fun a b => ((a.1, b), a.2)) s S

theorem addBits_append {s t : List (TangleEnd κ)} {S T : List Bool} (h : S.length = s.length) :
    addBits (s ++ t) (S ++ T) = addBits s S ++ addBits t T :=
  List.zipWith_append h.symm

theorem map_addBits : ∀ {s : List (TangleEnd κ)} {S : List Bool}, S.length = s.length →
    (addBits s S).map (Prod.map Prod.fst _root_.id) = s ∧ (addBits s S).map (fun a => a.1.2) = S
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, h => (map_addBits (Nat.succ.inj h)).imp (congrArg _) (congrArg _)

theorem eq_of_mem_addBits {b : Bool} : ∀ {s : List (TangleEnd κ)},
    ∀ a ∈ addBits s (constPattern δ b s), a.1.1 = δ → a.1.2 = b
  | c :: s, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact if_pos h
    · exact eq_of_mem_addBits a ha h

theorem exists_generator_of_isCarried {c : Generator κ Coupon} {M N : List Bool}
    (hM : M.length = c.src.length) (hN : N.length = c.tgt.length) (hc : IsCarried c M N)
    (hb : ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), c = .coupon box →
      ∃ b, M = constPattern δ b s ∧ N = constPattern δ b t) :
    ∃ c' : Generator (κ × Bool) (BitCoupon Coupon δ), c'.src = addBits c.src M ∧
      c'.tgt = addBits c.tgt N ∧ c'.mapColours Prod.fst (fun box => box.1) = c := by
  cases c with
  | crossing a b o =>
    obtain ⟨p, q, rfl, rfl⟩ := hc
    exact ⟨.crossing ((a.1, p), a.2) ((b.1, q), b.2) o, rfl, rfl, rfl⟩
  | cup a =>
    obtain ⟨p, rfl⟩ := hc
    obtain rfl := List.length_eq_zero_iff.1 hM
    exact ⟨.cup ((a.1, p), a.2), rfl, rfl, rfl⟩
  | cap a =>
    obtain ⟨p, rfl⟩ := hc
    obtain rfl := List.length_eq_zero_iff.1 hN
    exact ⟨.cap ((a.1, p), a.2), rfl, rfl, rfl⟩
  | @coupon s t box =>
    obtain ⟨b, rfl, rfl⟩ := hb s t box rfl
    have key : ∀ {s t : List (TangleEnd κ)} (box : Coupon s t) (S T : List (TangleEnd (κ × Bool))),
        S.map (Prod.map Prod.fst _root_.id) = s → T.map (Prod.map Prod.fst _root_.id) = t →
        (∀ a ∈ S ++ T, a.1.1 = δ → a.1.2 = b) →
        ∃ c' : Generator (κ × Bool) (BitCoupon Coupon δ), c'.src = S ∧ c'.tgt = T ∧
          c'.mapColours Prod.fst (fun box => box.1) = .coupon box := by
      rintro _ _ box S T rfl rfl h
      exact ⟨.coupon ⟨box, b, h⟩, rfl, rfl, rfl⟩
    exact key box _ _ (map_addBits hM).1 (map_addBits hN).1 fun a ha => (List.mem_append.1 ha).elim
      (eq_of_mem_addBits a) (eq_of_mem_addBits a)

/-- **Choices of bits that agree at the coupons are a lift of the word.** -/
theorem exists_lift_of_isChain : ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}
    {S : List Bool} {Us : List (List Bool)}, IsPath s w t → S.length = s.length →
    IsChain S w Us → AgreeAtCoupons δ S w Us →
    ∃ v : List (Slice (κ × Bool) (BitCoupon Coupon δ)),
      IsPath (addBits s S) v (addBits t (top S Us)) ∧
      v.map (Slice.mapColours Prod.fst (fun box => box.1)) = w ∧
      v.map (fun x => x.tgt.map fun a => a.1.2) = Us
  | [], _, _, _, [], h, _, _, _ => by
    obtain rfl := h
    exact ⟨[], rfl, rfl, rfl⟩
  | ⟨l, c, r⟩ :: w, _, _, _, U :: Us, ⟨rfl, h⟩, hS, ⟨hx, h'⟩, ⟨hb, hb'⟩ => by
    obtain ⟨A, M, N, B, rfl, rfl, hA, hM, hN, hc⟩ := hx
    have hB : B.length = r.length := by
      simp only [Slice.src, List.length_append] at hS hA hM
      omega
    obtain ⟨v, hv, rfl, rfl⟩ := exists_lift_of_isChain h (by
      simp only [Slice.tgt, List.length_append] at hN hA ⊢
      omega) h' hb'
    obtain ⟨c', hs, ht, rfl⟩ := exists_generator_of_isCarried hM hN hc fun s t box e => by
      obtain ⟨b, h₁, h₂⟩ := hb s t box e
      subst e
      refine ⟨b, ?_, ?_⟩
      · rw [← h₁, List.drop_left' hA]
        exact (List.take_left' hM).symm
      · rw [← h₂, List.drop_left' hA]
        exact (List.take_left' hN).symm
    refine ⟨⟨addBits l A, c', addBits r B⟩ :: v, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [Slice.src, hs, addBits_append hA, addBits_append hM]
    · rw [Slice.tgt, ht, ← addBits_append hN, ← addBits_append hA]
      exact hv
    · simp only [List.map_cons, Slice.mapColours, (map_addBits hA).1, (map_addBits hB).1]
    · simp only [List.map_cons, Slice.tgt, ht, List.map_append, (map_addBits hA).2,
        (map_addBits hN).2, (map_addBits hB).2]

theorem eq_colourBits_of_mem_patterns : ∀ {s : List (TangleEnd (κ × Bool))},
    s.map (fun a => a.1.2) ∈ patterns δ (s.map (Prod.map Prod.fst _root_.id)) →
      s.map (fun a => a.1.2) = colourBits Prod.fst δ Prod.snd s
  | [], _ => rfl
  | a :: s, h => by
    obtain ⟨⟨b, S⟩, hp, e⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hS⟩ := Finset.mem_product.1 hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    refine List.cons_eq_cons.2 ⟨?_, eq_colourBits_of_mem_patterns hS⟩
    show a.1.2 = if a.1.1 = δ then a.1.2 else true
    split_ifs with ha
    · rfl
    · simpa [bits, ha] using hb

theorem eq_map_colourBits_of_mem_chains : ∀ {v : List (Slice (κ × Bool) (BitCoupon Coupon δ))},
    v.map (fun x => x.tgt.map fun a => a.1.2) ∈
        chains δ (v.map (Slice.mapColours Prod.fst fun box => box.1)) →
      v.map (fun x => x.tgt.map fun a => a.1.2) =
        v.map fun x => colourBits Prod.fst δ Prod.snd x.tgt
  | [], _ => rfl
  | x :: v, h => by
    obtain ⟨⟨U, Us⟩, hp, e⟩ := Finset.mem_image.1 h
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact List.cons_eq_cons.2 ⟨eq_colourBits_of_mem_patterns (Slice.tgt_mapColours _ _ x ▸ hU),
      eq_map_colourBits_of_mem_chains hUs⟩

/-- **The cycles of isotopic cut words.** When choices of bits at the ends of the colour of a pair
that agree at the coupons are constant in a cut word, they are constant in every isotopic one. -/
theorem eq_constChain_of_equivalent {c : κ} (hc : c ≠ δ) {cs : List κ} (hcs : cs.Nodup)
    (hδ : δ ∈ cs) {w w' : List (Slice κ Coupon)}
    (hw : IsPath (redPairs cs ++ [(c, true)]) w [(c, true)])
    (hw' : IsPath (redPairs cs ++ [(c, true)]) w' [(c, true)])
    (h : Equivalent
      (SlicedTangle.closeUp ⟨pairCups cs [(c, true)] ++ w, (isPath_pairCups _ _).append hw⟩)
      (SlicedTangle.closeUp ⟨pairCups cs [(c, true)] ++ w', (isPath_pairCups _ _).append hw'⟩))
    (hconst : ∀ b, ∀ Us ∈ chains δ w,
      ColourSplit.IsChain (constPattern δ b (redPairs cs ++ [(c, true)])) w Us →
      AgreeAtCoupons δ (constPattern δ b (redPairs cs ++ [(c, true)])) w Us → Us = constChain δ b w)
    {b : Bool} {Us : List (List Bool)} (hU : Us ∈ chains δ w')
    (hch : ColourSplit.IsChain (constPattern δ b (redPairs cs ++ [(c, true)])) w' Us)
    (hag : AgreeAtCoupons δ (constPattern δ b (redPairs cs ++ [(c, true)])) w' Us) :
    Us = constChain δ b w' := by
  -- the choice as a lift of the word, and then of the other one
  have htop : top (constPattern δ b (redPairs cs ++ [(c, true)])) Us = [true] := by
    simpa [patterns, bits, hc] using top_mem hw' (constPattern_mem b _) hU
  obtain ⟨v', hv', rfl, rfl⟩ := exists_lift_of_isChain hw' (by simp [constPattern]) hch hag
  let β : κ → κ × Bool := fun x => (x, if x = δ then b else true)
  have hline : ∀ cs : List κ, addBits (redPairs cs ++ [(c, true)])
      (constPattern δ b (redPairs cs ++ [(c, true)])) = redPairs (cs.map β) ++ [(β c, true)] := by
    intro cs
    induction cs with
    | nil => rfl
    | cons x cs ih => exact congrArg (fun l => (β x, false) :: (β x, true) :: l) ih
  have hcβ : β c = (c, true) := Prod.ext rfl (if_neg hc)
  rw [htop, hline, hcβ] at hv'
  have hv₁ : IsPath (redPairs (cs.map β) ++ [((c, true), true)]) v' [((c, true), true)] := hv'
  have hβ : (cs.map β).map Prod.fst = cs := by simp [β, Function.comp_def]
  have hw₁ : IsPath (redPairs ((cs.map β).map Prod.fst) ++ [(c, true)])
      (v'.map (Slice.mapColours Prod.fst fun box => box.1)) [(c, true)] := by rwa [hβ]
  obtain ⟨d, hd, e⟩ := exists_lift_of_equivalent (f := Prod.fst) (g := fun box => box.1)
    (.symm _ _ h) (S₁ := []) (T₁ := []) rfl (v := SlicedTangle.closeUp
      ⟨pairCups (cs.map β) [((c, true), true)] ++ v', (isPath_pairCups _ _).append hv₁⟩) (by
        rw [map_slices_closeUp_pairCups hv₁ hw₁, slices_closeUp_pairCups hw₁,
          slices_closeUp_pairCups hw', hβ])
  obtain ⟨c₂, cs₂, v, hv, rfl, rfl, rfl, rfl⟩ := exists_closeUp_of_map hw hd
  -- the bit of the pair in the other word
  obtain ⟨⟨x, b₀⟩, hx, rfl⟩ := List.mem_map.1 hδ
  have huniq : ∀ a ∈ cs₂, a.1 = x → a.2 = b₀ := fun a ha hax =>
    congrArg Prod.snd (List.inj_on_of_nodup_map hcs ha hx hax)
  have hbot : constPattern x b₀ (redPairs (cs₂.map Prod.fst) ++ [(c₂.1, true)]) =
      colourBits Prod.fst x Prod.snd (redPairs cs₂ ++ [(c₂, true)]) := by
    rw [show redPairs (cs₂.map Prod.fst) ++ [(c₂.1, true)] =
      (redPairs cs₂ ++ [(c₂, true)]).map (Prod.map Prod.fst _root_.id) by simp [map_redPairs]]
    refine ((colourBits_eq_constPattern Prod.fst).2 fun a ha hax => ?_).symm
    rcases List.mem_append.1 ha with ha | ha
    · exact huniq _ (mem_of_mem_redPairs ha) hax
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd hax hc
  have hall := hconst b₀ _ (colourBits_mem_chains Prod.fst (fun box => box.1) x Prod.snd v)
    (hbot ▸ isChain_colourBits Prod.fst (fun box => box.1) x Prod.snd hv)
    (hbot ▸ agreeAtCoupons_colourBits Prod.fst (fun box => box.1) x Prod.snd hv
      fun y _ s t box _ => box.2)
  -- it is the only one on the colour
  have hocc : ∀ b', Occurs (x, b') (SlicedTangle.closeUp ⟨pairCups (cs₂.map Prod.fst |>.map β)
      [((c₂.1, true), true)] ++ v', (isPath_pairCups _ _).append hv₁⟩).slices → b' = b₀ := by
    intro b' h'
    rcases (occurs_closeUp_pairCups hv _).1 ((occurs_iff_of_equivalent e _).1 h') with
      h | h | ⟨y, hy, a, ha, h⟩
    · exact absurd (congrArg Prod.fst h).symm hc
    · exact huniq _ h rfl
    · have := List.map_inj_left.1 (hall.trans List.map_map) y hy
      rw [Function.comp_apply, Slice.tgt_mapColours, colourBits_eq_constPattern] at this
      exact (congrArg Prod.snd h).symm.trans (this a ha (congrArg Prod.fst h))
  obtain rfl : b = b₀ := hocc b ((occurs_closeUp_pairCups hv₁ _).2 (.inr (.inl
    (List.mem_map.2 ⟨x, hδ, Prod.ext rfl (if_pos rfl)⟩))))
  rw [eq_map_colourBits_of_mem_chains hU, constChain, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  rw [Function.comp_apply, Slice.tgt_mapColours, colourBits_eq_constPattern]
  exact fun a ha hax => hocc _ ((occurs_closeUp_pairCups hv₁ _).2 (.inr (.inr
    ⟨y, hy, a, ha, Prod.ext hax rfl⟩)))

end Lift

/-- **The cycles of isotopic cut words**: when each new colour is that of one cycle in a cut word,
it is so in every isotopic one. -/
theorem IsCycleWord.of_equivalent {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {F : C} {n : ℕ} {V : C}
    {W W' : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]}
    (hW : IsCycleWord V W) (h : Equivalent
      (SlicedTangle.closeUp ⟨pairCups (List.ofFn Sum.inr) [(.inl V, true)] ++ W.slices,
        (isPath_pairCups _ _).append W.isPath⟩)
      (SlicedTangle.closeUp ⟨pairCups (List.ofFn Sum.inr) [(.inl V, true)] ++ W'.slices,
        (isPath_pairCups _ _).append W'.isPath⟩)) : IsCycleWord V W' :=
  fun j _ _ hU hch hag => eq_constChain_of_equivalent (δ := Sum.inr j) (by simp)
    (List.nodup_ofFn.2 Sum.inr_injective) (List.mem_ofFn.2 ⟨j, rfl⟩) W.isPath W'.isPath h (hW j)
    hU hch hag

end DGGPR
