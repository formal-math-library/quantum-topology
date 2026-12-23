import Canon.Bridge.Proofs.CGP.State.Johnson.Component
import Canon.Bridge.Proofs.CGP.State.Johnson.EdgeColour
import Canon.DGGPR.StateSpace.Proofs.GraphValue.Words
import Canon.Lyubashenko.Proofs.Bichrome.CutColours

/-!
# Choices carried along a cycle are constant

In the word of a graph with a colour for every ribbon a choice at the ends of one colour that is
carried along is constant, as the ribbon is connected. When the ribbons of a cycle hang together at
the coupons, a choice at the ends of all of them that agrees at the coupons is constant too.

## Main results

* `DGGPR.isCycleWord_toCycles`: every new colour of the word is that of one cycle.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome
open scoped Classical Manifold ContDiff

noncomputable section

universe w w' v v' u

namespace DGGPR

section Shapes

variable {κ : Type w} {κ' : Type w'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}

/-- The choices on a line at the ends of the colour `δ`, with `true` at the others. -/
def restrictBits (δ : κ) (s : List (TangleEnd κ)) (S : List Bool) : List Bool :=
  List.zipWith (fun a b => if a.1 = δ then b else true) s S

/-- The choices above the slices of a word at the ends of the colour `δ`. -/
def restrictChain (δ : κ) (w : List (Slice κ Coupon)) (Us : List (List Bool)) : List (List Bool) :=
  List.zipWith (fun x U => restrictBits δ x.tgt U) w Us

theorem restrictBits_mem (δ : κ) : ∀ {s : List (TangleEnd κ)} {S : List Bool},
    S.length = s.length → restrictBits δ s S ∈ patterns δ s
  | [], [], _ => by simp [restrictBits, patterns]
  | a :: s, b :: S, h => Finset.mem_image.2 ⟨(if a.1 = δ then b else true, restrictBits δ s S),
      Finset.mem_product.2 ⟨by unfold bits; split_ifs <;> simp,
        restrictBits_mem δ (Nat.succ.inj h)⟩, rfl⟩

theorem restrictBits_append (δ : κ) {s t : List (TangleEnd κ)} {S T : List Bool}
    (h : S.length = s.length) :
    restrictBits δ (s ++ t) (S ++ T) = restrictBits δ s S ++ restrictBits δ t T :=
  List.zipWith_append h.symm

theorem length_restrictBits (δ : κ) {s : List (TangleEnd κ)} {S : List Bool}
    (h : S.length = s.length) : (restrictBits δ s S).length = s.length := by
  simp [restrictBits, h]

variable (f : κ → κ') (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
  Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

theorem isStep_restrictBits (δ : κ) {x : Slice κ Coupon} {S U : List Bool}
    (h : IsStep (x.mapColours f g) S U) :
    IsStep x (restrictBits δ x.src S) (restrictBits δ x.tgt U) := by
  obtain ⟨A, M, N, B, rfl, rfl, hA, hM, hN, hc⟩ := h
  obtain ⟨l, c, r⟩ := x
  have hl : A.length = l.length := by simpa [Slice.mapColours] using hA
  have hs : M.length = c.src.length := by
    cases c <;> simpa [Slice.mapColours, Generator.mapColours, Generator.src] using hM
  have ht : N.length = c.tgt.length := by
    cases c <;> simpa [Slice.mapColours, Generator.mapColours, Generator.tgt] using hN
  refine ⟨restrictBits δ l A, restrictBits δ c.src M, restrictBits δ c.tgt N, restrictBits δ r B,
    ?_, ?_, length_restrictBits δ hl, length_restrictBits δ hs, length_restrictBits δ ht, ?_⟩
  · rw [Slice.src, restrictBits_append δ hl, restrictBits_append δ hs]
  · rw [Slice.tgt, restrictBits_append δ hl, restrictBits_append δ ht]
  cases c with
  | crossing a b o =>
    obtain ⟨p, q, rfl, rfl⟩ := hc
    exact ⟨_, _, rfl, rfl⟩
  | cup a =>
    obtain ⟨p, rfl⟩ := hc
    exact ⟨_, rfl⟩
  | cap a =>
    obtain ⟨p, rfl⟩ := hc
    exact ⟨_, rfl⟩
  | coupon box => trivial

theorem isChain_restrictChain (δ : κ) : ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}
    {S : List Bool} {Us : List (List Bool)}, IsPath s w t →
      IsChain S (w.map (Slice.mapColours f g)) Us →
        IsChain (restrictBits δ s S) w (restrictChain δ w Us)
  | [], _, _, _, [], _, _ => trivial
  | _ :: _, _, _, _, _ :: _, ⟨rfl, hp⟩, ⟨h, h'⟩ =>
    ⟨isStep_restrictBits f g δ h, isChain_restrictChain δ hp h'⟩

theorem restrictChain_mem (δ : κ) {δ' : κ'} : ∀ {w : List (Slice κ Coupon)} {Us : List (List Bool)},
    Us ∈ chains δ' (w.map (Slice.mapColours f g)) → restrictChain δ w Us ∈ chains δ w
  | [], Us, h => by
    obtain rfl := Finset.mem_singleton.1 h
    exact Finset.mem_singleton_self _
  | x :: w, Us, h => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    refine Finset.mem_image.2 ⟨(restrictBits δ x.tgt U, restrictChain δ w Us),
      Finset.mem_product.2 ⟨restrictBits_mem δ ?_, restrictChain_mem δ hUs⟩, rfl⟩
    simpa [Slice.tgt_mapColours] using length_of_mem_patterns hU

variable {δ : κ}

theorem append_mem_patterns : ∀ {s t : List (TangleEnd κ)} {S T : List Bool},
    S ∈ patterns δ s → T ∈ patterns δ t → S ++ T ∈ patterns δ (s ++ t)
  | [], _, S, _, hS, hT => by
    obtain rfl := Finset.mem_singleton.1 hS
    exact hT
  | a :: s, _, _, T, hS, hT => by
    obtain ⟨⟨b, S⟩, hp, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hb, hS⟩ := Finset.mem_product.1 hp
    exact Finset.mem_image.2 ⟨(b, S ++ T),
      Finset.mem_product.2 ⟨hb, append_mem_patterns hS hT⟩, rfl⟩

/-- Choices carried along a word are carried along with strands at its right. -/
theorem isChain_whisker (r : List (TangleEnd κ)) (B : List Bool) :
    ∀ {w : List (Slice κ Coupon)} {S : List Bool} {Us : List (List Bool)}, IsChain S w Us →
      IsChain (S ++ B) (w.map (Slice.whisker · [] r)) (Us.map (· ++ B))
  | [], _, [], _ => trivial
  | _ :: _, _, _ :: _, ⟨⟨A, M, N, B', rfl, rfl, hA, hM, hN, hc⟩, h⟩ =>
    ⟨⟨A, M, N, B' ++ B, by simp, by simp, hA, hM, hN, hc⟩, isChain_whisker r B h⟩

theorem chains_whisker {r : List (TangleEnd κ)} {B : List Bool} (hB : B ∈ patterns δ r) :
    ∀ {w : List (Slice κ Coupon)} {Us : List (List Bool)}, Us ∈ chains δ w →
      Us.map (· ++ B) ∈ chains δ (w.map (Slice.whisker · [] r))
  | [], Us, h => by
    obtain rfl := Finset.mem_singleton.1 h
    exact Finset.mem_singleton_self _
  | x :: w, _, h => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    refine Finset.mem_image.2 ⟨(U ++ B, Us.map (· ++ B)),
      Finset.mem_product.2 ⟨?_, chains_whisker hB hUs⟩, rfl⟩
    rw [Slice.tgt_whisker]
    exact (append_mem_patterns hU hB : U ++ B ∈ patterns δ (x.tgt ++ r))

/-- **Choices carried along an opened word are constant on the colour of one strand.** -/
theorem exists_eq_constChain_of_closeUp {a : TangleEnd κ} (ha : a.1 ≠ δ) {cs : List κ}
    {w : List (Slice κ Coupon)} (hw : IsPath (redPairs cs ++ [a]) w [a])
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T)
      (SlicedTangle.closeUp ⟨pairCups cs [a] ++ w, (isPath_pairCups _ _).append hw⟩))
    (huniq : ∀ e e', T.strandColour e = δ → T.strandColour e' = δ → e = e') {b : Bool}
    {Us : List (List Bool)} (hU : Us ∈ chains δ w)
    (hch : IsChain (constPattern δ b (redPairs cs ++ [a])) w Us) :
    ∃ b', Us = constChain δ b' w ∧ (δ ∈ cs → b' = b) := by
  -- the colour is that of a connected set
  obtain ⟨hconn, hsep⟩ : IsPreconnected (Skein.colourSet (Skein.RibbonPicture.ofGraph T) {δ}) ∧
      ∀ p ∈ (Skein.RibbonPicture.ofGraph T).ribbons, ∀ p' ∈ (Skein.RibbonPicture.ofGraph T).ribbons,
        p.framed.proj = p'.framed.proj → p.colour = δ → p'.colour = δ := by
    by_cases h : ∃ e, T.strandColour e = δ
    · obtain ⟨i | i, hi⟩ := h
      · exact Skein.isPreconnected_colourSet_loop i hi fun e he => huniq e _ he hi
      · exact Skein.isPreconnected_colourSet_edge i hi fun e he => huniq e _ he hi
    · have hno : ∀ p ∈ (Skein.RibbonPicture.ofGraph T).ribbons, p.colour ≠ δ := by
        rintro _ ⟨e, t, -, r, -, rfl⟩ hc
        exact h ⟨e, hc⟩
      refine ⟨?_, fun p hp _ _ _ hc => absurd hc (hno p hp)⟩
      convert isPreconnected_empty
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨p, ⟨hp, hc⟩, rfl⟩
      exact hno p hp hc
  -- the choices on the closed up word
  have hp := isPath_pairCups (Coupon := Coupon) cs [a]
  have hflip : ∀ c, constPattern δ c [a.flip] = [true] := fun c => by
    simp [constPattern, TangleEnd.flip, ha]
  have h₁ : IsChain (constPattern δ b [a]) (pairCups cs [a] ++ w)
      (constChain δ b (pairCups cs [a]) ++ Us) :=
    IsChain.append (isChain_constChain b hp) (by rwa [top_constChain b hp])
  have h₂ : constChain δ b (pairCups cs [a]) ++ Us ∈ chains δ (pairCups cs [a] ++ w) :=
    mem_chains_append (constChain_mem _ _) hU
  set q : List (Slice κ Coupon) := pairCups cs [a] ++ w
  set Vs := constChain δ b (pairCups cs [a]) ++ Us with hVs
  have hchain : IsChain (constPattern δ b [a, a.flip]) (q.map (Slice.whisker · [] [a.flip]))
      (Vs.map (· ++ [true])) := hflip b ▸ isChain_whisker [a.flip] (constPattern δ b [a.flip]) h₁
  have hmem : Vs.map (· ++ [true]) ∈ chains δ (q.map (Slice.whisker · [] [a.flip])) :=
    chains_whisker (hflip b ▸ constPattern_mem b [a.flip]) h₂
  have htop : top (constPattern δ b [a, a.flip]) (Vs.map (· ++ [true])) = [true, true] := by
    have h := top_mem (((isPath_pairCups _ _).append hw).whisker [] [a.flip])
      (constPattern_mem b [a, a.flip]) hmem
    simpa [patterns, bits, TangleEnd.flip, ha] using h
  have hclosed : IsChain [] ((⟨[], .cup a, []⟩ : Slice κ Coupon) ::
      (q.map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩]))
      (constPattern δ b [a, a.flip] :: (Vs.map (· ++ [true]) ++ [[]])) := by
    refine ⟨⟨[], [], constPattern δ b [a, a.flip], [], rfl, by simp, rfl, rfl,
      by simp [constPattern, Generator.tgt], ⟨_, by simp [constPattern, TangleEnd.flip]; rfl⟩⟩,
      hchain.append ?_⟩
    rw [htop]
    exact ⟨⟨[], [true, true], [], [], rfl, rfl, rfl, rfl, rfl, ⟨true, rfl⟩⟩, trivial⟩
  obtain ⟨b', hb'⟩ := hT.exists_eq_constChain_of_isPreconnected hsep hconn
    (Us := constPattern δ b [a, a.flip] :: (Vs.map (· ++ [true]) ++ [[]]))
    (mem_chains_append (p := [⟨[], .cup a, []⟩]) (constChain_mem b [⟨[], .cup a, []⟩])
      (mem_chains_append hmem (constChain_mem b [⟨[], .cap a, []⟩]))) hclosed
  have hslices : constChain δ b' (SlicedTangle.closeUp (⟨q, (isPath_pairCups _ _).append hw⟩ :
      SlicedTangle κ Coupon [a] [a])).slices = constPattern δ b' [a, a.flip] ::
        ((constChain δ b' q).map (· ++ [true]) ++ [[]]) := by
    have h : ∀ x : Slice κ Coupon, constPattern δ b' (x.whisker [] [a.flip]).tgt =
        constPattern δ b' x.tgt ++ [true] := fun x => by
      rw [Slice.tgt_whisker, ← hflip b']
      simp [constPattern]
    show _ :: List.map _ (List.map _ q ++ [_]) = _
    simp only [constChain, List.map_append, List.map_map, Function.comp_def, h]
    rfl
  rw [hslices] at hb'
  have hV := List.map_injective_iff.2 (List.append_left_injective [true])
    (List.append_cancel_right (List.cons.inj hb').2)
  obtain ⟨e₁, e₂⟩ := List.append_inj (hV.trans List.map_append) (by simp [constChain])
  refine ⟨b', e₂, fun hδ => ?_⟩
  obtain ⟨y, hy, e, he, rfl⟩ := exists_mem_pairCups (Coupon := Coupon) (S := [a]) hδ
  have h := List.map_inj_left.1 (List.map_inj_left.1 e₁ y hy) e he
  simpa using h.symm

/-- The choice of `β c` at the ends of every colour `c` over `δ'`, with `true` at the others. -/
def colourBits (δ' : κ') (β : κ → Bool) (s : List (TangleEnd κ)) : List Bool :=
  s.map fun a => if f a.1 = δ' then β a.1 else true

theorem colourBits_eq_constPattern {δ' : κ'} {β : κ → Bool} {b : Bool} {s : List (TangleEnd κ)} :
    colourBits f δ' β s = constPattern δ' b (s.map (Prod.map f _root_.id)) ↔
      ∀ a ∈ s, f a.1 = δ' → β a.1 = b := by
  rw [colourBits, constPattern, List.map_map, List.map_inj_left]
  refine forall₂_congr fun a _ => ?_
  by_cases ha : f a.1 = δ' <;> simp [ha]

/-- Choices whose restrictions to the colours over `δ'` are the constants `β`. -/
theorem eq_colourBits {δ' : κ'} {β : κ → Bool} : ∀ {s : List (TangleEnd κ)}
    {S : List Bool}, S ∈ patterns δ' (s.map (Prod.map f _root_.id)) →
      (∀ c, f c = δ' → restrictBits c s S = constPattern c (β c) s) →
        S = colourBits f δ' β s
  | [], S, h, _ => Finset.mem_singleton.1 h
  | a :: s, S, h, hβ => by
    obtain ⟨⟨b, S⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hS⟩ := Finset.mem_product.1 hp
    refine List.cons_eq_cons.2 ⟨?_, eq_colourBits hS fun c hc =>
      (List.cons.inj (hβ c hc)).2⟩
    show b = if f a.1 = δ' then β a.1 else true
    split_ifs with ha
    · simpa using (List.cons.inj (hβ _ ha)).1
    · simpa [bits, ha] using hb

theorem eq_map_colourBits {δ' : κ'} {β : κ → Bool} : ∀ {w : List (Slice κ Coupon)}
    {Us : List (List Bool)}, Us ∈ chains δ' (w.map (Slice.mapColours f g)) →
      (∀ c, f c = δ' → restrictChain c w Us = constChain c (β c) w) →
        Us = w.map fun x => colourBits f δ' β x.tgt
  | [], Us, h, _ => Finset.mem_singleton.1 h
  | x :: w, Us, h, hβ => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    refine List.cons_eq_cons.2 ⟨eq_colourBits f (Slice.tgt_mapColours f g x ▸ hU)
      fun c hc => (List.cons.inj (hβ c hc)).1, eq_map_colourBits hUs fun c hc =>
      (List.cons.inj (hβ c hc)).2⟩

/-- Choices that agree at the coupons are equal for all colours of a coupon. -/
theorem eq_of_agreeAtCoupons {δ' : κ'} {β : κ → Bool} : ∀ {w : List (Slice κ Coupon)}
    {s t : List (TangleEnd κ)}, IsPath s w t →
      AgreeAtCoupons δ' (colourBits f δ' β s) (w.map (Slice.mapColours f g))
        (w.map fun x => colourBits f δ' β x.tgt) →
      ∀ x ∈ w, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), x.gen = .coupon box →
        ∃ b, ∀ a ∈ s ++ t, f a.1 = δ' → β a.1 = b
  | y :: w, _, t, ⟨rfl, hp⟩, ⟨h, h'⟩, x, hx, s', t', box, hbox => by
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨l, c, r⟩ := x
      obtain rfl : c = .coupon box := hbox
      obtain ⟨b, h₁, h₂⟩ := h _ _ (g box) rfl
      have key : ∀ u : List (TangleEnd κ), List.take (u.map (Prod.map f _root_.id)).length
          (List.drop (l.map (Prod.map f _root_.id)).length (colourBits f δ' β (l ++ (u ++ r)))) =
          constPattern δ' b (u.map (Prod.map f _root_.id)) → ∀ a ∈ u, f a.1 = δ' → β a.1 = b :=
        fun u hu => (colourBits_eq_constPattern f).1 (by simpa [colourBits] using hu)
      exact ⟨b, fun a ha => (List.mem_append.1 ha).elim (key s' h₁ a) (key t' h₂ a)⟩
    · exact eq_of_agreeAtCoupons hp h' x hx s' t' box hbox

theorem restrictBits_constPattern (δ : κ) (b : Bool) (s : List (TangleEnd κ)) :
    restrictBits δ s (constPattern (f δ) b (s.map (Prod.map f _root_.id))) =
      constPattern δ b s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    refine List.cons_eq_cons.2 ⟨?_, ih⟩
    show (if a.1 = δ then if f a.1 = f δ then b else true else true) = if a.1 = δ then b else true
    split_ifs with h h'
    · rfl
    · exact absurd (congrArg f h) h'
    · rfl

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C} {n R : ℕ}

/-- The new colours of a coupon are those of one cycle. -/
theorem CycleBox.eq_of_mem {s t : List (TangleEnd (C ⊕ Fin n))} (f : CycleBox F n s t)
    {a a' : TangleEnd (C ⊕ Fin n)} (ha : a ∈ s ++ t) (ha' : a' ∈ s ++ t) {j j' : Fin n}
    (hj : a.1 = .inr j) (hj' : a'.1 = .inr j') : j = j' := by
  cases f with
  | blue f => simpa [hj] using f.2 a ha
  | coend j₀ =>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at ha ha'
    rcases ha with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl <;> simp_all
  | endLeg j₀ =>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at ha ha'
    rcases ha with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl <;> simp_all

/-- **Every new colour of the word is that of one cycle**, when every ribbon has a colour of its own
in a drawing of the closed up word, and the ribbons of a cycle hang together at the coupons. -/
theorem isCycleWord_toCycles {q : Fin R → Fin n} {ρ : Fin n → Fin R} (h : ∀ j, q (ρ j) = j) {V : C}
    (W : SlicedTangle (C ⊕ Fin R) (RibbonBox F q) (ribbonLine C ρ V) [(.inl V, true)])
    {T : ClosedEmbeddedRibbonGraph (C ⊕ Fin R) (RibbonBox F q) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
      ⟨pairCups (List.ofFn fun j => (Sum.inr (ρ j) : C ⊕ Fin R)) [(.inl V, true)] ++ W.slices,
        (isPath_pairCups _ _).append W.isPath⟩))
    (huniq : ∀ r e e', T.1.strandColour e = .inr r → T.1.strandColour e' = .inr r → e = e')
    (hconn : ∀ β : Fin R → Bool,
      (∀ x ∈ W.slices, ∀ (s t : List (TangleEnd (C ⊕ Fin R))) (f : RibbonBox F q s t),
        x.gen = .coupon f → ∀ r r' : Fin R, Sum.inr r ∈ (s ++ t).map Prod.fst →
          Sum.inr r' ∈ (s ++ t).map Prod.fst → β r = β r') →
      ∀ r r', q r = q r' → β r = β r') :
    IsCycleWord V (toCycles h W) := by
  intro j b Us hU hch hag
  let f := ribbonToCycle C q
  have hline : cycleLine n V = (ribbonLine C ρ V).map (Prod.map f _root_.id) := by
    rw [List.map_append, map_redPairs, List.map_ofFn]
    simp [f, Function.comp_def, h]
  change Us ∈ chains (Sum.inr j) (W.slices.map (Slice.mapColours f fun {_ _} f => f)) at hU
  change ColourSplit.IsChain _ (W.slices.map (Slice.mapColours f fun {_ _} f => f)) Us at hch
  change AgreeAtCoupons _ _ (W.slices.map (Slice.mapColours f fun {_ _} f => f)) Us at hag
  rw [hline] at hch hag
  -- the choice on each ribbon is constant
  have key : ∀ c, f c = .inr j → ∃ b', restrictChain c W.slices Us = constChain c b' W.slices ∧
      (c ∈ List.ofFn (fun j => (Sum.inr (ρ j) : C ⊕ Fin R)) → b' = b) := by
    rintro (x | r) hc
    · simp [f] at hc
    have h₁ := isChain_restrictChain f (fun {_ _} f => f) (.inr r) W.isPath hch
    rw [← hc, restrictBits_constPattern] at h₁
    exact exists_eq_constChain_of_closeUp (by simp) W.isPath hT (huniq r)
      (restrictChain_mem f (fun {_ _} f => f) _ hU) h₁
  choose! β hβ hβ' using key
  have hUs := eq_map_colourBits f (fun {_ _} f => f) hU hβ
  -- it is the same for all ribbons of the cycle
  have hstart : constPattern (Sum.inr j) b ((ribbonLine C ρ V).map (Prod.map f _root_.id)) =
      colourBits f (.inr j) β (ribbonLine C ρ V) := by
    refine ((colourBits_eq_constPattern f).2 fun a ha hj => hβ' _ hj ?_).symm
    rcases List.mem_append.1 ha with ha | ha
    · exact mem_of_mem_redPairs ha
    · obtain rfl := List.mem_singleton.1 ha
      simp [f] at hj
  rw [hstart, hUs] at hag
  have hbox := eq_of_agreeAtCoupons f (fun {_ _} f => f) W.isPath hag
  have hall : ∀ r, q r = j → β (.inr r) = b := by
    intro r hr
    have e := hconn (fun r => if q r = j then β (.inr r) else true)
      (fun x hx s t box hgen r r' hr hr' => ?_) r (ρ j) (hr.trans (h j).symm)
    · simp only [hr, h, if_true] at e
      exact e.trans (hβ' (.inr (ρ j)) (congrArg Sum.inr (h j)) (List.mem_ofFn.2 ⟨j, rfl⟩))
    · obtain ⟨a, ha, hr⟩ := List.mem_map.1 hr
      obtain ⟨a', ha', hr'⟩ := List.mem_map.1 hr'
      have hq : q r = q r' := by
        refine CycleBox.eq_of_mem box (a := Prod.map f _root_.id a) (a' := Prod.map f _root_.id a')
          ?_ ?_ (congrArg f hr) (congrArg f hr') <;> rw [← List.map_append] <;>
          exact List.mem_map_of_mem (by assumption)
      by_cases hj : q r = j
      · obtain ⟨b', hb'⟩ := hbox x hx s t box hgen
        rw [if_pos hj, if_pos (hq ▸ hj), ← hr, ← hr', hb' a ha (hr ▸ congrArg Sum.inr hj),
          hb' a' ha' (hr' ▸ congrArg Sum.inr (hq ▸ hj))]
      · rw [if_neg hj, if_neg (hq ▸ hj)]
  show Us = (W.slices.map (Slice.mapColours f fun {_ _} f => f)).map fun x =>
    constPattern (Sum.inr j) b x.tgt
  rw [hUs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, Slice.tgt_mapColours, colourBits_eq_constPattern]
  rintro ⟨x | r, o⟩ - ha
  · simp [f] at ha
  · exact hall r (Sum.inr.inj ha)

end DGGPR

end
