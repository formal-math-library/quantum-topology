/-
States at the top of a diagram and the value of a diagram on the coend.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.LegTurns
import Canon.Kirby.KerlerLyubashenko.Proofs.Tail

/-!
# Tops and values

At the top of a diagram each pair of ends goes to the coend by its leg.  A diagram has a morphism
as its value when the state below it, for every family at the top, is the top state of the family
pulled back along the morphism.

## Main definitions

* `Kirby.KL.legStep`: one more pair at the right end of a state.
* `Kirby.KL.top`: the state of a number of pairs.
* `Kirby.KL.IsValue`: a morphism between powers of the coend is the value of a word.

## Main results

* `Kirby.KL.good_top`: top states are good.
* `Kirby.KL.IsValue.append`: values compose.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (h : 𝟭 C ⟶ 𝟭 C)

/-- The slice of a leg on the pair of ends at a place. -/
def legT (L : List (TangleEnd C)) (i : ℕ) : Sl C :=
  ⟨L.take i, .coupon (pairLeg j (endAt L i)), L.drop (i + 2)⟩

/-- One more pair of ends at the right end of a state, carried to the coend by its leg. -/
def legStep (s : St C) : St C :=
  ⟨s.n + 2, capM s.n s.m, fun L => pre (legT j L s.n) s.val L⟩

/-- The state of `g` pairs of ends above a family on lines of copies of the coend. -/
def top : ℕ → Val C → St C
  | 0, K => ⟨0, id, K⟩
  | g + 1, K => legStep j (top g K)

/-- A line of copies of the coend. -/
abbrev coendLine (F : C) (g : ℕ) : List (TangleEnd C) := List.replicate g (F, true)

/-- A family pulled back along a coupon on the first ends of a line. -/
def headV {s t : List (TangleEnd C)} (G : Box C s t) (K : Val C) : Val C := fun L =>
  pullW [⟨[], .coupon G, L.drop s.length⟩] K L

/-- An object isomorphic to the coend as a line of one copy. -/
def oneIso {X : C} (e : X ≅ F) : X ≅ lineObj (coendLine F 1) :=
  e ≪≫ (ρ_ F).symm

/-- Two objects isomorphic to the coend as a line of two copies. -/
def twoIso {X : C} (e : X ≅ F) : X ⊗ X ≅ lineObj (coendLine F 2) :=
  whiskerRightIso e X ≪≫ whiskerLeftIso F (oneIso e)

/-- The morphism is the value of a word between `2 g` ends below and `2 g'` ends above. -/
structure IsValue (g g' : ℕ) (w : List Op) (G : Box C (coendLine F g) (coendLine F g')) : Prop where
  /-- The word fits. -/
  ok : OkW w (2 * g')
  /-- The word carries top states to top states. -/
  eqv : ∀ K : Val C, Eqv (run j α h w (top j g' K)) (top j g (headV G K))

variable {j α h}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem coendLine_append (g : ℕ) (t : List (TangleEnd C)) :
    coendLine F g ++ (F, true) :: t = coendLine F (g + 1) ++ t := by
  simp [coendLine, List.replicate_succ']

omit [HasZeroMorphisms C] in
theorem legT_append (l r : List (TangleEnd C)) (a b : TangleEnd C) :
    legT j (l ++ a :: b :: r) l.length = ⟨l, .coupon (pairLeg j a), r⟩ := by
  have e : endAt (l ++ a :: b :: r) l.length = a := by simp [endAt, List.getD_eq_getElem?_getD]
  unfold legT
  rw [e]
  simp [List.drop_append]

theorem n_top : ∀ (g : ℕ) (K : Val C), (top j g K).n = 2 * g
  | 0, _ => rfl
  | g + 1, K => by show (top j g K).n + 2 = _; rw [n_top g K]; rfl

/-- One more pair keeps a state good. -/
theorem Good.legStep (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) :
    Good (legStep j s) := by
  refine ⟨hs.pairing.capM le_rfl, fun a b f f' hf x hx M hM hxa hxb => ?_⟩
  have hl : s.n + 2 ≤ M.length := hM.1
  change x < s.n + 2 at hx
  change M[capM s.n s.m x]? = some b.flip at hxb
  change arrV x f (fun L => pre (legT j L s.n) s.val L) M =
    arrV (capM s.n s.m x) f' (fun L => pre (legT j L s.n) s.val L) M
  rcases lt_trichotomy x s.n with hlt | rfl | hgt
  · -- an arc of the state
    have hm : capM s.n s.m x = s.m x := by
      have := hs.pairing.lt x hlt
      simp only [capM, if_neg (show x ≠ s.n by omega), if_neg (show x ≠ s.n + 1 by omega),
        del2, if_pos hlt, ins2, if_pos this]
    rw [hm] at hxb ⊢
    have hd : M[s.n + 1]? = M[s.n]?.map TangleEnd.flip := by
      have hne : s.n ≠ x ∧ s.n ≠ capM s.n s.m x := by
        rw [hm]; have := hs.pairing.lt x hlt; omega
      simpa [Kirby.KL.legStep, capM] using hM.2 s.n (show s.n < s.n + 2 by omega) hne.1 hne.2
    obtain ⟨p, c, r, rfl, hp⟩ : ∃ p c r, M = p ++ c :: c.flip :: r ∧ p.length = s.n := by
      refine ⟨M.take s.n, M[s.n], M.drop (s.n + 2), ?_, by simp; omega⟩
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      rw [← hd, List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    have key : ∀ {y : ℕ} {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b), y < s.n →
        (p ++ c :: c.flip :: r)[y]? = some a →
        arrV y f (fun L => pre (legT j L s.n) s.val L) (p ++ c :: c.flip :: r) =
          pre (legT j (p ++ c :: c.flip :: r) s.n) (arrV y f s.val) (p ++ c :: c.flip :: r) := by
      intro y a b f hy hya
      obtain ⟨l, m, rfl, rfl⟩ := exists_split (L := p) (p := y) (a := a) <| by
        rw [← hya, List.getElem?_append_left (by omega)]
      have e : ∀ d : TangleEnd C,
          (l ++ d :: m) ++ c :: c.flip :: r = l ++ d :: (m ++ c :: c.flip :: r) := fun d => by simp
      rw [← hp, e a, arrV_pre, ← e b, ← e a,
        show (l ++ a :: m).length = (l ++ b :: m).length by simp, legT_append,
        show (l ++ b :: m).length = (l ++ a :: m).length by simp, legT_append,
        pre_arrV f s.val _ (l := l) (r := m ++ (F, true) :: r) (by simp [Slice.src, Generator.src])
          (by simp [Slice.tgt, Generator.tgt]) rfl, e a]
      exact pullW_interchange (.coupon (arrow f)) (.coupon (pairLeg j c)) l m r s.val
    refine (key f hlt hxa).trans (Eq.trans ?_ (key f' (hs.pairing.lt x hlt) hxb).symm)
    refine pre_congr _ ?_
    rw [← hp, legT_append]
    have hpx : x < p.length := hp ▸ hlt
    have hmx : s.m x < p.length := hp ▸ hs.pairing.lt x hlt
    refine eq_of_line_eq (show _ = p ++ (F, true) :: r by simp [Slice.tgt, Generator.tgt]) ?_
    refine hs.dinat f f' hf x hlt _ ⟨by simp; omega, fun y hy h₀ h₁ => ?_⟩
      (by rw [List.getElem?_append_left hpx, ← hxa, List.getElem?_append_left hpx])
      (by rw [List.getElem?_append_left hmx, ← hxb, List.getElem?_append_left hmx])
    have hmy := hs.pairing.lt y hy
    have hc : capM s.n s.m y = s.m y := by
      simp only [capM, if_neg (show y ≠ s.n by omega), if_neg (show y ≠ s.n + 1 by omega),
        del2, if_pos hy, ins2, if_pos hmy]
    have := hM.2 y (show y < s.n + 2 by omega) h₀
      (show y ≠ capM s.n s.m x by rw [hm]; exact h₁)
    rw [show (Kirby.KL.legStep j s).m y = capM s.n s.m y from rfl, hc] at this
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at this ⊢
  · -- the left end of the pair
    simp only [capM, if_pos] at hxb ⊢
    obtain ⟨l, r, rfl, hl'⟩ := exists_split hxa
    obtain ⟨r, rfl⟩ : ∃ r', r = b.flip :: r' := by
      cases r with
      | nil => simp at hl; omega
      | cons y r => simp [← hl'] at hxb; exact ⟨r, by rw [hxb]⟩
    rw [← hl', arrV_pre, legT_append, show l ++ a :: b.flip :: r = (l ++ [a]) ++ b.flip :: r by
        simp,
      show l.length + 1 = (l ++ [a]).length by simp, arrV_pre,
      show (l ++ [a]) ++ a.flip :: r = l ++ a :: a.flip :: r by simp, legT_append]
    have e := pullW_eq_of_evalEq (same_leg hj f f' hf.capL) l r (L := l ++ a :: b.flip :: r)
      (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      s.val
    refine eq_of_line_eq (show (l ++ [a]) ++ b.flip :: r = l ++ a :: b.flip :: r by simp) ?_
    simpa [Slice.whisker, arrowS] using e
  · -- the right end of the pair
    obtain rfl : x = s.n + 1 := by omega
    simp only [capM, if_neg (show s.n + 1 ≠ s.n by omega), if_pos] at hxb ⊢
    obtain ⟨l, r, rfl, hl'⟩ := exists_split hxb
    obtain ⟨r, rfl⟩ : ∃ r', r = a :: r' := by
      cases r with
      | nil => simp at hl; omega
      | cons y r => simp [← hl'] at hxa; exact ⟨r, by rw [hxa]⟩
    rw [← hl', show l ++ b.flip :: a :: r = (l ++ [b.flip]) ++ a :: r by simp,
      show l.length + 1 = (l ++ [b.flip]).length by simp, arrV_pre,
      show (l ++ [b.flip]) ++ b :: r = l ++ b.flip :: b :: r by simp, legT_append,
      show (l ++ [b.flip]) ++ a :: r = l ++ b.flip :: a :: r by simp, arrV_pre, legT_append]
    obtain ⟨A, dA⟩ := a
    obtain ⟨B, dB⟩ := b
    have e : Same [arrowS [(B, !dB)] [] f, ⟨[], .coupon (pairLeg j (B, !dB)), []⟩]
        [arrowS [] [(A, dA)] f', ⟨[], .coupon (pairLeg j (A, !dA)), []⟩] := by
      cases dA <;> cases dB <;>
        exact same_symm (same_leg hj f' f (same_symm hf.capR))
    have e' := pullW_eq_of_evalEq e l r (L := l ++ (B, !dB) :: (A, dA) :: r)
      (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
      (by cases dA <;> cases dB <;> simp [IsPath, Slice.src, Slice.tgt, Slice.whisker,
        Generator.src, Generator.tgt, arrowS, TangleEnd.flip])
      (by cases dA <;> cases dB <;> simp [IsPath, Slice.src, Slice.tgt, Slice.whisker,
        Generator.src, Generator.tgt, arrowS, TangleEnd.flip])
      s.val
    simpa [Slice.whisker, arrowS, TangleEnd.flip] using e'

/-- Top states are good. -/
theorem good_top (hj : IsRightDualCoend F j) : ∀ (g : ℕ) (K : Val C), Good (top j g K)
  | 0, _ => ⟨⟨fun _ hx => absurd hx (Nat.not_lt_zero _), fun _ hx => absurd hx (Nat.not_lt_zero _),
      fun _ hx => absurd hx (Nat.not_lt_zero _)⟩, fun _ _ _ _ _ _ hx => absurd hx (Nat.not_lt_zero
          _)⟩
  | g + 1, K => (good_top hj g K).legStep hj

/-- The value of a stack is the composite of the values. -/
theorem IsValue.append (hj : IsRightDualCoend F j) {g g' g'' : ℕ} {w w' : List Op}
    {G : Box C (coendLine F g) (coendLine F g')} {G' : Box C (coendLine F g') (coendLine F g'')}
    (e : IsValue j α h g g' w G) (e' : IsValue j α h g' g'' w' G') :
    IsValue j α h g g'' (w ++ w') (G ≫ G') := by
  have hw : widthW w' (2 * g'') = 2 * g' := by
    have := (e'.eqv fun _ => 0).width
    rwa [n_run, n_top, n_top] at this
  refine ⟨(okW_append w w' _).2 ⟨hw.symm ▸ e.ok, e'.ok⟩, fun K => ?_⟩
  rw [append_run]
  have hgood : Good (KL.run j α h w' (top j g'' K)) :=
    (good_top hj g'' K).run hj (by rw [n_top]; exact e'.ok)
  refine ((e'.eqv K).run hj hgood (by rw [n_run, n_top, hw]; exact e.ok)).trans
    ((e.eqv _).trans ?_)
  have : headV G (headV G' K) = headV (show Box C _ _ from G ≫ G') K := by
    funext L
    by_cases hL : coendLine F g ++ L.drop (coendLine F g).length = L
    · rw [← hL]
      generalize L.drop (coendLine F g).length = t
      simp only [headV, List.drop_left]
      refine Eq.trans ?_ (eq_of_line_eq (show coendLine F g ++ t = [] ++ (coendLine F g ++ t) from
        rfl) (pullW_coupon_comp [] t G G' K)).symm
      refine (pullW_congr (show IsPath (coendLine F g ++ t) [(⟨[], .coupon G, t⟩ : Sl C)]
        (coendLine F g' ++ t) from ⟨rfl, rfl⟩) ?_).trans (pullW_run [⟨[], .coupon G, t⟩] [_] K _)
      simp only [headV, List.drop_left]
    · simp only [headV, pullW_cons, pullW_nil]
      rw [pre_eq_zero _ _ (by simpa [Slice.src, Generator.src] using hL),
        pre_eq_zero _ _ (by simpa [Slice.src, Generator.src] using hL)]
  rw [this]
  exact Eqv.refl _

end Kirby.KL
