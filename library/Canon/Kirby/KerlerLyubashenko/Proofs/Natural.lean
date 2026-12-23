/-
Morphisms that pass the pieces of a diagram.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.States

/-!
# Natural coupons and turning morphisms

The coupon of a natural endomorphism of the identity passes every word of slices, and a morphism
and its mate turn at maxima and minima.

## Main results

* `Kirby.KL.same_natural`: a word passes the coupon.
* `Kirby.KL.arrV_ringS`: a morphism on a strand passes a dotted unknot.
* `Kirby.KL.turns_arrow`: a morphism and its mate turn.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

theorem same_symm {w w' : List (Sl C)} (e : Same w w') : Same w' w :=
  let ⟨s, t, p, p', he⟩ := e
  ⟨s, t, p', p, he.symm⟩

/-- A morphism and its mate turn. -/
theorem turns_arrow {A B : C} (g : A ⟶ B) :
    Turns (a := (A, true)) (b := (B, true)) g (rightAdjointMate g) :=
  ⟨evalEq_arrow_cap true g, same_symm (evalEq_arrow_cap false g), evalEq_arrow_cup true g,
    same_symm (evalEq_arrow_cup false g)⟩

/-- The coupon of a natural endomorphism of the identity on a line. -/
def natS (h : 𝟭 C ⟶ 𝟭 C) (s : List (TangleEnd C)) : Sl C :=
  ⟨[], .coupon (show Box C s s from h.app _), []⟩

theorem evalPath_natS (h : 𝟭 C ⟶ 𝟭 C) (s : List (TangleEnd C))
    (p : IsPath s [natS h s] s) : evalPath id boxMap [natS h s] p = h.app (lineObj s) := by
  let d : SlicedTangle C (Box C) s s := couponDiagram (show Box C s s from h.app _)
  exact eval_couponDiagram id boxMap (show Box C s s from h.app _)

/-- A word of slices passes the coupon of a natural endomorphism of the identity. -/
theorem same_natural (h : 𝟭 C ⟶ 𝟭 C) {s t : List (TangleEnd C)} {u : List (Sl C)}
    (hu : IsPath s u t) : Same (u ++ [natS h t]) (natS h s :: u) := by
  have ps : IsPath s [natS h s] s :=
    ⟨by simp [natS, Slice.src, Generator.src], by simp [IsPath, natS, Slice.tgt, Generator.tgt]⟩
  have pt : IsPath t [natS h t] t :=
    ⟨by simp [natS, Slice.src, Generator.src], by simp [IsPath, natS, Slice.tgt, Generator.tgt]⟩
  refine ⟨s, t, hu.append pt, ps.append hu, ?_⟩
  show _ = evalPath id boxMap ([natS h s] ++ u) (ps.append hu)
  rw [evalPath_append id boxMap hu pt, evalPath_append id boxMap ps hu, evalPath_natS,
    evalPath_natS]
  exact h.naturality _

variable [HasZeroMorphisms C]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem ringS_append (h : 𝟭 C ⟶ 𝟭 C) (l s r : List (TangleEnd C)) :
    ringS h (l ++ (s ++ r)) l.length s.length = (natS h s).whisker l r := by
  have e : ∀ {s' : List (TangleEnd C)}, s' = s →
      (⟨l, .coupon (show Box C s' s' from h.app _), r⟩ : Sl C) =
        ⟨l, .coupon (show Box C s s from h.app _), r⟩ := by
    rintro s' rfl; rfl
  simpa [ringS, natS, Slice.whisker, List.drop_append] using e (s' := ((l ++ (s ++ r)).drop
      l.length).take s.length) (by simp)

/-- A natural coupon passes a word of slices between the same strands. -/
theorem pullW_natural (h : 𝟭 C ⟶ 𝟭 C) {s t : List (TangleEnd C)} {u : List (Sl C)}
    (hu : IsPath s u t) (l r : List (TangleEnd C)) (K : Val C) :
    pullW (u.map (Slice.whisker · l r) ++ [(natS h t).whisker l r]) K (l ++ (s ++ r)) =
      pullW ((natS h s).whisker l r :: u.map (Slice.whisker · l r)) K (l ++ (s ++ r)) := by
  have e := same_natural h hu
  obtain ⟨s', t', p, p', -⟩ := id e
  have ps : IsPath s [natS h s] s :=
    ⟨by simp [natS, Slice.src, Generator.src], by simp [IsPath, natS, Slice.tgt, Generator.tgt]⟩
  have pt : IsPath t [natS h t] t :=
    ⟨by simp [natS, Slice.src, Generator.src], by simp [IsPath, natS, Slice.tgt, Generator.tgt]⟩
  have e' := pullW_eq_of_evalEq e l r ((hu.append pt).whisker l r) ((ps.append hu).whisker l r) K
  simpa using e'

/-- A morphism on a strand passes a dotted unknot. -/
theorem arrV_ringS {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (h : 𝟭 C ⟶ 𝟭 C)
    (K : Val C) {M : List (TangleEnd C)} {p i k : ℕ} (hi : i + k ≤ M.length)
    (hp : M[p]? = some a) :
    arrV p f (fun L => pre (ringS h L i k) K L) M = pre (ringS h M i k) (arrV p f K) M := by
  obtain ⟨l₀, s, r₀, rfl, rfl, rfl⟩ : ∃ l s r, M = l ++ (s ++ r) ∧ l.length = i ∧ s.length = k :=
    ⟨M.take i, (M.drop i).take k, M.drop (i + k), by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
      by simp; omega, by simp; omega⟩
  rw [ringS_append]
  rcases Nat.lt_or_ge p l₀.length with hp₀ | hp₀
  · obtain ⟨l, m, rfl, rfl⟩ := exists_split (L := l₀) (p := p) (a := a) <| by
      rw [← hp, List.getElem?_append_left hp₀]
    have e : ∀ c : TangleEnd C, (l ++ c :: m) ++ (s ++ r₀) = l ++ c :: (m ++ (s ++ r₀)) :=
      fun c => by simp
    rw [e a, arrV_pre, ← e b, ← e a, show (l ++ a :: m).length = (l ++ b :: m).length by simp,
      ringS_append,
      pre_arrV f K _ (l := l) (r := m ++ (s ++ r₀)) (by simp [natS, Slice.src, Slice.whisker,
        Generator.src]) (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]) rfl, e a]
    simpa [natS, Slice.whisker, arrowS, Generator.src, Generator.tgt] using
      pullW_interchange (.coupon (arrow f))
        (.coupon (show Box C s s from h.app _)) l m r₀ K
  rcases Nat.lt_or_ge p (l₀.length + s.length) with hp₁ | hp₁
  · obtain ⟨l₁, r₁, rfl, hl₁⟩ := exists_split (L := s) (p := p - l₀.length) (a := a) <| by
      rw [← hp, List.getElem?_append_right hp₀, List.getElem?_append_left (by omega)]
    obtain rfl : p = (l₀ ++ l₁).length := by simp; omega
    have e : ∀ c : TangleEnd C,
        l₀ ++ ((l₁ ++ c :: r₁) ++ r₀) = (l₀ ++ l₁) ++ c :: (r₁ ++ r₀) := fun c => by simp
    rw [e a, arrV_pre, ← e b, ← e a,
      show (l₁ ++ a :: r₁).length = (l₁ ++ b :: r₁).length by simp, ringS_append,
      pre_arrV f K _ (l := l₀ ++ l₁) (r := r₁ ++ r₀) (by simp [natS, Slice.src, Slice.whisker,
        Generator.src]) (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]) rfl]
    simpa [natS, Slice.whisker, arrowS] using
      pullW_natural h (u := [arrowS l₁ r₁ f]) (show IsPath (l₁ ++ a :: r₁) [arrowS l₁ r₁ f]
        (l₁ ++ b :: r₁) from ⟨rfl, rfl⟩) l₀ r₀ K
  · obtain ⟨m, r, rfl, hm⟩ := exists_split (L := r₀) (p := p - l₀.length - s.length) (a := a) <| by
      rw [← hp, List.getElem?_append_right hp₀, List.getElem?_append_right (by omega)]
    obtain rfl : p = (l₀ ++ s ++ m).length := by simp; omega
    have e : ∀ c : TangleEnd C, l₀ ++ (s ++ (m ++ c :: r)) = (l₀ ++ s ++ m) ++ c :: r :=
      fun c => by simp
    rw [e a, arrV_pre, ← e b, ← e a, ringS_append,
      pre_arrV f K _ (l := l₀ ++ s ++ m) (r := r) (by simp [natS, Slice.src, Slice.whisker,
        Generator.src]) (by simp [natS, Slice.tgt, Slice.whisker, Generator.tgt]) rfl]
    simpa [natS, Slice.whisker, arrowS, Generator.src, Generator.tgt] using
      (pullW_interchange (.coupon (show Box C s s from h.app _)) (.coupon (arrow f)) l₀ m r K).symm

end Kirby.KL
