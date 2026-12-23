/-
An absorbed parallel strand moves a strand past a closed loop.
-/
import Canon.Lyubashenko.Proofs.Contraction.Cable
import Canon.Lyubashenko.Proofs.Contraction.Absorb

/-!
# The slide of a strand over a closed loop

A loop closed by an absorbing element on the left of a strand is the loop with a parallel copy on
its outer side that is joined to the strand by a band.  The copy may have either direction, since
its colour may be replaced by an isomorphic one pointing upwards.

## Main results

* `Kirby.KL.isLift_pre_left`, `Kirby.KL.isLift_pre_right`: lifts of families behind a slice.
* `Kirby.KL.closeV_slide`: the slide.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A lift behind a slice to the left of the legs. -/
theorem isLift_pre_left (g : Generator C (Box C)) (l m r : List (TangleEnd C)) (d : Bool)
    {K K₀ H : Val C}
    (hK : ∀ X : C, K₀ (l ++ (g.src ++ (m ++ (pairLine d X X ++ r)))) =
      pullW [⟨l, g, m ++ (pairLine d X X ++ r)⟩] K (l ++ (g.src ++ (m ++ (pairLine d X X ++ r)))))
    (hH : IsLift j (l ++ (g.tgt ++ m)) r d K H) :
    IsLift j (l ++ (g.src ++ m)) r d K₀ (pullW [⟨l, g, m ++ ((F, true) :: r)⟩] H) := by
  intro X
  rw [pullW_run]
  refine eq_of_line_eq (show l ++ (g.src ++ m) ++ (pairLine d X X ++ r) =
    l ++ (g.src ++ (m ++ (pairLine d X X ++ r))) by simp [List.append_assoc]) ?_
  refine Eq.trans (pullW_interchange g (.coupon (legBox j d X)) l m r H).symm
    (Eq.trans ?_ (hK X).symm)
  refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr
    (s := l ++ (g.src ++ (m ++ (pairLine d X X ++ r))))
    (t := l ++ (g.tgt ++ (m ++ (pairLine d X X ++ r))))
    (show IsPath (l ++ (g.src ++ (m ++ (pairLine d X X ++ r))))
      [(⟨l, g, m ++ (pairLine d X X ++ r)⟩ : Sl C)] _ from ⟨rfl, rfl⟩) ?_)
  exact eq_of_line_eq (show l ++ (g.tgt ++ (m ++ (pairLine d X X ++ r))) =
    l ++ (g.tgt ++ m) ++ (pairLine d X X ++ r) by simp [List.append_assoc]) (hH X)

/-- A lift behind a slice to the right of the legs. -/
theorem isLift_pre_right (g : Generator C (Box C)) (l m r : List (TangleEnd C)) (d : Bool)
    {K K₀ H : Val C}
    (hK : ∀ X : C, K₀ (l ++ (pairLine d X X ++ (m ++ (g.src ++ r)))) =
      pullW [⟨l ++ (pairLine d X X ++ m), g, r⟩] K (l ++ (pairLine d X X ++ (m ++ (g.src ++ r)))))
    (hH : IsLift j l (m ++ (g.tgt ++ r)) d K H) :
    IsLift j l (m ++ (g.src ++ r)) d K₀ (pullW [⟨l ++ ((F, true) :: m), g, r⟩] H) := by
  intro X
  simp only [pullW_run]
  refine Eq.trans (pullW_interchange (.coupon (legBox j d X)) g l m r H)
    (Eq.trans ?_ (hK X).symm)
  refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr
    (t := l ++ (pairLine d X X ++ (m ++ (g.tgt ++ r)))) ?_ (hH X))
  exact ⟨by simp [Slice.src, Generator.src, List.append_assoc],
    by simp [IsPath, Slice.tgt, List.append_assoc]; rfl⟩

/-- A zigzag with the strand on the left is the strand. -/
theorem pullW_zigzagLeft (l r : List (TangleEnd C)) (a : TangleEnd C) (K : Val C) :
    pullW [⟨l ++ [a], .cup a.flip, r⟩, ⟨l, .cap a, a :: r⟩] K (l ++ a :: r) =
      K (l ++ a :: r) := by
  have e := pullW_eq_of_evalEq (evalEq_zigzagLeft id boxMap a) l r (L := l ++ a :: r)
    (t := l ++ a :: r) (t' := l ++ a :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath]) K
  simpa [Slice.whisker] using e

/-- A zigzag with the strand on the right is the strand. -/
theorem pullW_zigzagRight (l r : List (TangleEnd C)) (a : TangleEnd C) (K : Val C) :
    pullW [⟨l, .cup a, a :: r⟩, ⟨l ++ [a], .cap a.flip, r⟩] K (l ++ a :: r) =
      K (l ++ a :: r) := by
  have e := pullW_eq_of_evalEq (evalEq_zigzagRight id boxMap a) l r (L := l ++ a :: r)
    (t := l ++ a :: r) (t' := l ++ a :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath]) K
  simpa [Slice.whisker] using e

/-- Inverse morphisms on a strand are the strand. -/
theorem pullW_arrow_inv (l r : List (TangleEnd C)) {a b : TangleEnd C}
    (e : endObject id a ≅ endObject id b) (K : Val C) :
    pullW [arrowS l r e.inv, arrowS l r e.hom] K (l ++ b :: r) = K (l ++ b :: r) := by
  have h := pullW_coupon_comp l r (s := [b]) (t := [a]) (u := [b]) (arrow e.inv) (arrow e.hom) K
  refine h.symm.trans (Eq.trans ?_ (pullW_coupon_id l r [b] K))
  congr 2
  simp [arrow]

variable (hj : IsRightDualCoend F j) (habs : IsAbsorbing j α)
include hj habs

/-- **The slide.**  Let `K` be the family beside a strand `c` of a loop to be closed, let `M` be
`K` in the colour of two merged strands, `N` the same with the outer strand turned to the
direction of `c`, and `P` be `N` below the band that joins the outer strand to `c`.  Closing the
inner loop of `P` and then the band gives the closing of `K`. -/
theorem closeV_slide {l r : List (TangleEnd C)} {c : TangleEnd C} {B : C}
    (e : endObject id c ≅ endObject id (B, true))
    (e' : endObject id c.flip ≅ endObject id (B, false))
    (hcap : Same [arrowS [] [c.flip] e.hom, arrowS [(B, true)] [] e'.hom, ⟨[], .cap (B, true), []⟩]
      [⟨[], .cap c, []⟩])
    {K M N P HK HN : Val C}
    (hM : ∀ U : C, M (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r) =
      pullW (mergeW l (c :: r) B U) K
        (l ++ (B, true) :: (U, true) :: (U, false) :: (B, false) :: c :: r))
    (hN : ∀ U : C, N (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) =
      pullW [arrowS l ((U, true) :: (U, false) :: c.flip :: c :: r) e.hom,
        arrowS (l ++ [(B, true), (U, true), (U, false)]) (c :: r) e'.hom] M
        (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r))
    (hP : ∀ U : C, P (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r) =
      pullW [⟨l ++ [c, (U, true), (U, false)], .cap c.flip, r⟩,
        ⟨l ++ [c, (U, true), (U, false)], .cup c.flip, r⟩] N
        (l ++ c :: (U, true) :: (U, false) :: c.flip :: c :: r))
    (hHK : IsLift j l (c :: r) true K HK)
    (hHN : IsLift j (l ++ [c]) (c.flip :: c :: r) true N HN) :
    pullW [⟨l, .cup c, c :: r⟩] (closeV j α (l.length + 1) true P) (l ++ c :: r) =
      closeV j α l.length true K (l ++ c :: r) := by
  -- the merged family has a lift, since the inverse morphisms may be put below it
  let Q : Val C := fun L => pullW [(⟨l, .coupon (arrow e.inv), L.drop (l.length + 1)⟩ : Sl C)] N L
  have hQ : ∀ X : C, Q (l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r) =
      pullW [arrowS l ((X, true) :: (X, false) :: c.flip :: c :: r) e.inv] N
        (l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r) := fun X => by
    simp [Q, arrowS, List.drop_append, List.drop_eq_nil_of_le]
  have h₁ : IsLift j (l ++ [(B, true)]) (c.flip :: c :: r) true Q
      (pullW [⟨l, .coupon (arrow e.inv), [] ++ ((F, true) :: c.flip :: c :: r)⟩] HN) :=
    isLift_pre_left (K₀ := Q) (.coupon (arrow e.inv)) l [] (c.flip :: c :: r) true
      (fun X => hQ X) hHN
  have hMQ : ∀ X : C, M (l ++ (B, true) :: (X, true) :: (X, false) :: (B, false) :: c :: r) =
      pullW [arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.inv] Q
        (l ++ (B, true) :: (X, true) :: (X, false) :: (B, false) :: c :: r) := by
    intro X
    symm
    refine (pullW_congr (t := l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r)
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (hQ X)).trans
          ?_
    rw [pullW_run, pullW_congr (t := l ++ c :: (X, true) :: (X, false) :: c.flip :: c :: r)
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (hN X),
      pullW_run]
    rw [show ([arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.inv] ++
        [arrowS l ((X, true) :: (X, false) :: c.flip :: c :: r) e.inv]) ++
        [arrowS l ((X, true) :: (X, false) :: c.flip :: c :: r) e.hom,
          arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.hom] =
      [arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.inv] ++
        ([arrowS l ((X, true) :: (X, false) :: c.flip :: c :: r) e.inv,
          arrowS l ((X, true) :: (X, false) :: c.flip :: c :: r) e.hom] ++
          [arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.hom]) from rfl,
      pullW_append, pullW_append]
    refine (pullW_congr (t := l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r)
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (pullW_arrow_inv l _ e _)).trans ?_
    rw [pullW_run]
    exact eq_of_line_eq (by simp) (pullW_arrow_inv (l ++ [(B, true), (X, true), (X, false)])
      (c :: r) e' M)
  have h₂ : IsLift j (l ++ [(B, true)]) ((B, false) :: c :: r) true M
      (pullW [⟨(l ++ [(B, true)]) ++ ((F, true) :: []), .coupon (arrow e'.inv), c :: r⟩]
        (pullW [⟨l, .coupon (arrow e.inv), [] ++ ((F, true) :: c.flip :: c :: r)⟩] HN)) :=
    isLift_pre_right (K₀ := M) (.coupon (arrow e'.inv)) (l ++ [(B, true)]) [] (c :: r) true
      (fun X => eq_of_line_eq (L' := l ++ (B, true) :: (X, true) :: (X, false) :: (B, false) :: c
          :: r)
        (by simp [Generator.src]) (by simpa [Generator.src, arrowS, pairLine] using hMQ X)) h₁
  -- absorbing, and turning the outer strand back
  have eM : closeV j α (l.length + 1) true M (l ++ (B, true) :: (B, false) :: c :: r) =
      pullW [⟨l, .cap (B, true), c :: r⟩] (closeV j α l.length true K)
        (l ++ (B, true) :: (B, false) :: c :: r) :=
    habs B l (c :: r) K M HK hHK hM
  let R : Val C := fun L =>
    pullW [(⟨L.take (l.length + 3), .coupon (arrow e'.hom), c :: r⟩ : Sl C)] M L
  have hR : ∀ X : C, R (l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r) =
      pullW [arrowS (l ++ [(B, true), (X, true), (X, false)]) (c :: r) e'.hom] M
        (l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r) := fun X => by
    simp [R, arrowS, List.take_append, List.take_of_length_le]
  have hR' : ∀ X : C, R ((l ++ [(B, true)]) ++ (pairLine true X X ++
        ([] ++ ((Generator.coupon (arrow e'.hom) : Generator C (Box C)).src ++ c :: r)))) =
      pullW [⟨(l ++ [(B, true)]) ++ (pairLine true X X ++ []), .coupon (arrow e'.hom), c :: r⟩] M
        ((l ++ [(B, true)]) ++ (pairLine true X X ++
          ([] ++ ((Generator.coupon (arrow e'.hom) : Generator C (Box C)).src ++ c :: r)))) :=
    fun X => eq_of_line_eq (L' := l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r)
      (by simp [Generator.src]) (by simpa [arrowS, pairLine] using hR X)
  have h₃ : IsLift j (l ++ [(B, true)]) (c.flip :: c :: r) true R
      (pullW [⟨(l ++ [(B, true)]) ++ ((F, true) :: []), .coupon (arrow e'.hom), c :: r⟩]
        (pullW [⟨(l ++ [(B, true)]) ++ ((F, true) :: []), .coupon (arrow e'.inv), c :: r⟩]
          (pullW [⟨l, .coupon (arrow e.inv), [] ++ ((F, true) :: c.flip :: c :: r)⟩] HN))) :=
    isLift_pre_right (K₀ := R) (.coupon (arrow e'.hom)) (l ++ [(B, true)]) [] (c :: r) true hR' h₂
  have eN : closeV j α (l.length + 1) true N (l ++ c :: c.flip :: c :: r) =
      pullW [arrowS l (c.flip :: c :: r) e.hom, arrowS (l ++ [(B, true)]) (c :: r) e'.hom]
        (closeV j α (l.length + 1) true M) (l ++ c :: c.flip :: c :: r) := by
    have a := closeV_slice_left (α := α) hj (.coupon (arrow e.hom)) l [] (c.flip :: c :: r) true
      (K₀ := N) (fun X => ?_) h₃
    · have b := closeV_slice_right (α := α) hj (.coupon (arrow e'.hom)) (l ++ [(B, true)]) []
        (c :: r) true (K₀ := R) hR' h₂
      simp only [Generator.src, Generator.tgt, List.nil_append, List.cons_append,
        List.append_nil, List.length_append, List.length_singleton] at a b
      refine a.trans (Eq.trans ?_ (congrFun (pullW_append [_] [_] _) _).symm)
      refine pullW_congr (t := l ++ (B, true) :: c.flip :: c :: r)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ?_
      exact eq_of_line_eq (L' := (l ++ [(B, true)]) ++ c.flip :: c :: r) (by simp) b
    · refine (hN X).trans ?_
      refine Eq.trans (congrFun (pullW_append [_] [_] M) _) (pullW_congr
        (t := l ++ (B, true) :: (X, true) :: (X, false) :: c.flip :: c :: r)
        (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (hR X).symm)
  have eN' : closeV j α (l.length + 1) true N (l ++ c :: c.flip :: c :: r) =
      pullW [⟨l, .cap c, c :: r⟩] (closeV j α l.length true K) (l ++ c :: c.flip :: c :: r) := by
    have e₀ := pullW_eq_of_evalEq hcap l (c :: r) (L := l ++ c :: c.flip :: c :: r)
      (t := l ++ c :: r) (t' := l ++ c :: r)
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (closeV j α l.length true K)
    simp only [List.map_cons, List.map_nil, Slice.whisker, arrowS, List.append_nil,
      List.nil_append, List.singleton_append] at e₀
    refine eN.trans (Eq.trans ?_ e₀)
    refine Eq.trans ?_ (congrFun (pullW_append [_, _] [_] _) _).symm
    refine pullW_congr (t := l ++ (B, true) :: (B, false) :: c :: r) ?_ eM
    simp [IsPath, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  -- the band
  let T : Val C := fun L => pullW [(⟨L.take (l.length + 3), .cup c.flip, r⟩ : Sl C)] N L
  have hT : ∀ X : C, T (l ++ c :: (X, true) :: (X, false) :: r) =
      pullW [⟨l ++ [c, (X, true), (X, false)], .cup c.flip, r⟩] N
        (l ++ c :: (X, true) :: (X, false) :: r) := fun X => by
    simp [T, List.take_append, List.take_of_length_le]
  have hT' : ∀ X : C, T ((l ++ [c]) ++ (pairLine true X X ++
        ([] ++ ((Generator.cup c.flip : Generator C (Box C)).src ++ r)))) =
      pullW [⟨(l ++ [c]) ++ (pairLine true X X ++ []), .cup c.flip, r⟩] N
        ((l ++ [c]) ++ (pairLine true X X ++
          ([] ++ ((Generator.cup c.flip : Generator C (Box C)).src ++ r)))) :=
    fun X => eq_of_line_eq (L' := l ++ c :: (X, true) :: (X, false) :: r)
      (by simp [Generator.src]) (by simpa [pairLine] using hT X)
  have hHN' : IsLift j (l ++ [c]) ([] ++ ((Generator.cup c.flip : Generator C (Box C)).tgt ++ r))
      true N HN := by
    simpa [Generator.tgt] using hHN
  have h₄ : IsLift j (l ++ [c]) r true T
      (pullW [⟨(l ++ [c]) ++ ((F, true) :: []), .cup c.flip, r⟩] HN) :=
    isLift_pre_right (K₀ := T) (.cup c.flip) (l ++ [c]) [] r true hT' hHN'
  have eP : closeV j α (l.length + 1) true P (l ++ c :: c.flip :: c :: r) =
      pullW [⟨l ++ [c], .cap c.flip, r⟩, ⟨l ++ [c], .cup c.flip, r⟩]
        (closeV j α (l.length + 1) true N) (l ++ c :: c.flip :: c :: r) := by
    have a := closeV_slice_right (α := α) hj (.cap c.flip) (l ++ [c]) [] r true (K₀ := P)
      (fun X => ?_) h₄
    · have b := closeV_slice_right (α := α) hj (.cup c.flip) (l ++ [c]) [] r true
        (K₀ := T) hT' hHN'
      simp only [Generator.src, List.nil_append, List.cons_append, List.append_nil,
        List.length_append, List.length_singleton] at a b
      refine (eq_of_line_eq (L' := (l ++ [c]) ++ c.flip :: c.flip.flip :: r) (by simp)
        (K' := pullW [⟨l ++ [c], .cap c.flip, r⟩] (closeV j α (l.length + 1) true T)) a).trans
          (Eq.trans ?_ (congrFun (pullW_append [_] [_] _) _).symm)
      refine pullW_congr (t := l ++ c :: r)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ?_
      exact eq_of_line_eq (L' := (l ++ [c]) ++ r) (by simp) b
    · refine eq_of_line_eq (L' := l ++ c :: (X, true) :: (X, false) :: c.flip :: c :: r)
        (by simp [Generator.src, TangleEnd.flip_flip]) ?_
      refine (hP X).trans ?_
      simp only [pairLine, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
      refine Eq.trans (congrFun (pullW_append [_] [_] N) _) (pullW_congr
        (t := l ++ c :: (X, true) :: (X, false) :: r)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (hT X).symm)
  have p₁ : IsPath (l ++ c :: r) [(⟨l, .cup c, c :: r⟩ : Sl C)]
      (l ++ c :: c.flip :: c :: r) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₂ : IsPath (l ++ c :: r)
      [(⟨l, .cup c, c :: r⟩ : Sl C), ⟨l ++ [c], .cap c.flip, r⟩, ⟨l ++ [c], .cup c.flip, r⟩]
      (l ++ c :: c.flip :: c :: r) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  rw [pullW_congr p₁ eP, pullW_run, List.singleton_append, pullW_congr p₂ eN', pullW_run]
  rw [show ([(⟨l, .cup c, c :: r⟩ : Sl C), ⟨l ++ [c], .cap c.flip, r⟩,
      ⟨l ++ [c], .cup c.flip, r⟩] ++ [⟨l, .cap c, c :: r⟩]) =
        [⟨l, .cup c, c :: r⟩, ⟨l ++ [c], .cap c.flip, r⟩] ++
          [⟨l ++ [c], .cup c.flip, r⟩, ⟨l, .cap c, c :: r⟩] from rfl, pullW_append,
    pullW_zigzagRight, pullW_zigzagLeft]

end Kirby.KL
