import Canon.KLR.BraidingBimodule
import Canon.Lemmas.KLR.BraidingBimoduleActions
import Canon.Lemmas.KLR.WStendhalExamples
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases

/-!
# Tests for the bimodules `B̃_w` and `B_w`

A black strand slides over the crossing of two red strands, three red strands satisfy the braid
move, and below a crossing a red strand keeps its weight: a black strand that crosses it twice
gets as many dots as the weight from the top says. Diagrams with a black strand leftmost at
some height vanish in `B_w`.

With one black strand every relation equates two diagrams, so a function of the diagrams that
agrees on the two sides gives a functional. Counting dots, and `λ^i` for each crossing of the
black strand to the right of a red strand with weight `λ`, shows that `B̃_w` is not zero and that
dots are not trivial; for positive weights `B_w` is not zero.
-/

namespace KLR.BraidingBimoduleSanity

open KLRAlgebra (lo hi)
open WStendhalDiagram WStendhalExamples Polynomial

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- The class in `B̃_w` of a list of pieces between two triples. -/
noncomputable def cls (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) {ν : Multiset I} (s : StendhalTriple lam ν)
    (D : List (Piece lam ν)) (t : StendhalTriple lam ν) : LocalWQuotient.bimodule Q lam w ν :=
  LocalWQuotient.mk (toSpan w (Finsupp.single (s, D, t) 1))

/-- The class in `B_w` of an element of `B̃_w`. -/
noncomputable def inB (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) (x : LocalWQuotient Q lam w ν) :
    BraidingBimodule Q lam w ν :=
  Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam w ν) x

/-! ### The relations -/

theorem cls_move {u D p q : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (h : CrossingMove p q) :
    cls Q lam w s (u ++ p ++ D) t = cls Q lam w s (u ++ q ++ D) t :=
  (Submodule.Quotient.eq _).2 <| by
    rw [← map_sub]
    exact Submodule.subset_span (Or.inr ⟨u, D, p, q, s, t, h, rfl⟩)

/-- A black strand from the upper left to the lower right slides over a red crossing. -/
theorem cls_slide_left (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.left (lo m) b c),
        Sum.inl (StendhalDiagram.left (hi m) a b), redCross m a] ++ D) t =
      cls Q lam w s (u ++ [redCross m c, Sum.inl (StendhalDiagram.left (lo m) b c),
        Sum.inl (StendhalDiagram.left (hi m) a b)] ++ D) t :=
  cls_move (Or.inl ⟨m, a, b, c, h₁, h₂, rfl, rfl⟩)

/-- Its mirror image. -/
theorem cls_slide_right (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.right (hi m) a b),
        Sum.inl (StendhalDiagram.right (lo m) b c), redCross m c] ++ D) t =
      cls Q lam w s (u ++ [redCross m a, Sum.inl (StendhalDiagram.right (hi m) a b),
        Sum.inl (StendhalDiagram.right (lo m) b c)] ++ D) t :=
  cls_move (Or.inr (Or.inl ⟨m, a, b, c, h₁, h₂, rfl, rfl⟩))

/-- A black strand between two red strands slides from one side of their crossing to the
other. -/
theorem cls_slide_middle (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.right (lo m) b c), redCross m c,
        Sum.inl (StendhalDiagram.left (lo m) b c)] ++ D) t =
      cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.left (hi m) a b), redCross m a,
        Sum.inl (StendhalDiagram.right (hi m) a b)] ++ D) t :=
  cls_move (Or.inr (Or.inr (Or.inl ⟨m, a, b, c, h₁, h₂, rfl, rfl⟩)))

/-- The two reduced diagrams of the reversal of three red strands are equal. -/
theorem cls_braid (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 3 → I → ℕ) :
    cls Q lam (Equiv.swap (0 : Fin 3) 2) (bare lam) [redCross (0 : Fin 2) (bare lam),
        redCross (1 : Fin 2) (bare lam), redCross (0 : Fin 2) (bare lam)] (bare lam) =
      cls Q lam (Equiv.swap (0 : Fin 3) 2) (bare lam) [redCross (1 : Fin 2) (bare lam),
        redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)] (bare lam) :=
  cls_move (lam := lam) (u := []) (D := [])
    (p := [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam),
      redCross (0 : Fin 2) (bare lam)])
    (q := [redCross (1 : Fin 2) (bare lam), redCross (0 : Fin 2) (bare lam),
      redCross (1 : Fin 2) (bare lam)])
    (Or.inr (Or.inr (Or.inr ⟨(0 : Fin 2), (1 : Fin 2), bare lam, rfl, rfl, rfl, rfl, rfl⟩)))

/-- One black strand on the left of two red strands. -/
def leftmost (lam : Fin 2 → I → ℕ) (i : I) : StendhalTriple lam ({i} : Multiset I) where
  seq := ⟨fun _ => i, rfl⟩
  kappa := ⟨fun _ => ⟨1, by simp⟩, fun _ _ _ => le_rfl⟩

/-- The black strand at the right of both red strands steps between them. -/
theorem step_last (lam : Fin 2 → I → ℕ) (i : I) :
    (last lam i).Step (hi (0 : Fin 1)) (middle lam i) :=
  ⟨rfl, rfl, fun m hm => by fin_cases m <;> first | rfl | exact absurd rfl hm⟩

/-- The black strand between two red strands steps to their left. -/
theorem step_middle (lam : Fin 2 → I → ℕ) (i : I) :
    (middle lam i).Step (lo (0 : Fin 1)) (leftmost lam i) :=
  ⟨rfl, rfl, fun m hm => by fin_cases m <;> first | rfl | exact absurd rfl hm⟩

/-- Two pictures with one black and two red strands: the black strand ends on the left of both red strands, having passed over their crossing from the lower right. -/
theorem cls_left_picture (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ) (i : I) :
    cls Q lam (Equiv.swap (0 : Fin 2) 1) (last lam i) [
          Sum.inl (StendhalDiagram.left (0 : Fin 2) (middle lam i) (leftmost lam i)),
          Sum.inl (StendhalDiagram.left (1 : Fin 2) (last lam i) (middle lam i)),
          redCross (0 : Fin 1) (last lam i)] (leftmost lam i) =
      cls Q lam (Equiv.swap (0 : Fin 2) 1) (last lam i) [
          redCross (0 : Fin 1) (leftmost lam i),
          Sum.inl (StendhalDiagram.left (0 : Fin 2) (middle lam i) (leftmost lam i)),
          Sum.inl (StendhalDiagram.left (1 : Fin 2) (last lam i) (middle lam i))] (leftmost lam i) :=
  cls_slide_left (Q := Q) (w := Equiv.swap (0 : Fin 2) 1) (0 : Fin 1) (step_last lam i)
    (step_middle lam i) [] []

/-- Two pictures with one black and two red strands: the black strand ends on the right of both red strands, having passed over their crossing from the lower left. -/
theorem cls_right_picture (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ) (i : I) :
    cls Q lam (Equiv.swap (0 : Fin 2) 1) (leftmost lam i) [
          Sum.inl (StendhalDiagram.right (1 : Fin 2) (last lam i) (middle lam i)),
          Sum.inl (StendhalDiagram.right (0 : Fin 2) (middle lam i) (leftmost lam i)),
          redCross (0 : Fin 1) (leftmost lam i)] (last lam i) =
      cls Q lam (Equiv.swap (0 : Fin 2) 1) (leftmost lam i) [
          redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right (1 : Fin 2) (last lam i) (middle lam i)),
          Sum.inl (StendhalDiagram.right (0 : Fin 2) (middle lam i) (leftmost lam i))] (last lam i) :=
  cls_slide_right (Q := Q) (w := Equiv.swap (0 : Fin 2) 1) (0 : Fin 1) (step_last lam i)
    (step_middle lam i) [] []

/-- Two pictures with one black and two red strands: the black strand between the red strands goes round their crossing on either side. -/
theorem cls_middle_picture (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ) (i : I) :
    cls Q lam (Equiv.swap (0 : Fin 2) 1) (middle lam i) [
          Sum.inl (StendhalDiagram.right (0 : Fin 2) (middle lam i) (leftmost lam i)),
          redCross (0 : Fin 1) (leftmost lam i),
          Sum.inl (StendhalDiagram.left (0 : Fin 2) (middle lam i) (leftmost lam i))] (middle lam i) =
      cls Q lam (Equiv.swap (0 : Fin 2) 1) (middle lam i) [
          Sum.inl (StendhalDiagram.left (1 : Fin 2) (last lam i) (middle lam i)),
          redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right (1 : Fin 2) (last lam i) (middle lam i))] (middle lam i) :=
  cls_slide_middle (Q := Q) (w := Equiv.swap (0 : Fin 2) 1) (0 : Fin 1) (step_last lam i)
    (step_middle lam i) [] []

/-- A word of one generating diagram puts its pieces on the lists with the fitting top. -/
theorem rawWord_gen [DecidableEq (StendhalTriple lam ν)] {lam' : Fin l → I → ℕ}
    (g : StendhalAlgebra.Gen lam' ν) (a b : StendhalTriple lam ν) (D : List (Piece lam ν)) :
    (rawWord (FreeAlgebra.ι k g) : Module.End k (Raw lam ν →₀ k)) (Finsupp.single (a, D, b) 1) =
      if b = (StendhalAlgebra.genBottom g).relabel lam then
        Finsupp.single (a, (genPieces lam g).map Sum.inl ++ D,
          (StendhalAlgebra.genTop g).relabel lam) 1
      else 0 := by
  rw [rawWord, FreeAlgebra.lift_ι_apply, rawGen, Finsupp.linearCombination_single, one_smul]
  convert rfl

/-- The straight diagrams of its top and of its bottom do not change a generating diagram. -/
theorem rawWord_sandwich {lam' : Fin l → I → ℕ} (g : StendhalAlgebra.Gen lam' ν) :
    (rawWord (FreeAlgebra.ι k (Sum3.in₀ (StendhalAlgebra.genTop g) : StendhalAlgebra.Gen lam' ν) *
        FreeAlgebra.ι k g *
        FreeAlgebra.ι k (Sum3.in₀ (StendhalAlgebra.genBottom g) : StendhalAlgebra.Gen lam' ν)) :
      Module.End k (Raw lam ν →₀ k)) = rawWord (FreeAlgebra.ι k g) := by
  classical
  refine raw_ext fun ⟨a, D, c⟩ => ?_
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rawWord_gen,
    rawWord_gen g a c D]
  split_ifs with h1 h2 h2
  · rw [rawWord_gen]
    refine (congrArg _ (if_pos rfl)).trans ?_
    rw [rawWord_gen]
    exact (if_pos rfl).trans rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rw [map_zero, map_zero]

/-- A power of a dot puts that many dots. -/
theorem rawWord_dot_pow {lam' : Fin l → I → ℕ} (x : Fin (Multiset.card ν))
    (r : StendhalTriple lam' ν) (a : StendhalTriple lam ν) (D : List (Piece lam ν)) (n : ℕ) :
    (rawWord (StendhalAlgebra.dotF (k := k) x r ^ n) : Module.End k (Raw lam ν →₀ k))
        (Finsupp.single (a, D, r.relabel lam) 1) =
      Finsupp.single (a, List.replicate n (Sum.inl (StendhalDiagram.dot x (r.relabel lam))) ++ D,
        r.relabel lam) 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, StendhalAlgebra.dotF, rawWord_gen]
    exact (if_pos rfl).trans rfl

/-- The two sides of a relation between two single diagrams give the same class. -/
theorem cls_local {u D p q : List (Piece lam ν)} {a c d b : StendhalTriple lam ν}
    (hu : IsStack u d b)
    (x y : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑(redPerm u)) ν))
    (h : StendhalAlgebra.Rel Q (lam ∘ ⇑(redPerm u)) ν x y)
    (hx : (rawWord x : Module.End k (Raw lam ν →₀ k)) (Finsupp.single (a, D, c) 1) =
      Finsupp.single (a, p ++ D, d) 1)
    (hy : (rawWord y : Module.End k (Raw lam ν →₀ k)) (Finsupp.single (a, D, c) 1) =
      Finsupp.single (a, q ++ D, d) 1) :
    cls Q lam w a (u ++ p ++ D) b = cls Q lam w a (u ++ q ++ D) b := by
  classical
  have rel := mem_localRelationSpan (w := w) u rfl b h (Finsupp.single (a, D, c) 1)
  rw [hx, hy] at rel
  simp only [prepend, Finsupp.linearCombination_single, one_smul, if_pos hu] at rel
  rw [List.append_assoc, List.append_assoc]
  exact (Submodule.Quotient.eq _).2 rel

/-- A black strand that crosses a red strand twice is straight with as many dots as the weight
of that red strand says, the red strands being in the order they have at that height: the
weight in the place `m` is the weight of the strand from the place `redPerm u m` of the top. -/
theorem cls_double {u D : List (Piece lam ν)} {a b s t : StendhalTriple lam ν} {m : Fin l}
    (h : s.Step m t) (hu : IsStack u s b) :
    cls Q lam w a (u ++ [Sum.inl (StendhalDiagram.right m s t),
        Sum.inl (StendhalDiagram.left m s t)] ++ D) b =
      cls Q lam w a (u ++ List.replicate (lam (redPerm u m) (s.seq h.strand))
        (Sum.inl (StendhalDiagram.dot h.strand s)) ++ D) b := by
  classical
  let lam' : Fin l → I → ℕ := lam ∘ ⇑(redPerm u)
  have h' : (s.relabel lam').Step m (t.relabel lam') := h
  refine cls_local (c := s) (d := s) hu (StendhalAlgebra.downF h' * StendhalAlgebra.upF h')
    (StendhalAlgebra.dotF h'.strand (s.relabel lam') ^ lam' m ((s.relabel lam').seq h'.strand) *
      StendhalAlgebra.idemF (s.relabel lam'))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, _, _, h', rfl, rfl⟩)))) ?_ ?_
  · rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.downF, rawWord_gen]
    refine (congrArg _ (if_pos rfl)).trans ?_
    rw [rawWord_gen]
    exact (if_pos rfl).trans rfl
  · rw [map_mul, Module.End.mul_apply, StendhalAlgebra.idemF, rawWord_gen]
    refine (congrArg _ (if_pos rfl)).trans ?_
    exact rawWord_dot_pow h'.strand (s.relabel lam') a D _

/-- Below the crossing of two red strands the one in the second place has the weight of the
first one at the top. -/
theorem cls_double_below (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ) (i : I) :
    cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i),
        Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i)),
        Sum.inl (StendhalDiagram.left 1 (last lam i) (middle lam i))] (last lam i) =
      cls Q lam (Equiv.swap 0 1) (last lam i) (redCross (0 : Fin 1) (last lam i) ::
        List.replicate (lam 0 i) (Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (last lam i))))
        (last lam i) := by
  have h : (last lam i).Step 1 (middle lam i) :=
    ⟨rfl, rfl, fun m hm => by fin_cases m <;> first | rfl | exact absurd rfl hm⟩
  have e := cls_double (Q := Q) (w := Equiv.swap 0 1) (a := last lam i) (D := []) h
    (u := [redCross (0 : Fin 1) (last lam i)]) (b := last lam i) ⟨rfl, rfl, rfl⟩
  have hσ : redPerm [redCross (lam := lam) (0 : Fin 1) (last lam i)] 1 = 0 := by
    simp [redPerm, Piece.redPerm, redCross, lo, hi]
  rw [hσ] at e
  simp only [List.cons_append, List.nil_append, List.append_nil] at e
  exact e

/-- Diagrams with a black strand leftmost at a middle height vanish in `B_w`. -/
theorem mk_violated {s t : StendhalTriple lam ν} (D : List (Piece lam ν)) {p : Piece lam ν}
    (hp : p ∈ D) (h : p.top.IsViolated) :
    inB Q lam w ν (cls Q lam w s D t) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2
    ⟨_, Submodule.subset_span ⟨s, t, D, Or.inr ⟨p, hp, h⟩, rfl⟩, rfl⟩

/-- A diagram whose leftmost strand is black along the bottom vanishes in `B_w`, in particular
a straight one, in which no piece shows this. -/
theorem mk_violated_bottom {s t : StendhalTriple lam ν} (h : s.IsViolated)
    (D : List (Piece lam ν)) : inB Q lam w ν (cls Q lam w s D t) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2
    ⟨_, Submodule.subset_span ⟨s, t, D, Or.inl h, rfl⟩, rfl⟩

/-- A move through a crossing of red strands holds in `B_w`. -/
theorem inB_slide_left (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    inB Q lam w ν (cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.left (lo m) b c),
        Sum.inl (StendhalDiagram.left (hi m) a b), redCross m a] ++ D) t) =
      inB Q lam w ν (cls Q lam w s (u ++ [redCross m c, Sum.inl (StendhalDiagram.left (lo m) b c),
        Sum.inl (StendhalDiagram.left (hi m) a b)] ++ D) t) :=
  congrArg (inB Q lam w ν) (cls_slide_left m h₁ h₂ u D)

/-- The mirror image of that move holds in `B_w`. -/
theorem inB_slide_right (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    inB Q lam w ν (cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.right (hi m) a b),
        Sum.inl (StendhalDiagram.right (lo m) b c), redCross m c] ++ D) t) =
      inB Q lam w ν (cls Q lam w s (u ++ [redCross m a, Sum.inl (StendhalDiagram.right (hi m) a b),
        Sum.inl (StendhalDiagram.right (lo m) b c)] ++ D) t) :=
  congrArg (inB Q lam w ν) (cls_slide_right m h₁ h₂ u D)

/-- In `B_w` a black strand between two red strands slides from one side of their crossing to
the other. -/
theorem inB_slide_middle (m : Fin (l - 1)) {a b c s t : StendhalTriple lam ν}
    (h₁ : a.Step (hi m) b) (h₂ : b.Step (lo m) c) (u D : List (Piece lam ν)) :
    inB Q lam w ν (cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.right (lo m) b c), redCross m c,
        Sum.inl (StendhalDiagram.left (lo m) b c)] ++ D) t) =
      inB Q lam w ν (cls Q lam w s (u ++ [Sum.inl (StendhalDiagram.left (hi m) a b), redCross m a,
        Sum.inl (StendhalDiagram.right (hi m) a b)] ++ D) t) :=
  congrArg (inB Q lam w ν) (cls_slide_middle m h₁ h₂ u D)

/-- The braid move of three red strands holds in `B_w`. -/
theorem inB_braid (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 3 → I → ℕ) :
    inB Q lam (Equiv.swap (0 : Fin 3) 2) 0 (cls Q lam (Equiv.swap (0 : Fin 3) 2) (bare lam)
        [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam),
          redCross (0 : Fin 2) (bare lam)] (bare lam)) =
      inB Q lam (Equiv.swap (0 : Fin 3) 2) 0 (cls Q lam (Equiv.swap (0 : Fin 3) 2) (bare lam)
        [redCross (1 : Fin 2) (bare lam), redCross (0 : Fin 2) (bare lam),
          redCross (1 : Fin 2) (bare lam)] (bare lam)) :=
  congrArg (inB Q lam (Equiv.swap (0 : Fin 3) 2) 0) (cls_braid Q lam)

/-- A relation of `T̃` holds in `B_w` below a crossing of red strands, with the red labels
exchanged. -/
theorem inB_double_below (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ) (i : I) :
    inB Q lam (Equiv.swap 0 1) _ (cls Q lam (Equiv.swap 0 1) (last lam i)
        [redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i)),
          Sum.inl (StendhalDiagram.left 1 (last lam i) (middle lam i))] (last lam i)) =
      inB Q lam (Equiv.swap 0 1) _ (cls Q lam (Equiv.swap 0 1) (last lam i)
        (redCross (0 : Fin 1) (last lam i) :: List.replicate (lam 0 i)
          (Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (last lam i)))) (last lam i)) :=
  congrArg (inB Q lam (Equiv.swap 0 1) _) (cls_double_below Q lam i)

/-! ### The two actions -/

open scoped TensorProduct

/-- A tensor acts on `B̃_w` by its left factor at the top and its right one at the bottom. -/
theorem tmul_smul (a : StendhalAlgebra Q lam ν) (b : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (x : LocalWQuotient Q lam w ν) :
    (a ⊗ₜ[k] MulOpposite.op b) • (show LocalWQuotient.bimodule Q lam w ν from x) =
      (show LocalWQuotient.bimodule Q lam w ν from a • MulOpposite.op b • x) :=
  rfl

/-- A generating diagram of `T̃` acts at the top by its picture stacked on top. -/
theorem gen_top_smul_cls (g : StendhalAlgebra.Gen lam ν) (s : StendhalTriple lam ν)
    (D : List (Piece lam ν)) :
    (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g) ⊗ₜ[k]
        MulOpposite.op (1 : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)) •
        cls Q lam w s D ((StendhalAlgebra.genBottom g).relabel lam) =
      cls Q lam w s ((genPieces lam g).map Sum.inl ++ D)
        ((StendhalAlgebra.genTop g).relabel lam) := by
  classical
  show LocalWQuotient.topAction Q lam w ν (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))
    ((LocalWQuotient.bottomAction Q lam w ν 1).unop (LocalWQuotient.mk _)) = _
  rw [map_one, MulOpposite.unop_one, Module.End.one_apply]
  rw [LocalWQuotient.topAction_mk, top_toSpan, rawWord, FreeAlgebra.lift_ι_apply, rawGen,
    Finsupp.linearCombination_single, one_smul, if_pos rfl]
  rfl

/-- A generating diagram of `T̃` acts at the bottom, where the red labels are `lam ∘ w⁻¹`, by its
picture attached below. -/
theorem gen_bottom_smul_cls (g : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν) (t : StendhalTriple lam ν)
    (D : List (Piece lam ν)) :
    ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k] MulOpposite.op
        (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g))) •
        cls Q lam w ((StendhalAlgebra.genTop g).relabel lam) D t =
      cls Q lam w ((StendhalAlgebra.genBottom g).relabel lam)
        (D ++ (genPieces lam g).map Sum.inl) t := by
  classical
  show LocalWQuotient.topAction Q lam w ν 1 ((LocalWQuotient.bottomAction Q lam w ν
    (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))).unop (LocalWQuotient.mk _)) = _
  rw [map_one, Module.End.one_apply]
  rw [LocalWQuotient.bottomAction_mk, bottom_toSpan, rawWordBottom, FreeAlgebra.lift_ι_apply,
    MulOpposite.unop_op, rawGenBottom, Finsupp.linearCombination_single, one_smul, if_pos rfl]
  rfl

/-- A dot of `T̃` at the bottom of the crossing of two red strands gives the crossing with a dot
below it, the black strand being rightmost. -/
theorem dot_bottom_smul_redCross (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ)
    (i : I) :
    ((1 : StendhalAlgebra Q lam {i}) ⊗ₜ[k] MulOpposite.op (StendhalAlgebra.mk Q
        (lam ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2))⁻¹)
        (StendhalAlgebra.dotF ⟨0, by simp⟩ (last _ i)))) •
        cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i)]
          (last lam i) =
      cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i),
        Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (last lam i))] (last lam i) :=
  gen_bottom_smul_cls (Sum3.in₁ (⟨0, by simp⟩, last _ i)) (last lam i) _

/-- A straight diagram whose leftmost strand is black acts as zero on `B_w` from the right. -/
theorem op_idem_smul_eq_zero (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (hs : s.IsViolated)
    (m : BraidingBimodule Q lam w ν) :
    ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k]
      MulOpposite.op (StendhalAlgebra.idem Q (lam ∘ ⇑w⁻¹) s)) • m = 0 :=
  BraidingBimodule.bottom_idem s hs m

/-- A straight diagram whose leftmost strand is black acts as zero on `B_w` at the top, so that
the action there is one of `T^λ`. -/
theorem idem_smul_inB (s : StendhalTriple lam ν) (hs : s.IsViolated)
    (x : LocalWQuotient Q lam w ν) :
    inB Q lam w ν (StendhalAlgebra.mk Q lam (StendhalAlgebra.idemF s) • x) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2 ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen
    (StendhalAlgebra.idemF s) y, ?_, (LocalWQuotient.topAction_mk _ y).symm⟩
  induction y using WStendhalModule.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul y c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨b, t, D⟩ := y
    induction D using Quot.ind with
    | mk D =>
      rw [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply]
      rw [← show WStendhalDiagram.toSpan (k := k) w
          (Finsupp.single (b.relabel lam, D.1, t) 1) =
          WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ from
        (WStendhalDiagram.toSpan_of D.2.1 D.2.2).trans rfl,
        ← LinearMap.comp_apply, WStendhalDiagram.topGen_comp_toSpan, LinearMap.comp_apply]
      classical
      simp only [WStendhalDiagram.rawGen, Finsupp.linearCombination_single, one_smul]
      split_ifs with ht
      · refine Submodule.subset_span ⟨_, _, _, ?_, rfl⟩
        have hv : t.IsViolated := ht ▸ hs
        have hD := D.2.1
        rcases hl : D.1 with _ | ⟨p0, D0⟩
        · rw [hl] at hD
          exact Or.inl ((show b.relabel lam = t from hD) ▸ hv)
        · rw [hl] at hD
          exact Or.inr ⟨p0, by simp [WStendhalDiagram.genPieces, Sum3.in₀], hD.2.1 ▸ hv⟩
      · simp

/-! ### Functionals for one black strand -/

/-- The red strands of a move are neighbours below exactly when they are above. -/
theorem kappa_iff {a b c : StendhalTriple lam ν} {m : Fin (l - 1)} (h1 : a.Step (hi m) b)
    (h2 : b.Step (lo m) c) :
    a.kappa (lo m) = a.kappa (hi m) ↔ c.kappa (lo m) = c.kappa (hi m) := by
  have hne : lo m ≠ hi m := fun e => by simpa [lo, hi] using congrArg Fin.val e
  have e1 : b.kappa (lo m) = a.kappa (lo m) := h1.2.2 _ hne
  have e2 : c.kappa (hi m) = b.kappa (hi m) := h2.2.2 _ hne.symm
  have e3 := h1.2.1
  have e4 := h2.2.1
  rw [e1] at e4
  simp only [Fin.ext_iff, e2]
  omega

/-- The braid relation of transpositions of neighbouring places. -/
theorem braid_perm {m m' : Fin (l - 1)} (h : hi m = lo m') {r : StendhalTriple lam ν} :
    redPerm [redCross m r, redCross m' r, redCross m r] =
      redPerm [redCross m' r, redCross m r, redCross m' r] := by
  have h1 : lo m ≠ hi m := fun e => by simpa [lo, hi] using congrArg Fin.val e
  have h2 : lo m' ≠ hi m' := fun e => by simpa [lo, hi] using congrArg Fin.val e
  have h3 : lo m ≠ hi m' := fun e => by
    have := congrArg Fin.val e
    have := congrArg Fin.val h
    simp [lo, hi] at *
    omega
  simp only [redPerm, Piece.redPerm, redCross, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Sum.elim_inr]
  rw [h] at h1 ⊢
  rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_swap_mul_swap h1 h3,
    Equiv.swap_comm (lo m) (lo m'), Equiv.swap_comm (lo m') (hi m'),
    Equiv.swap_mul_swap_mul_swap h2.symm h3.symm, Equiv.swap_comm]

section OneStrand

variable {i : I}

/-- The two pictures of a move apply the same permutation to the red strands. -/
theorem crossingMove_redPerm {p q : List (Piece lam ν)} (h : CrossingMove p q) :
    redPerm p = redPerm q := by
  rcases h with ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, s, u, t, -, -, rfl, rfl⟩ |
    ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, m', s, h, -, -, rfl, rfl⟩
  · simp [redPerm, Piece.redPerm, redCross]
  · simp [redPerm, Piece.redPerm, redCross]
  · simp [redPerm, Piece.redPerm, redCross]
  · exact braid_perm h

/-- The two pictures of a move through a crossing of red strands have the same ends. -/
theorem crossingMove_isStack {p q : List (Piece lam ν)} (h : CrossingMove p q)
    {a d : StendhalTriple lam ν} (hp : IsStack p a d) : IsStack q a d := by
  rcases h with ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, s, u, t, h1, h2, rfl, rfl⟩ |
    ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, -, e, e', rfl, rfl⟩
  · obtain ⟨-, rfl, -, -, hr, -, rfl⟩ := hp
    exact ⟨(kappa_iff h1 h2).1 hr, rfl, h2, rfl, h1, rfl, rfl⟩
  · obtain ⟨-, rfl, -, -, hr, -, rfl⟩ := hp
    exact ⟨(kappa_iff h1 h2).2 hr, rfl, h1, rfl, h2, rfl, rfl⟩
  · obtain ⟨-, rfl, hr, -, -, -, rfl⟩ := hp
    exact ⟨h1, rfl, (kappa_iff h1 h2).2 hr, rfl, h1, rfl, rfl⟩
  · obtain ⟨-, rfl, -, -, -, -, rfl⟩ := hp
    exact ⟨e', rfl, e, rfl, e', rfl, rfl⟩

/-- No picture is moved to itself. -/
theorem not_crossingMove_self (p : List (Piece lam ν)) : ¬ CrossingMove p p := by
  rintro (⟨m, s, u, t, -, -, h, h'⟩ | ⟨m, s, u, t, -, -, h, h'⟩ | ⟨m, s, u, t, -, -, h, h'⟩ |
    ⟨m, m', s, hm, -, -, h, h'⟩) <;> rw [h] at h'
  · simp [redCross] at h'
  · simp [redCross] at h'
  · simp [redCross, StendhalDiagram.left, StendhalDiagram.right] at h'
  · have : m = m' := by simpa [redCross] using (List.cons.inj h').1
    subst this
    have := congrArg Fin.val hm
    simp [lo, hi] at this

/-- Two red strands that cross twice are not moved apart. -/
theorem not_crossingMove_double (m : Fin (l - 1)) (r : StendhalTriple lam ν) :
    ¬ CrossingMove [redCross m r, redCross m r] ([] : List (Piece lam ν)) := by
  rintro (⟨m, s, u, t, -, -, h, -⟩ | ⟨m, s, u, t, -, -, h, -⟩ | ⟨m, s, u, t, -, -, h, -⟩ |
    ⟨m, m', s, -, -, -, h, -⟩) <;> simpa using congrArg List.length h

/-- A function of stacks of one black strand that agrees on the two sides of the relations gives
a functional on the span that kills the local relations. -/
theorem exists_functional (f : List (Piece lam ({i} : Multiset I)) → k)
    (hslide : ∀ {D D'} {a b : StendhalTriple lam ({i} : Multiset I)}, IsStack D a b →
      Slide D D' → f D = f D')
    (hdouble : ∀ u D m (s t : StendhalTriple lam ({i} : Multiset I)) (a : Fin _)
      (_ : s.Step m t), f (u ++ [Sum.inl (StendhalDiagram.right m s t),
          Sum.inl (StendhalDiagram.left m s t)] ++ D) =
        f (u ++ List.replicate (lam (redPerm u m) i) (Sum.inl (StendhalDiagram.dot a s)) ++ D) ∧
      f (u ++ [Sum.inl (StendhalDiagram.left m s t),
          Sum.inl (StendhalDiagram.right m s t)] ++ D) =
        f (u ++ List.replicate (lam (redPerm u m) i) (Sum.inl (StendhalDiagram.dot a t)) ++ D) ∧
      f (u ++ [Sum.inl (StendhalDiagram.left m s t), Sum.inl (StendhalDiagram.dot a s)] ++ D) =
        f (u ++ [Sum.inl (StendhalDiagram.dot a t), Sum.inl (StendhalDiagram.left m s t)] ++ D) ∧
      f (u ++ [Sum.inl (StendhalDiagram.right m s t), Sum.inl (StendhalDiagram.dot a t)] ++ D) =
        f (u ++ [Sum.inl (StendhalDiagram.dot a s), Sum.inl (StendhalDiagram.right m s t)] ++ D))
    (hmove : ∀ u D p q, CrossingMove p q → f (u ++ p ++ D) = f (u ++ q ++ D)) :
    ∃ χ : WStendhalModule k lam w ({i} : Multiset I) →ₗ[k] k,
      localRelationSpan Q lam w {i} ≤ LinearMap.ker χ ∧
      ∀ a D b, IsStack D a b → IsReducedFor w D →
        χ (toSpan w (Finsupp.single (a, D, b) 1)) = f D := by
  classical
  let χ : WStendhalModule k lam w ({i} : Multiset I) →ₗ[k] k :=
    Finsupp.linearCombination k fun x =>
      Quot.lift (fun D : {D : List (Piece lam ({i} : Multiset I)) //
          IsStack D (x.1.relabel lam) x.2.1 ∧ IsReducedFor w D} => f D.1)
        (fun D D' h => hslide D.2.1 h) x.2.2
  have χ_toSpan : ∀ a D b, χ (toSpan w (Finsupp.single (a, D, b) 1)) =
      if IsStack D a b ∧ IsReducedFor w D then f D else 0 := by
    intro a D b
    by_cases h : IsStack D a b ∧ IsReducedFor w D
    · rw [if_pos h, toSpan_of h.1 h.2]
      exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
    · rw [if_neg h, toSpan_of_not h, map_zero]
  refine ⟨χ, Submodule.span_le.2 ?_, fun a D b h1 h2 => by rw [χ_toSpan, if_pos ⟨h1, h2⟩]⟩
  -- two stacks with the same ends and the same red crossings have the same value
  have same : ∀ (a b c d : StendhalTriple lam ({i} : Multiset I)) (u D p q : List _),
      (∀ e e', IsStack p e e' → IsStack u e' b → e = c ∧ e' = d ∧ IsStack q c d) →
      (∀ e e', IsStack q e e' → IsStack u e' b → e = c ∧ e' = d ∧ IsStack p c d) →
      redPerm p = redPerm q → (p.map Piece.redCount).sum = (q.map Piece.redCount).sum →
      (IsStack (u ++ p ++ D) a b → f (u ++ p ++ D) = f (u ++ q ++ D)) →
      χ (toSpan w (Finsupp.single (a, u ++ p ++ D, b) 1)) =
        χ (toSpan w (Finsupp.single (a, u ++ q ++ D, b) 1)) := by
    intro a b c d u D p q hp hq hr hc hf
    rw [χ_toSpan, χ_toSpan]
    have hiff : IsStack (u ++ p ++ D) a b ↔ IsStack (u ++ q ++ D) a b := by
      constructor <;> intro h <;> obtain ⟨e, h1, h2⟩ := IsStack.split h <;>
        obtain ⟨e', h3, h4⟩ := IsStack.split h1
      · obtain ⟨rfl, rfl, h5⟩ := hp e e' h4 h3
        exact (h3.append h5).append h2
      · obtain ⟨rfl, rfl, h5⟩ := hq e e' h4 h3
        exact (h3.append h5).append h2
    by_cases hv : IsStack (u ++ p ++ D) a b
    · simp only [← hiff, hf hv, IsReducedFor, redPerm_append, List.map_append, List.sum_append,
        hr, hc]
    · rw [if_neg fun h => hv h.1, if_neg fun h => hv (hiff.2 h.1)]
  have ker : ∀ {y z}, χ y = χ z → y - z ∈ LinearMap.ker χ := fun h => by
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  rintro y (⟨u, b, ⟨a, D, c⟩, x, y, hxy, rfl⟩ | ⟨u, D, p, q, a, b, hpq, rfl⟩)
  · -- the local relations for one black strand
    have nocross : ∀ z : Fin (Multiset.card ({i} : Multiset I) - 1), False := fun z => by
      simpa using z.isLt
    rw [LinearMap.sub_apply, map_sub, map_sub]
    refine ker ?_
    have seq_eq : ∀ (r : StendhalTriple (lam ∘ ⇑(redPerm u)) ({i} : Multiset I)) (j),
        r.seq j = i := fun r j => by
      have h := Multiset.mem_map_of_mem r.seq.1 (Finset.mem_univ_val j)
      rw [r.seq.2] at h
      exact Multiset.mem_singleton.1 h
    -- the value of a relation between two single diagrams
    have done : ∀ (p q : List (Piece lam ({i} : Multiset I)))
        (c₀ d : StendhalTriple lam ({i} : Multiset I)),
        IsStack p c₀ d → IsStack q c₀ d → redPerm p = redPerm q →
        (p.map Piece.redCount).sum = (q.map Piece.redCount).sum →
        (IsStack (u ++ p ++ D) a b → f (u ++ p ++ D) = f (u ++ q ++ D)) →
        (rawWord x : Module.End k (Raw lam _ →₀ k)) (Finsupp.single (a, D, c) 1) =
          (if c = c₀ then Finsupp.single (a, p ++ D, d) 1 else 0) →
        (rawWord y : Module.End k (Raw lam _ →₀ k)) (Finsupp.single (a, D, c) 1) =
          (if c = c₀ then Finsupp.single (a, q ++ D, d) 1 else 0) →
        χ (toSpan w (prepend u b ((rawWord x : Module.End k (Raw lam _ →₀ k))
          (Finsupp.single (a, D, c) 1)))) =
        χ (toSpan w (prepend u b ((rawWord y : Module.End k (Raw lam _ →₀ k))
          (Finsupp.single (a, D, c) 1)))) := by
      intro p q c₀ d hp hq hr hc hf hx hy
      rw [hx, hy]
      split_ifs with hcc
      · simp only [prepend, Finsupp.linearCombination_single, one_smul]
        split_ifs with hu
        · rw [← List.append_assoc, ← List.append_assoc]
          exact same a b c₀ d u D p q
            (fun e e' h h' => by
              obtain rfl := h'.bottom_unique hu
              exact ⟨h.bottom_unique hp, rfl, hq⟩)
            (fun e e' h h' => by
              obtain rfl := h'.bottom_unique hu
              exact ⟨h.bottom_unique hq, rfl, hp⟩) hr hc hf
        · rfl
      · rfl
    have dots_stack : ∀ n z (r : StendhalTriple lam ({i} : Multiset I)),
        IsStack (List.replicate n (Sum.inl (StendhalDiagram.dot z r))) r r := by
      intro n z r
      induction n with
      | zero => rfl
      | succ n ih => exact ⟨trivial, rfl, ih⟩
    have dots_perm : ∀ n z (r : StendhalTriple lam ({i} : Multiset I)),
        redPerm (List.replicate n (Sum.inl (StendhalDiagram.dot z r) : Piece lam _)) = 1 ∧
        ((List.replicate n (Sum.inl (StendhalDiagram.dot z r) : Piece lam _)).map
          Piece.redCount).sum = 0 := by
      intro n z r
      simp [redPerm, Piece.redPerm, Piece.redCount]
    rcases hxy with h | h | h | h
    · -- relations of composition
      rcases h with ⟨r, rfl, rfl⟩ | ⟨r, r', hne, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨z, r, rfl, rfl⟩ |
        ⟨z, _⟩ | ⟨m, r, r', hst, rfl, rfl⟩ | ⟨m, r, r', hst, rfl, rfl⟩
      · refine congrArg (fun y => χ (toSpan w (prepend u b y))) ?_
        rw [map_mul, Module.End.mul_apply, StendhalAlgebra.idemF, rawWord_gen]
        split_ifs with hcc
        · rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
        · exact map_zero _
      · refine congrArg (fun y => χ (toSpan w (prepend u b y))) ?_
        simp only [map_mul, map_zero, Module.End.mul_apply, LinearMap.zero_apply,
          StendhalAlgebra.idemF, rawWord_gen]
        split_ifs with hcc
        · rw [rawWord_gen]
          exact if_neg fun e =>
            hne (congrArg (StendhalTriple.relabel (lam := lam) (lam ∘ ⇑(redPerm u))) e :).symm
        · exact map_zero _
      · refine congrArg (fun y => χ (toSpan w (prepend u b y))) ?_
        rw [map_one, Module.End.one_apply, finsum_eq_sum_of_fintype, map_sum,
          LinearMap.sum_apply, Finset.sum_eq_single (c.relabel (lam ∘ ⇑(redPerm u)))]
        · rw [StendhalAlgebra.idemF, rawWord_gen]
          exact (if_pos rfl).trans rfl
        · intro r _ hr
          rw [StendhalAlgebra.idemF, rawWord_gen]
          exact if_neg fun e => hr (congrArg (StendhalTriple.relabel (lam ∘ ⇑(redPerm u))) e :).symm
        · simp
      all_goals try exact (nocross z).elim
      all_goals simp only [StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.upF,
        StendhalAlgebra.downF]
      · exact congrArg (fun f : Module.End k (Raw lam ({i} : Multiset I) →₀ k) =>
          χ (toSpan w (prepend u b (f (Finsupp.single (a, D, c) 1)))))
          (rawWord_sandwich (Sum3.in₁ (z, r)))
      · exact congrArg (fun f : Module.End k (Raw lam ({i} : Multiset I) →₀ k) =>
          χ (toSpan w (prepend u b (f (Finsupp.single (a, D, c) 1)))))
          (rawWord_sandwich (Sum3.in₂ (Sum3.in₁ ⟨(m, r, r'), hst⟩)))
      · exact congrArg (fun f : Module.End k (Raw lam ({i} : Multiset I) →₀ k) =>
          χ (toSpan w (prepend u b (f (Finsupp.single (a, D, c) 1)))))
          (rawWord_sandwich (Sum3.in₂ (Sum3.in₂ ⟨(m, r, r'), hst⟩)))
    · -- isotopy
      have only : ∀ z z' : Fin (Multiset.card ({i} : Multiset I)), z = z' := fun z z' =>
        Fin.ext (by have := z.isLt; have := z'.isLt; simp at *; omega)
      rcases h with ⟨z, z', r, rfl, rfl⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, m, s, t, hst, rfl, rfl⟩ |
        ⟨z, m, s, t, hst, rfl, rfl⟩ | ⟨z, _⟩ | ⟨z, _⟩ |
        ⟨m, m', s, t, t', r, h1, h2, h1', h2', hne, rfl, rfl⟩ |
        ⟨m, m', s, t, t', r, h1, h2, h1', h2', hne, rfl, rfl⟩ |
        ⟨m, m', s, t, t', r, h1, h2, h1', h2', hne, rfl, rfl⟩
      · rw [only z z']
      all_goals try exact (nocross z).elim
      · obtain rfl := only z hst.strand
        refine done [Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam)),
              Sum.inl (StendhalDiagram.dot hst.strand (s.relabel lam))]
            [Sum.inl (StendhalDiagram.dot hst.strand (t.relabel lam)),
              Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam))]
            (s.relabel lam) (t.relabel lam) ⟨hst, rfl, trivial, rfl, rfl⟩
            ⟨trivial, rfl, hst, rfl, rfl⟩ (by simp [redPerm, Piece.redPerm])
            (by simp [Piece.redCount]) (fun _ => (hdouble u D m _ _ _ hst).2.2.1) ?_ ?_
        all_goals
          rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.dotF]
          rw [rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
      · obtain rfl := only z hst.strand
        refine done [Sum.inl (StendhalDiagram.right m (s.relabel lam) (t.relabel lam)),
              Sum.inl (StendhalDiagram.dot hst.strand (t.relabel lam))]
            [Sum.inl (StendhalDiagram.dot hst.strand (s.relabel lam)),
              Sum.inl (StendhalDiagram.right m (s.relabel lam) (t.relabel lam))]
            (t.relabel lam) (s.relabel lam) ⟨hst, rfl, trivial, rfl, rfl⟩
            ⟨trivial, rfl, hst, rfl, rfl⟩ (by simp [redPerm, Piece.redPerm])
            (by simp [Piece.redCount]) (fun _ => (hdouble u D m _ _ _ hst).2.2.2) ?_ ?_
        all_goals
          rw [map_mul, Module.End.mul_apply, StendhalAlgebra.downF, StendhalAlgebra.dotF]
          rw [rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
      -- two crossings of different red strands with the black one
      · refine done [Sum.inl (StendhalDiagram.left m' (t.relabel lam) (r.relabel lam)),
            Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam))]
          [Sum.inl (StendhalDiagram.left m (t'.relabel lam) (r.relabel lam)),
            Sum.inl (StendhalDiagram.left m' (s.relabel lam) (t'.relabel lam))]
          (s.relabel lam) (r.relabel lam) ⟨h2, rfl, h1, rfl, rfl⟩ ⟨h2', rfl, h1', rfl, rfl⟩
          (by simp [redPerm, Piece.redPerm]) (by simp [Piece.redCount])
          (fun hD => hslide hD ⟨u, D, _, _, Or.inl ⟨[_, _], [_, _], Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', _, _, _, _, hne, rfl, rfl⟩))))))), rfl, rfl⟩,
            rfl, rfl⟩) ?_ ?_
        all_goals
          rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.upF, rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
      · refine done [Sum.inl (StendhalDiagram.right m (s.relabel lam) (t.relabel lam)),
            Sum.inl (StendhalDiagram.right m' (t.relabel lam) (r.relabel lam))]
          [Sum.inl (StendhalDiagram.right m' (s.relabel lam) (t'.relabel lam)),
            Sum.inl (StendhalDiagram.right m (t'.relabel lam) (r.relabel lam))]
          (r.relabel lam) (s.relabel lam) ⟨h1, rfl, h2, rfl, rfl⟩ ⟨h1', rfl, h2', rfl, rfl⟩
          (by simp [redPerm, Piece.redPerm]) (by simp [Piece.redCount])
          (fun hD => hslide hD ⟨u, D, _, _, Or.inl ⟨[_, _], [_, _], Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', _, _, _, _, hne, rfl, rfl⟩)))))))),
            rfl, rfl⟩, rfl, rfl⟩) ?_ ?_
        all_goals
          rw [map_mul, Module.End.mul_apply, StendhalAlgebra.downF, StendhalAlgebra.downF, rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
      · refine done [Sum.inl (StendhalDiagram.right m' (r.relabel lam) (t.relabel lam)),
            Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam))]
          [Sum.inl (StendhalDiagram.left m (t'.relabel lam) (r.relabel lam)),
            Sum.inl (StendhalDiagram.right m' (t'.relabel lam) (s.relabel lam))]
          (s.relabel lam) (r.relabel lam) ⟨h2, rfl, h1, rfl, rfl⟩ ⟨h2', rfl, h1', rfl, rfl⟩
          (by simp [redPerm, Piece.redPerm]) (by simp [Piece.redCount])
          (fun hD => hslide hD ⟨u, D, _, _, Or.inl ⟨[_, _], [_, _], Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, m', _, _, _, _, hne, rfl, rfl⟩)))))))),
            rfl, rfl⟩, rfl, rfl⟩) ?_ ?_
        all_goals
          rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.downF, rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
    · rcases h with ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩
      all_goals exact (nocross z).elim
    · rcases h with ⟨m, s, t, hst, rfl, rfl⟩ | ⟨m, s, t, hst, rfl, rfl⟩ | ⟨z, _⟩ | ⟨z, _⟩ |
        ⟨z, _⟩ | ⟨z, _⟩
      · refine done [Sum.inl (StendhalDiagram.right m (s.relabel lam) (t.relabel lam)),
            Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam))]
          (List.replicate (lam (redPerm u m) i)
            (Sum.inl (StendhalDiagram.dot hst.strand (s.relabel lam))))
          (s.relabel lam) (s.relabel lam) ⟨hst, rfl, hst, rfl, rfl⟩ (dots_stack _ _ _) ?_ ?_
          (fun _ => (hdouble u D m _ _ _ hst).1) ?_ ?_
        · exact ((dots_perm _ _ _).1.trans (by simp [redPerm, Piece.redPerm])).symm
        · exact ((dots_perm _ _ _).2.trans (by simp [Piece.redCount])).symm
        · rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.downF,
            rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
        · rw [seq_eq s, map_mul, Module.End.mul_apply, StendhalAlgebra.idemF, rawWord_gen]
          exact (apply_ite _ _ _ _).trans
            (ite_congr rfl (fun _ => rawWord_dot_pow _ _ a D _) fun _ => map_zero _)
      · refine done [Sum.inl (StendhalDiagram.left m (s.relabel lam) (t.relabel lam)),
            Sum.inl (StendhalDiagram.right m (s.relabel lam) (t.relabel lam))]
          (List.replicate (lam (redPerm u m) i)
            (Sum.inl (StendhalDiagram.dot hst.strand (t.relabel lam))))
          (t.relabel lam) (t.relabel lam) ⟨hst, rfl, hst, rfl, rfl⟩ (dots_stack _ _ _) ?_ ?_
          (fun _ => (hdouble u D m _ _ _ hst).2.1) ?_ ?_
        · exact ((dots_perm _ _ _).1.trans (by simp [redPerm, Piece.redPerm])).symm
        · exact ((dots_perm _ _ _).2.trans (by simp [Piece.redCount])).symm
        · rw [map_mul, Module.End.mul_apply, StendhalAlgebra.upF, StendhalAlgebra.downF,
            rawWord_gen]
          refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _)
          rw [rawWord_gen]
          exact (if_pos rfl).trans rfl
        · rw [seq_eq s, map_mul, Module.End.mul_apply, StendhalAlgebra.idemF, rawWord_gen]
          exact (apply_ite _ _ _ _).trans
            (ite_congr rfl (fun _ => rawWord_dot_pow _ _ a D _) fun _ => map_zero _)
      all_goals exact (nocross z).elim
  · -- the moves through a crossing point
    rw [map_sub]
    refine ker ?_
    have h' := hmove u D p q hpq
    rcases hpq with ⟨m, r₁, r₂, r₃, h1, h2, rfl, rfl⟩ | ⟨m, r₁, r₂, r₃, h1, h2, rfl, rfl⟩ |
      ⟨m, r₁, r₂, r₃, h1, h2, rfl, rfl⟩ | ⟨m, m', r, hmm, hr1, hr2, rfl, rfl⟩
    · have hv : r₁.kappa (lo m) = r₁.kappa (hi m) ↔ r₃.kappa (lo m) = r₃.kappa (hi m) :=
        kappa_iff h1 h2
      refine same a b r₁ r₃ u D _ _ (fun e e' h _ => ?_) (fun e e' h _ => ?_)
        (by simp [redPerm, Piece.redPerm, redCross]) (by simp [Piece.redCount, redCross]) fun _ => h'
      · obtain ⟨-, rfl, -, -, hk, -, rfl⟩ := h
        exact ⟨rfl, rfl, hv.1 hk, rfl, h2, rfl, h1, rfl, rfl⟩
      · obtain ⟨hk, rfl, -, -, -, -, rfl⟩ := h
        exact ⟨rfl, rfl, h2, rfl, h1, rfl, hv.2 hk, rfl, rfl⟩
    · have hv : r₁.kappa (lo m) = r₁.kappa (hi m) ↔ r₃.kappa (lo m) = r₃.kappa (hi m) :=
        kappa_iff h1 h2
      refine same a b r₃ r₁ u D _ _ (fun e e' h _ => ?_) (fun e e' h _ => ?_)
        (by simp [redPerm, Piece.redPerm, redCross]) (by simp [Piece.redCount, redCross]) fun _ => h'
      · obtain ⟨-, rfl, -, -, hk, -, rfl⟩ := h
        exact ⟨rfl, rfl, hv.2 hk, rfl, h1, rfl, h2, rfl, rfl⟩
      · obtain ⟨hk, rfl, -, -, -, -, rfl⟩ := h
        exact ⟨rfl, rfl, h1, rfl, h2, rfl, hv.1 hk, rfl, rfl⟩
    · have hv : r₁.kappa (lo m) = r₁.kappa (hi m) ↔ r₃.kappa (lo m) = r₃.kappa (hi m) :=
        kappa_iff h1 h2
      refine same a b r₂ r₂ u D _ _ (fun e e' h _ => ?_) (fun e e' h _ => ?_)
        (by simp [redPerm, Piece.redPerm, redCross]) (by simp [Piece.redCount, redCross]) fun _ => h'
      · obtain ⟨-, rfl, hk, -, -, -, rfl⟩ := h
        exact ⟨rfl, rfl, h1, rfl, hv.2 hk, rfl, h1, rfl, rfl⟩
      · obtain ⟨-, rfl, hk, -, -, -, rfl⟩ := h
        exact ⟨rfl, rfl, h2, rfl, hv.1 hk, rfl, h2, rfl, rfl⟩
    · refine same a b r r u D _ _ (fun e e' h _ => ?_) (fun e e' h _ => ?_)
        (braid_perm hmm) (by simp [Piece.redCount, redCross]) fun _ => h'
      all_goals
        obtain ⟨-, rfl, -, -, -, -, rfl⟩ := h
        exact ⟨rfl, rfl, by first
          | exact ⟨hr1, rfl, hr2, rfl, hr1, rfl, rfl⟩
          | exact ⟨hr2, rfl, hr1, rfl, hr2, rfl, rfl⟩⟩

variable (i) in
/-- The exponent of a stack: one for each dot and `λ^i` for each crossing of the black strand
from the left of a red strand with weight `λ` to its right, read from the bottom. -/
def exponent : Equiv.Perm (Fin l) → List (Piece lam ({i} : Multiset I)) → ℕ
  | _, [] => 0
  | σ, p :: D => Sum.elim (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) fun x => lam (σ x.1) i))) (fun _ => 0) p + exponent (σ * p.redPerm) D

theorem exponent_append (σ : Equiv.Perm (Fin l)) (D D' : List (Piece lam ({i} : Multiset I))) :
    exponent i σ (D ++ D') = exponent i σ D + exponent i (σ * redPerm D) D' := by
  induction D generalizing σ with
  | nil => simp [exponent, redPerm]
  | cons p D ih => simp [exponent, redPerm, ih, add_assoc, mul_assoc]

/-- Two segments with the same exponents and red crossings can replace each other. -/
theorem exponent_congr {u D p q : List (Piece lam ({i} : Multiset I))}
    (h : ∀ σ, exponent i σ p = exponent i σ q) (hp : redPerm p = redPerm q) :
    exponent i 1 (u ++ p ++ D) = exponent i 1 (u ++ q ++ D) := by
  simp only [exponent_append, redPerm_append, h, hp]

theorem exponent_slide {D D' : List (Piece lam ({i} : Multiset I))} (h : Slide D D') :
    exponent i 1 D = exponent i 1 D' := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
    ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
    ⟨m, m', s, hm, h1, h2, rfl, rfl⟩
  · refine exponent_congr (fun σ => ?_) ((redPerm_map_inl _).trans (redPerm_map_inl _).symm)
    rcases he with ⟨a, b, s, -, rfl, rfl⟩ | ⟨a, b, s, -, -, rfl, rfl⟩ |
      ⟨a, b, s, -, -, -, rfl, rfl⟩ | ⟨b, m, s, t, -, rfl, rfl⟩ | ⟨b, m, s, t, -, rfl, rfl⟩ |
      ⟨a, m, s, t, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', u, -, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, -, rfl, rfl⟩ | ⟨m, m', s, t, t', u, -, rfl, rfl⟩
    all_goals simp [exponent, Piece.redPerm, StendhalDiagram.dot, StendhalDiagram.cross,
      StendhalDiagram.left, StendhalDiagram.right, add_comm]
  iterate 4
    · exact exponent_congr (fun σ => by
        simp [exponent, Piece.redPerm, redCross, StendhalDiagram.dot, StendhalDiagram.cross,
          StendhalDiagram.left, StendhalDiagram.right, Equiv.swap_apply_of_ne_of_ne, *])
        (by simp [redPerm, Piece.redPerm, redCross])
  · have e1 : ∀ x y : Fin (l - 1), x ≠ y → hi x ≠ lo y → hi y ≠ lo x →
          Equiv.swap (lo x) (hi x) (lo y) = lo y ∧ Equiv.swap (lo x) (hi x) (hi y) = hi y := by
      intro x y h h' h''
      constructor <;> apply Equiv.swap_apply_of_ne_of_ne
      all_goals simp only [lo, hi, ne_eq, Fin.ext_iff] at h h' h'' ⊢
      all_goals omega
    refine exponent_congr (fun σ => by simp [exponent, Piece.redPerm, redCross]) ?_
    simp only [redPerm, Piece.redPerm, redCross, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sum.elim_inr]
    refine (Equiv.Perm.Disjoint.commute fun z => ?_).eq
    by_cases h : z = lo m ∨ z = hi m
    · rcases h with rfl | rfl
      · exact Or.inr (e1 m' m (Ne.symm hm) h2 h1).1
      · exact Or.inr (e1 m' m (Ne.symm hm) h2 h1).2
    · rw [not_or] at h
      exact Or.inl (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

/-- A power of `x` given by the exponent is a functional that kills the local relations. -/
theorem exists_pow_exponent (x : k) :
    ∃ χ : WStendhalModule k lam w ({i} : Multiset I) →ₗ[k] k,
      localRelationSpan Q lam w {i} ≤ LinearMap.ker χ ∧
      ∀ a D b, IsStack D a b → IsReducedFor w D →
        χ (toSpan w (Finsupp.single (a, D, b) 1)) = x ^ exponent i 1 D := by
  refine exists_functional (fun D => x ^ exponent i 1 D)
    (fun _ h => congrArg (x ^ ·) (exponent_slide h)) ?_ ?_
  · intro u D m s t a hst
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
    all_goals
      simp only [exponent_append, redPerm_append]
      have d : ∀ n r (σ : Equiv.Perm (Fin l)),
          exponent i σ (List.replicate n (Sum.inl (StendhalDiagram.dot a r))) = n ∧
          redPerm (List.replicate n
            (Sum.inl (StendhalDiagram.dot a r) : Piece lam ({i} : Multiset I))) = 1 := by
        intro n r σ
        refine ⟨?_, by simp [redPerm, Piece.redPerm]⟩
        induction n generalizing σ with
        | zero => rfl
        | succ n ih =>
          rw [List.replicate_succ]
          show 1 + exponent i (σ * 1) _ = n + 1
          rw [mul_one, ih, add_comm]
      simp [exponent, redPerm, Piece.redPerm, StendhalDiagram.dot, StendhalDiagram.left,
        StendhalDiagram.right]
      try first
        | exact (d _ _ _).1.symm
        | omega
  · intro u D p q h
    refine congrArg (x ^ ·) (exponent_congr (fun σ => ?_) ?_)
    · rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
        ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, -, -, -, rfl, rfl⟩
      all_goals simp [exponent, Piece.redPerm, redCross, StendhalDiagram.left,
        StendhalDiagram.right, add_comm]
    · rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
        ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, hmm, -, -, rfl, rfl⟩
      all_goals first
        | exact braid_perm hmm
        | simp [redPerm, Piece.redPerm, redCross]

/-- `B̃_w` is not zero: the crossing of two red strands with a black strand on their right is
not zero, and it differs from the crossing with a dot. -/
theorem cls_redCross_ne [Nontrivial k] (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin 2 → I → ℕ) (i : I) :
    cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i)] (last lam i) ≠
      cls Q lam (Equiv.swap 0 1) (last lam i) [Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩
        (last lam i)), redCross (0 : Fin 1) (last lam i)] (last lam i) ∧
    cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i)] (last lam i) ≠
      0 := by
  obtain ⟨χ, hker, hval⟩ := exists_pow_exponent (k := k) (Q := Q) (lam := lam)
    (w := Equiv.swap 0 1) (i := i) 0
  have hr : ∀ D : List (Piece lam ({i} : Multiset I)), D = [redCross (0 : Fin 1) (last lam i)] ∨
      D = [Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (last lam i)),
        redCross (0 : Fin 1) (last lam i)] → IsReducedFor (Equiv.swap 0 1) D := by
    rintro D (rfl | rfl) <;> exact ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩
  have v1 := hval (last lam i) [redCross (0 : Fin 1) (last lam i)] (last lam i) ⟨rfl, rfl, rfl⟩
    (hr _ (Or.inl rfl))
  have v2 := hval (last lam i) [Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (last lam i)),
    redCross (0 : Fin 1) (last lam i)] (last lam i) ⟨trivial, rfl, rfl, rfl, rfl⟩
    (hr _ (Or.inr rfl))
  constructor <;> intro h
  · have := LinearMap.mem_ker.1 (hker ((Submodule.Quotient.eq _).1 h))
    rw [map_sub, v1, v2] at this
    simp [exponent, redCross, StendhalDiagram.dot] at this
  · have := LinearMap.mem_ker.1 (hker ((Submodule.Quotient.mk_eq_zero _).1 h))
    rw [v1] at this
    simp [exponent, redCross] at this

open scoped TensorProduct in
/-- A dot of `T̃` does not act as the identity at the top of the crossing of two red strands. -/
theorem dot_top_smul_redCross_ne [Nontrivial k] (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin 2 → I → ℕ) (i : I) :
    (StendhalAlgebra.mk Q lam (StendhalAlgebra.dotF ⟨0, by simp⟩ (last lam i)) ⊗ₜ[k]
        MulOpposite.op
          (1 : StendhalAlgebra Q (lam ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2))⁻¹) {i})) •
        cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i)]
          (last lam i) ≠
      cls Q lam (Equiv.swap 0 1) (last lam i) [redCross (0 : Fin 1) (last lam i)]
        (last lam i) := fun h =>
  (cls_redCross_ne Q lam i).1
    (h.symm.trans (gen_top_smul_cls (Sum3.in₁ (⟨0, by simp⟩, last lam i)) (last lam i)
      [redCross (0 : Fin 1) (last lam i)]))

/-- With one black strand and two red strands the black strand is leftmost exactly when it is on
the left of the first red strand. -/
theorem isViolated_iff {lam : Fin 2 → I → ℕ} (r : StendhalTriple lam ({i} : Multiset I)) :
    r.IsViolated ↔ 1 ≤ (r.kappa 0 : ℕ) := by
  constructor
  · rintro ⟨a, ha⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  · intro h
    refine ⟨⟨0, by simp⟩, fun m => ?_⟩
    exact lt_of_lt_of_le h (r.kappa.monotone (Fin.zero_le m))

/-- The value of the test functional on `B_w`: one on the stacks without dots and without
crossings to the right over weights, whose top is not violated. -/
noncomputable def topValue₀ {lam : Fin 2 → I → ℕ} (k : Type v) [CommRing k] :
    List (Piece lam ({i} : Multiset I)) → k :=
  open Classical in fun D =>
    if ∀ p, D.head? = some p → ¬ p.top.IsViolated then 0 ^ exponent i 1 D else 0

/-- `B̃_w` does not kill violated diagrams: the crossing of two red strands with a black strand
on their left is violated and is not zero in it, although it is zero in `B_w` by `mk_violated`. -/
theorem cls_violated_ne [Nontrivial k] (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin 2 → I → ℕ) (i : I) :
    ∃ r : StendhalTriple lam ({i} : Multiset I), r.IsViolated ∧
      (show LocalWQuotient.bimodule Q lam (Equiv.swap 0 1) {i} from
        cls Q lam (Equiv.swap 0 1) r [redCross (0 : Fin 1) r] r) ≠ 0 := by
  let r : StendhalTriple lam ({i} : Multiset I) :=
    ⟨⟨fun _ => i, rfl⟩, ⟨fun _ => ⟨1, by simp⟩, fun _ _ _ => le_rfl⟩⟩
  refine ⟨r, (isViolated_iff r).2 le_rfl, fun h => ?_⟩
  obtain ⟨χ, hker, hval⟩ := exists_pow_exponent (k := k) (Q := Q) (lam := lam)
    (w := Equiv.swap 0 1) (i := i) 1
  have := LinearMap.mem_ker.1 (hker ((Submodule.Quotient.mk_eq_zero _).1 h))
  rw [hval r [redCross (0 : Fin 1) r] r ⟨rfl, rfl, rfl⟩
    ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩, one_pow] at this
  exact one_ne_zero this

/-- `B_w` is not zero: with positive weights the crossing of two red strands with a black strand
on their right is not zero in it. -/
theorem mk_redCross_ne [Nontrivial k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 2 → I → ℕ)
    (i : I) (hlam : ∀ m, 0 < lam m i) :
    inB Q lam (Equiv.swap 0 1) ({i} : Multiset I) (cls Q lam (Equiv.swap 0 1)
      (last lam i) [redCross (0 : Fin 1) (last lam i)] (last lam i)) ≠ 0 := by
  classical
  -- the top of a stack is unchanged when its segments are replaced
  have head_congr : ∀ (u D p q : List (Piece lam ({i} : Multiset I))) (pp qq : Piece lam _),
      p.head? = some pp → q.head? = some qq → pp.top = qq.top →
      ((∀ x, (u ++ p ++ D).head? = some x → ¬ x.top.IsViolated) ↔
        ∀ x, (u ++ q ++ D).head? = some x → ¬ x.top.IsViolated) := by
    intro u D p q pp qq hp hq h
    cases u with
    | nil =>
      cases p with
      | nil => simp at hp
      | cons p0 p1 =>
        cases q with
        | nil => simp at hq
        | cons q0 q1 =>
          simp only [List.head?_cons, Option.some.injEq] at hp hq
          subst hp hq
          simp [h]
    | cons u0 u1 => simp
  refine Exists.elim (exists_functional (k := k) (Q := Q) (lam := lam)
    (w := Equiv.swap 0 1) (i := i) (topValue₀ k) ?_ ?_ ?_) ?_
  · intro D D' a b hD h
    obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
    obtain ⟨e', h1, h2⟩ := IsStack.split hD
    obtain ⟨e'', h3, h4⟩ := IsStack.split h1
    have he' := exponent_slide (i := i) ⟨u, v, p, q, he, rfl, rfl⟩
    have : ∃ pp qq : Piece lam ({i} : Multiset I),
        p.head? = some pp ∧ q.head? = some qq ∧ pp.top = qq.top := by
      have hv : ∀ x ∈ p, x.IsValid := fun x hx => h4.isValid hx
      rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, c, s, rfl, rfl⟩ |
        ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ |
        ⟨m, m', s, -, -, -, rfl, rfl⟩
      rotate_left
      all_goals try exact ⟨_, _, rfl, rfl, rfl⟩
      rcases he with ⟨x, y, s, -, rfl, rfl⟩ | ⟨x, y, s, -, -, rfl, rfl⟩ |
        ⟨x, y, s, -, -, -, rfl, rfl⟩ | ⟨y, m, s, t, -, rfl, rfl⟩ | ⟨y, m, s, t, -, rfl, rfl⟩ |
        ⟨x, m, s, t, rfl, rfl⟩ | ⟨x, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', r, -, rfl, rfl⟩ |
        ⟨m, m', s, t, t', r, -, rfl, rfl⟩ | ⟨m, m', s, t, t', r, -, rfl, rfl⟩
      all_goals try exact ⟨_, _, rfl, rfl, rfl⟩
      all_goals exact absurd x.isLt (by simp)
    obtain ⟨pp, qq, hp, hq, ht⟩ := this
    simp only [topValue₀, he', head_congr u v p q pp qq hp hq ht]
  · intro u D m s t a hst
    have hrep : ∀ (n : ℕ) (r : StendhalTriple lam ({i} : Multiset I)), 0 < n →
        (List.replicate n (Sum.inl (StendhalDiagram.dot a r) : Piece lam _)).head? =
          some (Sum.inl (StendhalDiagram.dot a r)) := by
      intro n r hn
      cases n with
      | zero => omega
      | succ n => rfl
    have hs : s.seq = t.seq := hst.1.symm
    have hx : ∀ p q : List (Piece lam ({i} : Multiset I)), (∀ σ, exponent i σ p = exponent i σ q) →
        redPerm p = redPerm q → exponent i 1 (u ++ p ++ D) = exponent i 1 (u ++ q ++ D) :=
      fun p q h h' => exponent_congr h h'
    have hdots : ∀ n r (σ : Equiv.Perm (Fin 2)),
        exponent i σ (List.replicate n (Sum.inl (StendhalDiagram.dot a r))) = n ∧
        redPerm (List.replicate n
          (Sum.inl (StendhalDiagram.dot a r) : Piece lam ({i} : Multiset I))) = 1 := by
      intro n r σ
      refine ⟨?_, by simp [redPerm, Piece.redPerm]⟩
      induction n generalizing σ with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        show 1 + exponent i (σ * 1) _ = n + 1
        rw [mul_one, ih, add_comm]
    have hp := hlam (redPerm u m)
    have congr_value : ∀ (p q : List (Piece lam ({i} : Multiset I))) (pp qq : Piece lam _),
        p.head? = some pp → q.head? = some qq → pp.top = qq.top →
        (∀ σ, σ = redPerm u → exponent i σ p = exponent i σ q) → redPerm p = redPerm q →
        topValue₀ k (u ++ p ++ D) = topValue₀ k (u ++ q ++ D) := by
      intro p q pp qq hp hq ht he hr
      have e : exponent i 1 (u ++ p ++ D) = exponent i 1 (u ++ q ++ D) := by
        simp only [exponent_append, redPerm_append, one_mul, he _ rfl, hr]
      simp only [topValue₀, e, head_congr u D p q pp qq hp hq ht]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine congr_value _ _ _ _ rfl (hrep _ s hp) rfl (fun σ e => ?_) ?_
      · rw [(hdots _ s σ).1, e]
        simp [exponent, Piece.redPerm, StendhalDiagram.left, StendhalDiagram.right]
      · rw [(hdots _ s 1).2]
        simp [redPerm, Piece.redPerm]
    · refine congr_value _ _ _ _ rfl (hrep _ t hp) rfl (fun σ e => ?_) ?_
      · rw [(hdots _ t σ).1, e]
        simp [exponent, Piece.redPerm, StendhalDiagram.left, StendhalDiagram.right]
      · rw [(hdots _ t 1).2]
        simp [redPerm, Piece.redPerm]
    · exact congr_value _ _ _ _ rfl rfl rfl (fun σ _ => by
        simp [exponent, Piece.redPerm, StendhalDiagram.dot, StendhalDiagram.left])
        (by simp [redPerm, Piece.redPerm])
    · exact congr_value _ _ _ _ rfl rfl rfl (fun σ _ => by
        simp [exponent, Piece.redPerm, StendhalDiagram.dot, StendhalDiagram.right, add_comm])
        (by simp [redPerm, Piece.redPerm])
  · intro u D p q h
    have hh : ∃ pp qq : Piece lam ({i} : Multiset I),
        p.head? = some pp ∧ q.head? = some qq ∧ pp.top = qq.top := by
      rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
        ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, -, -, -, rfl, rfl⟩
      all_goals exact ⟨_, _, rfl, rfl, rfl⟩
    obtain ⟨pp, qq, hp, hq, ht⟩ := hh
    have e : exponent i 1 (u ++ p ++ D) = exponent i 1 (u ++ q ++ D) := by
      refine exponent_congr (fun σ => ?_) ?_
      · rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
          ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, -, -, -, rfl, rfl⟩
        all_goals simp [exponent, Piece.redPerm, redCross, StendhalDiagram.left,
          StendhalDiagram.right, add_comm]
      · rcases h with ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, r, r', r'', -, -, rfl, rfl⟩ |
          ⟨m, r, r', r'', -, -, rfl, rfl⟩ | ⟨m, m', r, hmm, -, -, rfl, rfl⟩
        all_goals first
          | exact braid_perm hmm
          | simp [redPerm, Piece.redPerm, redCross]
    simp only [topValue₀, e, head_congr u D p q pp qq hp hq ht]
  · intro χ ⟨hker, hval⟩ h
    have hmem : ∀ y ∈ violatedSubmodule k lam (Equiv.swap 0 1) ({i} : Multiset I),
        χ y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, b, D, hD, rfl⟩ := hy
        by_cases hs : IsStack D a b ∧ IsReducedFor (Equiv.swap 0 1) D
        swap
        · rw [toSpan_of_not hs, map_zero]
        rw [hval _ _ _ hs.1 hs.2]
        have hne : D ≠ [] := fun e => by
          have := hs.2.2
          rw [e] at this
          exact absurd (show 0 = inversions (Equiv.swap (0 : Fin 2) 1) from this) (by decide)
        -- below a violated height of a diagram without violated top some exponent is positive
        have key : ∀ (D : List (Piece lam ({i} : Multiset I))) (a b) (σ : Equiv.Perm (Fin 2)),
            IsStack D a b → IsViolatedStack a D → ¬ b.IsViolated → exponent i σ D ≠ 0 := by
          intro D
          induction D with
          | nil =>
            intro a b σ hab hv hb
            rcases hv with hv | ⟨p, hp, -⟩
            · exact absurd ((show a = b from hab) ▸ hv) hb
            · simp at hp
          | cons p D ih =>
            intro a b σ hab hv hb
            obtain ⟨hp, htop, hD⟩ := hab
            by_cases hbot : p.bottom.IsViolated
            · rw [isViolated_iff] at hbot hb
              rcases p with (⟨x, r⟩ | ⟨x, r⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
              all_goals simp only [Piece.bottom, Piece.top, Sum.elim_inl, Sum.elim_inr,
                StendhalDiagram.Piece.bottom, StendhalDiagram.Piece.top] at hbot htop
              all_goals subst htop
              · exact (hb hbot).elim
              · exact (hb hbot).elim
              · have hst : r.Step m r' := hp
                exfalso
                apply hb
                rcases eq_or_ne (0 : Fin 2) m with e | e
                · have := hst.2.1
                  rw [← e] at this
                  omega
                · rw [hst.2.2 0 e]
                  exact hbot
              · have hpos := hlam (σ m)
                simp [exponent]
                omega
              · exact (hb hbot).elim
            · have hv' : IsViolatedStack a D := by
                rcases hv with hv | ⟨x, hx, hxv⟩
                · exact Or.inl hv
                · rcases List.mem_cons.1 hx with rfl | hx
                  · exact absurd (htop ▸ hxv) hb
                  · exact Or.inr ⟨x, hx, hxv⟩
              have := ih a p.bottom (σ * p.redPerm) hD hv' hbot
              simp only [exponent]
              omega
        unfold topValue₀
        split_ifs with ht
        · refine zero_pow (key D a b 1 hs.1 hD ?_)
          rcases D with _ | ⟨p, D'⟩
          · exact absurd rfl hne
          · exact hs.1.2.1 ▸ ht p rfl
        · rfl
      | zero => exact map_zero χ
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    obtain ⟨y, hy, hy'⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have e := LinearMap.mem_ker.1 (hker ((Submodule.Quotient.eq _).1 hy'))
    rw [map_sub, hmem y hy, hval (last lam i) [redCross (0 : Fin 1) (last lam i)] (last lam i)
      ⟨rfl, rfl, rfl⟩ ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩] at e
    have hnv : ¬ (last lam i).IsViolated := fun hv => by
      rw [isViolated_iff] at hv
      exact absurd hv (by simp [last])
    simp [topValue₀, exponent, redCross, Piece.top, hnv] at e

end OneStrand

end KLR.BraidingBimoduleSanity
