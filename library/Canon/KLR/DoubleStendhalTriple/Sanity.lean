import Canon.KLR.DoubleStendhalTriple
import Canon.Lemmas.RootSystem.SlTwoMatrixDatum
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Tests for double Stendhal triples

The notion `KLR.DoubleStendhalTriple` is evaluated through the lists of the black strands and
of the red strands of a triple and the values of `κ`, which with the weight on the left
determine it.

The triples are the triples along the lines of diagrams: a label of the leftmost region and
a list of ends of strands give a triple, each triple once; the triples of the diagram `a'`
of the source are computed.

For `SL₂`, where the simple root is `2`, triples are evaluated.
-/

namespace KLR.DoubleStendhalTripleSanity

open DoubleStendhalDiagram
open Matrix.RootDatum

universe u v w

/-! ### Double Stendhal triples -/

section Triples

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-- The numbers of black strands on the left of the red strands of a triple, from the left. -/
def kappas (h : DoubleStendhalTriple D) : List ℕ :=
  List.ofFn fun j => (h.kappa j : ℕ)

/-- Value: a triple has one value of `κ` for each red strand. -/
theorem length_kappas (h : DoubleStendhalTriple D) : (kappas h).length = h.red.length :=
  List.length_ofFn

/-- Property (a triple is given by its data): two double Stendhal triples with the same black
strands, the same red strands, the same values of `κ` and the same weight on the left are
equal. In particular the weight on the right is determined by the rest. -/
theorem ext_of_kappas {a b : DoubleStendhalTriple D} (hb : a.black = b.black)
    (hr : a.red = b.red) (hk : kappas a = kappas b) (hL : a.left = b.left) : a = b := by
  obtain ⟨black, red, kappa, L, R, h⟩ := a
  obtain ⟨black', red', kappa', L', R', h'⟩ := b
  unfold kappas at hk
  dsimp only at hb hr hk hL
  subst hb hr hL
  have e3 : kappa = kappa' :=
    OrderHom.ext _ _ (funext fun j => Fin.ext (congrFun (List.ofFn_injective hk) j))
  subst e3
  have e4 : R = R' := h.symm.trans h'
  subst e4
  rfl

/-- Property (`κ` is weakly increasing, with values among `0, …, n`): the numbers of black
strands on the left of the red strands increase weakly from the left, and none is more than the
number of black strands. -/
theorem kappas_pairwise_le (h : DoubleStendhalTriple D) :
    (kappas h).Pairwise (· ≤ ·) ∧ ∀ x ∈ kappas h, x ≤ h.black.length := by
  constructor
  · rw [kappas, List.pairwise_ofFn]
    exact fun i j hij => Fin.le_def.1 (h.kappa.monotone hij.le)
  · intro x hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact Nat.lt_succ_iff.1 (h.kappa j).isLt

/-- Property (the weight on the right, and the rule of the diagrams): the weight on the right of a
triple is the weight on its left plus the weights of the red strands plus the changes
`Letter.weight` of the labels of the regions of a double Stendhal diagram across the ends of its
black strands: the simple root for a strand that points upward, minus the simple root for one
that points downward. -/
theorem right_eq (h : DoubleStendhalTriple D) :
    h.right = h.left + (h.red.map fun μ : D.dominantWeights => (μ : X)).sum +
      (h.black.map fun x => Letter.weight D (black D x.1 x.2)).sum :=
  h.left_add_eq.symm

/-- Property (the triples of Stendhal diagrams): when all the black strands of a triple point
downward, as along the edges of a Stendhal diagram, the weight on the right is the weight on the
left plus the weights of the red strands minus the simple roots of the black strands. -/
theorem right_eq_of_forall_downward (h : DoubleStendhalTriple D)
    (hd : ∀ x ∈ h.black, x.2 = false) :
    h.right = h.left + (h.red.map fun μ : D.dominantWeights => (μ : X)).sum -
      (h.black.map fun x => D.simpleRoot x.1).sum := by
  have key : ∀ l : List (I × Bool), (∀ x ∈ l, x.2 = false) →
      (l.map fun x => if x.2 then D.simpleRoot x.1 else -D.simpleRoot x.1).sum =
        -(l.map fun x => D.simpleRoot x.1).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih fun y hy => hl y (List.mem_cons_of_mem _ hy), hl x List.mem_cons_self, neg_add]
      rfl
  rw [← h.left_add_eq, key h.black hd, sub_eq_add_neg]

/-- Helper (the map `κ` of a composite): its values are those of `κ₁` followed by those of `κ₂`
raised by the number `n₁` of black strands of `h₁`. -/
theorem kappas_kappa (h₂ h₁ : DoubleStendhalTriple D) :
    (List.ofFn fun j => (DoubleStendhalTriple.horizontalComp.kappa h₂ h₁ j : ℕ)) =
      kappas h₁ ++ (kappas h₂).map (· + h₁.black.length) := by
  apply List.ext_getElem
  · simp [kappas]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_append]
    change ((if h : i < h₁.red.length then _ else _ : Fin _) : ℕ) = _
    by_cases h : i < h₁.red.length
    · rw [dif_pos h, dif_pos (by rwa [length_kappas])]
      simp [kappas]
    · rw [dif_neg h, dif_neg (by rwa [length_kappas])]
      simp [kappas]

/-- The triple without strands between two regions of weight `μ`. -/
def emptyTriple (D : C.RootDatum X Y) (μ : X) : DoubleStendhalTriple D where
  black := []
  red := []
  kappa := ⟨fun j => j.elim0, fun a => a.elim0⟩
  left := μ
  right := μ
  left_add_eq := by simp

end Triples

/-! ### Triples of `SL₂` -/

section SlTwoTriples

/-- Over the root datum of `SL₂`, with the weights `ℤ` and the simple root `2`: a black strand
that points upward and, on its right, a red strand of weight `1`, between the weights `0` and
`3`. -/
def upRed : DoubleStendhalTriple slTwo where
  black := [(0, true)]
  red := [slTwoWeight 1]
  kappa := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
  left := 0
  right := 3
  left_add_eq := rfl

/-- Over the root datum of `SL₂`: a red strand of weight `2` and, on its right, a black strand
that points downward, between the weights `3` and `3`. -/
def redDown : DoubleStendhalTriple slTwo where
  black := [(0, false)]
  red := [slTwoWeight 2]
  kappa := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  left := 3
  right := 3
  left_add_eq := rfl

/-- Value (the maps `κ` of the two triples): the red strand of `upRed` has one black strand on its
left, and the red strand of `redDown` has none. -/
theorem kappas_upRed_redDown : kappas upRed = [1] ∧ kappas redDown = [0] :=
  ⟨rfl, rfl⟩

/-- Value (the weight on the right, `SL₂`): for `SL₂` the weight on the right of a triple is the
weight on its left plus the weights of the red strands plus twice the number of black strands
that point upward minus twice the number of those that point downward: a black strand that
points upward adds the simple root `2`, one that points downward takes it away. -/
theorem right_eq_slTwo (h : DoubleStendhalTriple slTwo) :
    h.right = h.left + (h.red.map fun μ : slTwo.dominantWeights => (μ : ℤ)).sum +
      2 * ((h.black.map fun x => if x.2 then (1 : ℤ) else -1).sum) := by
  rw [← h.left_add_eq, ← List.sum_map_mul_left]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun x _ => ?_))
  rcases x with ⟨i, _ | _⟩ <;> rfl

/-- Example (a black strand that points upward): a triple with one black strand that points
upward and no red strand, between the weights `0` and `2`. -/
theorem exists_up :
    ∃ h : DoubleStendhalTriple slTwo,
      h.black = [(0, true)] ∧ h.red = [] ∧ h.left = 0 ∧ h.right = 2 :=
  ⟨⟨[(0, true)], [], ⟨fun j => j.elim0, fun a => a.elim0⟩, 0, 2, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Example (a black strand that points downward): a triple with one black strand that points
downward and no red strand, between the weights `2` and `0`. -/
theorem exists_down :
    ∃ h : DoubleStendhalTriple slTwo,
      h.black = [(0, false)] ∧ h.red = [] ∧ h.left = 2 ∧ h.right = 0 :=
  ⟨⟨[(0, false)], [], ⟨fun j => j.elim0, fun a => a.elim0⟩, 2, 0, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Example (a red strand alone): a triple with no black strand and one red strand of weight `1`,
between the weights `0` and `1`. -/
theorem exists_red :
    ∃ h : DoubleStendhalTriple slTwo,
      h.black = [] ∧ h.red = [slTwoWeight 1] ∧ h.left = 0 ∧ h.right = 1 :=
  ⟨⟨[], [slTwoWeight 1], ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, 0, 1, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Example (the place of a red strand): a red strand of weight `1` may stand on the right of a
black strand, and it may stand on its left; these are two different triples with the same
strands and the same weights of the regions on the far left and on the far right. -/
theorem exists_red_right_left :
    (∃ h : DoubleStendhalTriple slTwo,
      h.black = [(0, true)] ∧ h.red = [slTwoWeight 1] ∧ kappas h = [1] ∧ h.left = 0 ∧
        h.right = 3) ∧
    ∃ h : DoubleStendhalTriple slTwo,
      h.black = [(0, true)] ∧ h.red = [slTwoWeight 1] ∧ kappas h = [0] ∧ h.left = 0 ∧
        h.right = 3 :=
  ⟨⟨upRed, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨⟨[(0, true)], [slTwoWeight 1], ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, 0, 3, rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Non-example (a black strand changes the weight): no triple of `SL₂` with one black strand and
no red strand has the same weight on the left and on the right. -/
theorem not_exists_one_black_left_eq_right :
    ¬ ∃ h : DoubleStendhalTriple slTwo,
      h.black.length = 1 ∧ h.red = [] ∧ h.left = h.right := by
  rintro ⟨h, hb, hr, hLR⟩
  have key := right_eq_slTwo h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hb
  rw [hr, hx, ← hLR, List.map_singleton, List.sum_singleton, List.map_nil, List.sum_nil,
    add_zero] at key
  rcases x with ⟨i, _ | _⟩ <;> simp at key

/-- Non-example (red strands carry dominant weights): no triple of `SL₂` has a red strand of
weight `-1`. -/
theorem red_ne_neg_one (h : DoubleStendhalTriple slTwo) : ∀ μ ∈ h.red, (μ : ℤ) ≠ -1 := by
  intro μ _ h1
  have h0 := (mem_dominantWeights_slTwo _).1 μ.2
  omega

end SlTwoTriples

/-! ### The compositions of diagrams -/

section Diagrams

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-! ### The triples along the edges of a diagram -/

/-- The numbers of black ends on the left of the red ends of a list of ends, from the left. -/
def redPlaces : List (Letter D) → List ℕ
  | [] => []
  | Sum.inl _ :: s => (redPlaces s).map (· + 1)
  | Sum.inr _ :: s => 0 :: redPlaces s

/-- A list of ends has one place for each red end. -/
theorem length_redPlaces (s : List (Letter D)) :
    (redPlaces s).length = (s.filterMap Sum.getRight?).length := by
  induction s with
  | nil => rfl
  | cons x s ih => rcases x with x | x <;> simp [redPlaces, ih, List.filterMap_cons]

/-- A red end has at most all the black ends on its left. -/
theorem redPlaces_le (s : List (Letter D)) :
    ∀ k ∈ redPlaces s, k ≤ (s.filterMap Sum.getLeft?).length := by
  induction s with
  | nil => simp [redPlaces]
  | cons x s ih =>
    rcases x with x | x
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
      simpa [List.filterMap_cons] using ih a ha
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Nat.zero_le _
      · simpa [List.filterMap_cons] using ih k hk

/-- The numbers of black ends on the left of the red ends increase weakly. -/
theorem redPlaces_pairwise (s : List (Letter D)) : (redPlaces s).Pairwise (· ≤ ·) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons x s ih =>
    rcases x with x | x
    · exact List.pairwise_map.2 (ih.imp fun h => Nat.succ_le_succ h)
    · exact List.Pairwise.cons (fun _ _ => Nat.zero_le _) ih

/-- In two lists of ends side by side, the red ends of the second list have all the
black ends of the first list on their left. -/
theorem redPlaces_append (s t : List (Letter D)) :
    redPlaces (s ++ t) =
      redPlaces s ++ (redPlaces t).map (· + (s.filterMap Sum.getLeft?).length) := by
  induction s with
  | nil => simp [redPlaces]
  | cons x s ih =>
    rcases x with x | x <;>
      simp [redPlaces, ih, Function.comp_def, Nat.add_assoc, List.filterMap_cons]

/-- The weights of a list of ends add up to the weights of its red ends plus the signed
simple roots of its black ends. -/
theorem sum_weight_eq (s : List (Letter D)) :
    (s.map (Letter.weight D)).sum =
      ((s.filterMap Sum.getRight?).map fun μ : D.dominantWeights => (μ : X)).sum +
        ((s.filterMap Sum.getLeft?).map fun x =>
          if x.2 then D.simpleRoot x.1 else -D.simpleRoot x.1).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rcases x with x | x
    · simp only [List.map_cons, List.sum_cons, ih, Letter.weight, List.filterMap_cons,
        Sum.getRight?_inl, Sum.getLeft?_inl]
      abel
    · simp only [List.map_cons, List.sum_cons, ih, Letter.weight, List.filterMap_cons,
        Sum.getRight?_inr, Sum.getLeft?_inr]
      abel

/-- The double Stendhal triple along a horizontal line of a diagram with the ends `s` whose
leftmost region has the label `L`: the black ends and the red ends of `s`, the number of black
ends on the left of each red end, the label `L` and the label of the rightmost region. -/
def boundary (L : X) (s : List (Letter D)) : DoubleStendhalTriple D where
  black := s.filterMap Sum.getLeft?
  red := s.filterMap Sum.getRight?
  kappa :=
    ⟨fun j => ⟨(redPlaces s)[(j : ℕ)]'(by rw [length_redPlaces]; exact j.isLt),
      Nat.lt_succ_of_le (redPlaces_le s _ (List.getElem_mem _))⟩, fun a b hab => by
        rcases hab.lt_or_eq with h | h
        · exact List.pairwise_iff_getElem.1 (redPlaces_pairwise s) _ _ _ _ h
        · subst h
          exact le_rfl⟩
  left := L
  right := L + (s.map (Letter.weight D)).sum
  left_add_eq := by rw [sum_weight_eq, add_assoc]

/-- Value: the map `κ` of the triple along a line counts the black ends on the left of each red
end. -/
theorem kappas_boundary (L : X) (s : List (Letter D)) : kappas (boundary L s) = redPlaces s :=
  List.ext_getElem (by simp [kappas, boundary, length_redPlaces])
    fun i h1 h2 => by
      simp only [kappas, List.getElem_ofFn]
      rfl

/-- The ends along the top of a stack have the total weight of the ends along its
bottom, so the rightmost region has one label. -/
theorem sum_weight_of_isStack {w : List (Piece D)} {s t : List (Letter D)}
    (h : IsStack w s t) : (t.map (Letter.weight D)).sum = (s.map (Letter.weight D)).sum := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
  | cons p w ih =>
    obtain ⟨-, rfl, h'⟩ := h
    rw [← ih h']
    simp only [Piece.top, Piece.bottom, List.map_append, List.sum_append, sum_weight_top]

/-- The triple along a line gives back the label of the leftmost region and the ends. -/
theorem eq_of_boundary_eq {L L' : X} {s s' : List (Letter D)}
    (h : boundary L s = boundary L' s') : L = L' ∧ s = s' := by
  have hL : L = L' := congrArg DoubleStendhalTriple.left h
  have hb : s.filterMap Sum.getLeft? = s'.filterMap Sum.getLeft? :=
    congrArg DoubleStendhalTriple.black h
  have hr : s.filterMap Sum.getRight? = s'.filterMap Sum.getRight? :=
    congrArg DoubleStendhalTriple.red h
  have hk : redPlaces s = redPlaces s' := by
    rw [← kappas_boundary L s, ← kappas_boundary L' s', h]
  refine ⟨hL, ?_⟩
  clear h hL
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => rfl
    | cons y s' =>
      rcases y with y | y
      · simp at hb
      · simp at hr
  | cons x s ih =>
    cases s' with
    | nil =>
      rcases x with x | x
      · simp at hb
      · simp at hr
    | cons y s' =>
      rcases x with x | x <;> rcases y with y | y
      · simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl,
          List.cons.injEq] at hb hr
        have hk' : redPlaces s = redPlaces s' :=
          List.map_injective_iff.2 (fun a b h => Nat.succ.inj h) hk
        rw [hb.1, ih hb.2 hr hk']
      · exfalso
        have h0 : (0 : ℕ) ∈ (redPlaces s).map (· + 1) := by
          rw [show (redPlaces s).map (· + 1) = redPlaces (Sum.inl x :: s) from rfl, hk]
          exact List.mem_cons_self
        simp at h0
      · exfalso
        have h0 : (0 : ℕ) ∈ (redPlaces s').map (· + 1) := by
          rw [show (redPlaces s').map (· + 1) = redPlaces (Sum.inl y :: s') from rfl, ← hk]
          exact List.mem_cons_self
        simp at h0
      · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr,
          List.cons.injEq] at hb hr
        rw [hr.1, ih hb hr.2 (List.cons.inj hk).2]

/-- Black ends, red ends and weakly increasing places of the red ends among the black
ones are those of a list of ends. -/
theorem exists_word (bs : List (I × Bool)) :
    ∀ (rs : List D.dominantWeights) (ks : List ℕ), ks.length = rs.length →
      ks.Pairwise (· ≤ ·) → (∀ k ∈ ks, k ≤ bs.length) →
      ∃ s : List (Letter D), s.filterMap Sum.getLeft? = bs ∧ s.filterMap Sum.getRight? = rs ∧
        redPlaces s = ks := by
  induction bs with
  | nil =>
    intro rs
    induction rs with
    | nil =>
      intro ks hl _ _
      exact ⟨[], rfl, rfl, (List.length_eq_zero_iff.1 hl).symm⟩
    | cons r rs ih =>
      intro ks hl hp hk
      rcases ks with _ | ⟨k, ks⟩
      · simp at hl
      · have hk0 : k = 0 := Nat.le_zero.1 (hk k List.mem_cons_self)
        subst hk0
        obtain ⟨s, h1, h2, h3⟩ := ih ks (Nat.succ.inj hl) (List.Pairwise.of_cons hp)
          fun x hx => hk x (List.mem_cons_of_mem _ hx)
        exact ⟨Sum.inr r :: s, by simpa [List.filterMap_cons] using h1,
          by simpa [List.filterMap_cons] using h2, by simp [redPlaces, h3]⟩
  | cons b bs ihb =>
    intro rs
    induction rs with
    | nil =>
      intro ks hl _ _
      obtain ⟨s, h1, h2, h3⟩ := ihb [] [] rfl List.Pairwise.nil (by simp)
      exact ⟨Sum.inl b :: s, by simpa [List.filterMap_cons] using h1,
        by simpa [List.filterMap_cons] using h2, by
          simp [redPlaces, h3, List.length_eq_zero_iff.1 hl]⟩
    | cons r rs ih =>
      intro ks hl hp hk
      rcases ks with _ | ⟨k, ks⟩
      · simp at hl
      · rcases k with _ | k
        · obtain ⟨s, h1, h2, h3⟩ := ih ks (Nat.succ.inj hl) (List.Pairwise.of_cons hp)
            fun x hx => hk x (List.mem_cons_of_mem _ hx)
          exact ⟨Sum.inr r :: s, by simpa [List.filterMap_cons] using h1,
            by simpa [List.filterMap_cons] using h2, by simp [redPlaces, h3]⟩
        · have hpos : ∀ x ∈ (k + 1) :: ks, 1 ≤ x := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact Nat.succ_le_succ (Nat.zero_le _)
            · exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (List.rel_of_pairwise_cons hp hx)
          obtain ⟨s, h1, h2, h3⟩ := ihb (r :: rs) (((k + 1) :: ks).map (· - 1))
            (by simpa using hl) (List.pairwise_map.2 (hp.imp fun h => Nat.sub_le_sub_right h 1))
            (by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              have := hk y hy
              simp only [List.length_cons] at this
              omega)
          refine ⟨Sum.inl b :: s, by simpa [List.filterMap_cons] using h1,
            by simpa [List.filterMap_cons] using h2, ?_⟩
          change (redPlaces s).map (· + 1) = _
          rw [h3, List.map_map]
          refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
          have := hpos x hx
          simp only [Function.comp_apply, id]
          omega

/-- Property (the triples are the lists of ends): every double Stendhal triple is the triple
along a line with a list of ends of strands, the leftmost region having the label on the left
of the triple. -/
theorem exists_boundary_eq (h : DoubleStendhalTriple D) :
    ∃ s : List (Letter D), boundary h.left s = h := by
  obtain ⟨s, h1, h2, h3⟩ := exists_word (D := D) h.black h.red (kappas h) (length_kappas h)
    (kappas_pairwise_le h).1 (kappas_pairwise_le h).2
  exact ⟨s, ext_of_kappas h1 h2 ((kappas_boundary _ _).trans h3) rfl⟩

/-- Example (the triples of the diagram `a'` of the source): along the top of `a'` there are,
from the left, red strands with the labels `λ₁` and `λ₂` and black strands `-i`, `+i` and `-j`;
along its bottom a red strand `λ₁`, a black strand `+i`, a red strand `λ₂` and black strands
`-j` and `-i`. The triple along the top has `i = (-i, +i, -j)`, `λ = (λ₁, λ₂)` and `κ` with the
values `0` and `0`; the triple along the bottom has `i = (+i, -j, -i)`, `λ = (λ₁, λ₂)` and `κ`
with the values `0` and `1`; when the leftmost region has the label `L`, the rightmost one has
the label `L + λ₁ + λ₂ - α_j` in both. -/
theorem exists_triples_aPrime (L : X) (i j : I) (μ₁ μ₂ : D.dominantWeights) :
    (∃ h : DoubleStendhalTriple D,
      h = boundary L [red D μ₁, red D μ₂, black D i false, black D i true, black D j false] ∧
      h.black = [(i, false), (i, true), (j, false)] ∧ h.red = [μ₁, μ₂] ∧ kappas h = [0, 0] ∧
      h.left = L ∧ h.right = L + μ₁ + μ₂ - D.simpleRoot j) ∧
    ∃ h : DoubleStendhalTriple D,
      h = boundary L [red D μ₁, black D i true, red D μ₂, black D j false, black D i false] ∧
      h.black = [(i, true), (j, false), (i, false)] ∧ h.red = [μ₁, μ₂] ∧ kappas h = [0, 1] ∧
      h.left = L ∧ h.right = L + μ₁ + μ₂ - D.simpleRoot j := by
  refine ⟨⟨_, rfl, rfl, rfl, kappas_boundary _ _, rfl, ?_⟩, ⟨_, rfl, rfl, rfl,
    kappas_boundary _ _, rfl, ?_⟩⟩
  · change L + ((red D μ₁ :: red D μ₂ :: black D i false :: black D i true ::
      [black D j false]).map (Letter.weight D)).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, red, black,
      Letter.weight]
    simp only [if_true, Bool.false_eq_true, if_false]
    abel
  · change L + ((red D μ₁ :: black D i true :: red D μ₂ :: black D j false ::
      [black D i false]).map (Letter.weight D)).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, red, black,
      Letter.weight]
    simp only [if_true, Bool.false_eq_true, if_false]
    abel

/-! ### The dots of a composite -/

/-- One for a dot, zero for a crossing, cup or cap. -/
def dotCount : Gen D → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- A move of planar isotopy keeps the number of dots of a list of slices. -/
theorem dotCount_eq_of_slide {w w' : List (Piece D)} (h : Slide w w') :
    (w.map fun p => dotCount p.2.1).sum = (w'.map fun p => dotCount p.2.1).sum := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  have key : (p.map fun p => dotCount p.2.1).sum = (q.map fun p => dotCount p.2.1).sum := by
    rcases hpq with ⟨u, m, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
      ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
      ⟨u, v, i, up, c, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩ <;>
    simp [dotCount, dotG, crossG, cupG, capG, add_comm]
  simp only [List.map_append, List.sum_append, key]

end Diagrams

/-! ### Diagrams of `SL₂` -/

end KLR.DoubleStendhalTripleSanity
