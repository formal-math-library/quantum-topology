import Canon.Bordism.Higher.Boxing
import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.IntervalPair
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the boxing map

* The box of a family of tuples of intervals starts at the left end point of the first interval
  and ends at the right end point of the last; it is the only simplex of the level `0` that
  does. For the pair `[0, 1] ≤ [2, 3]` it is `[0, 3]`, which is neither of the two intervals, so
  that the boxing map is not one of the simplicial operators.
* Every interval of the tuple lies in the box, and the box is the smallest interval with this
  property. In the reading of the source, the open interval between the end points of the box
  is the least open interval containing the parts of the intervals inside it.
* Boxing a single interval does nothing, boxing twice is boxing once, and the box does not
  change under the simplicial operators that keep the first and the last interval, such as the
  degeneracies; deleting the last interval changes it.
* On the `n`-fold product the boxing map boxes every factor; the open boxes it spans are the
  family of boxes `boxFamily` in which embedded bordisms lie.
-/

namespace HigherBord

namespace BoxingSanity

open CategoryTheory Opposite Simplicial IntSimplex

variable {k l n : ℕ}

/-! ### The end points of the box -/

/-- The boxing map sends a family of tuples with end points `a_j`, `b_j` to the family of
intervals from `a_0` to `b_k`. -/
theorem Int_boxing_app (I : IntSimplex k l) (s : ExtSimplex l) :
    ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).a 0 s = I.a 0 s ∧
      ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).b 0 s = I.b (Fin.last k) s :=
  ⟨rfl, rfl⟩

/-- The box is the only simplex of the level `0` that starts where the first interval starts
and ends where the last interval ends. -/
theorem Int_boxing_app_unique (I : IntSimplex k l) (J : IntSimplex 0 l)
    (ha : J.a 0 = I.a 0) (hb : J.b 0 = I.b (Fin.last k)) :
    (Int.boxing ⦋k⦌).app (op ⦋l⦌) I = J := by
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ha.symm
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hb.symm

/-- Every interval of the tuple lies in the box: the box starts to the left of every interval
and ends to the right of every interval. -/
theorem Int_boxing_app_le (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).a 0 s ≤ I.a j s ∧
      I.b j s ≤ ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).b 0 s :=
  ⟨I.a_mono 0 j (Fin.zero_le j) s, I.b_mono j (Fin.last k) (Fin.le_last j) s⟩

/-- The box is the smallest interval containing the intervals of the tuple: a single interval
that starts to the left of all of them and ends to the right of all of them contains the
box. -/
theorem Int_boxing_app_least (I : IntSimplex k l) (J : IntSimplex 0 l) (s : ExtSimplex l)
    (h : ∀ j : Fin (k + 1), J.a 0 s ≤ I.a j s ∧ I.b j s ≤ J.b 0 s) :
    J.a 0 s ≤ ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).a 0 s ∧
      ((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).b 0 s ≤ J.b 0 s :=
  ⟨(h 0).1, (h (Fin.last k)).2⟩

/-- The open interval between the end points of the box is the least open interval containing
the intervals of the tuple, read as the source reads them, as their parts inside that open
interval: it lies in every open interval that contains these parts. -/
theorem Int_boxing_app_Ioo_subset (I : IntSimplex k l) (s : ExtSimplex l) (c d : ℝ)
    (h : ∀ j : Fin (k + 1),
      Set.Icc (I.a j s) (I.b j s) ∩
          Set.Ioo (((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).a 0 s)
            (((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).b 0 s) ⊆ Set.Ioo c d) :
    Set.Ioo (((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).a 0 s)
        (((Int.boxing ⦋k⦌).app (op ⦋l⦌) I).b 0 s) ⊆ Set.Ioo c d := by
  have hAB : I.a 0 s < I.b (Fin.last k) s :=
    (I.a_mono 0 (Fin.last k) (Fin.zero_le _) s).trans_lt (I.lt (Fin.last k) s)
  have h0 := I.lt 0 s
  have hk := I.lt (Fin.last k) s
  have hb0 := I.b_mono 0 (Fin.last k) (Fin.zero_le _) s
  have hak := I.a_mono 0 (Fin.last k) (Fin.zero_le _) s
  have hc : c ≤ I.a 0 s := by
    by_contra hlt
    have hlt : I.a 0 s < c := lt_of_not_ge hlt
    have hm : I.a 0 s < min c (I.b 0 s) := lt_min hlt h0
    have ht := h 0 ⟨⟨le_of_lt (show I.a 0 s < (I.a 0 s + min c (I.b 0 s)) / 2 by linarith),
        (show (I.a 0 s + min c (I.b 0 s)) / 2 ≤ min c (I.b 0 s) by linarith).trans
          (min_le_right _ _)⟩,
      ⟨show I.a 0 s < (I.a 0 s + min c (I.b 0 s)) / 2 by linarith,
        lt_of_lt_of_le (show (I.a 0 s + min c (I.b 0 s)) / 2 < min c (I.b 0 s) by linarith)
          ((min_le_right _ _).trans hb0)⟩⟩
    have hcm : min c (I.b 0 s) ≤ c := min_le_left _ _
    have := ht.1
    linarith
  have hd : I.b (Fin.last k) s ≤ d := by
    by_contra hlt
    have hlt : d < I.b (Fin.last k) s := lt_of_not_ge hlt
    have hm : max d (I.a (Fin.last k) s) < I.b (Fin.last k) s := max_lt hlt hk
    have ht := h (Fin.last k)
      ⟨⟨(le_max_right _ _).trans
          (show max d (I.a (Fin.last k) s) ≤
            (max d (I.a (Fin.last k) s) + I.b (Fin.last k) s) / 2 by linarith),
        le_of_lt (show (max d (I.a (Fin.last k) s) + I.b (Fin.last k) s) / 2 <
          I.b (Fin.last k) s by linarith)⟩,
      ⟨lt_of_le_of_lt (hak.trans (le_max_right _ _))
          (show max d (I.a (Fin.last k) s) <
            (max d (I.a (Fin.last k) s) + I.b (Fin.last k) s) / 2 by linarith),
        show (max d (I.a (Fin.last k) s) + I.b (Fin.last k) s) / 2 < I.b (Fin.last k) s by
          linarith⟩⟩
    have hdm : d ≤ max d (I.a (Fin.last k) s) := le_max_left _ _
    have := ht.2
    linarith
  exact fun t ht => ⟨lt_of_le_of_lt hc ht.1, lt_of_lt_of_le ht.2 hd⟩

/-! ### An example: the pair `[0, 1] ≤ [2, 3]` -/

/-- The box of the pair `[0, 1] ≤ [2, 3]` is the interval `[0, 3]`. -/
theorem Int_boxing_app_pair (s : ExtSimplex l) :
    ((Int.boxing ⦋1⦌).app (op ⦋l⦌) (separatedPair l)).a 0 s = 0 ∧
      ((Int.boxing ⦋1⦌).app (op ⦋l⦌) (separatedPair l)).b 0 s = 3 :=
  ⟨rfl, rfl⟩

/-- The boxing map is not a simplicial operator: the box of the pair `[0, 1] ≤ [2, 3]` is not
the image of the pair under any of the maps of the simplicial space of intervals from the
level `1` to the level `0`, which select one of the two intervals. -/
theorem Int_boxing_app_pair_ne_map (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    (Int.boxing ⦋1⦌).app (op ⦋0⦌) (separatedPair 0) ≠
      (Int.map g.op).app (op ⦋0⦌) (separatedPair 0) := by
  intro h
  have ha := congrFun (congrFun (congrArg IntSimplex.a h) 0) (ExtSimplex.vertex 0)
  have hb := congrFun (congrFun (congrArg IntSimplex.b h) 0) (ExtSimplex.vertex 0)
  change (0 : ℝ) = (separatedPair 0).a (g.toOrderHom 0) (ExtSimplex.vertex 0) at ha
  change (3 : ℝ) = (separatedPair 0).b (g.toOrderHom 0) (ExtSimplex.vertex 0) at hb
  generalize g.toOrderHom 0 = j at ha hb
  fin_cases j
  · change (3 : ℝ) = 1 at hb
    norm_num at hb
  · change (0 : ℝ) = 2 at ha
    norm_num at ha

/-- Deleting the last interval changes the box: the face `d_1` of the pair `[0, 1] ≤ [2, 3]` is
the interval `[0, 1]`, whose box ends at `1` and not at `3`. -/
theorem Int_boxing_app_face_pair_ne :
    (Int.boxing ⦋0⦌).app (op ⦋0⦌)
        ((Int.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) (separatedPair 0)) ≠
      (Int.boxing ⦋1⦌).app (op ⦋0⦌) (separatedPair 0) := by
  intro h
  have hb := congrFun (congrFun (congrArg IntSimplex.b h) 0) (ExtSimplex.vertex 0)
  change (1 : ℝ) = 3 at hb
  norm_num at hb

/-! ### Boxing and the simplicial operators -/

/-- Boxing a single interval does nothing: the boxing map of the level `0` is the identity. -/
theorem Int_boxing_zero : Int.boxing ⦋0⦌ = 𝟙 (Int.obj (op ⦋0⦌)) := by
  ext L I : 4
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- Boxing twice is boxing once. -/
theorem Int_boxing_comp_boxing (K : SimplexCategory) :
    Int.boxing K ≫ Int.boxing ⦋0⦌ = Int.boxing K := by
  rw [Int_boxing_zero]
  exact Category.comp_id _

/-- A simplicial operator that keeps the first and the last interval does not change the box:
for a map `g : [m] ⟶ [k]` of `Δ` with `g 0 = 0` and `g m = k`, boxing after the operator of `g`
is boxing. -/
theorem Int_map_comp_boxing {m : ℕ} (g : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (h0 : g.toOrderHom 0 = 0) (hm : g.toOrderHom (Fin.last m) = Fin.last k) :
    Int.map g.op ≫ Int.boxing ⦋m⦌ = Int.boxing ⦋k⦌ := by
  ext L I : 4
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact congrArg (fun i => I.a i) h0
  · exact congrArg (fun i => I.b i) hm

/-- Doubling an interval does not change the box: boxing after a degeneracy is boxing. -/
theorem Int_degeneracy_comp_boxing (j : Fin (k + 1)) :
    Int.map (SimplexCategory.σ j).op ≫ Int.boxing ⦋k + 1⦌ = Int.boxing ⦋k⦌ :=
  Int_map_comp_boxing (SimplexCategory.σ j) (Fin.predAbove_right_zero (i := j))
    (Fin.predAbove_right_last (i := j))

/-! ### The boxing map of the powers -/

/-- On the `n`-fold product the boxing map boxes every factor: the `i`-th component of the
image starts at the left end point of the first interval of the `i`-th component and ends at
the right end point of its last interval. -/
theorem IntN_boxing_app (K : Fin n → SimplexCategory) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN n).obj (op K)).obj L) (i : Fin n) :
    ((IntN.boxing K).app L I i).a 0 = (I i).a 0 ∧
      ((IntN.boxing K).app L I i).b 0 = (I i).b (Fin.last _) :=
  ⟨rfl, rfl⟩

/-- Each component of the boxing map of the `n`-fold product is the boxing map of the
simplicial space of intervals. -/
theorem IntN_boxing_app_apply (K : Fin n → SimplexCategory) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN n).obj (op K)).obj L) (i : Fin n) :
    (IntN.boxing K).app L I i = (Int.boxing (K i)).app L (I i) :=
  rfl

/-- The boxing map of the level `(0, …, 0)` is the identity. -/
theorem IntN_boxing_zero : IntN.boxing (fun _ : Fin n => ⦋0⦌) = 𝟙 _ := by
  ext L I : 4
  funext i
  exact congrArg (fun φ => φ.app L (I i)) Int_boxing_zero

/-- The open boxes spanned by the image of the boxing map are the family of open boxes of the
tuple of families of intervals: a point `(t, s)` lies in the family of boxes exactly when, in
every direction `i`, the coordinate `t i` lies strictly between the end points of the `i`-th
component of the image at `s`. -/
theorem mem_boxFamily_iff_boxing {k : Fin n → ℕ} (I : ∀ i : Fin n, IntSimplex (k i) l)
    (q : (Fin n → ℝ) × ExtSimplex l) :
    q ∈ boxFamily I ↔
      ∀ i : Fin n,
        q.1 i ∈ Set.Ioo
          (((IntN.boxing fun i => ⦋k i⦌).app (op ⦋l⦌) I i).a 0 q.2)
          (((IntN.boxing fun i => ⦋k i⦌).app (op ⦋l⦌) I i).b 0 q.2) :=
  Iff.rfl

/-- The family of open boxes of a tuple of families of intervals is that of its image under
the boxing map. -/
theorem boxFamily_boxing {k : Fin n → ℕ} (I : ∀ i : Fin n, IntSimplex (k i) l) :
    boxFamily (k := fun _ => 0) ((IntN.boxing fun i => ⦋k i⦌).app (op ⦋l⦌) I) = boxFamily I :=
  rfl

/-- In two directions, the box of the pair `[0, 1] ≤ [2, 3]` in each direction is the square
`(0, 3) × (0, 3)`: the point `(2.5, 0.5)` lies in it, although `0.5` and `2.5` lie in different
intervals of the pair, and the point `(2.5, 3.5)` does not. -/
theorem boxFamily_pair (s : ExtSimplex l) :
    ((![5 / 2, 1 / 2] : Fin 2 → ℝ), s) ∈
        boxFamily (k := fun _ => 0)
          ((IntN.boxing fun _ : Fin 2 => ⦋1⦌).app (op ⦋l⦌) fun _ => separatedPair l) ∧
      ((![5 / 2, 7 / 2] : Fin 2 → ℝ), s) ∉
        boxFamily (k := fun _ => 0)
          ((IntN.boxing fun _ : Fin 2 => ⦋1⦌).app (op ⦋l⦌) fun _ => separatedPair l) := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨show (0 : ℝ) < 5 / 2 by norm_num, show (5 / 2 : ℝ) < 3 by norm_num⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 3 by norm_num⟩
  · intro h
    have h1 := (h 1).2
    change (7 / 2 : ℝ) < 3 at h1
    norm_num at h1

end BoxingSanity

end HigherBord
