/-
Tests of the type D structures of upper diagrams and of their homotopy equivalence.
-/
import Canon.BorderedKnot.Statements.HomotopyEquivalence.Sanity
import Canon.Lemmas.Links2.BorderedKnot.Diagrams
import Canon.Lemmas.FurtherNotions.UpperDiagram.Alexander
import Canon.Lemmas.FurtherNotions.UpperDiagram.Arrow
import Canon.Lemmas.FurtherNotions.UpperDiagram.Comparison
import Canon.Models.FurtherNotions.FilteredHomotopyType
import Canon.FurtherNotions.UpperDiagram

/-!
# Tests of the type D structure of an upper diagram

* Above every line of a diagram there is exactly one type D structure of either kind, over the
  algebra of the line.  Its grading has one value on each strand; their sum is the Alexander
  grading, and the structure is adapted to the strands.
* Homotopy equivalence on the strands is an equivalence relation, and homotopy equivalence of type
  DA bimodules with one more condition.  The two structures above a line are equivalent.
* The gradings of the curl and of its mirror image: on two strands that cross, on one that crosses
  itself, and at a minimum that is an iterated product.
* Gradings that no equivalence joins, on the strands and at `v = 1`.
-/

namespace ComparisonTheorems.IteratedProduct

namespace UpperDiagramSanity

open BorderedKnot Diagram SliceAlgebra FurtherTheory

variable {D : MarkedSlicedDiagram} {i j m k : ℕ} {S : Finset ℕ} {r : Bool}
  {X Y Z : DAOperations m k S 0 0 ∅} {a : X.Gen → ℕ → ℚ} {b : Y.Gen → ℕ → ℚ} {c : Z.Gen → ℕ → ℚ}

/-! ### The type D structure above a line -/

/-- **A diagram has at most one type D structure above a line**, of either kind, on one algebra and
with one grading. -/
theorem upperProduct_unique {m' k' : ℕ} {S' : Finset ℕ} {X' : DAOperations m' k' S' 0 0 ∅}
    {a' : X'.Gen → ℕ → ℚ} (h : IsUpperProduct D i r j X a) (h' : IsUpperProduct D i r j X' a') :
    (⟨m, k, S, X, a⟩ :
      Σ (m k : ℕ) (S : Finset ℕ) (X : DAOperations m k S 0 0 ∅), (X.Gen → ℕ → ℚ)) =
        ⟨m', k', S', X', a'⟩ := by
  induction h generalizing m' k' S' with
  | top => cases h'; rfl
  | positive _ hc _ ih =>
    cases h' with
    | positive hX' hc' =>
      obtain rfl := hc.2.2.symm.trans hc'.2.2
      cases ih hX'
      rfl
    | negative _ hc' | maximum _ hc' | minimum _ hc' | reducedMinimum _ hc' =>
      cases hc.2.1.symm.trans hc'.2.1
  | negative _ hc _ ih =>
    cases h' with
    | negative hX' hc' =>
      obtain rfl := hc.2.2.symm.trans hc'.2.2
      cases ih hX'
      rfl
    | positive _ hc' | maximum _ hc' | minimum _ hc' | reducedMinimum _ hc' =>
      cases hc.2.1.symm.trans hc'.2.1
  | maximum _ hc hup _ ih =>
    cases h' with
    | maximum hX' hc' hup' =>
      obtain rfl := hc.2.2.symm.trans hc'.2.2
      obtain rfl := hup.symm.trans hup'
      cases ih hX'
      rfl
    | positive _ hc' | negative _ hc' | minimum _ hc' | reducedMinimum _ hc' =>
      cases hc.2.1.symm.trans hc'.2.1
  | minimum _ hc hp _ ih =>
    cases h' with
    | minimum hX' hc' hp' =>
      obtain rfl := hc.2.2.symm.trans hc'.2.2
      cases ih hX'
      obtain rfl := hp.2.trans hp'.2.symm
      rfl
    | positive _ hc' | negative _ hc' | maximum _ hc' => cases hc.2.1.symm.trans hc'.2.1
  | reducedMinimum _ hc _ ih =>
    cases h' with
    | reducedMinimum hX' hc' =>
      obtain rfl := hc.2.2.symm.trans hc'.2.2
      cases ih hX'
      rfl
    | positive _ hc' | negative _ hc' | maximum _ hc' => cases hc.2.1.symm.trans hc'.2.1

/-- The grading has one value on each strand. -/
theorem grading_eq_of_strand (h : IsUpperProduct D i r j X a) {t u : ℕ}
    (htu : strandAt D i i t = strandAt D i i u) (x : X.Gen) : a x t = a x u := by
  induction h with
  | top => rfl
  | maximum _ _ _ _ ih => exact ih _
  | reducedMinimum _ _ _ ih => exact ih _
  | positive _ _ _ ih | negative _ _ _ ih | minimum _ _ _ _ ih => simp only [htu, ih]

/-- **There is one above every line**, of either kind. -/
theorem exists_upperProduct (hi : i < D.word.length) (r : Bool) :
    ∃ (m k : ℕ) (S : Finset ℕ) (X : DAOperations m k S 0 0 ∅) (a : X.Gen → ℕ → ℚ),
      IsUpperProduct D i r i X a := by
  obtain ⟨-, b, X, h⟩ := Strands.areUpperProducts D le_rfl hi
  cases r
  exacts [⟨_, _, _, _, _, h.product⟩, ⟨_, _, _, _, _, h.reduced⟩]

/-- It is a type D structure over the algebra of the line, with half of the points occupied. -/
theorem algebra_eq (h : IsUpperProduct D i r i X a) (hi : i < D.word.length) :
    m = (D.dir.getD i []).length ∧ 2 * k = m ∧ S = upwardPoints (D.dir.getD i []) := by
  obtain ⟨hA, b, X', h'⟩ := Strands.areUpperProducts D le_rfl hi
  cases r
  · cases upperProduct_unique h h'.product
    exact ⟨hA.points, hA.occupied.trans hA.points.symm, hA.upward⟩
  · cases upperProduct_unique h h'.reduced
    exact ⟨hA.points, hA.occupied.trans hA.points.symm, hA.upward⟩

/-- **The Alexander grading is the sum over the strands**: each strand has two ends on the line, and
its value counts half at both. -/
theorem alexander_eq_sum (h : IsUpperProduct D i r i X a) (hi : i < D.word.length) (x : X.Gen) :
    X.alexander x = (∑ t ∈ Finset.Icc 1 m, a x t) / 2 := by
  obtain ⟨rfl, hx⟩ := Strands.alexander_eq_sum h hi le_rfl
  rw [hx, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### The grading of a minimum -/

section MinimumGrading

variable {ι : Type} {e : ℕ → ι} {c : ℕ}

/-- **A minimum has exactly one grading** for all names of the strands. -/
theorem existsUnique_minimumGrading (hc : c + 1 ≤ m) (e : ℕ → ι) :
    ∃! a : (minimum m k c S).Gen → ι → ℚ, IsMinimumGrading e a :=
  ⟨_, ⟨Strands.isMinimumDefined hc, rfl⟩, fun _ h => h.2⟩

/-- For the first minimum it is zero. -/
theorem minimumGrading_one {a : (minimum m k 1 S).Gen → ι → ℚ} :
    IsMinimumGrading e a ↔ a = 0 :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- **The values of a generator of a minimum on all strands add up to its Alexander grading.** -/
theorem sum_minimumGrading [Fintype ι] {a : (minimum m k c S).Gen → ι → ℚ}
    (h : IsMinimumGrading e a) (x : (minimum m k c S).Gen) :
    ∑ s, a x s = (minimum m k c S).alexander x := by
  classical
  obtain ⟨-, rfl⟩ := h
  refine (Strands.sum_minimumGrading (s := id) (n := 1) (fun t _ => ?_) x).trans (by simp; rfl)
  simp [Finset.filter_eq]

/-- **The operations of a minimum keep its grading** on every strand, if its two ends lie on one
strand. -/
theorem minimum_keeps {a : (minimum m k c S).Gen → ι → ℚ} (h : IsMinimumGrading e a)
    (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S)
    (he : e c = e (c + 1)) :
    Strands.IsHomogeneous (e ∘ shiftUp c) e a a (minimum m k c S).op := by
  obtain ⟨p, hp, hg, -⟩ := Strands.exists_minimumGrading (k := k) hS hc hm hone he
    (e := e ∘ shiftUp c) fun _ _ => rfl
  obtain rfl := h.2.trans hp.2.symm
  exact hg

end MinimumGrading

/-! ### Homotopy equivalence of type D structures -/

section Maps

variable {ι : Type} {e : ℕ → ι}

/-- The identity keeps the gradings. -/
theorem keepsStrands_id : KeepsStrands e a a (DAMaps.id X) := by
  intro x as y p hp t _
  have h : as = [] ∧ x = y ∧ p = PureElement.idem (X.left x) := by
    unfold DAMaps.id at hp
    split_ifs at hp with h
    · exact ⟨h.1, h.2, by_contra fun hne => hp (Finsupp.single_eq_of_ne hne)⟩
    · exact absurd rfl hp
  obtain ⟨-, rfl, rfl⟩ := h
  simp [(PureElement.idem_gradings (S := S) (X.left x)).2.2]

/-- Sums of maps that keep the gradings keep them. -/
theorem keepsStrands_add {f g : DAMaps X Y} (hf : KeepsStrands e a b f)
    (hg : KeepsStrands e a b g) : KeepsStrands e a b (f + g) := by
  intro x as y p hp
  by_cases h : coeff (f x as y) p = 0
  · exact hg x as y p fun h' => hp ((congrArg₂ (· + ·) h h').trans (add_zero 0))
  · exact hf x as y p h

/-- Composites of maps that keep the gradings keep them. -/
theorem keepsStrands_comp {f : DAMaps X Y} {g : DAMaps Y Z} (hf : KeepsStrands e a b f)
    (hg : KeepsStrands e b c g) : KeepsStrands e a c (f.comp g) := by
  intro x as z p hp t ht
  unfold DAMaps.comp at hp
  rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at hp
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [map_sum, Finsupp.finsetSum_apply] at hn
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨q, q', hq, hq', hm⟩ := exists_mul_of_coeff_ne_zero hy
  rw [hf x _ y q hq t ht, hg y _ z q' hq' t ht, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [PureElement.totalWeight_mul hm, Nat.cast_add]
  ring

end Maps

/-- **Homotopy equivalence on the strands is homotopy equivalence** of type DA bimodules, with one
more condition. -/
theorem daHomotopyEquivalent (h : StrandHomotopyEquivalent D i X Y a b) :
    DAHomotopyEquivalent X Y := by
  obtain ⟨hX, hY, f, g, h, h', hf, hg, hh, hh'⟩ := h
  exact ⟨hX.2.1, hY.2.1, f, g, h, h', ⟨hf.1, hf.2.2⟩, ⟨hg.1, hg.2.2⟩, ⟨hh.1, hh.2.2⟩, hh'.1,
    hh'.2.2⟩

/-- It is reflexive on type D structures that are adapted to the strands. -/
theorem strandHomotopyEquivalent_refl (hX : IsAdaptedAbove D i X a) :
    StrandHomotopyEquivalent D i X X a a :=
  have h0 : (0 : DAMaps X X).IsMorphism 1 ∧ KeepsStrands (strandAt D i i) a a (0 : DAMaps X X) ∧
      (DAMaps.id X).comp (DAMaps.id X) - DAMaps.id X = (0 : DAMaps X X).differential :=
    ⟨fun _ _ _ _ hb => absurd rfl hb, fun _ _ _ _ hb => absurd rfl hb, by
      rw [DAMaps.differential_zero, sub_eq_zero]
      exact DAMaps.id_comp fun x as y b hb => (DAMaps.isMorphism_id X x as y b hb).1.1⟩
  have h1 : (DAMaps.id X).IsMorphism 0 ∧ KeepsStrands (strandAt D i i) a a (DAMaps.id X) ∧
      (DAMaps.id X).differential = 0 :=
    ⟨DAMaps.isMorphism_id X, keepsStrands_id, DAMaps.differential_id hX.2.1⟩
  ⟨hX, hX, _, _, 0, 0, h1, h1, h0, h0⟩

/-- It is symmetric. -/
theorem strandHomotopyEquivalent_symm (h : StrandHomotopyEquivalent D i X Y a b) :
    StrandHomotopyEquivalent D i Y X b a :=
  have ⟨hX, hY, f, g, h, h', hf, hg, hh, hh'⟩ := h
  ⟨hY, hX, g, f, h', h, hg, hf, hh', hh⟩

/-- It is transitive. -/
theorem strandHomotopyEquivalent_trans (hXY : StrandHomotopyEquivalent D i X Y a b)
    (hYZ : StrandHomotopyEquivalent D i Y Z b c) : StrandHomotopyEquivalent D i X Z a c := by
  obtain ⟨hX, -, f, g, h, h', ⟨hf, kf, df⟩, ⟨hg, kg, dg⟩, ⟨hh, kh, eh⟩, hh', kh', eh'⟩ := hXY
  obtain ⟨-, hZ, p, q, l, l', ⟨hp, kp, dp⟩, ⟨hq, kq, dq⟩, ⟨hl, kl, el⟩, hl', kl', el'⟩ := hYZ
  refine ⟨hX, hZ, f.comp p, q.comp g, h + f.comp (l.comp g), l' + q.comp (h'.comp p),
    ⟨hf.comp hp, keepsStrands_comp kf kp, ?_⟩, ⟨hq.comp hg, keepsStrands_comp kq kg, ?_⟩,
    ⟨hh.add (hf.comp (hl.comp hg)), keepsStrands_add kh (keepsStrands_comp kf
      (keepsStrands_comp kl kg)), DAMaps.comp_homotopy hf df dg eh el⟩,
    hl'.add (hq.comp (hh'.comp hp)), keepsStrands_add kl' (keepsStrands_comp kq
      (keepsStrands_comp kh' kp)), DAMaps.comp_homotopy hq dq dp el' eh'⟩
  · rw [DAMaps.differential_comp, df, dp, DAMaps.zero_comp, DAMaps.comp_zero, add_zero]
  · rw [DAMaps.differential_comp, dg, dq, DAMaps.zero_comp, DAMaps.comp_zero, add_zero]

/-- **All type D structures above a line are homotopy equivalent**, whatever their minima. -/
theorem strandHomotopyEquivalent {r' : Bool} (hi : i < D.word.length)
    (h : IsUpperProduct D i r i X a) (h' : IsUpperProduct D i r' i Y b) :
    StrandHomotopyEquivalent D i X Y a b := by
  obtain ⟨_, _, _, _, _, _, _, hX, hY, -, he⟩ := Strands.exists_strandHomotopyEquivalent D hi
  have he' := strandHomotopyEquivalent_symm he
  cases r <;> cases r'
  · cases upperProduct_unique h hX
    cases upperProduct_unique h' hX
    exact strandHomotopyEquivalent_trans he' he
  · cases upperProduct_unique h hX
    cases upperProduct_unique h' hY
    exact he'
  · cases upperProduct_unique h hY
    cases upperProduct_unique h' hX
    exact he
  · cases upperProduct_unique h hY
    cases upperProduct_unique h' hY
    exact strandHomotopyEquivalent_trans he he'

/-- **The type D structures in question are those adapted to the one-manifold above the line**, over
the algebra of the line: it matches the two points of each strand. -/
theorem exists_equivalent_self_iff (hi : i < D.word.length) {W : ℕ → ℕ}
    (hW : ∀ t ∈ Finset.Icc 1 m, W t ∈ Finset.Icc 1 m ∧ W t ≠ t ∧
      strandAt D i i (W t) = strandAt D i i t) :
    (∃ a, StrandHomotopyEquivalent D i X X a a) ↔
      (m = (D.dir.getD i []).length ∧ m = 2 * k ∧ S = upwardPoints (D.dir.getD i [])) ∧
        X.IsDABimodule ∧ X.IsAdapted (Sum.map W id) := by
  classical
  have hset (hm : m = (D.dir.getD i []).length) : ∀ t ∈ Finset.Icc 1 m,
      (Finset.Icc 1 m).filter (fun u => strandAt D i i u = strandAt D i i t) = {t, W t} := by
    intro t ht
    ext u
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun ⟨hu, h⟩ => or_iff_not_imp_left.2 fun hne =>
        (Strands.existsUnique_strandAt_eq hi (hm ▸ ht)).unique ⟨hm ▸ hu, hne, h⟩
          ⟨hm ▸ (hW t ht).1, (hW t ht).2⟩
    · rintro (rfl | rfl)
      exacts [⟨ht, rfl⟩, ⟨(hW t ht).1, (hW t ht).2.2⟩]
  constructor
  · rintro ⟨a, ⟨⟨hm, hk, hS⟩, hX, hXa, ha⟩, -⟩
    refine ⟨⟨hm, hk, hS⟩, hX, DAOperations.IsGradedBy.isAdapted_pairs ⟨?_, hX.maslov_op,
      fun x => Sum.elim (a x) 0, fun x => ?_, fun x => ?_, fun x as y c hc => ?_⟩ fun _ => hk.symm⟩
    · obtain ⟨hA, -⟩ := Strands.areUpperProducts D le_rfl hi
      have hf := Strands.strandAt_pairingBelow (D := D) le_rfl hi
      have hp := fun t ht => pairing_spec hA.adapted.1 (t := t) ht
      rw [hA.points, hA.upward, ← hS, ← hm] at hp
      rw [← hm] at hf
      generalize pairingBelow (D.pieces.take i) id = f at hp hf
      have hWf : ∀ t ∈ Finset.Icc 1 m, W t = f t := fun t ht =>
        (Strands.existsUnique_strandAt_eq hi (hm ▸ ht)).unique ⟨hm ▸ (hW t ht).1, (hW t ht).2⟩
          ⟨hm ▸ (hp t ht).1, (hp t ht).2.2.1, hf t ht⟩
      refine pairing_isOrientedMatching fun t ht => ?_
      rw [hWf t ht, hWf _ (hp t ht).1]
      exact hp t ht
    · rintro (t | t) ht
      · replace ht := Finset.inl_mem_disjSum.1 ht
        exact (ha x).2 _ (hW t ht).1 t ht (hW t ht).2.2
      · rfl
    · rw [(ha x).1, DAOperations.boundaryPoints, Finset.sum_disjSum]
      simp
    · rintro (t | t) ht
      · replace ht := Finset.inl_mem_disjSum.1 ht
        have := hXa x as y c hc t ht
        rw [Finset.filter_congr_decidable, hset hm t ht, Finset.sum_pair (hW t ht).2.1.symm] at this
        simpa using this
      · simp [DAOperations.boundaryPoints] at ht
  · rintro ⟨⟨hm, hk, hS⟩, hX, ⟨-, -, gr, hgr, hsum, hop⟩, -⟩
    have hmem : ∀ t ∈ Finset.Icc 1 m, .inl t ∈ DAOperations.boundaryPoints m 0 := fun t ht =>
      Finset.inl_mem_disjSum.2 ht
    refine ⟨fun x t => gr x (.inl t), strandHomotopyEquivalent_refl ⟨⟨hm, hk, hS⟩, hX,
      fun x as y c hc t ht => ?_, fun x => ⟨?_, fun t ht u hu h => ?_⟩⟩⟩
    · have := hop x as y c hc _ (hmem t ht)
      rw [Finset.filter_congr_decidable, hset hm t ht, Finset.sum_pair (hW t ht).2.1.symm]
      simpa using this
    · rw [hsum, DAOperations.boundaryPoints, Finset.sum_disjSum]
      simp
    · have hu' := (hset hm t ht).subset (Finset.mem_filter.2 ⟨hu, h.symm⟩)
      rw [Finset.mem_insert, Finset.mem_singleton] at hu'
      obtain rfl | rfl := hu'
      exacts [rfl, (hgr x _ (hmem t ht)).symm]

/-- **The type D structure above a line is adapted to the strands**, with its grading on them. -/
theorem isAdapted (h : IsUpperProduct D i r i X a) (hi : i < D.word.length) {W : ℕ → ℕ}
    (hW : ∀ t ∈ Finset.Icc 1 m, W t ∈ Finset.Icc 1 m ∧ W t ≠ t ∧
      strandAt D i i (W t) = strandAt D i i t) : X.IsAdapted (Sum.map W id) :=
  ((exists_equivalent_self_iff hi hW).1 ⟨a, strandHomotopyEquivalent hi h h⟩).2.2

/-! ### Examples -/

section Examples

open KauffmanStateSanity Strands

/-- The mirror image of the curl. -/
def mirrorCurl : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, true, false, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- The arcs above the line below the crossing of the curl. -/
theorem strandAt_curl_arcs (hD : D = curlDiagram ∨ D = mirrorCurl) (hi : 3 ≤ i) :
    strandAt D i 3 1 = strandAt D i 3 3 ∧ strandAt D i 3 2 = strandAt D i 3 4 := by
  have h0 : 0 < i := by omega
  have h1 : 1 < i := by omega
  have h2 : 2 < i := by omega
  rcases hD with rfl | rfl <;> exact
    ⟨(strandAt_through h2 (x := (false, 0)) (y := (true, 1)) rfl).trans
        ((strandAt_through h1 (x := (false, 1)) (y := (false, 2)) rfl).trans
          (strandAt_through h2 (x := (true, 2)) (y := (false, 2)) rfl)),
      (strandAt_through h2 (x := (false, 1)) (y := (true, 0)) rfl).trans
        ((strandAt_through h1 (x := (false, 0)) (y := (true, 0)) rfl).trans
          ((strandAt_through h0 (x := (false, 0)) (y := (false, 1)) rfl).trans
            ((strandAt_through h1 (x := (true, 1)) (y := (false, 3)) rfl).trans
              (strandAt_through h2 (x := (true, 3)) (y := (false, 3)) rfl))))⟩

/-- **The strands of the curl**, or of its mirror image: above the line below the crossing there are
two, from the first to the third point and from the second to the fourth.  Above the next line there
is one. -/
theorem strandAt_curl (hD : D = curlDiagram ∨ D = mirrorCurl) :
    (strandAt D 3 3 1 = strandAt D 3 3 3 ∧ strandAt D 3 3 2 = strandAt D 3 3 4 ∧
      strandAt D 3 3 1 ≠ strandAt D 3 3 2) ∧
      ∀ t ∈ Finset.Icc 1 4, strandAt D 4 3 t = strandAt D 4 4 1 := by
  refine ⟨⟨(strandAt_curl_arcs hD le_rfl).1, (strandAt_curl_arcs hD le_rfl).2, fun h => ?_⟩, ?_⟩
  · have hc := congrArg (Quot.lift (fun p : ℕ × ℕ =>
      decide (p ∈ [(1, 1), (2, 1), (2, 4), (1, 2), (3, 2), (3, 4)])) ?_) h
    · exact Bool.noConfusion hc
    · rintro p q ⟨j, hj, ⟨b, n⟩, rfl, rfl⟩
      by_cases hn : simpleEnds (Sliced.layer D.word j) b ≤ n
      · rw [simpleThrough_of_le _ _ hn]
      · push Not at hn
        rcases hD with rfl | rfl <;> interval_cases j <;> cases b <;>
          simp [curlDiagram, mirrorCurl, Sliced.layer, simpleEnds, Elementary.ends] at hn <;>
          (try interval_cases n) <;> decide
  · obtain ⟨h13, h24⟩ := strandAt_curl_arcs (i := 4) hD (by decide)
    have h1 : strandAt D 4 3 1 = strandAt D 4 4 1 := by
      rcases hD with rfl | rfl <;>
        exact strandAt_through (j := 3) (by decide) (x := (true, 0)) (y := (false, 0)) rfl
    have h2 : strandAt D 4 3 2 = strandAt D 4 3 3 := by
      rcases hD with rfl | rfl <;>
        exact strandAt_through (j := 3) (by decide) (x := (true, 1)) (y := (true, 2)) rfl
    intro t ht
    fin_cases ht
    exacts [h1, h2.trans (h13.symm.trans h1), h13.symm.trans h1,
      h24.symm.trans (h2.trans (h13.symm.trans h1))]

/-- The type D structure of the two maxima of the curl. -/
noncomputable abbrev twoMaxima :
    DAOperations 4 2 (maximumPoints 2 true (maximumPoints 1 true ∅)) 0 0 ∅ :=
  (maximum 2 1 (maximumPoints 1 true ∅) 2 true).box ((maximum 0 0 ∅ 1 true).box DAOperations.empty)

/-- The two maxima of the curl have the grading zero. -/
theorem twoMaxima_spec (hD : D = curlDiagram ∨ D = mirrorCurl) :
    IsUpperProduct D i r 2 twoMaxima 0 ∧ twoMaxima.IsDABimodule ∧
      ∃ f : ℕ → ℕ, twoMaxima.IsAdapted (Sum.map f id) := by
  obtain ⟨h1, h2, h3⟩ := maximum_box (m := 0) (k := 0) (S := ∅) (c := 1) (by simp) le_rfl le_rfl
    true (start_laws (Sum.map id id)).1 (start_laws (Sum.map id id)).2
  obtain ⟨h4, h5, h6⟩ := maximum_box (m := 2) (k := 1) (S := maximumPoints 1 true ∅) (c := 2)
    (by decide) (by decide) (by decide) true h2 h3
  refine ⟨?_, h5, _, h6.isAdapted_pairs fun _ => rfl⟩
  rcases hD with rfl | rfl <;>
    exact .maximum (.maximum .top ⟨by decide, by decide, by decide⟩ (by decide) h1)
      ⟨by decide, by decide, by decide⟩ (by decide) h4

/-- The generator of the two maxima with the occupied intervals `2` and `t`. -/
def maximaGen (t : ℕ) (ht : t = 1 ∨ t = 3) : twoMaxima.Gen :=
  ⟨(⟨⟨{2, t}, by obtain rfl | rfl := ht <;> decide⟩, ⟨by decide, by decide⟩, by simp,
      by obtain rfl | rfl := ht <;> decide⟩,
    ⟨(⟨⟨{1}, by decide⟩, ⟨le_rfl, le_rfl⟩, by decide, by decide⟩, ⟨∅, by decide⟩),
      Subtype.ext (by decide)⟩), Subtype.ext (by obtain rfl | rfl := ht <;> decide)⟩

/-- The type D structure of the curl above the line below its crossing. -/
noncomputable abbrev belowPositive :=
  (positiveCrossing 4 2 (maximumPoints 2 true (maximumPoints 1 true ∅)) 1).box twoMaxima

/-- The same for its mirror image. -/
noncomputable abbrev belowNegative :=
  (negativeCrossing 4 2 (maximumPoints 2 true (maximumPoints 1 true ∅)) 1).box twoMaxima

/-- The generator of both whose crossing has the corner east. -/
def east : belowPositive.Gen :=
  ⟨(⟨(.east, (maximaGen 3 (.inr rfl)).1.1.1), ⟨le_rfl, by decide⟩, by decide, by decide⟩,
    maximaGen 3 (.inr rfl)), rfl⟩

/-- The generator of both whose crossing has the corner south. -/
def south : belowPositive.Gen :=
  ⟨(⟨(.south, (maximaGen 3 (.inr rfl)).1.1.1), ⟨le_rfl, by decide⟩, show 1 ∉ {2, 3} by decide⟩,
    maximaGen 3 (.inr rfl)), rfl⟩

/-- The generator of both whose crossing has the corner north. -/
def north : belowPositive.Gen :=
  ⟨(⟨(.north, (maximaGen 1 (.inl rfl)).1.1.1), ⟨le_rfl, by decide⟩, show 1 ∈ {2, 1} by decide⟩,
    maximaGen 1 (.inl rfl)), rfl⟩

/-- The type D structure above a line determines its grading. -/
theorem grading_unique {a' : X.Gen → ℕ → ℚ} (h : IsUpperProduct D i r j X a)
    (h' : IsUpperProduct D i r j X a') : a = a' := by
  simpa using upperProduct_unique h h'

/-- The type D structures below the two crossings. -/
theorem isUpperProduct_belowCrossing (r : Bool) (i : ℕ) :
    (IsUpperProduct curlDiagram i r 3 belowPositive fun g t =>
      cornerGrading (strandAt curlDiagram i 3) {1, 2} 1 (CrossingState.corner g.1.1)
        (strandAt curlDiagram i i t) + 0) ∧
    IsUpperProduct mirrorCurl i r 3 belowNegative fun g t =>
      -cornerGrading (strandAt mirrorCurl i 3) {1, 2} 1 (CrossingState.corner g.1.1)
        (strandAt mirrorCurl i i t) + 0 := by
  obtain ⟨h, hX, f, hf⟩ := twoMaxima_spec (i := i) (r := r) (.inl rfl : curlDiagram = _ ∨ _)
  obtain ⟨h', -⟩ := twoMaxima_spec (i := i) (r := r) (.inr rfl : _ ∨ mirrorCurl = _)
  exact ⟨.positive h ⟨by decide, by decide, by decide⟩ (positiveCrossing_box (by decide)
      (by decide) positiveCrossing_isDABimodule hX hf.1).1,
    .negative h' ⟨by decide, by decide, by decide⟩ (negativeCrossing_box (by decide)
      (by decide) negativeCrossing_isDABimodule hX hf.1).1⟩

/-- **A positive crossing** of two upward strands: there is a type D structure below it, and its
three generators have these gradings on the two strands, which end at the points `1` and `3` and at
the points `2` and `4`. -/
theorem positive_gradings (r : Bool) :
    (∃ a, IsUpperProduct curlDiagram 3 r 3 belowPositive a) ∧
      ∀ a, IsUpperProduct curlDiagram 3 r 3 belowPositive a →
        (a east 1 = 1 / 4 ∧ a east 2 = -1 / 4) ∧ (a south 1 = 1 / 4 ∧ a south 2 = 1 / 4) ∧
          (a north 1 = -1 / 4 ∧ a north 2 = -1 / 4) ∧ ∀ g, a g 3 = a g 1 ∧ a g 4 = a g 2 := by
  obtain ⟨h13, h24, h12⟩ := (strandAt_curl (.inl rfl)).1
  have h := (isUpperProduct_belowCrossing r 3).1
  refine ⟨⟨_, h⟩, fun a ha => ?_⟩
  rw [grading_unique ha h]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun g => ⟨by simp only [h13], by simp only [h24]⟩⟩
  all_goals
    simp only [cornerGrading, h12, h12.symm, east, south, north, CrossingState.corner,
      Corner.grading]
    norm_num

/-- **A negative crossing** has the opposite gradings. -/
theorem negative_gradings (r : Bool) :
    (∃ a, IsUpperProduct mirrorCurl 3 r 3 belowNegative a) ∧
      ∀ a, IsUpperProduct mirrorCurl 3 r 3 belowNegative a →
        (a east 1 = -1 / 4 ∧ a east 2 = 1 / 4) ∧ (a south 1 = -1 / 4 ∧ a south 2 = -1 / 4) ∧
          a north 1 = 1 / 4 ∧ a north 2 = 1 / 4 := by
  have h12 := (strandAt_curl (.inr rfl)).1.2.2
  have h := (isUpperProduct_belowCrossing r 3).2
  refine ⟨⟨_, h⟩, fun a ha => ?_⟩
  rw [grading_unique ha h]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals
    simp only [cornerGrading, h12, h12.symm, east, south, north, CrossingState.corner,
      Corner.grading]
    norm_num

/-- **A strand that crosses itself** has the sum of the gradings of its two passages: above the last
line the curl is one strand. -/
theorem selfCrossing_gradings {a : belowPositive.Gen → ℕ → ℚ}
    (h : IsUpperProduct curlDiagram 4 r 3 belowPositive a) :
    a east 1 = 0 ∧ a south 1 = 1 / 2 ∧ a north 1 = -1 / 2 := by
  obtain ⟨-, h0⟩ := strandAt_curl (.inl rfl)
  rw [grading_unique h (isUpperProduct_belowCrossing r 4).1]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [cornerGrading, h0 1 (by decide), h0 2 (by decide), east, south, north,
      CrossingState.corner, Corner.grading]
    norm_num

/-- The generator of `Min^2` on a line with four points with the corners `p` and `q` of the
crossings `Pos^2` and `Pos^1` above the minimum, where `z` holds the occupied intervals above
them. -/
def minimumGen (S : Finset ℕ) (p q : Corner) (z : IdemState 4 2) (hq : q.Fits 1 z.1)
    (hp : p.Fits 2 (q.lowerState 1 z.1)) (h : p.lowerState 2 (q.lowerState 1 z.1) = {2, 3}) :
    (minimum 4 2 2 S).Gen :=
  ⟨(⟨(⟨⟨{2, 3}, by decide⟩, ⟨le_rfl, by decide⟩, by decide, .inr (by decide)⟩,
      ⟨(p, ⟨q.lowerState 1 z.1, Corner.lowerState_mem (by decide) z hq⟩), by decide, hp⟩),
    Subtype.ext h.symm⟩, ⟨(q, z), by decide, hq⟩), rfl⟩

/-- The generator of `Min^2` on a line with four points that is the partial Kauffman state of the
minimum. -/
def kept (S : Finset ℕ) : (minimum 4 2 2 S).Gen :=
  minimumGen S .west .north ⟨{1, 3}, by decide⟩ (show 1 ∈ {1, 3} by decide) ⟨by decide, by decide⟩
    (by decide)

/-- The first of the two other generators of `Min^2`, which cancel. -/
def first (S : Finset ℕ) : (minimum 4 2 2 S).Gen :=
  minimumGen S .west .east ⟨{2, 3}, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide)

/-- The second of the two other generators of `Min^2`, which cancel. -/
def second (S : Finset ℕ) : (minimum 4 2 2 S).Gen :=
  minimumGen S .north .south ⟨{2, 3}, by decide⟩ (show 1 ∉ {2, 3} by decide)
    (show 2 ∈ {2, 3} by decide) (by decide)

open Classical in
/-- **The gradings of `Min^2`**, for two upward points on the left, vanish on the strands other than
that of the minimum.  On this one the partial Kauffman state has the grading zero, and the two
generators that cancel have one half. -/
theorem minimum_gradings {ι : Type} {e : ℕ → ι} (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∉ S)
    (he : e 2 = e 3) {a : (minimum 4 2 2 S).Gen → ι → ℚ} (h : IsMinimumGrading e a) (s : ι) :
    a (kept S) s = 0 ∧ a (first S) s = (if e 2 = s then 1 / 2 else 0) ∧
      a (second S) s = if e 2 = s then 1 / 2 else 0 := by
  obtain ⟨-, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [minimumGrading, kept, first, second, minimumGen, CrossingState.corner, Pi.add_apply,
      Pi.zero_apply, cornerGrading, Corner.grading, mem_image_swap, Function.comp_apply]
    by_cases h4 : e 1 = s <;> by_cases h5 : e 3 = s <;>
      simp [Equiv.swap_apply_def, h1, h2, h3, h4, h5, he] <;> norm_num

/-- The type D structure below a minimum is the product with its bimodule, and the gradings add
up. -/
theorem grading_minimum {c : ℕ} {a' : ((minimum m k c S).box X).Gen → ℕ → ℚ}
    (h : IsUpperProduct D i false (j + 1) ((minimum m k c S).box X) a') (hc : HasPiece D j .min c)
    (hX : IsUpperProduct D i false j X a) : ∃ p, IsMinimumGrading (strandAt D i j) p ∧
      a' = fun g t => p g.1.1 (strandAt D i i t) + a g.1.2 t := by
  suffices ∀ {m' k' : ℕ} {S' : Finset ℕ} {X' : DAOperations m' k' S' 0 0 ∅} {a' : X'.Gen → ℕ → ℚ},
      IsUpperProduct D i false (j + 1) X' a' → ∃ p, IsMinimumGrading (strandAt D i j) p ∧
        (⟨m', k', S', X', a'⟩ :
          Σ (m k : ℕ) (S : Finset ℕ) (X : DAOperations m k S 0 0 ∅), (X.Gen → ℕ → ℚ)) =
            ⟨_, _, _, (minimum m k c S).box X, fun g t => p g.1.1 (strandAt D i i t) + a g.1.2 t⟩ by
    obtain ⟨p, hp, h⟩ := this h
    exact ⟨p, hp, by simpa using h⟩
  intro m' k' S' X' a' h
  cases h with
  | minimum hX' hc' hp =>
    obtain rfl := hc.2.2.symm.trans hc'.2.2
    cases upperProduct_unique hX hX'
    exact ⟨_, hp, rfl⟩
  | positive _ hc' | negative _ hc' | maximum _ hc' => cases hc.2.1.symm.trans hc'.2.1

/-- **The last line of the curl**: the three generators have the Alexander gradings zero, one and
one, and the last two cancel. -/
theorem curl_gradings {a : ((minimum 4 2 2 _).box belowPositive).Gen → ℕ → ℚ}
    (h : IsUpperProduct curlDiagram 4 false 4 ((minimum 4 2 2 _).box belowPositive) a) :
    a ⟨(kept _, east), Subtype.ext (by decide)⟩ 1 = 0 ∧
      a ⟨(first _, south), Subtype.ext (by decide)⟩ 1 = 1 ∧
        a ⟨(second _, south), Subtype.ext (by decide)⟩ 1 = 1 := by
  have hX := (isUpperProduct_belowCrossing false 4).1
  obtain ⟨h1, h2, -⟩ := selfCrossing_gradings hX
  obtain ⟨-, h0⟩ := strandAt_curl (.inl rfl)
  obtain ⟨p, hp, rfl⟩ := grading_minimum h ⟨by decide, by decide, by decide⟩ hX
  obtain ⟨h3, h4, h5⟩ := minimum_gradings (by decide) (by decide) (by decide)
    ((h0 2 (by decide)).trans (h0 3 (by decide)).symm) hp (strandAt curlDiagram 4 4 1)
  rw [if_pos (h0 2 (by decide))] at h4 h5
  exact ⟨(congrArg₂ (· + ·) h3 h1).trans (by norm_num),
    (congrArg₂ (· + ·) h4 h2).trans (by norm_num), (congrArg₂ (· + ·) h5 h2).trans (by norm_num)⟩

/-- The Maslov grading of the algebra is not positive. -/
theorem maslov_nonpos (p : PureElement m k S) : p.maslov ≤ 0 := by
  have h : (p.gens.card : ℤ) ≤ ∑ t ∈ S ∩ Finset.Icc 1 m, (p.totalWeight t : ℤ) := by
    calc (p.gens.card : ℤ) = ∑ t ∈ p.gens, (1 : ℤ) := by simp
      _ ≤ ∑ t ∈ p.gens, (p.totalWeight t : ℤ) := Finset.sum_le_sum fun t ht => by
          simp only [PureElement.totalWeight, if_pos ht]; push_cast; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg p.gens_subset fun t _ _ => by positivity
  unfold PureElement.maslov
  omega

open Classical in
/-- **The gradings on the strands are kept**: if the generators of `X` have one Maslov grading, each
of them has a partner in every equivalent `Y` with the same grading on all strands. -/
theorem exists_grading_eq (hX : ∀ x y, X.maslov x = X.maslov y)
    (h : StrandHomotopyEquivalent D i X Y a b) (x : X.Gen) :
    ∃ y, ∀ t ∈ Finset.Icc 1 m, a x t = b y t := by
  obtain ⟨-, -, f, g, h, -, ⟨-, hf, -⟩, -, ⟨hh, -, hfg⟩, -⟩ := h
  have h0 : ∀ x y, h x [] y = 0 := by
    refine fun x y => toFinsupp.injective (Finsupp.ext fun p => by_contra fun hp => ?_)
    have h1 := (hh x [] y p hp).2.2.1
    have h2 := maslov_nonpos p
    simp [hX x y] at h1
    omega
  have hd : h.differential x [] x = 0 := by simp [DAMaps.differential, DAMaps.comp, h0]
  have h1 := congrFun (congrFun (congrFun hfg x) []) x
  have h2 : (f.comp g) x [] x = basisElem (PureElement.idem (X.left x)) := by
    rw [sub_eq_zero.1 (h1.trans hd), DAMaps.id, if_pos ⟨rfl, rfl⟩]
  have h3 : coeff (∑ y, f x [] y * g y [] x) (PureElement.idem (X.left x)) ≠ 0 := by
    rw [← show (f.comp g) x [] x = ∑ y, f x [] y * g y [] x by simp [DAMaps.comp], h2]
    simp [coeff_eq]
  rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at h3
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  obtain ⟨p, q, hp, -, hpq⟩ := exists_mul_of_coeff_ne_zero hy
  refine ⟨y, fun s hs => (hf x [] y p hp s hs).trans ?_⟩
  have hw : ∀ t, p.totalWeight t = 0 := fun t => by
    have := PureElement.totalWeight_mul hpq t
    rw [(PureElement.idem_gradings (X.left x)).2.2 t] at this
    omega
  simp [hw]

/-- **An equivalence that does not keep the strands**: the two maxima of the curl are homotopy
equivalent to themselves, but not if one of them has another grading, the same for all
generators. -/
theorem twoMaxima_equivalent (a : ℕ → ℚ) : DAHomotopyEquivalent twoMaxima twoMaxima ∧
    (StrandHomotopyEquivalent curlDiagram 2 twoMaxima twoMaxima (fun _ => a) 0 →
      ∀ t ∈ Finset.Icc 1 4, a t = 0) :=
  ⟨.refl (twoMaxima_spec (r := true) (i := 2) (.inl rfl : curlDiagram = _ ∨ _)).2.1, fun h t ht =>
    let ⟨_, hy⟩ := exists_grading_eq (fun _ _ => rfl) h (maximaGen 1 (.inl rfl))
    hy t ht⟩

end Examples

/-! ### Weights -/

section Weights

open KauffmanStateSanity Strands

/-- Above the line below its two maxima the curl has two strands, one inside the other. -/
theorem strandAt_maxima : strandAt curlDiagram 2 2 4 = strandAt curlDiagram 2 2 1 ∧
    strandAt curlDiagram 2 2 3 = strandAt curlDiagram 2 2 2 ∧
      strandAt curlDiagram 2 2 2 ≠ strandAt curlDiagram 2 2 1 := by
  refine ⟨?_, (strandAt_through (j := 1) (by decide) (x := (false, 2)) (y := (false, 1)) rfl), ?_⟩
  · exact (strandAt_through (j := 1) (by decide) (x := (false, 3)) (y := (true, 1)) rfl).trans
      ((strandAt_through (j := 0) (by decide) (x := (false, 1)) (y := (false, 0)) rfl).trans
        (strandAt_through (j := 1) (by decide) (x := (true, 0)) (y := (false, 0)) rfl))
  · intro h
    have hc := congrArg (Quot.lift (fun p : ℕ × ℕ =>
      decide (p ∈ [(2, 1), (1, 1), (1, 2), (2, 4)])) ?_) h
    · exact Bool.noConfusion hc
    · rintro p q ⟨j, hj, ⟨b, n⟩, rfl, rfl⟩
      by_cases hn : simpleEnds (Sliced.layer curlDiagram.word j) b ≤ n
      · rw [simpleThrough_of_le _ _ hn]
      · push Not at hn
        interval_cases j <;> cases b <;>
          simp [curlDiagram, Sliced.layer, simpleEnds, Elementary.ends] at hn <;>
          (try interval_cases n) <;> decide

/-- The element `U_t` of the algebra of this line, on the intervals `1` and `3`. -/
def weightAt {t : ℕ} (ht : t ∈ Finset.Icc 1 4) : PureElement 4 2 {1, 2} :=
  pointWeight {1, 2} ⟨{1, 3}, by decide⟩ ht (by fin_cases ht <;> decide)

/-- **Weights count on their own strand**, at both of its ends, and negatively at upward points: the
gradings to which a type D structure with one arrow is adapted, on the line below the two maxima of
the curl. -/
theorem arrow_equivalent_iff {t : ℕ} (ht : t ∈ Finset.Icc 1 4) (a : Bool → ℕ → ℚ) :
    StrandHomotopyEquivalent curlDiagram 2 (typeDArrow (weightAt ht)) (typeDArrow (weightAt ht))
      a a ↔ (∀ g, a g 4 = a g 1 ∧ a g 3 = a g 2) ∧ a true 1 + a true 2 = 0 ∧
        a false 1 = a true 1 + (if t = 1 then -1 else if t = 4 then 1 else 0) ∧
          a false 2 = a true 2 + if t = 2 then -1 else if t = 3 then 1 else 0 := by
  obtain ⟨h4, h3, h2⟩ := strandAt_maxima
  have hsum : ∀ f : ℕ → ℚ, ∑ s ∈ Finset.Icc 1 4, f s = f 1 + f 2 + f 3 + f 4 := fun f => by
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [add_assoc]
  constructor
  · rintro ⟨⟨-, -, hk, ha⟩, -⟩
    have hc := hk false [] true (weightAt ht) (by simp [coeff, basisElem])
    have h := fun g => And.intro ((ha g).2 4 (by decide) 1 (by decide) h4)
      ((ha g).2 3 (by decide) 2 (by decide) h3)
    refine ⟨h, ?_, ?_, ?_⟩
    · have h0 := (ha true).1
      rw [hsum, (h true).1, (h true).2] at h0
      simp only [if_true] at h0
      linarith
    · rw [hc 1 (by decide), Finset.sum_filter, hsum]
      fin_cases ht <;> simp [h4, h3, h2, PureElement.totalWeight, weightAt, pointWeight]
    · rw [hc 2 (by decide), Finset.sum_filter, hsum]
      fin_cases ht <;> simp [h4, h3, h2.symm, PureElement.totalWeight, weightAt, pointWeight]
  · rintro ⟨h, h0, h1, h2'⟩
    refine strandHomotopyEquivalent_refl ⟨⟨by decide, rfl, by decide⟩,
      typeDArrow_isDABimodule (by simp [differential, weightAt, pointWeight]),
        fun x as y p hp s hs => ?_, fun x => ⟨?_, fun s hs u hu hsu => ?_⟩⟩
    · rcases typeDArrow_coeff hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [Finset.sum_filter, hsum]
        fin_cases hs <;> fin_cases ht <;> simp [h4, h3, h2, h2.symm, (h _).1, (h _).2, h1, h2',
          PureElement.totalWeight, weightAt, pointWeight]
      · simp [(PureElement.idem_gradings _).2.2]
    · rw [hsum, (h x).1, (h x).2]
      cases x
      · rw [h1, h2', eq_neg_of_add_eq_zero_left h0]
        fin_cases ht <;> simp [PureElement.alexander, hsum, PureElement.totalWeight, weightAt,
          pointWeight] <;> ring
      · simp only [if_true]
        linarith
    · fin_cases hs <;> fin_cases hu <;>
        first
        | simp [(h x).1, (h x).2]; done
        | simp [h4, h3, h2, h2.symm] at hsu

/-- **Below the maximum of a circle there is one strand**, so the only grading to which a type D
structure is adapted there is its Alexander grading. -/
theorem circle_equivalent_iff {X : DAOperations 2 1 {1} 0 0 ∅} {a : X.Gen → ℕ → ℚ} :
    StrandHomotopyEquivalent circle 1 X X a a ↔
      X.IsDABimodule ∧ ∀ x, ∀ t ∈ Finset.Icc 1 2, a x t = X.alexander x := by
  classical
  have he : strandAt circle 1 1 2 = strandAt circle 1 1 1 :=
    strandAt_through (j := 0) (by decide) (x := (false, 1)) (y := (false, 0)) rfl
  have he' : ∀ t ∈ Finset.Icc 1 2, strandAt circle 1 1 t = strandAt circle 1 1 1 := fun t ht => by
    fin_cases ht
    exacts [rfl, he]
  have hsum : ∀ f : ℕ → ℚ, ∑ t ∈ Finset.Icc 1 2, f t = f 1 + f 2 := fun f => by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  constructor
  · rintro ⟨⟨-, hX, -, ha⟩, -⟩
    have h := fun x => (ha x).2 2 (by decide) 1 (by decide) he
    refine ⟨hX, fun x t ht => ?_⟩
    rw [(ha x).1, hsum, h]
    fin_cases ht
    · ring
    · exact (h x).trans (by ring)
  · rintro ⟨hX, ha⟩
    refine strandHomotopyEquivalent_refl ⟨⟨rfl, rfl, by decide⟩, hX, fun x as y c hc t ht => ?_,
      fun x => ⟨?_, fun t ht u hu _ => (ha x t ht).trans (ha x u hu).symm⟩⟩
    · have h := hX.alexander_op x as y c hc
      have h0 : (as.map PureElement.alexander).sum = 0 :=
        List.sum_eq_zero fun r hr => by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
          simp [PureElement.alexander]
      rw [h0, add_zero] at h
      rw [ha x t ht, ha y t ht, ← h, add_comm, Finset.filter_true_of_mem fun u hu =>
        (he' u hu).trans (he' t ht).symm]
      rfl
    · rw [hsum, ha x 1 (by decide), ha x 2 (by decide)]
      ring

end Weights

/-! ### Filtered complexes at `v = 1` -/

section Filtered

open FurtherNotions FurtherNotions.FilteredHomotopyType
open VHomologySanity (arrow point)

variable {w : ℚ} {C C' : BigradedVComplex w}

/-- **Filtered and bigraded**: complexes whose Alexander gradings are multiples of the degree of `v`
are equivalent at `v = 1` exactly if they are so over `F[v]`. -/
theorem equivalentAtOne_iff (hw : 0 < w) (hC : C.IsComplex) (hC' : C'.IsComplex)
    (hA : ∀ g, ∃ z : ℤ, C.alexander g = z * w) (hA' : ∀ g, ∃ z : ℤ, C'.alexander g = z * w) :
    FilteredEquivalentAtOne C C' ↔ BigradedHomotopyEquivalent C C' :=
  (homotopyEquivalent_iff hw hC hC' hA hA').symm

/-- **The filtration is kept**: two generators joined by an arrow cancel at `v = 1`, but the
filtered complex is contractible only if the arrow keeps the level. -/
theorem arrow_contractible_iff (n : ℕ) :
    FilteredEquivalentAtOne (arrow (1 / 2) n) (BigradedVComplex.zero (1 / 2)) ↔ n = 0 := by
  refine (equivalentAtOne_iff (C' := .zero _) (by norm_num)
    (HomotopyEquivalenceSanity.isComplex_arrow _ n) ⟨fun g => g.elim, fun g => g.elim⟩
      (fun (g : Fin 2) => ?_) fun g => g.elim).trans
        (HomotopyEquivalenceSanity.arrow_contractible_iff _ n)
  fin_cases g
  · exact ⟨n, by simp⟩
  · exact ⟨0, by simp⟩

/-- **Both gradings are kept**: complexes with one generator are equivalent exactly if the
generators have the same bidegree. -/
theorem point_iff (d d' s s' : ℤ) :
    FilteredEquivalentAtOne (point 1 d s) (point 1 d' s') ↔ d = d' ∧ s = s' := by
  refine (equivalentAtOne_iff one_pos (HomotopyEquivalenceSanity.isComplex_point _ d s)
    (HomotopyEquivalenceSanity.isComplex_point _ d' s') (fun _ => ⟨s, by simp⟩)
    fun _ => ⟨s', by simp⟩).trans ?_
  rw [HomotopyEquivalenceSanity.point_iff, Int.cast_inj]

/-- The circle and the curl, two diagrams of the unknot, have equivalent complexes. -/
theorem circle_curl : FilteredEquivalentAtOne KauffmanStateSanity.circle.vComplex
    ComplexSanity.curl.vComplex :=
  have h := bigradedHomotopyEquivalent_iff.1 HomotopyEquivalenceSanity.circle_curl
  (equivalentAtOne_iff (by norm_num) h.1 h.2.1
    (fun g => ⟨0, (ComplexSanity.circle_gen.2 g).2.1.trans (by simp)⟩)
    fun g => ⟨0, (ComplexSanity.curl_gen.2.2 g).2.2.trans (by simp)⟩).2
      HomotopyEquivalenceSanity.circle_curl

/-- **The filtration tells the trefoil from the unknot**, though both complexes have homology of
dimension one at `v = 1`: that of the trefoil has a cycle of Alexander grading `-1` that bounds only
on a higher level. -/
theorem not_circle_trefoil : ¬ FilteredEquivalentAtOne KauffmanStateSanity.circle.vComplex
    PlatTrefoil.diagram.vComplex := by
  rintro ⟨-, -, φ, ψ, -, H, -, -, -, -, -, hψ, -, hH, -, -, -, h⟩
  obtain ⟨a, b, c, -, -, ⟨-, -, hb⟩, ⟨-, -, hc⟩, -, hd⟩ := ComplexSanity.platTrefoil_vComplex
  have hlevel : ∀ x ∈ levelAtOne PlatTrefoil.diagram.vComplex (fun _ => -1),
      differentialAtOne PlatTrefoil.diagram.vComplex x = 0 := fun x hx => by
    refine (Finsupp.linearCombination_apply _ _).trans (Finset.sum_eq_zero fun g hg => ?_)
    have h1 : PlatTrefoil.diagram.vComplex.alexander g ≤ -1 := hx hg
    have h2 : ∀ h, PlatTrefoil.diagram.vComplex.coefficient g h = 0 := fun h => by
      by_contra h3
      rw [(hd g h h3).1, hb] at h1
      norm_num at h1
    simp [h2]
  have hc1 : Finsupp.single c 1 ∈ levelAtOne PlatTrefoil.diagram.vComplex (fun _ => -1) :=
    Finsupp.single_mem_supported _ _ hc.le
  have h0 : ψ (Finsupp.single c 1) = 0 := by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun g hg => ?_)
    have h2 : KauffmanStateSanity.circle.vComplex.alexander g ≤ -1 := hψ _ _ hc1 hg
    rw [show KauffmanStateSanity.circle.vComplex.alexander g = 0 from
      (ComplexSanity.circle_gen.2 g).2.1] at h2
    norm_num at h2
  have h1 := LinearMap.congr_fun h (Finsupp.single c 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, h0,
    map_zero, hlevel _ hc1, hlevel _ (hH _ _ hc1), add_zero, zero_sub] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 (neg_eq_zero.1 h1.symm))

/-- The two generators of an arrow without the arrow. -/
noncomputable abbrev arrowless (w : ℚ) (n : ℕ) : BigradedVComplex w :=
  { arrow w n with coefficient := fun _ _ => 0 }

/-- **Every arrow counts at `v = 1`**, whatever its power of `v`: a complex with one arrow is not
equivalent to the complex with the same generators and no arrow. -/
theorem arrow_not_equivalent (w : ℚ) (n : ℕ) :
    ¬ FilteredEquivalentAtOne (arrow w n) (arrowless w n) := by
  rintro ⟨-, -, φ, ψ, -, H', -, -, -, -, -, -, -, -, hφ, hψ, -, h⟩
  have h0 : differentialAtOne (arrowless w n) = 0 :=
    Finsupp.lhom_ext fun g x => by simp [differentialAtOne]
  have hd : ∀ x : Fin 2 →₀ MvPolynomial (Fin 0) (ZMod 2),
      differentialAtOne (arrow w n) x = Finsupp.single (1 : Fin 2) (x 0) := fun x => by
    refine (Finsupp.linearCombination_apply _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ g : Fin 2, _ = _
    refine Finsupp.ext fun (g : Fin 2) => ?_
    fin_cases g <;> simp
  rw [h0] at h hφ hψ
  have h1 : φ (Finsupp.single (1 : Fin 2) 1) = 0 := by
    have := LinearMap.congr_fun hφ (Finsupp.single (0 : Fin 2) 1)
    simpa [hd] using this
  have h2 : ∀ x, φ (ψ x) = 0 := fun x => by
    have h3 : (ψ x : Fin 2 →₀ _) 0 = 0 := by
      have := LinearMap.congr_fun hψ x
      simpa [hd] using this.symm
    have h4 : ψ x = (ψ x : Fin 2 →₀ _) 1 • Finsupp.single (1 : Fin 2) 1 :=
      Finsupp.ext fun (g : Fin 2) => by fin_cases g <;> simp [h3]
    rw [h4, map_smul, h1, smul_zero]
  have h3 := LinearMap.congr_fun h (Finsupp.single (0 : Fin 2) 1)
  simp [h2] at h3

end Filtered

end UpperDiagramSanity

end ComparisonTheorems.IteratedProduct
