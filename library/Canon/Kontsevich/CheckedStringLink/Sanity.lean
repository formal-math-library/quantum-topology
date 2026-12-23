/-
Tests for the parallels of `ν` and the normalised integral of a string link.
-/
import Canon.Kontsevich.CheckedStringLink
import Canon.Kontsevich.StringLink.Sanity
import Canon.Jacobi.ParallelStrands.Sanity
import Canon.Lemmas.Jacobi.OneComponent
import Canon.Lemmas.Tangle.Morse
import Canon.Tangle.StringLink
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the normalised integral of a string link

* The parallels of `ν` begin with `1` and have no term of degree one; a single parallel, closed
  up, is `ν`, whose term of degree two is `1/24` times two chords side by side minus two crossing
  chords, and is not zero.
* Two parallels of `ν` have mixed terms: they are not one copy of `ν` on each strand.
* `Ž(T)` begins with `1` and has the term of degree one of `Z(T)`; so it tells the framings apart.
* For the straight strand with framing zero `Ž`, closed up, has in degree two twice the term of
  `ν`: one copy for the closing strand and one for the strand itself.
* In degree two it gets a copy of `ν` on every strand of any pure tangle, so on each of two straight
  strands.
* On a pure tangle of the source's kind, the straight strand in a box of width one, it is the
  integral of the closed-up unknot times `ν`.
* The full twist of two strands is a Morse string link; on it `Ž` is `1 - t` up to degree one,
  `t` the chord between the strands, with the terms `t² / 2`, `Δν` and one `ν` on each strand in
  degree two, so it differs from `Ž` of the straight strands.
* The S-shaped strand, a long knot with a maximum that is a straight strand up to isotopy, has
  the value of the straight strand in degree two.
-/

namespace Kontsevich.CheckedStringLinkSanity

open Jacobi TangleSpace SmallDiagram stringLinkIntegral

noncomputable section

variable {m : ℕ}

/-- The closed class of two chords side by side minus two crossing chords. -/
def chordDifference : ClosedSpace ℂ :=
  of ℂ (fun _ : Unit => SiteKind.circle) parallelChords -
    of ℂ (fun _ : Unit => SiteKind.circle) crossedChords

/-- Closing up a strand of one component. -/
def closeStrand : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval) →ₗ[ℂ] ClosedSpace ℂ :=
  closeUp ℂ (fun _ : Fin 1 => SiteKind.interval) (Or.inl rfl)

/-- Property. The parallels of `ν` begin with the empty diagram and have no term of degree
one. -/
theorem parallelNu_zero_one (m : ℕ) :
    GradedCompletion.component _ 0 (parallelNu m) = 1 ∧
      GradedCompletion.component _ 1 (parallelNu m) = 0 := by
  constructor
  · rw [parallelNu, GradedCompletion.component_mk]
    change parallelStrands ℂ m (checkedStringLinkIntegral.lineNu 0) = 1
    rw [checkedStringLinkIntegral.lineNu, StringLinkSanity.humpPower_apply_zero]
    refine (congrArg _ (connSum_empty_left ℂ _ () _ _)).trans ?_
    exact ParallelStrandsSanity.parallelStrands_empty ℂ m
  · rw [parallelNu, GradedCompletion.component_mk]
    change parallelStrands ℂ m (checkedStringLinkIntegral.lineNu 1) = 0
    rw [checkedStringLinkIntegral.lineNu, StringLinkSanity.humpPower_apply_one]
    simp

/-- Property. One parallel of `ν`, closed up, is `ν`. -/
theorem closeStrand_parallelNu (d : ℕ) :
    closeStrand (GradedCompletion.component _ d (parallelNu 1)) = humpPower 1 d := by
  have key : ∀ x : ClosedSpace ℂ, closeStrand (parallelStrands ℂ 1
      (connSum ℂ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl) x
        (of ℂ _ (TangleDiagram.empty Unit)))) = x := by
    intro x
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      rw [connSum_of_of, ParallelStrandsSanity.parallelStrands_one, closeStrand, closeUp_of]
      refine of_iso (TangleDiagram.Iso.of_pair (D := D)
        (E := (ParallelStrandsSanity.onOneStrand
          (TangleDiagram.unionAt () D (TangleDiagram.empty Unit))).closeUp)
        (Equiv.sumEmpty D.V Empty).symm (Equiv.sumEmpty D.L Empty).symm (fun z => ?_) (fun t => ?_))
      · rcases z with ⟨v, j⟩ | l
        · exact ((congrArg _ (show _ = Diagram.sumEquiv D.V Empty D.L Empty
              (Sum.inl (Sum.inl (v, j))) from rfl)).trans
            (TangleDiagram.unionAt_pair_inl () D (TangleDiagram.empty Unit) _)).trans
            (by rcases D.graph.pair (Sum.inl (v, j)) with ⟨w, i⟩ | l <;> rfl)
        · exact ((congrArg _ (show _ = Diagram.sumEquiv D.V Empty D.L Empty
              (Sum.inl (Sum.inr l)) from rfl)).trans
            (TangleDiagram.unionAt_pair_inl () D (TangleDiagram.empty Unit) _)).trans
            (by rcases D.graph.pair (Sum.inr l) with ⟨w, i⟩ | l' <;> rfl)
      · exact SiteKind.SameLegs.of_eq _
          ((TangleDiagram.unionAt_legs_self () D (TangleDiagram.empty Unit)).trans
            (List.append_nil _))
    | hadd x y hx hy => simp [hx, hy]
    | hsmul r x hx => simp [hx]
  rw [parallelNu, GradedCompletion.component_mk]
  exact key _

/-- Value. One parallel of `ν` has, closed up, the term of degree two `1/24` times two chords
side by side minus two crossing chords, and this is not zero. -/
theorem parallelNu_one_two :
    closeStrand (GradedCompletion.component _ 2 (parallelNu 1)) = (1 / 24 : ℂ) • chordDifference ∧
      GradedCompletion.component _ 2 (parallelNu 1) ≠ 0 := by
  have h : closeStrand (GradedCompletion.component _ 2 (parallelNu 1)) =
      (1 / 24 : ℂ) • chordDifference := by
    rw [closeStrand_parallelNu, StringLinkSanity.humpPower_one_two, chordDifference]
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, map_zero] at h
  exact smul_ne_zero (by norm_num : (1 / 24 : ℂ) ≠ 0)
    (of_parallelChords_sub_of_crossedChords_ne_zero ℂ) h.symm

/-- The weight of the cross product on two strands, at the entries `(0, 1)` of both. -/
def mixedWeight : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval) →ₗ[ℂ] ℂ :=
  so3Strands ℂ (fun _ => 0) (fun _ => 1)

/-- The chord of the leg `l` of two chords with four legs. -/
def chordEdge (c : Fin 4 → Fin 2) : HalfEdge (Empty ⊕ Empty) (Fin 4 ⊕ Empty) → Fin 2
  | Sum.inl (v, _) => v.elim (fun e => e.elim) (fun e => e.elim)
  | Sum.inr (Sum.inl l) => c l
  | Sum.inr (Sum.inr e) => e.elim

/-- The weight of the two parallels of a chord diagram with two chords, as a sum over the lifts
of the legs and the colours of the chords. -/
theorem mixedWeight_parallel (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l)
    (c : Fin 4 → Fin 2) (hc : Function.Surjective c)
    (hσ : ∀ x y, c x = c y ↔ y = x ∨ y = σ x) :
    mixedWeight (parallelStrands ℂ 2 (connSum ℂ (fun _ : Unit => SiteKind.interval) ()
      (Or.inl rfl) (of ℂ _ (chords σ h h')) (of ℂ _ (TangleDiagram.empty Unit)))) =
      ((∑ f : Fin 4 → Fin 2, ∑ k : Fin 2 → Fin 3, ∏ s : Fin 2,
        so3Entry ℤ 0 1 (([0, 1, 2, 3].filter fun l => f l = s).map fun l => k (c l)) : ℤ) : ℂ) := by
  rw [connSum_of_of, ParallelStrandsSanity.parallelStrands_of, map_sum, Int.cast_sum]
  let e : (Fin 4 → Fin 2) ≃ (Fin 4 ⊕ Empty → Fin 2) :=
    Equiv.arrowCongr (Equiv.sumEmpty (Fin 4) Empty).symm (Equiv.refl _)
  refine (Fintype.sum_equiv e _ _ fun f => ?_).symm
  rw [mixedWeight, so3Strands_of_intCast]
  congr 1
  refine ((TangleDiagram.so3Sum_eq_sum_comp _ _ (chordEdge c) (fun x => ?_) ?_).trans
    (Finset.sum_congr rfl fun k _ => ?_)).symm
  · obtain ⟨l, rfl⟩ := hc x
    exact ⟨Sum.inr (Sum.inl l), rfl⟩
  · rintro (⟨v, _⟩ | l | l) (⟨w, _⟩ | m | m)
    all_goals first
      | exact v.elim (fun e => e.elim) (fun e => e.elim)
      | exact w.elim (fun e => e.elim) (fun e => e.elim)
      | exact l.elim
      | exact m.elim
      | skip
    refine (hσ l m).trans (or_congr ?_ ?_)
    · exact ⟨fun e => congrArg (fun z => Sum.inr (Sum.inl z)) e,
        fun e => Sum.inl.inj (Sum.inr.inj e)⟩
    · change _ ↔ Sum.inr (Sum.inl m) = Sum.inr (Sum.inl (σ l))
      exact ⟨fun e => congrArg (fun z => Sum.inr (Sum.inl z)) e,
        fun e => Sum.inl.inj (Sum.inr.inj e)⟩
  · refine (mul_comm _ _).trans ?_
    refine (congrArg (_ * ·) (Finset.prod_eq_one fun v _ =>
      v.elim (fun e => e.elim) fun e => e.elim)).trans ((mul_one _).trans ?_)
    refine Finset.prod_congr rfl fun s _ => congrArg _ ?_
    change List.map _ (([(0 : Fin 4), 1, 2, 3].map Sum.inl ++ ([] : List Empty).map Sum.inr).filter
      fun l => e f l = s) = _
    rw [List.map_nil, List.append_nil, List.filter_map]
    refine List.map_map.trans ?_
    rfl

/-- Value. The two parallels of `ν` have mixed terms: on them the weight of the cross product is
`-1/12` in degree two, and it is zero on `ν` read on either strand alone. -/
theorem parallelNu_two_mixed :
    mixedWeight (GradedCompletion.component _ 2 (parallelNu 2)) = -1 / 12 := by
  rw [parallelNu, GradedCompletion.component_mk]
  change mixedWeight (parallelStrands ℂ 2 (checkedStringLinkIntegral.lineNu 2)) = _
  rw [checkedStringLinkIntegral.lineNu, StringLinkSanity.humpPower_one_two]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
  rw [parallelChords, crossedChords,
    mixedWeight_parallel _ _ _ ![0, 0, 1, 1] (by decide) (by decide),
    mixedWeight_parallel _ _ _ ![0, 1, 0, 1] (by decide) (by decide), ← Int.cast_sub]
  rw [show (∑ f : Fin 4 → Fin 2, ∑ k : Fin 2 → Fin 3, ∏ s : Fin 2,
        so3Entry ℤ 0 1 (([0, 1, 2, 3].filter fun l => f l = s).map fun l => k (![0, 0, 1, 1] l))) -
      (∑ f : Fin 4 → Fin 2, ∑ k : Fin 2 → Fin 3, ∏ s : Fin 2,
        so3Entry ℤ 0 1 (([0, 1, 2, 3].filter fun l => f l = s).map fun l => k (![0, 1, 0, 1] l))) =
      -2 by decide +kernel]
  norm_num

theorem component_integral (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    GradedCompletion.component _ d (stringLinkIntegral T w) = term T w d :=
  StringLinkSanity.coeff_stringLinkIntegral T w d

theorem foldr_normalize (l : List (Fin m))
    (f : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    l.foldr (fun i y => stringLinkIntegral.normalize i 1 y) f 0 = f 0 ∧
      l.foldr (fun i y => stringLinkIntegral.normalize i 1 y) f 1 = f 1 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rw [List.foldr_cons, StringLinkSanity.normalize_apply_zero,
      StringLinkSanity.normalize_apply_one]
    exact ih

theorem component_mul_zero (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion.component _ 0 (parallelNu m * stringLinkIntegral T w) = 1 := by
  rw [GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    (parallelNu_zero_one m).1, component_integral, StringLinkSanity.term_zero, one_mul]

/-- Property. `Ž(T)` begins with `1` and has the term of degree one of `Z(T)`. -/
theorem component_zero_one (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion.component _ 0 (checkedStringLinkIntegral T w) = 1 ∧
      GradedCompletion.component _ 1 (checkedStringLinkIntegral T w) =
        GradedCompletion.component _ 1 (stringLinkIntegral T w) := by
  have h1 : GradedCompletion.component _ 1 (parallelNu m * stringLinkIntegral T w) =
      GradedCompletion.component _ 1 (stringLinkIntegral T w) := by
    rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [zero_add]
    rw [(parallelNu_zero_one m).1, (parallelNu_zero_one m).2, zero_mul, one_mul, add_zero]
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk, GradedCompletion.component_mk]
  exact ⟨(foldr_normalize _ _).1.trans (component_mul_zero T w), (foldr_normalize _ _).2.trans h1⟩

/-- Property. On any number of strands `Ž(T)` has in degree two the term of `Δν · Z(T)` and, in
addition, the term of `ν` on every strand. -/
theorem component_two (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion.component _ 2 (checkedStringLinkIntegral T w) =
      GradedCompletion.component _ 2 (parallelNu m * stringLinkIntegral T w) +
        ∑ i, connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) (humpPower 1 2) 1 := by
  have key (l : List (Fin m)) (f : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
      (hf : f 0 = 1) : l.foldr (fun i y => stringLinkIntegral.normalize i 1 y) f 2 = f 2 +
        (l.map fun i => connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
          (humpPower 1 2) 1).sum := by
    induction l with
    | nil => exact (add_zero _).symm
    | cons i l ih =>
      rw [List.foldr_cons, StringLinkSanity.normalize_apply_two, ih, (foldr_normalize l f).1, hf,
        List.map_cons, List.sum_cons, add_assoc, add_comm (List.sum _)]
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk, Fin.sum_univ_def]
  exact key _ _ (component_mul_zero T w)

/-- Non-example. Different framing numbers give different series. -/
theorem injective (T : TangleB m 0) : Function.Injective (checkedStringLinkIntegral T) :=
  fun w w' h => StringLinkSanity.term_one_injective T (by
    rw [← component_integral T w, ← component_integral,
      ← (component_zero_one T w).2, ← (component_zero_one T w').2, h])

/-- Example. For the straight strand with framing zero `Ž`, closed up, has in degree two twice
the term of `ν`; in particular it is not `Z`, which is `1`. -/
theorem verticalStrand_two (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin 1 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) :
    closeStrand (GradedCompletion.component _ 2
        (checkedStringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0)) =
        (1 / 12 : ℂ) • chordDifference ∧
      checkedStringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0 ≠
        stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0 := by
  have h2 : closeStrand (GradedCompletion.component _ 2
      (checkedStringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0)) =
      (1 / 12 : ℂ) • chordDifference := by
    simp only [checkedStringLinkIntegral, GradedCompletion.component_mk,
      StringLinkSanity.stringLinkIntegral_verticalStrands, mul_one]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons,
      List.foldr_nil]
    rw [StringLinkSanity.normalize_apply_two, map_add, closeStrand_parallelNu, (parallelNu_zero_one 1).1]
    have hc : ∀ x : ClosedSpace ℂ, closeStrand
        (connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) x 1) = x :=
      closeUp_connSum_empty ℂ _ (Or.inl rfl)
    rw [hc, StringLinkSanity.humpPower_one_two, chordDifference, ← add_smul]
    norm_num
  refine ⟨h2, fun e => ?_⟩
  rw [e, StringLinkSanity.stringLinkIntegral_verticalStrands, GradedCompletion.component_one,
    if_neg (by norm_num), map_zero] at h2
  exact smul_ne_zero (by norm_num : (1 / 12 : ℂ) ≠ 0)
    (of_parallelChords_sub_of_crossedChords_ne_zero ℂ) h2.symm

/-- The source's domain. The straight strand in a box of width one is a Morse string link, and on
it `Ž`, closed up, has in degree two the term of `ν ^ 2`, as `Ž` of the closed-up unknot. -/
theorem stringLink_verticalStrand_two (h : ℝ) (hh : 0 < h) (p : Fin 1 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (TangleB.verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p ∧
      (TangleB.verticalStrands 1 h one_pos hh p hp hpw).IsMorse ∧
      closeStrand (GradedCompletion.component _ 2
          (checkedStringLinkIntegral (TangleB.verticalStrands 1 h one_pos hh p hp hpw) 0)) =
        (2 : ℂ) • closeStrand (GradedCompletion.component _ 2 (parallelNu 1)) := by
  refine ⟨⟨rfl, fun i => ?_⟩, TangleB.isMorse_verticalStrands 1 h one_pos hh p hp hpw, ?_⟩
  · constructor <;> rw [TangleB.verticalStrands_arc] <;> simp
  · rw [(verticalStrand_two 1 h one_pos hh p hp hpw).1, parallelNu_one_two.1, smul_smul]
    norm_num

/-- Value. On two straight strands with framing zero `Ž` has in degree two the term of the
parallels of `ν` and, in addition, the term of `ν` on each of the two strands. -/
theorem verticalStrands_two_two (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin 2 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) :
    GradedCompletion.component _ 2
        (checkedStringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0) =
      GradedCompletion.component _ 2 (parallelNu 2) +
        connSum ℂ (fun _ : Fin 2 => SiteKind.interval) 0 (Or.inl rfl) (humpPower 1 2) 1 +
        connSum ℂ (fun _ : Fin 2 => SiteKind.interval) 1 (Or.inl rfl) (humpPower 1 2) 1 := by
  simp only [checkedStringLinkIntegral, GradedCompletion.component_mk,
    StringLinkSanity.stringLinkIntegral_verticalStrands, mul_one, List.finRange_succ,
    List.finRange_zero, List.map_nil, List.map_cons, List.foldr_cons, List.foldr_nil,
    Fin.succ_zero_eq_one, StringLinkSanity.normalize_apply_two,
    StringLinkSanity.normalize_apply_zero, (parallelNu_zero_one 2).1]
  abel

/-- The chord `t` from the first to the second of two strands. -/
abbrev chordBetween : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval) :=
  ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool))

/-- A pure tangle that is not trivial: on the full twist of two strands, a Morse string link,
`Ž` is `1 - t` up to degree one and has `t² / 2 + Δν + ν₀ + ν₁` in degree two. -/
theorem fullTwist_values (h : ℝ) (hh : 0 < h) :
    (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsMorse ∧
      (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] ∧
      GradedCompletion.component _ 1
          (checkedStringLinkIntegral (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0) =
        -chordBetween ∧
      GradedCompletion.component _ 2
          (checkedStringLinkIntegral (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0) =
        (1 / 2 : ℂ) • (chordBetween * chordBetween) + GradedCompletion.component _ 2 (parallelNu 2) +
          connSum ℂ (fun _ : Fin 2 => SiteKind.interval) 0 (Or.inl rfl) (humpPower 1 2) 1 +
          connSum ℂ (fun _ : Fin 2 => SiteKind.interval) 1 (Or.inl rfl) (humpPower 1 2) 1 := by
  obtain ⟨hM, hS, h0, h1, h2⟩ := StringLinkSanity.isMorse_fullTwist h hh
  refine ⟨hM, hS, ?_, ?_⟩
  · rw [(component_zero_one _ _).2, component_integral, h1]
  have e : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  simp only [checkedStringLinkIntegral, GradedCompletion.component_mk, List.finRange_succ,
    List.finRange_zero, List.map_nil, List.map_cons, List.foldr_cons, List.foldr_nil,
    Fin.succ_zero_eq_one, StringLinkSanity.normalize_apply_two,
    StringLinkSanity.normalize_apply_zero, GradedCompletion.component_mul, e,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_integral, h0,
    (parallelNu_zero_one 2).1, mul_one]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2, (parallelNu_zero_one 2).1, (parallelNu_zero_one 2).2, one_mul, zero_mul, zero_add,
    mul_one]
  simp only [chordBetween]
  abel

/-- Non-example: the full twist does not have the series of the straight strands. -/
theorem fullTwist_ne_verticalStrands (h : ℝ) (hh : 0 < h) (p : Fin 2 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    checkedStringLinkIntegral (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0 ≠
      checkedStringLinkIntegral (TangleB.verticalStrands 1 h one_pos hh p hp hpw) 0 := fun e => by
  have h1 := (fullTwist_values h hh).2.2.1
  rw [e, (component_zero_one _ _).2, StringLinkSanity.stringLinkIntegral_verticalStrands,
    GradedCompletion.component_one, if_neg one_ne_zero] at h1
  exact StringLinkSanity.ofFeet_ne_zero StringLinkSanity.isFeetCode_chord (neg_eq_zero.mp h1.symm)

/-- A long knot with a maximum: on the S-shaped string link, a straight strand up to isotopy, `Ž`,
closed up, has in degree two the value of the straight strand. -/
theorem humpKnot_two (h : ℝ) (hh : 0 < h) :
    (TangleB.humpKnot h hh).IsStringLink ![1 / 2] ∧
      closeStrand (GradedCompletion.component _ 2
          (checkedStringLinkIntegral (TangleB.humpKnot h hh) 0)) =
        (1 / 12 : ℂ) • chordDifference := by
  refine ⟨(StringLinkSanity.isStringLink_humpKnot h hh).1, ?_⟩
  have e : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hc : ∀ x : ClosedSpace ℂ, closeStrand
      (connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl) x 1) = x :=
    closeUp_connSum_empty ℂ _ (Or.inl rfl)
  simp only [checkedStringLinkIntegral, GradedCompletion.component_mk, List.finRange_succ,
    List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil,
    StringLinkSanity.normalize_apply_two, GradedCompletion.component_mul, e,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_integral,
    StringLinkSanity.term_zero, (parallelNu_zero_one 1).1, mul_one]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    StringLinkSanity.term_humpKnot_two_eq_zero, StringLinkSanity.term_zero, mul_zero,
    (parallelNu_zero_one 1).2, zero_mul, zero_add, zero_add, mul_one, map_add,
    closeStrand_parallelNu, hc, StringLinkSanity.humpPower_one_two, chordDifference, ← add_smul]
  norm_num

end

end Kontsevich.CheckedStringLinkSanity
