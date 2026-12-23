/-
Tests for `Canon.Kontsevich.StringLink`: chord diagrams on strands and their deframing, the terms
of degree zero and one, the framing, the normalisation, tangles with one strand, the trivial
string link.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Kontsevich.FinalFramedTangleArcs
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Jacobi.ChordSpace.Sanity
import Canon.Lemmas.FurtherTheory.HumpBesideStrand
import Canon.Lemmas.FurtherTheory.StringLinkFraming
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Convergence
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ProductTerm
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.StrandAction
import Canon.Lemmas.Jacobi.ChordSlide
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.OneComponent
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.HumpStrand
import Canon.Lemmas.Kontsevich.HumpStrandDegreeTwo
import Canon.Lemmas.Kontsevich.MiddleStrandFeet
import Canon.Lemmas.Kontsevich.PlanarStrands
import Canon.Lemmas.Kontsevich.PlanarStrandsHeight
import Canon.Lemmas.Kontsevich.PlanarStrandsProduct
import Canon.Lemmas.Kontsevich.PushOff.Limit
import Canon.Lemmas.Kontsevich.ShearStrandsOrder
import Canon.Lemmas.Kontsevich.TwoHelixChords
import Canon.Lemmas.Kontsevich.TwoHelixExp
import Canon.Lemmas.Tangle.BlackboardFrame
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.HorizontalFrame
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Tangle.MorseStrands
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.StringProduct
import Canon.Tangle.Product

/-!
# Tests for the Kontsevich integral of a string link

* Chord diagrams on strands: their classes do not vanish and do not depend on the numbering of
  the chords; the words of the feet of a pairing; only lists of feet have a coefficient.
* The deframing on strands: it kills the isolated chord and two isolated chords, sends two
  crossing chords to their difference with two isolated chords, and fixes the diagrams without a
  chord that has both feet on one strand. A chord whose feet are neighbours on a strand can be
  moved along the strand, and the deframing kills every diagram with such a chord.
* Degree zero: the integral of every tangle begins with the unit.
* The framing: the series `exp (w Θ / 2)` begins with `1 + (w / 2) Θ`, it is the unit for
  `w = 0`, and the series of two framing numbers multiply to the series of their sum; framing a
  strand twice adds the framing numbers; the framed integral has in degree one the term of the
  integral without framing plus `w i / 2` times the isolated chord on every strand, so that the
  integral tells any two framings of a tangle apart.
* The normalisation: it does not change the terms of degree zero and one, it adds the term of
  degree two of the inverse of the integral of the hump, `(Θ² - X) / 24`, in degree two, and it
  does nothing for a tangle without maxima; a strand without critical points has no maximum.
* Tangles with one strand: the term of degree one is `w / 2` times the isolated chord, half the
  framing number, and it vanishes for the zero framing.
* Several strands: each is corrected by the number of its own maxima, as the S-shaped strand
  beside a straight one shows in degree two.
* A strand with critical points: the S-shaped strand has one maximum, and its integral is
  divided once by the integral of the hump. Before the division its term of degree two is
  `(X - Θ²) / 24`, that of the preliminary integral of the hump; after it the term vanishes, as
  for a straight strand. The preliminary integral of the hump is not its final one.
* The trivial string link: its chords, signs and regular levels; with the zero framing its
  integral is the unit, and with the framing numbers `w` it begins with
  `1 + ∑ (w i / 2) Θ_i`.
* Multiplicativity: the integral of a product of framed string links in Morse position is the
  product of their integrals. An example is the twist through twice a multiple of a full turn,
  a product of two equal twists: up to degree two its integral is the square of theirs.
* The twist of two strands through the angle `a`: one chord at each level, the coefficient
  `-a / (2π)` of the chord between the strands in degree one, `∓1/2` for the half twists; the
  integral of a twist through a non-zero angle is not the unit; in degree two the two parallel
  chords have the coefficient `(a / (2π))² / 2`, so that up to degree two the integral is the
  exponential of `-a / (2π)` times the chord; in every degree `d` its term is the `d`-th power of
  the chord times `(-a / (2π)) ^ d / d!`, so that the integrals of the two crossings are
  `exp (∓ t / 2)`.
* The sign `(-1)^↓`: with the second strand of the twist reversed, the chord between the
  strands joins a descending and an ascending strand, and its coefficient is `a / (2π)`, the
  opposite of the coefficient for the twist.
* A horizontal rescaling `(z, t) ↦ (ε z, t)` of a tangle changes neither its coefficients, in
  any degree, nor its integral.
* Strands that descend in a plane, in general: the chord between two of them has in degree one
  the coefficient `(log d₀ - log d₁) / (2πi)`, where `d₀` and `d₁` are the distances of the two
  strands at the top and at the bottom; the integral does not depend on the height of the box,
  in any degree; the strands are the product of their upper and lower halves, and up to degree
  two the integral of the product is the product of the integrals; the strands at the rescaled
  positions `ε x` have the same integral.
* Multiplicativity where the factors do not commute: three strands in a plane, of which the
  first moves towards the second in the upper half of the box and the third away from the
  second in the lower half. The tangle is the product of its halves; the chord between the
  first two strands has a coefficient only in the upper half, `log (3/2) / (2πi)`, the chord
  between the last two only in the lower half, `-log 2 / (2πi)`; in degree two the diagram with
  the first chord above the second has the product of these two coefficients, the diagram with
  the chords in the other order has the coefficient zero, and the two diagrams have different
  classes: the cross term is that of `Z(A) Z(B)` and not that of `Z(B) Z(A)`. Up to degree two
  the terms of the integral of the tangle are those of the product of the integrals of its
  halves, and in degree two they are not those of the product in the other order; the terms of
  degree one of the halves are spelled out.
* String links: the trivial string link, the full twist and the S-shaped strand are string
  links, with the values of their integrals.
* Morse tangles: on a Morse tangle the maxima inside a strand are finitely many, and they are the
  critical points with negative second derivative; on a Morse string link the sums over pairings
  are finite and the integrals converge, so that no default value is taken; the full twist is a
  Morse string link whose integral begins with `1 - t + t² / 2`.
* Framed tangles: which tangles of intervals have a framing; on a vertical strand with any
  framing the coefficient of `Θ` is the integral over the chords between the strand and its
  push-off, with the factor `1 / (4πi)`; the strand with `k` full turns has the integral
  `exp (k Θ / 2)`; the arches in the blackboard framing.
* The push-off along the framing: join a Morse string link with a horizontal framing to its push-off
  by `ε` with the factor `1 / (4πi)` for each chord, and put the feet on the push-off back onto the
  string link. For `ε → 0` this integral tends to the preliminary framed integral, in every degree,
  and with the correction at the maxima to the final one. Every framing of a Morse string link is
  isotopic to a horizontal one. On vertical strands the framing number counts the turns of the
  framing.
* Strands that return to the face from which they start: on an arch in Morse position every chord
  diagram has an isolated chord, so that its integral is `exp (w Θ / 2)`, divided once by the
  integral of the hump for the cap, and left as it is for the cup.
* Off Morse position: a descending strand with a horizontal inflection point, where the formula
  gives one.
* The integral of links: the signs and the forms of the chords are those of the Kontsevich
  integral of a link along which the strands run.
* Tangles with closed components: the final framed integral of a framed tangle, whose
  components are arcs and closed curves, has the terms of this integral when the tangle has no
  closed component.
-/

noncomputable section

namespace Kontsevich

namespace StringLinkSanity

open Jacobi MeasureTheory Set ChordDiagram stringLinkIntegral

open scoped Manifold

variable {m : ℕ}

/-! ### Chord diagrams without chords -/

/-- The chord diagram without chords on `m` strands is the empty diagram. -/
theorem iso_empty_feetDiagram (W : Fin m → List (Fin 0 × Bool)) (hW : IsFeetCode W) :
    TangleDiagram.Iso (fun _ : Fin m => SiteKind.interval) (TangleDiagram.empty (Fin m))
      (feetDiagram W hW) := by
  have f : Empty ≃ Fin 0 := (Equiv.equivEmpty (Fin 0)).symm
  have g : Empty ≃ Fin 0 × Bool := (Equiv.equivEmpty (Fin 0 × Bool)).symm
  refine TangleDiagram.Iso.of_pair (D := TangleDiagram.empty (Fin m)) (E := feetDiagram W hW)
    f g (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · have h : (feetDiagram W hW).legs s = [] := by
      rcases h' : (feetDiagram W hW).legs s with _ | ⟨x, _⟩
      · rfl
      · exact x.1.elim0
    rw [h]
    exact SiteKind.SameLegs.of_eq _ rfl

/-- In degree zero every family of words is the family of empty words. -/
theorem eq_nil_of_degree_zero (W : Fin m → List (Fin 0 × Bool)) : W = fun _ => [] := by
  funext i
  rcases h : W i with _ | ⟨x, _⟩
  · rfl
  · exact x.1.elim0

theorem isFeetCode_nil : IsFeetCode (fun _ : Fin m => ([] : List (Fin 0 × Bool))) :=
  ⟨fun _ => List.nodup_nil, fun _ _ _ => List.disjoint_nil_left _, fun f => f.1.elim0⟩

/-- The class of the chord diagram without chords is the unit of the algebra of diagrams on
strands. -/
theorem ofFeet_degree_zero (W : Fin m → List (Fin 0 × Bool)) : ofFeet W = 1 := by
  have hW : IsFeetCode W := by
    rw [eq_nil_of_degree_zero W]
    exact isFeetCode_nil
  unfold ofFeet
  rw [dif_pos hW]
  exact TangleSpace.of_iso (iso_empty_feetDiagram W hW)

/-- Making no chord isolated changes nothing. -/
theorem isolated_empty {d : ℕ} (W : Fin m → List (Fin d × Bool)) : isolated W ∅ = W := by
  funext i
  simp [isolated]

/-- The deframing of a chord diagram without a chord that has both feet on one strand is the
diagram itself. -/
theorem deframed_of_selfChords_eq_empty {d : ℕ} {W : Fin m → List (Fin d × Bool)}
    (h : selfChords W = ∅) : deframed W = ofFeet W := by
  unfold deframed
  rw [h, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
    isolated_empty]

theorem deframed_degree_zero (W : Fin m → List (Fin 0 × Bool)) : deframed W = 1 := by
  rw [deframed_of_selfChords_eq_empty, ofFeet_degree_zero]
  exact Finset.eq_empty_of_isEmpty _

/-! ### The deframing on strands -/

/-- The class of a chord diagram on strands is not zero. -/
theorem ofFeet_ne_zero {d : ℕ} {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    ofFeet W ≠ 0 := by
  unfold ofFeet
  rw [dif_pos hW]
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ _ (Fintype.card_fin 0)

/-- A family of words that misses a foot, or lists a foot twice, has the class zero. -/
theorem ofFeet_eq_zero {d : ℕ} {W : Fin m → List (Fin d × Bool)} (hW : ¬ IsFeetCode W) :
    ofFeet W = 0 := by
  unfold ofFeet
  rw [dif_neg hW]

/-- The class of a chord diagram on strands does not depend on the numbering of its chords. -/
theorem ofFeet_map_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (W : Fin m → List (Fin d × Bool))
    (hW : IsFeetCode W) :
    ofFeet (fun i => (W i).map (Equiv.prodCongr σ (Equiv.refl Bool))) = ofFeet W := by
  have hW' : IsFeetCode (fun i => (W i).map (Equiv.prodCongr σ (Equiv.refl Bool))) := by
    refine ⟨fun i => (hW.1 i).map (Equiv.injective _), fun i i' h => ?_, fun f => ?_⟩
    · exact List.disjoint_map (Equiv.injective _) (hW.2.1 i i' h)
    · obtain ⟨i, hi⟩ := hW.2.2 ((Equiv.prodCongr σ (Equiv.refl Bool)).symm f)
      refine ⟨i, List.mem_map.mpr ⟨_, hi, ?_⟩⟩
      exact Equiv.apply_symm_apply _ f
  unfold ofFeet
  rw [dif_pos hW, dif_pos hW']
  refine TangleSpace.of_iso ?_
  refine TangleDiagram.Iso.of_pair (κ := fun _ : Fin m => SiteKind.interval)
    (D := feetDiagram W hW) (E := feetDiagram _ hW')
    (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl Bool)) (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | ⟨j, b⟩
    · exact v.elim0
    · rfl
  · exact SiteKind.SameLegs.of_eq _ rfl

/-- The chord with both feet on the only strand is a chord with both feet on one strand. -/
theorem selfChords_isolatedChord :
    selfChords (![[(0, false), (0, true)]] : Fin 1 → List (Fin 1 × Bool)) = {0} := by
  decide

/-- The deframing kills the isolated chord on a strand. -/
theorem deframed_isolatedChord :
    deframed (![[(0, false), (0, true)]] : Fin 1 → List (Fin 1 × Bool)) = 0 := by
  have h2 : isolated (![[(0, false), (0, true)]] : Fin 1 → List (Fin 1 × Bool)) {0}
      = ![[(0, false), (0, true)]] := by decide
  have hp : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  unfold deframed
  rw [selfChords_isolatedChord, hp, Finset.sum_insert (by decide), Finset.sum_singleton,
    isolated_empty, h2]
  simp

/-- One chord joining two strands is a chord diagram on the strands. -/
theorem isFeetCode_chord :
    IsFeetCode (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
  · rcases f with ⟨j, b⟩
    fin_cases j
    cases b
    · exact ⟨(0 : Fin 2), by simp⟩
    · exact ⟨(1 : Fin 2), by simp⟩

/-- Two parallel chords joining two strands form a chord diagram on the strands. -/
theorem isFeetCode_parallelChords :
    IsFeetCode (![[(0, false), (1, false)], [(0, true), (1, true)]] :
      Fin 2 → List (Fin 2 × Bool)) := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
  · rcases f with ⟨j, b⟩
    cases b
    · exact ⟨(0 : Fin 2), by fin_cases j <;> simp⟩
    · exact ⟨(1 : Fin 2), by fin_cases j <;> simp⟩

/-- The square of the chord joining two strands, for the product of stacking, is the diagram of
two parallel chords joining the strands. -/
theorem ofFeet_chord_mul_self :
    ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) *
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) =
      ofFeet (![[(0, false), (1, false)], [(0, true), (1, true)]] :
        Fin 2 → List (Fin 2 × Bool)) := by
  unfold ofFeet
  rw [dif_pos isFeetCode_chord, dif_pos isFeetCode_parallelChords]
  change TangleSpace.stack ℂ _ (fun _ => Or.inl rfl) (TangleSpace.of ℂ _ _)
    (TangleSpace.of ℂ _ _) = _
  rw [TangleSpace.stack_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.symm ?_)
  let g : (Fin 1 × Bool) ⊕ (Fin 1 × Bool) ≃ Fin 2 × Bool :=
    { toFun := Sum.elim (fun p => (0, p.2)) (fun p => (1, p.2))
      invFun := fun q => if q.1 = 0 then Sum.inl (0, q.2) else Sum.inr (0, q.2)
      left_inv := by
        rintro (⟨j, b⟩ | ⟨j, b⟩) <;> fin_cases j <;> simp
      right_inv := by
        rintro ⟨j, b⟩
        fin_cases j <;> simp }
  have f : Fin 0 ⊕ Fin 0 ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine TangleDiagram.Iso.of_pair (κ := fun _ : Fin 2 => SiteKind.interval)
    (D := (feetDiagram _ isFeetCode_chord).stack (feetDiagram _ isFeetCode_chord))
    (E := feetDiagram _ isFeetCode_parallelChords) f g (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · rcases v with v | v <;> exact v.elim0
    · rcases l with ⟨j, b⟩ | ⟨j, b⟩ <;> fin_cases j <;> cases b <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl

/-- The deframing does not change the chord joining two strands, and its class is not zero. -/
theorem deframed_chord :
    deframed (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool))
      = ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ∧
    ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ≠ 0 :=
  ⟨deframed_of_selfChords_eq_empty (by decide), ofFeet_ne_zero isFeetCode_chord⟩

/-- Two chords on one strand, crossing each other. -/
private def crossed : Fin 1 → List (Fin 2 × Bool) :=
  ![[(0, false), (1, false), (0, true), (1, true)]]

/-- Two isolated chords on one strand, next to each other. -/
private def parallel : Fin 1 → List (Fin 2 × Bool) :=
  ![[(0, false), (0, true), (1, false), (1, true)]]

private theorem isFeetCode_parallel : IsFeetCode parallel := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i; decide
  · exact absurd (Subsingleton.elim i i') h
  · exact ⟨0, by revert f; decide⟩

private theorem ofFeet_swap_parallel :
    ofFeet (![[(1, false), (1, true), (0, false), (0, true)]] : Fin 1 → List (Fin 2 × Bool))
      = ofFeet parallel := by
  have h := ofFeet_map_perm (Equiv.swap (0 : Fin 2) 1) parallel isFeetCode_parallel
  rw [← h]
  congr 1
  decide

private theorem powerset_two :
    (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide

/-- The deframing of two crossing chords on a strand: the two chords minus two isolated chords,
as for `p(D) = ∑_J (-Θ)^|J| D_J` in the algebra of chord diagrams. -/
theorem deframed_crossed :
    deframed (![[(0, false), (1, false), (0, true), (1, true)]] : Fin 1 → List (Fin 2 × Bool))
      = ofFeet (![[(0, false), (1, false), (0, true), (1, true)]] :
          Fin 1 → List (Fin 2 × Bool))
        - ofFeet (![[(0, false), (0, true), (1, false), (1, true)]] :
          Fin 1 → List (Fin 2 × Bool)) := by
  have h0 : selfChords crossed = Finset.univ := by decide
  have h1 : isolated crossed {0} = parallel := by decide
  have h2 : isolated crossed {1} = ![[(1, false), (1, true), (0, false), (0, true)]] := by decide
  have h3 : isolated crossed {0, 1} = parallel := by decide
  change deframed crossed = ofFeet crossed - ofFeet parallel
  unfold deframed
  rw [h0, powerset_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, isolated_empty, h1, h2, h3,
    ofFeet_swap_parallel]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
    Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide), even_two, Even.neg_pow, one_pow]
  abel

/-- The deframing kills two isolated chords on a strand. -/
theorem deframed_parallel :
    deframed (![[(0, false), (0, true), (1, false), (1, true)]] : Fin 1 → List (Fin 2 × Bool))
      = 0 := by
  have h0 : selfChords parallel = Finset.univ := by decide
  have h1 : isolated parallel {0} = parallel := by decide
  have h2 : isolated parallel {1} = ![[(1, false), (1, true), (0, false), (0, true)]] := by decide
  have h3 : isolated parallel {0, 1} = parallel := by decide
  change deframed parallel = 0
  unfold deframed
  rw [h0, powerset_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, isolated_empty, h1, h2, h3,
    ofFeet_swap_parallel]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
    Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide), even_two, Even.neg_pow, one_pow]
  abel

/-! ### Chords with neighbouring feet -/

private theorem isFeetCode_of_perm {d : ℕ} {W W' : Fin m → List (Fin d × Bool)}
    (h : ∀ i, (W' i).Perm (W i)) (hW : IsFeetCode W) : IsFeetCode W' :=
  ⟨fun i => (h i).nodup_iff.mpr (hW.1 i),
    fun i i' hii _ hf hf' => hW.2.1 i i' hii ((h i).mem_iff.mp hf) ((h i').mem_iff.mp hf'),
    fun f => (hW.2.2 f).imp fun i hi => (h i).mem_iff.mpr hi⟩

private theorem perm_update {d : ℕ} {W : Fin m → List (Fin d × Bool)} {i : Fin m}
    {l : List (Fin d × Bool)} (h : l.Perm (W i)) (i' : Fin m) :
    (Function.update W i l i').Perm (W i') := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    exact h
  · rw [Function.update_of_ne hi]

private theorem of_setLegs_feetDiagram {d : ℕ} {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) {i : Fin m} {l : List (Fin d × Bool)} (h : l.Perm (W i)) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) ((feetDiagram W hW).setLegs i l) =
      ofFeet (Function.update W i l) := by
  have hW' : IsFeetCode (Function.update W i l) := isFeetCode_of_perm (perm_update h) hW
  unfold ofFeet
  rw [dif_pos hW']
  congr 1
  refine TangleDiagram.mk_legs_congr _ ?_ ..
  exact congrArg (Function.update W i) ((feetDiagram W hW).reorder_of_perm h)

/-- A chord whose two feet are neighbours on a strand can be moved along the strand, across the
feet of other chords: the class of the chord diagram does not change. -/
theorem ofFeet_update_of_adjacent_feet {d : ℕ} {W : Fin m → List (Fin d × Bool)} {i : Fin m}
    {j : Fin d} {u r w : List (Fin d × Bool)}
    (h : W i = u ++ r ++ (j, false) :: (j, true) :: w) :
    ofFeet (Function.update W i (u ++ (j, false) :: (j, true) :: (r ++ w))) = ofFeet W := by
  have hp : (u ++ (j, false) :: (j, true) :: (r ++ w)).Perm (W i) := by
    rw [h, List.append_assoc]
    refine List.Perm.append_left u ?_
    have h3 := (List.perm_append_comm (l₁ := [(j, false), (j, true)]) (l₂ := r)).append_right w
    simpa using h3
  by_cases hW : IsFeetCode W
  · have hab : (feetDiagram W hW).graph.pair (Sum.inr (j, false)) = Sum.inr (j, true) := rfl
    have hl : (u ++ r ++ (j, false) :: (j, true) :: w).Perm ((feetDiagram W hW).legs i) := by
      rw [← h]
      exact List.Perm.refl _
    have e := TangleDiagram.of_setLegs_chord_slide (k := ℂ)
      (κ := fun _ : Fin m => SiteKind.interval) (feetDiagram W hW) (s := i) (Or.inl rfl) hab r w u
      hl
    have e3 : (feetDiagram W hW).setLegs i (u ++ r ++ (j, false) :: (j, true) :: w) =
        feetDiagram W hW :=
      (congrArg ((feetDiagram W hW).setLegs i) h).symm.trans
        (TangleDiagram.setLegs_self (feetDiagram W hW) i)
    refine (of_setLegs_feetDiagram hW hp).symm.trans (e.symm.trans ?_)
    refine (congrArg (TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)) e3).trans ?_
    unfold ofFeet
    rw [dif_pos hW]
  · have hW' : ¬ IsFeetCode (Function.update W i (u ++ (j, false) :: (j, true) :: (r ++ w))) := by
      intro hc
      refine hW (isFeetCode_of_perm (fun i' => ?_) hc)
      exact (perm_update hp i').symm
    rw [ofFeet_eq_zero hW, ofFeet_eq_zero hW']

private theorem isolated_apply_of_chord {d : ℕ} {W : Fin m → List (Fin d × Bool)} {i : Fin m}
    {j : Fin d} {l₁ l₂ : List (Fin d × Bool)} (h : W i = l₁ ++ (j, false) :: (j, true) :: l₂)
    {S : Finset (Fin d)} (hjS : j ∉ S) :
    isolated W S i =
      (l₁.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
        ((l₂.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
          l₁.filter fun f => f.1 ∉ S) ++
        (j, false) :: (j, true) :: l₂.filter fun f => f.1 ∉ S := by
  unfold isolated
  rw [h]
  simp [List.filter_append, hjS]

private theorem isolated_insert_apply_of_chord {d : ℕ} {W : Fin m → List (Fin d × Bool)}
    {i : Fin m} {j : Fin d} {l₁ l₂ : List (Fin d × Bool)}
    (h : W i = l₁ ++ (j, false) :: (j, true) :: l₂) (h1 : ∀ f ∈ l₁, f.1 ≠ j)
    (h2 : ∀ f ∈ l₂, f.1 ≠ j) (S : Finset (Fin d)) :
    isolated W (insert j S) i =
      (l₁.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
        (j, false) :: (j, true) ::
          (((l₂.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
            l₁.filter fun f => f.1 ∉ S) ++ l₂.filter fun f => f.1 ∉ S) := by
  have e1 : ∀ l : List (Fin d × Bool), (∀ f ∈ l, f.1 ≠ j) →
      (l.filter fun f => f.1 ∈ insert j S ∧ f.2 = false) =
        l.filter fun f => f.1 ∈ S ∧ f.2 = false := fun l hl =>
    List.filter_congr fun f hf => by simp [hl f hf]
  have e2 : ∀ l : List (Fin d × Bool), (∀ f ∈ l, f.1 ≠ j) →
      (l.filter fun f => f.1 ∉ insert j S) = l.filter fun f => f.1 ∉ S := fun l hl =>
    List.filter_congr fun f hf => by simp [hl f hf]
  unfold isolated
  rw [h, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
    List.filter_cons, List.filter_cons, e1 l₁ h1, e1 l₂ h2, e2 l₁ h1, e2 l₂ h2]
  simp

/-- The deframing kills every chord diagram on strands that has an isolated chord, a chord whose
two feet are neighbours on a strand. -/
theorem deframed_eq_zero_of_adjacent_feet {d : ℕ} {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) {i : Fin m} {j : Fin d} {l₁ l₂ : List (Fin d × Bool)}
    (h : W i = l₁ ++ (j, false) :: (j, true) :: l₂) : deframed W = 0 := by
  have hnd : (l₁ ++ (j, false) :: (j, true) :: l₂).Nodup := h ▸ hW.1 i
  have hfeet : ∀ f : Fin d × Bool, f.1 = j → f = (j, false) ∨ f = (j, true) := by
    rintro ⟨j', b⟩ rfl
    cases b <;> simp
  have h1 : ∀ f ∈ l₁, f.1 ≠ j := by
    intro f hf hfj
    have hd := (List.nodup_append.mp hnd).2.2 f hf
    rcases hfeet f hfj with rfl | rfl
    · exact hd _ (by simp) rfl
    · exact hd _ (by simp) rfl
  have h2 : ∀ f ∈ l₂, f.1 ≠ j := by
    intro f hf hfj
    have hnd' := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    rcases hfeet f hfj with rfl | rfl
    · exact hnd'.1 (List.mem_cons_of_mem _ hf)
    · exact hnd'.2.1 hf
  have h3 : ∀ i', i' ≠ i → ∀ f ∈ W i', f.1 ≠ j := by
    intro i' hi f hf hfj
    have hd := hW.2.1 i' i hi
    rcases hfeet f hfj with rfl | rfl
    · exact hd hf (by rw [h]; simp)
    · exact hd hf (by rw [h]; simp)
  have hj : j ∈ selfChords W := by
    unfold selfChords
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, i, by rw [h]; simp, by rw [h]; simp⟩
  -- making the chord isolated as well does not change the class
  have key : ∀ S : Finset (Fin d), j ∉ S →
      ofFeet (isolated W (insert j S)) = ofFeet (isolated W S) := by
    intro S hjS
    have hB : isolated W (insert j S) = Function.update (isolated W S) i
        ((l₁.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
          (j, false) :: (j, true) ::
            (((l₂.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
              l₁.filter fun f => f.1 ∉ S) ++ l₂.filter fun f => f.1 ∉ S)) := by
      funext i'
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self]
        exact isolated_insert_apply_of_chord h h1 h2 S
      · rw [Function.update_of_ne hi]
        unfold isolated
        congr 1
        · congr 1
          exact List.filter_congr fun f hf => by simp [h3 i' hi f hf]
        · exact List.filter_congr fun f hf => by simp [h3 i' hi f hf]
    rw [hB]
    exact ofFeet_update_of_adjacent_feet (isolated_apply_of_chord h hjS)
  unfold deframed
  rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hjS : j ∉ S := fun hc => Finset.notMem_erase j _ (Finset.mem_powerset.mp hS hc)
  rw [key S hjS, Finset.card_insert_of_notMem hjS, pow_succ]
  simp

/-! ### Pairings and their diagrams -/

/-- The first foot of the `j`-th chord of a pairing is its smaller point. -/
theorem foot_false {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)) (j : Fin d) :
    foot P (j, false) = (P j).1 := rfl

/-- The second foot of the `j`-th chord of a pairing is its larger point. -/
theorem foot_true {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)) (j : Fin d) :
    foot P (j, true) = (P j).2 := rfl

/-- The words of the feet of a pairing list every foot once. -/
theorem isFeetCode_of_isFeetOf {d : ℕ} {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)}
    {W : Fin m → List (Fin d × Bool)} (h : IsFeetOf P W) : IsFeetCode W := by
  refine ⟨fun i => ?_, fun i i' hii' => ?_, fun f => ⟨(foot P f).1, ((h _).2 f).mpr rfl⟩⟩
  · exact ((h i).1.imp (fun hfg => ne_of_lt hfg)).imp (fun hne h' => hne (by rw [h']))
  · intro f hf hf'
    exact hii' ((((h i).2 f).mp hf).symm.trans (((h i').2 f).mp hf'))

/-- A family of words that is not the list of the feet of a chord diagram has no coefficient: no
pairing has it as its diagram. -/
theorem coefficient_eq_zero_of_not_isFeetCode (T : TangleB m 0) {d : ℕ}
    {W : Fin m → List (Fin d × Bool)} (hW : ¬ IsFeetCode W) : coefficient T d W = 0 := by
  unfold coefficient
  have hint : ∀ τ : Fin d → ℝ,
      (∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := by
    intro τ
    have : {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ h => hW (isFeetCode_of_isFeetOf h)
    rw [this, finsum_mem_empty]
  simp only [hint]
  simp

/-- A chord from the strand `0` to the strand `1` has exactly one diagram: its first foot on the
strand `0` and its second foot on the strand `1`. -/
theorem isFeetOf_chord_iff (s s' : ℝ) (W : Fin 2 → List (Fin 1 × Bool)) :
    IsFeetOf (fun _ : Fin 1 => (((0 : Fin 2), s), ((1 : Fin 2), s'))) W ↔
      W = ![[(0, false)], [(0, true)]] := by
  have key : ∀ (l : List (Fin 1 × Bool)) (a : Fin 1 × Bool), l.Nodup → (∀ f, f ∈ l ↔ f = a) →
      l = [a] := by
    intro l a hl hm
    rcases l with _ | ⟨x, t⟩
    · exact absurd ((hm a).mpr rfl) (by simp)
    · have hx : x = a := (hm x).mp (by simp)
      rcases t with _ | ⟨y, t'⟩
      · rw [hx]
      · have hy : y = a := (hm y).mp (by simp)
        rw [hx, hy] at hl
        simp at hl
  constructor
  · intro h
    have hc := isFeetCode_of_isFeetOf h
    have h0 : W 0 = [(0, false)] := by
      refine key _ _ (hc.1 0) fun f => ?_
      rw [(h 0).2 f]
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    have h1 : W 1 = [(0, true)] := by
      refine key _ _ (hc.1 1) fun f => ?_
      rw [(h 1).2 f]
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl i
    fin_cases i
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]

/-- A chord with both feet on one strand has exactly one diagram: its feet are met along the
strand in the order of their parameters, the first foot before the second. -/
theorem isFeetOf_selfChord_iff {s s' : ℝ} (hs : s < s') (W : Fin 1 → List (Fin 1 × Bool)) :
    IsFeetOf (fun _ : Fin 1 => (((0 : Fin 1), s), ((0 : Fin 1), s'))) W ↔
      W = ![[(0, false), (0, true)]] := by
  constructor
  · intro h
    have hmem : ∀ f, f ∈ W 0 := fun f => ((h 0).2 f).mpr (Subsingleton.elim _ _)
    have hnd : (W 0).Nodup := (isFeetCode_of_isFeetOf h).1 0
    have hlen : (W 0).length = 2 := by
      have h1 : (W 0).toFinset = Finset.univ := Finset.eq_univ_of_forall fun f => by
        rw [List.mem_toFinset]
        exact hmem f
      have h2 := List.toFinset_card_of_nodup hnd
      rw [h1, Finset.card_univ] at h2
      rw [← h2]
      rfl
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    have hpw := (h 0).1
    rw [hab, List.pairwise_pair] at hpw
    have key : a = (0, false) ∧ b = (0, true) := by
      rcases a with ⟨ja, ba⟩
      rcases b with ⟨jb, bb⟩
      fin_cases ja
      fin_cases jb
      cases ba <;> cases bb
      · exact absurd hpw (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd hpw (not_lt.mpr hs.le)
      · exact absurd hpw (lt_irrefl _)
    funext i
    fin_cases i
    change W 0 = [(0, false), (0, true)]
    rw [hab, key.1, key.2]
  · rintro rfl i
    fin_cases i
    refine ⟨?_, fun f => ?_⟩
    · change List.Pairwise _ [(0, false), (0, true)]
      rw [List.pairwise_pair]
      exact hs
    · rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]

/-! ### Degree zero -/

/-- In degree zero the coefficient of the diagram without chords is one. -/
theorem coefficient_zero (T : TangleB m 0) (W : Fin m → List (Fin 0 × Bool)) :
    coefficient T 0 W = 1 := by
  unfold coefficient
  rw [pow_zero, one_mul]
  have hset : {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 1 := by
    intro τ
    have : {P : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ) |
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W} = Set.univ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun j => j.elim0, fun i => ?_⟩
      rw [eq_nil_of_degree_zero W]
      exact ⟨List.Pairwise.nil, fun f => f.1.elim0⟩
    rw [this, finsum_mem_univ,
      finsum_eq_single _ (default : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ))]
    · simp
    · intro P hP
      exact absurd (Subsingleton.elim P default) hP
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- Before the normalisation, the integral of a tangle begins with the unit. -/
theorem unframedTerm_zero (T : TangleB m 0) : unframedTerm T 0 = 1 := by
  unfold unframedTerm
  rw [finsum_eq_single _ (fun _ : Fin m => ([] : List (Fin 0 × Bool)))]
  · rw [coefficient_zero, one_smul, deframed_degree_zero]
  · intro W hW
    exact absurd (eq_nil_of_degree_zero W) hW

/-! ### Reduction to the coefficients -/

/-- If all coefficients of degree `d` vanish, so does the term of degree `d` before the
normalisation. -/
theorem unframedTerm_eq_zero {T : TangleB m 0} {d : ℕ} (h : ∀ W, coefficient T d W = 0) :
    unframedTerm T d = 0 := by
  unfold unframedTerm
  refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
  rw [h W, zero_smul]

/-- If only one chord diagram has a coefficient in degree `d`, the term of degree `d` before the
normalisation is that coefficient times the deframing of the diagram. -/
theorem unframedTerm_eq_single {T : TangleB m 0} {d : ℕ} (W₀ : Fin m → List (Fin d × Bool))
    (h : ∀ W, W ≠ W₀ → coefficient T d W = 0) :
    unframedTerm T d = coefficient T d W₀ • deframed W₀ := by
  unfold unframedTerm
  refine finsum_eq_single _ W₀ fun W hW => ?_
  rw [h W hW, zero_smul]

/-- A tangle all of whose chords have vanishing form has no coefficient in positive degree. -/
theorem coefficient_eq_zero_of_chordForm {T : TangleB m 0} (h : ∀ q, chordForm T q = 0) {d : ℕ}
    (hd : d ≠ 0) (W : Fin m → List (Fin d × Bool)) : coefficient T d W = 0 := by
  unfold coefficient
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hint : ∀ τ : Fin (e + 1) → ℝ,
      (∑ᶠ P ∈ {P : Fin (e + 1) → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := by
    intro τ
    refine finsum_mem_eq_zero_of_forall_eq_zero fun P _ => ?_
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h, mul_zero])
  simp only [hint]
  simp

/-! ### The normalisation in low degrees -/

/-- The hump factor is `Z^fr(H) ^ (-n)`: the preliminary integral `Z(H)` regarded as a series of
framed diagrams is the framed integral of the hump with framing zero. -/
theorem humpPower_eq_framedIntegral (n e : ℕ) :
    humpPower n e
      = ofChordSpace ℂ ((Ring.inverse (framedIntegral hump 0) ^ n) e : ChordDiagram.Space ℂ 1) := by
  rw [framedIntegral_knot_zero]
  rfl

/-- Every power of the inverse of the integral of the hump begins with the unit. -/
theorem humpPower_apply_zero (n : ℕ) : humpPower n 0 = 1 := by
  rw [humpPower_eq_framedIntegral]
  rw [Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero,
    ChordSpaceSanity.ofChordSpace_one ℂ]

/-- No power of the inverse of the integral of the hump has a term of degree one. -/
theorem humpPower_apply_one (n : ℕ) : humpPower n 1 = 0 := by
  rw [humpPower_eq_framedIntegral]
  rw [Space.Completed.pow_apply_one inverse_framedIntegral_hump_apply_zero,
    inverse_framedIntegral_hump_apply_one, smul_zero, map_zero]

/-- The power zero of the inverse of the integral of the hump is the unit series. -/
theorem humpPower_zero (e : ℕ) : humpPower 0 e = if e = 0 then 1 else 0 := by
  rw [humpPower_eq_framedIntegral]
  rw [pow_zero, Space.Completed.one_apply]
  split_ifs
  · exact ChordSpaceSanity.ofChordSpace_one ℂ
  · exact map_zero _

/-- The term of degree two of the inverse of the integral of the hump, as a closed Jacobi
diagram: `1/24` times the difference of two chords side by side and two crossing chords, as
`Z(H) = 1 + X / 24 + …`. -/
theorem humpPower_one_two :
    humpPower 1 2 = (1 / 24 : ℂ) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  rw [humpPower_eq_framedIntegral]
  rw [pow_one, ← FramedSanity.finalFramedIntegral_hump,
    FramedSanity.finalFramedIntegral_hump_apply_two, map_smul, map_sub,
    ChordSpaceSanity.ofChordSpace_parallel, ChordSpaceSanity.ofChordSpace_cross]

/-- The term of degree two of `Z^fr(H) ^ (-2)` is twice that of `Z^fr(H) ^ (-1)`, as the series
`Z^fr(H) ^ (-1)` begins with `1 + 0`. -/
theorem humpPower_two_two :
    humpPower 2 2 = (1 / 12 : ℂ) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  have h := humpPower_one_two
  rw [humpPower_eq_framedIntegral] at h ⊢
  rw [pow_one] at h
  have h2 : ((Ring.inverse (framedIntegral hump 0) ^ 2) 2 : ChordDiagram.Space ℂ 1)
      = (2 : ℂ) • (Ring.inverse (framedIntegral hump 0) 2 : ChordDiagram.Space ℂ 1) := by
    rw [pow_two, Space.Completed.mul_apply]
    have ha : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      inverse_framedIntegral_hump_apply_zero, inverse_framedIntegral_hump_apply_one, one_mul,
      mul_one, mul_zero, zero_add, two_smul]
  rw [h2, map_smul, h, smul_smul]
  norm_num

/-- The term of degree two of `Z^fr(H) ^ (-n)` is `n / 24` times the difference of two chords
side by side and two crossing chords: the series `Z^fr(H) ^ (-1)` begins with `1 + 0`, so that
its term of degree two is taken `n` times. -/
theorem humpPower_apply_two (n : ℕ) :
    humpPower n 2 = ((n : ℂ) / 24) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  have h := humpPower_one_two
  rw [humpPower_eq_framedIntegral] at h ⊢
  rw [pow_one] at h
  have h2 : ∀ n : ℕ, ((Ring.inverse (framedIntegral hump 0) ^ n) 2 : ChordDiagram.Space ℂ 1)
      = n • (Ring.inverse (framedIntegral hump 0) 2 : ChordDiagram.Space ℂ 1) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Space.Completed.one_apply, if_neg two_ne_zero, zero_smul]
    | succ n ih =>
      rw [pow_succ, Space.Completed.mul_apply_two, ih,
        Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero,
        Space.Completed.pow_apply_one inverse_framedIntegral_hump_apply_zero,
        inverse_framedIntegral_hump_apply_zero, inverse_framedIntegral_hump_apply_one,
        one_mul, mul_one, smul_zero, zero_mul, add_zero, succ_nsmul, add_comm]
  rw [h2, map_nsmul, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

/-- The series `Z^fr(H) ^ n` has an inverse, and only one: the framed integral of the hump is
invertible. -/
theorem existsUnique_mul_pow_framedIntegral_hump (n : ℕ) :
    ∃! w : Space.Completed ℂ 1, w * framedIntegral hump 0 ^ n = 1 := by
  have h1 : Ring.inverse (framedIntegral hump 0) ^ n * framedIntegral hump 0 ^ n = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ FramedSanity.isUnit_framedIntegral_hump, one_pow]
  refine ⟨_, h1, fun w hw => ?_⟩
  calc w = w * (framedIntegral hump 0 ^ n * Ring.inverse (framedIntegral hump 0) ^ n) := by
        rw [mul_comm (framedIntegral hump 0 ^ n), h1, mul_one]
    _ = Ring.inverse (framedIntegral hump 0) ^ n := by rw [← mul_assoc, hw, one_mul]

/-- The hump factor is the series `Z^fr(H) ^ (-n)`: its term of degree `e` is the term of degree
`e` of the series `w` with `w · Z^fr(H) ^ n = 1`, as a closed Jacobi diagram. -/
theorem humpPower_eq_of_mul_eq_one {n : ℕ} {w : Space.Completed ℂ 1}
    (hw : w * framedIntegral hump 0 ^ n = 1) (e : ℕ) :
    humpPower n e = ofChordSpace ℂ (w e : ChordDiagram.Space ℂ 1) := by
  obtain ⟨v, -, hv⟩ := existsUnique_mul_pow_framedIntegral_hump n
  have h1 : Ring.inverse (framedIntegral hump 0) ^ n * framedIntegral hump 0 ^ n = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ FramedSanity.isUnit_framedIntegral_hump, one_pow]
  rw [humpPower_eq_framedIntegral]
  rw [hv _ h1, ← hv _ hw]

/-- The action of the power `-n` of the framed integral `Z^fr(H)` of the zero-framed hump on a
strand is the division of the strand by `humpPower n`. -/
theorem joinAt_inverse_framedIntegral_hump (i : Fin m) (n : ℕ) :
    joinAt i (Ring.inverse (framedIntegral hump 0) ^ n) = stringLinkIntegral.normalize i n := by
  rw [framedIntegral_knot_zero]
  rfl

/-- Dividing by the power zero of the integral of the hump changes nothing. -/
theorem normalize_zero (i : Fin m)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i 0 y = y := by
  funext d
  unfold stringLinkIntegral.normalize
  rw [Finset.sum_eq_single (0, d)]
  · rw [humpPower_zero, if_pos rfl]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      ext <;> simp_all
    rw [humpPower_zero, if_neg h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) h

/-- The normalisation does not change the term of degree zero. -/
theorem normalize_apply_zero (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i n y 0 = y 0 := by
  unfold stringLinkIntegral.normalize
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, humpPower_apply_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- The normalisation does not change the term of degree one. -/
theorem normalize_apply_one (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i n y 1 = y 1 := by
  unfold stringLinkIntegral.normalize
  have h : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, humpPower_apply_zero,
    humpPower_apply_one, map_zero, LinearMap.zero_apply, add_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-! ### The framing -/

/-- The series `exp (w Θ / 2)` begins with the unit. -/
theorem framingFactor_apply_zero (w : ℤ) : framingFactor w 0 = 1 := by
  unfold framingFactor
  rw [FramedSanity.expTheta_apply_zero, ChordSpaceSanity.ofChordSpace_one ℂ]

/-- The term of degree one of the series `exp (w Θ / 2)` is `w / 2` times the circle with one
chord: the coefficient of `Θ` is half the framing number. -/
theorem framingFactor_apply_one (w : ℤ) :
    framingFactor w 1 =
      ((w : ℂ) / 2) • TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut := by
  unfold framingFactor
  rw [FramedSanity.expTheta_apply_one, map_smul, ChordSpaceSanity.ofChordSpace_theta]

/-- For the framing number zero the series `exp (w Θ / 2)` is the unit series. -/
theorem framingFactor_zero (e : ℕ) : framingFactor 0 e = if e = 0 then 1 else 0 := by
  unfold framingFactor
  rw [Int.cast_zero, zero_div, FramedSanity.expTheta_zero, Space.Completed.one_apply]
  split_ifs
  · exact ChordSpaceSanity.ofChordSpace_one ℂ
  · exact map_zero _

/-- The series of two framing numbers multiply to the series of their sum, for the connected
sum of closed diagrams: `exp ((w + w') Θ / 2) = exp (w Θ / 2) · exp (w' Θ / 2)`. -/
theorem framingFactor_add (w w' : ℤ) (e : ℕ) :
    framingFactor (w + w') e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, framingFactor w p.1 * framingFactor w' p.2 := by
  unfold framingFactor
  rw [Int.cast_add, add_div, FramedSanity.expTheta_add, Space.Completed.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ => ChordSpaceSanity.ofChordSpace_mul ℂ _ _

/-- The framing number zero changes nothing. -/
theorem frame_zero (i : Fin m)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i 0 y = y := by
  funext d
  unfold stringLinkIntegral.frame
  rw [Finset.sum_eq_single (0, d)]
  · rw [framingFactor_zero, if_pos rfl]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      ext <;> simp_all
    rw [framingFactor_zero, if_neg h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) h

/-- The framing does not change the term of degree zero. -/
theorem frame_apply_zero (i : Fin m) (w : ℤ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i w y 0 = y 0 := by
  unfold stringLinkIntegral.frame
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, framingFactor_apply_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- In degree one the framing adds `w / 2` times the chord of a circle, inserted into the term
of degree zero on the strand. -/
theorem frame_apply_one (i : Fin m) (w : ℤ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i w y 1 = y 1 + ((w : ℂ) / 2) •
      TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut) (y 0) := by
  unfold stringLinkIntegral.frame
  have h : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, framingFactor_apply_zero,
    framingFactor_apply_one, map_smul, LinearMap.smul_apply]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- Framing a strand twice adds the framing numbers: the series `exp (w Θ / 2)` and
`exp (w' Θ / 2)`, acting one after the other on a strand, act as `exp ((w + w') Θ / 2)`. -/
theorem frame_frame (i : Fin m) (w w' : ℤ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i w (stringLinkIntegral.frame i w' y) =
      stringLinkIntegral.frame i (w + w') y := by
  funext d
  unfold stringLinkIntegral.frame
  simp only [framingFactor_add, map_sum, LinearMap.sum_apply, ClosedSpace.mul_def,
    TangleSpace.connSum_connSum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨a, _b⟩, ⟨c, e⟩⟩ ↦ ⟨(a + c, e), (a, c)⟩)
    (fun ⟨⟨_r, s⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b + s), (b, s)⟩) <;> aesop (add simp [add_assoc])

/-- The chord of a circle, inserted into a strand of the diagram without chords, is the isolated
chord on that strand. -/
theorem connSum_strut_one (i : Fin m) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut) 1
      = TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (SmallDiagram.strandChord i i) := by
  change TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
    (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut)
    (TangleSpace.of ℂ _ (TangleDiagram.empty (Fin m))) = _
  rw [TangleSpace.connSum_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := SmallDiagram.strandChord i i)
    (E := TangleDiagram.unionAt i SmallDiagram.strut (TangleDiagram.empty (Fin m)))
    (Equiv.sumEmpty Empty Empty).symm (Equiv.sumEmpty (Fin 2) Empty).symm (fun x => ?_)
    (fun s => ?_))
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · by_cases hs : s = i
    · subst hs
      exact SiteKind.SameLegs.of_eq _ (by
        simp [SmallDiagram.strandChord, TangleDiagram.unionAt, SmallDiagram.strut,
          TangleDiagram.empty]
        exact ⟨rfl, rfl⟩)
    · exact SiteKind.SameLegs.of_eq _ (by simp [SmallDiagram.strandChord, TangleDiagram.unionAt,
        SmallDiagram.strut, TangleDiagram.empty, hs])

/-- The isolated chord on a strand is not zero among the diagrams on strands. -/
theorem of_strandChord_self_ne_zero (i : Fin m) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (SmallDiagram.strandChord i i) ≠ 0 :=
  TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ _ Fintype.card_empty

/-- With the zero framing the framed integral is the integral of the tangle without framing. -/
theorem framedTerm_zero_framing (T : TangleB m 0) : framedTerm T 0 = unframedTerm T := by
  unfold framedTerm
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Pi.zero_apply, frame_zero]

/-- The framed integral of a tangle begins with the unit. -/
theorem framedTerm_apply_zero (T : TangleB m 0) (w : Fin m → ℤ) : framedTerm T w 0 = 1 := by
  unfold framedTerm
  induction List.finRange m with
  | nil => exact unframedTerm_zero T
  | cons i l ih => rw [List.foldr_cons, frame_apply_zero, ih]

/-- The term of degree one of the framed integral of a tangle: the term of degree one of the
integral without framing plus, for every strand, half its framing number times the isolated
chord on the strand. -/
theorem framedTerm_apply_one (T : TangleB m 0) (w : Fin m → ℤ) :
    framedTerm T w 1 = unframedTerm T 1 + ∑ i, ((w i : ℂ) / 2) •
      TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (SmallDiagram.strandChord i i) := by
  have key : ∀ l : List (Fin m),
      l.foldr (fun i y => stringLinkIntegral.frame i (w i) y) (unframedTerm T) 0 = 1 ∧
      l.foldr (fun i y => stringLinkIntegral.frame i (w i) y) (unframedTerm T) 1 =
        unframedTerm T 1 + (l.map fun i => ((w i : ℂ) / 2) •
          TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
            (SmallDiagram.strandChord i i)).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨unframedTerm_zero T, by rw [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]⟩
    | cons i l ih =>
      refine ⟨by rw [List.foldr_cons, frame_apply_zero, ih.1], ?_⟩
      rw [List.foldr_cons, frame_apply_one, ih.1, ih.2, connSum_strut_one, List.map_cons,
        List.sum_cons]
      abel
  unfold framedTerm
  rw [(key _).2, Fin.sum_univ_def]

/-- The Kontsevich integral of a tangle begins with the unit. -/
theorem term_zero (T : TangleB m 0) (w : Fin m → ℤ) : term T w 0 = 1 := by
  unfold term
  induction List.finRange m with
  | nil => exact framedTerm_apply_zero T w
  | cons i l ih => rw [List.foldr_cons, normalize_apply_zero, ih]

/-- The term of degree one of the Kontsevich integral of a tangle is not changed by the
normalisation. -/
theorem term_one (T : TangleB m 0) (w : Fin m → ℤ) : term T w 1 = framedTerm T w 1 := by
  unfold term
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, normalize_apply_one, ih]

/-- The term of degree one of the Kontsevich integral of a framed tangle: the term of degree one
of the integral without framing plus, for every strand, half its framing number times the
isolated chord on the strand. -/
theorem term_one_eq (T : TangleB m 0) (w : Fin m → ℤ) :
    term T w 1 = unframedTerm T 1 + ∑ i, ((w i : ℂ) / 2) •
      TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (SmallDiagram.strandChord i i) := by
  rw [term_one, framedTerm_apply_one]

/-- With the zero framing the term of degree one of the Kontsevich integral of a tangle is that
of the integral without framing. -/
theorem term_one_zero_framing (T : TangleB m 0) : term T 0 1 = unframedTerm T 1 := by
  rw [term_one, framedTerm_zero_framing]

/-- The number of legs of the isolated chord on the strand `j`: two on this strand, none on the
other strands. -/
theorem numLegs_strandChord_self (j : Fin m) :
    (SmallDiagram.strandChord j j).numLegs = fun i => if i = j then 2 else 0 := by
  funext i
  by_cases h : i = j <;> simp [TangleDiagram.numLegs, SmallDiagram.strandChord, h]

/-- The Kontsevich integral tells the framings of a tangle apart: two families of framing
numbers with the same term of degree one are equal. -/
theorem term_one_injective (T : TangleB m 0) {w w' : Fin m → ℤ}
    (h : term T w 1 = term T w' 1) : w = w' := by
  rw [term_one_eq, term_one_eq] at h
  have h' := add_left_cancel h
  funext j
  have hj := congrArg (TangleSpace.legCount ℂ (fun _ : Fin m => SiteKind.interval)
    (fun n => if n j = 2 then (1 : ℂ) else 0)) h'
  have key : ∀ v : Fin m → ℤ,
      TangleSpace.legCount ℂ (fun _ : Fin m => SiteKind.interval)
        (fun n => if n j = 2 then (1 : ℂ) else 0)
        (∑ i, ((v i : ℂ) / 2) • TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
          (SmallDiagram.strandChord i i)) = (v j : ℂ) / 2 := by
    intro v
    have hc : ∀ i : Fin m, Fintype.card (SmallDiagram.strandChord i i).V = 0 :=
      fun _ => Fintype.card_empty
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, TangleSpace.legCount_of, if_pos (hc j), numLegs_strandChord_self]
      simp
    · intro i _ hij
      rw [map_smul, TangleSpace.legCount_of, if_pos (hc i), numLegs_strandChord_self]
      simp [Ne.symm hij]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  rw [key, key] at hj
  have h2 : (w j : ℂ) = (w' j : ℂ) := by
    have := congrArg (fun z : ℂ => z * 2) hj
    simpa using this
  exact_mod_cast h2

/-- A strand in whose interior the height has no critical point has no maximum. -/
theorem numMaxima_eq_zero_of_deriv_ne_zero {T : TangleB m 0} {i : Fin m}
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (T.arcHeight i) s ≠ 0) : numMaxima T i = 0 := by
  unfold numMaxima
  have : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hs hmax => h s hs hmax.deriv_eq_zero
  rw [this, Set.ncard_empty]

/-- For a tangle without maxima the normalisation does nothing. -/
theorem term_eq_framedTerm {T : TangleB m 0} (h : ∀ i, numMaxima T i = 0) (w : Fin m → ℤ) :
    term T w = framedTerm T w := by
  unfold term
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, h i, normalize_zero, ih]

/-- For a tangle without maxima and with the zero framing the Kontsevich integral is the
integral of the tangle without framing. -/
theorem term_eq_unframedTerm {T : TangleB m 0} (h : ∀ i, numMaxima T i = 0) :
    term T 0 = unframedTerm T := by
  rw [term_eq_framedTerm h, framedTerm_zero_framing]

/-! ### Tangles with one strand -/

/-- On a tangle with one strand every pairing with one chord has the diagram of the isolated
chord. -/
theorem eq_isolatedChord_of_isFeetOf {T : TangleB 1 0} {τ : ℝ}
    {P : Fin 1 → (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hP : IsChord T τ (P 0))
    {W : Fin 1 → List (Fin 1 × Bool)} (h : IsFeetOf P W) :
    W = ![[(0, false), (0, true)]] := by
  have hlt : (P 0).1.2 < (P 0).2.2 := by
    have h5 := hP.2.2.2.2
    rw [Prod.Lex.toLex_lt_toLex] at h5
    rcases h5 with h5 | ⟨-, h5⟩
    · exact absurd (Subsingleton.elim _ _) (ne_of_lt h5)
    · exact h5
  have hP' : P = fun _ => (((0 : Fin 1), (P 0).1.2), ((0 : Fin 1), (P 0).2.2)) := by
    funext j
    rw [Subsingleton.elim j 0]
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hP'] at h
  exact (isFeetOf_selfChord_iff hlt W).mp h

/-- On a tangle with one strand only the isolated chord has a coefficient in degree one. -/
theorem coefficient_one_eq_zero_of_one_strand (T : TangleB 1 0) {W : Fin 1 → List (Fin 1 × Bool)}
    (hW : W ≠ ![[(0, false), (0, true)]]) : coefficient T 1 W = 0 := by
  unfold coefficient
  have hint : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ P ∈ {P : Fin 1 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := by
    intro τ
    have : {P : Fin 1 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => hW (eq_isolatedChord_of_isFeetOf (h1 0) h2)
    rw [this, finsum_mem_empty]
  simp only [hint]
  simp

/-- The integral of a tangle with one strand, without its framing, has no term of degree one:
the only chord diagram of degree one on a strand is the isolated chord, which the deframing
kills. -/
theorem unframedTerm_one_of_one_strand (T : TangleB 1 0) : unframedTerm T 1 = 0 := by
  rw [unframedTerm_eq_single ![[(0, false), (0, true)]]
    (fun W hW => coefficient_one_eq_zero_of_one_strand T hW), deframed_isolatedChord, smul_zero]

/-- The term of degree one of the Kontsevich integral of a framed tangle with one strand is half
the framing number times the isolated chord: the coefficient of `Θ` is `w / 2`. -/
theorem term_one_of_one_strand (T : TangleB 1 0) (w : Fin 1 → ℤ) :
    term T w 1 = ((w 0 : ℂ) / 2) •
      TangleSpace.of ℂ (fun _ : Fin 1 => SiteKind.interval) (SmallDiagram.strandChord 0 0) := by
  rw [term_one_eq, unframedTerm_one_of_one_strand, zero_add, Fin.sum_univ_one]

/-- With the zero framing the Kontsevich integral of a tangle with one strand has no term of
degree one, and with any other framing it has one. -/
theorem term_one_of_one_strand_eq_zero_iff (T : TangleB 1 0) (w : Fin 1 → ℤ) :
    term T w 1 = 0 ↔ w 0 = 0 := by
  rw [term_one_of_one_strand, smul_eq_zero, or_iff_left (of_strandChord_self_ne_zero 0),
    div_eq_zero_iff, or_iff_left (two_ne_zero' ℂ), Int.cast_eq_zero]

/-! ### A strand with critical points -/

/-- The S-shaped strand, which runs down, up and down again, has one maximum; of its two
critical points the other one is a minimum. -/
theorem numMaxima_humpKnot (h : ℝ) (hh : 0 < h) : numMaxima (TangleB.humpKnot h hh) 0 = 1 :=
  TangleB.ncard_isLocalMax_humpStrand (1 / 2) (1 / 4) hh

/-- The Kontsevich integral of the framed S-shaped strand is its framed integral before the
normalisation divided once by the integral of the hump. -/
theorem term_humpKnot (h : ℝ) (hh : 0 < h) (w : Fin 1 → ℤ) :
    term (TangleB.humpKnot h hh) w
      = stringLinkIntegral.normalize 0 1 (framedTerm (TangleB.humpKnot h hh) w) := by
  unfold term
  rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil,
    numMaxima_humpKnot]

/-- In degree two the normalisation adds the term of degree two of the inverse power of the
integral of the hump, inserted into the term of degree zero. -/
theorem normalize_apply_two (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i n y 2 = y 2 +
      TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (humpPower n 2) (y 0) := by
  unfold stringLinkIntegral.normalize
  have h : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    humpPower_apply_zero, humpPower_apply_one, map_zero, LinearMap.zero_apply, zero_add]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- In degree two the normalisation corrects every strand by the number of maxima of that
strand, `n / 24` times the difference of two chords side by side and two crossing chords for `n`
maxima, put on that strand. -/
theorem term_apply_two (T : TangleB m 0) (w : Fin m → ℤ) :
    term T w 2 = framedTerm T w 2 +
      ∑ i, ((numMaxima T i : ℂ) / 24) •
        TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
          (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
            - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) 1 := by
  have key : ∀ l : List (Fin m),
      l.foldr (fun i y => stringLinkIntegral.normalize i (numMaxima T i) y) (framedTerm T w) 0
          = 1 ∧
        l.foldr (fun i y => stringLinkIntegral.normalize i (numMaxima T i) y) (framedTerm T w) 2 =
          framedTerm T w 2 + (l.map fun i => ((numMaxima T i : ℂ) / 24) •
            TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
              (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
                - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
              1).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨framedTerm_apply_zero T w, by
        rw [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]⟩
    | cons i l ih =>
      rw [List.foldr_cons]
      refine ⟨by rw [normalize_apply_zero, ih.1], ?_⟩
      rw [normalize_apply_two, ih.1, ih.2, humpPower_apply_two, List.map_cons, List.sum_cons,
        map_smul, LinearMap.smul_apply, add_assoc, add_comm (List.sum _)]
  unfold term
  rw [(key _).2, Fin.sum_univ_def]

/-- Each strand is corrected by its own maxima: of an S-shaped strand beside a straight one the
first is divided once by the integral of the hump and the second is left as it is. -/
theorem numMaxima_humpBeside (h : ℝ) (hh : 0 < h) :
    numMaxima (FurtherTheory.humpBeside h hh) 0 = 1 ∧
      numMaxima (FurtherTheory.humpBeside h hh) 1 = 0 := by
  obtain ⟨h0, h1⟩ := FurtherTheory.ncard_isLocalMax_humpBeside h hh
  exact ⟨h0, by unfold numMaxima; rw [h1, Set.ncard_empty]⟩

/-- In degree two the integral of an S-shaped strand beside a straight one is its framed integral
plus `1/24` times the difference of two chords side by side and two crossing chords on the
S-shaped strand. -/
theorem term_humpBeside_two (h : ℝ) (hh : 0 < h) (w : Fin 2 → ℤ) :
    term (FurtherTheory.humpBeside h hh) w 2 = framedTerm (FurtherTheory.humpBeside h hh) w 2 +
      (1 / 24 : ℂ) • TangleSpace.connSum ℂ (fun _ : Fin 2 => SiteKind.interval) 0 (Or.inl rfl)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) 1 := by
  obtain ⟨h0, h1⟩ := numMaxima_humpBeside h hh
  rw [term_apply_two, Fin.sum_univ_two, h0, h1, Nat.cast_one, Nat.cast_zero, zero_div, zero_smul,
    add_zero]

/-- In degree two the Kontsevich integral of the S-shaped strand with the zero framing is its
integral before the normalisation plus `1/24` times the difference of two isolated chords and
two crossing chords, inserted into the strand without chords. -/
theorem term_humpKnot_two (h : ℝ) (hh : 0 < h) :
    term (TangleB.humpKnot h hh) 0 2 = unframedTerm (TangleB.humpKnot h hh) 2 +
      TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
        ((1 / 24 : ℂ) •
          (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
            - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords))
        1 := by
  rw [term_humpKnot, framedTerm_zero_framing, normalize_apply_two, humpPower_one_two,
    unframedTerm_zero]

/-- Two crossing chords of a circle, inserted into a strand without chords, are two crossing
chords of the strand. -/
theorem connSum_crossedChords_one :
    TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) 1
      = ofFeet (![[(0, false), (1, false), (0, true), (1, true)]] :
          Fin 1 → List (Fin 2 × Bool)) := by
  have hc : IsFeetCode (![[(0, false), (1, false), (0, true), (1, true)]] :
      Fin 1 → List (Fin 2 × Bool)) := by
    refine ⟨fun i => ?_, fun i i' h => absurd (Subsingleton.elim i i') h,
      fun f => ⟨0, by revert f; decide⟩⟩
    fin_cases i; decide
  change TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
    (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
    (TangleSpace.of ℂ _ (TangleDiagram.empty (Fin 1))) = _
  rw [TangleSpace.connSum_of_of, ofFeet, dif_pos hc]
  let g : Fin 2 × Bool ≃ Fin 4 :=
    { toFun := fun f => bif f.2 then ![2, 3] f.1 else ![0, 1] f.1
      invFun := ![(0, false), (1, false), (0, true), (1, true)]
      left_inv := by decide
      right_inv := by decide }
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := feetDiagram _ hc)
    (E := TangleDiagram.unionAt 0 SmallDiagram.crossedChords (TangleDiagram.empty (Fin 1)))
    ((Equiv.equivEmpty (Fin 0)).trans (Equiv.sumEmpty Empty Empty).symm)
    (g.trans (Equiv.sumEmpty (Fin 4) Empty).symm) (fun x => ?_) (fun t => ?_))
  · rcases x with ⟨v, _⟩ | ⟨j, b⟩
    · exact v.elim0
    · fin_cases j <;> cases b <;> rfl
  · fin_cases t
    exact SiteKind.SameLegs.of_eq _ rfl

/-- Two chords side by side of a circle, inserted into a strand without chords, are two isolated
chords of the strand. -/
theorem connSum_parallelChords_one :
    TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords) 1
      = ofFeet (![[(0, false), (0, true), (1, false), (1, true)]] :
          Fin 1 → List (Fin 2 × Bool)) := by
  have hc : IsFeetCode (![[(0, false), (0, true), (1, false), (1, true)]] :
      Fin 1 → List (Fin 2 × Bool)) := isFeetCode_parallel
  change TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
    (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords)
    (TangleSpace.of ℂ _ (TangleDiagram.empty (Fin 1))) = _
  rw [TangleSpace.connSum_of_of, ofFeet, dif_pos hc]
  let g : Fin 2 × Bool ≃ Fin 4 :=
    { toFun := fun f => bif f.2 then ![1, 3] f.1 else ![0, 2] f.1
      invFun := ![(0, false), (0, true), (1, false), (1, true)]
      left_inv := by decide
      right_inv := by decide }
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := feetDiagram _ hc)
    (E := TangleDiagram.unionAt 0 SmallDiagram.parallelChords (TangleDiagram.empty (Fin 1)))
    ((Equiv.equivEmpty (Fin 0)).trans (Equiv.sumEmpty Empty Empty).symm)
    (g.trans (Equiv.sumEmpty (Fin 4) Empty).symm) (fun x => ?_) (fun t => ?_))
  · rcases x with ⟨v, _⟩ | ⟨j, b⟩
    · exact v.elim0
    · fin_cases j <;> cases b <;> rfl
  · fin_cases t
    exact SiteKind.SameLegs.of_eq _ rfl

/-- The integral of the S-shaped strand before the normalisation has in degree two the term
`(X - Θ²) / 24` of the preliminary integral of the hump: only the diagram of two crossing chords
has a coefficient that the deframing does not kill, and this coefficient is `1/24`. -/
theorem unframedTerm_humpKnot_two (h : ℝ) (hh : 0 < h) :
    unframedTerm (TangleB.humpKnot h hh) 2 = (1 / 24 : ℂ) •
      (ofFeet (![[(0, false), (1, false), (0, true), (1, true)]] : Fin 1 → List (Fin 2 × Bool)) -
        ofFeet (![[(0, false), (0, true), (1, false), (1, true)]] :
          Fin 1 → List (Fin 2 × Bool))) := by
  have hc : (fun _ : Fin 1 => HumpStrand.crossWord) =
      ![[(0, false), (1, false), (0, true), (1, true)]] := by
    funext i
    fin_cases i
    rfl
  have hadj : ∀ x ∈ HumpStrand.allPairings, HumpStrand.feetWord x ≠ HumpStrand.crossWord →
      ∃ j ∈ ([0, 1] : List (Fin 2)), ∃ n ∈ List.range 3,
        HumpStrand.feetWord x = (HumpStrand.feetWord x).take n ++
          (j, false) :: (j, true) :: (HumpStrand.feetWord x).drop (n + 2) := by
    decide +kernel
  unfold unframedTerm
  rw [finsum_eq_single _ (fun _ : Fin 1 => HumpStrand.crossWord), HumpStrand.coefficient_crossWord,
    hc, deframed_crossed]
  intro W hW
  by_cases hex : ∃ x ∈ HumpStrand.allPairings, W = fun _ => HumpStrand.feetWord x
  · obtain ⟨x, hx, rfl⟩ := hex
    obtain ⟨j, -, n, -, e⟩ := hadj x hx fun e => hW (by rw [e])
    have hcode : IsFeetCode (fun _ : Fin 1 => HumpStrand.feetWord x) :=
      ⟨fun _ => (HumpStrand.feetWord_pairwise x hx).1.imp fun hfg he => absurd (he ▸ hfg)
          (lt_irrefl _),
        fun i i' h => absurd (Subsingleton.elim i i') h,
        fun f => ⟨0, (HumpStrand.feetWord_pairwise x hx).2 f⟩⟩
    rw [deframed_eq_zero_of_adjacent_feet hcode (i := 0) e, smul_zero]
  · rw [HumpStrand.coefficient_eq_zero hh fun x hx e => hex ⟨x, hx, e⟩, zero_smul]

/-- Isotopy invariance in an example: the S-shaped strand is a straight strand up to isotopy, and
in degree two its integral with the zero framing vanishes as that of the straight strand does. Its
preliminary integral `1 + (X - Θ²) / 24` is cancelled by one inverse power of the preliminary
integral of the hump, one for its maximum. -/
theorem term_humpKnot_two_eq_zero (h : ℝ) (hh : 0 < h) :
    term (TangleB.humpKnot h hh) 0 2 = 0 := by
  rw [term_humpKnot_two, unframedTerm_humpKnot_two, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, connSum_crossedChords_one, connSum_parallelChords_one, ← smul_add]
  simp

/-- The series `Z^fr(H)` of the normalisation is the preliminary integral: the Kontsevich integral
of the hump, not divided by anything, lifted to framed diagrams. The final framed integral of the
hump, its inverse, is another series. -/
theorem framedIntegral_hump_preliminary :
    framedIntegral hump 0 = framedIntegral.toFramed (integral hump) ∧
      framedIntegral hump 0 ≠ finalFramedIntegral hump 0 := by
  refine ⟨FramedSanity.framedIntegral_zero hump, fun hne => ?_⟩
  have h2 := congrArg (fun z : Space.Completed ℂ 1 =>
    ofChordSpace ℂ (z 2 : ChordDiagram.Space ℂ 1)) hne
  simp only [ofChordSpace_framedIntegral_hump_apply_two,
    FramedSanity.finalFramedIntegral_hump_apply_two, map_smul, map_sub,
    ChordSpaceSanity.ofChordSpace_parallel, ChordSpaceSanity.ofChordSpace_cross] at h2
  rw [← sub_eq_zero, ← smul_sub] at h2
  have h3 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h4 : (2 : ℂ) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) = 0 := by
    rw [← neg_eq_zero, ← h3]
    module
  exact TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ
    ((smul_eq_zero.mp h4).resolve_left two_ne_zero)

/-! ### The trivial string link -/

variable {n : ℕ}

/-- The complex coordinate is constant along a vertical strand. -/
theorem planar_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    planar (TangleB.verticalStrands w h hw hh p hp hpw) i = fun _ => ((p i : ℝ) : ℂ) := by
  funext s
  unfold planar
  rw [TangleB.verticalStrands_arc]
  rfl

/-- The height along a vertical strand decreases at constant speed. -/
theorem height_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    (TangleB.verticalStrands w h hw hh p hp hpw).arcHeight i = fun s => h * (1 - s) := by
  funext s
  unfold TangleB.arcHeight
  rw [TangleB.verticalStrands_arc]

/-- The complex coordinate does not move along a vertical strand. -/
theorem slope_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (q : Fin n × ℝ) :
    stringLinkIntegral.slope (TangleB.verticalStrands w h hw hh p hp hpw) q = 0 := by
  unfold stringLinkIntegral.slope
  rw [planar_verticalStrands, deriv_const, zero_div]

/-- Every chord of the vertical strands has vanishing form. -/
theorem chordForm_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    chordForm (TangleB.verticalStrands w h hw hh p hp hpw) q = 0 := by
  unfold chordForm
  rw [slope_verticalStrands, slope_verticalStrands, sub_zero, zero_div]

/-- The derivative of the height along a vertical strand. -/
theorem deriv_height_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) (s : ℝ) :
    deriv ((TangleB.verticalStrands w h hw hh p hp hpw).arcHeight i) s = -h := by
  rw [height_verticalStrands]
  have h1 : HasDerivAt (fun s : ℝ => h * (1 - s)) (-h) s :=
    (((hasDerivAt_id' s).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.deriv

/-- The vertical strands have no maxima. -/
theorem numMaxima_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    numMaxima (TangleB.verticalStrands w h hw hh p hp hpw) i = 0 :=
  numMaxima_eq_zero_of_deriv_ne_zero fun s _ => by
    rw [deriv_height_verticalStrands]
    exact neg_ne_zero.mpr hh.ne'

/-- The strands of the trivial string link run downwards: every point has the sign `-1`. -/
theorem sign_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (q : Fin n × ℝ) :
    sign (TangleB.verticalStrands w h hw hh p hp hpw) q = -1 := by
  unfold sign
  rw [deriv_height_verticalStrands, if_pos (neg_neg_of_pos hh)]

/-- A point of a strand that runs upwards has the sign `1`. -/
theorem sign_risingStrand (h : ℝ) (hh : 0 < h) (q : Fin 1 × ℝ) :
    sign (TangleB.risingStrand h hh) q = 1 := by
  unfold sign
  have h0 : (TangleB.risingStrand h hh).arcHeight q.1 = fun s => h * s := by
    funext s
    unfold TangleB.arcHeight
    rw [TangleB.risingStrand_arc]
  have h1 : HasDerivAt (fun s : ℝ => h * s) h q.2 :=
    ((hasDerivAt_id' q.2).const_mul h).congr_deriv (by ring)
  rw [h0, h1.deriv, if_neg (not_lt.mpr hh.le)]

/-- Every height strictly between the bottom and the top of the box is a regular level of the
trivial string link, and there are no others. -/
theorem isRegularLevel_verticalStrands_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (τ : ℝ) :
    IsRegularLevel (TangleB.verticalStrands w h hw hh p hp hpw) τ ↔ 0 < τ ∧ τ < h := by
  unfold IsRegularLevel
  refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun i s _ _ => ?_⟩⟩
  rw [deriv_height_verticalStrands]
  exact neg_ne_zero.mpr hh.ne'

/-- The horizontal chords of the trivial string link at the height `τ` join the points of two
different strands at that height, the point of the strand with the smaller number coming
first. -/
theorem isChord_verticalStrands_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (τ : ℝ)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    IsChord (TangleB.verticalStrands w h hw hh p hp hpw) τ q ↔
      (0 ≤ τ ∧ τ ≤ h) ∧ q.1.2 = 1 - τ / h ∧ q.2.2 = 1 - τ / h ∧ q.1.1 < q.2.1 := by
  unfold IsChord
  rw [height_verticalStrands, height_verticalStrands, Prod.Lex.toLex_lt_toLex]
  have e : ∀ s : ℝ, h * (1 - s) = τ ↔ s = 1 - τ / h := by
    intro s
    constructor
    · intro hs
      rw [← hs]
      field_simp
      ring
    · intro hs
      rw [hs]
      field_simp
      ring
  simp only [e, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3, h4, h5⟩
    have h6 : 0 ≤ τ / h ∧ τ / h ≤ 1 := by
      constructor <;> linarith
    refine ⟨⟨?_, ?_⟩, h3, h4, ?_⟩
    · have := mul_nonneg h6.1 hh.le
      rwa [div_mul_cancel₀ _ hh.ne'] at this
    · have := mul_le_mul_of_nonneg_right h6.2 hh.le
      rwa [div_mul_cancel₀ _ hh.ne', one_mul] at this
    · rcases h5 with h5 | ⟨-, h5⟩
      · exact h5
      · rw [h3, h4] at h5
        exact absurd h5 (lt_irrefl _)
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have h6 : 0 ≤ τ / h := div_nonneg h1 hh.le
    have h7 : τ / h ≤ 1 := (div_le_one hh).mpr h2
    refine ⟨?_, ?_, h3, h4, Or.inl h5⟩
    · rw [h3]
      constructor <;> linarith
    · rw [h4]
      constructor <;> linarith

/-- The term of degree `d` of the Kontsevich integral of a framed tangle. -/
theorem coeff_stringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    PowerSeries.coeff d (stringLinkIntegral T w :
      PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))
      = term T w d :=
  PowerSeries.coeff_mk _ _

/-- A hump does not change the final integral, in an example: the S-shaped strand is a straight
strand with a hump. Its preliminary integral begins with `1 + (X - Θ²) / 24`, as that of the hump
does, and its final integral has no term of degree two, as that of the straight strand, to which
it is isotopic. -/
theorem stringLinkIntegral_humpKnot_two (h : ℝ) (hh : 0 < h) :
    framedTerm (TangleB.humpKnot h hh) 0 0 = 1 ∧
      framedTerm (TangleB.humpKnot h hh) 0 2 = (1 / 24 : ℂ) •
        TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
          (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords
            - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords) 1 ∧
      PowerSeries.coeff 2 (stringLinkIntegral (TangleB.humpKnot h hh) 0 :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) = 0 := by
  refine ⟨framedTerm_apply_zero _ _, ?_, ?_⟩
  · rw [framedTerm_zero_framing, unframedTerm_humpKnot_two, map_sub, LinearMap.sub_apply,
      connSum_crossedChords_one, connSum_parallelChords_one]
  · rw [coeff_stringLinkIntegral, term_humpKnot_two_eq_zero]

/-- A tangle each of whose strands only falls or only rises, such as a braid, has no maximum
inside a strand, and its final integral is its preliminary one. -/
theorem coeff_stringLinkIntegral_of_monotone {m : ℕ} {T : TangleB m 0}
    (h : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, deriv (T.arcHeight i) s ≠ 0) (w : Fin m → ℤ) (d : ℕ) :
    framedTerm T w 0 = 1 ∧ PowerSeries.coeff d (stringLinkIntegral T w :
      PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))) = framedTerm T w d :=
  ⟨framedTerm_apply_zero T w, by
    rw [coeff_stringLinkIntegral,
      term_eq_framedTerm fun i => numMaxima_eq_zero_of_deriv_ne_zero (h i)]⟩

/-- The Kontsevich integral tells the framings of a tangle apart: as a function of the framing
numbers it is injective. -/
theorem stringLinkIntegral_injective {m : ℕ} (T : TangleB m 0) :
    Function.Injective (stringLinkIntegral T) := by
  intro w w' h
  refine term_one_injective T ?_
  rw [← coeff_stringLinkIntegral, ← coeff_stringLinkIntegral, h]

/-- A tangle without maxima all of whose chords have vanishing form has, with the zero framing,
the Kontsevich integral one. -/
theorem stringLinkIntegral_eq_one {m : ℕ} {T : TangleB m 0}
    (hc : ∀ i, numMaxima T i = 0)
    (h : ∀ q, chordForm T q = 0) : stringLinkIntegral T 0 = 1 := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  rw [coeff_stringLinkIntegral, term_eq_unframedTerm hc]
  change _ = PowerSeries.coeff d (1 : PowerSeries _)
  rw [PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    exact unframedTerm_zero T
  · exact unframedTerm_eq_zero
      (coefficient_eq_zero_of_chordForm h hd)

/-- The Kontsevich integral of the trivial string link with the zero framing, the vertical
strands over any points, is the unit. -/
theorem stringLinkIntegral_verticalStrands {n : ℕ} (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) :
    stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0 = 1 :=
  stringLinkIntegral_eq_one
    (fun i => numMaxima_verticalStrands w h hw hh p hp hpw i)
    (fun q => chordForm_verticalStrands w h hw hh p hp hpw q)

/-- The Kontsevich integral of the vertical strands with the framing numbers `f` begins with
`1 + ∑ (f i / 2) Θ_i`, where `Θ_i` is the isolated chord on the `i`-th strand: the terms of
degree zero and one of the product of the series `exp (f i • Θ_i / 2)`. -/
theorem coeff_stringLinkIntegral_verticalStrands_framed {n : ℕ} (w h : ℝ) (hw : 0 < w)
    (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p)
    (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) (f : Fin n → ℤ) :
    PowerSeries.coeff 0 (stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) f :
        PowerSeries (TangleSpace ℂ (fun _ : Fin n => SiteKind.interval))) = 1 ∧
      PowerSeries.coeff 1 (stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) f :
        PowerSeries (TangleSpace ℂ (fun _ : Fin n => SiteKind.interval))) =
        ∑ i, ((f i : ℂ) / 2) • TangleSpace.of ℂ (fun _ : Fin n => SiteKind.interval)
          (SmallDiagram.strandChord i i) := by
  refine ⟨by rw [coeff_stringLinkIntegral, term_zero], ?_⟩
  rw [coeff_stringLinkIntegral, term_one_eq, unframedTerm_eq_zero
    (coefficient_eq_zero_of_chordForm
      (fun q => chordForm_verticalStrands w h hw hh p hp hpw q) one_ne_zero), zero_add]

/-- The Kontsevich integral of one vertical strand with the framing number `f` is the series
`exp (f Θ / 2)` on the strand: its term of degree `d` is the term of degree `d` of this series,
inserted into the strand without chords. -/
theorem coeff_stringLinkIntegral_verticalStrand_framed (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (p : Fin 1 → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    (f : Fin 1 → ℤ) (d : ℕ) :
    PowerSeries.coeff d (stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) f :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) =
      TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
        (framingFactor (f 0) d) 1 := by
  have hu : ∀ e : ℕ, unframedTerm (TangleB.verticalStrands w h hw hh p hp hpw) e =
      if e = 0 then 1 else 0 := by
    intro e
    split_ifs with he
    · subst he
      exact unframedTerm_zero _
    · exact unframedTerm_eq_zero (coefficient_eq_zero_of_chordForm
        (fun q => chordForm_verticalStrands w h hw hh p hp hpw q) he)
  rw [coeff_stringLinkIntegral,
    term_eq_framedTerm (fun i => numMaxima_verticalStrands w h hw hh p hp hpw i)]
  unfold framedTerm
  rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil]
  unfold stringLinkIntegral.frame
  rw [Finset.sum_eq_single (d, 0)]
  · rw [hu, if_pos rfl]
  · intro q hq hne
    have h1 : q.2 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      ext <;> simp_all
    rw [hu, if_neg h1, map_zero]
  · intro hd
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)) hd

/-! ### The twist of two strands -/

section TwoHelix

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

private theorem deriv_height_twoHelix (i : Fin 2) (s : ℝ) :
    deriv ((TangleB.twoHelix h hh a ha).arcHeight i) s = -h :=
  (TangleB.hasDerivAt_twoHelix_height h hh a ha i s).deriv

private theorem deriv_planar_twoHelix (i : Fin 2) (s : ℝ) :
    deriv (planar (TangleB.twoHelix h hh a ha) i) s =
      (TangleB.twoHelixRadius i : ℂ) * ((a : ℂ) * Complex.I) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) :=
  (TangleB.hasDerivAt_twoHelix_planar h hh a ha i s).deriv

private theorem isChord_twoHelix (τ : ℝ) (q : (Fin 2 × ℝ) × (Fin 2 × ℝ)) :
    IsChord (TangleB.twoHelix h hh a ha) τ q ↔
      τ ∈ Icc (0 : ℝ) h ∧ q = ((0, 1 - τ / h), (1, 1 - τ / h)) :=
  TangleB.twoHelix_chord_iff h hh a ha τ q

/-- The strands of the twist through the angle `a`: the point of parameter `s` is
`1/2 - e^{i a s} / 4` on the first strand and `1/2 + e^{i a s} / 4` on the second one, both at
the height `h (1 - s)`. -/
theorem planar_twoHelix (s : ℝ) :
    planar (TangleB.twoHelix h hh a ha) 0 s =
        1 / 2 - 1 / 4 * Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) ∧
      planar (TangleB.twoHelix h hh a ha) 1 s =
        1 / 2 + 1 / 4 * Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) ∧
      ∀ i, (TangleB.twoHelix h hh a ha).arcHeight i s = h * (1 - s) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · refine (TangleB.twoHelix_planar h hh a ha 0 s).trans ?_
    simp only [TangleB.twoHelixRadius, if_true]
    push_cast
    ring
  · refine (TangleB.twoHelix_planar h hh a ha 1 s).trans ?_
    simp [TangleB.twoHelixRadius]

/-- The twist of two strands has no maxima. -/
theorem numMaxima_twoHelix (i : Fin 2) : numMaxima (TangleB.twoHelix h hh a ha) i = 0 :=
  numMaxima_eq_zero_of_deriv_ne_zero fun s _ => by
    rw [deriv_height_twoHelix]
    exact neg_ne_zero.mpr hh.ne'

/-- Both strands of the twist run downwards: every point has the sign `-1`. -/
theorem sign_twoHelix (q : Fin 2 × ℝ) : sign (TangleB.twoHelix h hh a ha) q = -1 := by
  unfold sign
  rw [deriv_height_twoHelix, if_pos (neg_lt_zero.mpr hh)]

/-- The regular levels of the twist are the levels strictly between the bottom and the top of
its box. -/
theorem isRegularLevel_twoHelix (τ : ℝ) :
    IsRegularLevel (TangleB.twoHelix h hh a ha) τ ↔ 0 < τ ∧ τ < h := by
  unfold IsRegularLevel
  refine ⟨fun hτ => ⟨hτ.1, hτ.2.1⟩, fun hτ => ⟨hτ.1, hτ.2, fun i s _ _ => ?_⟩⟩
  rw [deriv_height_twoHelix]
  exact neg_ne_zero.mpr hh.ne'

/-- The form of the chord that joins the two strands of the twist at one level: the strands
turn through the angle `a` while the height falls by `h`, so `d log (z₀ - z₁) = -(a i / h) dt`. -/
theorem chordForm_twoHelix (s : ℝ) :
    chordForm (TangleB.twoHelix h hh a ha) ((0, s), (1, s)) =
      -((a : ℂ) * Complex.I) / (h : ℂ) := by
  unfold chordForm stringLinkIntegral.slope
  rw [deriv_planar_twoHelix, deriv_planar_twoHelix, deriv_height_twoHelix,
    deriv_height_twoHelix]
  exact TangleB.twoHelix_chordForm h hh a ha s

/-- The coefficients of degree one of the twist of two strands through the angle `a`: the chord
from the first strand to the second has the coefficient `-a / (2π)`, which is `-1` for the full
twist `a = 2π` and `1` for its inverse, and every other chord diagram has the coefficient
zero. -/
theorem coefficient_twoHelix_one (W : Fin 2 → List (Fin 1 × Bool)) :
    coefficient (TangleB.twoHelix h hh a ha) 1 W =
      if W = ![[(0, false)], [(0, true)]] then -(a : ℂ) / (2 * (Real.pi : ℂ)) else 0 := by
  unfold coefficient
  have hS : ∀ τ : Fin 1 → ℝ, τ ∈ {τ : Fin 1 → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (TangleB.twoHelix h hh a ha) (τ j)} ↔ 0 < τ 0 ∧ τ 0 < h := by
    intro τ
    simp only [Set.mem_ofPred_eq, isRegularLevel_twoHelix]
    refine ⟨fun hτ => hτ.2 0, fun hτ => ⟨Subsingleton.strictAnti τ, fun j => ?_⟩⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hτ
  have hP : ∀ τ : Fin 1 → ℝ, 0 < τ 0 ∧ τ 0 < h →
      ∀ P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ),
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ↔
          P = fun _ => ((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)) := by
    intro τ hτ P
    constructor
    · intro hc
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact ((isChord_twoHelix h hh a ha _ _).1 (hc 0)).2
    · rintro rfl j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨hτ.1.le, hτ.2.le⟩, rfl⟩
  by_cases hW : W = ![[(0, false)], [(0, true)]]
  · rw [if_pos hW, TangleB.setIntegral_level_eq h hh hS
      (c := -1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ)))]
    · exact TangleB.twoHelix_coefficient_value h a hh
    · intro τ hτ
      have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} =
          {fun _ => ((0, 1 - τ 0 / h), (1, 1 - τ 0 / h))} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP τ ((hS τ).1 hτ)]
        refine ⟨fun hc => hc.1, ?_⟩
        rintro rfl
        exact ⟨rfl, (isFeetOf_chord_iff _ _ W).2 hW⟩
      rw [hset, finsum_mem_singleton, Fin.prod_univ_one, sign_twoHelix, sign_twoHelix,
        chordForm_twoHelix]
  · rw [if_neg hW, TangleB.setIntegral_level_eq h hh hS (c := 0), mul_zero, mul_zero]
    intro τ hτ
    have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        hP τ ((hS τ).1 hτ), not_and]
      rintro rfl hf
      exact hW ((isFeetOf_chord_iff _ _ W).1 hf)
    rw [hset, finsum_mem_empty]

/-- The term of degree one of the Kontsevich integral of the twist of two strands through the
angle `a`: the chord from the first strand to the second, with the coefficient `-a / (2π)`. -/
theorem term_twoHelix_one :
    term (TangleB.twoHelix h hh a ha) 0 1 =
      (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  have hself : selfChords (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) = ∅ := by
    decide
  rw [term_one_zero_framing, unframedTerm_eq_single ![[(0, false)], [(0, true)]] fun W hW => by
      rw [coefficient_twoHelix_one, if_neg hW],
    coefficient_twoHelix_one, if_pos rfl, deframed_of_selfChords_eq_empty hself]

/-- Two chords from the strand `0` to the strand `1`, the chord `0` before the chord `1` along
the strands, have exactly one diagram: two parallel chords. -/
theorem isFeetOf_two_chords_iff {s₀ s₁ : ℝ} (hs : s₀ < s₁) (W : Fin 2 → List (Fin 2 × Bool)) :
    IsFeetOf (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) W ↔
      W = ![[(0, false), (1, false)], [(0, true), (1, true)]] := by
  have hpar : IsFeetOf (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
      Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ))
      ![[(0, false), (1, false)], [(0, true), (1, true)]] := by
    intro i
    fin_cases i
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
  refine ⟨fun hW => ?_, fun hW => hW ▸ hpar⟩
  funext i
  have : Std.Antisymm fun f g : Fin 2 × Bool =>
      (foot (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) f).2 < (foot _ g).2 :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  have : Std.Irrefl fun f g : Fin 2 × Bool =>
      (foot (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) f).2 < (foot _ g).2 :=
    ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (hW i).1 (hpar i).1
    fun f => ((hW i).2 f).trans ((hpar i).2 f).symm

/-- The coefficients of degree two of the twist of two strands through the angle `a`: the two
parallel chords between the strands have the coefficient `(a / (2π))² / 2`, the integral of the
constant `(a / (2π h))²` over the triangle of the pairs of levels `h > t₁ > t₂ > 0`, and every
other chord diagram has the coefficient zero. -/
theorem coefficient_twoHelix_two (W : Fin 2 → List (Fin 2 × Bool)) :
    coefficient (TangleB.twoHelix h hh a ha) 2 W =
      if W = ![[(0, false), (1, false)], [(0, true), (1, true)]] then
        ((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2 else 0 := by
  unfold coefficient
  have hS : ∀ τ : Fin 2 → ℝ, τ ∈ {τ : Fin 2 → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (TangleB.twoHelix h hh a ha) (τ j)} ↔
        τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h := by
    intro τ
    simp only [Set.mem_ofPred_eq, isRegularLevel_twoHelix]
    constructor
    · rintro ⟨hanti, hreg⟩
      exact ⟨hanti (by decide : (0 : Fin 2) < 1), (hreg 1).1, (hreg 0).2⟩
    · rintro ⟨h10, h1, h0⟩
      refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
      · fin_cases i
        exact h10
      · fin_cases j
        · exact ⟨h1.trans h10, h0⟩
        · exact ⟨h1, h10.trans h0⟩
  have hP : ∀ τ : Fin 2 → ℝ, τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h →
      ∀ P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ),
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ↔
          P = ![((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)), ((0, 1 - τ 1 / h), (1, 1 - τ 1 / h))] := by
    intro τ hτ P
    constructor
    · intro hc
      funext j
      fin_cases j
      · exact ((isChord_twoHelix h hh a ha _ _).1 (hc 0)).2
      · exact ((isChord_twoHelix h hh a ha _ _).1 (hc 1)).2
    · rintro rfl j
      fin_cases j
      · exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨(hτ.2.1.trans hτ.1).le, hτ.2.2.le⟩, rfl⟩
      · exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨hτ.2.1.le, (hτ.1.trans hτ.2.2).le⟩, rfl⟩
  have hlt : ∀ τ : Fin 2 → ℝ, τ 1 < τ 0 → 1 - τ 0 / h < 1 - τ 1 / h := by
    intro τ h10
    have := div_lt_div_of_pos_right h10 hh
    linarith
  by_cases hW : W = ![[(0, false), (1, false)], [(0, true), (1, true)]]
  · rw [if_pos hW, TangleB.setIntegral_two_levels_eq h hh hS
      (c := (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))) *
        (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))))]
    · exact TangleB.twoHelix_coefficient_value_two h a hh
    · intro τ hτ
      have hτ' := (hS τ).1 hτ
      have hset : {P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} =
          {![((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)), ((0, 1 - τ 1 / h), (1, 1 - τ 1 / h))]} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP τ hτ']
        refine ⟨fun hc => hc.1, ?_⟩
        rintro rfl
        exact ⟨rfl, (isFeetOf_two_chords_iff (hlt τ hτ'.1) W).2 hW⟩
      rw [hset, finsum_mem_singleton, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sign_twoHelix, sign_twoHelix, chordForm_twoHelix, sign_twoHelix, sign_twoHelix,
        chordForm_twoHelix]
  · rw [if_neg hW, TangleB.setIntegral_two_levels_eq h hh hS (c := 0), mul_zero, mul_zero]
    intro τ hτ
    have hτ' := (hS τ).1 hτ
    have hset : {P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hP τ hτ', not_and]
      rintro rfl hf
      exact hW ((isFeetOf_two_chords_iff (hlt τ hτ'.1) W).1 hf)
    rw [hset, finsum_mem_empty]

/-- The term of degree two of the Kontsevich integral of the twist of two strands through the
angle `a`: the two parallel chords between the strands, with the coefficient `(a / (2π))² / 2`,
as in the exponential of `-a / (2π)` times the chord. -/
theorem term_twoHelix_two :
    term (TangleB.twoHelix h hh a ha) 0 2 =
      (((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2) •
        ofFeet (![[(0, false), (1, false)], [(0, true), (1, true)]] :
          Fin 2 → List (Fin 2 × Bool)) := by
  have hself : selfChords (![[(0, false), (1, false)], [(0, true), (1, true)]] :
      Fin 2 → List (Fin 2 × Bool)) = ∅ := by
    decide
  rw [term_eq_unframedTerm (numMaxima_twoHelix h hh a ha),
    unframedTerm_eq_single ![[(0, false), (1, false)], [(0, true), (1, true)]] fun W hW => by
      rw [coefficient_twoHelix_two, if_neg hW],
    coefficient_twoHelix_two, if_pos rfl, deframed_of_selfChords_eq_empty hself]

/-- Up to degree two the Kontsevich integral of the twist of two strands through the angle `a`
is the exponential of `c t`, for the chord `t` between the strands and `c = -a / (2π)`: its terms
are `1`, `c t` and `c² t² / 2`, the square being taken for the product of stacking. -/
theorem term_twoHelix_exp :
    term (TangleB.twoHelix h hh a ha) 0 0 = 1 ∧
      term (TangleB.twoHelix h hh a ha) 0 1 = (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ∧
      term (TangleB.twoHelix h hh a ha) 0 2 = ((-(a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2) •
        (ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) *
          ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool))) := by
  refine ⟨term_zero _ _, term_twoHelix_one h hh a ha, ?_⟩
  rw [term_twoHelix_two, ofFeet_chord_mul_self]
  congr 1
  ring

/-- The twist in every degree. The term of degree `d` of the Kontsevich integral of the twist of
two strands through the angle `a` is `c ^ d / d!` times the `d`-th power of the chord `t` between
the strands, for the product of stacking and `c = -a / (2π)`: the integral is the exponential of
`c t`. -/
theorem term_twoHelix (d : ℕ) :
    term (TangleB.twoHelix h hh a ha) 0 d =
      ((-(a : ℂ) / (2 * (Real.pi : ℂ))) ^ d / (d.factorial : ℂ)) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ^ d :=
  stringLinkIntegral.term_twoHelix h hh a ha d

/-- The Kontsevich integral is multiplicative on a product of tangles, up to degree two, in an
example. For a multiple `a` of a full turn, the twist of two strands through the angle `2 a` is
a product of the twist through the angle `a` with itself, and the terms of degree at most two of
its integral are those of the square of the integral of the twist through `a`, for the product
of stacking: `exp (2 c t) = exp (c t) · exp (c t)` up to degree two. -/
theorem term_twoHelix_double (hh2 : 0 < 2 * h) (ha2 : Real.sin (2 * a) = 0)
    (hcos : Real.cos a = 1) :
    TangleB.IsProduct (TangleB.twoHelix h hh a ha) (TangleB.twoHelix h hh a ha)
        (TangleB.twoHelix (2 * h) hh2 (2 * a) ha2) ∧
      ∀ d ≤ 2, term (TangleB.twoHelix (2 * h) hh2 (2 * a) ha2) 0 d =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          term (TangleB.twoHelix h hh a ha) 0 p.1 * term (TangleB.twoHelix h hh a ha) 0 p.2 := by
  refine ⟨TangleB.isProduct_twoHelix_double h hh hh2 a ha ha2 hcos, ?_⟩
  obtain ⟨e0, e1, e2⟩ := term_twoHelix_exp h hh a ha
  obtain ⟨f0, f1, f2⟩ := term_twoHelix_exp (2 * h) hh2 (2 * a) ha2
  have a1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have a2 : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hc : -((2 * a : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = 2 * (-(a : ℂ) / (2 * (Real.pi : ℂ))) := by
    push_cast
    ring
  intro d hd
  interval_cases d
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, f0, e0, one_mul]
  · rw [a1, Finset.sum_insert (by decide), Finset.sum_singleton, f1, e0, e1, one_mul, mul_one,
      hc, ← add_smul]
    congr 1
    ring
  · rw [a2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      f2, e0, e1, e2, one_mul, mul_one, smul_mul_smul_comm, hc, ← add_smul, ← add_smul]
    congr 1
    ring

end TwoHelix

/-- The half twists of two strands: the chord between the strands has the coefficient `-1/2`
for the half twist through the angle `π` and `1/2` for the half twist through `-π`, the terms
of degree one of `exp (± t / 2)` for the two crossings. -/
theorem coefficient_halfTwist (h : ℝ) (hh : 0 < h) :
    coefficient (TangleB.twoHelix h hh Real.pi Real.sin_pi) 1 ![[(0, false)], [(0, true)]]
        = -1 / 2 ∧
      coefficient (TangleB.twoHelix h hh (-Real.pi) (by rw [Real.sin_neg, Real.sin_pi, neg_zero]))
        1 ![[(0, false)], [(0, true)]] = 1 / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rw [coefficient_twoHelix_one, if_pos rfl]
    field_simp
  · rw [coefficient_twoHelix_one, if_pos rfl]
    push_cast
    field_simp

/-- The integrals of the two crossings, in every degree: the Kontsevich integral of the half
twist through the angle `π` is `exp (-t / 2)`, and that of the half twist through `-π` is
`exp (t / 2)`, for the chord `t` between the strands. The term of degree `d` is `(∓1/2) ^ d / d!`
times the `d`-th power of `t`. -/
theorem term_halfTwist (h : ℝ) (hh : 0 < h) (d : ℕ) :
    term (TangleB.twoHelix h hh Real.pi Real.sin_pi) 0 d =
        ((-1 / 2 : ℂ) ^ d / (d.factorial : ℂ)) •
          ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ^ d ∧
      term (TangleB.twoHelix h hh (-Real.pi) (by rw [Real.sin_neg, Real.sin_pi, neg_zero])) 0 d =
        ((1 / 2 : ℂ) ^ d / (d.factorial : ℂ)) •
          ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ^ d := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : -(Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = -1 / 2 := by
    field_simp
  have h2 : -((-Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = 1 / 2 := by
    push_cast
    field_simp
  exact ⟨by rw [stringLinkIntegral.term_twoHelix, h1],
    by rw [stringLinkIntegral.term_twoHelix, h2]⟩

/-- The Kontsevich integral of a twist of two strands through a non-zero angle is not the unit:
its term of degree one is a non-zero multiple of the chord between the strands. -/
theorem stringLinkIntegral_twoHelix_ne_one (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    (ha0 : a ≠ 0) : stringLinkIntegral (TangleB.twoHelix h hh a ha) 0 ≠ 1 := by
  intro h1
  have h2 := congrArg (fun x : GradedCompletion
      (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval)) =>
    PowerSeries.coeff 1 (x : PowerSeries (TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval))))
    h1
  rw [coeff_stringLinkIntegral, term_twoHelix_one] at h2
  change _ = PowerSeries.coeff 1 (1 : PowerSeries _) at h2
  rw [PowerSeries.coeff_one, if_neg one_ne_zero] at h2
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_eq_zero_iff, neg_eq_zero, Complex.ofReal_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact ha0 h3
    · exact mul_ne_zero two_ne_zero hpi h3
  · exact ofFeet_ne_zero isFeetCode_chord h3

/-! ### A twist with one strand running upwards -/

section ReversedStrand

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

private theorem rev_arc_zero (s : ℝ) :
    ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arc 0 s =
      (TangleB.twoHelix h hh a ha).arc 0 s := by
  rw [TangleB.reverseArcs_arc]
  simp

private theorem rev_arc_one (s : ℝ) :
    ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arc 1 s =
      (TangleB.twoHelix h hh a ha).arc 1 (1 - s) := by
  rw [TangleB.reverseArcs_arc]
  simp

private theorem rev_arcHeight_zero (s : ℝ) :
    ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 0 s = h * (1 - s) := by
  unfold TangleB.arcHeight
  rw [rev_arc_zero, TangleB.twoHelix_arc_height]

private theorem rev_arcHeight_one (s : ℝ) :
    ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 1 s = h * s := by
  unfold TangleB.arcHeight
  rw [rev_arc_one, TangleB.twoHelix_arc_height]
  ring

private theorem rev_deriv_height_zero (s : ℝ) :
    deriv (((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 0) s = -h := by
  have e : ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 0 =
      fun s : ℝ => ((TangleB.twoHelix h hh a ha).arc 0 s).2.2 := by
    funext t
    unfold TangleB.arcHeight
    rw [rev_arc_zero]
  rw [e]
  exact (TangleB.hasDerivAt_twoHelix_height h hh a ha 0 s).deriv

private theorem rev_deriv_height_one (s : ℝ) :
    deriv (((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 1) s = h := by
  have e : ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 1 =
      fun s : ℝ => h * s := funext fun t => rev_arcHeight_one h hh a ha t
  rw [e]
  have h1 : HasDerivAt (fun s : ℝ => h * s) (h * 1) s := (hasDerivAt_id' s).const_mul h
  rw [h1.deriv, mul_one]

private theorem rev_deriv_planar_zero (s : ℝ) :
    deriv (planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0) s =
      (TangleB.twoHelixRadius 0 : ℂ) * ((a : ℂ) * Complex.I) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) := by
  have e : planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0 = fun s : ℝ =>
      (⟨((TangleB.twoHelix h hh a ha).arc 0 s).1,
        ((TangleB.twoHelix h hh a ha).arc 0 s).2.1⟩ : ℂ) := by
    funext t
    unfold planar
    rw [rev_arc_zero]
  rw [e]
  exact (TangleB.hasDerivAt_twoHelix_planar h hh a ha 0 s).deriv

private theorem rev_deriv_planar_one (s : ℝ) :
    deriv (planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 1) s =
      -((TangleB.twoHelixRadius 1 : ℂ) * ((a : ℂ) * Complex.I) *
        Complex.exp ((a : ℂ) * Complex.I * ((1 - s : ℝ) : ℂ))) := by
  have e : planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 1 =
      (fun u : ℝ => (⟨((TangleB.twoHelix h hh a ha).arc 1 u).1,
        ((TangleB.twoHelix h hh a ha).arc 1 u).2.1⟩ : ℂ)) ∘ fun t : ℝ => 1 - t := by
    funext t
    unfold planar
    rw [rev_arc_one]
    rfl
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub 1
  have h2 := (TangleB.hasDerivAt_twoHelix_planar h hh a ha 1 (1 - s)).scomp s h1
  rw [h2.deriv, neg_smul, one_smul]

/-- With the second strand reversed, the first strand of the twist still runs downwards and the
second one runs upwards: their points have the signs `-1` and `1`. -/
theorem sign_reverseArcs_twoHelix (s : ℝ) :
    sign ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (0, s) = -1 ∧
      sign ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (1, s) = 1 := by
  unfold sign
  constructor
  · rw [rev_deriv_height_zero, if_pos (neg_lt_zero.mpr hh)]
  · rw [rev_deriv_height_one, if_neg (not_lt.mpr hh.le)]

private theorem rev_isRegularLevel (τ : ℝ) :
    IsRegularLevel ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) τ ↔
      0 < τ ∧ τ < h := by
  unfold IsRegularLevel
  refine ⟨fun hτ => ⟨hτ.1, hτ.2.1⟩, fun hτ => ⟨hτ.1, hτ.2, fun i s _ _ => ?_⟩⟩
  by_cases hi : i = 0
  · subst hi
    rw [rev_deriv_height_zero]
    exact neg_ne_zero.mpr hh.ne'
  · rw [Fin.eq_one_of_ne_zero i hi, rev_deriv_height_one]
    exact hh.ne'

private theorem rev_chordForm (u : ℝ) :
    chordForm ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) ((0, 1 - u), (1, u)) =
      -((a : ℂ) * Complex.I) / (h : ℂ) := by
  unfold chordForm stringLinkIntegral.slope
  simp only
  rw [rev_deriv_planar_zero, rev_deriv_planar_one, rev_deriv_height_zero, rev_deriv_height_one]
  have p0 : planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0 (1 - u) =
      (⟨((TangleB.twoHelix h hh a ha).arc 0 (1 - u)).1,
        ((TangleB.twoHelix h hh a ha).arc 0 (1 - u)).2.1⟩ : ℂ) := by
    unfold planar
    rw [rev_arc_zero]
  have p1 : planar ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 1 u =
      (⟨((TangleB.twoHelix h hh a ha).arc 1 (1 - u)).1,
        ((TangleB.twoHelix h hh a ha).arc 1 (1 - u)).2.1⟩ : ℂ) := by
    unfold planar
    rw [rev_arc_one]
  rw [p0, p1, ← TangleB.twoHelix_chordForm h hh a ha (1 - u)]
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  congr 2
  push_cast
  field_simp

private theorem rev_isChord (τ : ℝ) (q : (Fin 2 × ℝ) × (Fin 2 × ℝ)) :
    IsChord ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) τ q ↔
      τ ∈ Icc (0 : ℝ) h ∧ q = ((0, 1 - τ / h), (1, τ / h)) := by
  unfold IsChord
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨⟨i, s⟩, ⟨i', s'⟩⟩ := q
    simp only at h1 h2 h3 h4 h5 ⊢
    rw [Prod.Lex.toLex_lt_toLex] at h5
    simp only at h5
    by_cases hi : i = 0
    · subst hi
      rw [rev_arcHeight_zero] at h3
      by_cases hi' : i' = 0
      · subst hi'
        rw [rev_arcHeight_zero] at h4
        have hss : s = s' := by
          have := mul_left_cancel₀ hh.ne' (h3.trans h4.symm)
          linarith
        rcases h5 with h5 | ⟨-, h5⟩
        · exact absurd h5 (lt_irrefl _)
        · rw [hss] at h5
          exact absurd h5 (lt_irrefl _)
      · have hi1 : i' = 1 := Fin.eq_one_of_ne_zero i' hi'
        subst hi1
        rw [rev_arcHeight_one] at h4
        have e1 : s = 1 - τ / h := by
          rw [← h3]
          field_simp
          ring
        have e2 : s' = τ / h := by
          rw [← h4]
          field_simp
        refine ⟨?_, by rw [e1, e2]⟩
        rw [← h4]
        exact ⟨mul_nonneg hh.le h2.1, by nlinarith [h2.2]⟩
    · have hi1 : i = 1 := Fin.eq_one_of_ne_zero i hi
      subst hi1
      rw [rev_arcHeight_one] at h3
      by_cases hi' : i' = 0
      · subst hi'
        rcases h5 with h5 | ⟨h5, -⟩
        · exact absurd h5 (by decide)
        · exact absurd h5 (by decide)
      · have hi1 : i' = 1 := Fin.eq_one_of_ne_zero i' hi'
        subst hi1
        rw [rev_arcHeight_one] at h4
        have hss : s = s' := mul_left_cancel₀ hh.ne' (h3.trans h4.symm)
        rcases h5 with h5 | ⟨-, h5⟩
        · exact absurd h5 (lt_irrefl _)
        · rw [hss] at h5
          exact absurd h5 (lt_irrefl _)
  · rintro ⟨hτ, rfl⟩
    have hu : τ / h ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hτ.1 hh.le, (div_le_one hh).mpr hτ.2⟩
    refine ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hu, ?_, ?_, ?_⟩
    · show ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 0 (1 - τ / h) = τ
      rw [rev_arcHeight_zero]
      field_simp
      ring
    · show ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]).arcHeight 1 (τ / h) = τ
      rw [rev_arcHeight_one]
      field_simp
    · rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (show (0 : Fin 2) < 1 by decide)

/-- Reverse the second strand of the twist through the angle `a`, so that it runs upwards: the
chord between the strands then has one foot on a descending and one on an ascending strand, and
its coefficient in degree one is `a / (2π)`, the opposite of the coefficient `-a / (2π)` for the
twist itself, where both strands descend. No other diagram has a coefficient. -/
theorem coefficient_reverseArcs_twoHelix_one (W : Fin 2 → List (Fin 1 × Bool)) :
    coefficient ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 1 W =
      if W = ![[(0, false)], [(0, true)]] then (a : ℂ) / (2 * (Real.pi : ℂ)) else 0 := by
  unfold coefficient
  have hS : ∀ τ : Fin 1 → ℝ, τ ∈ {τ : Fin 1 → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (τ j)} ↔
        0 < τ 0 ∧ τ 0 < h := by
    intro τ
    simp only [Set.mem_ofPred_eq, rev_isRegularLevel]
    refine ⟨fun hτ => hτ.2 0, fun hτ => ⟨Subsingleton.strictAnti τ, fun j => ?_⟩⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hτ
  have hP : ∀ τ : Fin 1 → ℝ, 0 < τ 0 ∧ τ 0 < h →
      ∀ P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ),
        (∀ j, IsChord ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (τ j) (P j)) ↔
          P = fun _ => ((0, 1 - τ 0 / h), (1, τ 0 / h)) := by
    intro τ hτ P
    constructor
    · intro hc
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact ((rev_isChord h hh a ha _ _).1 (hc 0)).2
    · rintro rfl j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact (rev_isChord h hh a ha _ _).2 ⟨⟨hτ.1.le, hτ.2.le⟩, rfl⟩
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hW : W = ![[(0, false)], [(0, true)]]
  · rw [if_pos hW, TangleB.setIntegral_level_eq h hh hS
      (c := -1 * 1 * (-((a : ℂ) * Complex.I) / (h : ℂ)))]
    · rw [pow_one]
      field_simp
    · intro τ hτ
      have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (τ j) (P j)) ∧
            IsFeetOf P W} = {fun _ => ((0, 1 - τ 0 / h), (1, τ 0 / h))} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP τ ((hS τ).1 hτ)]
        refine ⟨fun hc => hc.1, ?_⟩
        rintro rfl
        exact ⟨rfl, (isFeetOf_chord_iff _ _ W).2 hW⟩
      rw [hset, finsum_mem_singleton, Fin.prod_univ_one,
        (sign_reverseArcs_twoHelix h hh a ha _).1, (sign_reverseArcs_twoHelix h hh a ha _).2,
        rev_chordForm]
  · rw [if_neg hW, TangleB.setIntegral_level_eq h hh hS (c := 0), mul_zero, mul_zero]
    intro τ hτ
    have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) (τ j) (P j)) ∧
          IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        hP τ ((hS τ).1 hτ), not_and]
      rintro rfl hf
      exact hW ((isFeetOf_chord_iff _ _ W).1 hf)
    rw [hset, finsum_mem_empty]

/-- The sign `(-1)^↓` in the Kontsevich integral. When the second strand of the twist through
the angle `a` is reversed, the chord between the strands joins a descending and an ascending
strand, and the term of degree one of the integral is `a / (2π)` times the chord; for the twist
itself, where both strands descend, it is `-a / (2π)` times the chord. -/
theorem coeff_one_stringLinkIntegral_reverseArcs_twoHelix :
    PowerSeries.coeff 1 (stringLinkIntegral
        ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0 :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval))) =
      ((a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ∧
    PowerSeries.coeff 1 (stringLinkIntegral (TangleB.twoHelix h hh a ha) 0 :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval))) =
      (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  have hself : selfChords (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) = ∅ := by
    decide
  refine ⟨?_, ?_⟩
  · rw [coeff_stringLinkIntegral, term_one_zero_framing,
      unframedTerm_eq_single ![[(0, false)], [(0, true)]] fun W hW => by
        rw [coefficient_reverseArcs_twoHelix_one, if_neg hW],
      coefficient_reverseArcs_twoHelix_one, if_pos rfl, deframed_of_selfChords_eq_empty hself]
  · rw [coeff_stringLinkIntegral, term_twoHelix_one]

end ReversedStrand

/-! ### Horizontal rescaling -/

/-- The Kontsevich integral of a tangle is unchanged by a horizontal rescaling. Let the tangle
`T'` be the image of the tangle `T` under the map `(z, t) ↦ (ε z, t)`, for a real number
`ε ≠ 0`, in a box of the same height. Then the two tangles have the same coefficients, in every
degree and for every diagram, and the same integral, for every framing: the form
`(dz - dz') / (z - z')` does not change when `z` and `z'` are multiplied by a constant. -/
theorem stringLinkIntegral_eq_of_rescaling {T T' : TangleB m 0} {ε : ℝ} (hε : ε ≠ 0)
    (hh : T'.height = T.height)
    (harc : ∀ i s, T'.arc i s = (ε * (T.arc i s).1, ε * (T.arc i s).2.1, (T.arc i s).2.2))
    (w : Fin m → ℤ) :
    (∀ (d : ℕ) (W : Fin m → List (Fin d × Bool)), coefficient T' d W = coefficient T d W) ∧
      stringLinkIntegral T' w = stringLinkIntegral T w := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have hheight : T'.arcHeight = T.arcHeight := by
    funext i s
    simp only [TangleB.arcHeight, harc]
  have hplanar : ∀ i, planar T' i = fun s => (ε : ℂ) * planar T i s := fun i => by
    funext s
    apply Complex.ext <;> simp [planar, harc]
  have hslope : ∀ p : Fin m × ℝ,
      stringLinkIntegral.slope T' p = (ε : ℂ) * stringLinkIntegral.slope T p := fun p => by
    unfold stringLinkIntegral.slope
    rw [hplanar, hheight, deriv_const_mul_field, mul_div_assoc]
  have hform : ∀ q, chordForm T' q = chordForm T q := fun q => by
    unfold chordForm
    rw [hslope, hslope, hplanar, hplanar, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hε']
  have hsign : ∀ p : Fin m × ℝ, sign T' p = sign T p := fun p => by
    unfold sign
    rw [hheight]
  have hchord : ∀ τ q, IsChord T' τ q ↔ IsChord T τ q := fun τ q => by
    unfold IsChord
    rw [hheight]
  have hreg : ∀ τ, IsRegularLevel T' τ ↔ IsRegularLevel T τ := fun τ => by
    unfold IsRegularLevel
    rw [hheight, hh]
  have hcoef : ∀ (d : ℕ) (W : Fin m → List (Fin d × Bool)),
      coefficient T' d W = coefficient T d W := fun d W => by
    unfold coefficient
    simp only [hsign, hchord, hreg, hform]
  have hun : unframedTerm T' = unframedTerm T := by
    funext d
    unfold unframedTerm
    simp only [hcoef]
  have hmax : ∀ i, numMaxima T' i = numMaxima T i := fun i => by
    unfold numMaxima
    rw [hheight]
  have hterm : term T' w = term T w := by
    unfold term framedTerm
    simp only [hun, hmax]
  refine ⟨hcoef, ?_⟩
  exact Subtype.ext (congrArg PowerSeries.mk hterm)

/-! ### Strands that descend in a plane -/

section PlanarStrands

variable (h : ℝ) (hh : 0 < h)

open scoped ContDiff in
/-- The formula `(2πi)⁻¹ ∫ d log (z - z')` on a whole family. Let the positions `x k` of `n`
strands be smooth functions of the time whose values on `[0, 1]` are increasing in `k` and lie
strictly between `0` and `1`, and let the `k`-th strand descend at constant speed through the
height `h` in the plane `y = 0`, at `x = x k s` at the time `s`. The chord between the strands
`i < i'` has in degree one the coefficient `(2πi)⁻¹ (log d₀ - log d₁)`, where `d₀` and `d₁` are
the distances of the two strands at the top and at the bottom of the box. -/
theorem coefficient_planarStrands_one (x : Fin n → ℝ → ℝ) (hx : ∀ k, ContDiff ℝ ∞ (x k))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun k => x k t)
    (hmem : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, x k t ∈ Ioo (0 : ℝ) 1) {i i' : Fin n} (hii' : i < i') :
    (∀ k s, planar (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩) k s = ((x k s : ℝ) : ℂ) ∧
        (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩).arcHeight k s = h * (1 - s)) ∧
      coefficient (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩) 1
          (fun k => if k = i then [(0, false)] else if k = i' then [(0, true)] else []) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((Real.log (x i' 0 - x i 0) - Real.log (x i' 1 - x i 1) : ℝ) : ℂ) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, stringLinkIntegral.coefficient_planarStrands_one h hh _ hii'⟩

open scoped ContDiff in
/-- The integral does not depend on the height of the box. Strands that descend in a plane at
the same positions through boxes of the heights `h` and `h'` have the same coefficients, in
every degree and for every diagram, and so the same integral: stretching the box multiplies the
levels by a constant and divides the forms of the chords by it. -/
theorem coefficient_planarStrands_height (x : Fin n → ℝ → ℝ) (hx : ∀ k, ContDiff ℝ ∞ (x k))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun k => x k t)
    (hmem : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, x k t ∈ Ioo (0 : ℝ) 1) (h' : ℝ) (hh' : 0 < h') :
    (∀ (d : ℕ) (W : Fin n → List (Fin d × Bool)),
        coefficient (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩) d W =
          coefficient (TangleB.planarStrands h' hh' x ⟨hx, hmono, hmem⟩) d W) ∧
      term (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩) 0 =
        term (TangleB.planarStrands h' hh' x ⟨hx, hmono, hmem⟩) 0 :=
  ⟨fun d W => stringLinkIntegral.coefficient_planarStrands_height _ h h' hh hh' d W,
    stringLinkIntegral.term_planarStrands_height _ h h' hh hh'⟩

open scoped ContDiff in
/-- Multiplicativity on a whole family. Strands that descend in a plane through the height `2 h`
are the product of their upper half and their lower half: the strands that descend through the
height `h` at the positions of the first half of the time, and those at the positions of the
second half. Up to degree two the terms of the integral of the product are those of the product
of the integrals of the halves, the upper half first. -/
theorem term_planarStrands_double (x : Fin n → ℝ → ℝ) (hx : ∀ k, ContDiff ℝ ∞ (x k))
    (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun k => x k t)
    (hmem : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, x k t ∈ Ioo (0 : ℝ) 1) :
    TangleB.IsProduct
        (TangleB.planarStrands h hh (fun k t => x k (t / 2))
          (TangleB.IsStrandPositions.upper ⟨hx, hmono, hmem⟩))
        (TangleB.planarStrands h hh (fun k t => x k ((t + 1) / 2))
          (TangleB.IsStrandPositions.lower ⟨hx, hmono, hmem⟩))
        (TangleB.planarStrands (2 * h) (mul_pos two_pos hh) x ⟨hx, hmono, hmem⟩) ∧
      ∀ d ≤ 2, term (TangleB.planarStrands (2 * h) (mul_pos two_pos hh) x ⟨hx, hmono, hmem⟩) 0 d =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          term (TangleB.planarStrands h hh (fun k t => x k (t / 2))
              (TangleB.IsStrandPositions.upper ⟨hx, hmono, hmem⟩)) 0 p.1 *
            term (TangleB.planarStrands h hh (fun k t => x k ((t + 1) / 2))
              (TangleB.IsStrandPositions.lower ⟨hx, hmono, hmem⟩)) 0 p.2 :=
  ⟨TangleB.isProduct_planarStrands h hh _,
    stringLinkIntegral.term_planarStrands_double h hh _ (mul_pos two_pos hh)⟩

/-- The positions `ε x k` of strands, for `0 < ε ≤ 1`. -/
theorem isStrandPositions_const_mul {x : Fin n → ℝ → ℝ} (hx : TangleB.IsStrandPositions x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : TangleB.IsStrandPositions fun k t => ε * x k t where
  contDiff k := contDiff_const.mul (hx.contDiff k)
  strictMono t ht := fun _ _ hij => mul_lt_mul_of_pos_left (hx.strictMono t ht hij) hε
  mem_Ioo k t ht :=
    ⟨mul_pos hε (hx.mem_Ioo k t ht).1, by nlinarith [(hx.mem_Ioo k t ht).1, (hx.mem_Ioo k t ht).2]⟩

open scoped ContDiff in
/-- An instance of the horizontal rescaling: the strands that descend in a plane at the
positions `ε x k`, for `0 < ε ≤ 1`, have the integral of the strands at the positions `x k`. -/
theorem stringLinkIntegral_planarStrands_rescaling (x : Fin n → ℝ → ℝ)
    (hx : ∀ k, ContDiff ℝ ∞ (x k)) (hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun k => x k t)
    (hmem : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, x k t ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stringLinkIntegral (TangleB.planarStrands h hh (fun k t => ε * x k t)
        (isStrandPositions_const_mul ⟨hx, hmono, hmem⟩ hε hε1)) 0 =
      stringLinkIntegral (TangleB.planarStrands h hh x ⟨hx, hmono, hmem⟩) 0 := by
  refine (stringLinkIntegral_eq_of_rescaling hε.ne' ?_ ?_ 0).2
  · rfl
  · intro i s
    simp [TangleB.planarStrands_arc]

end PlanarStrands

/-! ### Three strands that move one after the other -/

section ShearStrands

variable (h : ℝ) (hh : 0 < h)

/-- The three strands of the shear lie in the plane `y = 0` and descend at constant speed through
the height `2 h`. The first moves from `x = 1/8` to `x = 1/4` during the first half of the time
and then rests; the second stays at `x = 1/2`; the third rests at `x = 5/8` during the first
half of the time and then moves to `x = 3/4`. -/
theorem planar_shearStrands (s : ℝ) :
    planar (TangleB.shearStrands h hh) 0 s =
        ((1 / 8 + Real.smoothTransition (2 * s) / 8 : ℝ) : ℂ) ∧
      planar (TangleB.shearStrands h hh) 1 s = ((1 / 2 : ℝ) : ℂ) ∧
      planar (TangleB.shearStrands h hh) 2 s =
        ((5 / 8 + Real.smoothTransition (2 * s - 1) / 8 : ℝ) : ℂ) ∧
      ∀ i, (TangleB.shearStrands h hh).arcHeight i s = 2 * h * (1 - s) :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- The upper half of the shear, a tangle of height `h`: the first strand moves from `x = 1/8`
to `x = 1/4`, the other two stay at `x = 1/2` and `x = 5/8`. -/
theorem planar_shearUpper {s : ℝ} (hs : s ≤ 1) :
    planar (TangleB.shearUpper h hh) 0 s = ((1 / 8 + Real.smoothTransition s / 8 : ℝ) : ℂ) ∧
      planar (TangleB.shearUpper h hh) 1 s = ((1 / 2 : ℝ) : ℂ) ∧
      planar (TangleB.shearUpper h hh) 2 s = ((5 / 8 : ℝ) : ℂ) ∧
      ∀ i, (TangleB.shearUpper h hh).arcHeight i s = h * (1 - s) := by
  refine ⟨?_, rfl, ?_, fun _ => rfl⟩
  · change ((TangleB.shearPosition 0 (s / 2) : ℝ) : ℂ) = _
    rw [TangleB.shearPosition_zero, mul_div_cancel₀ s two_ne_zero]
  · change ((TangleB.shearPosition 2 (s / 2) : ℝ) : ℂ) = _
    rw [TangleB.shearPosition_two,
      Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (s / 2) - 1 ≤ 0), zero_div,
      add_zero]

/-- The lower half of the shear, a tangle of height `h`: the first two strands stay at
`x = 1/4` and `x = 1/2`, the third moves from `x = 5/8` to `x = 3/4`. -/
theorem planar_shearLower {s : ℝ} (hs : 0 ≤ s) :
    planar (TangleB.shearLower h hh) 0 s = ((1 / 4 : ℝ) : ℂ) ∧
      planar (TangleB.shearLower h hh) 1 s = ((1 / 2 : ℝ) : ℂ) ∧
      planar (TangleB.shearLower h hh) 2 s =
        ((5 / 8 + Real.smoothTransition s / 8 : ℝ) : ℂ) ∧
      ∀ i, (TangleB.shearLower h hh).arcHeight i s = h * (1 - s) := by
  refine ⟨?_, rfl, ?_, fun _ => rfl⟩
  · change ((TangleB.shearPosition 0 ((s + 1) / 2) : ℝ) : ℂ) = _
    rw [TangleB.shearPosition_zero,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * ((s + 1) / 2))]
    norm_num
  · change ((TangleB.shearPosition 2 ((s + 1) / 2) : ℝ) : ℂ) = _
    rw [TangleB.shearPosition_two, mul_div_cancel₀ (s + 1) two_ne_zero, add_sub_cancel_right]

/-- The terms of degree one of the two halves of the shear. In the upper half the first two
strands come closer, from the distance `3/8` to the distance `1/4`, and the chord between them
has the coefficient `log (3/2) / (2πi)`; the last two strands keep their distance, and the chord
between them has the coefficient zero. In the lower half the first two strands keep their
distance, and the last two move apart, from the distance `1/8` to the distance `1/4`: the chord
between them has the coefficient `-log 2 / (2πi)`. -/
theorem coefficient_shearStrands_halves :
    coefficient (TangleB.shearUpper h hh) 1 ![[(0, false)], [(0, true)], []] =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (3 / 2) : ℝ) ∧
      coefficient (TangleB.shearUpper h hh) 1 ![[], [(0, false)], [(0, true)]] = 0 ∧
      coefficient (TangleB.shearLower h hh) 1 ![[(0, false)], [(0, true)], []] = 0 ∧
      coefficient (TangleB.shearLower h hh) 1 ![[], [(0, false)], [(0, true)]] =
        -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log 2 : ℝ)) :=
  ⟨(coefficient_shearUpper_one h hh).1, (coefficient_shearUpper_one h hh).2,
    (coefficient_shearLower_one h hh).1, (coefficient_shearLower_one h hh).2⟩

/-- Two chords of the shear in degree two. The diagram in which the chord between the first two
strands lies above the chord between the last two has the coefficient
`log (3/2) log 2 / (4π²)`, the integral of the two forms over the pairs of levels
`2 h > t₁ > h > t₂ > 0`; the diagram with the two chords in the other order has the coefficient
zero, since the upper chord would have to lie in the lower half of the box. -/
theorem coefficient_shearStrands_two :
    coefficient (TangleB.shearStrands h hh) 2
          ![[(0, false)], [(0, true), (1, false)], [(1, true)]] =
        ((Real.log (3 / 2) * Real.log 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) ∧
      coefficient (TangleB.shearStrands h hh) 2
          ![[(1, false)], [(0, false), (1, true)], [(0, true)]] = 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_, (stringLinkIntegral.coefficient_shearStrands_two h hh).2⟩
  rw [(stringLinkIntegral.coefficient_shearStrands_two h hh).1,
    (coefficient_shearUpper_one h hh).1, (coefficient_shearLower_one h hh).2]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The Kontsevich integral is multiplicative on a product of tangles whose integrals do not
commute, in degree two. The shear is the product of its upper half `A` and its lower half `B`.
The coefficient of the diagram with the chord between the first two strands above the chord
between the last two is the product of the coefficient of the first chord in `A` and the
coefficient of the second chord in `B`, as in `Z(A) Z(B)`; it is not the product of the
coefficient of the first chord in `B` and the coefficient of the second chord in `A`, which
`Z(B) Z(A)` would give. -/
theorem coefficient_shearStrands_product :
    TangleB.IsProduct (TangleB.shearUpper h hh) (TangleB.shearLower h hh)
        (TangleB.shearStrands h hh) ∧
      coefficient (TangleB.shearStrands h hh) 2
          ![[(0, false)], [(0, true), (1, false)], [(1, true)]] =
        coefficient (TangleB.shearUpper h hh) 1 ![[(0, false)], [(0, true)], []] *
          coefficient (TangleB.shearLower h hh) 1 ![[], [(0, false)], [(0, true)]] ∧
      coefficient (TangleB.shearStrands h hh) 2
          ![[(0, false)], [(0, true), (1, false)], [(1, true)]] ≠
        coefficient (TangleB.shearLower h hh) 1 ![[(0, false)], [(0, true)], []] *
          coefficient (TangleB.shearUpper h hh) 1 ![[], [(0, false)], [(0, true)]] := by
  refine ⟨TangleB.isProduct_shearStrands h hh,
    (stringLinkIntegral.coefficient_shearStrands_two h hh).1, ?_⟩
  rw [(coefficient_shearLower_one h hh).1, zero_mul]
  exact coefficient_shearStrands_two_ne_zero h hh

/-- The Kontsevich integral is multiplicative on a product of tangles whose integrals do not
commute, up to degree two. The shear is the product of its upper half and its lower half, and
the terms of degree at most two of its integral are those of the product of the integrals of
the two halves, the upper half first, for the product of stacking: the twin of the statement for
the square of a twist, on three strands whose chords do not commute. -/
theorem term_shearStrands_double :
    TangleB.IsProduct (TangleB.shearUpper h hh) (TangleB.shearLower h hh)
        (TangleB.shearStrands h hh) ∧
      ∀ d ≤ 2, term (TangleB.shearStrands h hh) 0 d =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          term (TangleB.shearUpper h hh) 0 p.1 * term (TangleB.shearLower h hh) 0 p.2 :=
  ⟨TangleB.isProduct_shearStrands h hh, stringLinkIntegral.term_shearStrands_double h hh⟩

/-- The order of the factors matters. The term of degree two of the integral of the shear is not
that of the product of the integrals of its two halves taken in the other order, the lower half
first: the chords of the upper factor come first along every strand. -/
theorem term_shearStrands_two_ne :
    term (TangleB.shearStrands h hh) 0 2 ≠
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
        term (TangleB.shearLower h hh) 0 p.1 * term (TangleB.shearUpper h hh) 0 p.2 :=
  stringLinkIntegral.term_shearStrands_two_ne h hh

/-- The terms of degree one of the integrals of the two halves of the shear, with the zero
framing: each chord between two strands has the logarithm of the ratio of the distances of the
strands at the top and at the bottom, over `2πi`. In the upper half the first strand comes
closer to the other two, which keep their distance; in the lower half the last strand moves
away from the other two. -/
theorem term_shearStrands_halves_one :
    term (TangleB.shearUpper h hh) 0 1 =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (3 / 2) : ℝ)) •
            ofFeet (![[(0, false)], [(0, true)], []] : Fin 3 → List (Fin 1 × Bool)) +
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (4 / 3) : ℝ)) •
            ofFeet (![[(0, false)], [], [(0, true)]] : Fin 3 → List (Fin 1 × Bool)) ∧
      term (TangleB.shearLower h hh) 0 1 =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(Real.log (4 / 3) : ℝ)) •
            ofFeet (![[(0, false)], [], [(0, true)]] : Fin 3 → List (Fin 1 × Bool)) +
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(Real.log 2 : ℝ)) •
            ofFeet (![[], [(0, false)], [(0, true)]] : Fin 3 → List (Fin 1 × Bool)) := by
  have e01 : chordsWord ![((0 : Fin 3), (1 : Fin 3))] = ![[(0, false)], [(0, true)], []] := by
    funext k
    fin_cases k <;> decide
  have e02 : chordsWord ![((0 : Fin 3), (2 : Fin 3))] = ![[(0, false)], [], [(0, true)]] := by
    funext k
    fin_cases k <;> decide
  have e12 : chordsWord ![((1 : Fin 3), (2 : Fin 3))] = ![[], [(0, false)], [(0, true)]] := by
    funext k
    fin_cases k <;> decide
  rw [term_one_zero_framing, term_one_zero_framing, unframedTerm_shearUpper_one,
    unframedTerm_shearLower_one, e01, e02, e12]
  exact ⟨rfl, rfl⟩

/-- The two diagrams of the shear are different: on three strands, the chord between the first
two strands and the chord between the last two have different classes for the two orders in
which the chords are stacked. So the integral of the shear, which has the one with a non-zero
coefficient and the other with the coefficient zero, tells the two orders apart. -/
theorem ofFeet_shearStrands_ne :
    ofFeet (![[(0, false)], [(0, true), (1, false)], [(1, true)]] :
        Fin 3 → List (Fin 2 × Bool)) ≠
      ofFeet (![[(1, false)], [(0, false), (1, true)], [(0, true)]] :
        Fin 3 → List (Fin 2 × Bool)) := by
  have hperm : ofFeet (![[(1, false)], [(0, false), (1, true)], [(0, true)]] :
      Fin 3 → List (Fin 2 × Bool)) =
      ofFeet (![[(0, false)], [(1, false), (0, true)], [(1, true)]] :
        Fin 3 → List (Fin 2 × Bool)) := by
    rw [← ofFeet_map_perm (Equiv.swap (0 : Fin 2) 1) _ isFeetCode_middle_snd]
    congr 1
    funext i
    fin_cases i <;> decide
  rw [hperm]
  unfold ofFeet
  rw [dif_pos isFeetCode_middle_fst, dif_pos isFeetCode_middle_snd]
  exact of_feetDiagram_middle_ne ℂ

end ShearStrands

/-! ### String links -/

/-- The trivial string link is a string link, and its Kontsevich integral is the unit. -/
theorem isStringLink_verticalStrands {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (TangleB.verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p ∧
      stringLinkIntegral (TangleB.verticalStrands 1 h one_pos hh p hp hpw) 0 = 1 := by
  refine ⟨⟨rfl, fun i => ⟨?_, ?_⟩⟩, stringLinkIntegral_verticalStrands 1 h one_pos hh p hp hpw⟩
  · simp [TangleB.verticalStrands_arc]
  · simp [TangleB.verticalStrands_arc]

/-- The full twist of two strands is a string link on two strings, and the term of degree one
of its Kontsevich integral is minus the chord between the two strings. -/
theorem isStringLink_fullTwist (h : ℝ) (hh : 0 < h) :
    (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] ∧
      PowerSeries.coeff 1 (stringLinkIntegral (TangleB.twoHelix h hh (2 * Real.pi)
        Real.sin_two_pi) 0 : PowerSeries (TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)))
        = -ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  refine ⟨⟨rfl, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · fin_cases i <;> simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius] <;> norm_num
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [coeff_stringLinkIntegral, term_twoHelix_one]
    have e : -((2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = -1 := by
      push_cast
      field_simp
    rw [e, neg_one_smul]

/-- The S-shaped strand is a string link on one string, a long knot, and with the zero framing
its Kontsevich integral has no term of degree one. -/
theorem isStringLink_humpKnot (h : ℝ) (hh : 0 < h) :
    (TangleB.humpKnot h hh).IsStringLink ![1 / 2] ∧
      PowerSeries.coeff 1 (stringLinkIntegral (TangleB.humpKnot h hh) 0 :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) = 0 := by
  refine ⟨⟨rfl, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · fin_cases i
    simp [TangleB.humpKnot_arc, TangleB.humpStrand_zero]
  · fin_cases i
    simp [TangleB.humpKnot_arc, TangleB.humpStrand_one]
  · rw [coeff_stringLinkIntegral, (term_one_of_one_strand_eq_zero_iff _ _).mpr rfl]

/-! ### Morse tangles -/

/-- On a Morse tangle, the case of the sources, the maxima of the height inside a strand are
finitely many, so that all of them are counted, and they are the critical points of the height
with negative second derivative. -/
theorem numMaxima_of_isMorse {T : TangleB m 0} (hT : T.IsMorse) (i : Fin m) :
    {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s}.Finite ∧
      numMaxima T i = Set.ncard {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧
        deriv (T.arcHeight i) s = 0 ∧ deriv (deriv (T.arcHeight i)) s < 0} := by
  refine ⟨(hT.finite_critical_arc i).subset fun s hs =>
    ⟨Ioo_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩, ?_⟩
  unfold numMaxima
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hs => hT.isLocalMax_iff i (Ioo_subset_Icc_self hs)

/-- The integral of a string link in Morse position takes no default value: over every sequence
of regular levels there are finitely many pairings, and the integral that gives the coefficient of
a chord diagram converges, for every diagram that the deframing does not send to zero. -/
theorem convergence_of_isMorse {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p)
    (hM : T.IsMorse) {d : ℕ} (W : Fin m → List (Fin d × Bool)) (hW : deframed W ≠ 0) :
    (∀ τ : Fin d → ℝ, (∀ j, IsRegularLevel T (τ j)) →
        {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) | ∀ j, IsChord T (τ j) (P j)}.Finite) ∧
      IntegrableOn (fun τ : Fin d → ℝ =>
        ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
            (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j)))
        {τ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} :=
  ⟨fun _ hτ => Set.Finite.pi' fun j =>
      FurtherTheory.StringLinkIntegral.finite_isChord hT hM (hτ j),
    FurtherTheory.StringLinkIntegral.integrableOn_pairings hT hM hW⟩

/-- **Multiplicativity of the preliminary integrals.** For a product of string links in Morse
position, `Z` and `Z^fr` are the products of those of the factors; the framing numbers of the
strands add up. -/
theorem mk_framedTerm_of_isProduct {p : Fin m → ℝ} {T₁ T₂ T : TangleB m 0}
    (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p) (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse)
    (hM₂ : T₂.IsMorse) (h : TangleB.IsProduct T₁ T₂ T) (w₁ w₂ : Fin m → ℤ) :
    PowerSeries.mk (unframedTerm T) =
        PowerSeries.mk (unframedTerm T₁) * PowerSeries.mk (unframedTerm T₂) ∧
      PowerSeries.mk (framedTerm T (w₁ + w₂)) =
        PowerSeries.mk (framedTerm T₁ w₁) * PowerSeries.mk (framedTerm T₂ w₂) := by
  have h3 : PowerSeries.mk (unframedTerm T) =
      PowerSeries.mk (unframedTerm T₁) * PowerSeries.mk (unframedTerm T₂) := by
    ext d
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact FurtherTheory.StringLinkIntegral.unframedTerm_of_isProduct h₁ h₂ hT hM₁ hM₂ h d
  have h4 := FurtherTheory.StringLinkIntegral.mk_foldr_joinAt_mul (List.finRange m)
    (fun i => framedIntegral.expTheta ((w₁ i : ℂ) / 2))
    (fun i => framedIntegral.expTheta ((w₂ i : ℂ) / 2)) h3
  simp only [← FramedSanity.expTheta_add, ← add_div, ← Int.cast_add] at h4
  exact ⟨h3, h4⟩

/-- **Multiplicativity.** The integral of a product of framed string links in Morse position is the
product of their integrals; the framing numbers of the strands add up. -/
theorem stringLinkIntegral_of_isProduct {p : Fin m → ℝ} {T₁ T₂ T : TangleB m 0}
    (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p) (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse)
    (hM₂ : T₂.IsMorse) (h : TangleB.IsProduct T₁ T₂ T) (w₁ w₂ : Fin m → ℤ) :
    stringLinkIntegral T (w₁ + w₂) = stringLinkIntegral T₁ w₁ * stringLinkIntegral T₂ w₂ := by
  have h5 := FurtherTheory.StringLinkIntegral.mk_foldr_joinAt_mul (List.finRange m)
    (fun i => Ring.inverse (framedIntegral.toFramed (integral hump)) ^ numMaxima T₁ i)
    (fun i => Ring.inverse (framedIntegral.toFramed (integral hump)) ^ numMaxima T₂ i)
    (mk_framedTerm_of_isProduct h₁ h₂ hT hM₁ hM₂ h w₁ w₂).2
  simp only [← pow_add,
    ← FurtherTheory.StringLinkIntegral.numMaxima_of_isProduct h₁ h₂ hT hM₁ hM₂ h] at h5
  exact Subtype.ext h5

/-- A Morse string link with the first terms of its integral: the full twist of two strands is a
Morse tangle and a string link on two strings, and its Kontsevich integral begins with
`1 - t + t² / 2`, for the chord `t` between the strings and the product of stacking. -/
theorem isMorse_fullTwist (h : ℝ) (hh : 0 < h) :
    (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsMorse ∧
      (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] ∧
      term (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0 0 = 1 ∧
      term (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0 1 =
        -ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ∧
      term (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi) 0 2 = (1 / 2 : ℂ) •
        (ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) *
          ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : -((2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = -1 := by
    push_cast
    field_simp
  obtain ⟨h0, h1, h2⟩ := term_twoHelix_exp h hh (2 * Real.pi) Real.sin_two_pi
  refine ⟨TangleB.isMorse_twoHelix h hh _ _, (isStringLink_fullTwist h hh).1, h0, ?_, ?_⟩
  · rw [h1, e, neg_one_smul]
  · rw [h2, e]
    norm_num

/-! ### Strands that return to the face from which they start, and non-Morse tangles -/

/-- Chords on one strand whose two parameters add up to `1` are nested, so that the innermost
one has neighbouring feet, and the deframing kills every chord diagram that they form. -/
theorem deframed_eq_zero_of_nested {d : ℕ} {P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hlt : ∀ j, (P j).1.2 < (P j).2.2) (hsum : ∀ j, (P j).1.2 + (P j).2.2 = 1)
    {W : Fin 1 → List (Fin (d + 1) × Bool)} (hW : IsFeetOf P W) : deframed W = 0 := by
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => (P j).1.2) ⟨0, Finset.mem_univ _⟩
  have hin : ∀ f : Fin (d + 1) × Bool,
      ¬ ((P j).1.2 < (foot P f).2 ∧ (foot P f).2 < (P j).2.2) := by
    rintro ⟨k, b⟩ ⟨h1, h2⟩
    have h3 := hmax k (Finset.mem_univ _)
    have h4 := hsum j
    have h5 := hsum k
    cases b
    · rw [foot_false] at h1
      linarith
    · rw [foot_true] at h2
      linarith
  have hmem : ∀ f, f ∈ W 0 := fun f => ((hW 0).2 f).2 (Subsingleton.elim _ _)
  obtain ⟨l₁, t, ht⟩ := List.append_of_mem (hmem (j, false))
  have hpw := (hW 0).1
  rw [ht] at hpw
  obtain ⟨-, hpw2, hpw3⟩ := List.pairwise_append.1 hpw
  obtain ⟨hpw4, hpw5⟩ := List.pairwise_cons.1 hpw2
  have hjt : (j, true) ∈ t := by
    have h1 := hmem (j, true)
    rw [ht, List.mem_append, List.mem_cons] at h1
    rcases h1 with h1 | h1 | h1
    · exact absurd (hpw3 _ h1 (j, false) List.mem_cons_self) (not_lt.2 (hlt j).le)
    · exact absurd h1 (by simp)
    · exact h1
  rcases t with _ | ⟨x, l₂⟩
  · exact absurd hjt List.not_mem_nil
  · have hx : x = (j, true) := by
      by_contra hx
      have hx2 : (j, true) ∈ l₂ := (List.mem_cons.1 hjt).resolve_left (Ne.symm hx)
      exact hin x ⟨hpw4 x List.mem_cons_self, (List.pairwise_cons.1 hpw5).1 _ hx2⟩
    rw [hx] at ht
    exact deframed_eq_zero_of_adjacent_feet (isFeetCode_of_isFeetOf hW) ht

/-- A horizontal chord of a tangle with one strand joins two parameters in `[0, 1]`, the first
of them smaller, at which the height is the same. -/
theorem isChord_one_strand {T : TangleB 1 0} {τ : ℝ} {q : (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hq : IsChord T τ q) :
    q.1.2 < q.2.2 ∧ T.arcHeight 0 q.1.2 = T.arcHeight 0 q.2.2 := by
  obtain ⟨-, -, h3, h4, h5⟩ := hq
  rw [Subsingleton.elim q.1.1 0] at h3
  rw [Subsingleton.elim q.2.1 0] at h4
  refine ⟨?_, h3.trans h4.symm⟩
  rw [Prod.Lex.toLex_lt_toLex] at h5
  rcases h5 with h5 | ⟨-, h5⟩
  · exact absurd (Subsingleton.elim _ _) (ne_of_lt h5)
  · exact h5

/-- A tangle with one strand all of whose horizontal chords join parameters that add up to `1`
has, before the framing and the normalisation, the integral one in all degrees. -/
theorem unframedTerm_eq_single_zero {T : TangleB 1 0}
    (h : ∀ τ q, IsChord T τ q → q.1.2 + q.2.2 = 1) : unframedTerm T = Pi.single 0 1 := by
  funext d
  cases d with
  | zero => rw [unframedTerm_zero, Pi.single_eq_same]
  | succ d =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero d)]
    unfold unframedTerm
    refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    by_cases hex : ∃ (τ : Fin (d + 1) → ℝ) (P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)),
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W
    · obtain ⟨τ, P, hP, hW⟩ := hex
      rw [deframed_eq_zero_of_nested (fun j => (isChord_one_strand (hP j)).1)
        (fun j => h _ _ (hP j)) hW, smul_zero]
    · have h0 : coefficient T (d + 1) W = 0 := by
        unfold coefficient
        rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro τ _
        exact finsum_mem_eq_zero_of_forall_eq_zero fun P hP => absurd ⟨τ, P, hP⟩ hex
      rw [h0, zero_smul]

/-- The integral of a tangle with one strand and nested chords, in all degrees: the series
`exp (w Θ / 2)` on the strand, divided by the integral of the hump once for each maximum. -/
theorem term_eq_of_nested {T : TangleB 1 0}
    (h : ∀ τ q, IsChord T τ q → q.1.2 + q.2.2 = 1) (w : Fin 1 → ℤ) :
    term T w = stringLinkIntegral.normalize 0 (numMaxima T 0)
      (frame 0 (w 0) (Pi.single 0 1)) := by
  unfold term framedTerm
  rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.foldr_cons, List.foldr_nil, unframedTerm_eq_single_zero h]

/-- The arch `s ↦ (1/4 + s/2, 0, s (1 - s))` of the unit box, or, for `top = true`, its mirror
image `s ↦ (1/4 + s/2, 0, 1 - s (1 - s))`: a strand with both ends on the bottom face, or on the
top one. -/
def arch (top : Bool) : TangleB 1 0 :=
  TangleB.ofStrands 1 1 one_pos one_pos
    (fun _ s => (1 / 4 + s / 2, 0, if top then 1 - s * (1 - s) else s * (1 - s)))
    (fun _ => by cases top <;> simp only [Bool.false_eq_true, if_true, if_false] <;> fun_prop)
    (fun _ t _ h0 => by
      have hd : DifferentiableAt ℝ (fun s : ℝ =>
          ((1 : ℝ) / 4 + s / 2, (0 : ℝ), if top then 1 - s * (1 - s) else s * (1 - s))) t := by
        cases top <;> simp only [Bool.false_eq_true, if_true, if_false] <;> fun_prop
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        hd.hasDerivAt).deriv
      rw [h0, map_zero] at h1
      have h2 : deriv (fun s : ℝ => (1 : ℝ) / 4 + s / 2) t = 0 := h1
      rw [(((hasDerivAt_id' t).div_const 2).const_add _).deriv] at h2
      norm_num at h2)
    (fun i i' t _ t' _ hst => by
      refine ⟨Subsingleton.elim i i', ?_⟩
      have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) hst
      simpa using h1)
    (fun _ t ht => by
      obtain ⟨h0, h1⟩ := ht
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases top <;>
        simp only [Bool.false_eq_true, if_true, if_false] <;> nlinarith)
    (fun _ => ⟨by norm_num, by norm_num, rfl, by cases top <;> simp⟩)
    (fun _ => ⟨by norm_num, by norm_num, rfl, by cases top <;> simp⟩)

/-- The height along an arch. -/
theorem arcHeight_arch (top : Bool) :
    (arch top).arcHeight 0 = fun s => if top then 1 - s * (1 - s) else s * (1 - s) := rfl

/-- The horizontal chords of an arch join parameters that add up to `1`. -/
theorem add_eq_one_of_isChord_arch (top : Bool) (τ : ℝ) (q : (Fin 1 × ℝ) × (Fin 1 × ℝ))
    (hq : IsChord (arch top) τ q) : q.1.2 + q.2.2 = 1 := by
  obtain ⟨hlt, he⟩ := isChord_one_strand hq
  rw [arcHeight_arch] at he
  have h1 : (q.1.2 - q.2.2) * (1 - q.1.2 - q.2.2) = 0 := by
    cases top <;> simp at he <;> linarith
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> linarith

/-- An arch is a Morse tangle, it is no string link, and it has one maximum when its ends are on
the bottom face and none when they are on the top one. -/
theorem isMorse_arch (top : Bool) :
    (arch top).IsMorse ∧ (∀ p, ¬ (arch top).IsStringLink p) ∧
      numMaxima (arch top) 0 = if top then 0 else 1 := by
  set σ : ℝ := if top then -1 else 1 with hσ
  have hσ0 : σ ≠ 0 := by cases top <;> norm_num [hσ]
  have hd : ∀ s, HasDerivAt ((arch top).arcHeight 0) (σ * (1 - 2 * s)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s :=
      ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by ring)
    rw [arcHeight_arch]
    cases top
    · simpa [hσ] using h1
    · exact (h1.const_sub 1).congr_deriv (by simp [hσ])
  have hd1 : deriv ((arch top).arcHeight 0) = fun s => σ * (1 - 2 * s) :=
    funext fun s => (hd s).deriv
  have hd2 : ∀ s, deriv (deriv ((arch top).arcHeight 0)) s = σ * (0 - 2 * 1) := fun s => by
    rw [hd1]
    exact ((((hasDerivAt_id' s).const_mul 2).const_sub 1).congr_deriv
      (by ring : -(2 * 1) = (0 : ℝ) - 2 * 1)).const_mul σ |>.deriv
  have hM : (arch top).IsMorse := by
    refine ⟨fun i s _ _ => ?_, fun j => j.elim0⟩
    rw [Subsingleton.elim i 0, hd2]
    exact mul_ne_zero hσ0 (by norm_num)
  refine ⟨hM, fun p hp => ?_, ?_⟩
  · have h0 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) (hp.2 0).1
    have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) (hp.2 0).2
    simp [arch, TangleB.ofStrands] at h0 h1
    linarith
  · rw [(numMaxima_of_isMorse hM 0).2, hd1]
    rw [show deriv (fun s => σ * (1 - 2 * s)) = fun _ => σ * (0 - 2 * 1) from
      hd1 ▸ funext hd2]
    cases top
    · have e : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ σ * (1 - 2 * s) = 0 ∧ σ * (0 - 2 * 1) < 0}
          = {1 / 2} := by
        ext s
        simp [hσ]
        constructor
        · rintro ⟨-, h⟩
          linarith
        · rintro rfl
          norm_num
      rw [e, Set.ncard_singleton]
      rfl
    · have e : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ σ * (1 - 2 * s) = 0 ∧ σ * (0 - 2 * 1) < 0} = ∅ := by
        ext s
        simp [hσ]
      rw [e, Set.ncard_empty]
      rfl

/-- A strand that returns to the face from which it starts is treated by the same definition:
the only chord diagrams of an arch have isolated chords, so that its integral without framing is
one in all degrees; with the framing number `w` the integral is `exp (w Θ / 2)`, divided by the
integral of the hump when the arch has a maximum, and left as it is when it has a minimum. -/
theorem stringLinkIntegral_arch (top : Bool) (w : Fin 1 → ℤ) (d : ℕ) :
    PowerSeries.coeff d (stringLinkIntegral (arch top) w :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) =
      stringLinkIntegral.normalize 0 (if top then 0 else 1)
        (frame 0 (w 0) (Pi.single 0 1)) d := by
  rw [coeff_stringLinkIntegral, term_eq_of_nested (add_eq_one_of_isChord_arch top),
    (isMorse_arch top).2.2]

/-- The cap and the cup differ: with the zero framing the cup has the integral one, and the term
of degree two of the cap is that of the inverse of the integral of the hump, which is not
zero. -/
theorem stringLinkIntegral_cap_cup :
    stringLinkIntegral (arch true) 0 = 1 ∧
      PowerSeries.coeff 2 (stringLinkIntegral (arch false) 0 :
        PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) ≠ 0 := by
  constructor
  · refine Subtype.ext (PowerSeries.ext fun d => ?_)
    rw [stringLinkIntegral_arch, if_pos rfl, normalize_zero, Pi.zero_apply, frame_zero]
    change _ = PowerSeries.coeff d (1 : PowerSeries _)
    rw [PowerSeries.coeff_one, Pi.single_apply]
  · rw [stringLinkIntegral_arch, if_neg Bool.false_ne_true, normalize_apply_two,
      Pi.zero_apply, frame_zero, Pi.single_eq_of_ne two_ne_zero, Pi.single_eq_same, zero_add,
      humpPower_one_two, map_smul]
    intro h1
    rw [LinearMap.smul_apply] at h1
    exact TangleSpace.connSum_empty_ne_zero ℂ (fun _ : Fin 1 => SiteKind.interval)
      (Or.inl rfl) (TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ)
      ((smul_eq_zero.mp h1).resolve_left (by norm_num))

/-- Off Morse position the formula is kept: the strand with a horizontal inflection point is a
string link in which the height only decreases, no level has a chord and no maximum is counted,
and the formula gives the integral one for the zero framing. -/
theorem stringLinkIntegral_inflectionStrand (h : ℝ) (hh : 0 < h) :
    ¬ (TangleB.inflectionStrand h hh).IsMorse ∧
      stringLinkIntegral (TangleB.inflectionStrand h hh) 0 = 1 := by
  have hanti : StrictAnti ((TangleB.inflectionStrand h hh).arcHeight 0) := by
    intro a b hab
    have h3 : (a - 1 / 2) ^ 3 < (b - 1 / 2) ^ 3 :=
      (show Odd 3 by decide).strictMono_pow (by linarith)
    change h * (1 / 2 - 4 * (b - 1 / 2) ^ 3) < h * (1 / 2 - 4 * (a - 1 / 2) ^ 3)
    exact mul_lt_mul_of_pos_left (by linarith) hh
  have hc : ∀ τ q, ¬ IsChord (TangleB.inflectionStrand h hh) τ q := fun τ q hq =>
    (hanti (isChord_one_strand hq).1).ne' (isChord_one_strand hq).2
  have hn : numMaxima (TangleB.inflectionStrand h hh) 0 = 0 := by
    unfold numMaxima
    convert Set.ncard_empty ℝ using 2
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hmax
    obtain ⟨ε, hε, hmax⟩ := Metric.eventually_nhds_iff.1 hmax
    have h1 := hmax (y := s - ε / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)
    exact absurd h1 (not_le.2 (hanti (by linarith)))
  refine ⟨fun hT => ?_, Subtype.ext (PowerSeries.ext fun d => ?_)⟩
  · have h0 := hT.1 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (TangleB.inflectionStrand h hh).arcHeight 0 =
        fun t => (TangleB.inflectionCurve h t).2.2 from rfl,
      (TangleB.hasDerivAt_inflectionCurve_height h (1 / 2)).deriv,
      TangleB.deriv_deriv_inflectionCurve_height] at h0
    simp at h0
  · rw [coeff_stringLinkIntegral, term_eq_of_nested (fun τ q hq => absurd hq (hc τ q)), hn,
      normalize_zero, Pi.zero_apply, frame_zero]
    change _ = PowerSeries.coeff d (1 : PowerSeries _)
    rw [PowerSeries.coeff_one, Pi.single_apply]

/-! ### Framed tangles -/

/-- A tangle of intervals has a framing exactly when it leaves no face along the `y`-axis, the
direction of the framing at the end points; this includes tangles with returning strands. -/
theorem exists_framing_iff (T : TangleB m 0) :
    (∃ F : FramedTangleB m 0, F.toTangleB = T) ↔
      ∀ i, ((deriv (T.arc i) 0).1 ≠ 0 ∨ (deriv (T.arc i) 0).2.2 ≠ 0) ∧
        ((deriv (T.arc i) 1).1 ≠ 0 ∨ (deriv (T.arc i) 1).2.2 ≠ 0) :=
  FurtherTheory.StringLinkFraming.exists_framed_iff T

/-- The complex coordinate of the horizontal part of the framing vector at a point. -/
private def frameZ (ν : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℂ :=
  ⟨(ν s).1, (ν s).2.1⟩

/-- The framing number is the self-linking of the framing: on the vertical strand every framing
`(-sin θ, -cos θ, 0)` makes a whole number `k` of full right-handed turns, and with `w = k` the
coefficient of `Θ` is `(4πi)⁻¹` times the integral over the levels of `d log (z' - z)` for the
chords between the strand and its push-off `z' = z + ε ν`, as in the limit that defines the
framed integral. -/
theorem exists_term_one_eq_pushOff_integral (h : ℝ) (hh : 0 < h) (F : FramedTangleB 1 0)
    (hF : F.toTangleB = TangleB.risingStrand h hh) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hν : ∀ t, F.arcFrame 0 t = (-Real.sin (θ t), -Real.cos (θ t), 0)) :
    ∃ k : ℤ, θ 1 - θ 0 = -(2 * Real.pi * k) ∧ ∀ ε : ℝ, ε ≠ 0 →
      term F.toTangleB (fun _ => k) 1 =
        ((4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ τ in (0 : ℝ)..h,
            (deriv (fun u : ℝ => planar F.toTangleB 0 (u / h) + ε * frameZ (F.arcFrame 0) (u / h)) τ
                - deriv (fun u : ℝ => planar F.toTangleB 0 (u / h)) τ) /
              ((planar F.toTangleB 0 (τ / h) + ε * frameZ (F.arcFrame 0) (τ / h))
                - planar F.toTangleB 0 (τ / h))) •
          TangleSpace.of ℂ (fun _ : Fin 1 => SiteKind.interval)
            (SmallDiagram.strandChord 0 0) := by
  have harc : ∀ t, F.arc 0 t = (1 / 2, 0, h * t) := fun t =>
    (congrArg (fun S : TangleB 1 0 => S.arc 0 t) hF).trans rfl
  have he : ∀ s : ℝ, F.arcFrame 0 s = (0, -1, 0) → Real.sin (θ s) = 0 ∧ Real.cos (θ s) = 1 := by
    intro s hs
    rw [hν] at hs
    simpa using hs
  obtain ⟨k, hk⟩ := FurtherTheory.StringLinkFraming.exists_int_turns
    (he 1 (F.arcFrame_one 0)) (he 0 (F.arcFrame_zero 0))
  refine ⟨k, by linarith, fun ε hε => ?_⟩
  have hz : ∀ s, planar F.toTangleB 0 s = ((1 / 2 : ℝ) : ℂ) := fun s => by
    apply Complex.ext <;> simp [planar, harc]
  have hf : ∀ s, frameZ (F.arcFrame 0) s = -Complex.I * Complex.exp (-(θ s : ℂ) * Complex.I) := by
    intro s
    apply Complex.ext <;> simp [frameZ, hν, Complex.exp_re, Complex.exp_im]
  have hd : ∀ τ : ℝ, HasDerivAt (fun u : ℝ => -(θ (u / h) : ℂ) * Complex.I)
      (-((deriv θ (τ / h) * (1 / h) : ℝ) : ℂ) * Complex.I) τ := fun τ => by
    have h1 : HasDerivAt (fun u : ℝ => θ (u / h)) (deriv θ (τ / h) * (1 / h)) τ :=
      ((hθ.differentiable one_ne_zero) _).hasDerivAt.comp τ ((hasDerivAt_id' τ).div_const h)
    exact h1.ofReal_comp.neg.mul_const Complex.I
  have hval : ∀ τ : ℝ,
      (deriv (fun u : ℝ => planar F.toTangleB 0 (u / h) + ε * frameZ (F.arcFrame 0) (u / h)) τ
          - deriv (fun u : ℝ => planar F.toTangleB 0 (u / h)) τ) /
        ((planar F.toTangleB 0 (τ / h) + ε * frameZ (F.arcFrame 0) (τ / h))
          - planar F.toTangleB 0 (τ / h))
        = -((deriv θ (τ / h) * (1 / h) : ℝ) : ℂ) * Complex.I := by
    intro τ
    have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    simp only [hz, hf, deriv_const, sub_zero, add_sub_cancel_left]
    rw [((((hd τ).cexp.const_mul (-Complex.I)).const_mul (ε : ℂ)).const_add _).deriv]
    field_simp [Complex.exp_ne_zero, Complex.I_ne_zero]
  have hc : Continuous fun τ : ℝ => -((deriv θ (τ / h) * (1 / h) : ℝ) : ℂ) * Complex.I :=
    ((Complex.continuous_ofReal.comp (((hθ.continuous_deriv le_rfl).comp
      (continuous_id.div_const h)).mul continuous_const)).neg).mul continuous_const
  rw [intervalIntegral.integral_congr fun τ _ => hval τ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) (hc.intervalIntegrable 0 h),
    term_one_of_one_strand, div_self hh.ne', zero_div]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (θ 0 : ℂ) = (θ 1 : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ) := by
    have := congrArg Complex.ofReal hk
    push_cast at this
    rw [← this]
    ring
  rw [hk']
  field_simp [Complex.I_ne_zero]
  ring

/-- The vertical strand whose framing `(sin 2πkt, -cos 2πkt, 0)` makes `k` full right-handed
turns has the integral `exp (k Θ / 2)`, in every degree. -/
theorem stringLinkIntegral_twistedStrand (h : ℝ) (hh : 0 < h) (k : ℤ) (d : ℕ) :
    PowerSeries.coeff d (stringLinkIntegral (FramedTangleB.twistedStrand h hh k).toTangleB
        (fun _ => k) : PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) =
      frame 0 k (Pi.single 0 1) d := by
  have hmono : StrictMono ((TangleB.risingStrand h hh).arcHeight 0) := fun a b hab =>
    mul_lt_mul_of_pos_left hab hh
  rw [FramedTangleB.twistedStrand_toTangle, coeff_stringLinkIntegral,
    term_eq_of_nested fun τ q hq =>
      absurd (isChord_one_strand hq).2 (hmono (isChord_one_strand hq).1).ne]
  have h0 : numMaxima (TangleB.risingStrand h hh) 0 = 0 :=
    numMaxima_eq_zero_of_deriv_ne_zero fun s _ => by
      have hd : HasDerivAt ((TangleB.risingStrand h hh).arcHeight 0) (h * 1) s :=
        (hasDerivAt_id' s).const_mul h
      rw [hd.deriv, mul_one]
      exact hh.ne'
  rw [h0, normalize_zero]

/-- An arch with the blackboard framing, whose diagram has no crossing, is a framed tangle whose
strand returns to the face from which it starts: the zero framing gives the cup the integral one
and the cap the inverse of the integral of the hump. -/
theorem exists_blackboard_arch (top : Bool) :
    ∃ F : FramedTangleB 1 0, F.toTangleB = arch top ∧ F.IsBlackboard ∧
      (∀ s, (F.arc 0 s).2.1 = 0) ∧
      ∀ d, PowerSeries.coeff d (stringLinkIntegral F.toTangleB 0 :
          PowerSeries (TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval))) =
        stringLinkIntegral.normalize 0 (if top then 0 else 1) (Pi.single 0 1) d := by
  have hx : ∀ t, (deriv ((arch top).arc 0) t).1 ≠ 0 := fun t h0 => by
    have hd : DifferentiableAt ℝ ((arch top).arc 0) t :=
      (((arch top).arc_contDiff 0).differentiable (by simp)) t
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv
    have h2 : deriv (fun s : ℝ => (1 : ℝ) / 4 + s / 2) t = 0 := h1.trans h0
    rw [(((hasDerivAt_id' t).div_const 2).const_add _).deriv] at h2
    norm_num at h2
  refine ⟨FramedTangleB.blackboard (arch top)
    (fun i t _ => by rw [Subsingleton.elim i 0]; exact Or.inl (hx t)) (fun j => j.elim0),
    rfl, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, fun _ => rfl, fun d => ?_⟩
  rw [show (FramedTangleB.blackboard (arch top) _ _).toTangleB = arch top from rfl,
    stringLinkIntegral_arch, Pi.zero_apply, frame_zero]

/-! ### The push-off along the framing -/

/-- **The integral of a string link and its push-off.** Let the push-off of `T` by `ε` along the
framing have the complex coordinate `z` and the heights of `T`. The term of degree `d` is the sum
over the lists `W` of feet on the strands, each with `(4πi)^(-d)` times the integral over the levels
`τ` of `∏ ± d log (z_j - z_j')`, summed over the pairings `P` of a point `P (j, false)` of `T` and a
point `P (j, true)` of the push-off at every level. The foot on the push-off is put back onto `T`,
right behind the other foot of its chord if it falls on it. -/
theorem pushedTerm_eq {F : FramedTangleB m 0} {T : TangleB m 0} (hT : F.toTangleB = T) {ε : ℝ}
    {z : Fin m → ℝ → ℂ}
    (hz : ∀ i s, T.arc i s + ε • F.arcFrame i s = ((z i s).re, (z i s).im, T.arcHeight i s))
    (d : ℕ) :
    PushOff.pushedTerm F ε d = ∑ᶠ W : Fin m → List (Fin d × Bool),
      ((4 * Real.pi * Complex.I)⁻¹ ^ d *
        ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
          ∑ᶠ P ∈ {P : Fin d × Bool → Fin m × ℝ |
              (∀ f, (P f).2 ∈ Icc 0 1 ∧ T.arcHeight (P f).1 (P f).2 = τ f.1) ∧
              ∀ i, (W i).Pairwise (fun f g => toLex ((P f).2, f.2) < toLex ((P g).2, g.2)) ∧
                ∀ f, f ∈ W i ↔ (P f).1 = i},
            ∏ j, (sign T (P (j, false)) * sign T (P (j, true)) *
              ((slope T (P (j, false)) - deriv (z (P (j, true)).1) (P (j, true)).2 /
                  deriv (T.arcHeight (P (j, true)).1) (P (j, true)).2) /
                (planar T (P (j, false)).1 (P (j, false)).2 -
                  z (P (j, true)).1 (P (j, true)).2)))) • ofFeet W := by
  subst hT
  have h1 : PushOff.height (PushOff.pushed F ε) = F.arcHeight := by
    funext i s
    change (F.arc i s + ε • F.arcFrame i s).2.2 = _
    rw [hz]
  have h2 : PushOff.planar (PushOff.pushed F ε) = z := by
    funext i s
    change (⟨(F.arc i s + ε • F.arcFrame i s).1, (F.arc i s + ε • F.arcFrame i s).2.1⟩ : ℂ) = _
    rw [hz]
  let e : (Fin d → (Fin m × ℝ) × (Fin m × ℝ)) ≃ (Fin d × Bool → Fin m × ℝ) :=
    { toFun := foot
      invFun := fun Q j => (Q (j, false), Q (j, true))
      left_inv := fun _ => rfl
      right_inv := fun Q => funext fun f => by rcases f with ⟨j, _ | _⟩ <;> rfl }
  have hs : ∀ q, PushOff.sign (PushOff.pushed F ε) q = sign F.toTangleB q := fun q => by
    unfold PushOff.sign
    rw [h1]
    rfl
  unfold PushOff.pushedTerm PushOff.pairTerm PushOff.pairCoefficient
  refine finsum_congr fun W => congrArg (· • ofFeet W) (congrArg _ ?_)
  have hL : {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, PushOff.IsPairLevel F.height F.arc
      (PushOff.pushed F ε) (τ j)} =
      {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel F.toTangleB (τ j)} := by
    ext τ
    refine and_congr_right fun _ => forall_congr' fun j => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun i => forall₂_congr fun s _ => ?_
    rw [h1]
    exact and_self_iff
  rw [hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  refine finsum_mem_eq_of_bijOn e (e.bijOn fun P => ?_) fun P _ => ?_
  · refine and_congr ⟨fun h j => ⟨(h (j, false)).1, (h (j, true)).1, (h (j, false)).2, ?_⟩,
      fun h f => ?_⟩ Iff.rfl
    · rw [h1]
      exact (h (j, true)).2
    · obtain ⟨j, _ | _⟩ := f
      · exact ⟨(h j).1, (h j).2.2.1⟩
      · refine ⟨(h j).2.1, ?_⟩
        have := (h j).2.2.2
        rw [h1] at this
        exact this
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [hs]
    unfold PushOff.pairForm PushOff.slope
    rw [h1, h2]
    rfl

/-- **The framed integral is the limit for small push-offs.** For a horizontal framing with the
framing numbers `w` the integrals of a Morse string link and its push-offs tend to the preliminary
framed integral, in every degree and for every linear function of the diagrams. With the correction
at the maxima they tend to the final integral. -/
theorem tendsto_pushedTerm {F : FramedTangleB m 0} {p : Fin m → ℝ}
    (hT : F.toTangleB.IsStringLink p) (hM : F.toTangleB.IsMorse)
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) {w : Fin m → ℤ}
    (hw : ∀ i, F.framingNumber i = w i) (d : ℕ)
    (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ) :
    Filter.Tendsto (fun ε => f (PushOff.pushedTerm F ε d)) (nhdsWithin 0 (Ioi 0))
        (nhds (f (framedTerm F.toTangleB w d))) ∧
      Filter.Tendsto (fun ε => f ((List.finRange m).foldr
          (fun i y => normalize i (numMaxima F.toTangleB i) y) (PushOff.pushedTerm F ε) d))
        (nhdsWithin 0 (Ioi 0)) (nhds (f (PowerSeries.coeff d (stringLinkIntegral F.toTangleB w :
          PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))))) :=
  ⟨PushOff.tendsto_pushedTerm hT hM hF hw d f, by
    rw [coeff_stringLinkIntegral]
    exact PushOff.tendsto_normalize_pushedTerm hT hM hF hw d f⟩

/-- Every framed Morse string link has integer framing numbers and can be deformed, with the same
curves, to one with a horizontal framing; so its preliminary framed integral is the limit of the
integrals with the push-offs. -/
theorem exists_tendsto_pushedTerm (F : FramedTangleB m 0) {p : Fin m → ℝ}
    (hT : F.toTangleB.IsStringLink p) (hM : F.toTangleB.IsMorse) :
    ∃ (X : FramedTangleB m 0) (w : Fin m → ℤ), X.toTangleB = F.toTangleB ∧ F.FixedEndIsotopic X ∧
      (∀ i, F.framingNumber i = w i) ∧
      ∀ (d : ℕ) (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ),
        Filter.Tendsto (fun ε => f (PushOff.pushedTerm X ε d)) (nhdsWithin 0 (Ioi 0))
          (nhds (f (framedTerm F.toTangleB w d))) := by
  obtain ⟨X, hX, -, hh, hn⟩ := F.exists_horizontal hM
  choose w hw using F.exists_int_framingNumber
  refine ⟨X, w, hX, FramedTangleB.fixedEndIsotopic_of_framingNumber_eq hX.symm (fun j => j.elim0)
    fun i => (hn i).symm, hw, fun d f => ?_⟩
  rw [← hX] at hT hM ⊢
  exact PushOff.tendsto_pushedTerm hT hM (fun i s _ => hh i s) (fun i => (hn i).trans (hw i)) d f

/-- The trivial string link with the framings `(-sin θ, -cos θ, 0)` that make `k i` full
right-handed turns around the strands: the integrals with the push-offs tend to the integral for the
framing numbers `k`. -/
theorem tendsto_pushedTerm_verticalStrands {h : ℝ} (hh : 0 < h) {p : Fin m → ℝ}
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1) {F : FramedTangleB m 0}
    (hF : F.toTangleB = TangleB.verticalStrands 1 h one_pos hh p hp hpw) {θ : Fin m → ℝ → ℝ}
    (hθ : ∀ i, ContDiff ℝ 1 (θ i))
    (hν : ∀ i t, F.arcFrame i t = (-Real.sin (θ i t), -Real.cos (θ i t), 0)) {k : Fin m → ℤ}
    (hk : ∀ i, θ i 1 - θ i 0 = 2 * Real.pi * k i) (d : ℕ)
    (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ) :
    Filter.Tendsto (fun ε => f (PushOff.pushedTerm F ε d)) (nhdsWithin 0 (Ioi 0))
      (nhds (f (PowerSeries.coeff d (stringLinkIntegral F.toTangleB k :
        PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))))) := by
  have hM : F.toTangleB.IsMorse := by
    rw [hF]
    exact TangleB.isMorse_verticalStrands 1 h one_pos hh p hp hpw
  have hT : F.toTangleB.IsStringLink p := by
    rw [hF]
    exact (isStringLink_verticalStrands h hh p hp hpw).1
  have ha : ∀ i t, F.arc i t = (p i, 0, h * (1 - t)) := fun i t =>
    (congrArg (fun T : TangleB m 0 => T.arc i t) hF).trans
      (TangleB.verticalStrands_arc 1 h one_pos hh p hp hpw i t)
  have hw : ∀ i, F.framingNumber i = k i := fun i => by
    rw [F.framingNumber_of_vertical_down i hh (hθ i) (fun t _ => ha i t) fun t _ => hν i t, hk,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hn : ∀ i, numMaxima F.toTangleB i = 0 := fun i => by
    rw [hF, numMaxima_verticalStrands]
  rw [coeff_stringLinkIntegral, term_eq_framedTerm hn]
  exact PushOff.tendsto_pushedTerm hT hM (fun i s _ => by rw [hν]) hw d f

/-! ### The integral of links -/

/-- Where a strand of a tangle runs along a component of a link in `ℝ³`, the sign of a point is
its sign in the Kontsevich integral of the link. -/
theorem sign_eq_integral_sign (T : TangleB m 0) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin m × ℝ) (j : Fin n) (hh : T.arcHeight p.1 =ᶠ[nhds p.2] L.height j) :
    sign T p = integral.sign L (j, p.2) := by
  unfold sign integral.sign
  rw [hh.deriv_eq]

/-- Where two strands of a tangle run along components of a link in `ℝ³`, the form of a chord
between them is its form in the Kontsevich integral of the link. -/
theorem chordForm_eq_integral_chordForm (T : TangleB m 0) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (q : (Fin m × ℝ) × (Fin m × ℝ)) (j j' : Fin n)
    (hz : planar T q.1.1 =ᶠ[nhds q.1.2] integral.planar L j)
    (hh : T.arcHeight q.1.1 =ᶠ[nhds q.1.2] L.height j)
    (hz' : planar T q.2.1 =ᶠ[nhds q.2.2] integral.planar L j')
    (hh' : T.arcHeight q.2.1 =ᶠ[nhds q.2.2] L.height j') :
    chordForm T q = integral.chordForm L ((j, q.1.2), (j', q.2.2)) := by
  unfold chordForm integral.chordForm stringLinkIntegral.slope integral.slope
  rw [hz.deriv_eq, hh.deriv_eq, hz'.deriv_eq, hh'.deriv_eq, hz.eq_of_nhds, hz'.eq_of_nhds]

/-! ### Tangles with closed components -/

/-- The integral of a string link is the case without closed components of the final framed
integral of a framed tangle. That integral is defined for a tangle `T` with `a` arcs and `c`
closed components and framing numbers on all its `a + c` components; when `c = 0` its terms are
the terms of the integral of the string link. The components of a tangle of arcs are intervals,
but the family of their kinds is only propositionally the constant family, so the terms are
compared by a heterogeneous equality. -/
theorem heq_finalFramedTangleIntegral {a c : ℕ} (T : TangleB a c) (w : Fin (a + c) → ℤ)
    (hc : c = 0) (d : ℕ) :
    HEq ((finalFramedTangleIntegral T w).1 d)
      (PowerSeries.coeff d (stringLinkIntegral (hc ▸ T : TangleB a 0)
          (fun i => w (Fin.cast (by rw [hc, Nat.add_zero]) i)) :
        PowerSeries (TangleSpace ℂ (fun _ : Fin a => SiteKind.interval)))) := by
  subst hc
  exact finalFramedTangleIntegral_heq_stringLinkIntegral T w d

end StringLinkSanity

end Kontsevich

end
