/-
Tests for the normalised combinatorial Kontsevich integral of parenthesised tangles.
-/
import Canon.Kontsevich.Combinatorial.Integral.Sanity
import Canon.Kontsevich.Combinatorial.Integral.Tangle
import Canon.Lemmas.FurtherTheory.ShortWords
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.Kontsevich.Combinatorial.HumpPowers
import Canon.Lemmas.Kontsevich.Combinatorial.TangleConjugate
import Canon.Lemmas.Kontsevich.Combinatorial.TangleInvariance
import Canon.Lemmas.Kontsevich.Combinatorial.TangleNormalized
import Canon.Lemmas.Kontsevich.Combinatorial.TangleQTangle

/-!
# Tests for the normalised combinatorial integral of parenthesised tangles

The connected sum with a component does not depend on the place, on one strand it is the product of
chord diagrams on a circle, and on circles it is their connected sum.

The trivial tangle on three strands has the normalised integral `1`, or the associator if it is cut
at a move of brackets.  An arc that is a maximum has chords, and one that is a minimum has none.  A
strand with a maximum and a minimum has the value of the straight strand, and two diagrams of the
unknot have one value.  The values for two associators are conjugate by elements of the two outer
words.  For links it is the normalised integral of link diagrams, and for all tangles the invariant
of q-tangles of Le and Murakami.
-/

noncomputable section

namespace StandardForms.AssociatorIndependence.NormalizedIntegralSanity

open ChordDiagram FurtherTheory Kontsevich StrandChord TangleDiagram TangleSeries
open StrandChord.CompletedChordAlgebra (addStrand double glue pull)
open Kontsevich.ParenthesizedDiagram (humpValue)
open Kontsevich.ParenthesizedDiagramSanity (circle x)
open Kontsevich.CombinatorialIntegralSanity (idThree integral_moveUp integral_nil isUnit_humpValue
  moveUp upUp)
open StatementNotions.CombinatorialKontsevich (toCircles)

variable {R : Type*} [CommRing R] {u v : NonAssocWord Bool} {a c : ℕ}

/-! ### Connected sums -/

/-- **On one strand the connected sum is the product** of chord diagrams on a circle. -/
theorem connectedSum_strand (y : Space.Completed R 1) (z : CompletedChordAlgebra R (Fin 1)) :
    connectedSum (.inl 0 : Fin 1 ⊕ Fin 0) y (TangleSeries.mk (pull R (fun _ => some 0) z)) =
      TangleSeries.mk (pull R (fun _ => some 0) ((closeStrand R).symm (y * closeStrand R z))) := by
  have h : beadOn (.inl 0 : Fin 1 ⊕ Fin 0) = fun _ => some 0 := by
    funext k
    rcases k with k | k
    · rw [Subsingleton.elim k 0]
      rfl
    · exact k.elim0
  rw [connectedSum_mk, h, map_mul (closeStrand R).symm, MulEquiv.symm_apply_apply,
    map_mul (pull R _)]

/-- **The place of the circle does not matter**: it may be put at the lower end of the line. -/
theorem connectedSum_below (l : Fin a ⊕ Fin c) (y : Space.Completed R 1)
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    connectedSum l y (TangleSeries.mk z) =
      TangleSeries.mk (z * pull R (beadOn l) ((closeStrand R).symm y)) :=
  congrArg TangleSeries.mk (CompletedChordAlgebra.commute_pull_beadOn l _ z).eq.symm

/-- **On circles it is the connected sum** of series on circles. -/
theorem toCircles_connectedSum (i : Fin c) (y : Space.Completed R 1) (z : TangleSeries R 0 c) :
    toCircles (connectedSum (.inr i) y z) = Space.Completed.connectedSum i y (toCircles z) :=
  TangleSeries.toCircles_connectedSum i y z

/-! ### Maxima -/

/-- The word of an upward and a downward strand. -/
def upDown : NonAssocWord Bool := .of true * .of false

/-- One maximum, an arc with both ends on the bottom line. -/
def capArc : TangleDiagram 1 upDown 1 0 where
  slices := [⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (1, 1)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- One minimum, an arc with both ends on the top line. -/
def cupArc : TangleDiagram upDown 1 1 0 where
  slices := [⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(0, 1), (0, 0)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- A circle above an arc that is a minimum. -/
def circleArc : TangleDiagram upDown 1 1 1 where
  slices := [⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩,
    ⟨.cap x 0 (hi := by decide), 1, upDown, rfl, rfl, by decide⟩,
    ⟨.cup x 0 (hi := by decide), upDown, 1, rfl, rfl, by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(0, 1), (0, 0)]] ![[(2, 1), (2, 0)]]
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := by decide
  circle_start := by decide

/-- The round circle. -/
def roundCircle : TangleDiagram 1 1 0 1 where
  slices := circle.slices
  joins := rfl
  walk := Sum.elim Fin.elim0 circle.walk
  exhausts := by decide
  arc_chain := fun j => j.elim0
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := by decide
  circle_start := by decide

/-- The hump, an unknot with two maxima. -/
def humpCircle : TangleDiagram 1 1 0 1 where
  slices := ParenthesizedDiagram.hump.slices
  joins := rfl
  walk := Sum.elim Fin.elim0 ParenthesizedDiagram.hump.walk
  exhausts := by decide
  arc_chain := fun j => j.elim0
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := by decide
  circle_start := by decide

/-- A downward strand with one maximum and one minimum. -/
def sArc : TangleDiagram (.of false) (.of false) 1 0 where
  slices :=
    [⟨.cap (x * x) 1 (hi := by decide), .of false, .of false * (.of true * .of false), rfl, rfl,
        by decide⟩,
      ⟨.move false x 0 x x x (hi := by decide), .of false * (.of true * .of false),
        .of false * .of true * .of false, rfl, rfl, by decide⟩,
      ⟨.cup (x * x) 0 (hi := by decide), .of false * .of true * .of false, .of false, rfl, rfl,
        by decide⟩]
  joins := rfl
  walk := Sum.elim (fun _ => [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (1, 2), (2, 2), (3, 0)])
    Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- A downward strand with no level. -/
def straight : TangleDiagram (.of false) (.of false) 1 0 where
  slices := []
  joins := rfl
  walk := Sum.elim (fun _ => [(0, 0)]) Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- The maxima of the two arcs. -/
theorem numMaxima_arcs : capArc.numMaxima (.inl 0) = 1 ∧ cupArc.numMaxima (.inl 0) = 0 := by
  decide

/-- **Every component has its own number of maxima.** -/
theorem numMaxima_values :
    circleArc.numMaxima (.inl 0) = 0 ∧ circleArc.numMaxima (.inr 0) = 1 ∧
      humpCircle.numMaxima (.inr 0) = 2 ∧ sArc.numMaxima (.inl 0) = 1 ∧
      straight.numMaxima (.inl 0) = 0 := by
  decide

/-! ### Values -/

variable [Algebra ℚ R]

/-- Without maxima the normalised integral is the integral. -/
theorem normalizedIntegral_of_eq_zero (T : TangleDiagram u v a c)
    (Φ : CompletedChordAlgebra R (Fin 3)) (h : ∀ l, T.numMaxima l = 0) :
    T.normalizedIntegral Φ = T.integral Φ := by
  rw [TangleDiagram.normalizedIntegral]
  simp only [h, pow_zero]
  induction (List.finRange a).map Sum.inl ++ (List.finRange c).map Sum.inr with
  | nil => rfl
  | cons l L ih => rw [List.foldr_cons, ih, connectedSum_one]

/-- **The trivial tangle on three strands**: cut at a move of brackets from `(+ +) +` below to
`+ (+ +)` above it has the associator as its normalised integral, and without a cut it has `1`. -/
theorem normalizedIntegral_three_strands (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveUp.normalizedIntegral Φ = TangleSeries.mk (glue R
        (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) Φ) ∧
      idThree.normalizedIntegral Φ = TangleSeries.mk 1 :=
  ⟨(normalizedIntegral_of_eq_zero moveUp Φ (by decide)).trans (integral_moveUp Φ),
    (normalizedIntegral_of_eq_zero idThree Φ (by decide)).trans (integral_nil idThree rfl Φ)⟩

omit [Algebra ℚ R] in
/-- Without circles a series on the components is determined by its class. -/
theorem mk_injective :
    Function.Injective (TangleSeries.mk : CompletedChordAlgebra R (Fin a ⊕ Fin 0) → _) := by
  intro x y h
  have h' := (Submodule.Quotient.eq _).1 h
  simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap] at h'
  refine GradedCompletion.ext fun d => sub_eq_zero.1 ?_
  rw [← map_sub]
  refine Submodule.span_induction ?_ rfl ?_ ?_ (h' d)
  · rintro _ ⟨_, j, _⟩
    exact j.elim0
  · intro u v _ _ hu hv
    rw [hu, hv, add_zero]
  · intro r u _ hu
    rw [hu, smul_zero]

/-- **The brackets matter**: with the associator of Knizhnik and Zamolodchikov the two values of the
trivial tangle on three strands differ. -/
theorem normalizedIntegral_three_strands_ne :
    moveUp.normalizedIntegral kzAssociator ≠ idThree.normalizedIntegral kzAssociator := by
  rw [(normalizedIntegral_three_strands kzAssociator).1,
    (normalizedIntegral_three_strands kzAssociator).2]
  intro h
  have hf : ∀ (k : Fin 3) (i : Fin 3 ⊕ Fin 0),
      (some (.inl k) : Option (Fin 3 ⊕ Fin 0)) = some i ↔ i.elim id Fin.elim0 = k := by
    rintro k (i | i)
    · simp [eq_comm]
    · exact i.elim0
  have hp : Function.Injective fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1) := fun i j h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have h1 := congrArg (pull ℂ fun k : Fin 3 => some (.inl k)) (mk_injective h)
  rw [CompletedChordAlgebra.pull_glue_of_injective hf hp, map_one] at h1
  exact StrandChord.kzAssociator_ne_one
    ((CompletedChordAlgebra.glue_self ℂ (fun _ => 1) kzAssociator).symm.trans h1)

/-- **One maximum**: the value at the hump makes up for the normalisation of an arc that is a
maximum, which has no chord. -/
theorem connectedSum_capArc (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    connectedSum (.inl 0) (humpValue Φ) (capArc.normalizedIntegral Φ) = TangleSeries.mk 1 := by
  have h1 : capArc.integral Φ = TangleSeries.mk 1 := by
    show TangleSeries.mk (glue R _ _ _) = _
    rw [CombinatorialIntegralSanity.prod_levelValue_one capArc rfl]
    show TangleSeries.mk (glue R _ _ (pull R _ 1)) = _
    rw [map_one, CompletedChordAlgebra.glue_one (CombinatorialIntegralSanity.injective_place _)]
  show connectedSum (.inl 0) _ (connectedSum (.inl 0) (_ ^ capArc.numMaxima (.inl 0)) _) = _
  rw [numMaxima_arcs.1, pow_one, ← connectedSum_mul, Ring.mul_inverse_cancel _
    (isUnit_humpValue Φ h0), connectedSum_one, h1]
  rfl

/-- **A maximum and a minimum have different values**: the one of an arc that is a maximum has
chords, for every associator. -/
theorem normalizedIntegral_capArc_ne {K : Type*} [Field K] [CharZero K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) :
    capArc.normalizedIntegral Φ ≠ TangleSeries.mk 1 := by
  intro h
  have h1 := connectedSum_capArc Φ hΦ.component_zero
  rw [h, connectedSum_mk, mul_one] at h1
  have h2 := congrArg (pull K fun _ : Fin 1 => some (.inl 0)) (mk_injective h1)
  rw [CompletedChordAlgebra.pull_pull, map_one, show (fun _ : Fin 1 =>
    (some (.inl 0) : Option (Fin 1 ⊕ Fin 0)).bind (beadOn (.inl 0))) = some from
      funext fun i => by rw [Subsingleton.elim i 0]; rfl, CompletedChordAlgebra.pull_some,
    MulEquiv.symm_apply_eq, map_one] at h2
  exact ParenthesizedDiagram.humpValue_pow_ne_one hΦ one_ne_zero ((pow_one _).trans h2)

/-- **The unknot**: the round circle and the hump have the inverse of the value at the hump. -/
theorem toCircles_normalizedIntegral_unknot (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    toCircles (roundCircle.normalizedIntegral Φ) = Ring.inverse (humpValue Φ) ∧
      toCircles (humpCircle.normalizedIntegral Φ) = Ring.inverse (humpValue Φ) :=
  ⟨(toCircles_normalizedIntegral circle roundCircle rfl (fun _ => rfl) Φ).trans
      (CombinatorialIntegralSanity.normalized_circle_hump Φ h0).1,
    (toCircles_normalizedIntegral ParenthesizedDiagram.hump humpCircle rfl (fun _ => rfl) Φ).trans
      (CombinatorialIntegralSanity.normalized_circle_hump Φ h0).2⟩

/-- **One minimum**: an arc that is a minimum has the series without chords. -/
theorem normalizedIntegral_cupArc (Φ : CompletedChordAlgebra R (Fin 3)) :
    cupArc.normalizedIntegral Φ = TangleSeries.mk 1 := by
  rw [normalizedIntegral_of_eq_zero cupArc Φ (by decide)]
  show TangleSeries.mk (glue R _ _ _) = _
  rw [CombinatorialIntegralSanity.prod_levelValue_one cupArc rfl]
  show TangleSeries.mk (glue R _ _ (pull R _ 1)) = _
  rw [map_one, CompletedChordAlgebra.glue_one (CombinatorialIntegralSanity.injective_place _)]

open FiniteTypeFoundations (QTangleDecomposition completedChordsToJacobi
  completedChordsToJacobi_apply nu nu_eq)

/-- Cut open, the value at the hump is the composite of the strand with one minimum and one
maximum. -/
theorem closeStrand_symm_humpValue (Φ : CompletedChordAlgebra R (Fin 3)) :
    (closeStrand R).symm (humpValue Φ) = QTangleDecomposition.zigzag.compositeValue Φ :=
  (MulEquiv.symm_apply_eq _).2 (circleClosure_zigzag Φ).symm

/-- **A maximum and a minimum in a strand do not change the normalised integral**: it is the series
without chords, as for the straight strand. -/
theorem normalizedIntegral_sArc (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    sArc.normalizedIntegral Φ = TangleSeries.mk 1 ∧
      straight.normalizedIntegral Φ = TangleSeries.mk 1 := by
  refine ⟨?_, (normalizedIntegral_of_eq_zero straight Φ (by decide)).trans
    (integral_nil straight rfl Φ)⟩
  have hone : ∀ k : Fin 1 ⊕ Fin 0, k = .inl 0 := by
    rintro (k | k)
    · rw [Subsingleton.elim k 0]
    · exact k.elim0
  have hpl : ∀ s : sArc.Strand, (sArc.componentAt s, (sArc.walk (sArc.componentAt s)).idxOf s.1) =
      ((.inl 0 : Fin 1 ⊕ Fin 0), (sArc.walk (.inl 0)).idxOf s.1) := fun s => by
    rw [hone (sArc.componentAt s)]
  have hS : sArc.composite Φ =
      pull R (beadOn (.inl 0)) ((closeStrand R).symm (humpValue Φ)) := by
    rw [closeStrand_symm_humpValue, QTangleDecomposition.compositeValue,
      CompletedChordAlgebra.pull_glue_of_injective (e := fun _ => .inl 0) ?_
        (QTangleDecomposition.piece_injective _)]
    · exact congrArg (fun q => glue R q (fun s : sArc.Strand =>
        !isUpAt (.of false) sArc.slices s.1) (List.ofFn (sArc.levelValue Φ)).prod) (funext hpl)
    · intro k i
      rw [hone k, Subsingleton.elim i 0]
      exact ⟨fun _ => rfl, fun _ => if_pos rfl⟩
  show connectedSum (.inl 0) (_ ^ sArc.numMaxima (.inl 0)) (TangleSeries.mk (sArc.composite Φ)) = _
  rw [numMaxima_values.2.2.2.1, pow_one, connectedSum_mk, hS, ← map_mul, ← map_mul,
    Ring.inverse_mul_cancel _ (isUnit_humpValue Φ h0), map_one, map_one]

/-- **At most two end points on a line need no brackets**: any bracketings of the same signs give
the same tangle diagrams, with the same normalised integral. -/
theorem normalizedIntegral_of_length_le_two {u' v' : NonAssocWord Bool} (hu : u.length ≤ 2)
    (hv : v.length ≤ 2) (hu' : Level.signList u = Level.signList u')
    (hv' : Level.signList v = Level.signList v') (T : TangleDiagram u v a c)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    ∃ T' : TangleDiagram u' v' a c, T'.slices = T.slices ∧ T'.walk = T.walk ∧
      T'.normalizedIntegral Φ = T.normalizedIntegral Φ := by
  obtain rfl := eq_of_signList_eq hu hu'
  obtain rfl := eq_of_signList_eq hv hv'
  exact ⟨T, rfl, rfl, rfl⟩

/-! ### Associators -/

/-- **The normalised integrals for two associators are conjugate**: there is an invertible element
`F w` for every bracketed word of signs, `1` for the empty word, that takes the values for `Φ` to
those for `Φ'` on all tangles. -/
theorem exists_conjugate {Φ Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (hΦ' : IsAssociator R Φ') :
    ∃ F : (w : NonAssocWord Bool) → (CompletedChordAlgebra R (Fin (NonAssocWord.length w)))ˣ,
      F 1 = 1 ∧ ∀ (u v : NonAssocWord Bool) (a c : ℕ) (T : TangleDiagram u v a c),
        T.normalizedIntegral Φ' =
          T.stackTop (F u).val (T.stackBottom (F v)⁻¹.val (T.normalizedIntegral Φ)) :=
  exists_normalizedIntegral_conjugate hΦ hΦ'

/-! ### Links and q-tangles -/

/-- **Links are the tangles without end points**: every diagram of a link is such a tangle diagram,
and its normalised integral, with the lines closed to circles, is that of the link diagram. -/
theorem exists_normalizedCombinatorialIntegral_eq {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    ∃ T : TangleDiagram 1 1 0 k, T.slices = D.slices ∧
      toCircles (T.normalizedIntegral Φ) = D.normalizedCombinatorialIntegral Φ := by
  obtain ⟨T, hs, hw⟩ := StatementNotions.CombinatorialKontsevich.exists_tangleDiagram D
  exact ⟨T, hs, toCircles_normalizedIntegral D T hs hw Φ⟩

/-- The composite of a tangle diagram is that of the same levels as a `QTangleDecomposition`. -/
theorem compositeValue_eq (T : TangleDiagram u v a c) (E : QTangleDecomposition (Fin a ⊕ Fin c))
    (hl : E.levels = T.slices) (ht : E.top = u) (hw : E.walk = T.walk)
    (Φ : CompletedChordAlgebra R (Fin 3)) : E.compositeValue Φ = T.composite Φ := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  obtain ⟨levels, top, bottom, joins', closed, walk', nd, cov, nn, wa, wc, wst⟩ := E
  obtain rfl : levels = slices := hl
  obtain rfl : top = u := ht
  obtain rfl : walk' = walk := hw
  set T : TangleDiagram top v a c := ⟨levels, joins, walk', ex, ac, as, ast, cc, cs⟩
  set E : QTangleDecomposition (Fin a ⊕ Fin c) :=
    ⟨levels, top, bottom, joins', closed, walk', nd, cov, nn, wa, wc, wst⟩
  have hc : ∀ s : T.Strand, E.componentOf s = T.componentAt s := fun s =>
    (E.componentOf_eq_iff s _).2 (T.mem_walk_componentAt s)
  refine congrArg (fun q => glue R q (fun s : T.Strand => !isUpAt top levels s.1)
    (List.ofFn (T.levelValue Φ)).prod) (funext fun s : T.Strand => ?_)
  show (E.componentOf s, (walk' (E.componentOf s)).idxOf s.1) = _
  rw [hc]

omit [Algebra ℚ R] in
/-- Both kinds of diagrams have the same numbers of maxima. -/
theorem numMaxima_eq (T : TangleDiagram u v a c) (E : QTangleDecomposition (Fin a ⊕ Fin c))
    (hl : E.levels = T.slices) (hw : E.walk = T.walk) (l : Fin a ⊕ Fin c) :
    E.numMaxima l = T.numMaxima l := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  obtain ⟨levels, top, bottom, joins', closed, walk', nd, cov, nn, wa, wc, wst⟩ := E
  obtain rfl : levels = slices := hl
  obtain rfl : walk' = walk := hw
  refine List.countP_congr fun j _ => ?_
  cases levels[j].shape <;> rfl

/-- The normalised integral is the series with one `ν` for each maximum. -/
theorem normalizedIntegral_eq_withNu (T : TangleDiagram u v a c)
    (E : QTangleDecomposition (Fin a ⊕ Fin c)) (hl : E.levels = T.slices) (ht : E.top = u)
    (hw : E.walk = T.walk) (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    T.normalizedIntegral Φ = TangleSeries.mk (E.withNu Φ E.numMaxima) := by
  have hcut : ∀ n, (closeStrand R).symm (Ring.inverse (humpValue Φ) ^ n) = nu Φ ^ n := fun n => by
    have hu := isUnit_humpValue Φ h0
    have hu' := hu.map (closeStrand R).symm
    rw [map_pow, nu_eq, ← closeStrand_symm_humpValue]
    refine congrArg (· ^ n) (hu'.mul_left_cancel ?_)
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one, Ring.mul_inverse_cancel _ hu']
  have hperm : (Finset.univ.toList : List (Fin a ⊕ Fin c)).Perm
      ((List.finRange a).map Sum.inl ++ (List.finRange c).map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun l => ?_
    · refine List.nodup_append.2 ⟨(List.nodup_finRange a).map Sum.inl_injective,
        (List.nodup_finRange c).map Sum.inr_injective, ?_⟩
      simp
    · cases l <;> simp
  refine (hperm.foldr_eq' (f := fun l => connectedSum l (_ ^ T.numMaxima l))
    (fun _ _ _ _ _ => connectedSum_comm _ _ _ _ _) (T.integral Φ)).symm.trans ?_
  unfold QTangleDecomposition.withNu
  induction (Finset.univ.toList : List (Fin a ⊕ Fin c)) with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul, compositeValue_eq T E hl ht hw]
    rfl
  | cons l L ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, mul_assoc, connectedSum_mk, hcut,
      numMaxima_eq T E hl hw]
    rfl

/-- **The universal Vassiliev–Kontsevich invariant of q-tangles**
(`QTangleDecomposition.normalizedValue`) is the normalised integral of parenthesised tangles: every
tangle diagram is such a q-tangle diagram, and one series on the components gives both values. -/
theorem exists_normalizedValue_eq (T : TangleDiagram u v a c)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ∃ E : QTangleDecomposition (Fin a ⊕ Fin c), E.levels = T.slices ∧ E.top = u ∧ E.bottom = v ∧
      E.walk = T.walk ∧ ∃ z : CompletedChordAlgebra R (Fin a ⊕ Fin c),
        TangleSeries.mk z = T.normalizedIntegral Φ ∧
          completedChordsToJacobi R E.closed z = E.normalizedValue Φ := by
  obtain ⟨E, hl, ht, hb, hw, -⟩ := T.exists_qTangleDecomposition
  refine ⟨E, hl, ht, hb, hw, _, (normalizedIntegral_eq_withNu T E hl ht hw Φ h0).symm, ?_⟩
  have hglue : ∀ (l : Fin a ⊕ Fin c) (b : CompletedChordAlgebra R (Fin 1)),
      glue R (fun _ : Fin 1 => (l, 0)) (fun _ => false) b = pull R (beadOn l) b := fun l b => by
    refine GradedCompletion.ext fun d => ?_
    rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull]
    refine (ChordAlgebra.pull_eq_glue_of_injective (e := fun _ => l) (fun k i => ?_) _).symm
    rw [Subsingleton.elim i 0, beadOn, eq_comm (a := l)]
    split_ifs with hk <;> simp [hk]
  rw [QTangleDecomposition.normalizedValue]
  simp only [hglue, ← nu_eq]
  rfl

/-- `T` is a diagram of the framed tangle `S`, as the q-tangle diagram with the same levels, words
and walks is. -/
def Presents (T : TangleDiagram u v a c) (S : FramedTangleB a c) : Prop :=
  ∃ E : QTangleDecomposition (Fin a ⊕ Fin c), E.levels = T.slices ∧ E.top = u ∧ E.bottom = v ∧
    E.walk = T.walk ∧ E.Presents (Equiv.refl _) S

/-- **The normalised integral depends only on the framed tangle and the two outer words**, for a
group-like associator: two diagrams of one framed tangle have series on the components with the
same Jacobi diagrams. -/
theorem exists_completedChordsToJacobi_eq {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {S : FramedTangleB a c}
    {T T' : TangleDiagram u v a c} (hT : Presents T S) (hT' : Presents T' S) :
    ∃ z z' : CompletedChordAlgebra ℚ (Fin a ⊕ Fin c), TangleSeries.mk z = T.normalizedIntegral Φ ∧
      TangleSeries.mk z' = T'.normalizedIntegral Φ ∧
        completedChordsToJacobi ℚ Sum.isRight z = completedChordsToJacobi ℚ Sum.isRight z' := by
  obtain ⟨E, hl, ht, hb, hw, hE⟩ := hT
  obtain ⟨E', hl', ht', hb', hw', hE'⟩ := hT'
  refine ⟨_, _, (normalizedIntegral_eq_withNu T E hl ht hw Φ hΦ.component_zero).symm,
    (normalizedIntegral_eq_withNu T' E' hl' ht' hw' Φ hΦ.component_zero).symm, ?_⟩
  obtain ⟨P, z, hP, -⟩ := hE.exists_endsMatch
  have h := hE.withNu_numMaxima_eq hΦ hG hE' (ht.trans ht'.symm) (hb.trans hb'.symm)
  rwa [show E.closed = Sum.isRight from funext hP.closed] at h

/-- **A tangle without circles** has the same normalised integral from all its diagrams with the
same outer words. -/
theorem normalizedIntegral_eq_of_presents {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {S : FramedTangleB a 0}
    {T T' : TangleDiagram u v a 0} (hT : Presents T S) (hT' : Presents T' S) :
    T.normalizedIntegral Φ = T'.normalizedIntegral Φ := by
  obtain ⟨z, z', hz, hz', h⟩ := exists_completedChordsToJacobi_eq hΦ hG hT hT'
  have hcl : (Sum.isRight : Fin a ⊕ Fin 0 → Bool) = fun _ => false := funext fun l => by
    rcases l with l | l
    · rfl
    · exact l.elim0
  rw [hcl] at h
  rw [← hz, ← hz']
  refine congrArg _ (GradedCompletion.ext fun d =>
    Jacobi.StrandResolution.chordsToJacobi_injective ℚ ?_)
  rw [← completedChordsToJacobi_apply, h, completedChordsToJacobi_apply]

end StandardForms.AssociatorIndependence.NormalizedIntegralSanity

end
