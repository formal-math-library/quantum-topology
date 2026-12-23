/-
Tests for `Canon.Kontsevich.FinalFramedTangle`: the components of a tangle, tangles without closed
components, the terms of degree zero, one and two, closed components, Morse tangles, the round
circle in all degrees, as a tangle and as a knot, and a strand beside a horizontal ring, off
Morse position.
-/
import Canon.Kontsevich.FinalFramedTangle
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.StringLink.Sanity
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.OneComponent
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Kontsevich.MiddleStrandFeet
import Canon.Tangle.Morse.Sanity

/-!
# Tests for the final framed Kontsevich integral of a framed tangle

* The components: the arcs of a tangle come first and are intervals, with the parameters in
  `[0, 1]`; its closed components come last and are circles, with the parameters in `[0, 1)`.
* Tangles without closed components: the chords, their signs and forms, the regular levels, the
  coefficients and the numbers of maxima are those of the Kontsevich integral of a string link,
  and the final framed integral of such a tangle has the terms of that integral. Hence the twist
  of two strands through the angle `a` has the chord between the strands with the coefficient
  `-a / (2π)` in degree one and the two parallel chords with `(a / (2π))² / 2` in degree two,
  and the S-shaped strand has one maximum. With the second strand of the twist reversed the
  chord joins a descending and an ascending strand, and its coefficient is `a / (2π)`: the sign
  `(-1)^↓`.
* The action on a component: it is unital and compatible with the product of series, and its
  terms of degree zero, one and two are spelled out.
* Degrees zero, one and two, for every tangle: the integral begins with the diagram without
  chords; its term of degree one is that of the integral without framing plus `w i / 2` times
  the isolated chord on every component, so that the integral tells any two framings of a tangle
  apart; the normalisation changes nothing in degree one and adds `m_i / 24` times `Θ² - X` on
  every component in degree two; it does nothing for a tangle without maxima.
* Closed components: the class of a chord diagram does not depend on the point at which a
  closed component is cut, while on arcs the order of the feet matters: two chords that meet on
  a middle component give one class on three closed components and two classes on three arcs.
  The deframing kills the isolated chord. For a tangle with one
  closed component, a framed knot in the box, the term of degree one is `w / 2` times the
  isolated chord, which vanishes for the zero framing only.
* The round circle in a vertical plane has one maximum, so its integral is divided once by the
  integral of the hump: its term of degree two is that of `Z^fr` plus `(Θ² - X) / 24`, and the
  final framed integral is not the framed integral before the normalisation.
* Morse tangles, the position in which the source takes its tangles: the maxima of the height on
  every component, an arc or a closed curve, are finitely many, and they are the critical points
  with negative second derivative.
* A framed knot in Morse position in all degrees: the horizontal chords of the round circle are
  nested or apart, so every chord diagram of a pairing has an isolated chord, which the deframing
  kills; the integral without the framing is trivial and the final framed integral is
  `Z^fr(H)⁻¹ # exp (f Θ / 2)`. These are the framed integral and the final framed integral of
  the round unknot, a knot, with the same framing.
* Off Morse position, where the source defines nothing and the formula is kept: a descending
  strand beside a horizontal ring is not a Morse tangle; no level has a chord, the ring is
  counted without maxima, and the formula gives `exp (w₀ Θ / 2)` on the strand times
  `exp (w₁ Θ / 2)` on the ring.
* The integral of links: the signs and the forms of the chords are those of the Kontsevich
  integral of a link along which the components run.
-/

noncomputable section

namespace Kontsevich

namespace FinalFramedTangleSanity

open Jacobi MeasureTheory Set ChordDiagram finalFramedTangleIntegral
open stringLinkIntegral (IsFeetCode IsFeetOf foot feetDiagram selfChords isolated framingFactor
  humpPower)

open scoped Manifold

variable {a c m : ℕ}

/-! ### The components of a tangle -/

/-- The first `a` components of a tangle with `a` arcs are intervals. -/
theorem kind_castAdd (a c : ℕ) (i : Fin a) :
    kind a c (Fin.castAdd c i) = SiteKind.interval := by
  simp [kind]

/-- The last `c` components of a tangle with `c` closed components are circles. -/
theorem kind_natAdd (a c : ℕ) (j : Fin c) : kind a c (Fin.natAdd a j) = SiteKind.circle := by
  simp [kind]

/-- The first components of a tangle are its arcs. -/
theorem point_castAdd (T : TangleB a c) (i : Fin a) : point T (Fin.castAdd c i) = T.arc i :=
  Fin.append_left _ _ i

/-- The last components of a tangle are its closed components. -/
theorem point_natAdd (T : TangleB a c) (j : Fin c) : point T (Fin.natAdd a j) = T.circle j :=
  Fin.append_right _ _ j

/-- The height along an arc is the height of the tangle along that arc. -/
theorem height_castAdd (T : TangleB a c) (i : Fin a) :
    height T (Fin.castAdd c i) = T.arcHeight i := by
  funext s
  unfold height TangleB.arcHeight
  rw [point_castAdd]

/-- The height along a closed component is the height of the tangle along that component. -/
theorem height_natAdd (T : TangleB a c) (j : Fin c) :
    height T (Fin.natAdd a j) = T.circleHeight j := by
  funext s
  unfold height TangleB.circleHeight
  rw [point_natAdd]

/-- The points of an arc have the parameters in `[0, 1]`, and its inner points those in
`(0, 1)`. -/
theorem parameters_castAdd (a c : ℕ) (i : Fin a) :
    parameters a c (Fin.castAdd c i) = Icc (0 : ℝ) 1 ∧
      innerParameters a c (Fin.castAdd c i) = Ioo (0 : ℝ) 1 :=
  ⟨Fin.append_left _ _ i, Fin.append_left _ _ i⟩

/-- The points of a closed component have the parameters in `[0, 1)`, each point once. -/
theorem parameters_natAdd (a c : ℕ) (j : Fin c) :
    parameters a c (Fin.natAdd a j) = Ico (0 : ℝ) 1 ∧
      innerParameters a c (Fin.natAdd a j) = Ico (0 : ℝ) 1 :=
  ⟨Fin.append_right _ _ j, Fin.append_right _ _ j⟩

/-! ### Tangles without closed components: the integral of a string link -/

/-- The components of a tangle without closed components are intervals. -/
theorem kind_zero (m : ℕ) : kind m 0 = fun _ => SiteKind.interval := by
  funext i
  exact Fin.append_left _ _ i

/-- The components of a tangle without closed components are its arcs. -/
theorem point_eq_arc (T : TangleB m 0) : point T = T.arc := by
  funext i
  exact Fin.append_left T.arc T.circle i

/-- The parameters on a tangle without closed components are those of its arcs. -/
theorem parameters_zero (m : ℕ) : parameters m 0 = fun _ => Icc (0 : ℝ) 1 := by
  funext i
  exact Fin.append_left _ _ i

/-- The inner parameters on a tangle without closed components are those of its arcs. -/
theorem innerParameters_zero (m : ℕ) : innerParameters m 0 = fun _ => Ioo (0 : ℝ) 1 := by
  funext i
  exact Fin.append_left _ _ i

/-- On a tangle without closed components the height is the height along the arcs. -/
theorem height_eq_arcHeight (T : TangleB m 0) : height T = T.arcHeight := by
  funext i s
  unfold height TangleB.arcHeight
  rw [point_eq_arc]

/-- On a tangle without closed components the complex coordinate is that of the integral of a
string link. -/
theorem planar_eq (T : TangleB m 0) : planar T = stringLinkIntegral.planar T := by
  funext i s
  unfold planar stringLinkIntegral.planar
  rw [point_eq_arc]

/-- On a tangle without closed components the horizontal chords are those of the integral of a
string link. -/
theorem isChord_iff (T : TangleB m 0) (τ : ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) :
    IsChord T τ q ↔ stringLinkIntegral.IsChord T τ q := by
  unfold IsChord stringLinkIntegral.IsChord
  rw [parameters_zero, height_eq_arcHeight]

/-- On a tangle without closed components the signs of the points are those of the integral of
a string link. -/
theorem sign_eq (T : TangleB m 0) : sign T = stringLinkIntegral.sign T := by
  funext p
  unfold sign stringLinkIntegral.sign
  rw [height_eq_arcHeight]

/-- The arrow of the source. Both strands of the twist of two strands run downwards, and every
point of the twist has the sign `-1`. -/
theorem sign_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) (q : Fin 2 × ℝ) :
    sign (TangleB.twoHelix h hh a ha) q = -1 := by
  rw [sign_eq]
  exact StringLinkSanity.sign_twoHelix h hh a ha q

/-- On a tangle without closed components the forms of the chords are those of the integral of
a string link. -/
theorem chordForm_eq (T : TangleB m 0) : chordForm T = stringLinkIntegral.chordForm T := by
  funext q
  unfold chordForm stringLinkIntegral.chordForm finalFramedTangleIntegral.slope
    stringLinkIntegral.slope
  rw [height_eq_arcHeight, planar_eq]

/-- On a tangle without closed components the regular levels are those of the integral of a
string link. -/
theorem isRegularLevel_iff (T : TangleB m 0) (τ : ℝ) :
    IsRegularLevel T τ ↔ stringLinkIntegral.IsRegularLevel T τ := by
  unfold IsRegularLevel stringLinkIntegral.IsRegularLevel
  rw [parameters_zero, height_eq_arcHeight]
  exact Iff.rfl

/-- On a tangle without closed components the coefficient of a chord diagram is its coefficient
in the integral of a string link. -/
theorem coefficient_eq_stringLinkIntegral (T : TangleB m 0) (d : ℕ)
    (W : Fin m → List (Fin d × Bool)) :
    coefficient T d W = stringLinkIntegral.coefficient T d W := by
  unfold coefficient stringLinkIntegral.coefficient
  simp only [isRegularLevel_iff, isChord_iff, sign_eq, chordForm_eq]
  rfl

/-- On a tangle without closed components the number of maxima on a component is the number of
maxima inside the strand. -/
theorem numMaxima_eq_stringLinkIntegral (T : TangleB m 0) (i : Fin m) :
    numMaxima T i = stringLinkIntegral.numMaxima T i := by
  unfold numMaxima stringLinkIntegral.numMaxima
  rw [innerParameters_zero, height_eq_arcHeight]

/-- On components that are all intervals the class of a chord diagram and its deframing are
those of the integral of a string link. -/
theorem ofFeet_interval {n d : ℕ} (W : Fin n → List (Fin d × Bool)) :
    ofFeet (fun _ : Fin n => SiteKind.interval) W = stringLinkIntegral.ofFeet W ∧
      deframed (fun _ : Fin n => SiteKind.interval) W = stringLinkIntegral.deframed W :=
  ⟨rfl, rfl⟩

/-- On a tangle without closed components the integral without framing is that of the string
link. -/
theorem unframedTerm_heq (T : TangleB m 0) :
    HEq (unframedTerm T) (stringLinkIntegral.unframedTerm T) := by
  have key : ∀ κ : Fin m → SiteKind, κ = (fun _ => SiteKind.interval) →
      HEq (fun d => ∑ᶠ W : Fin m → List (Fin d × Bool), coefficient T d W • deframed κ W)
        (stringLinkIntegral.unframedTerm T) := by
    rintro κ rfl
    refine heq_of_eq (funext fun d => ?_)
    unfold stringLinkIntegral.unframedTerm
    simp only [coefficient_eq_stringLinkIntegral]
    rfl
  exact key _ (kind_zero m)

/-- Acting along the components of a list by equal series gives equal results, whatever the
name of the kinds of the components. -/
theorem foldr_act_heq {n : ℕ} {κ κ' : Fin n → SiteKind} (h : κ = κ')
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hκ' : ∀ i, κ' i = SiteKind.interval ∨ κ' i = SiteKind.circle)
    {x x' : Fin n → ℕ → ClosedSpace ℂ} (hx : x = x') (l : List (Fin n))
    {y : ℕ → TangleSpace ℂ κ} {y' : ℕ → TangleSpace ℂ κ'} (hy : HEq y y') :
    HEq (l.foldr (fun i y => act κ i (hκ i) (x i) y) y)
      (l.foldr (fun i y => act κ' i (hκ' i) (x' i) y) y') := by
  subst h hx
  cases hy
  rfl

/-- On a tangle without closed components the framed integral is that of the string link. -/
theorem framedTerm_heq (T : TangleB m 0) (w : Fin m → ℤ) :
    HEq (framedTerm T w) (stringLinkIntegral.framedTerm T w) :=
  foldr_act_heq (kind_zero m) (kind_eq m 0) (fun _ => Or.inl rfl)
    (x := fun i => framingFactor (w i)) rfl (List.finRange m) (unframedTerm_heq T)

/-- Equal series have equal terms, whatever the name of the kinds of the components. -/
theorem heq_apply {n : ℕ} {κ κ' : Fin n → SiteKind} (h : κ = κ') {y : ℕ → TangleSpace ℂ κ}
    {y' : ℕ → TangleSpace ℂ κ'} (hy : HEq y y') (d : ℕ) : HEq (y d) (y' d) := by
  subst h
  cases hy
  rfl

/-- On a tangle without closed components the terms of the final framed integral are the terms
of the Kontsevich integral of a string link, in the same space: the components are intervals. -/
theorem term_heq (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    HEq (term T w d) (stringLinkIntegral.term T w d) :=
  heq_apply (kind_zero m) (foldr_act_heq (kind_zero m) (kind_eq m 0) (fun _ => Or.inl rfl)
    (x := fun i => humpPower (numMaxima T i))
    (funext fun i => by rw [numMaxima_eq_stringLinkIntegral]) (List.finRange m)
    (framedTerm_heq T w)) d

/-- The final framed integral of a framed tangle without closed components is the Kontsevich
integral of the string link: the two series have the same terms. -/
theorem finalFramedTangleIntegral_heq_stringLinkIntegral (T : TangleB m 0) (w : Fin m → ℤ)
    (d : ℕ) :
    HEq ((finalFramedTangleIntegral T w).1 d)
      (PowerSeries.coeff d (stringLinkIntegral T w :
        PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))) := by
  rw [StringLinkSanity.coeff_stringLinkIntegral]
  exact term_heq T w d

/-- An equation between a term of the integral of a string link and a multiple of a chord
diagram on strands holds for the final framed integral of the tangle. -/
theorem eq_smul_ofFeet_of_heq {n d : ℕ} {κ : Fin n → SiteKind}
    (hκ : κ = fun _ => SiteKind.interval) {x : TangleSpace ℂ κ}
    {x' : TangleSpace ℂ (fun _ : Fin n => SiteKind.interval)} (h : HEq x x') {z : ℂ}
    {W : Fin n → List (Fin d × Bool)} (hx' : x' = z • stringLinkIntegral.ofFeet W) :
    x = z • ofFeet κ W := by
  subst hκ
  cases h
  exact hx'

/-- The coefficients of degree one of the twist of two strands through the angle `a`: the chord
from the first strand to the second has the coefficient `-a / (2π)`, which is `-1/2` for the
half twist, and every other chord diagram has the coefficient zero. -/
theorem coefficient_twoHelix_one (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    (W : Fin (2 + 0) → List (Fin 1 × Bool)) :
    coefficient (TangleB.twoHelix h hh a ha) 1 W =
      if W = ![[(0, false)], [(0, true)]] then -(a : ℂ) / (2 * (Real.pi : ℂ)) else 0 := by
  rw [coefficient_eq_stringLinkIntegral]
  exact StringLinkSanity.coefficient_twoHelix_one h hh a ha W

/-- The term of degree one of the final framed integral of the twist of two strands through the
angle `a`, with the zero framing: the chord from the first strand to the second, with the
coefficient `-a / (2π)`. -/
theorem term_twoHelix_one (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (finalFramedTangleIntegral (TangleB.twoHelix h hh a ha) 0).1 1 =
      (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (kind 2 0) (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) :=
  eq_smul_ofFeet_of_heq (kind_zero 2) (term_heq (TangleB.twoHelix h hh a ha) 0 1)
    (StringLinkSanity.term_twoHelix_one h hh a ha)

/-- The term of degree two of the final framed integral of the twist of two strands through the
angle `a`, with the zero framing: the two parallel chords between the strands, with the
coefficient `(a / (2π))² / 2`. -/
theorem term_twoHelix_two (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (finalFramedTangleIntegral (TangleB.twoHelix h hh a ha) 0).1 2 =
      (((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2) •
        ofFeet (kind 2 0) (![[(0, false), (1, false)], [(0, true), (1, true)]] :
          Fin 2 → List (Fin 2 × Bool)) :=
  eq_smul_ofFeet_of_heq (kind_zero 2) (term_heq (TangleB.twoHelix h hh a ha) 0 2)
    (StringLinkSanity.term_twoHelix_two h hh a ha)

/-- The sign `(-1)^↓`. When the second strand of the twist through the angle `a` is reversed,
the chord between the strands joins a descending and an ascending strand, and the term of degree
one of the final framed integral is `a / (2π)` times the chord: the opposite of the term for the
twist itself, where both strands descend. -/
theorem term_reverseArcs_twoHelix_one (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (finalFramedTangleIntegral ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0).1 1 =
      ((a : ℂ) / (2 * (Real.pi : ℂ))) •
        ofFeet (kind 2 0) (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) :=
  eq_smul_ofFeet_of_heq (kind_zero 2)
    (finalFramedTangleIntegral_heq_stringLinkIntegral
      ((TangleB.twoHelix h hh a ha).reverseArcs ![false, true]) 0 1)
    (StringLinkSanity.coeff_one_stringLinkIntegral_reverseArcs_twoHelix h hh a ha).1

/-- The S-shaped strand, which runs down, up and down again, has one maximum. -/
theorem numMaxima_humpKnot (h : ℝ) (hh : 0 < h) : numMaxima (TangleB.humpKnot h hh) 0 = 1 := by
  rw [numMaxima_eq_stringLinkIntegral]
  exact StringLinkSanity.numMaxima_humpKnot h hh

/-! ### Degree zero -/

section Generic

variable {n : ℕ} (κ : Fin n → SiteKind)

/-- The chord diagram without chords is the empty diagram, on components of any kinds. -/
theorem iso_empty_feetDiagram (W : Fin n → List (Fin 0 × Bool)) (hW : IsFeetCode W) :
    TangleDiagram.Iso κ (TangleDiagram.empty (Fin n)) (feetDiagram W hW) := by
  have f : Empty ≃ Fin 0 := (Equiv.equivEmpty (Fin 0)).symm
  have g : Empty ≃ Fin 0 × Bool := (Equiv.equivEmpty (Fin 0 × Bool)).symm
  refine TangleDiagram.Iso.of_pair (D := TangleDiagram.empty (Fin n)) (E := feetDiagram W hW)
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

/-- The class of the chord diagram without chords is the class of the empty diagram. -/
theorem ofFeet_degree_zero (W : Fin n → List (Fin 0 × Bool)) :
    ofFeet κ W = TangleSpace.of ℂ κ (TangleDiagram.empty (Fin n)) := by
  have hW : IsFeetCode W := by
    rw [StringLinkSanity.eq_nil_of_degree_zero W]
    exact StringLinkSanity.isFeetCode_nil
  unfold ofFeet
  rw [dif_pos hW]
  exact TangleSpace.of_iso (iso_empty_feetDiagram κ W hW)

/-- The deframing of a chord diagram without a chord that has both feet on one component is the
diagram itself. -/
theorem deframed_of_selfChords_eq_empty {d : ℕ} {W : Fin n → List (Fin d × Bool)}
    (h : selfChords W = ∅) : deframed κ W = ofFeet κ W := by
  unfold deframed
  rw [h, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
    StringLinkSanity.isolated_empty]

theorem deframed_degree_zero (W : Fin n → List (Fin 0 × Bool)) :
    deframed κ W = TangleSpace.of ℂ κ (TangleDiagram.empty (Fin n)) := by
  rw [deframed_of_selfChords_eq_empty, ofFeet_degree_zero]
  exact Finset.eq_empty_of_isEmpty _

/-! ### The action of a series of diagrams on a circle -/

/-- A series that begins with the unit does not change the term of degree zero. -/
theorem act_apply_zero (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {x : ℕ → ClosedSpace ℂ} (hx : x 0 = 1) (y : ℕ → TangleSpace ℂ κ) :
    act κ i hi x y 0 = y 0 := by
  unfold act
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- In degree one a series that begins with the unit adds its term of degree one, joined to the
term of degree zero along the component. -/
theorem act_apply_one (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {x : ℕ → ClosedSpace ℂ} (hx : x 0 = 1) (y : ℕ → TangleSpace ℂ κ) :
    act κ i hi x y 1 = y 1 + TangleSpace.connSum ℂ κ i hi (x 1) (y 0) := by
  unfold act
  have h : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, hx]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- In degree two a series that begins with the unit adds its term of degree one, joined to the
term of degree one, and its term of degree two, joined to the term of degree zero. -/
theorem act_apply_two (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {x : ℕ → ClosedSpace ℂ} (hx : x 0 = 1) (y : ℕ → TangleSpace ℂ κ) :
    act κ i hi x y 2 = y 2 + TangleSpace.connSum ℂ κ i hi (x 1) (y 1)
      + TangleSpace.connSum ℂ κ i hi (x 2) (y 0) := by
  unfold act
  have h : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hx,
    add_assoc]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- The unit series acts as the identity. -/
theorem act_one (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {x : ℕ → ClosedSpace ℂ} (hx : ∀ e, x e = if e = 0 then 1 else 0)
    (y : ℕ → TangleSpace ℂ κ) : act κ i hi x y = y := by
  funext d
  unfold act
  rw [Finset.sum_eq_single (0, d)]
  · rw [hx, if_pos rfl]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      ext <;> simp_all
    rw [hx, if_neg h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) h

/-- Acting by two series one after the other is acting by their product, for the connected sum
of diagrams on a circle: the series of diagrams on a circle act as an algebra. -/
theorem act_act (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (x x' : ℕ → ClosedSpace ℂ) (y : ℕ → TangleSpace ℂ κ) :
    act κ i hi x (act κ i hi x' y) =
      act κ i hi (fun e => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, x p.1 * x' p.2) y := by
  funext d
  unfold act
  simp only [map_sum, LinearMap.sum_apply, ClosedSpace.mul_def,
    TangleSpace.connSum_connSum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨a, _b⟩, ⟨c, e⟩⟩ ↦ ⟨(a + c, e), (a, c)⟩)
    (fun ⟨⟨_r, s⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b + s), (b, s)⟩) <;> aesop (add simp [add_assoc])

/-- The chord of a circle, joined to a component of the diagram without chords, is the isolated
chord on that component. -/
theorem connSum_strut_empty (i : Fin n) (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle) :
    TangleSpace.connSum ℂ κ i hi
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut)
        (TangleSpace.of ℂ κ (TangleDiagram.empty (Fin n)))
      = TangleSpace.of ℂ κ (SmallDiagram.strandChord i i) := by
  rw [TangleSpace.connSum_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := SmallDiagram.strandChord i i)
    (E := TangleDiagram.unionAt i SmallDiagram.strut (TangleDiagram.empty (Fin n)))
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

end Generic

/-! ### The integral in degrees zero, one and two -/

/-- In degree zero the coefficient of the diagram without chords is one. -/
theorem coefficient_zero (T : TangleB a c) (W : Fin (a + c) → List (Fin 0 × Bool)) :
    coefficient T 0 W = 1 := by
  unfold coefficient
  rw [pow_zero, one_mul]
  have hset : {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 1 := by
    intro τ
    have : {P : Fin 0 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W} = Set.univ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun j => j.elim0, fun i => ?_⟩
      rw [StringLinkSanity.eq_nil_of_degree_zero W]
      exact ⟨List.Pairwise.nil, fun f => f.1.elim0⟩
    rw [this, finsum_mem_univ,
      finsum_eq_single _ (default : Fin 0 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ))]
    · simp
    · intro P hP
      exact absurd (Subsingleton.elim P default) hP
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- Before the framing and the normalisation, the integral of a tangle begins with the diagram
without chords. -/
theorem unframedTerm_zero (T : TangleB a c) :
    unframedTerm T 0 = TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) := by
  unfold unframedTerm
  rw [finsum_eq_single _ (fun _ : Fin (a + c) => ([] : List (Fin 0 × Bool)))]
  · rw [coefficient_zero, one_smul, deframed_degree_zero]
  · intro W hW
    exact absurd (StringLinkSanity.eq_nil_of_degree_zero W) hW

/-- If all coefficients of degree `d` vanish, so does the term of degree `d` of the integral
without framing. -/
theorem unframedTerm_eq_zero {T : TangleB a c} {d : ℕ} (h : ∀ W, coefficient T d W = 0) :
    unframedTerm T d = 0 := by
  unfold unframedTerm
  refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
  rw [h W, zero_smul]

/-- If only one chord diagram has a coefficient in degree `d`, the term of degree `d` of the
integral without framing is that coefficient times the deframing of the diagram. -/
theorem unframedTerm_eq_single {T : TangleB a c} {d : ℕ}
    (W₀ : Fin (a + c) → List (Fin d × Bool)) (h : ∀ W, W ≠ W₀ → coefficient T d W = 0) :
    unframedTerm T d = coefficient T d W₀ • deframed (kind a c) W₀ := by
  unfold unframedTerm
  refine finsum_eq_single _ W₀ fun W hW => ?_
  rw [h W hW, zero_smul]

/-- With the zero framing the framed integral is the integral of the tangle without framing. -/
theorem framedTerm_zero_framing (T : TangleB a c) : framedTerm T 0 = unframedTerm T := by
  unfold framedTerm
  induction List.finRange (a + c) with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    exact act_one _ i _ StringLinkSanity.framingFactor_zero _

/-- The framed integral of a tangle begins with the diagram without chords. -/
theorem framedTerm_apply_zero (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    framedTerm T w 0 = TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) := by
  unfold framedTerm
  induction List.finRange (a + c) with
  | nil => exact unframedTerm_zero T
  | cons i l ih =>
    rw [List.foldr_cons, act_apply_zero _ i _ (StringLinkSanity.framingFactor_apply_zero _), ih]

/-- The term of degree one of the framed integral of a tangle: the term of degree one of the
integral without framing plus, for every component, half its framing number times the isolated
chord on the component. -/
theorem framedTerm_apply_one (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    framedTerm T w 1 = unframedTerm T 1 + ∑ i, ((w i : ℂ) / 2) •
      TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i) := by
  have key : ∀ l : List (Fin (a + c)),
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (framingFactor (w i)) y)
          (unframedTerm T) 0 = TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) ∧
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (framingFactor (w i)) y)
          (unframedTerm T) 1 =
        unframedTerm T 1 + (l.map fun i => ((w i : ℂ) / 2) •
          TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i)).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨unframedTerm_zero T, by rw [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]⟩
    | cons i l ih =>
      refine ⟨by rw [List.foldr_cons,
        act_apply_zero _ i _ (StringLinkSanity.framingFactor_apply_zero _), ih.1], ?_⟩
      rw [List.foldr_cons, act_apply_one _ i _ (StringLinkSanity.framingFactor_apply_zero _),
        ih.1, ih.2, StringLinkSanity.framingFactor_apply_one, map_smul, LinearMap.smul_apply,
        connSum_strut_empty, List.map_cons, List.sum_cons]
      abel
  unfold framedTerm
  rw [(key _).2, Fin.sum_univ_def]

/-- The final framed integral of a tangle begins with the diagram without chords. -/
theorem term_zero (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    (finalFramedTangleIntegral T w).1 0 =
      TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) := by
  change term T w 0 = _
  unfold term
  induction List.finRange (a + c) with
  | nil => exact framedTerm_apply_zero T w
  | cons i l ih =>
    rw [List.foldr_cons, act_apply_zero _ i _ (StringLinkSanity.humpPower_apply_zero _), ih]

/-- The normalisation at the maxima does not change the term of degree one. -/
theorem term_one (T : TangleB a c) (w : Fin (a + c) → ℤ) : term T w 1 = framedTerm T w 1 := by
  have key : ∀ l : List (Fin (a + c)),
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (humpPower (numMaxima T i)) y)
          (framedTerm T w) 0 = framedTerm T w 0 ∧
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (humpPower (numMaxima T i)) y)
          (framedTerm T w) 1 = framedTerm T w 1 := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons i l ih =>
      refine ⟨by rw [List.foldr_cons,
        act_apply_zero _ i _ (StringLinkSanity.humpPower_apply_zero _), ih.1], ?_⟩
      rw [List.foldr_cons, act_apply_one _ i _ (StringLinkSanity.humpPower_apply_zero _),
        StringLinkSanity.humpPower_apply_one, map_zero, LinearMap.zero_apply, add_zero, ih.2]
  unfold term
  exact (key _).2

/-- The term of degree one of the final framed integral of a framed tangle: the term of degree
one of the integral without framing plus, for every component, half its framing number times
the isolated chord on the component. -/
theorem term_one_eq (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    (finalFramedTangleIntegral T w).1 1 = unframedTerm T 1 + ∑ i, ((w i : ℂ) / 2) •
      TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i) :=
  (term_one T w).trans (framedTerm_apply_one T w)

/-- The final framed integral tells the framings of a tangle apart: two families of framing
numbers with the same integral are equal. -/
theorem finalFramedTangleIntegral_injective (T : TangleB a c) :
    Function.Injective (finalFramedTangleIntegral T) := by
  intro w w' h
  have h1 : (finalFramedTangleIntegral T w).1 1 = (finalFramedTangleIntegral T w').1 1 := by
    rw [h]
  rw [term_one_eq, term_one_eq] at h1
  have h' := add_left_cancel h1
  funext j
  have hj := congrArg (TangleSpace.legCount ℂ (kind a c)
    (fun n => if n j = 2 then (1 : ℂ) else 0)) h'
  have key : ∀ v : Fin (a + c) → ℤ,
      TangleSpace.legCount ℂ (kind a c) (fun n => if n j = 2 then (1 : ℂ) else 0)
        (∑ i, ((v i : ℂ) / 2) • TangleSpace.of ℂ (kind a c)
          (SmallDiagram.strandChord i i)) = (v j : ℂ) / 2 := by
    intro v
    have hc : ∀ i : Fin (a + c), Fintype.card (SmallDiagram.strandChord i i).V = 0 :=
      fun _ => Fintype.card_empty
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, TangleSpace.legCount_of, if_pos (hc j),
        StringLinkSanity.numLegs_strandChord_self]
      simp
    · intro i _ hij
      rw [map_smul, TangleSpace.legCount_of, if_pos (hc i),
        StringLinkSanity.numLegs_strandChord_self]
      simp [Ne.symm hij]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  rw [key, key] at hj
  have h2 : (w j : ℂ) = (w' j : ℂ) := by
    have := congrArg (fun z : ℂ => z * 2) hj
    simpa using this
  exact_mod_cast h2

/-- In degree two the normalisation adds, for every component, the term of degree two of the
series `Z^fr(H) ^ (-m)`, joined to the component of the diagram without chords: `m / 24` times
the difference of two chords side by side and two crossing chords, `m` being the number of
maxima of the height on the component. -/
theorem term_two_eq (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    (finalFramedTangleIntegral T w).1 2 = framedTerm T w 2 + ∑ i, ((numMaxima T i : ℂ) / 24) •
      TangleSpace.connSum ℂ (kind a c) i (kind_eq a c i)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
        (TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c)))) := by
  have key : ∀ l : List (Fin (a + c)),
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (humpPower (numMaxima T i)) y)
          (framedTerm T w) 0 = TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) ∧
      l.foldr (fun i y => act (kind a c) i (kind_eq a c i) (humpPower (numMaxima T i)) y)
          (framedTerm T w) 2 =
        framedTerm T w 2 + (l.map fun i => ((numMaxima T i : ℂ) / 24) •
          TangleSpace.connSum ℂ (kind a c) i (kind_eq a c i)
            (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
              - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
            (TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))))).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨framedTerm_apply_zero T w,
        by rw [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]⟩
    | cons i l ih =>
      refine ⟨by rw [List.foldr_cons,
        act_apply_zero _ i _ (StringLinkSanity.humpPower_apply_zero _), ih.1], ?_⟩
      rw [List.foldr_cons, act_apply_two _ i _ (StringLinkSanity.humpPower_apply_zero _),
        StringLinkSanity.humpPower_apply_one, map_zero, LinearMap.zero_apply, add_zero,
        ih.1, ih.2, StringLinkSanity.humpPower_apply_two, map_smul, LinearMap.smul_apply,
        List.map_cons, List.sum_cons]
      abel
  change term T w 2 = _
  unfold term
  rw [(key _).2, Fin.sum_univ_def]

/-- For a tangle without maxima the normalisation does nothing: the final framed integral is the
framed integral `Z^fr(T)`. -/
theorem term_eq_framedTerm {T : TangleB a c} (h : ∀ i, numMaxima T i = 0)
    (w : Fin (a + c) → ℤ) : (finalFramedTangleIntegral T w).1 = framedTerm T w := by
  change term T w = _
  unfold term
  induction List.finRange (a + c) with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, h i, ih]
    exact act_one _ i _ StringLinkSanity.humpPower_zero _

/-! ### Chord diagrams on closed components -/

/-- The class of a chord diagram on components of any kinds is not zero. -/
theorem ofFeet_ne_zero {n d : ℕ} (κ : Fin n → SiteKind) {W : Fin n → List (Fin d × Bool)}
    (hW : IsFeetCode W) : ofFeet κ W ≠ 0 := by
  unfold ofFeet
  rw [dif_pos hW]
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ _ (Fintype.card_fin 0)

/-- On a closed component the class of a chord diagram does not depend on the point at which
the component is cut: rotating the word of the feet on a circle does not change the class. -/
theorem ofFeet_rotate {n d : ℕ} (κ : Fin n → SiteKind) {i : Fin n} (hi : κ i = SiteKind.circle)
    (W : Fin n → List (Fin d × Bool)) (k : ℕ) :
    ofFeet κ (Function.update W i ((W i).rotate k)) = ofFeet κ W := by
  have hmem : ∀ s f, f ∈ Function.update W i ((W i).rotate k) s ↔ f ∈ W s := by
    intro s f
    by_cases hs : s = i
    · subst hs
      rw [Function.update_self, List.mem_rotate]
    · rw [Function.update_of_ne hs]
  have hnd : ∀ s, (Function.update W i ((W i).rotate k) s).Nodup ↔ (W s).Nodup := by
    intro s
    by_cases hs : s = i
    · subst hs
      rw [Function.update_self, List.nodup_rotate]
    · rw [Function.update_of_ne hs]
  have hcode : IsFeetCode (Function.update W i ((W i).rotate k)) ↔ IsFeetCode W := by
    unfold IsFeetCode
    simp only [hnd, List.Disjoint, hmem]
  unfold ofFeet
  by_cases hW : IsFeetCode W
  · rw [dif_pos hW, dif_pos (hcode.mpr hW)]
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := feetDiagram W hW)
      (E := feetDiagram _ (hcode.mpr hW)) (Equiv.refl (Fin 0)) (Equiv.refl (Fin d × Bool))
      (fun x => ?_) (fun s => ?_))
    · rcases x with ⟨v, _⟩ | ⟨j, b⟩
      · exact v.elim0
      · rfl
    · have e : (W s).map (Equiv.refl (Fin d × Bool)) = W s := by simp
      by_cases hs : s = i
      · subst hs
        rw [hi]
        change (Function.update W s ((W s).rotate k) s).IsRotated
          ((W s).map (Equiv.refl (Fin d × Bool)))
        rw [Function.update_self, e]
        exact List.IsRotated.forall (W s) k
      · refine SiteKind.SameLegs.of_eq _ ?_
        change Function.update W i ((W i).rotate k) s = (W s).map (Equiv.refl (Fin d × Bool))
        rw [Function.update_of_ne hs, e]
  · rw [dif_neg hW, dif_neg (fun h => hW (hcode.mp h))]

/-- Arcs are intervals and closed components are circles. Take the chord between the first two
of three components and the chord between the last two. On three closed components the two
orders in which their feet are met along the middle component, from the point at which it is
cut, give one class; on three arcs they give two classes, which the weight system of the cross
product tells apart. -/
theorem ofFeet_kind_middle_component :
    ofFeet (kind 0 3) (![[(0, false)], [(0, true), (1, false)], [(1, true)]] :
          Fin (0 + 3) → List (Fin 2 × Bool)) =
        ofFeet (kind 0 3) (![[(0, false)], [(1, false), (0, true)], [(1, true)]] :
          Fin (0 + 3) → List (Fin 2 × Bool)) ∧
      ofFeet (kind 3 0) (![[(0, false)], [(0, true), (1, false)], [(1, true)]] :
          Fin (3 + 0) → List (Fin 2 × Bool)) ≠
        ofFeet (kind 3 0) (![[(0, false)], [(1, false), (0, true)], [(1, true)]] :
          Fin (3 + 0) → List (Fin 2 × Bool)) := by
  constructor
  · have h1 := ofFeet_rotate (kind 0 3) (i := 1) (kind_natAdd 0 3 1)
      (![[(0, false)], [(1, false), (0, true)], [(1, true)]] :
        Fin (0 + 3) → List (Fin 2 × Bool)) 1
    rw [← h1]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [kind_zero 3]
    unfold ofFeet
    rw [dif_pos stringLinkIntegral.isFeetCode_middle_fst,
      dif_pos stringLinkIntegral.isFeetCode_middle_snd]
    exact stringLinkIntegral.of_feetDiagram_middle_ne ℂ

/-- The deframing kills the isolated chord on a component, an interval or a circle. -/
theorem deframed_isolatedChord (κ : Fin 1 → SiteKind) :
    deframed κ (![[(0, false), (0, true)]] : Fin 1 → List (Fin 1 × Bool)) = 0 := by
  have h2 : isolated (![[(0, false), (0, true)]] : Fin 1 → List (Fin 1 × Bool)) {0}
      = ![[(0, false), (0, true)]] := by decide
  have hp : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  unfold deframed
  rw [StringLinkSanity.selfChords_isolatedChord, hp, Finset.sum_insert (by decide),
    Finset.sum_singleton, StringLinkSanity.isolated_empty, h2]
  simp

/-! ### Tangles with one closed component -/

/-- On a tangle with one closed component every pairing with one chord has the diagram of the
isolated chord. -/
theorem eq_isolatedChord_of_isFeetOf {T : TangleB 0 1} {τ : ℝ}
    {P : Fin 1 → (Fin 1 × ℝ) × (Fin 1 × ℝ)} (hP : IsChord T τ (P 0))
    {W : Fin 1 → List (Fin 1 × Bool)} (h : IsFeetOf P W) :
    W = ![[(0, false), (0, true)]] := by
  have hlt : (P 0).1.2 < (P 0).2.2 := by
    have h5 : toLex (P 0).1 < toLex (P 0).2 := hP.2.2.2.2
    rw [Prod.Lex.toLex_lt_toLex] at h5
    rcases h5 with h5 | ⟨-, h5⟩
    · exact absurd (Subsingleton.elim _ _) (ne_of_lt h5)
    · exact h5
  have hP' : P = fun _ => (((0 : Fin 1), (P 0).1.2), ((0 : Fin 1), (P 0).2.2)) := by
    funext j
    rw [Subsingleton.elim j 0]
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hP'] at h
  exact (StringLinkSanity.isFeetOf_selfChord_iff hlt W).mp h

/-- On a tangle with one closed component only the isolated chord has a coefficient in degree
one. -/
theorem coefficient_one_eq_zero_of_one_circle (T : TangleB 0 1)
    {W : Fin 1 → List (Fin 1 × Bool)} (hW : W ≠ ![[(0, false), (0, true)]]) :
    coefficient T 1 W = 0 := by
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

/-- The integral of a tangle with one closed component, without its framing, has no term of
degree one: the only chord diagram of degree one on a circle is the isolated chord, which the
deframing kills, whatever its coefficient. -/
theorem unframedTerm_one_of_one_circle (T : TangleB 0 1) : unframedTerm T 1 = 0 := by
  rw [unframedTerm_eq_single ![[(0, false), (0, true)]]
    (fun W hW => coefficient_one_eq_zero_of_one_circle T hW), deframed_isolatedChord, smul_zero]

/-- The term of degree one of the final framed integral of a framed tangle with one closed
component, a framed knot in the box, is half the framing number times the isolated chord: the
coefficient of `Θ` is `w / 2`, as for the final framed integral of a framed knot. -/
theorem term_one_of_one_circle (T : TangleB 0 1) (w : Fin 1 → ℤ) :
    (finalFramedTangleIntegral T w).1 1 = ((w 0 : ℂ) / 2) •
      TangleSpace.of ℂ (kind 0 1) (SmallDiagram.strandChord 0 0) := by
  rw [term_one_eq, unframedTerm_one_of_one_circle]
  exact (zero_add _).trans (Fin.sum_univ_one _)

/-- With the zero framing the final framed integral of a tangle with one closed component has
no term of degree one, and with any other framing it has one. -/
theorem term_one_of_one_circle_eq_zero_iff (T : TangleB 0 1) (w : Fin 1 → ℤ) :
    (finalFramedTangleIntegral T w).1 1 = 0 ↔ w 0 = 0 := by
  rw [term_one_of_one_circle, smul_eq_zero,
    or_iff_left (TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ _ Fintype.card_empty),
    div_eq_zero_iff, or_iff_left (two_ne_zero' ℂ), Int.cast_eq_zero]

/-- The term of degree two of the final framed integral of a tangle with one closed component
with `m` maxima: that of the framed integral `Z^fr` plus `m / 24` times the difference of two
chords side by side and two crossing chords on the circle. -/
theorem term_two_of_one_circle (T : TangleB 0 1) (w : Fin 1 → ℤ) :
    (finalFramedTangleIntegral T w).1 2 = framedTerm T w 2 + ((numMaxima T 0 : ℂ) / 24) •
      TangleSpace.connSum ℂ (kind 0 1) 0 (kind_eq 0 1 0)
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
        (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin 1))) :=
  (term_two_eq T w).trans (congrArg (framedTerm T w 2 + ·) (Fin.sum_univ_one _))

/-! ### The round circle -/

section RoundCircle

variable (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w) (hz : r < z)
  (hzh : z + r < h)

/-- The height along the round circle of radius `r` about the point `(x, 0, z)` in the plane
`y = 0`. -/
theorem height_roundCircle :
    height (TangleB.roundCircle w h x z r hr hx hxw hz hzh) 0 =
      fun s => z + r * Real.sin (2 * Real.pi * s) := by
  funext s
  unfold height
  have hp : point (TangleB.roundCircle w h x z r hr hx hxw hz hzh) 0
      = TangleB.Curve.circle x z r :=
    point_natAdd (TangleB.roundCircle w h x z r hr hx hxw hz hzh) 0
  rw [hp]
  rfl

/-- The round circle in a vertical plane has one maximum: of the two critical points of the
height on it, the top and the bottom, only the top is counted. -/
theorem numMaxima_roundCircle :
    numMaxima (TangleB.roundCircle w h x z r hr hx hxw hz hzh) 0 = 1 := by
  have hpi := Real.pi_pos
  have hinner : innerParameters 0 1 0 = Ico (0 : ℝ) 1 := (parameters_natAdd 0 1 0).2
  unfold numMaxima
  rw [height_roundCircle, hinner]
  set f : ℝ → ℝ := fun s => z + r * Real.sin (2 * Real.pi * s) with hf
  have hin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hd : ∀ s : ℝ, HasDerivAt f (r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
    fun s => (((Real.hasDerivAt_sin _).comp s (hin s)).const_mul r).const_add z
  have hd2 : ∀ s : ℝ, HasDerivAt (fun s => r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)))
      (r * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi) * (2 * Real.pi))) s :=
    fun s => (((Real.hasDerivAt_cos _).comp s (hin s)).mul_const (2 * Real.pi)).const_mul r
  have hcd : ContDiff ℝ 2 f :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hset : {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧ IsLocalMax f s} = {1 / 4} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hmax⟩
      have hc : Real.cos (2 * Real.pi * s) = 0 := by
        have h3 := hmax.hasDerivAt_eq_zero (hd s)
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hr.ne'
        · rcases mul_eq_zero.mp h4 with h5 | h5
          · exact h5
          · exact absurd h5 (by positivity)
      have h2 := NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hcd hmax
      rw [show deriv f = fun s => r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) from
        funext fun t => (hd t).deriv, (hd2 s).deriv] at h2
      have hs : Real.sin (2 * Real.pi * s) = 1 := by
        rcases Real.cos_eq_zero_iff_sin_eq.mp hc with h3 | h3
        · exact h3
        · rw [h3] at h2
          nlinarith [mul_pos hr (mul_pos hpi hpi)]
      have hc1 : Real.cos (2 * Real.pi * s - Real.pi / 2) = 1 := by
        rw [Real.cos_sub_pi_div_two, hs]
      have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).mp hc1
      have h6 : Real.pi * (4 * s - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 hpi.ne'
      · linarith
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, Filter.Eventually.of_forall fun t => ?_⟩
      have h1 : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
        rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      change z + r * Real.sin (2 * Real.pi * t) ≤ z + r * Real.sin (2 * Real.pi * (1 / 4))
      rw [h1]
      nlinarith [Real.sin_le_one (2 * Real.pi * t)]
  rw [hset, Set.ncard_singleton]

/-- The final framed integral of the round circle with the framing number `f`, up to degree
two: it begins with the diagram without chords, its term of degree one is `f / 2` times the
isolated chord, and its term of degree two is that of the framed integral `Z^fr` plus `1/24`
times the difference of two chords side by side and two crossing chords on the circle, the
circle having one maximum. -/
theorem finalFramedTangleIntegral_roundCircle (f : Fin 1 → ℤ) :
    (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 0
        = TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin 1)) ∧
      (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 1
        = ((f 0 : ℂ) / 2) • TangleSpace.of ℂ (kind 0 1) (SmallDiagram.strandChord 0 0) ∧
      (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 2
        = framedTerm (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f 2 + (1 / 24 : ℂ) •
          TangleSpace.connSum ℂ (kind 0 1) 0 (kind_eq 0 1 0)
            (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
              - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
            (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin 1))) := by
  refine ⟨term_zero (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f,
    term_one_of_one_circle (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f, ?_⟩
  rw [term_two_of_one_circle, numMaxima_roundCircle, Nat.cast_one]

/-- The normalisation matters: the final framed integral of the round circle is not its framed
integral `Z^fr` before the normalisation. Their terms of degree two differ by `1/24` times the
difference of two chords side by side and two crossing chords on the circle, which is not
zero. -/
theorem finalFramedTangleIntegral_roundCircle_ne (f : Fin 1 → ℤ) :
    (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 2 ≠
      framedTerm (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f 2 := by
  rw [(finalFramedTangleIntegral_roundCircle w h x z r hr hx hxw hz hzh f).2.2]
  intro h1
  rw [add_eq_left] at h1
  exact TangleSpace.connSum_empty_ne_zero ℂ (kind 0 1) (kind_eq 0 1 0)
    (TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ)
    ((smul_eq_zero.mp h1).resolve_left (by norm_num))

end RoundCircle

/-! ### Morse tangles: the case of the source -/

/-- On a Morse tangle, the position in which the source takes its tangles, the number of maxima
of the height on every component is well defined: the maxima of the height inside an arc, or in
one period of a closed component, are finitely many, so that all of them are counted, and they
are the critical points of the height with negative second derivative. -/
theorem numMaxima_of_isMorse {T : TangleB a c} (hT : T.IsMorse) (i : Fin (a + c)) :
    {s : ℝ | s ∈ innerParameters a c i ∧ IsLocalMax (height T i) s}.Finite ∧
      numMaxima T i = Set.ncard {s : ℝ | s ∈ innerParameters a c i ∧
        deriv (height T i) s = 0 ∧ deriv (deriv (height T i)) s < 0} := by
  induction i using Fin.addCases with
  | left i =>
    rw [height_castAdd, (parameters_castAdd a c i).2]
    refine ⟨(hT.finite_critical_arc i).subset fun s hs =>
      ⟨Ioo_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩, ?_⟩
    unfold numMaxima
    rw [height_castAdd, (parameters_castAdd a c i).2]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hs => hT.isLocalMax_iff i (Ioo_subset_Icc_self hs)
  | right j =>
    have hcd : ContDiff ℝ 2 (T.circleHeight j) :=
      (TangleB.contDiff_circleHeight T j).of_le (by norm_cast)
    rw [height_natAdd, (parameters_natAdd a c j).2]
    refine ⟨(NondegenerateCritical.finite_isLocalMax hcd (hT.2 j) 0 1).subset fun s hs =>
      ⟨Ico_subset_Icc_self hs.1, hs.2⟩, ?_⟩
    unfold numMaxima
    rw [height_natAdd, (parameters_natAdd a c j).2]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ => NondegenerateCritical.isLocalMax_iff hcd (hT.2 j) s

/-! ### Chords with neighbouring feet -/

section AdjacentFeet

variable {n : ℕ} (κ : Fin n → SiteKind)

private theorem isFeetCode_of_perm {d : ℕ} {W W' : Fin n → List (Fin d × Bool)}
    (h : ∀ i, (W' i).Perm (W i)) (hW : IsFeetCode W) : IsFeetCode W' :=
  ⟨fun i => (h i).nodup_iff.mpr (hW.1 i),
    fun i i' hii _ hf hf' => hW.2.1 i i' hii ((h i).mem_iff.mp hf) ((h i').mem_iff.mp hf'),
    fun f => (hW.2.2 f).imp fun i hi => (h i).mem_iff.mpr hi⟩

private theorem perm_update {d : ℕ} {W : Fin n → List (Fin d × Bool)} {i : Fin n}
    {l : List (Fin d × Bool)} (h : l.Perm (W i)) (i' : Fin n) :
    (Function.update W i l i').Perm (W i') := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    exact h
  · rw [Function.update_of_ne hi]

private theorem of_setLegs_feetDiagram {d : ℕ} {W : Fin n → List (Fin d × Bool)}
    (hW : IsFeetCode W) {i : Fin n} {l : List (Fin d × Bool)} (h : l.Perm (W i)) :
    TangleSpace.of ℂ κ ((feetDiagram W hW).setLegs i l) = ofFeet κ (Function.update W i l) := by
  have hW' : IsFeetCode (Function.update W i l) := isFeetCode_of_perm (perm_update h) hW
  unfold ofFeet
  rw [dif_pos hW']
  congr 1
  refine TangleDiagram.mk_legs_congr _ ?_ ..
  exact congrArg (Function.update W i) ((feetDiagram W hW).reorder_of_perm h)

/-- A chord whose two feet are neighbours on a component, an interval or a circle, can be moved
along the component, across the feet of other chords: the class of the chord diagram does not
change. -/
theorem ofFeet_update_of_adjacent_feet (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {d : ℕ} {W : Fin n → List (Fin d × Bool)} {i : Fin n} {j : Fin d}
    {u r w : List (Fin d × Bool)} (h : W i = u ++ r ++ (j, false) :: (j, true) :: w) :
    ofFeet κ (Function.update W i (u ++ (j, false) :: (j, true) :: (r ++ w))) = ofFeet κ W := by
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
    have e := TangleDiagram.of_setLegs_chord_slide (k := ℂ) (κ := κ) (feetDiagram W hW) (s := i)
      (hκ i) hab r w u hl
    have e3 : (feetDiagram W hW).setLegs i (u ++ r ++ (j, false) :: (j, true) :: w) =
        feetDiagram W hW :=
      (congrArg ((feetDiagram W hW).setLegs i) h).symm.trans
        (TangleDiagram.setLegs_self (feetDiagram W hW) i)
    refine (of_setLegs_feetDiagram κ hW hp).symm.trans (e.symm.trans ?_)
    refine (congrArg (TangleSpace.of ℂ κ) e3).trans ?_
    unfold ofFeet
    rw [dif_pos hW]
  · have hW' : ¬ IsFeetCode (Function.update W i (u ++ (j, false) :: (j, true) :: (r ++ w))) := by
      intro hc
      refine hW (isFeetCode_of_perm (fun i' => ?_) hc)
      exact (perm_update hp i').symm
    unfold ofFeet
    rw [dif_neg hW, dif_neg hW']

private theorem isolated_apply_of_chord {d : ℕ} {W : Fin n → List (Fin d × Bool)} {i : Fin n}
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

private theorem isolated_insert_apply_of_chord {d : ℕ} {W : Fin n → List (Fin d × Bool)}
    {i : Fin n} {j : Fin d} {l₁ l₂ : List (Fin d × Bool)}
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

/-- The deframing kills every chord diagram on components, intervals or circles, that has an
isolated chord: a chord whose two feet are neighbours on a component. -/
theorem deframed_eq_zero_of_adjacent_feet
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {d : ℕ}
    {W : Fin n → List (Fin d × Bool)} (hW : IsFeetCode W) {i : Fin n} {j : Fin d}
    {l₁ l₂ : List (Fin d × Bool)} (h : W i = l₁ ++ (j, false) :: (j, true) :: l₂) :
    deframed κ W = 0 := by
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
  have key : ∀ S : Finset (Fin d), j ∉ S →
      ofFeet κ (isolated W (insert j S)) = ofFeet κ (isolated W S) := by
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
    exact ofFeet_update_of_adjacent_feet κ hκ (isolated_apply_of_chord h hjS)
  unfold deframed
  rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hjS : j ∉ S := fun hc => Finset.notMem_erase j _ (Finset.mem_powerset.mp hS hc)
  rw [key S hjS, Finset.card_insert_of_notMem hjS, pow_succ]
  simp

end AdjacentFeet

/-- Two parameters `0 ≤ s < s' < 1` at which `sin (2πs)` takes the same value add up to `1/2` or
to `3/2`. -/
private theorem add_eq_of_sin_eq {s s' : ℝ} (h0 : 0 ≤ s) (hlt : s < s') (h1 : s' < 1)
    (hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s')) :
    s + s' = 1 / 2 ∨ s + s' = 3 / 2 := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 hsin
  · exfalso
    have e : s' - s = k := by
      have h2 : Real.pi * (2 * (s' - s - k)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpi.ne'
      · linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (k : ℝ) < 1 := by linarith
    have h3 : 0 < k := by exact_mod_cast hk0
    have h4 : k < 1 := by exact_mod_cast hk1
    omega
  · have e : s + s' = k + 1 / 2 := by
      have h2 : Real.pi * (2 * (s + s') - (2 * k + 1)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpi.ne'
      · linarith
    have hk0 : (-1 : ℝ) < k := by linarith
    have hk1 : (k : ℝ) < 2 := by linarith
    have h3 : -1 < k := by exact_mod_cast hk0
    have h4 : k < 2 := by exact_mod_cast hk1
    have h5 : k = 0 ∨ k = 1 := by omega
    rcases h5 with rfl | rfl
    · left
      rw [e]
      norm_num
    · right
      rw [e]
      norm_num

/-- Chords on one component that are pairwise nested or apart have a chord with neighbouring
feet: the innermost one. If, for any two chords of a pairing on one component, either the second
lies between the feet of the first or no foot of the second does, then the word of the feet has
a chord whose two feet are neighbours. -/
private theorem exists_adjacent_feet {d : ℕ} {P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    {W : Fin 1 → List (Fin (d + 1) × Bool)} (hW : IsFeetOf P W)
    (hlt : ∀ j, (P j).1.2 < (P j).2.2)
    (hnest : ∀ j j', ((P j).1.2 < (P j').1.2 ∧ (P j').2.2 < (P j).2.2) ∨
      (¬ ((P j).1.2 < (P j').1.2 ∧ (P j').1.2 < (P j).2.2) ∧
        ¬ ((P j).1.2 < (P j').2.2 ∧ (P j').2.2 < (P j).2.2))) :
    ∃ j l₁ l₂, W 0 = l₁ ++ (j, false) :: (j, true) :: l₂ := by
  obtain ⟨j, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j => (P j).2.2 - (P j).1.2) ⟨0, Finset.mem_univ _⟩
  have hin : ∀ f : Fin (d + 1) × Bool,
      ¬ ((P j).1.2 < (foot P f).2 ∧ (foot P f).2 < (P j).2.2) := by
    rintro ⟨j', b⟩ hb
    rcases hnest j j' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := hmin j' (Finset.mem_univ _)
      linarith
    · cases b
      · exact h1 hb
      · exact h2 hb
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
  · refine ⟨j, l₁, l₂, ?_⟩
    rw [ht]
    have hx : x = (j, true) := by
      by_contra hx
      have hx2 : (j, true) ∈ l₂ := (List.mem_cons.1 hjt).resolve_left (Ne.symm hx)
      exact hin x ⟨hpw4 x List.mem_cons_self, (List.pairwise_cons.1 hpw5).1 _ hx2⟩
    rw [hx]

section RoundCircleAllDegrees

variable (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w) (hz : r < z)
  (hzh : z + r < h)

/-- The horizontal chords of the round circle: a chord joins the points of parameters `s < s'`
with `s + s' = 1/2`, in the upper half of the circle, or `s + s' = 3/2`, in the lower half. -/
theorem isChord_roundCircle {τ : ℝ} {q : (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hq : IsChord (TangleB.roundCircle w h x z r hr hx hxw hz hzh) τ q) :
    0 ≤ q.1.2 ∧ q.1.2 < q.2.2 ∧ q.2.2 < 1 ∧
      (q.1.2 + q.2.2 = 1 / 2 ∨ q.1.2 + q.2.2 = 3 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have e1 : q.1.1 = 0 := Subsingleton.elim _ _
  have e2 : q.2.1 = 0 := Subsingleton.elim _ _
  have hpar : parameters 0 1 0 = Ico (0 : ℝ) 1 := (parameters_natAdd 0 1 0).1
  rw [e1, hpar] at h1
  rw [e2, hpar] at h2
  rw [e1, height_roundCircle] at h3
  rw [e2, height_roundCircle] at h4
  have hlt : q.1.2 < q.2.2 := by
    have h6 : toLex q.1 < toLex q.2 := h5
    rw [Prod.Lex.toLex_lt_toLex] at h6
    rcases h6 with h6 | ⟨-, h6⟩
    · exact absurd (Subsingleton.elim _ _) (ne_of_lt h6)
    · exact h6
  have hsin : Real.sin (2 * Real.pi * q.1.2) = Real.sin (2 * Real.pi * q.2.2) :=
    mul_left_cancel₀ hr.ne' (add_left_cancel (h3.trans h4.symm))
  exact ⟨h1.1, hlt, h2.2, add_eq_of_sin_eq h1.1 hlt h2.2 hsin⟩

/-- Every chord diagram of a pairing on the round circle has an isolated chord, and the
deframing kills it: horizontal chords of the round circle are nested or apart, so that the
innermost chord has neighbouring feet. -/
theorem deframed_eq_zero_of_isFeetOf_roundCircle {d : ℕ} {τ : Fin (d + 1) → ℝ}
    {P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsChord (TangleB.roundCircle w h x z r hr hx hxw hz hzh) (τ j) (P j))
    {W : Fin 1 → List (Fin (d + 1) × Bool)} (hW : IsFeetOf P W) :
    deframed (kind 0 1) W = 0 := by
  have hc := fun j => isChord_roundCircle w h x z r hr hx hxw hz hzh (hP j)
  obtain ⟨j, l₁, l₂, hj⟩ := exists_adjacent_feet hW (fun j => (hc j).2.1) fun j j' => by
    obtain ⟨a0, a1, a2, a3⟩ := hc j
    obtain ⟨b0, b1, b2, b3⟩ := hc j'
    rcases a3 with a3 | a3 <;> rcases b3 with b3 | b3
    · by_cases hlt : (P j).1.2 < (P j').1.2
      · exact Or.inl ⟨hlt, by linarith⟩
      · exact Or.inr ⟨fun h1 => hlt h1.1, fun h1 => by linarith [h1.2]⟩
    · exact Or.inr ⟨fun h1 => by linarith [h1.2], fun h1 => by linarith [h1.2]⟩
    · exact Or.inr ⟨fun h1 => by linarith [h1.1], fun h1 => by linarith [h1.1]⟩
    · by_cases hlt : (P j).1.2 < (P j').1.2
      · exact Or.inl ⟨hlt, by linarith⟩
      · exact Or.inr ⟨fun h1 => hlt h1.1, fun h1 => by linarith [h1.2]⟩
  exact deframed_eq_zero_of_adjacent_feet (kind 0 1) (kind_eq 0 1)
    (StringLinkSanity.isFeetCode_of_isFeetOf hW) hj

/-- The integral, without the framing, of the round circle is the diagram without chords, in
all degrees: every chord diagram with a coefficient has an isolated chord. -/
theorem unframedTerm_roundCircle :
    unframedTerm (TangleB.roundCircle w h x z r hr hx hxw hz hzh) =
      Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1)))) := by
  funext d
  cases d with
  | zero => rw [unframedTerm_zero, Pi.single_eq_same]
  | succ d =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero d)]
    unfold unframedTerm
    refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    by_cases hex : ∃ (τ : Fin (d + 1) → ℝ) (P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)),
        (∀ j, IsChord (TangleB.roundCircle w h x z r hr hx hxw hz hzh) (τ j) (P j)) ∧
          IsFeetOf P W
    · obtain ⟨τ, P, hP, hW⟩ := hex
      rw [deframed_eq_zero_of_isFeetOf_roundCircle w h x z r hr hx hxw hz hzh hP hW, smul_zero]
    · have h0 : coefficient (TangleB.roundCircle w h x z r hr hx hxw hz hzh) (d + 1) W = 0 := by
        unfold coefficient
        rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro τ _
        have hempty : {P : Fin (d + 1) → (Fin (0 + 1) × ℝ) × (Fin (0 + 1) × ℝ) |
            (∀ j, IsChord (TangleB.roundCircle w h x z r hr hx hxw hz hzh) (τ j) (P j)) ∧
              IsFeetOf P W} = ∅ := by
          ext P
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 => hex ⟨τ, P, h1, h2⟩
        rw [hempty, finsum_mem_empty]
      rw [h0, zero_smul]

/-- A framed knot in Morse position with its final framed integral in all degrees. The round
circle in a vertical plane is a Morse tangle with one maximum of the height; with the framing
number `f 0` its final framed integral is `Z^fr(H)^(-1) # exp (f 0 • Θ / 2)`: the integral
without the framing is trivial, every chord diagram of the circle having an isolated chord, and
the circle is divided once by the integral of the hump. -/
theorem finalFramedTangleIntegral_roundCircle_eq (f : Fin (0 + 1) → ℤ) :
    (TangleB.roundCircle w h x z r hr hx hxw hz hzh).IsMorse ∧
      numMaxima (TangleB.roundCircle w h x z r hr hx hxw hz hzh) 0 = 1 ∧
      unframedTerm (TangleB.roundCircle w h x z r hr hx hxw hz hzh) =
        Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1)))) ∧
      (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 =
        act (kind 0 1) 0 (kind_eq 0 1 0) (humpPower 1)
          (act (kind 0 1) 0 (kind_eq 0 1 0) (framingFactor (f 0))
            (Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1)))))) := by
  refine ⟨(TangleB.MorseSanity.isMorse_roundCircle w h x z r hr hx hxw hz hzh).2,
    numMaxima_roundCircle w h x z r hr hx hxw hz hzh,
    unframedTerm_roundCircle w h x z r hr hx hxw hz hzh, ?_⟩
  have hfin : List.finRange (0 + 1) = [(0 : Fin (0 + 1))] := rfl
  change term (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f = _
  unfold term framedTerm
  rw [hfin, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_nil,
    unframedTerm_roundCircle, numMaxima_roundCircle]

/-- The round circle as a tangle and as a knot. The integrals of the round circle in its box, a
tangle with one closed component, are those of the round unknot with the same framing number,
in all degrees, the series of chord diagrams on a circle that the knot has being read as Jacobi
diagrams on the closed component: the framed integral `Z^fr` of the tangle is the framed
integral `Kontsevich.framedIntegral` of the knot, and the final framed integral of the tangle is
the final framed integral `Kontsevich.finalFramedIntegral` of the knot. -/
theorem finalFramedTangleIntegral_roundCircle_eq_finalFramedIntegral (f : Fin (0 + 1) → ℤ) :
    framedTerm (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f =
        act (kind 0 1) 0 (kind_eq 0 1 0)
          (fun e => ofChordSpace ℂ (framedIntegral roundUnknot f e : ChordDiagram.Space ℂ 1))
          (Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1))))) ∧
      (finalFramedTangleIntegral (TangleB.roundCircle w h x z r hr hx hxw hz hzh) f).1 =
        act (kind 0 1) 0 (kind_eq 0 1 0)
          (fun e => ofChordSpace ℂ (finalFramedIntegral roundUnknot f e : ChordDiagram.Space ℂ 1))
          (Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1))))) := by
  have hfin : List.finRange (0 + 1) = [(0 : Fin (0 + 1))] := rfl
  have hF : finalFramedIntegral roundUnknot f
      = Ring.inverse (framedIntegral hump 0) ^ 1
        * framedIntegral.expTheta ((f 0 : ℂ) / 2) := by
    have h1 := FramedSanity.finalFramedIntegral_roundUnknot f
    rw [FramedSanity.framedIntegral_roundUnknot] at h1
    rw [pow_one, ← h1, mul_comm (finalFramedIntegral roundUnknot f), ← mul_assoc,
      Ring.inverse_mul_cancel _ FramedSanity.isUnit_framedIntegral_hump, one_mul]
  constructor
  · unfold framedTerm
    rw [hfin, List.foldr_cons, List.foldr_nil, unframedTerm_roundCircle,
      FramedSanity.framedIntegral_roundUnknot]
    rfl
  · rw [(finalFramedTangleIntegral_roundCircle_eq w h x z r hr hx hxw hz hzh f).2.2.2, act_act]
    congr 1
    funext e
    rw [hF, ChordDiagram.Space.Completed.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ofChordSpace_mul, StringLinkSanity.humpPower_eq_framedIntegral]
    rfl

end RoundCircleAllDegrees

/-! ### Off Morse position: a strand and a horizontal ring -/

section StrandAndRing

variable (h : ℝ) (hh : 0 < h)

/-- The height along the strand of `TangleB.strandAndCircle`, which descends from the top of
the box to its bottom. -/
theorem height_strandAndCircle_arc (i : Fin 1) :
    height (TangleB.strandAndCircle h hh) (Fin.castAdd 1 i) = fun s => h * (1 - s) := by
  rw [height_castAdd]
  funext s
  unfold TangleB.arcHeight
  rw [TangleB.strandAndCircle_arc]

/-- The ring of `TangleB.strandAndCircle` is horizontal: it lies at the middle height of the
box. -/
theorem height_strandAndCircle_circle (j : Fin 1) :
    height (TangleB.strandAndCircle h hh) (Fin.natAdd 1 j) = fun _ => h / 2 := by
  funext s
  unfold height
  rw [point_natAdd]
  rfl

/-- A descending strand has no maximum of the height. -/
theorem numMaxima_strandAndCircle_arc (i : Fin 1) :
    numMaxima (TangleB.strandAndCircle h hh) (Fin.castAdd 1 i) = 0 := by
  unfold numMaxima
  rw [height_strandAndCircle_arc]
  have hset : {s : ℝ | s ∈ innerParameters 1 1 (Fin.castAdd 1 i) ∧
      IsLocalMax (fun s : ℝ => h * (1 - s)) s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hmax
    have hd : HasDerivAt (fun s : ℝ => h * (1 - s)) (h * (0 - 1)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul h
    have h0 := hmax.hasDerivAt_eq_zero hd
    linarith
  rw [hset, Set.ncard_empty]

/-- The number of maxima off Morse position: every point of the horizontal ring is a maximum
of the height, and infinitely many maxima are counted as none. -/
theorem numMaxima_strandAndCircle_circle (j : Fin 1) :
    numMaxima (TangleB.strandAndCircle h hh) (Fin.natAdd 1 j) = 0 := by
  unfold numMaxima
  rw [height_strandAndCircle_circle]
  have hset : {s : ℝ | s ∈ innerParameters 1 1 (Fin.natAdd 1 j) ∧
      IsLocalMax (fun _ : ℝ => h / 2) s} = Ico (0 : ℝ) 1 := by
    ext s
    rw [Set.mem_ofPred_eq, (parameters_natAdd 1 1 j).2]
    exact and_iff_left (Filter.Eventually.of_forall fun _ => le_rfl)
  rw [hset]
  exact (Set.Ico_infinite one_pos).ncard

/-- At a regular level the strand and the ring have no horizontal chord: the level is not that
of the ring, and it meets the strand in one point. -/
theorem not_isChord_strandAndCircle {τ : ℝ}
    (hτ : IsRegularLevel (TangleB.strandAndCircle h hh) τ)
    (q : (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)) :
    ¬ IsChord (TangleB.strandAndCircle h hh) τ q := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  have key : ∀ p : Fin (1 + 1) × ℝ, p.2 ∈ parameters 1 1 p.1 →
      height (TangleB.strandAndCircle h hh) p.1 p.2 = τ → p = (Fin.castAdd 1 0, 1 - τ / h) := by
    rintro ⟨i, s⟩ hs hp
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [height_strandAndCircle_arc] at hp
      refine Prod.ext rfl ?_
      change s = 1 - τ / h
      rw [← hp]
      field_simp
      ring
    | right j =>
      exfalso
      refine hτ.2.2 _ s hs hp ?_
      rw [height_strandAndCircle_circle]
      exact deriv_const s (h / 2)
  rw [key q.1 h1 h3, key q.2 h2 h4] at h5
  exact lt_irrefl _ h5

/-- No chord diagram with a chord has a coefficient in the integral of the strand and the
ring. -/
theorem coefficient_strandAndCircle (d : ℕ) (W : Fin (1 + 1) → List (Fin (d + 1) × Bool)) :
    coefficient (TangleB.strandAndCircle h hh) (d + 1) W = 0 := by
  unfold coefficient
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro τ hτ
  have hempty : {P : Fin (d + 1) → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) |
      (∀ j, IsChord (TangleB.strandAndCircle h hh) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 _ => not_isChord_strandAndCircle h hh (hτ.2 0) _ (h1 0)
  rw [hempty, finsum_mem_empty]

/-- The integral, without the framing, of the strand and the ring is the diagram without
chords. -/
theorem unframedTerm_strandAndCircle :
    unframedTerm (TangleB.strandAndCircle h hh) =
      Pi.single 0 (TangleSpace.of ℂ (kind 1 1) (TangleDiagram.empty (Fin (1 + 1)))) := by
  funext d
  cases d with
  | zero => rw [unframedTerm_zero, Pi.single_eq_same]
  | succ d =>
    rw [unframedTerm_eq_zero (coefficient_strandAndCircle h hh d),
      Pi.single_eq_of_ne (Nat.succ_ne_zero d)]

/-- Off Morse position the source defines nothing, and the formula is kept. The strand beside
a horizontal ring is not a Morse tangle, the height being constant on the ring; with the framing
numbers `w 0` of the strand and `w 1` of the ring the formula gives `exp (w 0 • Θ / 2)` on the
strand times `exp (w 1 • Θ / 2)` on the ring: the two components have no chord between them,
and the ring, all of whose points are maxima, is counted without maxima. -/
theorem finalFramedTangleIntegral_strandAndCircle (w : Fin (1 + 1) → ℤ) :
    ¬ (TangleB.strandAndCircle h hh).IsMorse ∧
      (finalFramedTangleIntegral (TangleB.strandAndCircle h hh) w).1 =
        act (kind 1 1) 0 (kind_eq 1 1 0) (framingFactor (w 0))
          (act (kind 1 1) 1 (kind_eq 1 1 1) (framingFactor (w 1))
            (Pi.single 0 (TangleSpace.of ℂ (kind 1 1) (TangleDiagram.empty (Fin (1 + 1)))))) := by
  refine ⟨(TangleB.MorseSanity.not_isMorse_strandAndCircle h hh).2.2, ?_⟩
  have hmax : ∀ i, numMaxima (TangleB.strandAndCircle h hh) i = 0 := by
    intro i
    induction i using Fin.addCases with
    | left i => exact numMaxima_strandAndCircle_arc h hh i
    | right j => exact numMaxima_strandAndCircle_circle h hh j
  rw [term_eq_framedTerm hmax w]
  unfold framedTerm
  rw [unframedTerm_strandAndCircle]
  rfl

/-- The term of degree one of the final framed integral of the strand and the ring: half the
framing number of the strand times the isolated chord on the strand, plus half the framing
number of the ring times the isolated chord on the ring. -/
theorem finalFramedTangleIntegral_strandAndCircle_one (w : Fin (1 + 1) → ℤ) :
    (finalFramedTangleIntegral (TangleB.strandAndCircle h hh) w).1 1 =
      ((w 0 : ℂ) / 2) • TangleSpace.of ℂ (kind 1 1) (SmallDiagram.strandChord 0 0) +
        ((w 1 : ℂ) / 2) • TangleSpace.of ℂ (kind 1 1) (SmallDiagram.strandChord 1 1) := by
  rw [term_one_eq, unframedTerm_eq_zero (coefficient_strandAndCircle h hh 0), zero_add,
    Fin.sum_univ_two]

end StrandAndRing

/-! ### The integral of links -/

/-- Where a component of a tangle runs along a component of a link in `ℝ³`, the sign of a point
is its sign in the Kontsevich integral of the link. -/
theorem sign_eq_integral_sign (T : TangleB a c) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin (a + c) × ℝ) (j : Fin n) (hh : height T p.1 =ᶠ[nhds p.2] L.height j) :
    sign T p = integral.sign L (j, p.2) := by
  unfold sign integral.sign
  rw [hh.deriv_eq]

/-- Where two components of a tangle run along components of a link in `ℝ³`, the form of a
chord between them is its form in the Kontsevich integral of the link. -/
theorem chordForm_eq_integral_chordForm (T : TangleB a c) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (q : (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)) (j j' : Fin n)
    (hz : planar T q.1.1 =ᶠ[nhds q.1.2] integral.planar L j)
    (hh : height T q.1.1 =ᶠ[nhds q.1.2] L.height j)
    (hz' : planar T q.2.1 =ᶠ[nhds q.2.2] integral.planar L j')
    (hh' : height T q.2.1 =ᶠ[nhds q.2.2] L.height j') :
    chordForm T q = integral.chordForm L ((j, q.1.2), (j', q.2.2)) := by
  unfold chordForm integral.chordForm finalFramedTangleIntegral.slope integral.slope
  rw [hz.deriv_eq, hh.deriv_eq, hz'.deriv_eq, hh'.deriv_eq, hz.eq_of_nhds, hz'.eq_of_nhds]

end FinalFramedTangleSanity

end Kontsevich

end
