/-
Tests of Piccirillo's knot.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Diagram.KnotDiagram
import Canon.Diagram.FoxColouring.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.ComponentsNat
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.StateSweep
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.Concordance
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.Invariant
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.PolynomialSweep
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.TracePartner
import Canon.Knot.ConwayKnot.Sanity
import Canon.LinkPoly.Determinant

/-!
# Tests of Piccirillo's knot

* The diagram is a knot diagram with 55 crossings and writhe `9`.
* A knot with this diagram exists, and being one is a property of the isotopy class.
* The diagram has only constant colourings modulo `3`, so the trefoil is not Piccirillo's knot.
* The Jones polynomial of the knot times `T + T⁻¹` is the graded Euler characteristic of the
  source's table of Khovanov homology; the mirror image has another one.
* Every such knot has a 0-trace diffeomorphic to one of the Conway knot, in either of its mirror
  images, by a map that preserves orientations for the mirror image of that of `IsConwayKnot`.
* It is neither mirror image of the Conway knot, and not its own mirror image.
* Its Rasmussen invariant is at least `2` and that of its mirror image at most `-2`, as the
  handedness of the table requires, so it is neither slice nor concordant to the Conway knot.
* Two such knots are isotopic up to direction.
-/

namespace Knot.PiccirilloKnotSanity

open scoped Manifold ContDiff

open Diagram

/-- The directions of the darts along the numbering of the edges: the lower strand leaves every
crossing at the dart `2`. -/
def out (d : piccirilloKnotDiagram.Dart) : Bool :=
  decide (d.2 = 2 ∨ d.2 = ((([
      1, 1, 1, 3, 3, 3, 1, 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 3, 1, 3, 3, 1, 1,
      3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 1, 3, 1, 3, 3, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3] : List ℕ).getD d.1.val 1 : ℕ) : ZMod 4))

/-- The orientation of the diagram. -/
def orientation : piccirilloKnotDiagram.Orientation :=
  ⟨out, by decide +kernel, by decide +kernel, fun k => k.elim0⟩

/-- The arcs of the diagram, dart by dart. -/
def table : List (ℕ × ℕ) :=
  (List.finRange 55).flatMap fun c => (List.finRange 4).map fun i =>
    ((piccirilloKnotArcs c i).1.val, ZMod.val (piccirilloKnotArcs c i).2)

set_option maxRecDepth 100000 in
/-- The diagram is a knot diagram with 55 crossings, 32 positive and 23 negative. -/
theorem knotDiagram :
    piccirilloKnotDiagram.IsKnotDiagram ∧ piccirilloKnotDiagram.numCrossings = 55 ∧
      piccirilloKnotDiagram.writhe orientation = 9 :=
  ⟨⟨piccirilloKnotDiagram.planar.out,
      PD.numComponentsB_eq_of_natTable _ table 1 (by decide +kernel)⟩, rfl, by decide +kernel⟩

/-- A Piccirillo knot exists. -/
theorem exists_isPiccirilloKnot :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsPiccirilloKnot K := by
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf piccirilloKnotDiagram orientation
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans knotDiagram.1.2
  exact ⟨L.toSphere, orientation, hL.toSphere⟩

/-- Being Piccirillo's knot is a property of the isotopy class. -/
theorem of_isotopic {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') : IsPiccirilloKnot K → IsPiccirilloKnot K' :=
  fun ⟨o, ho⟩ => ⟨o, ho.of_isotopic h⟩

/-! ### Colourings modulo `3` -/

/-- The dart number `j` of the diagram. -/
def dartOf (j : ℕ) : piccirilloKnotDiagram.Dart :=
  (⟨j / 4 % 55, Nat.mod_lt _ (by decide)⟩, (j % 4 : ℕ))

/-- The darts at which the knot leaves its crossings, in the order along the knot. -/
def passage (k : Fin 110) : piccirilloKnotDiagram.Dart :=
  dartOf (([
    218, 2, 103, 113, 6, 141, 19, 10, 193, 14, 55, 18, 22, 75, 26, 30, 34, 125, 165, 38, 42, 46,
    197, 149, 95, 121, 50, 189, 15, 54, 58, 62, 1, 66, 109, 70, 137, 23, 74, 78, 82, 86, 157, 90,
    47, 201, 153, 94, 98, 181, 63, 102, 65, 179, 106, 110, 114, 57, 187, 118, 122, 211, 37, 163,
    126, 33, 130, 134, 77, 138, 142, 5, 69, 175, 215, 146, 150, 154, 207, 41, 89, 158, 162, 166,
    170, 25, 135, 81, 174, 107, 178, 219, 182, 186, 190, 194, 9, 49, 119, 97, 147, 198, 202, 206,
    210, 171, 29, 131, 85, 214] : List ℕ).getD k.val 0)

/-- The arc, from one undercrossing to the next, on which each passage lies. -/
def arcOf (k : Fin 110) : Fin 55 :=
  Fin.ofNat 55 (([
    0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 13, 13,
    13, 14, 15, 16, 16, 17, 17, 18, 18, 18, 19, 20, 21, 22, 22, 23, 23, 23, 23, 24, 25, 25, 25,
    26, 26, 26, 27, 28, 29, 29, 29, 30, 31, 31, 31, 31, 32, 32, 33, 34, 34, 35, 36, 36, 36, 36,
    36, 37, 38, 39, 39, 39, 39, 40, 41, 42, 43, 43, 43, 43, 44, 44, 45, 45, 46, 47, 48, 49, 49,
    49, 49, 49, 49, 50, 51, 52, 53, 53, 53, 53, 53, 54] : List ℕ).getD k.val 0)

/-- The first passage of each arc. -/
def firstOf (a : Fin 55) : Fin 110 :=
  Fin.ofNat 110 (([
    0, 1, 4, 7, 9, 11, 12, 14, 15, 16, 19, 20, 21, 26, 29, 30, 31, 33, 35, 38, 39, 40, 41, 43, 47,
    48, 51, 54, 55, 56, 59, 60, 64, 66, 67, 69, 70, 75, 76, 77, 81, 82, 83, 84, 88, 90, 92, 93,
    94, 95, 101, 102, 103, 104, 109] : List ℕ).getD a.val 0)

/-- The passage that runs through each dart. -/
def passageAt (d : piccirilloKnotDiagram.Dart) : Fin 110 :=
  Fin.ofNat 110 (([
    0, 32, 1, 31, 3, 71, 4, 70, 6, 96, 7, 95, 8, 27, 9, 28, 10, 5, 11, 6, 11, 36, 12, 37, 13, 85,
    14, 84, 14, 106, 15, 105, 15, 65, 16, 64, 18, 62, 19, 61, 19, 79, 20, 78, 20, 43, 21, 44, 25,
    97, 26, 96, 28, 9, 29, 10, 29, 57, 30, 56, 30, 49, 31, 50, 32, 52, 33, 51, 34, 72, 35, 71, 37,
    12, 38, 13, 38, 68, 39, 67, 39, 87, 40, 86, 40, 108, 41, 107, 42, 80, 43, 79, 46, 23, 47, 24,
    47, 99, 48, 98, 50, 1, 51, 2, 53, 88, 54, 89, 54, 34, 55, 33, 55, 3, 56, 2, 58, 97, 59, 98,
    59, 25, 60, 24, 63, 17, 64, 16, 65, 106, 66, 107, 66, 85, 67, 86, 68, 36, 69, 35, 69, 5, 70,
    4, 74, 99, 75, 100, 75, 23, 76, 22, 76, 46, 77, 45, 80, 42, 81, 41, 81, 62, 82, 63, 82, 18,
    83, 17, 83, 104, 84, 105, 87, 72, 88, 73, 89, 52, 90, 53, 91, 49, 92, 48, 92, 57, 93, 58, 93,
    27, 94, 26, 94, 8, 95, 7, 100, 22, 101, 21, 101, 45, 102, 44, 102, 77, 103, 78, 103, 60, 104,
    61, 108, 73, 109, 74, 109, 90, 0, 91] : List ℕ).getD (PD.dartNumber d) 0)

/-- The arc through each dart, as the digits of one number in base `55`. -/
def arcTable : ℕ :=
  tab (fun j => (arcOf (passageAt (dartOf j))).val) 55 220

/-- The arc through each dart. -/
def arcAt (d : piccirilloKnotDiagram.Dart) : Fin 55 :=
  Fin.ofNat 55 (look arcTable 55 (PD.dartNumber d))

/-- The coefficient of the colour of the arc `i` in the rule at the crossing `c`. -/
def ruleCoeff (c : Fin 55) (i : Fin 55) : ZMod 3 :=
  (if arcAt (c, 0) = i then 1 else 0) + (if arcAt (c, 2) = i then 1 else 0) -
    2 * (if arcAt (c, 1) = i then 1 else 0)

/-- For each arc, the multipliers of the rules at the crossings, as digits in base `3`, which
show that it has the colour of the arc `0`. -/
def multiplier (a : Fin 55) (c : Fin 55) : ZMod 3 :=
  (look (([
    0, 16751283718752558939879101, 11965169220237484416466658, 126625293967308902,
    16900516059557164392168974, 209304814958020864041341, 16900512721169529896445506,
    16960258827622969864477580, 12174394524765085103076785, 940320078635375194100,
    16900512724396675707443828, 531001868340355303595, 149644052163573165272747,
    12174352315238450666859377, 126625293968903198, 11965625473995752977487981,
    11965626438526605706881050, 16751284882588851953426732, 11965172542563915707350964,
    209304814958021251461587, 148703859562942151391617, 12174021688780182660162038,
    16960011622692410533720253, 208773917783756170457804, 531001868152068768794,
    11965623092727737830453667, 3546544698739239419, 16751283797801774125107455,
    16751281313351669368604759, 16751284755964688039071865, 16751814674080877836067657,
    12174394523529738310502330, 16900512725014349103708092, 11965298172930836126977442,
    940319940127352729024, 16751283768784104038878814, 943741714517247206096,
    11965580958771786186781523, 16960008920988943806676466, 12173940648313745380574078,
    208777970338877808374462, 16960076450424700838640545, 12113778785023939289809505,
    16751158160038483028796953, 11965623069273224120780750, 16752268568701415870512007,
    4927320181342509826328, 11981382772921720878916604, 12044935663314356926330037,
    16751236841746403012169569, 11695753656777215608742093, 15285490800680526161127014,
    4038095050404970059165683, 209057605428100629419408, 19532558094401521913874071] : List ℕ).getD a.val 0) 3 c.val : ℕ)

/-- The passages follow the knot, and a new arc begins only after an undercrossing. -/
theorem passage_spec :
    firstOf (arcOf 0) = 0 ∧
    (∀ k : Fin 110, k.val + 1 < 110 →
      passage (k + 1) = piccirilloKnotDiagram.opp (piccirilloKnotDiagram.edge (passage k)) ∧
        (firstOf (arcOf (k + 1)) = k + 1 ∨
          piccirilloKnotDiagram.isOver (piccirilloKnotDiagram.edge (passage k)) = true ∧
            arcOf (k + 1) = arcOf k)) ∧
    ∀ d, (passage (passageAt d) = d ∨ piccirilloKnotDiagram.edge (passage (passageAt d)) = d) ∧
      arcAt d = arcOf (passageAt d) := by
  decide +kernel

/-- The rules, combined with the multipliers, equate every colour with that of the arc `0`. -/
theorem multiplier_spec : ∀ a i : Fin 55, ∑ c : Fin 55, multiplier a c * ruleCoeff c i =
    (if i = a then 1 else 0) - (if i = 0 then 1 else 0) := by
  decide +kernel

/-- Piccirillo's diagram has only constant colourings modulo `3`. -/
theorem foxColouring_three_constant (κ : piccirilloKnotDiagram.FoxColouring 3)
    (d d' : piccirilloKnotDiagram.Dart) : κ.dart d = κ.dart d' := by
  obtain ⟨h0, hstep, hpos⟩ := passage_spec
  let x : Fin 55 → ZMod 3 := fun a => κ.dart (passage (firstOf a))
  have hy : ∀ (k : ℕ) (hk : k < 110), κ.dart (passage ⟨k, hk⟩) = x (arcOf ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact congrArg (fun j => κ.dart (passage j)) h0.symm
    | succ k ih =>
      intro hk
      have hk' : (⟨k + 1, hk⟩ : Fin 110) = (⟨k, by omega⟩ : Fin 110) + 1 := by
        ext; simp [Fin.val_add]; omega
      rw [hk']
      obtain ⟨hnext, h | ⟨hov, harc⟩⟩ := hstep ⟨k, by omega⟩ hk
      · exact congrArg (fun j => κ.dart (passage j)) h.symm
      · rw [hnext, κ.dart_opp _ hov, κ.dart_edge, ih (by omega), harc]
  have hA : ∀ d, κ.dart d = x (arcAt d) := by
    intro d
    obtain ⟨h | h, harc⟩ := hpos d
    · rw [harc, ← hy (passageAt d).val (passageAt d).isLt, h]
    · rw [harc, ← hy (passageAt d).val (passageAt d).isLt]
      conv_lhs => rw [← h]
      exact κ.dart_edge _
  have hR : ∀ c : Fin 55, ∑ i, ruleCoeff c i * x i = 0 := by
    intro c
    have h := κ.dart_add (c, 0) rfl
    rw [hA, hA, hA] at h
    simp only [ruleCoeff, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact sub_eq_zero.2 h
  have hx : ∀ a, x a = x 0 := by
    intro a
    have h : ∑ c : Fin 55, multiplier a c * ∑ i, ruleCoeff c i * x i = 0 := by
      simp [hR]
    simp only [Finset.mul_sum, ← mul_assoc] at h
    rw [Finset.sum_comm] at h
    simp only [← Finset.sum_mul, multiplier_spec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact sub_eq_zero.1 h
  rw [hA d, hA d', hx, hx (arcAt d')]

/-- The left-handed trefoil is not Piccirillo's knot: it has nine colourings modulo `3`. -/
theorem not_isPiccirilloKnot_leftTrefoil : ¬ IsPiccirilloKnot leftTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  have h := PD.numFoxColourings_eq_of_isDiagramOfSphere ho
    PD.PresentsSanity.isDiagramOf_leftTrefoil.toSphere (Link.Equivalent.refl _) 3
  rw [PD.numFoxColourings_trefoilLeft_three] at h
  have hle : piccirilloKnotDiagram.numFoxColourings 3 ≤ Nat.card (ZMod 3) :=
    Nat.card_le_card_of_injective (fun κ => κ.dart (dartOf 0)) fun κ κ' hκ =>
      PD.FoxColouring.ext
        (funext fun d => ((foxColouring_three_constant κ d (dartOf 0)).trans hκ).trans
          (foxColouring_three_constant κ' (dartOf 0) d))
        (funext fun i => i.elim0)
  rw [h, Nat.card_zmod] at hle
  omega

/-! ### The graded Euler characteristic of the source's table -/

/-- The order in which the sweep meets the crossings. -/
def sweepOrder : List (Fin 55) :=
  [
    10, 11, 22, 39, 50, 51, 49, 38, 37, 23, 36, 24, 29, 30, 52, 12, 9, 40, 41, 31, 8, 42, 7, 32,
    6, 21, 33, 53, 20, 43, 19, 18, 5, 34, 17, 1, 35, 4, 2, 48, 47, 3, 13, 46, 45, 54, 14, 15, 0,
    25, 28, 16, 27, 26, 44]

/-- The steps of the sweep: the labels of the two smoothings of each crossing and the labels
that stay in use. -/
def sweepSteps : List StateSweep.Step := [
    ([(38, 41), (42, 43)], [(38, 43), (42, 41)],
      [38, 41, 42, 43]),
    ([(42, 45), (46, 47)], [(42, 47), (46, 45)],
      [38, 41, 43, 45, 46, 47]),
    ([(88, 89), (45, 41)], [(88, 41), (45, 89)],
      [38, 43, 46, 47, 88, 89]),
    ([(89, 88), (158, 86)], [(89, 86), (158, 88)],
      [38, 43, 46, 47, 86, 158]),
    ([(198, 155), (202, 47)], [(198, 47), (202, 155)],
      [38, 43, 46, 86, 155, 158, 198, 202]),
    ([(202, 154), (206, 43)], [(202, 43), (206, 154)],
      [38, 46, 86, 154, 155, 158, 198, 206]),
    ([(147, 151), (198, 46)], [(147, 46), (198, 151)],
      [38, 86, 147, 151, 154, 155, 158, 206]),
    ([(150, 92), (154, 155)], [(150, 155), (154, 92)],
      [38, 86, 92, 147, 150, 151, 158, 206]),
    ([(146, 93), (150, 151)], [(146, 151), (150, 93)],
      [38, 86, 92, 93, 146, 147, 158, 206]),
    ([(92, 93), (94, 95)], [(92, 95), (94, 93)],
      [38, 86, 94, 95, 146, 147, 158, 206]),
    ([(144, 97), (146, 147)], [(144, 147), (146, 97)],
      [38, 86, 94, 95, 97, 144, 158, 206]),
    ([(94, 97), (98, 99)], [(94, 99), (98, 97)],
      [38, 86, 95, 98, 99, 144, 158, 206]),
    ([(116, 49), (118, 99)], [(116, 99), (118, 49)],
      [38, 49, 86, 95, 98, 116, 118, 144, 158, 206]),
    ([(118, 48), (122, 95)], [(118, 95), (122, 48)],
      [38, 48, 49, 86, 98, 116, 122, 144, 158, 206]),
    ([(206, 122), (169, 39)], [(206, 39), (169, 122)],
      [38, 39, 48, 49, 86, 98, 116, 144, 158, 169]),
    ([(48, 49), (50, 9)], [(48, 9), (50, 49)],
      [9, 38, 39, 50, 86, 98, 116, 144, 158, 169]),
    ([(36, 37), (38, 39)], [(36, 39), (38, 37)],
      [9, 36, 37, 50, 86, 98, 116, 144, 158, 169]),
    ([(158, 37), (162, 124)], [(158, 124), (162, 37)],
      [9, 36, 50, 86, 98, 116, 124, 144, 162, 169]),
    ([(162, 36), (166, 125)], [(162, 125), (166, 36)],
      [9, 50, 86, 98, 116, 124, 125, 144, 166, 169]),
    ([(124, 125), (35, 34)], [(124, 34), (35, 125)],
      [9, 34, 35, 50, 86, 98, 116, 144, 166, 169]),
    ([(30, 33), (34, 35)], [(30, 35), (34, 33)],
      [9, 30, 33, 50, 86, 98, 116, 144, 166, 169]),
    ([(166, 169), (27, 31)], [(166, 31), (27, 169)],
      [9, 27, 30, 31, 33, 50, 86, 98, 116, 144]),
    ([(26, 29), (30, 31)], [(26, 31), (30, 29)],
      [9, 26, 27, 29, 33, 50, 86, 98, 116, 144]),
    ([(33, 29), (130, 87)], [(33, 87), (130, 29)],
      [9, 26, 27, 50, 86, 87, 98, 116, 130, 144]),
    ([(24, 25), (26, 27)], [(24, 27), (26, 25)],
      [9, 24, 25, 50, 86, 87, 98, 116, 130, 144]),
    ([(82, 85), (86, 87)], [(82, 87), (86, 85)],
      [9, 24, 25, 50, 82, 85, 98, 116, 130, 144]),
    ([(130, 25), (79, 83)], [(130, 83), (79, 25)],
      [9, 24, 50, 79, 82, 83, 85, 98, 116, 144]),
    ([(85, 175), (214, 144)], [(85, 144), (214, 175)],
      [9, 24, 50, 79, 82, 83, 98, 116, 175, 214]),
    ([(78, 81), (82, 83)], [(78, 83), (82, 81)],
      [9, 24, 50, 78, 79, 81, 98, 116, 175, 214]),
    ([(81, 69), (105, 175)], [(81, 175), (105, 69)],
      [9, 24, 50, 69, 78, 79, 98, 105, 116, 214]),
    ([(74, 77), (78, 79)], [(74, 79), (78, 77)],
      [9, 24, 50, 69, 74, 77, 98, 105, 116, 214]),
    ([(23, 22), (74, 24)], [(23, 24), (74, 22)],
      [9, 22, 23, 50, 69, 77, 98, 105, 116, 214]),
    ([(18, 21), (22, 23)], [(18, 23), (22, 21)],
      [9, 18, 21, 50, 69, 77, 98, 105, 116, 214]),
    ([(77, 21), (138, 70)], [(77, 70), (138, 21)],
      [9, 18, 50, 69, 70, 98, 105, 116, 138, 214]),
    ([(68, 69), (70, 5)], [(68, 5), (70, 69)],
      [5, 9, 18, 50, 68, 98, 105, 116, 138, 214]),
    ([(4, 5), (6, 7)], [(4, 7), (6, 5)],
      [4, 6, 7, 9, 18, 50, 68, 98, 105, 116, 138, 214]),
    ([(138, 17), (7, 6)], [(138, 6), (7, 17)],
      [4, 9, 17, 18, 50, 68, 98, 105, 116, 214]),
    ([(16, 17), (18, 8)], [(16, 8), (18, 17)],
      [4, 8, 9, 16, 50, 68, 98, 105, 116, 214]),
    ([(8, 9), (10, 11)], [(8, 11), (10, 9)],
      [4, 10, 11, 16, 50, 68, 98, 105, 116, 214]),
    ([(190, 12), (11, 10)], [(190, 10), (11, 12)],
      [4, 12, 16, 50, 68, 98, 105, 116, 190, 214]),
    ([(186, 13), (190, 50)], [(186, 50), (190, 13)],
      [4, 12, 13, 16, 68, 98, 105, 116, 186, 214]),
    ([(12, 13), (14, 15)], [(12, 15), (14, 13)],
      [4, 14, 15, 16, 68, 98, 105, 116, 186, 214]),
    ([(15, 14), (54, 16)], [(15, 16), (54, 14)],
      [4, 54, 68, 98, 105, 116, 186, 214]),
    ([(182, 57), (186, 116)], [(182, 116), (186, 57)],
      [4, 54, 57, 68, 98, 105, 182, 214]),
    ([(180, 61), (182, 98)], [(180, 98), (182, 61)],
      [4, 54, 57, 61, 68, 105, 180, 214]),
    ([(214, 178), (0, 180)], [(214, 180), (0, 178)],
      [0, 4, 54, 57, 61, 68, 105, 178]),
    ([(54, 57), (58, 59)], [(54, 59), (58, 57)],
      [0, 4, 58, 59, 61, 68, 105, 178]),
    ([(58, 61), (3, 63)], [(58, 63), (3, 61)],
      [0, 3, 4, 59, 63, 68, 105, 178]),
    ([(0, 1), (2, 3)], [(0, 3), (2, 1)],
      [1, 2, 4, 59, 63, 68, 105, 178]),
    ([(63, 2), (67, 103)], [(63, 103), (67, 2)],
      [1, 4, 59, 67, 68, 103, 105, 178]),
    ([(110, 4), (59, 103)], [(110, 103), (59, 4)],
      [1, 67, 68, 105, 110, 178]),
    ([(1, 65), (66, 67)], [(1, 67), (66, 65)],
      [65, 66, 68, 105, 110, 178]),
    ([(106, 68), (110, 66)], [(106, 66), (110, 68)],
      [65, 105, 106, 178]),
    ([(104, 105), (106, 107)], [(104, 107), (106, 105)],
      [65, 104, 107, 178]),
    ([(107, 65), (178, 104)], [(107, 104), (178, 65)],
      [])]

/-! ### The Jones polynomial -/

/-- The Jones polynomial itself, read off the identity with the table: the pairs (exponent of `t`,
coefficient). -/
def jonesList : List (ℤ × ℤ) :=
  [(-2, -1), (-1, 3), (0, -1), (1, -1), (2, 2), (3, -1), (5, -1), (6, 1), (8, -1), (9, 1),
    (11, -1), (12, 1), (13, 1), (14, -1), (16, 1), (18, -1), (23, -1), (24, 1)]

/-! ### The trace of the Conway knot -/

open Kirby in
/-- The trace partnership: every Piccirillo knot has a 0-trace diffeomorphic to one of every Conway
knot; the diffeomorphism preserves orientations for the mirror image of `IsConwayKnot`. -/
theorem hasTraceOfConwayKnot
    {C K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : IsConwayKnot C) (hK : IsPiccirilloKnot K) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ((⊤ : ℕ∞) : WithTop ℕ∞) W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
      (_ : IsManifold (𝓡∂ 4) ((⊤ : ℕ∞) : WithTop ℕ∞) W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
      IsZeroTrace K W o ∧ IsZeroTrace C W' (-o') ∧ IsZeroTrace C.sphereMirror W' o' ∧
        o.Diffeomorphic o' := by
  obtain ⟨C₀, K₀, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, W, _, _, _, o, W', _, _, _, o', hW, hW', -, hF⟩ :=
    FurtherTheory.exists_isPiccirilloKnot_traces
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hK
  have hC' : IsZeroTrace C W' (-o') := by
    rcases ha.isotopicB_or_reverse ha₀ with e | e
    · exact hW'.of_isotopicB e.symm
    · exact hW'.reverse.of_isotopicB e.symm
  have hK' : IsZeroTrace K W o := by
    rcases hb.isotopicB_or_reverse hb₀ with e | e
    · exact hW.of_isotopicB e.symm
    · exact hW.reverse.of_isotopicB e.symm
  have hneg : -(-o') = o' := Manifold.Orientation.ext fun x => neg_neg (o'.toFun x)
  exact ⟨W, inferInstance, inferInstance, inferInstance, o, W', inferInstance, inferInstance,
    inferInstance, o', hK', hC', hneg ▸ FurtherTheory.isZeroTrace_sphereMirror hC', hF⟩

open Kirby in
/-- As manifolds, orientations aside, the trace of Piccirillo's knot is that of the Conway knot,
whichever of the two mirror images is meant. -/
theorem diffeomorphicTraces
    {C K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : IsConwayKnot C ∨ IsConwayKnot C.sphereMirror) (hK : IsPiccirilloKnot K) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ((⊤ : ℕ∞) : WithTop ℕ∞) W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
      (_ : IsManifold (𝓡∂ 4) ((⊤ : ℕ∞) : WithTop ℕ∞) W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
      IsZeroTrace K W o ∧ IsZeroTrace C W' o' ∧
        Nonempty (W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W') := by
  rcases hC with hC | hC
  · obtain ⟨W, i₁, i₂, i₃, o, W', j₁, j₂, j₃, o', h, h', -, F, -⟩ := hasTraceOfConwayKnot hC hK
    exact ⟨W, i₁, i₂, i₃, o, W', j₁, j₂, j₃, -o', h, h', ⟨F⟩⟩
  · obtain ⟨W, i₁, i₂, i₃, o, W', j₁, j₂, j₃, o', h, -, h', F, -⟩ := hasTraceOfConwayKnot hC hK
    have hmm : C.sphereMirror.sphereMirror = C := Link.ext fun i t => Subtype.ext <| by
      show sphereMirrorMap (sphereMirrorMap (C i t : EuclideanSpace ℝ (Fin 4))) = _
      ext j
      fin_cases j <;> simp [sphereMirrorMap_apply]
    exact ⟨W, i₁, i₂, i₃, o, W', j₁, j₂, j₃, o', h, hmm ▸ h', ⟨F⟩⟩

/-! ### The sign of Rasmussen's invariant -/

/-- The invariant is at least `2`. -/
theorem two_le_rasmussenInvariant
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPiccirilloKnot K) :
    2 ≤ rasmussenInvariant K :=
  FurtherTheory.two_le_rasmussenInvariant_piccirilloKnot h

/-- Piccirillo's knot is not slice. -/
theorem not_isSlice
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPiccirilloKnot K) :
    ¬ IsSlice K :=
  FurtherTheory.not_isSlice_piccirilloKnot h

/-- Piccirillo's knot is not concordant to the Conway knot. -/
theorem not_concordant_conway
    {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPiccirilloKnot K)
    (hC : IsConwayKnot C) : ¬ Concordant K C :=
  FurtherTheory.not_concordant_conwayKnot h hC

/-- The notion singles out one knot, up to isotopy and its direction. -/
theorem isotopicB_or_reverse
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPiccirilloKnot K)
    (h' : IsPiccirilloKnot K') : K.IsotopicB K' ∨ K.IsotopicB K'.reverse := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨o', ho'⟩ := h'
  exact ho.isotopicB_or_reverse ho'

/-- The reversed knot is Piccirillo's knot too: the direction is not part of the notion. -/
theorem reverse {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsPiccirilloKnot K) : IsPiccirilloKnot K.reverse := by
  obtain ⟨o, ho⟩ := h
  exact ⟨⟨fun d => !o.out d, fun d => congrArg _ (o.out_edge d), fun d => congrArg _ (o.out_opp d),
    fun k => !o.loopDir k⟩, ho.reverse fun _ => rfl⟩

/-- Exactly one chirality has a positive invariant: the mirror image has invariant at most `-2`,
where the source gives `2` for `K'`. -/
theorem rasmussenInvariant_sphereMirror_le
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPiccirilloKnot K) :
    rasmussenInvariant K.sphereMirror ≤ -2 := by
  have h2 := two_le_rasmussenInvariant (reverse h)
  have hsum := FurtherTheory.rasmussenInvariant_add_sphereMirror_reverse K.reverse
  have he : K.reverse.sphereMirror.reverse = K.sphereMirror :=
    Link.ext fun i t => by
      simp [Link.reverse, Link.sphereMirror, Link.reorient, Link.rotate, Link.flip]
  rw [he] at hsum
  omega

end Knot.PiccirilloKnotSanity
