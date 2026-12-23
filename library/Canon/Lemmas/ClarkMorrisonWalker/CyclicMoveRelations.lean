/-
The relations between the surfaces of the cyclic closed third move modulo two.
-/
import Canon.ClarkMorrisonWalker.Cube
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSphere
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveTurns
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresCircle
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresIsotopy
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresLast
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresStraightHigh
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresTurnP
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresTurnS
import Canon.Lemmas.ClarkMorrisonWalker.CyclicSquaresTurnT
import Canon.Lemmas.ClarkMorrisonWalker.SaddleSelf
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# The relations of the cyclic closed third move

Saddles between equal states are identities and turns are multiples of identities by `ω` or `ω⁻¹`,
so the surfaces of the move commute with the saddles of the two cubes up to the factors listed
here; where two turns meet the factor is `ω ^ 2`, which is `-1` for the units of the source.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.saddle_capCircle`: the cap undoes the saddle onto the small
  circle up to the factor `ω`.
* `ClarkMorrisonWalker.CyclicClosure.inclusion_saddle`: the inclusion followed by that saddle.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

/-- The objects of the states of the first side, modulo two with `ω = 1`. -/
abbrev obj₀ (a : frame₀.toCode.1.State) : DisCob (ZMod 2) 1 := stateObject (ZMod 2) 1 frame₀ a

/-- The objects of the states of the second side. -/
abbrev obj₁ (a : frame₁.toCode.1.State) : DisCob (ZMod 2) 1 := stateObject (ZMod 2) 1 frame₁ a

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The saddle between two states of the first side. -/
def sad₀ (a b : frame₀.toCode.1.State) :
    stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ b :=
  DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 a b)

/-- The saddle between two states of the second side. -/
def sad₁ (a b : frame₁.toCode.1.State) :
    stateObject R ω frame₁ a ⟶ stateObject R ω frame₁ b :=
  DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 a b)

/-- The morphism of the inclusion. -/
def incl : stateObject R ω frame₀ straight₀ ⟶ stateObject R ω frame₀ circ₀ :=
    DisCob.ofSurface inclusion

/-- The morphism of the cap of the small circle. -/
def capHom : stateObject R ω frame₀ circ₀ ⟶ stateObject R ω frame₀ low₀ :=
    DisCob.ofSurface capCircle

/-- The morphism from the state after the small circle. -/
def birth : stateObject R ω frame₀ high₀ ⟶
    stateObject R ω frame₁ isoV₁ := DisCob.ofSurface birthEdge

/-- The morphism of the slide at the first isotopy state. -/
def homP : stateObject R ω frame₀ iso₀ ⟶
    stateObject R ω frame₁ iso₁ := DisCob.ofSurface slideP

/-- The morphism of the slide next to the circle. -/
def homU : stateObject R ω frame₀ isoU₀ ⟶
    stateObject R ω frame₁ isoV₁ := DisCob.ofSurface slideU

/-- The morphism of the slide next to the straight state. -/
def homV : stateObject R ω frame₀ isoV₀ ⟶
    stateObject R ω frame₁ isoU₁ := DisCob.ofSurface slideV

/-- The morphism of the slide at the last isotopy state. -/
def homT : stateObject R ω frame₀ isoT₀ ⟶
    stateObject R ω frame₁ isoT₁ := DisCob.ofSurface slideT

/-- The morphism of the slide at the straight state. -/
def homS : stateObject R ω frame₀ straight₀ ⟶
    stateObject R ω frame₁ straight₁ := DisCob.ofSurface slideS

/-- The morphism from the straight state onto the circle after the slide. -/
def homC : stateObject R ω frame₀ straight₀ ⟶
    stateObject R ω frame₁ circ₁ := DisCob.ofSurface slideCircle

/-- A saddle between equal states of the first side is the identity. -/
theorem sad₀_self (a : frame₀.toCode.1.State) : (sad₀ a a : stateObject R ω frame₀ a ⟶ _) = 𝟙 _ :=
  SaddleSelf.ofSurface_saddleSurface_self _ _ _

/-- A saddle between equal states of the second side is the identity. -/
theorem sad₁_self (a : frame₁.toCode.1.State) : (sad₁ a a : stateObject R ω frame₁ a ⟶ _) = 𝟙 _ :=
  SaddleSelf.ofSurface_saddleSurface_self _ _ _

/-- A turn before a surface and a saddle between equal states after it give a factor. -/
theorem of_turn_left {a b : frame₀.toCode.1.State} {u : R}
    {t : stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ a}
    {x y : stateObject R ω frame₀ a ⟶ stateObject R ω frame₀ b}
    (h : t ≫ x = y ≫ sad₀ b b) (ht : t = u • 𝟙 _) : u • x = y := by
  rwa [ht, Linear.smul_comp, Category.id_comp, sad₀_self, Category.comp_id] at h

/-- A turn after a surface and a saddle between equal states give a factor. -/
theorem of_turn_right {a b : frame₁.toCode.1.State} {u : R}
    {t : stateObject R ω frame₁ b ⟶ stateObject R ω frame₁ b}
    {x y : stateObject R ω frame₁ a ⟶ stateObject R ω frame₁ b}
    (h : x ≫ t = y ≫ sad₁ b b) (ht : t = u • 𝟙 _) : u • x = y := by
  rwa [ht, Linear.comp_smul, Category.comp_id, sad₁_self, Category.comp_id] at h

/-- Where the factors of two turns meet, one is the other times `ω ^ 2 = -1`. -/
theorem eq_neg_of_smul {A B : DisCob R ω} (hω : (ω : R) ^ 2 = -1) {x y : A ⟶ B}
    (h : (ω : R) • x = ((ω⁻¹ : Rˣ) : R) • y) : y = -x := by
  have h' := congrArg ((ω : R) • ·) h
  simp only [smul_smul, Units.mul_inv, one_smul, ← sq, hω, neg_smul] at h'
  exact h'.symm

/-- The cap undoes the saddle onto the small circle, up to a turn. -/
theorem saddle_capCircle :
    (sad₀ low₀ circ₀ : stateObject R ω frame₀ low₀ ⟶ _) ≫ capHom = (ω : R) • 𝟙 _ := by
  refine (Circle.capIdent (R := R) (ω := ω)).trans ?_
  show _ ≫ sad₀ low₀ low₀ = _
  rw [sad₀_self, Category.comp_id, turn1_eq]

/-- The inclusion followed by the saddle after the small circle is the saddle between, times `ω`. -/
theorem inclusion_saddle :
    incl ≫ sad₀ circ₀ high₀ =
      (ω : R) • (sad₀ straight₀ high₀ : stateObject R ω frame₀ straight₀ ⟶ _) := by
  refine (Circle.inclusionEdge (R := R) (ω := ω)).trans ?_
  show sad₀ straight₀ high₀ ≫ _ = _
  rw [turn2_eq, Linear.comp_smul, Category.comp_id]

/-- The inclusion followed by the cap is zero. -/
theorem inclusion_capCircle :
    incl ≫ (capHom : stateObject R ω frame₀ circ₀ ⟶ _) = 0 :=
  Sphere.inclusion_comp_capCircle

/-- The square between the first isotopy states on the side of the circle. -/
theorem square_PU (hω : (ω : R) ^ 2 = -1) :
    homP ≫ sad₁ iso₁ isoV₁ = -((sad₀ iso₀ isoU₀ : stateObject R ω frame₀ iso₀ ⟶ _) ≫ homU) := by
  refine eq_neg_of_smul hω ?_
  have hl := of_turn_left (TurnP.squarePULeft_eq (R := R) (ω := ω)) turn3_eq
  have hr := of_turn_right (TurnP.squarePURight_eq (R := R) (ω := ω)) turn4_eq
  have h := TurnP.squarePU (R := R) (ω := ω)
  rw [← hl, ← hr, Linear.smul_comp, Linear.comp_smul] at h
  exact h

/-- The square between the first isotopy states on the straight side. -/
theorem square_PV :
    (sad₀ iso₀ isoV₀ : stateObject R ω frame₀ iso₀ ⟶ _) ≫ homV = homP ≫ sad₁ iso₁ isoU₁ :=
      Isotopy.squarePV

/-- The square into the last isotopy state on the side of the circle. -/
theorem square_UT :
    (sad₀ isoU₀ isoT₀ : stateObject R ω frame₀ isoU₀ ⟶ _) ≫ homT = homU ≫ sad₁ isoV₁ isoT₁ :=
      Isotopy.squareUT

/-- The square into the last isotopy state on the straight side. -/
theorem square_VT (hω : (ω : R) ^ 2 = -1) :
    homV ≫ sad₁ isoU₁ isoT₁ = -((sad₀ isoV₀ isoT₀ : stateObject R ω frame₀ isoV₀ ⟶ _) ≫ homT) := by
  refine eq_neg_of_smul hω ?_
  have hl := of_turn_left (TurnT.squareVTLeft_eq (R := R) (ω := ω)) turn5_eq
  have hr := of_turn_right (TurnT.squareVTRight_eq (R := R) (ω := ω)) turn6_eq
  have h := TurnT.squareVT (R := R) (ω := ω)
  rw [← hl, ← hr, Linear.smul_comp, Linear.comp_smul] at h
  exact h

/-- From the straight state to the layer of the other side. -/
theorem square_SU (hω : (ω : R) ^ 2 = -1) :
    homS ≫ sad₁ straight₁ isoV₁ = -((sad₀ straight₀ high₀ :
      stateObject R ω frame₀ straight₀ ⟶ _) ≫ birth) := by
  refine eq_neg_of_smul hω ?_
  have hl := of_turn_left (TurnS.straightULeft_eq (R := R) (ω := ω)) turn7_eq
  have hr := of_turn_right (TurnS.straightURight_eq (R := R) (ω := ω)) turn8_eq
  have h := TurnS.straightU (R := R) (ω := ω)
  rw [← hl, ← hr, Linear.smul_comp, Linear.comp_smul] at h
  exact h

/-- From the straight state to the isotopy layer. -/
theorem square_SV :
    (sad₀ straight₀ isoV₀ : stateObject R ω frame₀ straight₀ ⟶ _) ≫ homV =
      homC ≫ sad₁ circ₁ isoU₁ := StraightHigh.straightV

/-- The two ways to the state after the circle of the other side. -/
theorem square_SH :
    (homC : stateObject R ω frame₀ straight₀ ⟶ _) ≫ sad₁ circ₁ high₁ =
      homS ≫ sad₁ straight₁ high₁ :=
  StraightHigh.straightHigh

/-- The two ways from the circle to the layer. -/
theorem square_OU :
    (sad₀ circ₀ high₀ : stateObject R ω frame₀ circ₀ ⟶ _) ≫ birth = sad₀ circ₀ isoU₀ ≫ homU :=
      Circle.circleU

/-- The square above the circle. -/
theorem square_HT :
    (birth : stateObject R ω frame₀ high₀ ⟶ _) ≫ sad₁ isoV₁ isoT₁ = sad₀ high₀ isoT₀ ≫ homT :=
      Last.highT

/-- Two edges of a square of the first cube compose to the diagonal surface. -/
theorem sad₀_comp (s : frame₀.toCode.1.State) (c d : frame₀.toCode.1.Crossing) (hcd : c ≠ d)
    {t u : frame₀.toCode.1.State} (ht : Function.update s c true = t)
    (hu : Function.update t d true = u) : (sad₀ s t : stateObject R ω frame₀ s ⟶ _) ≫ sad₀ t u =
      sad₀ s u := by
  subst ht hu
  exact frame₀.toCode.1.ofSurface_saddle_comp _ R ω s c d hcd

/-- The square from the first state to the state after the circle. -/
theorem square_low_high :
    (sad₀ low₀ straight₀ : stateObject R ω frame₀ low₀ ⟶ _) ≫ sad₀ straight₀ high₀ =
      sad₀ low₀ circ₀ ≫ sad₀ circ₀ high₀ :=
  (sad₀_comp low₀ (crossingNo₀ 0) (crossingNo₀ 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (sad₀_comp low₀ (crossingNo₀ 1) (crossingNo₀ 0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).symm

/-- The square from the first state to the layer next to the circle. -/
theorem square_low_isoU :
    (sad₀ low₀ iso₀ : stateObject R ω frame₀ low₀ ⟶ _) ≫ sad₀ iso₀ isoU₀ =
      sad₀ low₀ circ₀ ≫ sad₀ circ₀ isoU₀ :=
  (sad₀_comp low₀ (crossingNo₀ 2) (crossingNo₀ 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (sad₀_comp low₀ (crossingNo₀ 1) (crossingNo₀ 2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).symm

/-- The square from the first state to the layer next to the straight state. -/
theorem square_low_isoV :
    (sad₀ low₀ straight₀ : stateObject R ω frame₀ low₀ ⟶ _) ≫ sad₀ straight₀ isoV₀ =
      sad₀ low₀ iso₀ ≫ sad₀ iso₀ isoV₀ :=
  (sad₀_comp low₀ (crossingNo₀ 0) (crossingNo₀ 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (sad₀_comp low₀ (crossingNo₀ 2) (crossingNo₀ 0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).symm

end ClarkMorrisonWalker.CyclicClosure

end
