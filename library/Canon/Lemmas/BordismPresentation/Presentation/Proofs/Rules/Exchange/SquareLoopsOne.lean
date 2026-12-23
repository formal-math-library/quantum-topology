/-
The square of two loops at one component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertedHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareCells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardExchange

/-!
# Two loops at one component

Two handles inserted one after the other at the start of a component, and the second inserted
after the first instead, are a square over two loops at that component: handles inserted and
removed at the two places slide past each other.

## Main results

* `BordismPresentation.StandardSquare.loops_one_lower`, `loops_one_mixed`, `loops_one_mixed'`:
  the equations of cells besides `loops_one`.
* `BordismPresentation.StandardPiece.hasLeadingSquares_loopsOne`: the squares.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardSquare

open BordismPresentation.MappingClass
open BordismPresentation.StandardHandle (closed genus lower)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus removed at the front and a cell behind it, in either order. -/
theorem behind_remove {B : Type*} [Bicategory B] {p : B} {R T T' : p ⟶ p} (e : R ⟶ 𝟙 p)
    (c : T ⟶ T') : R ◁ c ≫ e ▷ T' ≫ (λ_ T').hom = e ▷ T ≫ (λ_ T).hom ≫ c := by
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- A torus inserted at the front and a cell behind it, in either order. -/
theorem insert_behind {B : Type*} [Bicategory B] {p : B} {R T T' : p ⟶ p} (x : 𝟙 p ⟶ R)
    (c : T ⟶ T') : ((λ_ T).inv ≫ x ▷ T) ≫ R ◁ c = c ≫ (λ_ T').inv ≫ x ▷ T' := by
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- Cells on one component, composed. -/
theorem component_comp {g₁ g₂ g₃ : ℕ} (hs : List ℕ) (x : tower D g₁ ⟶ tower D g₂)
    (y : tower D g₂ ⟶ tower D g₃) :
    (D.unit ◁ x ▷ D.counit) ▷ closed D hs ≫ (D.unit ◁ y ▷ D.counit) ▷ closed D hs =
      (D.unit ◁ (x ≫ y) ▷ D.counit) ▷ closed D hs := by
  simp only [comp_whiskerRight, whiskerLeft_comp]

/-- **Two loops at one component, removed.** -/
theorem loops_one_lower (a : ℕ) (hs : List ℕ) :
    lower D (a + 1) ▷ closed D hs ≫ lower D a ▷ closed D hs =
      (D.unit ◁ removeAt D (a + 1) 1 ▷ D.counit) ▷ closed D hs ≫ lower D a ▷ closed D hs := by
  refine (component_comp D hs (removeAt D (a + 1) 0) (removeAt D a 0)).trans
    (Eq.trans ?_ (component_comp D hs (removeAt D (a + 1) 1) (removeAt D a 0)).symm)
  refine congrArg (fun z => (D.unit ◁ z ▷ D.counit) ▷ closed D hs) ?_
  exact (Category.assoc _ _ _).trans
    (behind_remove D.epsilon (D.epsilon ▷ tower D a ≫ (λ_ (tower D a)).hom)).symm

/-- **A loop inserted at the start and one removed after it.** -/
theorem loops_one_mixed (a : ℕ) (hs : List ℕ) :
    genus D (a + 1) ▷ closed D hs ≫ (D.unit ◁ removeAt D (a + 1) 1 ▷ D.counit) ▷ closed D hs =
      lower D a ▷ closed D hs ≫ genus D a ▷ closed D hs := by
  refine (component_comp D hs (insertAt D (a + 1) 0) (removeAt D (a + 1) 1)).trans
    (Eq.trans ?_ (component_comp D hs (removeAt D a 0) (insertAt D a 0)).symm)
  exact congrArg (fun z => (D.unit ◁ z ▷ D.counit) ▷ closed D hs)
    (insert_behind D.epsilonDagger (D.epsilon ▷ tower D a ≫ (λ_ (tower D a)).hom))

/-- **A loop inserted after the first and the first removed.** -/
theorem loops_one_mixed' (a : ℕ) (hs : List ℕ) :
    insertHandle D (a + 1) 1 ▷ closed D hs ≫ lower D (a + 1) ▷ closed D hs =
      lower D a ▷ closed D hs ≫ genus D a ▷ closed D hs := by
  refine (component_comp D hs (insertAt D (a + 1) 1) (removeAt D (a + 1) 0)).trans
    (Eq.trans ?_ (component_comp D hs (removeAt D a 0) (insertAt D a 0)).symm)
  refine congrArg (fun z => (D.unit ◁ z ▷ D.counit) ▷ closed D hs) ?_
  exact (behind_remove D.epsilon ((λ_ (tower D a)).inv ≫ D.epsilonDagger ▷ tower D a)).trans
    (Category.assoc _ _ _).symm

end BordismPresentation.StandardSquare

namespace BordismPresentation.StandardPiece

open scoped Manifold ContDiff
open BordismB Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

/-- **Squares over two loops at one component**, given the handle inserted after the first. -/
theorem hasLeadingSquares_loopsOne_of_inserted
    (hins : ∀ (a : ℕ) (hs : List ℕ),
      ∃ (x : standardSurface (builtModel hA) ((a + 1) :: hs) ⟶
          standardSurface (builtModel hA) ((a + 2) :: hs))
        (γ : C(Circle, (standardSurface (builtModel hA) ((a + 2) :: hs)).carrier)),
        IsHandleValue hI hι H (hs := (a + 1) :: hs) (hs' := (a + 2) :: hs) x γ
            (StandardSquare.insertHandle (dataOfModel φ) (a + 1) 1 ▷ closed (dataOfModel φ) hs)
            (((dataOfModel φ).unit ◁ MappingClass.removeAt (dataOfModel φ) (a + 1) 1 ▷
              (dataOfModel φ).counit) ▷ closed (dataOfModel φ) hs) ∧
          toClass x = (builtModel hA).paragraph (insertPara (a + 1) 1 hs) ∧
          SameCircle γ (inHead hA hs (handleLoop hA hι (a + 2) 1))) :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 1
      (fun _ => 0) fun _ => 0 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, hs, rfl⟩ : ∃ a l, hs = a :: l := by
    cases hs with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨w, hw⟩ := hQ false
  obtain ⟨x, γ, hx, hxc, hγ⟩ := hins a hs
  have hstand : ∀ (R : Bool → (closedValue (builtModel hA) (a :: hs)).carrier),
      (∀ i, InPlace (builtModel hA) 0 (a :: hs) (R i)) →
      ∀ v : (componentValue (builtModel hA) a).carrier,
        StandsOn (Cell.cls (builtModel hA) (.genus a hs)) (genusBelt hI hA hι a hs)
          fun i => surfaceEquiv (closedValue (builtModel hA) (a :: hs)) (R i) := fun R hR v z => by
    refine (standsOn_genusBelt hA hι hs hI a v z).trans (exists_congr fun i => ?_)
    obtain ⟨u, hu⟩ := hR i
    show z ∈ connectedComponent (inFirst (componentValue (builtModel hA) a) _ v) ↔
      z ∈ connectedComponent (surfaceEquiv _ (R i))
    rw [← hu, connectedComponent_eq (mem_connectedComponent_inFirst hA hs hI u v)]
    rfl
  refine hasSquareOver_of_cells (a := inHead hA hs (handleLoop hA hι (a + 2) 0))
    (b := inHead hA hs (handleLoop hA hι (a + 2) 1)) (.genus a hs) (.genus (a + 1) hs)
    (.genus a hs) hx (StandardSquare.loops_one _ a hs).symm
    (StandardSquare.loops_one_lower _ a hs) (StandardSquare.loops_one_mixed _ a hs)
    (StandardSquare.loops_one_mixed' _ a hs) (sameCircle_genusBelt hA hι hs hI (a + 1)).symm
    hγ.symm ?_ ?_ (apart_handleLoop hA hι hs (Fin.zero_ne_one)) (hstand P hP v) (hstand Q hQ w)
  · exact (carried_genus_handleLoop hA hι (a + 1) hs 0).congr
      (sameCircle_genusBelt hA hι hs hI a).symm (.refl _)
  · exact (carried_insert_handleLoop (g := a + 1) (i := 1) hι hxc 0).congr
      (sameCircle_genusBelt hA hι hs hI a).symm (.refl _)

open MappingClass in
open Lyubashenko.MappingClass in
/-- **Squares over two loops at one component.** -/
theorem hasLeadingSquares_loopsOne {ρ : ∀ h, componentMod (builtModel hI.isAnomalyFree_data) h →*
      Aut (φ.sentence (closedComponentSentence h))}
    {H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ}
    {cover exists_translate natural}
    {b : Aut (torus (dataOfModel φ))}
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := J) (collarWidth / 2) g)
      (componentLongitude (I := J) ι g) (V g))
    (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
          (componentLongitude (I := J) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹))
    (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
          (componentLongitude (I := J) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹) →
      HEq (ρ g (QuotientGroup.mk (toMember q))).hom
        ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
          g).toHandleData.chainTwist i).hom)
    (hb : b.hom = (dataOfModel φ).dehnTwistA) :
    HasLeadingSquares (builtModel hI.isAnomalyFree_data)
      (builtPieces hI hι H cover exists_translate natural) 1 (fun _ => 0) fun _ => 0 :=
  hasLeadingSquares_loopsOne_of_inserted fun a hs =>
    exists_isHandleValue_insert hI hι V H hT hcurves htwist hval hb (a + 1) 1 hs

end BordismPresentation.StandardPiece
