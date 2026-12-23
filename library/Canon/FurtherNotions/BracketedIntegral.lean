import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Lemmas.FiniteTypeFoundations.QTangle.PresentedLinking
import Canon.Lemmas.Kontsevich.Bracketed.Associator
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkDiagram
import Canon.Tangle.FramedQTangle
import Canon.Associator.Drinfeld
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents

/-!
# The Kontsevich integral of q-tangles from a Drinfeld associator

A framed q-tangle is drawn as a stack of crossings, maxima, minima and moves of brackets, with the
brackets of the q-tangle on its ends. All these diagrams have the same integral for a Drinfeld
associator, which is the Kontsevich integral `Z` of the q-tangle.

A string link becomes a q-tangle when brackets are put on its end points, the same at the top and at
the bottom, and so it has an integral, too.

## Main definitions

* `FurtherNotions.qTangleIntegral hφ e L`: the integral `Z(L)` of the framed q-tangle `L` for the
  Drinfeld associator `φ`.
* `Supplements.framedStringLinkIntegral hφ hT hb w`: the integral of the string link `T` with the
  framing numbers `w` and the brackets `b`.
* `Kontsevich.bracketedIntegral`: another name of the integral of string links.

## Main results

* `FurtherNotions.existsUnique_integral`: all diagrams of a framed q-tangle have the same integral.
* `Supplements.existsUnique_bracketedIntegral`: the q-tangles of a string link have one integral.
-/

open FiniteTypeFoundations Jacobi StrandChord
open Kontsevich (Level)
open FurtherNotions.BracketedIntegral

noncomputable section

namespace FurtherNotions

variable {K : Type*} [Field K] [Algebra ℚ K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} {X : Type} [Fintype X] [DecidableEq X]
  {a c : ℕ}

/-- All diagrams of a framed q-tangle `L`, with its brackets on their ends, have the same
integral. -/
theorem existsUnique_integral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (e : X ≃ Fin a ⊕ Fin c) (L : FramedParenthesizedTangleB a c) :
    ∃! Z : GradedCompletion.space
        (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight)),
      ∀ (D : QTangleDecomposition X) (hD : D.closed = fun x => (e x).isRight),
        D.Presents e L.toFramedTangleB → Level.unsigned D.top = Level.unsigned L.topParen →
          Level.unsigned D.bottom = Level.unsigned L.botParen →
            hD ▸ D.integral (associatorOfSeries K φ) = Z := by
  have hlen {w : NonAssocWord Bool} {l : List Bool} (h : Level.signList w = l) :
      (Level.unsigned w).length = l.length :=
    (QTangleDecomposition.length_signList w).symm.trans (congrArg _ h)
  have hcast {f g : X → Bool} (h : f = g) (z : CompletedChordAlgebra K X) :
      (h ▸ completedChordsToJacobi K f z :
        GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds g))) =
          completedChordsToJacobi K g z := by
    subst h
    rfl
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_unsigned e L.toFramedTangleB
    (hlen L.toList_topParen) (hlen L.toList_botParen)
  have hc : D.closed = fun x => (e x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD; hT.1)
  refine ⟨hc ▸ D.integral (associatorOfSeries K φ), fun E hE hEL ht' hb' => ?_,
    fun Z hZ => (hZ D hc hD ht hb).symm⟩
  have key := hEL.withNu_eq_of_unsigned (isAssociator_evalChords hφ)
    (isGroupLike_associatorOfSeries hφ.groupLike) hD (ht'.trans ht.symm) (hb'.trans hb.symm)
  rw [hE] at key
  simp only [QTangleDecomposition.integral, hcast]
  exact key

/-- The **Kontsevich integral** `Z(L)` of a framed q-tangle `L`, as a series of Jacobi diagrams on
its components, for a Drinfeld associator `φ`: the integral
(`FiniteTypeFoundations.QTangleDecomposition.integral`) of every diagram of `L` with the brackets of
`L` on its ends. The components are named by `X`, `x` being the component `e x` of `L`. The integral
takes one q-tangle above another to the composite, one beside another to the product, and has the
printed values on the elementary q-tangles; no other function does
(`FurtherNotions.forall_eq_qTangleIntegral_iff`).

See more: chm-functorial-lmo-invariant p.19
See more: chm-functorial-lmo-invariant p.18
See more: chm-functorial-lmo-invariant p.53
Convention: the q-tangles are those in the cube, which is a box here; `φ` is a Drinfeld associator with the parameter `1` over any field of characteristic zero, the source's being `ℚ`. -/
def qTangleIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (e : X ≃ Fin a ⊕ Fin c)
    (L : FramedParenthesizedTangleB a c) :
    GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight)) :=
  (existsUnique_integral hφ e L).choose

/-- The integral of a framed q-tangle, from any of its diagrams. -/
theorem qTangleIntegral_eq (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    {e : X ≃ Fin a ⊕ Fin c} {L : FramedParenthesizedTangleB a c} {D : QTangleDecomposition X}
    (hD : D.Presents e L.toFramedTangleB) (ht : Level.unsigned D.top = Level.unsigned L.topParen)
    (hb : Level.unsigned D.bottom = Level.unsigned L.botParen) :
    qTangleIntegral hφ e L = completedChordsToJacobi K (fun x => (e x).isRight)
      (D.withNu (associatorOfSeries K φ) D.numMinima) := by
  have hc : D.closed = fun x => (e x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD; hT.1)
  refine ((existsUnique_integral hφ e L).choose_spec.1 D hc hD ht hb).symm.trans ?_
  obtain ⟨levels, top, bottom, joins, closed, _, _, _, _, _, _⟩ := D
  obtain rfl : closed = fun x => (e x).isRight := hc
  rfl

/-- A diagram of a string link presents the isotopic string links with its framing numbers. -/
theorem presents_of_isStringLinkDiagram {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}
    {b : NonAssocWord Unit} {w : Fin m → ℤ} {L : FramedTangleB m 0}
    {D : QTangleDecomposition (Fin m)} (hD : IsStringLinkDiagram b T w D) (hT : T.IsStringLink p)
    (hL : L.toTangleB.IsStringLink p) (hTL : T.FixedEndIsotopic L.toTangleB)
    (hw : ∀ i, L.framingNumber i = w i) :
    D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L := by
  obtain ⟨ht, hb, hD, S, hTS, h0, hS⟩ := hD
  exact IsStringLinkDiagram.presents hw ⟨ht, hb, hD, S, hTL.symm.trans hTS, fun i => by
    rw [h0, (hT.2 i).1, (hL.2 i).1, hTL.height_eq], hS⟩

end FurtherNotions

namespace Supplements

open FurtherNotions

variable {K : Type*} [Field K] [Algebra ℚ K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} {m : ℕ} {p : Fin m → ℝ}
  {T : TangleB m 0} {b : NonAssocWord Unit}

/-- A string link `T`, framed so that the signs of the crossings of the strand `i` with itself add
up to `w i`, and with the brackets `b` on its end points at the top and at the bottom, is a framed
q-tangle. All these q-tangles have the same integral. -/
theorem existsUnique_bracketedIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hb : b.length = m) (w : Fin m → ℤ) :
    ∃! Z : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)),
      ∀ (L : FramedParenthesizedTangleB m 0) (D : QTangleDecomposition (Fin m)),
        L.toTangleB.IsStringLink p → T.FixedEndIsotopic L.toTangleB →
          Level.unsigned L.topParen = b → Level.unsigned L.botParen = b →
            D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L.toFramedTangleB →
              (∀ i, D.writhe i i = w i) → ∀ d, GradedCompletion.component _ d Z =
                (qTangleIntegral hφ (Equiv.sumEmpty (Fin m) (Fin 0)).symm L).1 d := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb w
  have key {L : FramedParenthesizedTangleB m 0} (hL : L.toTangleB.IsStringLink p)
      (hTL : T.FixedEndIsotopic L.toTangleB) (ht : Level.unsigned L.topParen = b)
      (hb : Level.unsigned L.botParen = b) (hw : ∀ i, L.framingNumber i = w i) (d : ℕ) :
      GradedCompletion.component _ d (diagramIntegral (associatorOfSeries K φ) D) =
        (qTangleIntegral hφ (Equiv.sumEmpty (Fin m) (Fin 0)).symm L).1 d := by
    rw [qTangleIntegral_eq hφ (presents_of_isStringLinkDiagram hD hT hL hTL hw)
      (hD.1.trans ht.symm) (hD.2.1.trans hb.symm)]
    exact PowerSeries.coeff_mk d (completedChordsToJacobi K (fun _ => false)
      (D.withNu (associatorOfSeries K φ) D.numMinima)).1
  refine ⟨diagramIntegral (associatorOfSeries K φ) D, fun L E hL hTL ht hb' hE hw =>
    key hL hTL ht hb' fun i => (hE.framingNumber_eq_writhe i).trans (congrArg _ (hw i)),
    fun Z hZ => ?_⟩
  obtain ⟨L, hL, hTL, hw⟩ := exists_framed_isStringLink hT w
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  have hlen (top : Bool) : (L.faceWord top).length = b.length :=
    (length_faceWord_of_isStringLink hL top).trans hb.symm
  let L' : FramedParenthesizedTangleB m 0 := ⟨L, f b L.topWord, f b L.botWord,
    (hf b _ (hlen true)).2, (hf b _ (hlen false)).2⟩
  have h := hZ L' D hL hTL (hf b _ (hlen true)).1 (hf b _ (hlen false)).1
    (presents_of_isStringLinkDiagram hD hT hL hTL hw) hD.2.2.1
  exact GradedCompletion.ext fun d => (h d).trans
    (key (L := L') hL hTL (hf b _ (hlen true)).1 (hf b _ (hlen false)).1 hw d).symm

/-- The **Kontsevich integral** `Z(T)` of a string link `T` on `m` strands, as a series of Jacobi
diagrams on the strands, for a Drinfeld associator `φ`. Brackets `b` on the end points, the same at
the bottom and at the top, and a framing make `T` a framed q-tangle, and `Z(T)` is the integral of
this q-tangle. The strand `i` has the framing number `w i`, which is the sum of the signs of its
crossings with itself in every diagram.

See more: nosaka-milnor-orr-invariants p.7
See more: chm-functorial-lmo-invariant p.53
Convention: the q-tangles are the string links in the cube with one word `b` at both ends, as on the second page, and framed by the numbers `w`; `φ` is a Drinfeld associator with the parameter `1` over any field of characteristic zero, the source's being `ℚ`. -/
def framedStringLinkIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hb : b.length = m) (w : Fin m → ℤ) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  (existsUnique_bracketedIntegral hφ hT hb w).choose

end Supplements

namespace Kontsevich

/-- The **Kontsevich integral** `Z(T)` of a string link `T` on `m` strands with the framing numbers
`w` and the brackets `b` on its end points, for a Drinfeld associator `φ`: another name of
`FurtherNotions.bracketedIntegral`.

See more: nosaka-milnor-orr-invariants p.7
See more: chm-functorial-lmo-invariant p.53
Convention: the q-tangles are the string links in the cube with one word `b` at both ends, as on the second page, and framed by the numbers `w`; `φ` is a Drinfeld associator with the parameter `1` over any field of characteristic zero, the source's being `ℚ`. -/
abbrev bracketedIntegral {K : Type*} [Field K] [Algebra ℚ K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))} {m : ℕ} {p : Fin m → ℝ}
    {T : TangleB m 0} {b : NonAssocWord Unit} (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hT : T.IsStringLink p) (hb : b.length = m) (w : Fin m → ℤ) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  Supplements.framedStringLinkIntegral hφ hT hb w

end Kontsevich

end
