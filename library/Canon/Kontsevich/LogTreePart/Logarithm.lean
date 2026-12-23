import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BracketedEnds
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.RingTheory.GradedCompletionExp
import Canon.Tangle.FramedQTangle

/-!
# The logarithm of the Kontsevich integral of a string link

The Kontsevich integral `Z(T)` of a framed string link `T` with `m` strands, with parentheses on its
two sets of end points, is a series of Jacobi diagrams on the strands that begins with the empty
diagram. It is the integral of every q-tangle diagram of `T` with these parentheses. Its logarithm
is formed in the completed algebra of the diagrams on `m` strands, whose product is stacking.

## Main definitions

* `Kontsevich.strandIntegral Φ D hD`: the integral of a q-tangle diagram of `m` strands, as an
  element of this algebra.
* `Kontsevich.parenthesizedIntegral hΦ hG T`: the integral `Z(T)`.
* `Kontsevich.stringLinkIntegralLog hΦ hG T`: the series `C = log Z(T)`.

## Main results

* `Kontsevich.exists_isDiagramOf`: every framed parenthesized tangle has a diagram.
* `Kontsevich.existsUnique_strandIntegral_eq`: all its diagrams have the same integral.
-/

open FiniteTypeFoundations Jacobi StrandChord

noncomputable section

namespace Kontsevich

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)} {m : ℕ}

/-- The Kontsevich integral of a q-tangle diagram whose components are `m` intervals, as an element
of the completed algebra of Jacobi diagrams on `m` strands. -/
def strandIntegral (Φ : CompletedChordAlgebra K (Fin 3)) (D : QTangleDecomposition (Fin m))
    (hD : D.closed = fun _ => false) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  let Z : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun _ => false)) :=
    hD ▸ D.integral Φ
  GradedCompletion.mk _ fun d => ⟨Z.1 d, Z.2 d⟩

/-- `D` is a q-tangle diagram of the framed parenthesized tangle `T`, whose components are `m`
intervals: it presents `T` and has the parentheses of `T` on its ends. -/
def IsDiagramOf (D : QTangleDecomposition (Fin m)) (T : FramedParenthesizedTangleB m 0) : Prop :=
  D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm T.toFramedTangleB ∧
    Level.unsigned D.top = Level.unsigned T.topParen ∧
      Level.unsigned D.bottom = Level.unsigned T.botParen

/-- Every framed parenthesized tangle has a diagram. -/
theorem exists_isDiagramOf (T : FramedParenthesizedTangleB m 0) : ∃ D, IsDiagramOf D T := by
  have h {w : NonAssocWord Bool} {l : List Bool} (h : Level.signList w = l) :
      (Level.unsigned w).length = l.length :=
    (QTangleDecomposition.length_signList w).symm.trans (congrArg _ h)
  exact QTangleDecomposition.exists_presents_unsigned _ _ (h T.toList_topParen)
    (h T.toList_botParen)

/-- All diagrams of a framed parenthesized tangle have the same integral. -/
theorem existsUnique_strandIntegral_eq (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (T : FramedParenthesizedTangleB m 0) :
    ∃! Z, ∀ (D : QTangleDecomposition (Fin m)) (hD : D.closed = fun _ => false),
      IsDiagramOf D T → strandIntegral Φ D hD = Z := by
  have hZ {f : Fin m → Bool} (h : f = fun _ => false) (z : CompletedChordAlgebra K (Fin m)) :
      (h ▸ completedChordsToJacobi K f z : GradedCompletion.space (TangleSpace.degreePart K
        (skeletonKinds fun _ => false))) = completedChordsToJacobi K (fun _ => false) z := by
    subst h
    rfl
  obtain ⟨D, hD⟩ := exists_isDiagramOf T
  have hc : D.closed = fun _ => false := funext (let ⟨_, _, _, hT, _⟩ := hD.1; hT.1)
  refine ⟨strandIntegral Φ D hc, fun E hE h => ?_, fun Z hZ => (hZ D hc hD).symm⟩
  have key := h.1.withNu_eq_of_unsigned hΦ hG hD.1 (h.2.1.trans hD.2.1.symm)
    (h.2.2.trans hD.2.2.symm)
  rw [hE] at key
  simp only [strandIntegral, QTangleDecomposition.integral, hZ, key]

/-- The Kontsevich integral `Z(T)` of a framed parenthesized tangle `T` whose components are `m`
intervals, for a group-like associator `Φ`: the integral of every q-tangle diagram of `T`. -/
def parenthesizedIntegral (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (T : FramedParenthesizedTangleB m 0) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  (existsUnique_strandIntegral_eq hΦ hG T).choose

/-- The logarithm `C = log Z(T)` of the Kontsevich integral of a framed string link `T` with `m`
strands and with parentheses on its ends, for a group-like associator `Φ`, as a series of Jacobi
diagrams on the strands, whose product is stacking. It is the only series of connected diagrams with
`exp C = Z(T)` (`FurtherNotions.BracketedIntegral.eq_stringLinkIntegralLog_iff`).

The order of the ends and their parentheses matter, their places do not. The logarithm of the
integral over the chords of the curve, `Kontsevich.stringLinkIntegral`, also depends on the places
of the ends, in degree `2`
(`ComparisonTheorems.StringLinkLog.component_two_log_stringLinkIntegral_twistBeside_ne`).

The source takes `C` in the space `𝒞(X)` of connected diagrams with coloured legs; here it is a
series of connected diagrams on the strands, which symmetrization identifies with these. In the
integral a minimum has the factor `ν` and a maximum none, which makes no difference for string
links.

See more: moffatt-aarhus-integral-mu p.9
Convention: `exp` is that of stacking; symmetrization identifies connected diagrams on the strands with the source's `𝒞(X)`. `Φ` is any group-like associator over any field of characteristic `0`, not only `ℚ`; `T` is any framed parenthesized tangle of `m` intervals; a minimum carries `ν`, a maximum nothing. -/
def stringLinkIntegralLog (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    (T : FramedParenthesizedTangleB m 0) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.log (parenthesizedIntegral hΦ hG T)

end Kontsevich

end
