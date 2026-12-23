/-
Pushforward along the projection from a product.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystem

/-!
# Pushforward along a projection

Let `X` be covered by stable affine opens indexed by a finite ordered set `ι`, so that its opens
are their intersections, indexed by the non-empty subsets.  The derived pushforward along the
projection `X × Y ⟶ Y` sends a complex to the total complex of its alternating Čech complex in
the first factor.  Each term is exact, so this is defined on derived categories without
resolutions.

## Main definitions

* `GradedRingDiagram.chartPos`: a set of charts as an open.
* `GradedRingDiagram.derivedPushforwardSnd`: the pushforward.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]

/-- The intersection of the charts in a non-empty set; the empty set, whose open does not enter
the Čech complex, is sent to the intersection of all of them. -/
def chartPos (S : Finset ι) : {s : Finset ι // s.Nonempty} :=
  if h : S.Nonempty then ⟨S, h⟩ else ⟨Finset.univ, Finset.univ_nonempty⟩

omit [LinearOrder ι] in
theorem chartPos_of_nonempty {S : Finset ι} (h : S.Nonempty) : chartPos S = ⟨S, h⟩ :=
  dif_pos h

omit [LinearOrder ι] in
theorem chartPos_mono {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T) :
    chartPos S ≤ chartPos T := by
  rw [chartPos_of_nonempty hS, chartPos_of_nonempty (hS.mono h)]
  exact h

variable (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The Čech complexes of the restrictions of a complex on a product to the opens of the first
factor. -/
abbrev pushforwardComplex :
    CochainComplex (X.prod Y).Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  AlternatingCech.totalOn (sndSystem chartPos fun hS h => chartPos_mono hS h)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)

/-- **Derived pushforward along the projection `X × Y ⟶ Y`**: the total alternating Čech complex
in the charts of `X`, whose sections over an open `V` of `Y` are in each degree the products of
the sections over the intersections of charts times `V`, keeping weights.

See more: standard textbooks
Convention: computed by the Čech complex of a finite affine cover of the fibre factor, whose opens are all intersections of its charts; the chosen order of the charts enters only through signs. -/
def derivedPushforwardSnd :
    DerivedCategory (X.prod Y).Modules ⥤ DerivedCategory Y.Modules :=
  CochainComplex.descend (pushforwardComplex X Y)

instance : (derivedPushforwardSnd X Y).CommShift ℤ :=
  inferInstanceAs ((CochainComplex.descend (pushforwardComplex X Y)).CommShift ℤ)

instance : (derivedPushforwardSnd X Y).IsTriangulated :=
  inferInstanceAs (CochainComplex.descend (pushforwardComplex X Y)).IsTriangulated

end AlgebraicGeometry.GradedRingDiagram

end
