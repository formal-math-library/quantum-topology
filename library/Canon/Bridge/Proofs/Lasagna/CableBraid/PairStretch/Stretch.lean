/-
Stretches of two moving links that reverse a pair of crossings.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairSteps
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.ReversedCrossings
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.PlanarPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieSegments
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedRelabel

/-!
# Pair stretches

Between two times two surfaces whose slices have one shadow, with the heights reversed at some
crossings, have a pair stretch if a movie of the one and a movie of the other between the switched
drawings have matrices that are pair twins.  Pair stretches compose.

## Main definitions

* `LinkCobordism.HasPairStretch`.

## Main results

* `LinkCobordism.HasPairStretch.trans`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

/-- Pair twins after the identities. -/
theorem LinkHomology.Twin.IsPairTwinMap.id_comp {D D' E E' : LinkDiagram} {τ : Twin D D'}
    {τ' : Twin E E'} {k : Type*} [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
    {hE' : (ofLinkDiagram E').IsPlanar} {F : allStates k hD ⟶ allStates k hE}
    {F' : allStates k hD' ⟶ allStates k hE'} (h : Twin.IsPairTwinMap τ τ' k F F') :
    Twin.IsPairTwinMap τ τ' k (𝟙 _ ≫ F) (𝟙 _ ≫ F') := by
  rwa [Category.id_comp, Category.id_comp]

namespace LinkCobordism

variable {A B A' B' : Link} {D E H : LinkDiagram} {L M N L' M' N' : Link}
  {V : D.Drawing L} {W : E.Drawing M} {X : H.Drawing N} {U : Finset (Fin D.numCrossings)}
  {U₁ : Finset (Fin E.numCrossings)} {U₂ : Finset (Fin H.numCrossings)}

/-- Movies of two surfaces between drawings and their switched drawings whose matrices are pair
twins for the switched crossings. -/
def HasPairStretch (T : LinkCobordism A B) (T' : LinkCobordism A' B') (t t' : ℝ)
    (S : V.Switching U L') (S' : W.Switching U₁ M') (odd : Fin D.numCrossings → Bool)
    (odd' : Fin E.numCrossings → Bool) : Prop :=
  ∃ (J : Movie T t V t' W) (J' : Movie T' t S.drawing t' S'.drawing)
    (G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ W.isPlanar_ofLinkDiagram)
    (G' : allStates ℤ S.drawing.isPlanar_ofLinkDiagram ⟶
      allStates ℤ S'.drawing.isPlanar_ofLinkDiagram),
    J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
      Twin.IsPairTwinMap (Twin.switchSet D U odd) (Twin.switchSet E U₁ odd') ℤ G G'

/-- Pair stretches compose. -/
theorem HasPairStretch.trans {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t m t' : ℝ}
    {S : V.Switching U L'} {S₁ : W.Switching U₁ M'} {S₂ : X.Switching U₂ N'}
    {odd : Fin D.numCrossings → Bool} {odd₁ : Fin E.numCrossings → Bool}
    {odd₂ : Fin H.numCrossings → Bool} (h : HasPairStretch T T' t m S S₁ odd odd₁)
    (h' : HasPairStretch T T' m t' S₁ S₂ odd₁ odd₂) :
    HasPairStretch T T' t t' S S₂ odd odd₂ := by
  obtain ⟨J, J', G, G', hJ, hJ', hG, hG', hpair⟩ := h
  obtain ⟨K, K', G₁, G₁', hK, hK', hG₁, hG₁', hpair'⟩ := h'
  exact ⟨J.append K, J'.append K', G ≫ G₁, G' ≫ G₁', hJ.append hK, hJ'.append hK',
    hG.append hG₁, hG'.append hG₁', hpair.comp hpair'⟩

end LinkCobordism

end Canon

end
