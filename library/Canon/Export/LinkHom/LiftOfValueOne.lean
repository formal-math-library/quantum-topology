/-
Lifts of formal chain maps with value one at the canonical colours of the oriented resolutions.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Export.LinkHom.ColourValue
import Canon.Export.LinkHom.FormalComparison
import Canon.Export.LinkHom.RegionColour
import Mathlib.Algebra.Homology.Homotopy

/-!
# Lifts with value one

A lift up to a unit of a formal chain map is pinned down, up to homotopy, by its value between the
canonical generators of Lee's theory, the colours that the regions put on the circles of the two
oriented resolutions.

## Main definition

* `Export.IsLiftOfValueOne`: a lift up to a unit whose value between canonical colours is one.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export

open scoped Classical in
/-- The colour of each circle of the smoothing of a state by a colour of the points: `true` if all
its points have it. -/
noncomputable def loopColour (X : OrientedTangleDiagram []) (s : X.State)
    (k : CodePoint X.toCode → Bool) : (X.smoothing s).Loop → Bool :=
  fun l => decide (∀ p, loopThrough X s p = l → k p = true)

/-- The unit `u` times the value between the colourings `x` and `y` of every combination of
cobordisms in the class `g` is one. -/
def IsNormalisingUnit {O O' : Smoothing 0} (u : GaussianIntˣ) (x : O.Loop → Bool)
    (y : O'.Loop → Bool) (g : Cob3l.of O ⟶ Cob3l.of O') : Prop :=
  ∀ z : Cob3.freeOf O ⟶ Cob3.freeOf O', (Cob3l.quotient 0).map z = g →
    (u : GaussianInt) * colourValue x y z = 1

/-- A chain map of disoriented complexes over the Gaussian integers is, under two comparisons,
**a lift of value one** of a formal chain map, given by its entries: it is homotopic to a chain map
whose entry between every two states is a unit times the alternately oriented entry carried
through the comparisons, and this unit times the value of the formal entry between the oriented
resolutions, their circles coloured by the regions on the left, is one, by whatever combination of
cobordisms that entry is written.

See more: clark-morrison-walker-functoriality p.61 ; rasmussen-slice-genus p.4 ; rasmussen-slice-genus p.5
Convention: a property, no claim that a lift exists; the value of a map is that of its homotopy class, read on the formal lift; the colour of the regions on the left is Lee's canonical generator of the diagram, `false`, `true` being the colours `a`, `b` rescaled as for `colourValue`. -/
def IsLiftOfValueOne {X Y : OrientedTangleDiagram []}
    (κ : FormalComparison GaussianInt gaussianI X) (κ' : FormalComparison GaussianInt gaussianI Y)
    (φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y)
    (f : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) : Prop :=
  let s : X.State := X.toCode.1.orientedState X.toCode.2
  let t : Y.State := Y.toCode.1.orientedState Y.toCode.2
  ∃ (k : CodePoint X.toCode → Bool) (k' : CodePoint Y.toCode → Bool) (u : GaussianIntˣ)
    (φ₁ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y),
    IsRegionColour X k ∧ IsRegionColour Y k' ∧ Nonempty (Homotopy φ φ₁) ∧
      (∀ a a', chainEntry φ₁ a a' = (u : GaussianInt) •
        ((κ.iso a).inv ≫
          (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map (f a a') ≫
          (κ'.iso a').hom)) ∧
      IsNormalisingUnit u (loopColour X s k) (loopColour Y t k') (f s t)

end Export
