/-
Functoriality up to sign over dotted cobordisms, from that of the bracket.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.BarNatan.Projectivization
import Canon.Lemmas.BarNatan.MovieDottedDegree
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Topology.Knot.Khovanov.BarNatan.Grading

/-!
# Functoriality up to sign over dotted cobordisms

The clause on movies of the corollary on dotted cobordisms, from functoriality up to sign of the
bracket and the Euler characteristic of presented cobordisms.
-/

open CategoryTheory

namespace BarNatan

/-- Over dotted cobordisms the chain map of a movie has degree the Euler characteristic of the
cobordism that it presents and depends, up to homotopy and sign, only on its isotopy class. -/
theorem toDotted_movie_map_functorial (R : Type) [CommRing R]
    (hKh : ∀ so, IsFunctorialUpToSign so)
    (hχ : ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F₀.link F₁.link) (m : Movie X Y)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S →
        m.eulerDegree = AlgebraicTopology.eulerCharacteristic S.surface) :
    ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
      (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
      (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      let Ψ := (Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
      Ψ.map (m.map so).hom ∈ CochainComplex.homDeg
        (Mat_.homDeg (Cob3Dotl.homGrading R 0).homDeg) _ _
        (AlgebraicTopology.eulerCharacteristic S.surface + X.numPositive - X.numNegative -
          Y.numPositive + Y.numNegative) ∧
      (S.IsotopicB S' →
        Nonempty (Homotopy (Ψ.map (m.map so).hom) (Ψ.map (m'.map so).hom)) ∨
        Nonempty (Homotopy (Ψ.map (m.map so).hom) (-Ψ.map (m'.map so).hom))) := by
  intro so X Y F₀ F₁ S S' m m' J J' Ψ hm hm'
  refine ⟨?_, fun hS => nonempty_homotopy_toDotted_or_neg R
    (hKh so X Y F₀ F₁ S S' m m' J J' hS hm hm')⟩
  rw [← hχ X Y F₀ F₁ S m J hm]
  exact m.toDotted_map_mem_homDeg R so

end BarNatan
