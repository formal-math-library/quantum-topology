/-
Functoriality of Khovanov homology under link cobordisms, up to sign, proved.
-/
import Canon.BarNatan.GradedHomology.Proofs.Assembly
import Canon.BarNatan.GradedHomology.Statements
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Bridge.Proofs.BarNatan.TriangleReadings

/-!
# Functoriality of Khovanov homology up to sign: proof

`BarNatan.khovanovHomology_functorial_up_to_sign_proved` proves
`BarNatan.khovanovHomology_functorial_up_to_sign`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- Khovanov homology is functorial in link cobordisms, up to sign.

Route: the functoriality of the bracket up to homotopy and sign (Bar-Natan, Theorem 4) is
`BarNatan.functorialClauses_of_readings`, for the readings `BarNatan.hasReadings` of the steps of a
movie, and homology is applied to it by `BarNatan.khovanovHomology_functorial_up_to_sign_of`.
Departures: Theorem 4 is proved on small columns of a surface over discs, without the movie moves of
Carter and Saito; the quantum degree is counted step by step and is the Euler characteristic of the
surface by `BarNatan.Movie.eulerDegree_eq_eulerCharacteristic_of_represents`, where the source
appeals to the grading of cobordisms. -/
theorem khovanovHomology_functorial_up_to_sign_proved
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    let H := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism F₀.link F₁.link),
      (∀ (m : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → ∀ i j : ℤ,
        (khovanovHomologyPart X Fin.instLinearOrder (so X) i j).map (H m i).hom ≤
          khovanovHomologyPart Y Fin.instLinearOrder (so Y) i
            (j + AlgebraicTopology.eulerCharacteristic S.surface)) ∧
      ∀ (m m' : Movie X Y) (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S →
        (∀ i : ℤ, H m i = H m' i) ∨ ∀ i : ℤ, H m i = -H m' i) ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ →
        (∀ i : ℤ, H m i = 𝟙 _) ∨ ∀ i : ℤ, H m i = -𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        (∀ i : ℤ, H m'' i = H m i ≫ H m' i) ∨ ∀ i : ℤ, H m'' i = -(H m i ≫ H m' i) :=
  khovanovHomology_functorial_up_to_sign_of so (functorialClauses_of_readings hasReadings so)
    fun _ _ F₀ F₁ S m J h => m.eulerDegree_eq_eulerCharacteristic_of_represents F₀ J F₁ S h

end BarNatan

end
