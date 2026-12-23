import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.PolynomialMaps

/-!
# The functors corepresented by polynomial algebra objects

If a polynomial algebra object is free on its variables, the functor that it corepresents is the
one corepresented by the module on the variables, evaluated on underlying complexes.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_polynomialMaps_evalAt`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]
  [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]

/-- Maps out of a free polynomial algebra object are maps out of the module on its variables. -/
theorem areNaturallyEquivalent_polynomialMaps_evalAt
    (hX : HasSmallSimplices.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}))
    {Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
    (hY : InfinityFoundations.IsYonedaEmbedding Y) (R : PolynomialAlgebraCat k)
    (hR : IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
    {g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.kanComplexNerve.{u}}
    {θ : Edge SSet.kanComplexNerve.point
      (g.app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (variablesModule R))))}
    (hθ : IsUniversalArrow g θ) :
    AreNaturallyEquivalent
      (polynomialMaps Y ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex R))
      (commutativeAlgebraForget (connectiveVectProj k) ≫ g) := by
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := SSet.kanComplexNerve.{u})
    (Truncated.HomotopyCategory.homMk θ.toTruncated ≫
    Truncated.HomotopyCategory.homMk ((variablesEdge R).map g).toTruncated)
  obtain ⟨s⟩ : Nonempty (Edge.CompStruct θ ((variablesEdge R).map g) e) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 he.symm
  have hU : IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k) ≫ g)
      (d := polynomialObject R) e :=
    IsUniversalArrow.comp_of_compStruct hθ hR s
  obtain ⟨el, -, hel⟩ := hY.exists_elements
  have key : ∀ P, polynomialObject R = P →
      ∀ a, SSet.opObjEquiv a = P →
        AreNaturallyEquivalent (Y ≫ SSet.evalAt SSet.kanComplexNerve.{u} a)
          (commutativeAlgebraForget (connectiveVectProj k) ≫ g) := by
    rintro P hP a rfl
    obtain ⟨η, -, hη⟩ := (hel a).1
    exact areNaturallyEquivalent_of_isUniversalArrow_point hX hη
      (θ := e.ofEq rfl (congrArg
        ((commutativeAlgebraForget (connectiveVectProj k) ≫ g).app (op ⦋0⦌)) hP))
      (IsUniversalArrow.of_edge_eq hU hP.symm rfl)
  rw [polynomialMaps_evalAt]
  exact key _ rfl _ (SSet.opObjEquiv.apply_symm_apply _)

end DerivedGeometry

end
