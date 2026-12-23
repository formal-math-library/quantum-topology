import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Corepresented
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialFullyFaithful
import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.PointsRecognition
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexesHeart
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents

/-!
# Maps out of polynomial algebra objects into ordinary algebras

If polynomial algebra objects are free on their variables, the maps out of one into the algebra
object of an ordinary algebra form a discrete space, that of the maps of algebras.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2 and Remark 25.1.1.3.

## Main results

* `DerivedGeometry.isHomotopyEquivalence_mapSpaceMap_toAlgebraObjects`
* `DerivedGeometry.exists_isUniversalArrow_toAlgebraObjects_comp`
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]
  [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]

/-- Algebra maps out of a polynomial algebra are linear maps out of the module of variables. -/
theorem bijective_variablesMap_comp (R : PolynomialAlgebraCat k) (A : CommAlgCat.{u} k)
    (η : variablesModule R ⟶ (algebraToModule k).obj (CommAlgCat.of k R.Ring))
    (hη : ∀ i, η.hom (Pi.basisFun k (Fin R.arity) i) = (MvPolynomial.X i : R.Ring)) :
    Function.Bijective fun g : CommAlgCat.of k R.Ring ⟶ A => η ≫ (algebraToModule k).map g := by
  have key : ∀ (g : CommAlgCat.of k R.Ring ⟶ A) i,
      (η ≫ (algebraToModule k).map g).hom (Pi.basisFun k (Fin R.arity) i) =
        g.hom (MvPolynomial.X i) := fun g i =>
    congrArg g.hom (hη i)
  refine ⟨fun g g' h => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_), fun φ =>
    ⟨CommAlgCat.ofHom (MvPolynomial.aeval (R := k) (S₁ := A)
      (show Fin R.arity → A from fun i => φ.hom (Pi.basisFun k (Fin R.arity) i))), ?_⟩⟩
  · exact (key g i).symm.trans ((congrArg (fun φ : variablesModule R ⟶ _ => φ.hom
      (Pi.basisFun k (Fin R.arity) i)) h).trans (key g' i))
  · refine ModuleCat.hom_ext ((Pi.basisFun k (Fin R.arity)).ext fun i => ?_)
    exact (key _ i).trans (MvPolynomial.aeval_X (R := k) (S₁ := A) _ i)

/-- Algebra objects of algebras see the maps out of a free polynomial algebra. -/
theorem isHomotopyEquivalence_mapSpaceMap_toAlgebraObjects (R : PolynomialAlgebraCat k)
    (hR : IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
    (A : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (toAlgebraObjects k)
      (nerveEquiv.symm (CommAlgCat.of k R.Ring)) A) := by
  let R₀ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (CommAlgCat.of k R.Ring)
  let η₀ : variablesModule R ⟶ (algebraToModule k).obj (CommAlgCat.of k R.Ring) := variablesMap R
  let e₀ : Edge (nerveEquiv.symm (variablesModule R)) ((nerveMap (algebraToModule k)).app _ R₀) :=
    nerveArrow (algebraToModule k) η₀
  have he₀ : IsUniversalArrow (nerveMap (algebraToModule k)) (d := R₀) e₀ := by
    refine isUniversalArrow_of_bijective.{u, u} e₀ fun B => ?_
    obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
    let E₁ : (CommAlgCat.of k R.Ring ⟶ B) ≃ Edge R₀ (nerveEquiv.symm B) :=
      Equiv.ofBijective nerve.edgeMk
        ⟨fun g g' h => (nerve.homEquiv_edgeMk g).symm.trans
          ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk g')),
        nerve.edgeMk_surjective⟩
    refine (Function.Bijective.of_comp_iff _ E₁.bijective).1 ?_
    have hfun : (fun f : Edge R₀ (nerveEquiv.symm B) =>
        nerve.homEquiv e₀ ≫ nerve.homEquiv (f.map (nerveMap (algebraToModule k)))) ∘ E₁ =
        fun g => η₀ ≫ (algebraToModule k).map g := funext fun g => by
      have h1 : nerve.homEquiv e₀ = η₀ :=
        (congrArg nerve.homEquiv (show e₀ = nerve.edgeMk η₀ from Edge.ext rfl)).trans
          (nerve.homEquiv_edgeMk η₀)
      have h2 := nerve.homEquiv_edgeMk_map_nerveMap g (algebraToModule k)
      exact congrArg₂ (fun a b => a ≫ b) h1 h2
    rw [hfun]
    exact bijective_variablesMap_comp R B η₀ (variablesMap_basisFun R)
  have h₁ : IsUniversalArrow (nerveMap (algebraToModule k) ≫ moduleComplexes k) (d := R₀)
      (e₀.map (moduleComplexes k)) :=
    IsUniversalArrow.comp_of_compStruct
      (isUniversalArrow_id_of_isHomotopyEquivalence (moduleComplexes k)
        (isFullyFaithful_iff.1 (isFullyFaithful_moduleComplexes k) _)) he₀
          (Edge.CompStruct.idComp _)
  have hedge : (variablesEdge R).edge = (e₀.map (moduleComplexes k)).edge :=
    congrArg ((moduleComplexes k).app (op ⦋1⦌)) (rfl :
      (ComposableArrows.mk₁ (variablesMap R) : (nerve (ModuleCat.{u} k) : SSet.{u + 1}) _⦋1⦌) =
        ComposableArrows.mk₁ η₀)
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_of_comp_eq (toAlgebraObjects k)
    (commutativeAlgebraForget (connectiveVectProj k)) (toAlgebraObjects_forget k)
    (a := R₀) rfl (variablesEdge R) hR
    (fun e he => (SSet.Edge.ext (he.trans hedge) : e = e₀.map (moduleComplexes k)) ▸ h₁) A

/-- A universal element at a polynomial algebra object restricts to ordinary algebras. -/
theorem exists_isUniversalArrow_toAlgebraObjects_comp (R : PolynomialAlgebraCat k)
    (hR : IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
    {F : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ SSet.kanComplexNerve.{u}}
    {η : Edge SSet.kanComplexNerve.point (F.app _ (polynomialObject R))}
    (hη : IsUniversalArrow F η) :
    ∃ η' : Edge SSet.kanComplexNerve.point ((toAlgebraObjects k ≫ F).app _
        (nerveEquiv.symm (CommAlgCat.of k R.Ring))),
      η'.edge = η.edge ∧ IsUniversalArrow (toAlgebraObjects k ≫ F) η' := by
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  have hj := isUniversalArrow_id_of_isHomotopyEquivalence (toAlgebraObjects k)
    (isHomotopyEquivalence_mapSpaceMap_toAlgebraObjects R hR)
  exact ⟨Edge.mk η.edge η.src_eq η.tgt_eq, rfl,
    IsUniversalArrow.comp_of_compStruct (H := toAlgebraObjects k) (G := F) hη hj
      ((Edge.CompStruct.compId η).ofEq rfl
        (congrArg Edge.edge (Edge.map_id _ F)).symm rfl)⟩

end DerivedGeometry

end
