import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginDelta
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.PointStep
import Canon.DerivedGeometry.ClosedSupport.Statements
import Canon.Lemmas.SatakeTheory.DeRhamLine.Proofs.LineLocalisation

/-!
# D-modules supported on a closed subscheme: proof

D-modules are coCartesian families of modules over dg points.  The left adjoint of restriction to
the closed locus is built at each point from Koszul algebras of cycles cutting out the locus; on
the line it sends the unit to the delta module because the delta module is killed away from the
origin and has fibre the unit there.

## Main results

* `DerivedGeometry.dmodules_supported_on_closed_proved`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

open Prestack

/-- D-modules with closed support: pullback to a closed subscheme has a fully faithful left
adjoint whose image is the D-modules killed on the open complement, and the adjoint for the origin
of the affine line sends the unit to the delta module in homological degree `-1`.

Route: the cited proposition is not among the books at hand; the argument is ours.
* The adjoint, full faithfulness and the image: `exists_isLeftAdjoint_closedImmersion`, from the
  step at a point by squares of Koszul algebras.
* The evaluation at the origin, a map of the point to the line over it with a left adjoint of
  pullback, and a unit object: `exists_originEvaluation` and `exists_origin_leftAdjoint`.
* The D-modules on the line as complexes over the Weyl algebra:
  `deRham_line_equiv_weylModules_proved`.
* The delta module is killed on every complement of the origin and its fibre there is a unit object:
  `deltaObject_killed_and_fibre`.
* Every left adjoint of pullback to the origin sends a unit object to any such module:
  `exists_isInvertibleEdge_origin`. -/
theorem dmodules_supported_on_closed_proved (k : Type u) [Field k] [CharZero k] :
    let ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
      ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
    let A₀ := (toAnimated k).app _ (algebraVertex ground)
    let A₁ := (toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))
    let line : Prestack k := Spec A₁
    let δ := lineDerivation k
    let W := WeylAlgebra k (Fin 1)
    (∀ (X Z U : Prestack k) (i : Z ⟶ X) (j : U ⟶ X), IsClosedImmersionWithComplement i j →
      ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
        IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
          essentialImage L = dmodKilledBy j) ∧
    ∃ ε : (polynomialDGAlgebra k 1).1 ⟶ ground.1,
      (∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p) ∧
      (∃ (o : Spec A₀ ⟶ line) (L : (DMod (Spec A₀) : SSet.{u + 1}) ⟶ DMod line),
        IsMapOfAlgebraEdge ((algebraEdge ε).map (toAnimated k)) o ∧
          IsLeftAdjoint L (underlyingPullback (deRhamMap o))) ∧
      (∃ (v : (DMod (Spec A₀) : SSet.{u + 1}) _⦋0⦌) (h : _),
        SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham (Spec A₀)), h⟩ v) ∧
      ∃ q, IsToDeRham (Y := line) q ∧
        ∃ (Λ : nerve (ConnectionTuples δ) ⟶ DModTensor line)
          (F : nerve (ChainComplex (ModuleCat.{u} W) ℤ) ⟶ DMod line)
          (E : derivedInfinityCategory (ModuleCat.{u} W) ⟶ DMod line),
          Λ ≫ qcohProj (deRham line) = ConnectionTuples.toNFin δ ∧
          IsLocalization Λ (ConnectionTuples.quasiIsos δ) ∧
          AreNaturallyEquivalentOver (modProj _)
            (Λ ≫ Prestack.pullback q ≫
              evaluation line (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
            (nerveMap (ConnectionTuples.forget δ) ≫ constantForms (polynomialDGAlgebra k 1)) ∧
          IsLocalization F
            {e | QuasiIso (show ComposableArrows (ChainComplex (ModuleCat.{u} W) ℤ) 1 from e).hom} ∧
          AreNaturallyEquivalentOver (qcohProj (deRham line))
            (nerveMap (toWeylComplex k) ≫ F ≫ (DMod line).ι)
            (nerveMap (ConnectionModule.single δ) ≫ Λ) ∧
          InfinityCat.IsEquivalence E ∧
          AreNaturallyEquivalentOver (qcohProj (deRham line))
            (derivedOfFibrant (ModuleCat.{u} W) ≫ E ≫ (DMod line).ι)
            (nerveMap (IsFibrantComplex (ModuleCat.{u} W)).ι ≫ F ≫ (DMod line).ι) ∧
          ∀ (o : Spec A₀ ⟶ line) (L : (DMod (Spec A₀) : SSet.{u + 1}) ⟶ DMod line),
            IsMapOfAlgebraEdge ((algebraEdge ε).map (toAnimated k)) o →
            IsLeftAdjoint L (underlyingPullback (deRhamMap o)) →
            ∀ v : (DMod (Spec A₀) : SSet.{u + 1}) _⦋0⦌,
              (∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
                ⟨_, qcohProj (deRham (Spec A₀)), h⟩ v) →
              ∃ e : SSet.Edge (L.app _ v) (F.app _ (ComposableArrows.mk₀
                  ((HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj
                    (WeylAlgebra.principalParts k)))),
                SSet.IsInvertibleEdge _ e.edge := by
  obtain ⟨hsym, -, hline⟩ := deRham_line_equiv_weylModules_proved k
  obtain ⟨ε, hε⟩ := exists_originEvaluation k
  obtain ⟨⟨q₀, hq₀⟩, -⟩ := hsym (Spec ((toAnimated k).app _
    (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)))
  obtain ⟨⟨q, hq⟩, -⟩ := hsym (Spec ((toAnimated k).app _
    (algebraVertex (polynomialDGAlgebra k 1))))
  obtain ⟨-, Λ, F, E, -, -, -, hΛ, hΛl, hΛq, -, hF, hFΛ, hE, hEF, -⟩ := hline q₀ q hq₀ hq
  have hclosed := exists_isLeftAdjoint_closedImmersion (k := k)
  obtain ⟨hoL, hv⟩ := exists_origin_leftAdjoint hclosed
    ((algebraEdge (R := polynomialDGAlgebra k 1)
      (S := ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩) ε).map (toAnimated k))
  refine ⟨hclosed, ε, hε, hoL, hv _, q, hq, Λ, F, E, hΛ, hΛl, hΛq, hF, hFΛ, hE, hEF,
    fun o L ho hL v hv' => ?_⟩
  obtain ⟨hkilled, hfibre⟩ := deltaObject_killed_and_fibre hΛq hF hFΛ hε hq ho hclosed
  exact exists_isInvertibleEdge_origin hclosed o hkilled hfibre hL hv'

end DerivedGeometry
