import Canon.DerivedGeometry.CotangentComplex.Proofs.CoCartesianLifts
import Canon.DerivedGeometry.CotangentComplex.Proofs.FreeAlgebra
import Canon.DerivedGeometry.CotangentComplex.Proofs.UniversalTriangles
import Canon.DerivedGeometry.CotangentComplex.Statements
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Kaehler
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Existence
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Transitivity

/-!
# The cotangent complex of an animated algebra, proved

The statement of `Canon.DerivedGeometry.CotangentComplex.Statements`.

## Main results

* `DerivedGeometry.cotangentComplex_animatedAlgebras_proved`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

namespace DerivedGeometry

open Cotangent

/-- Maps out of a cotangent complex exist over a square with given ends. -/
theorem exists_isMapOver_of_eq {k : Type u} [CommRing k]
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    {s : (animatedAlgebraMaps k) _⦋1⦌} {f f' : (animatedAlgebraMaps k) _⦋0⦌}
    (hf : (animatedAlgebraMaps k).δ 1 s = f) (hf' : (animatedAlgebraMaps k).δ 0 s = f')
    (d : (derivationsOf f) _⦋0⦌) (d' : (derivationsOf f') _⦋0⦌) (hd : IsCotangentComplex f d) :
    ∃ e, derivations.IsMapOver s d d' e := by
  subst hf hf'
  exact exists_isMapOver hu s d d' hd

/-- The second square of a triangle begins where the first ends. -/
theorem δ_secondSquare {k : Type u} [CommRing k] (σ : (animatedAlgebras k) _⦋2⦌) :
    (animatedAlgebraMaps k).δ 1 (secondSquare σ) = (animatedAlgebraMaps k).δ 0 (firstSquare σ) := by
  rw [firstSquare, secondSquare, δ_one_yonedaEquiv, δ_zero_yonedaEquiv]
  apply (homVertexEquiv _ _).symm.injective
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ SSet.yonedaEquiv.symm σ) (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun t => SSet.stdSimplex.ext _ _ fun l => ?_))
  have key : ∀ x : Fin 2,
      (![![0, 1], ![2, 2]] x 0 : Fin 3) = ![![0, 0], ![1, 2]] x 1 := by decide
  exact key _

/-- The cotangent complex of an animated algebra exists, is transitive and commutes with base
change, is free for polynomial algebras and has the Kähler differentials as components.

Route: the published proof takes the absolute cotangent complex from a left adjoint of the tangent
bundle and `L_{B/A}` as the relative cofibre of `L_A ⟶ L_B`; departure: here it is an initial pair
under the triangle `A ⟶ B ⟶ B` for the square-zero triangle
(`exists_isStronglyInitial_underObjects_squareZeroTriangle`,
`Cotangent.exists_isCotangentComplex_of_initial`).  For the cofibre sequence of a triangle the
published proof pastes the pushout squares of these cofibres; departure: here the triangles of the
three maps and the zero module form a pushout, carried to pairs by
`Cotangent.isInitialExtension_fst` (`Cotangent.isCofibreSequenceAlong_of_isMapOver`).  For base
change the published proof uses that the adjoint carries a pushout of algebras to a relative
pushout; here pairs are carried over the pushout in the same way as before, with Lurie's criterion
for coCartesian edges (`Cotangent.isCoCartesianEdge_of_isPushout`,
`InfinityCat.isCoCartesianEdge_of_isPushoutSquare`).  The polynomial case is
`FreeAlgebra.exists_isCotangentComplex_polynomial`; the components are those of
`Cotangent.exists_inducesOnComponents_kaehler`. -/
theorem cotangentComplex_animatedAlgebras_proved (k : Type u) [Field k] [CharZero k] :
    (∀ f : (animatedAlgebraMaps k) _⦋0⦌,
      ∃ d, IsCotangentComplex (k := k) f d) ∧
    (∀ σ : (animatedAlgebras k) _⦋2⦌,
      ∀ (dF : (derivationsOf ((animatedAlgebraMaps k).δ 1 (firstSquare σ))) _⦋0⦌)
        (dH : (derivationsOf ((animatedAlgebraMaps k).δ 0 (firstSquare σ))) _⦋0⦌)
        (dG : (derivationsOf ((animatedAlgebraMaps k).δ 0 (secondSquare σ))) _⦋0⦌),
        IsCotangentComplex _ dF → IsCotangentComplex _ dH → IsCotangentComplex _ dG →
        (∃ e₁ e₂, derivations.IsMapOver (firstSquare σ) dF dH e₁ ∧
          derivations.IsMapOver (secondSquare σ) dH dG e₂) ∧
        ∀ e₁ e₂, derivations.IsMapOver (firstSquare σ) dF dH e₁ →
          derivations.IsMapOver (secondSquare σ) dH dG e₂ →
          animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).δ 0 σ)
            ((derivations.toPair k).app _ e₁) ((derivations.toPair k).app _ e₂)) ∧
    (∀ q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k, animatedAlgebras.IsPushout q →
      let s := yonedaEquiv (curry q)
      ∀ (d : (derivationsOf ((animatedAlgebraMaps k).δ 1 s)) _⦋0⦌)
        (d' : (derivationsOf ((animatedAlgebraMaps k).δ 0 s)) _⦋0⦌),
        IsCotangentComplex _ d → IsCotangentComplex _ d' →
        (∃ e, derivations.IsMapOver s d d' e) ∧
        ∀ e, derivations.IsMapOver s d d' e →
          IsCoCartesianEdge (animatedModules.toAlgebra k) ((derivations.toPair k).app _ e)) ∧
    (∀ n : ℕ, ∃ f : (animatedAlgebraMaps k) _⦋0⦌,
      (homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0) =
        animatedAlgebras.ofAlgebra k ∧
      ∃ d, IsCotangentComplex (k := k) f d ∧
        derivationsOf.pair d =
          animatedModules.ofModule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) ∧
        ∃ a l, derivationsOf.InducesOnComponents (A₀ := k) (B₀ := MvPolynomial (Fin n) k)
          (M₀ := Fin n → MvPolynomial (Fin n) k) d a l fun p j => MvPolynomial.pderiv j p) ∧
    ∀ (f : (animatedAlgebraMaps k) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌), IsCotangentComplex f d →
      ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra k A₀)
        (_ : Algebra k B₀) (_ : Algebra A₀ B₀) (_ : IsScalarTower k A₀ B₀),
        ∃ a l, derivationsOf.InducesOnComponents (A₀ := A₀) (B₀ := B₀)
          (M₀ := KaehlerDifferential A₀ B₀) d a l
          (KaehlerDifferential.D A₀ B₀) := by
  have hu := exists_isStronglyInitial_underObjects_squareZeroTriangle (k := k)
  refine ⟨fun f => ?_, fun σ dF dH dG hF hH hG => ⟨?_, fun e₁ e₂ h₁ h₂ =>
    isCofibreSequenceAlong_of_isMapOver hu exists_isCoCartesianEdge_toAlgebra σ dF dH dG hF hH hG
      h₁ h₂⟩,
    fun q hq d d' hd hd' => ⟨exists_isMapOver hu _ d d' hd, fun e he =>
      isCoCartesianEdge_of_isPushout hu hq d d' hd hd' e he⟩,
    fun n => by
      obtain ⟨f, hf, h⟩ := FreeAlgebra.exists_isCotangentComplex_polynomial k n hu
      exact ⟨f, (evalAt_app_eq_homOfVertex_app f _).symm.trans hf, h⟩,
    fun f d hd => exists_inducesOnComponents_kaehler f d hu hd⟩
  · obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (topTriangle f))
    exact exists_isCotangentComplex_of_initial x hx
  · obtain ⟨e₁, h₁⟩ := exists_isMapOver hu (firstSquare σ) dF dH hF
    obtain ⟨e₂, h₂⟩ := exists_isMapOver_of_eq hu (δ_secondSquare σ) rfl dH dG hH
    exact ⟨e₁, e₂, h₁, h₂⟩

end DerivedGeometry
