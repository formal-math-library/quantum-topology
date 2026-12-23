import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.HomotopyAlgebra

/-!
# Components of discrete animated algebras

The components of the discrete animated algebra of an algebra `C` are as many as the elements of
`C`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- `π₀` of the discrete animated algebra of `C` is in bijection with `C`. -/
theorem nonempty_piZero_ofAlgebraFunctor_equiv (C : CommAlgCat.{u} k) :
    Nonempty (((animatedAlgebras.piZeroChain ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm C : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌))).obj (0 : Fin 1) :
        Type u) ≃ C) := by
  let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm C
  let σ := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) x
  let iR : Fin 1 × (PolynomialAlgebraCat k)ᵒᵖ := ((0 : Fin 1), op ⟨1⟩)
  have h : uncurry (SSet.yonedaEquiv.symm σ.1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ algebraPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (algebraPointsMap k)).app _ x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  have hk : kanObj (simplexValues σ) iR =
      discreteKanComplex.obj ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] C) := by
    rw [simplexValues, h]
    rfl
  let e : componentsFunctor.obj (kanObj (simplexValues σ) iR) ≃
      ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] C) :=
    (Equiv.cast (congrArg componentsFunctor.obj hk)).trans
      (componentsConstantIso.app _).toEquiv
  exact ⟨e.trans
    { toFun := fun φ => φ (MvPolynomial.X 0)
      invFun := fun c => MvPolynomial.aeval fun _ => c
      left_inv := fun φ => MvPolynomial.algHom_ext fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact MvPolynomial.aeval_X _ _
      right_inv := fun c => MvPolynomial.aeval_X _ _ }⟩

end DerivedGeometry

end
