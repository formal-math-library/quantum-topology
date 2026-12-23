/-
The value of a field theory with values in Hamiltonian varieties on the cylinder.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.StatementNotions.CotangentPoints

/-!
# The cylinder goes to the cotangent bundle

The cylinder over the circle is the identity of the circle.  The identity of `G` in the category of
Moore and Tachikawa is `T*G = G × 𝔤*`, on which `(a, b)` acts by
`(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)` with the moment maps `(g, ν) ↦ Ad*_g ν` and `(g, ν) ↦ -ν`.
Every field theory sends the first identity to the second, with duality or without.

## Main results

* `HamiltonianAlgebra.IsReducedFieldTheory.isCotangentAlong_cylinder`,
  `HamiltonianAlgebra.IsFieldTheory.isCotangentAlong_cylinder`: the cylinder goes to `T*G`.
* `HamiltonianAlgebra.IsCotangentAlong.exists_equiv_points`: the points, the action and the moment
  maps of `T*G`.
-/

noncomputable section

open CategoryTheory BordismB ComplexAlgebraicGroup HopfAlgebra WithConv
open FurtherTheory.GinzburgKazhdan

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

/-- The points of the cotangent bundle are the pairs `(g, ν)` of a point of the group and a linear
form on the Lie algebra.  The two copies of the group act by
`(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)`, and the moment maps are `(g, ν) ↦ Ad*_g ν` and
`(g, ν) ↦ -ν`. -/
theorem IsCotangentAlong.exists_equiv_points {α : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
    {u : Unit ⊕ Unit ≃ α} (hX : X.IsCotangentAlong u) :
    ∃ p : PointGroup G × Module.Dual ℂ G.LieAlg ≃ (X.carrier →ₐ[ℂ] ℂ),
      (∀ (a b g : PointGroup G) ν x, p (a * g * b⁻¹, ν ∘ₗ PointDerivation.adjoint b⁻¹.ofConv) x =
        p (g, ν) ((X.action (u (.inl ()))).act a⁻¹.ofConv
          ((X.action (u (.inr ()))).act b⁻¹.ofConv x))) ∧
      (∀ (g : PointGroup G) ν ξ, p (g, ν) ((X.action (u (.inl ()))).comoment ξ) =
        ν (PointDerivation.adjoint g⁻¹.ofConv ξ)) ∧
      ∀ g ν ξ, p (g, ν) ((X.action (u (.inr ()))).comoment ξ) = -ν ξ := by
  obtain ⟨e, he⟩ := hX
  let p (y : PointGroup G × Module.Dual ℂ G.LieAlg) : X.carrier →ₐ[ℂ] ℂ :=
    (cotangentEval y.1.ofConv y.2).comp e.symm.toAlgHom
  have hp : ∀ y x, p y (e x) = cotangentEval y.1.ofConv y.2 x := fun y x ↦
    congrArg (cotangentEval y.1.ofConv y.2) (e.symm_apply_apply x)
  have hinj : Function.Injective p := fun y z h ↦ by
    have h := fun x ↦ (hp y x).symm.trans ((DFunLike.congr_fun h (e x)).trans (hp z x))
    refine Prod.ext (ofConv_injective (AlgHom.ext fun f ↦ ?_)) (LinearMap.ext fun η ↦ ?_)
    · simpa using h (baseFunction f)
    · simpa using h (fibreFunction η)
  have hsurj : Function.Surjective p := fun χ ↦ by
    let ε : G.CotangentFunctions →ₐ[ℂ] ℂ := χ.comp e.toAlgHom
    refine ⟨(toConv (ε.comp Algebra.TensorProduct.includeLeft),
      ε.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1 ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg), ?_⟩
    have h : cotangentEval (ε.comp Algebra.TensorProduct.includeLeft)
        (ε.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1 ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg) = ε :=
      cotangentFunctions_algHom_ext (fun f ↦ by rw [cotangentEval_baseFunction]; rfl) fun η ↦ by
        rw [cotangentEval_fibreFunction]; rfl
    refine AlgHom.ext fun x ↦ (DFunLike.congr_fun h (e.symm x)).trans ?_
    exact congrArg χ (e.apply_symm_apply x)
  refine ⟨.ofBijective p ⟨hinj, hsurj⟩, fun a b g ν x ↦ ?_, fun g ν ξ ↦ ?_, fun g ν ξ ↦ ?_⟩
  · refine Eq.symm ((StatementNotions.cotangentEval_act_left he a⁻¹.ofConv g.ofConv ν _).trans ?_)
    refine (StatementNotions.cotangentEval_act_right he b⁻¹.ofConv _ ν x).trans ?_
    rw [toConv_ofConv, toConv_ofConv, toConv_ofConv, toConv_ofConv, inv_inv]
    rfl
  · exact StatementNotions.cotangentEval_comoment_left he g.ofConv ν ξ
  · exact StatementNotions.cotangentEval_comoment_right he g.ofConv ν ξ

variable {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  {dual : Prop}

/-- A field theory whose gluing is composition through the reduced zero locus sends the cylinder to
the cotangent bundle of `G`, the first circle acting from the left and the second from the right. -/
theorem IsReducedFieldTheory.isCotangentAlong_cylinder (hZ : IsReducedFieldTheory Z dual) :
    (Z (𝟙 circle)).IsCotangentAlong cylinderEnds :=
  isCotangentValue_iff.1 hZ.1.1

/-- A field theory whose gluing is composition through the scheme-theoretic zero fibre sends the
cylinder to the cotangent bundle of `G`. -/
theorem IsFieldTheory.isCotangentAlong_cylinder (hZ : IsFieldTheory Z dual) :
    (Z (𝟙 circle)).IsCotangentAlong cylinderEnds :=
  isCotangentValue_iff.1 hZ.1.1

end HamiltonianAlgebra
