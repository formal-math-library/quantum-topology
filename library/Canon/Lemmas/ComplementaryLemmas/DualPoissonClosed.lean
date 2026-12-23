import Canon.Algebra.Lie.Bialgebra.TangentPair
import Canon.Lemmas.ComplementaryLemmas.FactorizableTensor
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# The Lie algebra of a closed subgroup of `G × G`

The tangent vectors at the unit of a closed subgroup of `G × G` are closed under the bracket.  So
the classical Yang–Baxter equation follows from the other conditions on a dual Poisson–Lie group.

## Main results

* `ComplementaryLemmas.DualPoissonClosed.tangentPair_lie_eq_zero`: the bracket of two tangent vectors of a
  closed subgroup is tangent to it.
* `ComplementaryLemmas.DualPoissonClosed.isClassicalYangBaxter`: the classical Yang–Baxter equation.
-/

noncomputable section

universe u

namespace ComplementaryLemmas.DualPoissonClosed

open TensorProduct HopfAlgebra WithConv

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- The functional `f ⊗ g` on the functions on `G × G`. -/
def tensorForm (f g : WithConv (FunctionAlgebra R G →ₗ[R] R)) :
    WithConv (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G →ₗ[R] R) :=
  toConv (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv)

theorem tensorForm_mul (f g f' g' : WithConv (FunctionAlgebra R G →ₗ[R] R)) :
    tensorForm f g * tensorForm f' g' = tensorForm (f * f') (g * g') := by
  have h := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' R (S := R))
    (toConv (TensorProduct.map f.ofConv g.ofConv)) (toConv (TensorProduct.map f'.ofConv g'.ofConv))
  rw [TensorProduct.map_convMul_map] at h
  exact congrArg toConv h.symm

/-- The tangent vector `(X, Y)` of `G × G` is the functional `X ⊗ 1 + 1 ⊗ Y`. -/
theorem toConv_tangentPair (X Y : TangentLieAlgebra R G) : toConv (tangentPair G X Y) =
    tensorForm (toConv (TangentLieAlgebra.toDual R G X)) 1 +
      tensorForm 1 (toConv (TangentLieAlgebra.toDual R G Y)) := by
  refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
  simp [tangentPair, tensorForm, LinearMap.convOne_def]

/-- The bracket of tangent vectors of `G × G` is their commutator under convolution. -/
theorem toConv_tangentPair_lie (X Y X' Y' : TangentLieAlgebra R G) :
    toConv (tangentPair G ⁅X, X'⁆ ⁅Y, Y'⁆) =
      toConv (tangentPair G X Y) * toConv (tangentPair G X' Y') -
        toConv (tangentPair G X' Y') * toConv (tangentPair G X Y) := by
  have h0 : ∀ X Y : TangentLieAlgebra R G, toConv (TangentLieAlgebra.toDual R G ⁅X, Y⁆) =
      toConv (TangentLieAlgebra.toDual R G X) * toConv (TangentLieAlgebra.toDual R G Y) -
        toConv (TangentLieAlgebra.toDual R G Y) * toConv (TangentLieAlgebra.toDual R G X) :=
    fun _ _ => rfl
  have h1 : ∀ f g h : WithConv (FunctionAlgebra R G →ₗ[R] R),
      tensorForm (f - g) h = tensorForm f h - tensorForm g h := fun f g h =>
    congrArg toConv (TensorProduct.ext' fun a b => by simp [tensorForm, sub_mul])
  have h2 : ∀ f g h : WithConv (FunctionAlgebra R G →ₗ[R] R),
      tensorForm f (g - h) = tensorForm f g - tensorForm f h := fun f g h =>
    congrArg toConv (TensorProduct.ext' fun a b => by simp [tensorForm, mul_sub])
  simp only [toConv_tangentPair, mul_add, add_mul, tensorForm_mul, one_mul, mul_one, h0, h1, h2]
  abel

/-- The tangent vectors at the unit of a closed subgroup of `G × G` form a Lie algebra. -/
theorem tangentPair_lie_eq_zero {I : Ideal (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)}
    (hI : I.IsHopfIdeal R) {X Y X' Y' : TangentLieAlgebra R G}
    (h : ∀ f ∈ I, tangentPair G X Y f = 0) (h' : ∀ f ∈ I, tangentPair G X' Y' f = 0) :
    ∀ f ∈ I, tangentPair G ⁅X, X'⁆ ⁅Y, Y'⁆ f = 0 := fun f hf => by
  have key : ∀ {φ ψ : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G →ₗ[R] R},
      I.restrictScalars R ≤ LinearMap.ker φ → I.restrictScalars R ≤ LinearMap.ker ψ →
        (toConv φ * toConv ψ) f = 0 := fun {φ ψ} hφ hψ => by
    have hc := Submodule.IsCoideal.map_mkQ_comul_eq_zero (R := R) (I := I.restrictScalars R) hf
    have e : TensorProduct.map φ ψ = TensorProduct.map ((I.restrictScalars R).liftQ φ hφ)
        ((I.restrictScalars R).liftQ ψ hψ) ∘ₗ
          TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ := by
      rw [← TensorProduct.map_comp, Submodule.liftQ_mkQ, Submodule.liftQ_mkQ]
    rw [LinearMap.convMul_apply]
    change LinearMap.mul' R R (TensorProduct.map φ ψ (Coalgebra.comul f)) = 0
    rw [e, LinearMap.comp_apply, hc, map_zero, map_zero]
  refine (congrArg (fun F => F.ofConv f) (toConv_tangentPair_lie X Y X' Y')).trans ?_
  change (toConv (tangentPair G X Y) * toConv (tangentPair G X' Y')) f -
    (toConv (tangentPair G X' Y') * toConv (tangentPair G X Y)) f = 0
  rw [key h h', key h' h, sub_zero]

/-- The classical Yang–Baxter equation follows from the other conditions on a dual Poisson–Lie
group. -/
theorem isClassicalYangBaxter {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (hc : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r))
    {I : Ideal (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)} (hI : I.IsHopfIdeal R)
    (h : ∀ X Y : TangentLieAlgebra R G, (∀ f ∈ I, tangentPair G X Y f = 0) ↔
      ∃ ξ : Module.Dual R (TangentLieAlgebra R G),
        X = TensorProduct.lid R _ (ξ.rTensor _ r) ∧ Y = -TensorProduct.rid R _ (ξ.lTensor _ r)) :
    LieAlgebra.IsClassicalYangBaxter R r :=
  isClassicalYangBaxter_of_lie hc fun ξ η =>
    (h _ _).mp (tangentPair_lie_eq_zero hI ((h _ _).mpr ⟨ξ, rfl, rfl⟩) ((h _ _).mpr ⟨η, rfl, rfl⟩))

end ComplementaryLemmas.DualPoissonClosed
