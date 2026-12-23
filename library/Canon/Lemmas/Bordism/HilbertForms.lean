/-
The standard forms of the colouring theories are multiplicative; their multiples by a parity.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.ColouringPositive
import Canon.Lemmas.Bordism.ParityFunctor

/-!
# Forms on the colouring theories

The standard forms of the colouring theories are multiplicative for disjoint unions.  Multiplied by
a real number depending only on the parity of the number of points, which is one at even parity,
they still make the theory of points unitary, since the ends of a bordism have equal parities.

## Main results

* `BordismB.Colouring.form_map_μ`: the forms are multiplicative.
* `BordismB.Colouring.isUnitary_parityForm`: the multiples by a non-zero real weight of the
  parity, one at even parity, are unitary.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace BordismB.Colouring

open ClosedOrientedManifold

variable {m : ℕ} (κ : Type) [Finite κ]

/-- The standard form of a disjoint union is the product of those of the parts. -/
theorem form_map_μ (S T : ClosedOrientedManifold m) (x x' : (colouringTQFT ℂ κ m).obj S)
    (y y' : (colouringTQFT ℂ κ m).obj T) :
    form ℂ κ m (S ⊗ T) ((μ (colouringTQFT ℂ κ m).toFunctor S T).hom (x ⊗ₜ[ℂ] y))
        ((μ (colouringTQFT ℂ κ m).toFunctor S T).hom (x' ⊗ₜ[ℂ] y')) =
      form ℂ κ m S x x' * form ℂ κ m T y y' := by
  classical
  let _ : Fintype (LocallyConstant S.carrier κ) := Fintype.ofFinite _
  let _ : Fintype (LocallyConstant T.carrier κ) := Fintype.ofFinite _
  let _ : Fintype (LocallyConstant (S.sum T).carrier κ) := Fintype.ofFinite _
  let f : LocallyConstant S.carrier κ → ℂ := x
  let f' : LocallyConstant S.carrier κ → ℂ := x'
  let g : LocallyConstant T.carrier κ → ℂ := y
  let g' : LocallyConstant T.carrier κ → ℂ := y'
  change LinearMap.starForm ℂ (LocallyConstant (S.sum T).carrier κ)
      (tensorMap ℂ κ S T (f ⊗ₜ[ℂ] g)) (tensorMap ℂ κ S T (f' ⊗ₜ[ℂ] g')) =
    LinearMap.starForm ℂ _ f f' * LinearMap.starForm ℂ _ g g'
  rw [LinearMap.starForm_apply, LinearMap.starForm_apply, LinearMap.starForm_apply,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv (sumEquiv κ S T) _ _ fun c => ?_
  rw [tensorMap_tmul, tensorMap_tmul, star_mul']
  ring

/-- The standard form of a closed 0-manifold times a real weight of its parity. -/
def parityForm (w : ZMod 2 → ℝ) (S : ClosedOrientedManifold 0) :
    (colouringTQFT ℂ κ 0).obj S →ₗ⋆[ℂ] (colouringTQFT ℂ κ 0).obj S →ₗ[ℂ] ℂ :=
  weightedForm ℂ κ (fun S => (w (pointParity S) : ℂ)) S

theorem parityForm_apply (w : ZMod 2 → ℝ) (S : ClosedOrientedManifold 0)
    (x y : (colouringTQFT ℂ κ 0).obj S) :
    parityForm κ w S x y = (w (pointParity S) : ℂ) * form ℂ κ 0 S x y :=
  rfl

/-- The weight of the sign of the parity. -/
def signWeight (p : ZMod 2) : ℝ := if p = 0 then 1 else -1

/-- The weight two at odd parity. -/
def doubleWeight (p : ZMod 2) : ℝ := if p = 0 then 1 else 2

/-- With a weight without zero, and one at even parity, these forms are unitary. -/
theorem isUnitary_parityForm (w : ZMod 2 → ℝ) (hw : ∀ p, w p ≠ 0) (h0 : w 0 = 1) :
    TQFT.IsUnitary (colouringTQFT ℂ κ 0) (parityForm κ w) where
  symm _ x y := weightedForm_symm (Complex.conj_ofReal _) x y
  bijective _ := weightedForm_bijective (Complex.ofReal_ne_zero.2 (hw _)).isUnit
  map_ofDiffeo f hf x y := weightedForm_map_ofDiffeo
    (by rw [← pointParity_eq_of_hom (Hom.ofDiffeo f hf)]) f hf x y
  map_reverse_vector W y := weightedForm_map_reverse_vector
    (by rw [← pointParity_eq_of_hom W, pointParity_tensorUnit, h0, Complex.ofReal_one]) W y
  map_reverse W x y := weightedForm_map_reverse (by rw [pointParity_eq_of_hom W]) W x y

end BordismB.Colouring
