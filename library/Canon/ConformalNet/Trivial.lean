/-
The trivial net.
-/
import Canon.ConformalNet.Net

/-!
# The trivial net

The trivial net has the complex numbers as the algebra of every interval and the identity as the
map of every embedding. It is the unit for the tensor product of nets.

## Main definitions

* `ConformalNet.Net.trivial`: the trivial net.
-/

open Filter VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The algebra `ℂ` of all operators on the Hilbert space `ℂ`. -/
def scalarAlgebra : VonNeumannAlgCat.{0} where
  space := ℂ
  alg :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := by
        refine Set.Subset.antisymm (fun x _ => Set.mem_univ x) ?_
        exact fun x hx => Set.mem_centralizer_iff.2 fun y hy => (hy x hx).symm }

/-- Operators on `ℂ` commute. -/
theorem scalarAlgebra_mul_comm (x y : scalarAlgebra.Elements) : x * y = y * x := by
  refine Subtype.ext (ContinuousLinearMap.ext_ring (R₁ := ℂ) (M₁ := ℂ) ?_)
  let f : ℂ →L[ℂ] ℂ := x.1
  let g : ℂ →L[ℂ] ℂ := y.1
  show f (g 1) = g (f 1)
  have h : ∀ (k : ℂ →L[ℂ] ℂ) (z : ℂ), k z = z * k 1 := fun k z => by
    simpa using k.map_smul z 1
  rw [h f (g 1), h g (f 1), mul_comm]

namespace Net

/-- The trivial net `ℂ`.

See more: bdh-conformal-nets-v p.36
See more: bdh-conformal-nets-iv p.7 -/
def trivial : Net where
  alg _ := scalarAlgebra
  map _ := LinearMap.id
  map_one _ := rfl
  map_star _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_mul_rev _ _ x y := scalarAlgebra_mul_comm x y
  map_normal _ := ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end Net

end ConformalNet
