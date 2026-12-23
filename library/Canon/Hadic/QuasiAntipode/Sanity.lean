/-
Tests of antipodes of quasi-bialgebras of formal series.
-/
import Canon.Hadic.QuasiAntipode
import Canon.Lemmas.Hadic.MulLegs
import Canon.Lemmas.Hadic.MulLegsBridge
import Canon.Lemmas.Hadic.QuasiAntipodeConst
import Canon.Lemmas.Hadic.QuasiAntipodeExample
import Canon.Lemmas.Hadic.QuasiAntipodeGauge
import Canon.Lemmas.Hadic.QuasiAntipodePolynomial
import Canon.Lemmas.Hadic.QuasiAntipodePlain
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for `Canon.Hadic.QuasiAntipode`

The map `Hadic.FormalSeries.mulLegs k f` is the only `k⟦X⟧`-linear map with the values
`f₁(a₁) ⋯ fₙ(aₙ)` on the constant series `a₁ ⊗ ⋯ ⊗ aₙ`; on the completed tensor square of
`U[[h]]` it is the map `Hadic.mulMap`.  The structures of the examples (constant series and
coefficientwise maps, group algebras, functions on a finite group, polynomials in a primitive
variable) are defined in the first section.  For `Hadic.FormalSeries.IsQuasiAntipode`:

* the Hopf case: for a bialgebra structure on `U[[h]]` and the associator `1`, the triple
  `(S, 1, 1)` is an antipode exactly when `S` is an antipode of the topological Hopf algebra,
  and the antipodes `(S, α, β)` are those with `α` invertible, `β = α⁻¹` and `α⁻¹ S(·) α` an
  antipode of the Hopf algebra;
* gauge transformations: with `(S, α, β)` also `(u S(·) u⁻¹, u α, β u⁻¹)` is an antipode, for
  every invertible `u`;
* group algebras: `k[G]` with `x ↦ c x⁻¹ c⁻¹`, `α = c`, `β = c⁻¹` for an element `c` of `G`, and
  the identities of an antipode on elements of `G`, where the order of the factors, the place of
  the antipode and the inverse of the associator can be seen;
* constant structures: for a coproduct, a counit and an associator without `h`, the coefficientwise
  map of `S₀` with constant series `α₀`, `β₀` is an antipode exactly when `(S₀, α₀, β₀)` satisfies
  the identities of an antipode in `U` itself, with the tensor powers of `U`;
* quasi-bialgebras over `k`: for a quasi-bialgebra `Q` on `U` in the sense of
  `Hopf.QuasiBialgebra`, with the tensor square `U ⊗ U`, the coefficientwise map of `S₀` with
  constant series `α₀`, `β₀` is an antipode exactly when `(S₀, α₀, β₀)` is an antipode of `Q`
  (`Hopf.QuasiBialgebra.IsAntipode`) with `S₀` bijective, and such an antipode exists exactly
  when `Q` is a quasi-Hopf algebra;
* the functions on a finite group `G` with the associator `∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` of a
  normalised 3-cocycle `ω`: the map `f ↦ (x ↦ f x⁻¹)` with `α = ∑ ω(g, g⁻¹, g)⁻¹ δ_g`, `β = 1` is
  an antipode, and all antipodes `(S, α₀, β₀)` with this map are found; with
  `α = ∑ ω(g, g⁻¹, g) δ_g` it is an antipode exactly when `ω(g, g⁻¹, g)² = 1` for all `g`; for
  the group with two elements the associator `1 - 2 δ₋₁ ⊗ δ₋₁ ⊗ δ₋₁` is not `1`, the functions
  `(g ↦ g, 1)` and `(1, g ↦ g)` give antipodes and `(1, 1)` does not; for the cyclic group of
  order three and a cube root of unity `ζ ≠ 1` there is a cocycle with `ω(g, g⁻¹, g) = ζ`, so
  that `∑ ω(g, g⁻¹, g)⁻¹ δ_g` gives an antipode and `∑ ω(g, g⁻¹, g) δ_g` does not;
* an associator depending on `h`: on `k[x][[h]]` with `x` primitive and the associator
  `exp(c h x ⊗ x ⊗ x) = ∑ (c x ⊗ x ⊗ x)ⁿ hⁿ / n!`, the antipodes `(S, α, β)` with `S x = -x`
  are those with `β α = exp(c h x³)`, and `(S, 1, 1)` is one only for `c = 0`;
* what fails: the identity of a noncommutative algebra is never an antipode, a map that
  satisfies all the identities without being bijective is not an antipode, and neither `α` nor
  `β` is zero;
* the inverse of the associator: for an antipode the associator is invertible, and the identity
  `∑ S(X') α Y' β S(Z') = 1` holds for every series `∑ X' ⊗ Y' ⊗ Z'` inverse to it.
-/

namespace Hadic.FormalSeries.QuasiAntipodeSanity

open PowerSeries
open scoped TensorProduct

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-! ### Fixtures

The structures used in the tests, written out here; the lemma files hold the same definitions
for the proofs. -/

/-- The constant series, as a ring homomorphism `S → S[[h]]`. -/
noncomputable def const {S : Type*} [Ring S] : S →+* FormalSeries S :=
  (toPowerSeries (S := S)).symm.toRingHom.comp (PowerSeries.C (R := S))

/-- The `k⟦X⟧`-linear map `U[[h]] → T[[h]]` that applies a `k`-linear map `φ : U → T` to every
coefficient. -/
noncomputable def mapLinear {T : Type*} [Ring T] [Algebra k T] (φ : U →ₗ[k] T) :
    FormalSeries U →ₗ[k⟦X⟧] FormalSeries T where
  toFun x := toPowerSeries.symm (PowerSeries.mk fun n => φ (coeff n (toPowerSeries x)))
  map_add' := (FormalSeries.mapLinear φ).map_add'
  map_smul' := (FormalSeries.mapLinear φ).map_smul'

/-- The `k`-linear map `U^{⊗ n} → U` that sends `a₁ ⊗ ⋯ ⊗ aₙ` to the product
`φ₁(a₁) ⋯ φₙ(aₙ)`, in this order, of the values of `k`-linear maps `φᵢ` of `U`. -/
noncomputable def mulLegsPlain (k : Type*) [CommRing k] {U : Type*} [Ring U] [Algebra k U]
    {n : ℕ} (φ : Fin n → U →ₗ[k] U) : (⨂[k] (_ : Fin n), U) →ₗ[k] U :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n U).compLinearMap φ)

/-- The algebra map from the tensor square `U ⊗ U` to the tensor power `U^{⊗ 2}` indexed by
`Fin 2`: the tensor `a ⊗ b` goes to `a ⊗ b`, the product of `a` in the first place and `b` in
the second. -/
noncomputable def pairToPower (k : Type*) [CommRing k] (U : Type*) [Ring U] [Algebra k U] :
    U ⊗[k] U →ₐ[k] ⨂[k] (_ : Fin 2), U :=
  Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1)
    fun a b => single_commute_single (by decide) a b

/-- The algebra map from `(U ⊗ U) ⊗ U` to the tensor power `U^{⊗ 3}` indexed by `Fin 3`: the
tensor `(a ⊗ b) ⊗ c` goes to `a ⊗ b ⊗ c`, the product of `a`, `b` and `c` in the three
places. -/
noncomputable def tripleToPower (k : Type*) [CommRing k] (U : Type*) [Ring U] [Algebra k U] :
    (U ⊗[k] U) ⊗[k] U →ₐ[k] ⨂[k] (_ : Fin 3), U :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1)
      fun a b => single_commute_single (by decide) a b)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2)
    (lift_single_commute_single k U)

/-- The trivial coproduct `x ↦ e(x) 1 ⊗ 1` of an algebra `U` with an augmentation `e : U → k`:
an algebra map to the tensor square. -/
noncomputable def trivComul (e : U →ₐ[k] k) : U →ₐ[k] ⨂[k] (_ : Fin 2), U :=
  (Algebra.ofId k (⨂[k] (_ : Fin 2), U)).comp e

/-- The `k`-linear map `x ↦ e(x) 1` of an algebra `U` with an augmentation `e : U → k`. -/
noncomputable def scalarPart (e : U →ₐ[k] k) : U →ₗ[k] U :=
  Algebra.linearMap k U ∘ₗ e.toLinearMap

section GroupAlgebra

variable (k) (G : Type*) [Group G]

/-- The coproduct of the group algebra `k[G]`: the algebra map to the tensor square with
`x ↦ x ⊗ x` for the elements `x` of `G`. -/
noncomputable def groupComul : MonoidAlgebra k G →ₐ[k] ⨂[k] (_ : Fin 2), MonoidAlgebra k G :=
  MonoidAlgebra.lift k _ G
    ((PiTensorProduct.tprodMonoidHom (R := k) (A := fun _ : Fin 2 => MonoidAlgebra k G)).comp
      (MonoidHom.pi fun _ => MonoidAlgebra.of k G))

/-- The counit of the group algebra `k[G]`: the algebra map to `k` with `x ↦ 1` for the
elements `x` of `G`. -/
noncomputable def groupCounit : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G 1

variable {G}

/-- The conjugate by an element `c` of `G` of the antipode of the group algebra `k[G]`: the
`k`-linear map with `x ↦ c x⁻¹ c⁻¹` for the elements `x` of `G`.  For `c = 1` it is the
antipode `x ↦ x⁻¹`. -/
noncomputable def groupAntipode (c : G) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (MonoidAlgebra.lift k (MonoidAlgebra k G)ᵐᵒᵖ G
      { toFun := fun x => MulOpposite.op (MonoidAlgebra.of k G (c * x⁻¹ * c⁻¹))
        map_one' := by rw [inv_one, mul_one, mul_inv_cancel, map_one, MulOpposite.op_one]
        map_mul' := fun x y => by
          rw [← MulOpposite.op_mul, ← map_mul]
          congr 2
          group }).toLinearMap

end GroupAlgebra

section Function

variable (k) (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The coproduct of the algebra of functions on a finite group `G`, with values in the tensor
square of the functions, which Mathlib's `Algebra.TensorProduct.piScalarRight` identifies with
the families of functions indexed by the points at which the second factor is evaluated: the
function `f` goes to the family `y ↦ (x ↦ f (x y))`, that is `Δ f = ∑ f (x y) δ_x ⊗ δ_y`. -/
noncomputable def comul : (G → k) →ₐ[k] (G → k) ⊗[k] (G → k) :=
  (Algebra.TensorProduct.piScalarRight k k (G → k) G).symm.toAlgHom.comp
    (AlgHom.pi fun y => AlgHom.pi fun x => Pi.evalAlgHom k (fun _ : G => k) (x * y))

/-- The same coproduct with values in the tensor power indexed by `Fin 2`: the tensor `a ⊗ b`
of the tensor square goes to `a ⊗ b`, the product of `a` in the first place and `b` in the
second. -/
noncomputable def comulFin : (G → k) →ₐ[k] ⨂[k] (_ : Fin 2), (G → k) :=
  (Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => G → k) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => G → k) 1)
    fun _ _ => Commute.all _ _).comp (comul k G)

/-- The element `Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` of the third tensor power of the algebra of
functions on a finite group `G`, for a function `ω` of three elements of `G`. -/
noncomputable def assoc (ω : G → G → G → k) : ⨂[k] (_ : Fin 3), (G → k) :=
  ∑ x : G, ∑ y : G, ∑ z : G,
    ω x y z • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1]

/-- The antipode of the algebra of functions on a group: `f ↦ (x ↦ f x⁻¹)`. -/
noncomputable def antipode : (G → k) →ₐ[k] (G → k) :=
  AlgHom.pi fun x => Pi.evalAlgHom k (fun _ : G => k) x⁻¹

/-- The function on triples of elements of the group `{1, -1}`, with values in the units of
`k`, that is `-1` at `(-1, -1, -1)` and `1` elsewhere. -/
def signCocycle : ℤˣ → ℤˣ → ℤˣ → kˣ :=
  fun a b c => if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

end Function

/-- The function on triples of elements of the cyclic group of order three given by an invertible
element `ζ` of `k`: for the representatives `0 ≤ a, b, c < 3` of three classes,
`ω(a, b, c) = ζ ^ a` when `b + c ≥ 3`, and `1` otherwise. -/
def cubeCocycle (ζ : kˣ) :
    Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → kˣ :=
  fun a b c => ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3))

section Polynomial

variable (k)

/-- The coproduct of the polynomial algebra `k[x]` with `x` primitive: the algebra map to the
tensor square with `Δ x = x ⊗ 1 + 1 ⊗ x`, the sum of `x` in the first place and `x` in the
second. -/
noncomputable def polyComul : Polynomial k →ₐ[k] ⨂[k] (_ : Fin 2), Polynomial k :=
  Polynomial.aeval
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Polynomial k) 0 Polynomial.X +
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Polynomial k) 1 Polynomial.X)

/-- The antipode of the polynomial algebra `k[x]` with `x` primitive: the algebra map with
`S x = -x`. -/
noncomputable def polyAntipode : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (-Polynomial.X)

/-- The series `exp(h y) = ∑ yⁿ hⁿ / n!` of an element `y` of an algebra `T` over a
`ℚ`-algebra `k`. -/
noncomputable def expSeries [Algebra ℚ k] {T : Type*} [Ring T] [Algebra k T] (y : T) :
    PowerSeries T :=
  PowerSeries.mk fun n => algebraMap ℚ k (n.factorial : ℚ)⁻¹ • y ^ n

end Polynomial

/-! ### The maps `mulLegs` -/

/-- The map `mulLegs k (f₀, f₁)` sends the constant series `a ⊗ b` to `f₀(a) f₁(b)`. -/
theorem mulLegs_const_tprod_two (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (a b : U) :
    mulLegs k ![f₀, f₁] (const (PiTensorProduct.tprod k ![a, b])) =
      f₀ (const a) * f₁ (const b) :=
  FormalSeries.mulLegs_const_tprod_two f₀ f₁ a b

/-- The map `mulLegs k (f₀, f₁, f₂)` sends the constant series `a ⊗ b ⊗ c` to
`f₀(a) f₁(b) f₂(c)`. -/
theorem mulLegs_const_tprod_three (f₀ f₁ f₂ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a b c : U) :
    mulLegs k ![f₀, f₁, f₂] (const (PiTensorProduct.tprod k ![a, b, c])) =
      f₀ (const a) * f₁ (const b) * f₂ (const c) :=
  (FormalSeries.mulLegs_const_tprod_three f₀ f₁ f₂ a b c).trans (mul_assoc _ _ _).symm

/-- The map `mulLegs k f` is the only `k⟦X⟧`-linear map with the values `f₁(a₁) ⋯ fₙ(aₙ)` on
the constant series `a₁ ⊗ ⋯ ⊗ aₙ`. -/
theorem eq_mulLegs {n : ℕ} (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (φ : FormalSeries (⨂[k] (_ : Fin n), U) →ₗ[k⟦X⟧] FormalSeries U)
    (h : ∀ a : Fin n → U, φ (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod) : φ = mulLegs k f :=
  linearMap_ext_const_tprod fun a => (h a).trans (mulLegs_const_tprod f a).symm

/-- On the product `a₁ b₂` of a series `a` placed in the first factor of the tensor square and a
series `b` placed in the second, the map `mulLegs k (f₀, f₁)` has the value `f₀(a) f₁(b)`. -/
theorem mulLegs_map_single_two (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (a b : FormalSeries U) :
    mulLegs k ![f₀, f₁]
        (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0) a *
          map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1) b) =
      f₀ a * f₁ b :=
  FormalSeries.mulLegs_map_single_two f₀ f₁ a b

/-- On the completed tensor square of `U[[h]]`, seen in `(U ⊗ U)[[h]]`, the map
`mulLegs k (f₀, f₁)` is the map `a ⊗̂ b ↦ f₀(a) f₁(b)` of `Hadic.mulMap`. -/
theorem mulLegs_tensorSquare (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (z : completedTensor k (FormalSeries U) (FormalSeries U)) :
    mulLegs k ![f₀, f₁] (tensorSquare k U z) = mulMap k f₀ f₁ z :=
  FormalSeries.mulLegs_tensorSquare f₀ f₁ z

/-- A map `mulLegs k f` with a zero leg is zero. -/
theorem mulLegs_eq_zero_of_leg {n : ℕ} (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (i : Fin n) (hi : f i = 0) : mulLegs k f = 0 := by
  refine linearMap_ext_const_tprod fun a => ?_
  rw [mulLegs_const_tprod, LinearMap.zero_apply]
  exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by rw [hi, LinearMap.zero_apply]⟩)

/-! ### The Hopf case -/

/-- The notion of a Hopf algebra comes back at `Φ = 1`, `α = β = 1`: for a bialgebra structure
on `U[[h]]`, with the coproduct `Δ` in the completed tensor square, the triple `(S, 1, 1)` is
an antipode for the associator `1` exactly when `S` is an antipode of the topological Hopf
algebra. -/
theorem isQuasiAntipode_one_iff_isAntipode
    {Δ : FormalSeries U →ₐ[k⟦X⟧] completedTensor k (FormalSeries U) (FormalSeries U)}
    {ε : FormalSeries U →ₐ[k⟦X⟧] k⟦X⟧} (hΔ : IsBialgebra k Δ ε)
    (S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    IsQuasiAntipode k ((tensorSquare k U).comp Δ).toRingHom ε.toRingHom 1 S 1 1 ↔
      IsAntipode k Δ ε S :=
  FormalSeries.isQuasiAntipode_one_iff_isAntipode hΔ S

/-- For the associator `1` the elements `α` and `β` of an antipode are inverse to each other. -/
theorem mul_eq_one_of_isQuasiAntipode_one
    {Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U)}
    {ε : PowerSeries U →+* PowerSeries k} {S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U}
    {α β : FormalSeries U} (h : IsQuasiAntipode k Δ ε 1 S α β) : β * α = 1 ∧ α * β = 1 :=
  h.mul_eq_one

/-- The antipodes of a Hopf algebra seen as a quasi-Hopf algebra: for a bialgebra structure on
`U[[h]]` and the associator `1`, a triple `(S, α, β)` is an antipode exactly when `α` is
invertible with inverse `β` and `α⁻¹ S(·) α` is an antipode of the topological Hopf algebra. -/
theorem isQuasiAntipode_one_iff_exists_unit
    {Δ : FormalSeries U →ₐ[k⟦X⟧] completedTensor k (FormalSeries U) (FormalSeries U)}
    {ε : FormalSeries U →ₐ[k⟦X⟧] k⟦X⟧} (hΔ : IsBialgebra k Δ ε)
    (S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (α β : FormalSeries U) :
    IsQuasiAntipode k ((tensorSquare k U).comp Δ).toRingHom ε.toRingHom 1 S α β ↔
      ∃ u : (FormalSeries U)ˣ, α = u ∧ β = ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∧
        IsAntipode k Δ ε
          (LinearMap.mulLeft k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ
            LinearMap.mulRight k⟦X⟧ (u : FormalSeries U) ∘ₗ S) :=
  FormalSeries.isQuasiAntipode_one_iff_exists_unit hΔ S α β

/-! ### Gauge transformations -/

/-- With `(S, α, β)` also `(u S(·) u⁻¹, u α, β u⁻¹)` is an antipode, for every invertible
element `u` of `U[[h]]`. -/
theorem isQuasiAntipode_gauge {Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U)}
    {ε : PowerSeries U →+* PowerSeries k} {Φ : PowerSeries (⨂[k] (_ : Fin 3), U)}
    {S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U} {α β : FormalSeries U}
    (h : IsQuasiAntipode k Δ ε Φ S α β) (u : (FormalSeries U)ˣ) :
    IsQuasiAntipode k Δ ε Φ
      (LinearMap.mulLeft k⟦X⟧ (u : FormalSeries U) ∘ₗ
        LinearMap.mulRight k⟦X⟧ ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U) ∘ₗ S)
      (u * α) (β * ((u⁻¹ : (FormalSeries U)ˣ) : FormalSeries U)) :=
  h.gauge u

/-! ### Group algebras -/

section GroupAlgebra

variable (k) {G : Type*} [Group G]

/-- The coproduct `groupComul k G` of the group algebra `k[G]` sends an element `x` of `G` to
`x ⊗ x`. -/
theorem groupComul_of (x : G) :
    groupComul k G (MonoidAlgebra.of k G x) =
      PiTensorProduct.tprod k ![MonoidAlgebra.of k G x, MonoidAlgebra.of k G x] :=
  FormalSeries.groupComul_of k G x

/-- The counit `groupCounit k G` of the group algebra `k[G]` sends an element `x` of `G` to
`1`. -/
theorem groupCounit_of (x : G) : groupCounit k G (MonoidAlgebra.of k G x) = 1 :=
  FormalSeries.groupCounit_of k G x

/-- The linear map `groupAntipode k c` of the group algebra `k[G]` sends an element `x` of `G`
to `c x⁻¹ c⁻¹`; for `c = 1` it is the antipode of the Hopf algebra `k[G]`. -/
theorem groupAntipode_of (c x : G) :
    groupAntipode k c (MonoidAlgebra.of k G x) = MonoidAlgebra.of k G (c * x⁻¹ * c⁻¹) :=
  FormalSeries.groupAntipode_of k c x

/-- The group algebra `k[G]`, a Hopf algebra that is not commutative when `G` is not, with the
associator `1`: for every element `c` of `G`, the map `x ↦ c x⁻¹ c⁻¹` with `α = c` and
`β = c⁻¹` is an antipode, the gauge transformation by `c` of the antipode `x ↦ x⁻¹` of the Hopf
algebra. -/
theorem isQuasiAntipode_group_conj (c : G) :
    IsQuasiAntipode k (PowerSeries.map (groupComul k G).toRingHom)
      (PowerSeries.map (groupCounit k G).toRingHom) 1 (mapLinear (groupAntipode k c))
      (const (MonoidAlgebra.of k G c)) (const (MonoidAlgebra.of k G c⁻¹)) :=
  FormalSeries.isQuasiAntipode_group_conj k c

/-- The identities of an antipode on elements of a group.  In the group algebra `k[G]` over a
nonzero ring, for elements `c`, `a`, `b`, `u`, `v`, `w` of `G`, the map `x ↦ c x⁻¹ c⁻¹` with
`α = a` and `β = b` is an antipode for the constant series `u ⊗ v ⊗ w` in the place of the
associator exactly when `S(x) α x = α` and `x β S(x) = β` for all `x` in `G`,
`u β S(v) α w = 1`, and `S(u⁻¹) α v⁻¹ β S(w⁻¹) = 1` for the inverse `u⁻¹ ⊗ v⁻¹ ⊗ w⁻¹`.  (Such a
series is an associator of `k[G]` only for `u = v = w = 1`; the definition does not ask for the
axioms of a quasi-bialgebra.) -/
theorem isQuasiAntipode_group_iff [Nontrivial k] (c a b u v w : G) :
    IsQuasiAntipode k (PowerSeries.map (groupComul k G).toRingHom)
        (PowerSeries.map (groupCounit k G).toRingHom)
        (const (PiTensorProduct.tprod k
          ![MonoidAlgebra.of k G u, MonoidAlgebra.of k G v, MonoidAlgebra.of k G w]))
        (mapLinear (groupAntipode k c)) (const (MonoidAlgebra.of k G a))
        (const (MonoidAlgebra.of k G b)) ↔
      (∀ x : G, c * x⁻¹ * c⁻¹ * a * x = a) ∧ (∀ x : G, x * b * (c * x⁻¹ * c⁻¹) = b) ∧
        u * b * (c * v⁻¹ * c⁻¹ * a) * w = 1 ∧
        c * u * c⁻¹ * a * (v⁻¹ * b) * (c * w * c⁻¹) = 1 :=
  FormalSeries.isQuasiAntipode_group_iff k c a b u v w

end GroupAlgebra

/-! ### Constant structures: antipodes of quasi-bialgebras over `k` -/

/-- For a structure without `h`, the definition is the source's.  Let `Δ₀ : U → U ⊗ U` and
`ε₀ : U → k` be algebra maps and `Φ₀` an element of `U ⊗ U ⊗ U`, applied to the coefficients of
series and taken as a constant series.  The coefficientwise map of a `k`-linear map `S₀` of `U`
with the constant series `α₀`, `β₀` is an antipode if and only if `S₀` is a unital
antihomomorphism and a bijection, `∑ S₀(a₁) α₀ a₂ = ε₀(a) α₀` and `∑ a₁ β₀ S₀(a₂) = ε₀(a) β₀`
for all `a` in `U`, `∑ X β₀ S₀(Y) α₀ Z = 1` for `Φ₀ = ∑ X ⊗ Y ⊗ Z`, and `Φ₀` has an inverse
`∑ X' ⊗ Y' ⊗ Z'` with `∑ S₀(X') α₀ Y' β₀ S₀(Z') = 1`; here the sums are the images under the
`k`-linear maps `a ⊗ b ↦ φ₀(a) φ₁(b)` and `a ⊗ b ⊗ c ↦ φ₀(a) φ₁(b) φ₂(c)` of the tensor powers
of `U`. -/
theorem isQuasiAntipode_const_iff (Δ₀ : U →ₐ[k] ⨂[k] (_ : Fin 2), U) (ε₀ : U →ₐ[k] k)
    (Φ₀ : ⨂[k] (_ : Fin 3), U) (S₀ : U →ₗ[k] U) (α₀ β₀ : U) :
    IsQuasiAntipode k (PowerSeries.map Δ₀.toRingHom) (PowerSeries.map ε₀.toRingHom) (C Φ₀)
        (mapLinear S₀) (const α₀) (const β₀) ↔
      S₀ 1 = 1 ∧ (∀ a b : U, S₀ (a * b) = S₀ b * S₀ a) ∧ Function.Bijective S₀ ∧
      (∀ a : U, mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id] (Δ₀ a) =
        ε₀ a • α₀) ∧
      (∀ a : U, mulLegsPlain k ![LinearMap.mulRight k β₀, S₀] (Δ₀ a) = ε₀ a • β₀) ∧
      mulLegsPlain k ![LinearMap.mulRight k β₀, LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id]
        Φ₀ = 1 ∧
      ∃ Ψ₀ : ⨂[k] (_ : Fin 3), U, Φ₀ * Ψ₀ = 1 ∧ Ψ₀ * Φ₀ = 1 ∧
        mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.mulRight k β₀, S₀] Ψ₀ = 1 :=
  FormalSeries.isQuasiAntipode_const_iff Δ₀ ε₀ Φ₀ S₀ α₀ β₀

/-! ### Quasi-bialgebras over `k` -/

/-- The link with the antipodes of quasi-bialgebras over `k`.  Let `Q` be a quasi-bialgebra on
the `k`-algebra `U` in the sense of `Hopf.QuasiBialgebra`, with its coproduct in `U ⊗ U` and its
associator in `(U ⊗ U) ⊗ U`; carry them to the tensor powers indexed by `Fin 2` and `Fin 3` and
apply the structure to the coefficients of series.  The coefficientwise map of a `k`-linear map
`S₀` of `U` with the constant series `α₀`, `β₀` is an antipode of this structure on `U[[h]]` if
and only if `(S₀, α₀, β₀)` is an antipode of `Q` and `S₀` is bijective. -/
theorem isQuasiAntipode_const_iff_isAntipode (Q : Hopf.QuasiBialgebra k U) (S₀ : U →ₗ[k] U)
    (α₀ β₀ : U) :
    IsQuasiAntipode k (PowerSeries.map ((pairToPower k U).comp Q.comul).toRingHom)
        (PowerSeries.map Q.counit.toRingHom) (C (tripleToPower k U Q.associator))
        (mapLinear S₀) (const α₀) (const β₀) ↔
      Q.IsAntipode S₀ α₀ β₀ ∧ Function.Bijective S₀ :=
  FormalSeries.isQuasiAntipode_const_iff_isAntipode Q S₀ α₀ β₀

/-- A quasi-bialgebra `Q` over `k` is a quasi-Hopf algebra if and only if its structure on
`U[[h]]` has an antipode that is the coefficientwise map of a `k`-linear map of `U` with two
constant series. -/
theorem exists_isQuasiAntipode_const_iff_isQuasiHopf (Q : Hopf.QuasiBialgebra k U) :
    (∃ (S₀ : U →ₗ[k] U) (α₀ β₀ : U),
      IsQuasiAntipode k (PowerSeries.map ((pairToPower k U).comp Q.comul).toRingHom)
        (PowerSeries.map Q.counit.toRingHom) (C (tripleToPower k U Q.associator))
        (mapLinear S₀) (const α₀) (const β₀)) ↔ Q.IsQuasiHopf :=
  FormalSeries.exists_isQuasiAntipode_const_iff_isQuasiHopf Q

/-! ### Functions on a finite group -/

section Function

open FunctionMonoid

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The algebra of functions on a finite group `G`: the coproduct `comulFin k G` is
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the map `antipode k G` is `f ↦ (x ↦ f x⁻¹)`, and `assoc k G ω` is
the element `∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` of the third tensor power. -/
theorem comulFin_antipode_assoc (f : G → k) (ω : G → G → G → k) :
    comulFin k G f = ∑ x : G, ∑ y : G,
        f (x * y) • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1] ∧
      (∀ g : G, antipode k G f g = f g⁻¹) ∧
      assoc k G ω = ∑ x : G, ∑ y : G, ∑ z : G, ω x y z •
        PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] :=
  ⟨comulFin_apply k G f, fun _ => rfl, rfl⟩

/-- The quasi-Hopf algebra of functions on a finite group `G` twisted by a normalised 3-cocycle
`ω` with values in the units of `k`: for the coproduct `Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the counit
`f ↦ f 1` and the associator `Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z`, the map
`S f = (x ↦ f x⁻¹)` with `α = ∑ ω(g, g⁻¹, g)⁻¹ δ_g` and `β = 1` is an antipode. -/
theorem isQuasiAntipode_function_of_cocycle (ω : G → G → G → kˣ)
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (hω1 : ∀ g h : G, ω g 1 h = 1) :
    IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
      (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
      (C (assoc k G fun x y z => (ω x y z : k))) (mapLinear (antipode k G).toLinearMap)
      (const fun g => ((ω g g⁻¹ g)⁻¹ : kˣ)) 1 :=
  isQuasiAntipode_of_cocycle ω hω hω1

/-- All antipodes of the functions on a finite group `G` with the associator `Φ_ω` of a function
`ω` with invertible values, the map `S f = (x ↦ f x⁻¹)` and two functions `α₀`, `β₀` as constant
series: `(S, α₀, β₀)` is an antipode if and only if `ω(g, g⁻¹, g) β₀(g) α₀(g) = 1` and
`ω(g⁻¹, g, g⁻¹)⁻¹ α₀(g) β₀(g) = 1` for all `g`. -/
theorem isQuasiAntipode_function_iff (ω : G → G → G → kˣ) (α₀ β₀ : G → k) :
    IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
        (C (assoc k G fun x y z => (ω x y z : k))) (mapLinear (antipode k G).toLinearMap)
        (const α₀) (const β₀) ↔
      (∀ g : G, (ω g g⁻¹ g : k) * (β₀ g * α₀ g) = 1) ∧
        ∀ g : G, ((ω g⁻¹ g g⁻¹)⁻¹ : kˣ) * (α₀ g * β₀ g) = 1 :=
  isQuasiAntipode_iff ω α₀ β₀

/-- The inverse in `α` matters.  For a normalised 3-cocycle `ω`, the map `S f = (x ↦ f x⁻¹)`
with `α = ∑ ω(g, g⁻¹, g) δ_g`, without the inverse, and `β = 1` is an antipode for the
associator `Φ_ω` if and only if `ω(g, g⁻¹, g)² = 1` for all `g`. -/
theorem isQuasiAntipode_function_cocycle_self_iff (ω : G → G → G → kˣ)
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (hω1 : ∀ g h : G, ω g 1 h = 1) :
    IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
        (C (assoc k G fun x y z => (ω x y z : k))) (mapLinear (antipode k G).toLinearMap)
        (const fun g => (ω g g⁻¹ g : k)) 1 ↔
      ∀ g : G, ω g g⁻¹ g ^ 2 = 1 :=
  isQuasiAntipode_cocycle_self_iff ω hω hω1

end Function

/-! ### The group with two elements -/

section Sign

open FunctionMonoid

variable (k)

/-- The function `signCocycle k` on the group `{1, -1}`, with values in the units of `k`, is `-1`
at `(-1, -1, -1)` and `1` elsewhere; it is a normalised 3-cocycle. -/
theorem signCocycle_isCocycle :
    (∀ a b c : ℤˣ, signCocycle k a b c = if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1) ∧
      (∀ g₁ g₂ g₃ g₄ : ℤˣ, signCocycle k (g₁ * g₂) g₃ g₄ * signCocycle k g₁ g₂ (g₃ * g₄) =
        signCocycle k g₁ g₂ g₃ * signCocycle k g₁ (g₂ * g₃) g₄ * signCocycle k g₂ g₃ g₄) ∧
      ∀ g h : ℤˣ, signCocycle k g 1 h = 1 :=
  ⟨fun _ _ _ => rfl, signCocycle_mul k, signCocycle_one k⟩

/-- The associator of the functions on the group `{1, -1}` for this cocycle is
`1 - 2 δ₋₁ ⊗ δ₋₁ ⊗ δ₋₁`. -/
theorem assoc_signCocycle_add :
    assoc k ℤˣ (fun x y z => (signCocycle k x y z : k)) +
        (2 : k) • PiTensorProduct.tprod k
          ![(Pi.single (-1) 1 : ℤˣ → k), Pi.single (-1) 1, Pi.single (-1) 1] = 1 := by
  have hU : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [← sum_tprod_single (k := k) (G := ℤˣ), assoc]
  simp only [hU, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    signCocycle, show (1 : ℤˣ) ≠ -1 by decide, not_false_eq_true, false_and, and_false, if_false,
    and_self, if_true, Units.val_one, Units.val_neg, one_smul, add_assoc, ← add_smul]
  norm_num

/-- This associator is not `1` when `2 ≠ 0` in `k`. -/
theorem assoc_signCocycle_ne_one (h2 : (2 : k) ≠ 0) :
    assoc k ℤˣ (fun x y z => (signCocycle k x y z : k)) ≠ 1 := by
  intro h
  have h' : FunctionMonoid.assoc k ℤˣ (fun x y z => (FunctionMonoid.signCocycle k x y z : k)) =
      1 := h
  have h1 := congrFun (congrArg (FormalSeries.mulLegsPlain k
    ![LinearMap.id, LinearMap.id, (LinearMap.id : (ℤˣ → k) →ₗ[k] (ℤˣ → k))]) h') (-1)
  rw [mulLegsPlain_assoc_apply _ _ _ _ (fun g => g) (fun g => g) (fun g => g) 1 1 1
    id_apply_apply id_apply_apply id_apply_apply, ← assoc_one,
    mulLegsPlain_assoc_apply _ _ _ _ (fun g => g) (fun g => g) (fun g => g) 1 1 1
    id_apply_apply id_apply_apply id_apply_apply] at h1
  simp only [FunctionMonoid.signCocycle, and_self, if_true, Units.val_neg, Units.val_one,
    Pi.one_apply, mul_one] at h1
  exact h2 (by linear_combination -h1)

/-- On the functions on the group `{1, -1}` the map `f ↦ (x ↦ f x⁻¹)` is the identity. -/
theorem antipode_units_int : antipode k ℤˣ = AlgHom.id k (ℤˣ → k) := by
  ext f g
  rcases Int.units_eq_one_or g with rfl | rfl <;> rfl

/-- An antipode of the functions on the group `{1, -1}` with the associator
`1 - 2 δ₋₁ ⊗ δ₋₁ ⊗ δ₋₁`: the map `f ↦ (x ↦ f x⁻¹)`, here the identity, with `β = 1` and `α` the
function `g ↦ g`, which for this cocycle is `g ↦ ω(g, g⁻¹, g)` and also its inverse. -/
theorem isQuasiAntipode_sign_left :
    IsQuasiAntipode k (PowerSeries.map (comulFin k ℤˣ).toRingHom)
      (PowerSeries.map (Pi.evalAlgHom k (fun _ : ℤˣ => k) 1).toRingHom)
      (C (assoc k ℤˣ fun x y z => (signCocycle k x y z : k)))
      (mapLinear (antipode k ℤˣ).toLinearMap) (const fun g => ((g : ℤ) : k)) 1 := by
  rw [← map_one (const : (ℤˣ → k) →+* FormalSeries (ℤˣ → k)), isQuasiAntipode_function_iff]
  refine ⟨fun g => ?_, fun g => ?_⟩ <;> rcases Int.units_eq_one_or g with rfl | rfl <;>
    simp [signCocycle]

/-- A second antipode for the same associator: the same map with `α = 1` and `β` the function
`g ↦ g`. -/
theorem isQuasiAntipode_sign_right :
    IsQuasiAntipode k (PowerSeries.map (comulFin k ℤˣ).toRingHom)
      (PowerSeries.map (Pi.evalAlgHom k (fun _ : ℤˣ => k) 1).toRingHom)
      (C (assoc k ℤˣ fun x y z => (signCocycle k x y z : k)))
      (mapLinear (antipode k ℤˣ).toLinearMap) 1 (const fun g => ((g : ℤ) : k)) := by
  rw [← map_one (const : (ℤˣ → k) →+* FormalSeries (ℤˣ → k)), isQuasiAntipode_function_iff]
  refine ⟨fun g => ?_, fun g => ?_⟩ <;> rcases Int.units_eq_one_or g with rfl | rfl <;>
    simp [signCocycle]

/-- With `α = β = 1` the same map is not an antipode for the associator
`1 - 2 δ₋₁ ⊗ δ₋₁ ⊗ δ₋₁` when `2 ≠ 0` in `k`, although it is the antipode of the Hopf algebra of
functions: the definition sees the associator. -/
theorem not_isQuasiAntipode_sign_one_one (h2 : (2 : k) ≠ 0) :
    ¬ IsQuasiAntipode k (PowerSeries.map (comulFin k ℤˣ).toRingHom)
      (PowerSeries.map (Pi.evalAlgHom k (fun _ : ℤˣ => k) 1).toRingHom)
      (C (assoc k ℤˣ fun x y z => (signCocycle k x y z : k)))
      (mapLinear (antipode k ℤˣ).toLinearMap) 1 1 := by
  rw [← map_one (const : (ℤˣ → k) →+* FormalSeries (ℤˣ → k)), isQuasiAntipode_function_iff]
  rintro ⟨h, -⟩
  have h1 := h (-1)
  simp only [signCocycle, inv_neg, inv_one, and_self, if_true, Units.val_neg, Units.val_one,
    Pi.one_apply, mul_one] at h1
  exact h2 (by linear_combination -h1)

end Sign

/-! ### The cyclic group of order three -/

section Cube

open FunctionMonoid

/-- The inverse in `α` is needed.  For a cube root of unity `ζ ≠ 1` of `k`, the function
`cubeCocycle ζ` on the cyclic group of order three is a normalised 3-cocycle with
`ω(g, g⁻¹, g) = ζ` at the generator `g`; for its associator `Φ_ω` the map
`S f = (x ↦ f x⁻¹)` with `α = ∑ ω(g, g⁻¹, g)⁻¹ δ_g` and `β = 1` is an antipode, and with
`α = ∑ ω(g, g⁻¹, g) δ_g` and `β = 1` it is not. -/
theorem isQuasiAntipode_cubeCocycle {ζ : kˣ} (hζ : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1) :
    (∀ g₁ g₂ g₃ g₄ : Multiplicative (ZMod 3),
        cubeCocycle ζ (g₁ * g₂) g₃ g₄ * cubeCocycle ζ g₁ g₂ (g₃ * g₄) =
          cubeCocycle ζ g₁ g₂ g₃ * cubeCocycle ζ g₁ (g₂ * g₃) g₄ * cubeCocycle ζ g₂ g₃ g₄) ∧
      (∀ g h : Multiplicative (ZMod 3), cubeCocycle ζ g 1 h = 1) ∧
      cubeCocycle ζ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹ (Multiplicative.ofAdd 1) =
        ζ ∧
      IsQuasiAntipode k (PowerSeries.map (comulFin k (Multiplicative (ZMod 3))).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : Multiplicative (ZMod 3) => k) 1).toRingHom)
        (C (assoc k (Multiplicative (ZMod 3)) fun x y z => (cubeCocycle ζ x y z : k)))
        (mapLinear (antipode k (Multiplicative (ZMod 3))).toLinearMap)
        (const fun g => ((cubeCocycle ζ g g⁻¹ g)⁻¹ : kˣ)) 1 ∧
      ¬ IsQuasiAntipode k (PowerSeries.map (comulFin k (Multiplicative (ZMod 3))).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : Multiplicative (ZMod 3) => k) 1).toRingHom)
        (C (assoc k (Multiplicative (ZMod 3)) fun x y z => (cubeCocycle ζ x y z : k)))
        (mapLinear (antipode k (Multiplicative (ZMod 3))).toLinearMap)
        (const fun g => (cubeCocycle ζ g g⁻¹ g : k)) 1 := by
  refine ⟨cubeCocycle_mul hζ, cubeCocycle_one ζ, cubeCocycle_generator ζ,
    isQuasiAntipode_function_of_cocycle (cubeCocycle ζ) (cubeCocycle_mul hζ) (cubeCocycle_one ζ),
    ?_⟩
  rw [isQuasiAntipode_function_cocycle_self_iff (cubeCocycle ζ) (cubeCocycle_mul hζ)
    (cubeCocycle_one ζ)]
  intro h
  have h1 := h (Multiplicative.ofAdd 1)
  rw [show cubeCocycle ζ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹
    (Multiplicative.ofAdd 1) = ζ from cubeCocycle_generator ζ] at h1
  rw [pow_succ, h1, one_mul] at hζ
  exact hζ1 hζ

end Cube

/-! ### An associator depending on `h` -/

section Polynomial

variable (k)

/-- In the Hopf algebra `k[x]` of polynomials in a primitive variable, `polyComul k` has
`Δ x = x ⊗ 1 + 1 ⊗ x` and `polyAntipode k` has `S x = -x`. -/
theorem polyComul_polyAntipode_X :
    polyComul k Polynomial.X =
        PiTensorProduct.tprod k ![(Polynomial.X : Polynomial k), 1] +
          PiTensorProduct.tprod k ![(1 : Polynomial k), Polynomial.X] ∧
      polyAntipode k Polynomial.X = -Polynomial.X :=
  ⟨FormalSeries.polyComul_X, FormalSeries.polyAntipode_X⟩

variable [Algebra ℚ k]

/-- All antipodes with the antipode of `k[x]`, for an associator that depends on `h`.  On the
series over `k[x]` with the coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`, the counit `x ↦ 0` and the
associator `Φ = exp(c h x ⊗ x ⊗ x)` (an associator for this coproduct, since `x ⊗ x ⊗ x` is an
additive 3-cocycle), the map `S x = -x` with two series `α`, `β` is an antipode if and only if
`β α = exp(c h x³)`. -/
theorem isQuasiAntipode_polynomial_exp_iff (c : k) (α β : FormalSeries (Polynomial k)) :
    IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
        (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
        (expSeries k (c • PiTensorProduct.tprod k
          ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
        (mapLinear (polyAntipode k).toLinearMap) α β ↔
      β * α = expSeries k (c • (Polynomial.X : Polynomial k) ^ 3) :=
  FormalSeries.isQuasiAntipode_polynomial_exp_iff c α β

/-- An antipode for the associator `exp(c h x ⊗ x ⊗ x)`: the map `S x = -x` with `α = 1` and
`β = exp(c h x³)`. -/
theorem isQuasiAntipode_polynomial_exp (c : k) :
    IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
      (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
      (expSeries k (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
      (mapLinear (polyAntipode k).toLinearMap) 1
      (expSeries k (c • (Polynomial.X : Polynomial k) ^ 3)) :=
  FormalSeries.isQuasiAntipode_polynomial_exp k c

/-- The associator `exp(c h x ⊗ x ⊗ x)` is `1` only for `c = 0`, and only then is the antipode
`S x = -x` of the Hopf algebra `k[x]` with `α = β = 1` an antipode for it. -/
theorem isQuasiAntipode_polynomial_exp_one_one_iff (c : k) :
    (expSeries k (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]) = 1 ↔ c = 0) ∧
      (IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
        (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
        (expSeries k (c • PiTensorProduct.tprod k
          ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
        (mapLinear (polyAntipode k).toLinearMap) 1 1 ↔ c = 0) :=
  ⟨(FormalSeries.expSeries_eq_one_iff _).trans (FormalSeries.smul_tprod_X_eq_zero_iff c),
    FormalSeries.isQuasiAntipode_polynomial_exp_one_one_iff c⟩

end Polynomial

/-! ### What fails -/

/-- The identity of an algebra that is not commutative is never an antipode: it does not
reverse products. -/
theorem not_isQuasiAntipode_id (hU : ∃ a b : U, a * b ≠ b * a)
    (Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U))
    (ε : PowerSeries U →+* PowerSeries k) (Φ : PowerSeries (⨂[k] (_ : Fin 3), U))
    (α β : FormalSeries U) : ¬ IsQuasiAntipode k Δ ε Φ LinearMap.id α β := by
  obtain ⟨a, b, hab⟩ := hU
  intro h
  have h1 := h.map_mul (const a) (const b)
  rw [LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply, ← map_mul, ← map_mul] at h1
  exact hab (const_injective h1)

/-- Bijectivity is a condition of its own.  For an algebra `U` with an augmentation
`e : U → k`, take the trivial coproduct `x ↦ e(x) 1 ⊗ 1` (`trivComul e`, an algebra map that is
not counital unless `U = k`) and the associator `1`.  The map `x ↦ e(x) 1` (`scalarPart e`) is
a unital antihomomorphism and satisfies with `α = β = 1` the four identities of an antipode, but
it is an antipode only if it is bijective: exactly when `e` is injective. -/
theorem isQuasiAntipode_scalarPart_iff (e : U →ₐ[k] k) :
    IsQuasiAntipode k (PowerSeries.map (trivComul e).toRingHom) (PowerSeries.map e.toRingHom) 1
        (mapLinear (scalarPart e)) 1 1 ↔ Function.Injective e :=
  FormalSeries.isQuasiAntipode_scalarPart_iff e

/-- The trivial coproduct `trivComul e` is `x ↦ e(x) 1 ⊗ 1`, and `scalarPart e` is
`x ↦ e(x) 1`. -/
theorem trivComul_scalarPart_apply (e : U →ₐ[k] k) (x : U) :
    trivComul e x = e x • (1 : ⨂[k] (_ : Fin 2), U) ∧ scalarPart e x = e x • (1 : U) :=
  ⟨trivComul_apply e x, scalarPart_apply e x⟩

/-- In an antipode `(S, α, β)` of a nonzero algebra neither `α` nor `β` is zero. -/
theorem ne_zero_of_isQuasiAntipode [Nontrivial U]
    {Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U)}
    {ε : PowerSeries U →+* PowerSeries k} {Φ : PowerSeries (⨂[k] (_ : Fin 3), U)}
    {S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U} {α β : FormalSeries U}
    (h : IsQuasiAntipode k Δ ε Φ S α β) : α ≠ 0 ∧ β ≠ 0 := by
  have h10 : (1 : FormalSeries U) ≠ 0 := by
    rw [← map_one (const : U →+* FormalSeries U), ← map_zero (const : U →+* FormalSeries U)]
    exact const_injective.ne one_ne_zero
  constructor
  · rintro rfl
    have h1 := h.assoc
    rw [mulLegs_eq_zero_of_leg _ 1 (by simp)] at h1
    exact h10 h1.symm
  · rintro rfl
    have h1 := h.assoc
    rw [mulLegs_eq_zero_of_leg _ 0 (by simp)] at h1
    exact h10 h1.symm

/-! ### The inverse of the associator -/

/-- The inverse of the associator is not a choice: for an antipode `(S, α, β)` the associator
`Φ` is invertible, and the identity `∑ S(X') α Y' β S(Z') = 1` holds for every series
`Ψ = ∑ X' ⊗ Y' ⊗ Z'` with `Φ Ψ = 1`. -/
theorem isUnit_of_isQuasiAntipode
    {Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U)}
    {ε : PowerSeries U →+* PowerSeries k} {Φ : PowerSeries (⨂[k] (_ : Fin 3), U)}
    {S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U} {α β : FormalSeries U}
    (h : IsQuasiAntipode k Δ ε Φ S α β) :
    IsUnit Φ ∧ ∀ Ψ : PowerSeries (⨂[k] (_ : Fin 3), U), Φ * Ψ = 1 →
      mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ S, LinearMap.mulRight k⟦X⟧ β, S] Ψ = 1 := by
  obtain ⟨Ψ', h1, h2, h3⟩ := h.assoc_inv
  refine ⟨⟨⟨Φ, Ψ', h1, h2⟩, rfl⟩, fun Ψ hΨ => ?_⟩
  have hΨ' : Ψ = Ψ' := by
    calc Ψ = Ψ' * Φ * Ψ := by rw [h2, one_mul]
      _ = Ψ' := by rw [mul_assoc, hΨ, mul_one]
  rw [hΨ']
  exact h3

end Hadic.FormalSeries.QuasiAntipodeSanity
