import Canon.KLR.Concat
import Canon.Lemmas.KLR.Concat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Diagrams placed side by side

The homomorphism `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` of Khovanov–Lauda–Rouquier algebras that
places a diagram of `R(ν)` to the left of a diagram of `R(ν')`. It is multiplicative and
linear, and sends the unit to the idempotent `1_{ν,ν'}` (`KLRAlgebra.splitIdem`).
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν ν' : Multiset I)

/-- The non-unital homomorphism `R(ν) → R(ν + ν')` that places the vertical strands of all
sequences of content `ν'` to the right of a diagram: it sends `1_i` to `∑_j 1_{ij}`, and
`x_{a,i}`, `τ_{a,i}` to `∑_j x_{a,ij}`, `∑_j τ_{a,ij}`. -/
noncomputable def juxtFirst : KLRAlgebra Q ν →ₙₐ[k] KLRAlgebra Q (ν + ν') :=
  liftCut Q (juxtGenFirst Q ν ν') (splitIdem Q ν ν') (splitIdem_mul_self Q)
    (juxtGenFirst_comm Q) (juxtGenFirst_rel Q)

/-- The non-unital homomorphism `R(ν') → R(ν + ν')` that places the vertical strands of all
sequences of content `ν` to the left of a diagram: it sends `1_j` to `∑_i 1_{ij}`, and
`x_{b,j}`, `τ_{b,j}` to `∑_i x_{|ν|+b,ij}`, `∑_i τ_{|ν|+b,ij}`. -/
noncomputable def juxtSecond : KLRAlgebra Q ν' →ₙₐ[k] KLRAlgebra Q (ν + ν') :=
  liftCut Q (juxtGenSecond Q ν ν') (splitIdem Q ν ν') (splitIdem_mul_self Q)
    (juxtGenSecond_comm Q) (juxtGenSecond_rel Q)

theorem juxtFirst_commute_juxtSecond (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') :
    Commute (juxtFirst Q ν ν' x) (juxtSecond Q ν ν' y) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  obtain ⟨q, rfl⟩ := mk_surjective Q y
  rw [juxtFirst, juxtSecond, liftCut_mk, liftCut_mk]
  have h1 := freeLift_commute (juxtGenFirst Q ν ν') (juxtGenSecond Q ν ν') (juxtGen_commute Q) p q
  have h2 : Commute (FreeAlgebra.lift k (juxtGenFirst Q ν ν') p) (splitIdem Q ν ν') :=
    freeLift_comm _ _ (juxtGenFirst_comm Q) p
  have h3 : Commute (splitIdem Q ν ν') (FreeAlgebra.lift k (juxtGenSecond Q ν ν') q) :=
    (freeLift_comm _ _ (juxtGenSecond_comm Q) q).symm
  exact (h1.mul_right h2).mul_left (h3.mul_right (Commute.refl _))

/-- The homomorphism `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` that places a diagram of `R(ν)` to the
left of a diagram of `R(ν')`: `x ⊗ y` goes to the product of `x` with vertical strands on its
right and `y` with vertical strands on its left. It is linear and multiplicative but not
unital: `1 ⊗ 1` goes to the idempotent `1_{ν,ν'}`.

See more: khovanov-lauda-i p.31 -/
noncomputable def juxt : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙₐ[k] KLRAlgebra Q (ν + ν') :=
  let f : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₗ[k] KLRAlgebra Q (ν + ν') :=
    TensorProduct.lift (LinearMap.mk₂ k (fun x y => juxtFirst Q ν ν' x * juxtSecond Q ν ν' y)
      (fun x x' y => by rw [map_add, add_mul]) (fun c x y => by rw [map_smul, smul_mul_assoc])
      (fun x y y' => by rw [map_add, mul_add]) (fun c x y => by rw [map_smul, mul_smul_comm]))
  { toFun := f
    map_smul' := f.map_smul
    map_zero' := f.map_zero
    map_add' := f.map_add
    map_mul' := LinearMap.map_mul_of_map_mul_tmul fun a₁ a₂ b₁ b₂ => by
      change juxtFirst Q ν ν' (a₁ * a₂) * juxtSecond Q ν ν' (b₁ * b₂) =
        juxtFirst Q ν ν' a₁ * juxtSecond Q ν ν' b₁ * (juxtFirst Q ν ν' a₂ * juxtSecond Q ν ν' b₂)
      rw [map_mul, map_mul, mul_assoc, mul_assoc,
        ← mul_assoc (juxtFirst Q ν ν' a₂), (juxtFirst_commute_juxtSecond Q ν ν' a₂ b₁).eq,
        mul_assoc] }

end KLRAlgebra
