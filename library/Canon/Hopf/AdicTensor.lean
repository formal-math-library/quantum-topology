/-
Maps between completed tensor products of algebras.
-/
import Canon.Lemmas.Hopf.AdicAlgebra

/-!
# Maps between completed tensor products

Let `k` be a commutative ring and `I` an ideal of `k`. The completed tensor product `A ⊗̂ B` of
two `k`-algebras is the `I`-adic completion of the algebra `A ⊗ B`; for `I = ⊥` it is `A ⊗ B`.
This file gives the completed tensor product `f ⊗̂ g` of two algebra maps with values in
completions and, for an algebra `H` with an algebra map `Δ` from `H` to its completed tensor
square, the maps `Δ ⊗̂ id` and `id ⊗̂ Δ`, as well as `x ↦ x ⊗̂ 1` and `x ↦ 1 ⊗̂ x` from the
completed square of `H` to its completed cube, the completion of `(H ⊗ H) ⊗ H`.

## Main definitions

* `AdicAlgebra.tensorMap I f g`: the map `f ⊗̂ g`.
* `AdicAlgebra.comulLeft I Δ`, `AdicAlgebra.comulRight I A Δ`: the maps `Δ ⊗̂ id`, `id ⊗̂ Δ`.
* `AdicAlgebra.tensorOne I H`, `AdicAlgebra.oneTensor I H`: the maps `x ↦ x ⊗̂ 1`, `x ↦ 1 ⊗̂ x`.
-/

open TensorProduct

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k)

section TensorMap

variable {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring A']
  [Algebra k A'] [Ring B'] [Algebra k B']

/-- The completed tensor product `f ⊗̂ g : A ⊗̂ B → A' ⊗̂ B'` of algebra maps `f` and `g` from
`A` and `B` to the completions of `A'` and `B'`: the extension to the completion of the algebra
map `a ⊗ b ↦ (f a ⊗̂ 1) * (1 ⊗̂ g b)`, where `x ↦ x ⊗̂ 1` and `y ↦ 1 ⊗̂ y` are the maps of
completions induced by `a' ↦ a' ⊗ 1` and `b' ↦ 1 ⊗ b'`. -/
noncomputable def tensorMap (f : A →ₐ[k] completion I A') (g : B →ₐ[k] completion I B') :
    completion I (A ⊗[k] B) →ₐ[k] completion I (A' ⊗[k] B') :=
  extend I (Algebra.TensorProduct.lift
    ((map I (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] B')).comp f)
    ((map I (Algebra.TensorProduct.includeRight : B' →ₐ[k] A' ⊗[k] B')).comp g)
    (commute_comp_map_includeLeft_comp_map_includeRight I f g))

end TensorMap

section Legs

variable {H : Type*} [Ring H] [Algebra k H]

/-- The map `Δ ⊗̂ id` from the completed tensor square of `H` to its completed tensor cube, for
an algebra map `Δ` from `H` to its completed tensor square. -/
noncomputable def comulLeft (Δ : H →ₐ[k] completion I (H ⊗[k] H)) :
    completion I (H ⊗[k] H) →ₐ[k] completion I ((H ⊗[k] H) ⊗[k] H) :=
  tensorMap I Δ (of I H)

/-- The map `id ⊗̂ Δ` from `A ⊗̂ H` to the completion of `(A ⊗ H) ⊗ H`, for an algebra `A` and
an algebra map `Δ` from `H` to its completed tensor square: the map `id ⊗̂ Δ` with values in
the completion of `A ⊗ (H ⊗ H)`, followed by the reassociation. -/
noncomputable def comulRight (A : Type*) [Ring A] [Algebra k A]
    (Δ : H →ₐ[k] completion I (H ⊗[k] H)) :
    completion I (A ⊗[k] H) →ₐ[k] completion I ((A ⊗[k] H) ⊗[k] H) :=
  (map I (Algebra.TensorProduct.assoc k k k A H H).symm.toAlgHom).comp
    (tensorMap I (of I A) Δ)

variable (H)

/-- The map `x ↦ x ⊗̂ 1` from the completed tensor square of `H` to its completed tensor cube:
the map of completions induced by `a ⊗ b ↦ (a ⊗ b) ⊗ 1`. -/
noncomputable def tensorOne :
    completion I (H ⊗[k] H) →ₐ[k] completion I ((H ⊗[k] H) ⊗[k] H) :=
  map I Algebra.TensorProduct.includeLeft

/-- The map `x ↦ 1 ⊗̂ x` from the completed tensor square of `H` to its completed tensor cube:
the map of completions induced by `a ⊗ b ↦ (1 ⊗ a) ⊗ b`. -/
noncomputable def oneTensor :
    completion I (H ⊗[k] H) →ₐ[k] completion I ((H ⊗[k] H) ⊗[k] H) :=
  map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
    (AlgHom.id k H))

end Legs

end AdicAlgebra
