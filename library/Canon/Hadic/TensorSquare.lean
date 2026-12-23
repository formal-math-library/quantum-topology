/-
The canonical map from the completed tensor square of `S[[h]]` to `(S ⊗ S)[[h]]`.
-/
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Hadic.FormalSeries
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.FormalSeriesComplete

/-!
# The completed tensor square of `S[[h]]`

For an algebra `S` over a commutative ring `k`, a pure tensor `a ⊗̂ b` of two formal series over
`S` gives a formal series over the tensor square `S ⊗ S`: the product of `a`, with its
coefficients in the first factor, and of `b`, with its coefficients in the second.  This is an
algebra map out of the completed tensor square of `S[[h]]` over `k⟦X⟧`, through which elements
of `S[[h]] ⊗̂ S[[h]]` are compared with series over `S ⊗ S`.

## Main definitions

* `Hadic.FormalSeries.tensorSquare k S`: the canonical algebra map from `S[[h]] ⊗̂ S[[h]]` to
  `(S ⊗ S)[[h]]`.

It is built in two steps, each a definition of this file: `Hadic.FormalSeries.map f` applies an
algebra map to the coefficients of a series, and `Hadic.FormalSeries.tensorLift f g` is the map
out of `S[[h]] ⊗̂ S₂[[h]]` that two algebra maps with commuting values induce, the extension to
the completion of the map out of the tensor product.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace FormalSeries

section Coefficients

variable {S : Type*} [Ring S] {k : Type*} [CommRing k] [Algebra k S]

variable {T : Type*} [Ring T] [Algebra k T]

/-- The algebra map `S[[h]] → T[[h]]` over `k⟦X⟧` that applies an algebra map `f : S → T` to
every coefficient. -/
noncomputable def map (f : S →ₐ[k] T) : FormalSeries S →ₐ[k⟦X⟧] FormalSeries T where
  toRingHom := ((toPowerSeries (S := T)).symm.toRingHom.comp
    (PowerSeries.map f.toRingHom)).comp (toPowerSeries (S := S)).toRingHom
  commutes' := fun r => toPowerSeries.injective (by
    change PowerSeries.map f.toRingHom (PowerSeries.map (algebraMap k S) r) =
      PowerSeries.map (algebraMap k T) r
    ext n
    simp [coeff_map])

/-- The coefficientwise map is Mathlib's map of power series. -/
theorem toPowerSeries_map (f : S →ₐ[k] T) (x : FormalSeries S) :
    toPowerSeries (map f x) = PowerSeries.map f.toRingHom (toPowerSeries x) :=
  rfl

variable {S₂ : Type*} [Ring S₂] [Algebra k S₂]

/-- The algebra map `S[[h]] ⊗̂ S₂[[h]] → T[[h]]` from the completed tensor product over `k⟦X⟧`
induced by two algebra maps `f : S → T` and `g : S₂ → T` whose values commute: it sends
`a ⊗̂ b` to the product of the coefficientwise images of `a` and `b`.  With `T = S ⊗ S₂` and
the two inclusions it is the identification of `S[[h]] ⊗̂ S₂[[h]]` with `(S ⊗ S₂)[[h]]`. -/
noncomputable def tensorLift (f : S →ₐ[k] T) (g : S₂ →ₐ[k] T)
    (hfg : ∀ a b, Commute (f a) (g b)) :
    completedTensor k (FormalSeries S) (FormalSeries S₂) →ₐ[k⟦X⟧] FormalSeries T :=
  completionLift k (Algebra.TensorProduct.lift (map f) (map g) fun a b => by
    change toPowerSeries (map f a) * toPowerSeries (map g b) =
      toPowerSeries (map g b) * toPowerSeries (map f a)
    rw [toPowerSeries_map, toPowerSeries_map]
    ext n
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [coeff_map, Prod.fst_swap, Prod.snd_swap]
    exact (hfg _ _).eq)

end Coefficients

/-- The canonical map from the completed tensor square `S[[h]] ⊗̂ S[[h]]` over `k⟦X⟧` to the
ring `(S ⊗ S)[[h]]` of formal series over the tensor square of `S`, the latter written as the
tensor power indexed by `Fin 2`: the algebra map over `k⟦X⟧` that sends `a ⊗̂ b` to the product
of the series `a`, its coefficients placed in the first tensor factor, and the series `b`, its
coefficients placed in the second tensor factor.

See more: standard textbooks -/
noncomputable def tensorSquare (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k S] :
    completedTensor k (FormalSeries S) (FormalSeries S) →ₐ[k⟦X⟧]
      FormalSeries (⨂[k] (_ : Fin 2), S) :=
  tensorLift (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1) fun a b => by
      rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
      exact Commute.tprod (Pi.mulSingle_commute (f := fun _ : Fin 2 => S)
        (show (0 : Fin 2) ≠ 1 by decide) a b)

end FormalSeries

end Hadic
