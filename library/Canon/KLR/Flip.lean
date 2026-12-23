import Canon.KLR.Algebra
import Canon.Lemmas.KLR.Basic

/-!
# The flip of diagrams about a horizontal axis

The antiinvolution `ψ` of the Khovanov–Lauda–Rouquier algebra `R(ν)` that flips a diagram
about a horizontal axis. It fixes `1_i` and `x_{a,i}`, sends the crossing `τ_{a,i}` to
`τ_{a,s_a(i)}`, and reverses products.
-/

universe u v

open MulOpposite

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I)

/-- The flipped diagram of a generator of `R(ν)`, as an element of the opposite algebra: `1_i`
and `x_{a,i}` are their own flips, and the flip of `τ_{a,i}` is `τ_{a,s_a(i)}`. -/
noncomputable def flipGen : Gen ν → (KLRAlgebra Q ν)ᵐᵒᵖ
  | Sum3.in₀ i => op (idem Q i)
  | Sum3.in₁ (a, i) => op (dot Q a i)
  | Sum3.in₂ (a, i) => op (cross Q a (i.swap a))

theorem flipGen_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (flipGen Q ν) p = FreeAlgebra.lift k (flipGen Q ν) q := by
  have h1 : flipGen Q ν = genMap (fun i => op (idem Q i)) (fun a => op (dotSum Q a))
      (fun a => op (crossSum Q a)) := by
    funext g
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · rfl
    · simp only [flipGen, genMap]
      rw [← op_mul, idem_mul_dotSum]
    · simp only [flipGen, genMap]
      rw [← op_mul, idem_mul_crossSum]
  rw [h1]
  exact flip_rel Q h

/-- The antiinvolution `ψ` of `R(ν)` that flips a diagram about a horizontal axis: the linear
map that reverses products and is given on the generators by `ψ(1_i) = 1_i`,
`ψ(x_{a,i}) = x_{a,i}` and `ψ(τ_{a,i}) = τ_{a,s_a(i)}`. It is defined as the homomorphism from
`R(ν)` to its opposite algebra with these values.

See more: khovanov-lauda-i p.9 -/
noncomputable def psi : KLRAlgebra Q ν →ₗ[k] KLRAlgebra Q ν :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (lift Q (flipGen Q ν) (flipGen_rel Q ν)).toLinearMap

end KLRAlgebra
