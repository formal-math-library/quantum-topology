import Canon.AlgebraicTopology.KTheory.Basic
import Canon.AlgebraicTopology.KTheory.Reduced

open Bundle.ComplexVectorBundle

namespace Bundle

variable {X : Type*} [TopologicalSpace X]

/-- The *dimension homomorphism* `d : Vect(X) → ℕ` of a based space `(X, x₀)`: it sends
`[ξ]` to the complex dimension `dim_ℂ ξ_{x₀}` of the fibre over the basepoint. That is the
dimension of the restriction of `ξ` to the component of `x₀`. It is well defined on isomorphism
classes and additive under Whitney sum.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
noncomputable def Vect.dimension (x₀ : X) : Vect X →+ ℕ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle X => Module.finrank ℂ (ξ.E x₀))
    fun _ _ ⟨h, _, _⟩ => (h x₀).finrank_eq
  map_zero' := by
    show Module.finrank ℂ ((trivial 0 : ComplexVectorBundle X).E x₀) = 0
    exact Module.finrank_fin_fun ℂ
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => by
    have fin : ∀ ζ : ComplexVectorBundle X, Module.Finite ℂ (ζ.E x₀) := fun ζ => by
      obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ζ.locallyTrivial x₀
      exact Module.Finite.equiv (LinearEquiv.ofLinearMap (φ x₀) (ψ x₀)
        (LinearMap.ext (h₂ x₀ hx)) (LinearMap.ext (h₁ x₀ hx))).symm
    have := fin ξ
    have := fin η
    show Module.finrank ℂ (ξ.E x₀ × η.E x₀) =
      Module.finrank ℂ (ξ.E x₀) + Module.finrank ℂ (η.E x₀)
    exact Module.finrank_prod

/-- The *dimension homomorphism* `d : K(X) → ℤ` of a based space `(X, x₀)`: the additive
extension of `Vect.dimension x₀` to the Grothendieck group `K(X) = G(Vect(X))`, so
`d([ξ] − [η]) = dim ξ_{x₀} − dim η_{x₀}`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
noncomputable def ComplexKTheory.dimension (x₀ : X) : ComplexKTheory X →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift ((Nat.castAddMonoidHom ℤ).comp (Vect.dimension x₀))

/-- `d[ξ] = dim_ℂ ξ_{x₀}` on the class of a bundle.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
@[simp]
theorem Vect.dimension_mk (x₀ : X) (ξ : ComplexVectorBundle X) :
    Vect.dimension x₀ (Vect.mk ξ) = Module.finrank ℂ (ξ.E x₀) :=
  rfl

/-- `d` on `K(X)` restricts to `d` on `Vect(X)` along `Vect(X) → K(X)`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
@[simp]
theorem ComplexKTheory.dimension_of (x₀ : X) (a : Vect X) :
    ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of a) =
      (Vect.dimension x₀ a : ℤ) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    ((Nat.castAddMonoidHom ℤ).comp (Vect.dimension x₀))) a

end Bundle
