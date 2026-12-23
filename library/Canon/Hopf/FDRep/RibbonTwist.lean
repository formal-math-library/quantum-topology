/-
The ribbon structure on the finite-dimensional representations of a ribbon Hopf algebra.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.MirrorRibbon
import Canon.TensorCat.Ribbon

/-!
# The ribbon twist of a ribbon Hopf algebra

Let `A` be a Hopf algebra over a field `k` with a universal R-matrix `R`, so that the monoidal
category `Hopf.FDRep k A` is braided by `R` (`Hopf.FDRep.braidedCategory`).  A ribbon element
`v` for `R` makes this braided category a ribbon category: the automorphism of the identity
functor that acts on every representation as `v⁻¹` is a twist for the braiding of `R` and is
compatible with duals.

## Main definitions

* `Hopf.FDRep.ribbonTwist hv`: the ribbon structure of a ribbon element, a twist `θ` together
  with the balancing axiom and the compatibility with duals; `(Hopf.FDRep.ribbonTwist hv).1`
  is `θ`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The braided structure on the finite-dimensional representations of a ribbon Hopf algebra
`(A, R, v)`: the braiding of its universal R-matrix `R`. -/
@[reducible]
noncomputable def ribbonBraiding (hv : IsRibbonElement k R v) : BraidedCategory (FDRep k A) :=
  braidedCategory hv.toIsUniversalRMatrix

/-- The ribbon structure of the category of finite-dimensional representations of a ribbon
Hopf algebra `(A, R, v)`, the category being braided by `R` (`Hopf.FDRep.braidedCategory`)
and having the duals of the antipode: the automorphism `θ` of the identity functor whose
component at a representation `M` is the action of `v⁻¹`, the inverse of the ribbon element,
on `M`, together with the two laws that make it a ribbon structure (`TensorCat.IsRibbon`), the
balancing axiom `θ_{M ⊗ N} = (θ_M ⊗ θ_N) ∘ c_{N,M} ∘ c_{M,N}` and `(θ_M)^* = θ_{M^*}`.  The
twist itself is the first component.

Convention: with `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`, as in `Hopf.IsRibbonElement`, it is the action of `v⁻¹` that satisfies the balancing axiom for the braiding given by `R`; the ribbon element itself represents a negative twist and acts as `θ⁻¹`.

See more: egno-tensor-categories p.238
See more: egno-tensor-categories p.233
See more: egno-tensor-categories p.238
See more: snyder-tingley-half-twist p.8 -/
noncomputable def ribbonTwist (hv : IsRibbonElement k R v) :
    {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A) //
      @TensorCat.IsRibbon (FDRep k A) _ _ (ribbonBraiding hv) _ θ} :=
  ⟨NatIso.ofComponents (twistIso hv) fun f => hom_ext (f.2 (Ring.inverse v)).symm,
    fun M N => hom_ext (hv.tensorRep_inverse M.ρ N.ρ),
    fun M => hom_ext ((rightAdjointMate_val _).trans (hv.dualRep_inverse M.ρ).symm)⟩

end FDRep

end Hopf
