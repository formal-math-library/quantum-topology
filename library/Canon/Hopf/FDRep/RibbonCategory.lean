/-
The ribbon category of finite-dimensional representations of a ribbon Hopf algebra.
-/
import Canon.Hopf.FDRep.RibbonTwist

/-!
# The ribbon category of a ribbon Hopf algebra

Let `(A, R, v)` be a ribbon Hopf algebra over a field `k`: a Hopf algebra `A` with a universal
R-matrix `R` and a ribbon element `v` for `R`.  The category `Hopf.FDRep k A` of its
finite-dimensional representations is monoidal, `A` acting on a tensor product through the
coproduct, and has duals, `A` acting on a dual space through the antipode.  The R-matrix braids
this category and the ribbon element twists it; together these make it a ribbon category.

## Main definitions

* `Hopf.FDRep.ribbonCategory hv`: the braiding of `R` and the twist of `v`, with the laws of a
  ribbon category.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The ribbon category of the finite-dimensional representations of a ribbon Hopf algebra
`(A, R, v)` over a field `k`: the data that make `Hopf.FDRep k A` a ribbon category.  Its
objects are the finite-dimensional left `A`-modules and its morphisms the `A`-linear maps; the
tensor product is that of vector spaces, `A` acting through the coproduct, with unit object
`k`, on which `A` acts through the counit (`Hopf.FDRep.monoidalCategory`); the dual of `M` is
the dual space, `A` acting through the antipode, with evaluation `φ ⊗ m ↦ φ m` on `M* ⊗ M`
and coevaluation `1 ↦ ∑ bᵢ ⊗ bᵢ*` for a basis `bᵢ` of `M` and its dual basis.  The first
component is the pair of the braiding `c_{M,N} : M ⊗ N → N ⊗ M`, the action of `R` on `M ⊗ N`
followed by the flip (`Hopf.FDRep.braidedCategory`), and of the twist `θ`, with `θ_M` the
action of `v⁻¹` on `M` (`Hopf.FDRep.ribbonTwist`); the second component is the laws of a ribbon
category for them (`TensorCat.IsRibbon`), the balancing axiom
`θ_{M ⊗ N} = (θ_M ⊗ θ_N) ∘ c_{N,M} ∘ c_{M,N}` and `(θ_M)^* = θ_{M^*}`.

Convention: the twist is the action of the inverse of the ribbon element, since `Hopf.IsRibbonElement` asks for `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`; the duals are Mathlib's right duals, which Etingof, Gelaki, Nikshych and Ostrik call left duals.

See more: egno-tensor-categories p.238
See more: egno-tensor-categories p.238 -/
noncomputable def ribbonCategory (hv : IsRibbonElement k R v) :
    {c : BraidedCategory (FDRep k A) × (𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) //
      @TensorCat.IsRibbon (FDRep k A) _ _ c.1 _ c.2} :=
  ⟨(braidedCategory hv.toIsUniversalRMatrix,
      NatIso.ofComponents (twistIso hv) fun f => hom_ext (f.2 (Ring.inverse v)).symm),
    fun M N => hom_ext (hv.tensorRep_inverse M.ρ N.ρ),
    fun M => hom_ext ((rightAdjointMate_val _).trans (hv.dualRep_inverse M.ρ).symm)⟩

end FDRep

end Hopf
