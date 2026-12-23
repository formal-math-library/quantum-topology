/-
Splittings of the middle standard forms of tensor products of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalNets
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# Splittings of middle standard forms

A comparison of whiskers with tensor products rests on a splitting of the middle standard form of
a tensor product of nets into those of the factors. It must respect both actions, be natural in
isomorphisms of nets and respect the exchange, the reassociation and the removal of the trivial
net. It need not respect the cones: the splitting for which gap units of tensor products are
tensor products of gap units differs from the one of the cones by a symmetry of the centre.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.MiddleSplitting`: such a splitting.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

/-- A splitting of the middle standard forms of tensor products of nets, compatible with both
actions, with isomorphisms of nets and with the constraints. -/
structure MiddleSplitting (O : Operations) where
  /-- The splitting. -/
  iso (N N' : FiniteNet) : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ]
    HilbertTensor (O.middle N).space (O.middle N').space
  /-- It respects both actions. -/
  isTensorSplit (N N' : FiniteNet) :
    IsTensorSplit ((N.tensorProduct N').iso gluingInterval) (iso N N')
  /-- Canonical unitaries over tensor products of isomorphisms of nets are tensor products of
  canonical unitaries. -/
  natural {N N' P P' : FiniteNet} (α : N ⟶ P) (β : N' ⟶ P')
    {W₁ : (O.middle N).space ≃ₗᵢ[ℂ] (O.middle P).space}
    {W₂ : (O.middle N').space ≃ₗᵢ[ℂ] (O.middle P').space}
    {W : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ] (O.middle (P.tensor P')).space} :
    IsCanonicalUnitary (O.middle N) (O.middle P) (α.hom gluingInterval) W₁ →
      IsCanonicalUnitary (O.middle N') (O.middle P') (β.hom gluingInterval) W₂ →
      IsCanonicalUnitary (O.middle (N.tensor N')) (O.middle (P.tensor P'))
        ((FiniteNet.tensorMap α β).hom gluingInterval) W →
      ∀ v, iso P P' (W v) = map (W₁.toContinuousLinearEquiv : _ →L[ℂ] (O.middle P).space)
        (W₂.toContinuousLinearEquiv : _ →L[ℂ] (O.middle P').space) (iso N N' v)
  /-- The canonical unitary over an exchange exchanges the factors. -/
  exchange {N N' : FiniteNet} {χ : N.tensor N' ⟶ N'.tensor N} (hχ : χ = FiniteNet.exchange N N')
    {W : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ] (O.middle (N'.tensor N)).space}
    (hW : IsCanonicalUnitary (O.middle (N.tensor N')) (O.middle (N'.tensor N))
      (χ.hom gluingInterval) W) (a : (O.middle N).space) (b : (O.middle N').space) :
    W ((iso N N').symm (tensorVector a b)) = (iso N' N).symm (tensorVector b a)
  /-- The canonical unitary over a reassociation moves the brackets. -/
  reassociation {N N' N'' : FiniteNet}
    {χ : (N.tensor N').tensor N'' ⟶ N.tensor (N'.tensor N'')}
    (hχ : χ = FiniteNet.reassociation N N' N'')
    {W : (O.middle ((N.tensor N').tensor N'')).space ≃ₗᵢ[ℂ]
      (O.middle (N.tensor (N'.tensor N''))).space}
    (hW : IsCanonicalUnitary (O.middle ((N.tensor N').tensor N''))
      (O.middle (N.tensor (N'.tensor N''))) (χ.hom gluingInterval) W)
    (a : (O.middle N).space) (b : (O.middle N').space) (d : (O.middle N'').space) :
    W ((iso (N.tensor N') N'').symm (tensorVector ((iso N N').symm (tensorVector a b)) d)) =
      (iso N (N'.tensor N'')).symm (tensorVector a ((iso N' N'').symm (tensorVector b d)))
  /-- The unit vector of the trivial net. -/
  unit : (O.middle FiniteNet.trivial).space
  /-- It has norm one. -/
  norm_unit : ‖unit‖ = 1
  /-- It spans the line. -/
  span_unit : ∀ v : (O.middle FiniteNet.trivial).space, ∃ r : ℂ, v = r • unit
  /-- The canonical unitary over the removal of the trivial net removes the unit vector. -/
  removal {N : FiniteNet} {χ : N.tensor FiniteNet.trivial ⟶ N} (hχ : χ = FiniteNet.removal N)
    {W : (O.middle (N.tensor FiniteNet.trivial)).space ≃ₗᵢ[ℂ] (O.middle N).space}
    (hW : IsCanonicalUnitary (O.middle (N.tensor FiniteNet.trivial)) (O.middle N)
      (χ.hom gluingInterval) W) (a : (O.middle N).space) :
    W ((iso N FiniteNet.trivial).symm (tensorVector a unit)) = a

end Operations

end FieldTheoryResults.ConformalNets
