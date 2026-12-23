/-
Tensor products of finite conformal nets, defects and sectors.
-/
import Canon.ConformalNet.SectorTensor
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Tensor products of nets, defects and sectors

Nets and defects are tensored objectwise, by the spatial tensor product of von Neumann algebras, and
sectors by the tensor product of Hilbert spaces. These products are determined up to the unique
isomorphisms that keep the factors; here one is chosen for every two nets, defects and sectors.
`TensorStructure` builds the three symmetric monoidal categories from such a choice.

## Main definitions

* `FieldTheoryResults.ConformalNets.SpatialTensor`: tensor products of nets, defects and sectors.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Tensor products of finite conformal nets, of defects and of sectors. Nets and defects are
tensored objectwise, by the spatial tensor product of von Neumann algebras, and sectors by the
tensor product of Hilbert spaces. These are the tensor products of objects alone; the symmetric
monoidal categories with these products are given by `NetTensor`, `DefectTensor` and `SectorTensor`.

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-iv p.8
See more: bdh-conformal-nets-iv p.9
Convention: these are the products on objects alone; `NetTensor`, `DefectTensor` and `SectorTensor` are the symmetric monoidal structures that they determine; a tensor product is determined up to the unique isomorphism that keeps the factors, so one is chosen for every two nets, defects and sectors. -/
structure SpatialTensor where
  /-- The tensor product of two nets. -/
  net (A B : FiniteNet) : FiniteNet
  /-- On every interval it is the spatial tensor product. -/
  product₀ (A B : FiniteNet) : Net.TensorProduct A.net B.net (net A B).net
  /-- The tensor product of two defects, between the tensor products of their nets. -/
  defect (X Y : DefectObj) : Defect (net X.src Y.src) (net X.tgt Y.tgt)
  /-- On every bicoloured interval it is the spatial tensor product. -/
  product₁ (X Y : DefectObj) : BicolouredNet.TensorProduct (product₀ X.src Y.src)
    (product₀ X.tgt Y.tgt) X.defect.net Y.defect.net (defect X Y).net
  /-- The tensor product of two sectors, between the tensor products of their defects. -/
  sector (H K : SectorObj) : DefectSector (defect ⟨H.src, H.tgt, H.upper⟩ ⟨K.src, K.tgt, K.upper⟩)
    (defect ⟨H.src, H.tgt, H.lower⟩ ⟨K.src, K.tgt, K.lower⟩)
  /-- Its space is the tensor product of Hilbert spaces. -/
  space (H K : SectorObj) :
    (sector H K).sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.sector.space K.sector.sector.space
  /-- The algebras act on the two factors. -/
  isTensor (H K : SectorObj) :
    ConformalNet.Sector.IsTensor (product₁ ⟨H.src, H.tgt, H.upper⟩ ⟨K.src, K.tgt, K.upper⟩)
      (product₁ ⟨H.src, H.tgt, H.lower⟩ ⟨K.src, K.tgt, K.lower⟩) H.sector.sector K.sector.sector
      (sector H K).sector (space H K)

end FieldTheoryResults.ConformalNets
