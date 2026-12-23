import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity

noncomputable section
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
universe u v
noncomputable section
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace QuantizationSanity

namespace QuantizationSanity

/-- Outside the source's setting (the source takes `k` a field;
here `k` is any commutative ring): over `ℤ`, which is not a field, every Lie algebra `g` has a
quasi-Hopf QUE algebra structure on `U(g)⟦h⟧`, with associator `Φ = 1`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_exists_off_field (g : Type v) [LieRing g] [LieAlgebra ℤ g] :
    ¬ IsField ℤ ∧ ∃ A : QuasiHopfQUEAlgebra ℤ g,
      A.assoc = seriesConst (Algebra.linearMap ℤ _) := by
  refine ⟨fun h => ?_, exists_quasiHopfQUE_undeformed ℤ g⟩
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ℤ)) two_ne_zero
  omega

end QuantizationSanity

end QuantizationSanity
end
end
