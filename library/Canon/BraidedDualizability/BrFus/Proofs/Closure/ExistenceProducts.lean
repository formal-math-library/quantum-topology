import Canon.BraidedDualizability.Base.Proofs.CenteredProduct
import Canon.PrTensor.SubBrTens

/-!
# Products in a sub-4-category

Two cells of one level of a sub-4-category of `BrTens` have a product in it, over any products
of their sources and targets: products exist, and the sub-4-category is closed under them.
-/

universe u

namespace BraidedDualizability.Closure

open PrTensor

variable {k : Type u} [Field k] (S : SubBrTens k)

/-- Two objects of a sub-4-category have a product in it. -/
theorem exists_obj_product (X Y : BrTensCat k) (hX : S.obj X) (hY : S.obj Y) :
    ∃ P, S.obj P ∧ Nonempty (BrTensCat.Product X Y P) := by
  obtain ⟨P, ⟨T⟩⟩ := exists_brProduct X Y
  exact ⟨P, S.obj_product T hX hY, ⟨T⟩⟩

variable {X Y X' Y' XX YY : BrTensCat k}

/-- Two 1-morphisms of a sub-4-category have a product in it, over any products of their sources
and targets. -/
theorem exists_one_product (PX : BrTensCat.Product X X' XX) (PY : BrTensCat.Product Y Y' YY)
    (C : CentralAlg X Y) (C' : CentralAlg X' Y') (hC : S.one C) (hC' : S.one C') :
    ∃ E : CentralAlg XX YY, S.one E ∧ Nonempty (CentralAlg.Product C C' PX PY E) := by
  obtain ⟨E, ⟨P⟩⟩ := exists_algProduct PX PY C C'
  exact ⟨E, S.one_product P hC hC', ⟨P⟩⟩

/-- Two 2-morphisms of a sub-4-category have a product in it, over any products of their sources
and targets. -/
theorem exists_two_product {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'}
    {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
    (PC : CentralAlg.Product C C' PX PY CC) (PD : CentralAlg.Product D D' PX PY DD)
    (M : CenteredBimod C D) (M' : CenteredBimod C' D') (hM : S.two M) (hM' : S.two M') :
    ∃ Q : CenteredBimod CC DD, S.two Q ∧ Nonempty (CenteredBimod.Product M M' PC PD Q) := by
  obtain ⟨Q, ⟨P⟩⟩ := exists_centeredProduct PC PD M M'
  exact ⟨Q, S.two_product P hM hM', ⟨P⟩⟩

end BraidedDualizability.Closure
