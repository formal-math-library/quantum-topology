/-
Composites with restricted identity bimodule categories on the right.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ReverseComposite

/-!
# Restriction on the right as a composite

* `BraidedDualizability.TensBridge.nonempty_composite_restrictRight_regular`: a bimodule
  category composed with the bimodule category of a functor read backwards is its restriction.
-/

universe u

open CategoryTheory PrTensor

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- `M` composed with the right restricted identity bimodule category is the restriction
of `M`. -/
theorem nonempty_composite_restrictRight_regular (G : E.carrier ⥤ D.carrier) [G.Monoidal]
    (hG : IsCocontinuousLinear k G) (M : BimodCatB C D) :
    Nonempty (BimodCatB.Composite M (restrictRight G hG (BimodCatB.regular D))
      (restrictRight G hG M)) := by
  obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := reverseFunctor G) (hF := hG)
    (reverse M)
  exact nonempty_composite_reverse c

end BraidedDualizability.TensBridge
