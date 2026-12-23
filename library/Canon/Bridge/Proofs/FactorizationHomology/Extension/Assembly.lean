/-
Factorization homology functors with prescribed values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.DiskRestriction
import Canon.Lemmas.PrOperad.Cells
import Canon.PrTensor.OperadObject

/-!
# Factorization homology with prescribed values

* `toUnderlying_app_vertex`: the value of the map of prescribed values at a surface.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor DiskFunctor LinearStructure

variable {k : Type w} [CommRing k]

/-- The value of the map of coherent functors at a surface. -/
theorem toUnderlying_app_vertex
    (L : LinearData k (Surface.{w + 1} false) (Surface.continuous_comp.{w + 1} false))
    (M : Surface.{w + 1} false) :
    ((L.toUnderlying (Surface.forget.{w + 1} false)).app (op ⦋0⦌) (Mfld2Op.vertex M)).1 =
      PrOp.pt (L.value M) :=
  (PrOp.vertex_family _).symm.trans (congrArg PrOp.vertex rfl)

variable {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
  (Surface.IsDiskUnion false)} {L : F.LinearStructure k}

end FactorizationHomology.Bridge

end
