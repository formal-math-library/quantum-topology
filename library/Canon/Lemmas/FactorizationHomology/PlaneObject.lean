/-
The distinguished object of the plane.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.InsertionCells

/-!
# The distinguished object of the plane

Factorization homology with coefficients in `A` has the value `A` at the plane, where the empty
surface is the unit object.

## Main results

* `FactorizationHomology.sendsEmptyTo_plane`: the unit object.
* `FactorizationHomology.eq_of_isDistinguishedObject_plane`: it is the distinguished object.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat PrTensor

namespace FactorizationHomology

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The empty surface in the plane is the unit object. -/
theorem sendsEmptyTo_plane (h : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ) :
    SendsEmptyTo 𝔽 (Surface.plane.{w + 1} false) A (𝟙_ A.carrier) := by
  obtain ⟨-, -, -, -, hu, -⟩ := h
  refine Eq.trans (congrArg (𝔽.app _) ?_) hu
  exact (OperadicNerve.edge_eq_edge_ofEmpty (congrArg (Sigma.mk 0) (funext fun i => i.elim0))
    Disk2Op.unitMap.toHom).symm

/-- The value at the plane with its distinguished object is `A` with its unit object. -/
theorem eq_of_isDistinguishedObject_plane
    (h : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ) {M : Pr.{w, w, w + 1} k}
    {O : M.carrier} (hO : IsDistinguishedObject 𝔽 (Surface.plane.{w + 1} false) M O) :
    (⟨M, O⟩ : Σ M : Pr.{w, w, w + 1} k, M.carrier) = ⟨A, 𝟙_ A.carrier⟩ := by
  have hu := sendsEmptyTo_plane h
  obtain rfl : A = M := PrOp.pt_injective (hu.app_pt.symm.trans hO.2.app_pt)
  obtain rfl : 𝟙_ A.carrier = O :=
    congrArg PrOp.Fam.Hom.toObj (PrOp.edge_injective (hu.symm.trans hO.2))
  rfl

end FactorizationHomology
