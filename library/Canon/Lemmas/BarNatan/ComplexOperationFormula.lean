import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# The formula for the operation of a planar arc diagram on complexes

The complex `D(Ω₁, …, Ω_d)` that a planar arc diagram `D` makes of formal complexes of cobordisms
is given by the formula for a tensor product of complexes.

## Main results

* `BarNatan.PlanarArcDiagram.complexOp_X_apply`: the summands in degree `r` are the values of the
  diagram at all choices of one summand from every complex, in degrees whose sum is `r`.
* `BarNatan.PlanarArcDiagram.complexOp_d_apply`: the differential is the signed sum, over the
  holes, of the diagram applied to the differential in one hole and to identities in the others.
-/

open CategoryTheory

namespace BarNatan

namespace PlanarArcDiagram

variable {d k : ℕ} {ks : Fin d → ℕ}

/-- **The chain objects of `D(Ω₁, …, Ω_d)`**: a summand in degree `r` chooses in every hole `i` a
degree and a summand of `Ω i` in this degree, so that the degrees have the sum `r`, and it is the
diagram applied to the chosen summands. -/
theorem complexOp_X_apply (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧
      ((D.complexOp Ω).obj.X r).X x = (D.toArcDiagram.coblOp D.planar).obj
        fun i => ((Ω i).obj.X (x.1 i).1).X (x.1 i).2 :=
  ⟨x.2, rfl⟩

/-- **The differential of `D(Ω₁, …, Ω_d)`**: its entry from the summand of the choices `x`, in the
degrees `r₁, …, r_d`, to the summand of the choices `y` is the sum, over the holes `i`, of
`(-1) ^ (r₁ + ⋯ + r_{i-1})` times the diagram applied to the entry of the differential of `Ω i` in
the hole `i` and to the entries of the identities in the other holes. -/
theorem complexOp_d_apply (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι)
    (y : ((D.complexOp Ω).obj.X (r + 1)).ι) :
    ((D.complexOp Ω).obj.d r (r + 1) : Mat_.Hom _ _) x y =
      ∑ i, (-1 : ℤ) ^ (∑ l with l < i, ((x.1 l).1 : ℤ)).natAbs •
        (D.toArcDiagram.coblOp D.planar).map (Function.update
          (fun l => (𝟙 (flatObj (Ω l).obj (nonzeroDegrees (Ω l))) : Mat_.Hom _ _) (x.1 l) (y.1 l))
          i ((Ω i).obj.d (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2)) :=
  (operationComplex_d_apply (D.toArcDiagram.isSlotAdditive_coblOp D.planar)
    (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r (r + 1) x y).trans
    (operationEntry_eq_sum_update _ _ _ _ _)

end PlanarArcDiagram

end BarNatan
