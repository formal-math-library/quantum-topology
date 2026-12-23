import Canon.AlgebraicGeometry.AffineGrassmannian.Basic.Sanity
import Canon.AlgebraicGeometry.AffineGrassmannian.IwahoriGroup

/-!
# Tests of the Iwahori group

* An arc lies in the Iwahori group exactly when its value at `t = 0` lies in `B`.
* For `B = G` the Iwahori group is the group of arcs, and a smaller group `B` gives a smaller
  Iwahori group.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra

namespace ComplementaryLemmas.EquivariantCrystal.IwahoriGroupTests

variable {k H HB HN : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing HB]
  [HopfAlgebra k HB] [CommRing HN] [HopfAlgebra k HN]

/-- An arc lies in the Iwahori group exactly when its value at `t = 0` lies in `B`. -/
theorem toLoopGroup_mem_iwahori_iff (q : H →ₐc[k] HB) (R : CommAlgCat.{u} k)
    (a : ArcGroup k H R) : ArcGroup.toLoopGroup k H R a ∈ (iwahori k q).carrier R ↔
      ArcGroup.evalZero k H R a ∈ (Points.comap k q R).range :=
  Subgroup.mem_map_iff_mem (AffineGrassmannianTests.toLoopGroup_injective k H R)

/-- For `B = G` the Iwahori group is the group of arcs, so that its cosets are the affine
Grassmannian. -/
theorem carrier_iwahori_id (R : CommAlgCat.{u} k) :
    (iwahori k (BialgHom.id k H)).carrier R = (ArcGroup.toLoopGroup k H R).range := by
  refine (congrArg (Subgroup.map _) (eq_top_iff.2 fun a _ => ?_)).trans
    (MonoidHom.range_eq_map _).symm
  exact ⟨ArcGroup.evalZero k H R a, rfl⟩

/-- A smaller group `N → B → G` gives a smaller Iwahori group. -/
theorem iwahori_comp_le (q : H →ₐc[k] HB) (r : HB →ₐc[k] HN) (R : CommAlgCat.{u} k) :
    (iwahori k (r.comp q)).carrier R ≤ (iwahori k q).carrier R := by
  refine Subgroup.map_mono fun a ⟨b, hb⟩ => ⟨Points.comap k r R b, hb ▸ rfl⟩

end ComplementaryLemmas.EquivariantCrystal.IwahoriGroupTests

end
