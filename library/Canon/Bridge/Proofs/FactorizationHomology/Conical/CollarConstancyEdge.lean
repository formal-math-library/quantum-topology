/-
The algebra of a collar-gluing sends isotopy equivalences to invertible edges.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarConstancy
import Canon.Bridge.Proofs.FactorizationHomology.Conical.MemberInvertible

/-!
# Local constancy of the algebra of a collar-gluing

The member of the edge of an isotopy equivalence is an invertible edge of singular manifolds, so
the edge of families of `B`-manifolds is invertible.

## Main results

* `BManifold.isInvertibleEdge_map_inclEdge`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  {f : C(Points M, ℝ)}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- The value of the algebra on an inclusion of single subsets lies over the degenerate edge at
`⟨1⟩`. -/
theorem map_inclEdge_mem (hd : IsCollarAlgebra M f T d) {U U' : Set ℝ}
    (hU : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U)
    (hU' : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U') (h : U ⊆ U') :
    ((FactorizationHomology.IntervalOp.inclEdge.{0} hU hU' h).map T).edge ∈
      (fibre (mfldTensor.proj B P) (NFin.pt 1)).obj (op ⦋1⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩
  refine Eq.trans ?_ (congrArg (fun φ : (FactorizationHomology.IntervalOp.{0}
    (Icc (-1 : ℝ) 1)).1 ⟶ NFin.{1} => φ.app (op ⦋1⦌)
      (FactorizationHomology.IntervalOp.inclEdge.{0} hU hU' h).edge) hd.2.1).symm
  exact (ComposableArrows.ext₁ rfl rfl rfl)

/-- The algebra of a collar-gluing sends isotopy equivalences to invertible edges. -/
theorem isInvertibleEdge_map_inclEdge [IsManifoldProperty P] [Quasicategory snglrNerve]
    (hM : IsCollarGluing M f) (hd : IsCollarAlgebra M f T d) (U U' : Set ℝ)
    (h : FactorizationHomology.IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U') :
    IsInvertibleEdge ((FactorizationHomology.IntervalOp.inclEdge.{0} h.isDiscLike_left
      h.isDiscLike_right h.subset).map T) := by
  let z : (fibre (mfldTensor.proj B P) (NFin.pt 1) : SSet.{1}) _⦋1⦌ :=
    ⟨_, map_inclEdge_mem hd h.isDiscLike_left h.isDiscLike_right h.subset⟩
  obtain ⟨x, y, e, he, hinv⟩ := exists_isInvertibleEdge_member_collarAlgebra hM hd h
    (isOverPt_base (forgetOn B P) z.2)
  refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_underlying_of_member
    (Edge.mk' z) he hinv).map (fibre (mfldTensor.proj B P) (NFin.pt 1)).ι)
  rfl

end BManifold

end
