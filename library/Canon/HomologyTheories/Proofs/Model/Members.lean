/-
Transformations of symmetric monoidal functors on manifolds that are invertible at the members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.FactorizationHomology.Models.OpenDisks

/-!
# Invertibility at the members of a family

Let `h` be a transformation over finite pointed sets between two symmetric monoidal functors on
finitary manifolds.  The morphism from a family to each of its members is coCartesian, so both
functors send it to coCartesian edges, and `h` is invertible at the family as soon as it is
invertible at the members.

* `HomologyTheories.exists_isCoCartesianEdge_member`: the coCartesian edge to a member.
* `HomologyTheories.isEquivalenceEdge_track_vertex`: invertibility at the members gives
  invertibility at the family.
* `HomologyTheories.isEquivalenceEdge_track_of_edge`: invertibility passes along coCartesian
  edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- A family has, for every index `i`, a coCartesian edge to its member of index `i` over the map
of pointed sets that keeps only `i`. -/
theorem exists_isCoCartesianEdge_member (v : (MfldOp.{u} n) _⦋0⦌)
    (i : Fin (MfldOp.family v).1) :
    ∃ r : (MfldOp.{u} n) _⦋1⦌, (MfldOp.{u} n).δ 1 r = v ∧
      (MfldOp.proj n).app _ r = (NFin.rho (MfldOp.family v).1 i).edge ∧
      IsCoCartesianEdge (MfldOp.proj n) r ∧
      (MfldOp.{u} n).δ 0 r = MfldOp.pt ((MfldOp.family v).2 i) :=
  ⟨_, (MfldOp.δ_one_ofNerve_app_mk₁ _).trans (MfldOp.ofNerve_app_family v),
    MfldOp.proj_app_memberHom (MfldOp.family v) rfl i,
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
      (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (MfldOp.proj n) (fun _ _ => rfl) _
      (MfldOp.Fam.isStrictlyCoCartesian_memberHom _ _),
    (MfldOp.δ_zero_ofNerve_app_mk₁ _).trans
      (MfldOp.ofNerve_app_family (MfldOp.pt ((MfldOp.family v).2 i)))⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : MfldOp.{u} n ⟶ V} {h : MfldOp.{u} n ⊗ Δ[1] ⟶ V}
  (hF : IsSymMonFunctor (MfldOp.proj n) q F) (hG : IsSymMonFunctor (MfldOp.proj n) q G)
  (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n)

include hF hG h₀ h₁ hb

/-- A transformation between symmetric monoidal functors on finitary manifolds that is
invertible at the members of a family is invertible at the family. -/
theorem isEquivalenceEdge_track_vertex (v : (MfldOp.{u} n) _⦋0⦌)
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt ((MfldOp.family v).2 i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h v)) := by
  refine isEquivalenceEdge_track_of_forall_rho hb v (MfldOp.proj_app_vertex v) fun i => ?_
  obtain ⟨r, hr₁, hrp, hrc, hr₀⟩ := exists_isCoCartesianEdge_member v i
  exact ⟨r, hr₁, hrp, h₀.symm ▸ hF.2 _ hrc, h₁.symm ▸ hG.2 _ hrc,
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) hr₀.symm) (H i)⟩

/-- A transformation between symmetric monoidal functors on finitary manifolds that is
invertible at the start of a coCartesian edge is invertible at its end. -/
theorem isEquivalenceEdge_track_of_edge {a : (MfldOp.{u} n) _⦋1⦌}
    (ha : IsCoCartesianEdge (MfldOp.proj n) a)
    (H : IsEquivalenceEdge_o (Edge.mk' (track h ((MfldOp.{u} n).δ 1 a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h ((MfldOp.{u} n).δ 0 a))) :=
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  isEquivalenceEdge_track_of_isCoCartesianEdge hq.isCoCartesianFibration.1 hb a
    (h₀.symm ▸ hF.2 _ ha) (h₁.symm ▸ hG.2 _ ha) H

end HomologyTheories

end
