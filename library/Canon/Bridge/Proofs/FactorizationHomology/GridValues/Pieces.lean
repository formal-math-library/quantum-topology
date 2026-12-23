/-
The parts of a framed bordism over open sets, in the thickened manifold of its restriction.
-/
import Canon.Bordism.Higher.ChiralValue
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.OpenPiece
import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismManifold

/-!
# Pieces of framed bordisms

A vertex of a level of the framed bordisms restricts to a framed family of bordisms over the
point, which has a thickened framed submanifold of some `ℝ^r × ℝ^n`. The part of the vertex over
a set of `ℝ^n` is the part of this submanifold over it, with the same vectors; over an open set it
is the framed manifold of that open subset.

## Main results

* `HigherBord.PBordFrGamma.pieceGraph_eq`
* `HigherBord.PBordFrGamma.pieceManifold_eq_openPiece`
-/

open CategoryTheory Opposite Simplicial FactorizationHomology

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The framed submanifold of the restriction of a vertex to the topological simplex. -/
noncomputable abbrev restrictedManifold
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :=
  (FramedTuple.toOfDim (a := ⦋0⦌) x).family.isBordismFamily_total.thickenedManifold
    (FramedTuple.toOfDim (a := ⦋0⦌) x).str

/-- The part of a framed bordism over a set is that of the submanifold of its restriction. -/
theorem pieceGraph_eq (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (B : Set (Fin n → ℝ)) :
    pieceGraph x B = {g | ∃ (p : (restrictedManifold x).carrier) (w : Fin n → ℝ),
      p.1.2 ∈ B ∧ g = (toInf _ n p.1,
        toInf _ n (∑ i, w i • (restrictedManifold x).vec p i), w)} := by
  have hS : ∀ s : ExtSimplex 0, stdIncl 0 Canon.Bordism.point₀ = s := fun s ↦
    Subsingleton.elim _ _
  have hincl : ∀ v, toInf _ n v =
      Canon.Bordism.inclLinear n
        (FramedTuple.toOfDim (a := ⦋0⦌) x).family.isBordismFamily_total.ambientDim v := fun v ↦
    (inclLinear_eq v).symm
  have hvec : ∀ (p : (restrictedManifold x).carrier) (w : Fin n → ℝ) h,
      toInf _ n (∑ i, w i • (restrictedManifold x).vec p i) =
        ∑ i, w i • (FramedTuple.toFamily x).vecAt
          (p := (((toInf _ n p.1).1, p.1.2), stdIncl 0 Canon.Bordism.point₀)) h i := by
    intro p w h
    rw [hincl, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    refine congrArg (w i • ·) ?_
    refine ((FramedTuple.toOfDim (a := ⦋0⦌) x).family.isBordismFamily_total.inclLinear_vec
      _ p i).trans ?_
    exact congrArg (fun q ↦ (FramedTuple.toFamily x).2.vec q i)
      (Subtype.ext (Prod.ext (hincl p.1).symm rfl))
  have htotal : ∀ e : Canon.Bordism.Ambient n, (e, Canon.Bordism.point₀) ∈
      (FramedTuple.toOfDim (a := ⦋0⦌) x).family.total ↔
        (e, stdIncl 0 Canon.Bordism.point₀) ∈ (FramedTuple.toFamily x).1.total := fun e ↦
    Set.ext_iff.1 ((FramedTuple.toFamily x).1.total_pull (stdIncl 0)) (e, Canon.Bordism.point₀)
  ext g
  constructor
  · rintro ⟨⟨⟨⟨y, t, s⟩, u⟩, e⟩, hz, hzB, rfl⟩
    obtain ⟨hq, hw⟩ := (FramedTuple.mem_graph_iff x).1 hz
    obtain rfl : s = stdIncl 0 Canon.Bordism.point₀ := (hS s).symm
    have hmem : ((y, t), Canon.Bordism.point₀) ∈
        (FramedTuple.toOfDim (a := ⦋0⦌) x).family.total := by
      refine (htotal _).2 ?_
      exact Set.mem_iUnion.2 ⟨0, hq⟩
    obtain ⟨v, hv, hvy⟩ :=
      (FramedTuple.toOfDim (a := ⦋0⦌) x).family.isBordismFamily_total.image_points.symm.subset
        (show (y, t) ∈ Canon.Bordism.fibre (FramedTuple.toOfDim (a := ⦋0⦌) x).family.total
          Canon.Bordism.point₀ from hmem)
    have hy : toInf _ n v = (y, t) := (hincl v).trans hvy
    obtain rfl : y = (toInf _ n v).1 := (congrArg Prod.fst hy).symm
    obtain rfl : t = v.2 := (congrArg Prod.snd hy).symm
    refine ⟨⟨v, hv⟩, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from e.2), hzB,
      Prod.ext rfl (Prod.ext ?_ rfl)⟩
    exact hw.trans (hvec ⟨v, hv⟩ _ _).symm
  · rintro ⟨p, w, hpB, rfl⟩
    have hq : (((toInf _ n p.1).1, p.1.2), stdIncl 0 Canon.Bordism.point₀) ∈
        (FramedTuple.toFamily x).1.part 0 := by
      have h := (htotal _).1 p.2
      rw [← hincl] at h
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hβ
    refine ⟨((((toInf _ n p.1).1, p.1.2, stdIncl 0 Canon.Bordism.point₀),
      toInf _ n (∑ i, w i • (restrictedManifold x).vec p i)),
      ⟨PUnit.unit, WithLp.toLp 2 w⟩), ?_, hpB, rfl⟩
    exact (FramedTuple.mem_graph_iff x).2 ⟨hq, hvec p w _⟩

/-- The part of a framed bordism over an open set is the open piece of the submanifold of its
restriction over it, in its own coordinates. -/
theorem pieceManifold_eq_openPiece (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {B : Set (Fin n → ℝ)} (hB : IsOpen B) :
    pieceManifold x hB = (restrictedManifold x).openPiece (ContinuousLinearMap.id ℝ _)
      Function.injective_id ⟨{p | p.1.2 ∈ B},
        hB.preimage (continuous_snd.comp continuous_subtype_val)⟩ := by
  refine FramedManifold.ext ?_
  show pieceGraph x B = _
  rw [pieceGraph_eq]
  ext g
  constructor
  · rintro ⟨p, w, hp, rfl⟩
    exact ⟨⟨p.1, p, hp, rfl⟩, w, Prod.ext rfl (Prod.ext
      (congrArg (toInf _ n) ((restrictedManifold x).frameMap_apply p w).symm) rfl)⟩
  · rintro ⟨⟨_, p, hp, rfl⟩, w, rfl⟩
    exact ⟨p, w, hp, Prod.ext rfl (Prod.ext
      (congrArg (toInf _ n) ((restrictedManifold x).frameMap_apply p w)) rfl)⟩

end PBordFrGamma

end HigherBord
