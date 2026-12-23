import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.FurtherTheorems.NormalTangles.Proofs.ConstantFamilies
import Canon.FurtherTheorems.NormalTangles.Proofs.FrameClass
import Canon.FurtherTheorems.NormalTangles.Proofs.NotFree

/-!
# Tangles with trivialised normal bundles are not free on an object

For `k ≥ 1` the tangles of dimension `n` in `ℝ^(k+n)` with trivialised normal bundles do not form
the free `k`-monoidal higher category with duals on any of their objects. In dimension zero a point
has two framings up to homotopy. In positive dimension the space of frames has cohomology in a
positive degree. So there is a family of cocycles over this space that is not constant. But if the
tangles were free on an object, then all families of `k`-endomorphisms over the space of frames
would be constant in the constant higher category on an Eilenberg–MacLane space.

## Main results

* `FurtherTheorems.NormalTangles.not_isFreeKMonoidalWithDualsOn_normallyFramed`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherTangle TangleGeneral.Labels

universe u

namespace FurtherTheorems.NormalTangles

/-- A constant higher category has adjoints, because its morphisms are identities. -/
theorem hasAdjoints_const (N : ℕ) (K : SSet.{u}) :
    HasAdjoints (NUpleSimplicialSpace.const N K) := fun j _ _ f =>
  let Y := (NUpleSimplicialSpace.const N K).cells j
  have h : AdmitsAdjoints.IsAdjointPair Y f f := exists_simplex_edges_degenerateSimplex Y f
    (unitCounitCell_degenerateSimplex (Y := Y) f) 1 2 2 3
  ⟨⟨f, h⟩, f, h⟩

/-- **Tangles with trivialised normal bundles are not free on an object.** For `k ≥ 1` the tangles
of dimension `n` in `ℝ^(k+n)` with frames of their normal spaces do not form the free `k`-monoidal
higher category with duals on any of their objects. -/
theorem not_isFreeKMonoidalWithDualsOn_normallyFramed {k n : ℕ} (hk : 0 < k)
    (a : (normallyFramed k n).obj (op (cellIndex (k + n) k)) _⦋0⦌) :
    ¬ IsFreeKMonoidalWithDualsOn.{u} (n := n) (k := k) (emptyLabelled _) a := fun h => by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact not_isFreeKMonoidalWithDualsOn_normallyFramed_zero hk a h
  obtain ⟨m, f, hf⟩ := exists_map_frames_cocycleSpace
    (E := EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (c := 0 + k) (by omega) (by simp; omega)
  let K := SSet.cocycleSpace (ZMod 2) (m + 1 + k)
  have : SSet.KanComplex K := SSet.cocycleSpace.kanComplex _ _
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} K
  obtain ⟨y, hy⟩ := exists_mk_eq_const_of_pointedMapSpace hn
    (isCompleteNFoldSegal_const_of_kanComplex (k + n) K) (hasAdjoints_const _ K)
    (exists_isWeakEquivalence_kEnd_const (ZMod 2) k n (m + 1))
    (exists_isWeakEquivalence_of_isFree (C := NUpleSimplicialSpace.const (k + n) K) h
      (isCompleteNFoldSegal_const_of_kanComplex (k + n) (SSet.uliftFunctor.{u, 0}.obj K))
      (hasAdjoints_const _ (SSet.uliftFunctor.{u, 0}.obj K)) _) f
  exact hf y hy

end FurtherTheorems.NormalTangles
