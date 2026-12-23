/-
A cosimplicial space with a point of a stage that does not lift to the next one.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Obstruction
import Canon.Lemmas.Brouwer.Convex
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The skeleta of the simplices

The `m`-skeleta of the simplices form a cosimplicial space. The identities of the simplices of
dimension at most `m` are a point of its `m`-th total space. This point does not lift to the next
total space, because no simplex retracts to its boundary.

## Main definitions

* `ComplementaryLemmas.simplexSkeleton`: the cosimplicial space of the `m`-skeleta of the simplices.
* `ComplementaryLemmas.skeletonPoint`: the point of its `m`-th total space.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas

/-- The cosimplicial space of the `m`-skeleta of the simplices `Δⁿ`: the points with at most `m + 1`
coordinates different from zero. -/
def simplexSkeleton (m : ℕ) : CosimplicialObject TopCat.{0} where
  obj n := TopCat.of {z : stdSimplex ℝ (Fin (n.len + 1)) // {i | z i ≠ 0}.ncard ≤ m + 1}
  map g := TopCat.ofHom ⟨fun z => ⟨stdSimplex.map g.toOrderHom z.1, by
      refine le_trans (Set.ncard_le_ncard (t := g.toOrderHom '' {i | z.1 i ≠ 0}) fun j hj => ?_)
        ((Set.ncard_image_le (Set.toFinite _)).trans z.2)
      by_contra h
      refine hj ?_
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun i hi => by_contra fun hi' =>
        h ⟨i, hi', (Finset.mem_filter.1 hi).2⟩⟩,
    ((stdSimplex.continuous_map _).comp continuous_subtype_val).subtype_mk _⟩
  map_id n := TopCat.ext fun z => Subtype.ext (stdSimplex.map_id_apply z.1)
  map_comp f g := TopCat.ext fun z => Subtype.ext
    (stdSimplex.map_comp_apply f.toOrderHom g.toOrderHom z.1).symm

/-- The identities of the simplices of dimension at most `m`, as a point of the `m`-th total space. -/
def skeletonPoint (m : ℕ) : TotFamily (simplexSkeleton m) (m + 1 : ℕ) :=
  ⟨fun k => ⟨fun z => ⟨z, by
      refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact Nat.cast_lt.1 k.2⟩, continuous_id.subtype_mk _⟩, fun _ _ _ _ => rfl⟩

/-- The identities of the simplices of dimension at most `m` do not extend to the simplex of dimension
`m + 1`: their obstruction is not null-homotopic. -/
theorem not_nullhomotopic_obstruction_skeletonPoint (m : ℕ) :
    ¬ (TotFamily.obstruction (skeletonPoint m)).Nullhomotopic := by
  rw [← exists_extension_iff]
  rintro ⟨g, hg⟩
  have hface (z : stdSimplex ℝ (Fin (m + 1 + 1))) (i) (hi : z i = 0) : (g z).1 = z := by
    obtain ⟨w, rfl⟩ : ∃ w, stdSimplex.map i.succAbove w = z :=
      ⟨_, map_succAbove_removeCoordinate i z hi⟩
    exact congrArg Subtype.val ((hg ⟨_, i, hi⟩).trans
      (TotFamily.obstruction_face (skeletonPoint m) i w))
  have hzero (z) : ∃ i, (g z).1 i = 0 := by
    by_contra! h
    have h₁ := (g z).2
    rw [show {i | (g z).1 i ≠ 0} = Set.univ from Set.eq_univ_of_forall h, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h₁
    exact absurd h₁ (by simp)
  let K : Set (Fin (m + 1 + 1) → ℝ) := stdSimplex ℝ (Fin (m + 1 + 1))
  open Classical in
  let F (x : Fin (m + 1 + 1) → ℝ) : Fin (m + 1 + 1) → ℝ :=
    if h : x ∈ K then (g ⟨x, h⟩).1.1 ∘ finRotate (m + 1 + 1) else 0
  have hF (x : K) : F x.1 = (g x).1.1 ∘ finRotate (m + 1 + 1) := dif_pos x.2
  obtain ⟨x, hx, h⟩ := KashaevVolumeConjecture.exists_fixedPoint_of_convex (K := K) (F := F)
    (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _) ⟨_, (stdSimplex.vertex 0).2⟩ (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun x => (hF x).symm
      exact continuous_pi fun i => (continuous_coordinate (finRotate _ i)).comp
        (continuous_subtype_val.comp g.continuous)) fun x hx => by
      rw [hF ⟨x, hx⟩]
      exact ⟨fun i => (g ⟨x, hx⟩).1.2.1 _, (Equiv.sum_comp (finRotate _) (g ⟨x, hx⟩).1.1).trans
        (g ⟨x, hx⟩).1.2.2⟩
  rw [hF ⟨x, hx⟩] at h
  obtain ⟨i, hi⟩ := hzero ⟨x, hx⟩
  have hj : x ((finRotate _).symm i) = 0 := by
    rw [← h]
    exact (congrArg (g ⟨x, hx⟩).1.1 (Equiv.apply_symm_apply _ _)).trans hi
  rw [show (g ⟨x, hx⟩).1.1 = x from congrArg Subtype.val (hface ⟨x, hx⟩ _ hj)] at h
  have hc (k : Fin (m + 1 + 1)) : x k = x 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← Fin.coeSucc_eq_succ, ← finRotate_apply]
      exact congrFun h k.castSucc
  have hs : ∑ k, x k = 1 := hx.2
  rw [Finset.sum_eq_zero fun k _ => (hc k).trans ((hc _).symm.trans hj)] at hs
  exact zero_ne_one hs

end ComplementaryLemmas
