/-
The complexity `χ₋` of a surface in finitely many open and closed parts.
-/
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeCompact

/-!
# Complexity of a finite family of parts

The pieces of a surface with a complexity are connected, so disjoint open and closed parts share
them out, and a surface cut into such parts has the sum of their complexities.

## Main results

* `FarFloer.exists_hasChiMinus_parts`: the parts have complexities with sum at most that of the
  surface.
* `FarFloer.hasChiMinus_sum`: the sum of the complexities of the parts is that of the surface.
-/

open Set Function Topology

namespace FarFloer

variable {S ι : Type*} [TopologicalSpace S] [Fintype ι]

/-- Pairwise disjoint open and closed parts of a surface of complexity `c` have complexities with
sum at most `c`. -/
theorem exists_hasChiMinus_parts {c : ℕ} (h : Surface.HasChiMinus S c) (A : ι → Set S)
    (hA : ∀ i, IsClopen (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ a : ι → ℕ, (∀ i, Surface.HasChiMinus (A i) (a i)) ∧ ∑ i, a i ≤ c := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have hconn : ∀ j, IsConnected (C j) := fun j =>
    isConnected_iff_connectedSpace.2 (htype j).connectedSpace
  let J : ι → Finset (Fin k) := fun i => Finset.univ.filter fun j => (C j ∩ A i).Nonempty
  have hJ : ∀ i j, j ∈ J i ↔ (C j ∩ A i).Nonempty := fun i j => by simp [J]
  refine ⟨fun i => ∑ j ∈ J i, Surface.chiMinusOfType (g j) (n j), fun i => ?_, ?_⟩
  · have hsub : ∀ j : J i, C j ⊆ A i := fun j =>
      (hconn j).isPreconnected.subset_isClopen (hA i) ((hJ i j).1 j.2)
    show Surface.HasChiMinus (A i) (∑ j ∈ J i, Surface.chiMinusOfType (g j) (n j))
    rw [← Finset.sum_coe_sort]
    refine Surface.hasChiMinus_of_fintype (fun j : J i => Subtype.val ⁻¹' C j) (fun j => g j)
      (fun j => n j) (fun j => (hopen j).preimage continuous_subtype_val)
      (fun p q hpq => (hdisj (Subtype.coe_injective.ne hpq)).preimage _)
      (eq_univ_of_forall fun x => ?_) fun j => (htype j).of_homeomorph ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ (x : S)))
      exact mem_iUnion.2 ⟨⟨j, (hJ i j).2 ⟨x, hj, x.2⟩⟩, hj⟩
    · exact
        { toFun := fun x => ⟨⟨x.1, hsub j x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
  · rw [← Finset.sum_biUnion fun p _ q _ hpq => Finset.disjoint_left.2 fun j hp hq => ?_]
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    obtain ⟨x, hx, hxq⟩ := (hJ q j).1 hq
    exact disjoint_left.1 (hd hpq)
      ((hconn j).isPreconnected.subset_isClopen (hA p) ((hJ p j).1 hp) hx) hxq

/-- A surface cut into finitely many open parts with complexities has the sum as complexity. -/
theorem hasChiMinus_sum (A : ι → Set S) (hA : ∀ i, IsOpen (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hcover : ⋃ i, A i = univ) {a : ι → ℕ}
    (ha : ∀ i, Surface.HasChiMinus (A i) (a i)) : Surface.HasChiMinus S (∑ i, a i) := by
  choose k C g n hopen hdisj hC htype hsum using ha
  have hinj : ∀ i, IsOpenEmbedding (Subtype.val : A i → S) := fun i =>
    (hA i).isOpenEmbedding_subtypeVal
  have h := Surface.hasChiMinus_of_fintype (S := S) (fun p : Σ i, Fin (k i) =>
      Subtype.val '' C p.1 p.2) (fun p => g p.1 p.2) (fun p => n p.1 p.2)
    (fun p => (hinj _).isOpenMap _ (hopen _ _)) (fun p q hpq => ?_)
    (eq_univ_of_forall fun x => ?_) fun p =>
      (htype p.1 p.2).of_homeomorph ((hinj _).isEmbedding.homeomorphImage _)
  · rwa [show ∑ p : Σ i, Fin (k i), Surface.chiMinusOfType (g p.1 p.2) (n p.1 p.2) =
      ∑ i, a i from (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => (hsum i).symm)]
      at h
  · obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    by_cases hi : i = i'
    · subst hi
      cases Subtype.ext hyx
      exact disjoint_left.1 (hdisj i fun h => hpq (congrArg (Sigma.mk i) h)) hx hy
    · exact disjoint_left.1 (hd hi) x.2 (hyx ▸ y.2)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.ge (mem_univ x))
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((hC i).ge (mem_univ (⟨x, hi⟩ : A i)))
    exact mem_iUnion.2 ⟨⟨i, j⟩, _, hj, rfl⟩

end FarFloer
