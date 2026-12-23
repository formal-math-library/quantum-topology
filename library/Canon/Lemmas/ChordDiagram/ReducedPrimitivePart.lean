/-
The coproduct of an unframed chord diagram and the primitive part.
-/
import Canon.ChordDiagram.Primitive
import Canon.Lemmas.ChordDiagram.ReducedBialgebra
import Canon.Lemmas.ChordDiagram.UnitCounit
import Canon.Lemmas.RingTheory.GradedPrimitiveSplitting

/-!
# The coproduct of unframed chord diagrams and their primitive part

The bialgebra of unframed chord diagrams on a circle is cocommutative, and the coproduct of a
class of positive degree is `x ⊗ 1 + 1 ⊗ x` plus tensors of classes of positive degrees. The
primitive part of a degree is where nothing is added.

## Main results

* `ChordDiagram.comul_sub_mem_posTensor`: the coproduct up to tensors of positive degrees.
* `ChordDiagram.mem_primitivePart`: the elements of the primitive part by their coproduct.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The coproduct of unframed chord diagrams on a circle is cocommutative. -/
instance ReducedSpace.instIsCocomm : Coalgebra.IsCocomm R (ReducedSpace R 1) where
  comm_comp_comul := LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
    show TensorProduct.comm R _ _ (ReducedSpace.comul R 1 (Space.toReduced R 1 a)) =
      ReducedSpace.comul R 1 (Space.toReduced R 1 a)
    rw [ReducedSpace.comul_toReduced]
    conv_rhs => rw [← ChordDiagram.comm_comul R a]
    induction ChordDiagram.comul R 1 a using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, hp, hq]

/-- The class of a diagram without chords is the unit. -/
theorem ReducedSpace.of_eq_one_of_order_eq_zero {D : OnCircles 1} (h : D.order = 0) :
    ReducedSpace.of R D = 1 := by
  rw [(OnCircles.order_eq_zero_iff_eq_mk_empty D).1 h, ReducedSpace.one_eq_of]

/-- In positive degree the coproduct of a class is `x ⊗ 1 + 1 ⊗ x` up to tensors of classes of
positive degrees. -/
theorem comul_sub_mem_posTensor {K : Type*} [Field K] (n : ℕ) (hn : 1 ≤ n)
    (x : ReducedSpace K 1) (hx : x ∈ ReducedSpace.degree K 1 n) :
    Coalgebra.comul (R := K) x - x ⊗ₜ[K] 1 - 1 ⊗ₜ[K] x
      ∈ Bialgebra.posTensor (ReducedSpace.degree K 1) 2 n := by
  set 𝒜 := ReducedSpace.degree K 1 with h𝒜
  refine (Submodule.span_le (p := (Bialgebra.posTensor 𝒜 2 n).comap
    (ReducedSpace.comul K 1 - (TensorProduct.mk K _ _).flip 1 - TensorProduct.mk K _ _ 1))).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  set S := (flat w).toFinset with hS
  have hcard : S.card = n := by
    rw [hS, ← OnCircles.order_mk_eq_card hw]
    exact hD
  show ReducedSpace.comul K 1 (ReducedSpace.of K (OnCircles.mk w hw))
      - ReducedSpace.of K (OnCircles.mk w hw) ⊗ₜ[K] 1
      - 1 ⊗ₜ[K] ReducedSpace.of K (OnCircles.mk w hw) ∈ Bialgebra.posTensor 𝒜 2 n
  rw [← Space.toReduced_of, ReducedSpace.comul_toReduced, comul_of_mk K hw, map_sum,
    Space.toReduced_of]
  simp only [TensorProduct.map_tmul, Space.toReduced_of]
  rw [← Finset.sum_erase_add S.powerset _ (Finset.empty_mem_powerset S),
    ← Finset.sum_erase_add (S.powerset.erase ∅) _ (Finset.mem_erase.2
      ⟨fun h => by rw [← hcard, h, Finset.card_empty] at hn; omega, Finset.mem_powerset_self S⟩)]
  have hfull : ReducedSpace.of K (OnCircles.mk (restrict w S) (hw.restrict S))
      = ReducedSpace.of K (OnCircles.mk w hw) := by
    congr 2
    exact restrict_toFinset_flat w
  have hnone : ∀ J : Finset ℕ, J = ∅ →
      ReducedSpace.of K (OnCircles.mk (restrict w J) (hw.restrict J)) = 1 := fun J hJ =>
    ReducedSpace.of_eq_one_of_order_eq_zero K (by
      rw [OnCircles.order_mk_restrict hw (hJ ▸ Finset.empty_subset _), hJ, Finset.card_empty])
  rw [hfull, hnone (S \ S) (Finset.sdiff_self S), hnone ∅ rfl]
  simp only [Finset.sdiff_empty, ← hS, hfull]
  rw [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun J hJ => ?_
  obtain ⟨hJS, hJ0, hJ⟩ := by simpa [Finset.mem_erase, Finset.mem_powerset] using hJ
  have h1 : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ0)
  have h2 : J.card < n := hcard ▸ Finset.card_lt_card (hJ.ssubset_of_ne hJS)
  have hd : ∀ J' ⊆ S, 1 ≤ J'.card →
      ReducedSpace.of K (OnCircles.mk (restrict w J') (hw.restrict J'))
        ∈ Bialgebra.posPower 𝒜 1 J'.card := fun J' hJ' hc => by
    have h := ReducedSpace.of_mem_degree K (OnCircles.mk (restrict w J') (hw.restrict J'))
    rw [OnCircles.order_mk_restrict hw hJ'] at h
    rwa [Bialgebra.posPower_one 𝒜 hc]
  have hc : (S \ J).card = n - J.card := by rw [Finset.card_sdiff_of_subset hJ, hcard]
  exact Submodule.subset_span ⟨1, 1, J.card, (S \ J).card, _, _, le_rfl, le_rfl, le_rfl,
    by omega, hd J hJ h1, hd _ Finset.sdiff_subset (by omega), rfl⟩

/-- The primitive part consists of the elements of the degree with coproduct `x ⊗ 1 + 1 ⊗ x`. -/
theorem mem_primitivePart {n : ℕ} {x : ReducedSpace R 1} :
    x ∈ ReducedSpace.primitivePart R n ↔ x ∈ ReducedSpace.degree R 1 n ∧
      Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x := by
  rw [ReducedSpace.primitivePart, Submodule.mem_inf, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [sub_sub, sub_eq_zero]
  rfl

end ChordDiagram

end
