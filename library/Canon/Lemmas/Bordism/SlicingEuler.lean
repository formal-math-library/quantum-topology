/-
The Euler characteristic of a two-dimensional bordism, read off a Morse decomposition.
-/
import Canon.Lemmas.Bordism.CylinderSlicing

/-!
# The Euler characteristic of a Morse decomposition

Let `s` be a slicing of a Morse function adapted to a two-dimensional bordism `W` with `p`
incoming and `q` outgoing circles.  The operator of the slicing for the Frobenius algebra `ℚ`
with `ε 1 = 2` and `Δ 1 = ½ • 1 ⊗ 1` is the state sum of `W`, which multiplies the tensor
`1 ⊗ ⋯ ⊗ 1` by `2` to the number of components minus the sum of their genera minus `q`.
Comparing with the factors of the slabs gives the Euler characteristic of the surface in terms
of the critical points: the slabs with a critical point of index `0` or `2`, minus the slabs
with a critical point of index `1`, are `∑ (2 - 2 g) - p - q`, the sum over the components of
`W` with their genera `g`.

## Main results

* `BordismB.AdaptedMorseFunction.Slicing.sum_closedCount_add_add_sum_genus`: caps, splittings and
  genera.
* `BordismB.AdaptedMorseFunction.Slicing.card_index_zero_add_card_index_two_sub`: the Euler
  characteristic of a Morse decomposition.
* `BordismB.AdaptedMorseFunction.Slicing.card_index_zero_add_card_index_two_sub_of_connected`:
  the same for a connected bordism.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function PiTensorProduct

noncomputable section

namespace BordismB

namespace AdaptedMorseFunction.Slicing

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- **Caps, splittings and genera.**  In a slicing of a Morse function adapted to a
two-dimensional bordism, the number of caps, plus the number of outgoing circles, plus the sum of
the genera of the components, is the number of components plus the number of slabs in which a
circle splits in two: the operator of the slicing for the Frobenius algebra `ℚ` with `ε 1 = 2`
and `Δ 1 = ½ • 1 ⊗ 1` is the state sum of the bordism. -/
theorem sum_closedCount_add_add_sum_genus :
    ∑ i, s.closedCount i + q + ∑ c : ConnectedComponents W.carrier, genus W c =
      Fintype.card (ConnectedComponents W.carrier) + ∑ i, s.splitCount i := by
  classical
  let u : Unit → ℚˣ := fun _ => Units.mk0 2 two_ne_zero
  let inst : Coalgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.coalgebra u
  have hfrob : FrobeniusAlgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.frobeniusAlgebra u
  have hone : (Pi.single () (1 : ℚ) : Unit → ℚ) = 1 := by
    ext
    simp
  have hcounit : ∀ r : ℚ, @CoalgebraStruct.counit ℚ (Unit → ℚ) _ _ _ inst.toCoalgebraStruct
      (r • (1 : Unit → ℚ)) = 2 * r := by
    intro r
    change Frobenius.Diagonal.counit u (r • (1 : Unit → ℚ)) = 2 * r
    rw [Frobenius.Diagonal.counit_apply]
    simp [u]
  have hcomul : @CoalgebraStruct.comul ℚ (Unit → ℚ) _ _ _ inst.toCoalgebraStruct 1 =
      (2⁻¹ : ℚ) • ((1 : Unit → ℚ) ⊗ₜ[ℚ] (1 : Unit → ℚ)) := by
    change Frobenius.Diagonal.comul u 1 = _
    rw [Frobenius.Diagonal.comul_apply]
    simp [u, hone]
  have hhandle : FrobeniusAlgebra.handleElement ℚ (Unit → ℚ) = (2⁻¹ : ℚ) • (1 : Unit → ℚ) := by
    unfold FrobeniusAlgebra.handleElement
    rw [hcomul, map_smul, LinearMap.mul'_apply, one_mul]
  have hre : ∀ {ι ι' : Type} (e : ι ≃ ι'),
      reindex ℚ (fun _ : ι => (Unit → ℚ)) e (tprod ℚ fun _ => 1) = tprod ℚ fun _ => 1 :=
    fun e => reindex_tprod e _
  have h1 := s.morseOperator_tprod_one ℚ (Unit → ℚ) hcomul
  rw [morseOperator_eq_stateSumMap genusData ℚ (Unit → ℚ) s] at h1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [hre, LinearEquiv.symm_apply_eq, map_smul, hre] at h1
  have h2 := FrobeniusAlgebra.counitPow_mul_stateSum ℚ (Unit → ℚ) W.compIn W.compOut
    (genusData.genus W) (fun _ => 1) (fun _ => 1)
  have hone' : (tprod ℚ fun _ : ConnectedComponents N.carrier => (1 : Unit → ℚ)) = 1 := rfl
  have h1' : FrobeniusAlgebra.stateSum ℚ (Unit → ℚ) W.compIn W.compOut (genusData.genus W)
      (tprod ℚ fun _ => 1) = _ := h1
  have hc1 : @CoalgebraStruct.counit ℚ (Unit → ℚ) _ _ _ inst.toCoalgebraStruct 1 = 2 := by
    have := hcounit 1
    rwa [one_smul, mul_one] at this
  rw [h1', hone', one_mul, map_smul, ← hone', FrobeniusAlgebra.counitPow_tprod,
    FrobeniusAlgebra.cospanForm] at h2
  simp only [Finset.prod_const_one, mul_one, hhandle, smul_pow, one_pow, hcounit, hc1,
    Finset.prod_const, Finset.card_univ, smul_eq_mul] at h2
  have hq : Fintype.card (ConnectedComponents N.carrier) = q := by
    rw [← Fintype.card_congr oout, Fintype.card_fin]
  have hg : ∀ c, genusData.genus W c = genus W c := fun c => rfl
  simp only [hg] at h2
  rw [hq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum,
    inv_pow, inv_pow] at h2
  have h3 : (2 : ℚ) ^ (∑ i, s.closedCount i + q + ∑ c : ConnectedComponents W.carrier,
      genus W c) = 2 ^ (Fintype.card (ConnectedComponents W.carrier) + ∑ i, s.splitCount i) := by
    have hne1 : (2 : ℚ) ^ (∑ i, s.splitCount i) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne2 : (2 : ℚ) ^ (∑ c : ConnectedComponents W.carrier, genus W c) ≠ 0 :=
      pow_ne_zero _ two_ne_zero
    rw [pow_add, pow_add, pow_add]
    field_simp at h2
    linarith
  exact pow_right_injective₀ (by norm_num) (by norm_num) h3

/-- **A slab without critical point.**  If the Morse function has no critical point, no
component of a slab is closed off by a cap, no circle splits, and the two levels of the slab have
the same number of circles. -/
theorem closedCount_eq_zero_of_forall_not_isNondegenerateCriticalPoint
    (hno : ∀ x, ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    s.closedCount i = 0 ∧ s.splitCount i = 0 ∧ s.count i.succ = s.count i.castSucc := by
  by_cases hW : Nonempty W.carrier
  · obtain ⟨x⟩ := hW
    have htriv := f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint hno
    have h1 : s.slabs = 1 := by
      rcases s.existsUnique_critical i with ⟨y, ⟨hy, -⟩, -⟩ | ⟨h, -⟩
      · exact absurd (f.nondegenerate y hy) (hno y)
      · exact h
    have hi0 : i.castSucc = 0 := by
      ext
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_zero]
      omega
    have hi1 : i.succ = Fin.last s.slabs := by
      ext
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_last]
      omega
    have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
    have hE : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x
        (cylinder BordismB.circle) := by
      rw [hi0, hi1, s.level_zero, s.level_last]
      exact ⟨f.mem_Icc x, htriv x (f.mem_Icc x), fun y hy _ => htriv y hy⟩
    have h2 := splitCount_add_one_of_isElementaryBetween hE
    have h3 := s.count_succ_add_card i hE
    rw [card_connectedComponents_circle] at h2 h3
    exact ⟨closedCount_eq_zero_of_isElementaryBetween hE, by omega, by omega⟩
  · have hcount : ∀ j, s.count j = 0 := fun j => by
      by_contra hj
      obtain ⟨y, -⟩ := s.nonempty_circle j ⟨0, Nat.pos_of_ne_zero hj⟩
      exact hW ⟨y⟩
    have hin : range (s.incoming i) = ∅ := by
      rw [range_eq_empty_iff]
      exact ⟨fun d => absurd d.isLt (by have := hcount i.castSucc; omega)⟩
    refine ⟨?_, ?_, by rw [hcount, hcount]⟩
    · rw [closedCount, hin, empty_sdiff, ncard_empty]
    · have := hcount i.succ
      unfold splitCount
      omega

open Classical in
/-- **The Euler characteristic of a Morse decomposition.**  In a slicing of a Morse function
adapted to a two-dimensional bordism with `p` incoming and `q` outgoing circles, the number of
slabs with a critical point of index `0` or `2`, minus the number of slabs with a critical point
of index `1`, is the sum of `2 - 2 g` over the components, `g` the genus of the component, minus
`p + q`: the Euler characteristic of the surface. -/
theorem card_index_zero_add_card_index_two_sub :
    (Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0} : ℤ) +
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2} -
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1} =
    ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ)) - p - q := by
  have htel := s.sum_count_succ_sub_count
  have hsum : (∑ i, (s.closedCount i : ℤ)) + q + ∑ c : ConnectedComponents W.carrier,
      (genus W c : ℤ) = Fintype.card (ConnectedComponents W.carrier) +
        ∑ i, (s.splitCount i : ℤ) := by
    exact_mod_cast s.sum_closedCount_add_add_sum_genus
  have hrhs : ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ)) =
      2 * Fintype.card (ConnectedComponents W.carrier) -
        2 * ∑ c : ConnectedComponents W.carrier, (genus W c : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum]
    simp
    ring
  rw [hrhs]
  by_cases hc : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x
  · choose k hk hcase using fun i => s.exists_morseIndex_slab hc i
    have hcard : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} =
        ∑ i : Fin s.slabs, if k i = j then 1 else 0 := by
      intro j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hj : k i = j
      · rw [if_pos hj, if_pos ((hk i j).2 hj.symm)]
      · rw [if_neg hj, if_neg fun h => hj ((hk i j).1 h).symm]
    have hslab : ∀ i, ((if k i = 0 then 1 else 0 : ℤ) + (if k i = 2 then 1 else 0) -
        (if k i = 1 then 1 else 0)) =
        ((s.count i.succ : ℤ) - s.count i.castSucc) +
          2 * ((s.closedCount i : ℤ) - s.splitCount i) := by
      intro i
      rcases hcase i with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ <;>
      · rw [h0, h2, h3]
        norm_num
        omega
    have hfinal : (∑ i, (if k i = 0 then 1 else 0 : ℤ)) + ∑ i, (if k i = 2 then 1 else 0 : ℤ) -
        ∑ i, (if k i = 1 then 1 else 0 : ℤ) =
        ((q : ℤ) - p) + 2 * (∑ i, (s.closedCount i : ℤ) - ∑ i, (s.splitCount i : ℤ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i _ => hslab i, Finset.sum_add_distrib, htel, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hcard 0, hcard 2, hcard 1]
    push_cast
    linarith
  · have hno : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} = 0 := by
      intro j
      have : IsEmpty {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} :=
        ⟨fun ⟨_, x, hx, _, _⟩ => hc ⟨x, f.nondegenerate x hx⟩⟩
      exact Nat.card_of_isEmpty
    have htriv := fun i => s.closedCount_eq_zero_of_forall_not_isNondegenerateCriticalPoint
      (fun x hx => hc ⟨x, hx⟩) i
    have h1 : ∑ i, (s.closedCount i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).1]; rfl
    have h2 : ∑ i, (s.splitCount i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).2.1]; rfl
    have h3 : ∑ i : Fin s.slabs, ((s.count i.succ : ℤ) - s.count i.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).2.2, sub_self]
    rw [hno 0, hno 2, hno 1]
    push_cast
    linarith

open Classical in
/-- **The Euler characteristic of a Morse decomposition of a connected surface.**  In a slicing
of a Morse function adapted to a connected two-dimensional bordism of genus `g` with `p` incoming
and `q` outgoing circles, the number of slabs with a critical point of index `0` or `2`, minus
the number of slabs with a critical point of index `1`, is `2 - 2 g - p - q`. -/
theorem card_index_zero_add_card_index_two_sub_of_connected [ConnectedSpace W.carrier]
    (x : W.carrier) :
    (Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0} : ℤ) +
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2} -
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1} =
    2 - 2 * (genus W (ConnectedComponents.mk x) : ℤ) - p - q := by
  rw [s.card_index_zero_add_card_index_two_sub]
  have : Unique (ConnectedComponents W.carrier) :=
    { default := ConnectedComponents.mk x
      uniq := fun c => Subsingleton.elim _ _ }
  rw [Fintype.sum_unique, Subsingleton.elim (default : ConnectedComponents W.carrier)
    (ConnectedComponents.mk x)]

end AdaptedMorseFunction.Slicing

end BordismB
