import Canon.Lemmas.Cluster.SymplecticDouble

/-!
# The torus of a feed is not the whole symplectic double

A coordinate `B_k` of the torus of a feed whose exchange matrix has a nonzero entry in the row
`k` is not a Laurent polynomial in the coordinates of the torus reached by the mutation in the
direction `k`: there it is the quotient `(B_k⁺ + X_k * B_k⁻) / (B_k * (1 + X_k))`, and the
numerator does not vanish where `X_k = -1`.  Hence `B_k` is not a function on the symplectic
double.

## Main results

* `Cluster.Feed.exists_generic_point_step`: the coordinates of the torus reached by one
  mutation can be specialised to the coordinate functions of the torus of the feed.
* `Cluster.Feed.coordB_not_mem_chartRing_step`: the coordinate `B_k` is not a function on the
  torus reached by the mutation in the direction `k`.
* `Cluster.Feed.coordB_not_mem_doubleRing`: the coordinate `B_k` is not a function on the
  symplectic double.
-/

namespace Cluster.Feed

open MvPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The torus reached by one mutation in a direction `k` has a point with values in the field
of rational functions whose coordinates are the coordinate functions of the torus of the feed:
a ring homomorphism from its ring of functions that takes the coordinates `B_i` and `X_i` of
this torus to the coordinate functions `B_i` and `X_i` of the torus of the feed.  It is the
substitution of the mutation back. -/
theorem exists_generic_point_step (f : Feed I) (k : I) :
    ∃ τ : chartRing (doubleChart f [k]).2 →+* DoubleField I,
      (∀ i, τ (chartRing.coordB _ i) = (doubleChart f []).2.1 i) ∧
        ∀ i, τ (chartRing.coordX _ i) = (doubleChart f []).2.2 i := by
  obtain ⟨S₁, θ₁, hv₁, hloc₁⟩ := exists_hasValue_local (K := ℚ) fun _ : I ⊕ I => 1
  have hB₁ : ∀ i, HasValue θ₁ ((doubleChart f []).2.1 i)
      (((fun _ => 1, fun _ => 1) : (I → ℚ) × (I → ℚ)).1 i) := fun i => hv₁ (Sum.inl i)
  have hX₁ : ∀ i, HasValue θ₁ ((doubleChart f []).2.2 i)
      (((fun _ => 1, fun _ => 1) : (I → ℚ) × (I → ℚ)).2 i) := fun i => hv₁ (Sum.inr i)
  have hdiag : matrixMutation id f.ε k k k = 0 := by
    rw [matrixMutation_of_eq id f.ε k k k (Or.inl rfl)]
    exact neg_eq_zero.2 (doubleChart_diag f [] k)
  have hpv := hasValue_doubleMutation hloc₁ (matrixMutation id f.ε k) k hB₁ hX₁ one_ne_zero
    one_ne_zero (by norm_num)
  have hpos := doubleMutation_pos (matrixMutation id f.ε k) k
    (p := ((fun _ => 1, fun _ => 1) : (I → ℚ) × (I → ℚ))) (fun _ => one_pos) fun _ => one_pos
  have hinv : doubleMutation f.ε k
      (doubleMutation (matrixMutation id f.ε k) k (doubleChart f []).2) =
        (doubleChart f []).2 := by
    have h := doubleMutation_doubleMutation (matrixMutation id f.ε k) k hdiag
      (doubleChart f []).2 ((hB₁ k).ne_zero one_ne_zero) ((hX₁ k).ne_zero one_ne_zero)
      ((HasValue.one.add (hX₁ k)).ne_zero (by norm_num))
      (HasValue.ne_zero ((HasValue.prod _ fun j _ => (hB₁ j).pow _).add
        ((hX₁ k).mul (HasValue.prod _ fun j _ => (hB₁ j).pow _)))
        (add_pos (Finset.prod_pos fun j _ => pow_pos one_pos _)
          (mul_pos one_pos (Finset.prod_pos fun j _ => pow_pos one_pos _))).ne')
    rwa [matrixMutation_matrixMutation] at h
  obtain ⟨S, θ, h⟩ := exists_point_along f
    (doubleMutation (matrixMutation id f.ε k) k (doubleChart f []).2)
  have hnil : ∀ i,
      (doubleMutation (matrixMutation id f.ε k) k (doubleChart f []).2).1 i ≠ 0 ∧
        (doubleMutation (matrixMutation id f.ε k) k (doubleChart f []).2).2 i ≠ 0 := fun i =>
    ⟨(hpv.1 i).ne_zero (hpos.1 i).ne', (hpv.2 i).ne_zero (hpos.2 i).ne'⟩
  obtain ⟨hle, hB, hX⟩ := h [k]
    (fun u j hu => by
      rcases List.suffix_cons_iff.1 hu with e | e
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact (HasValue.one.add (hpv.2 j)).ne_zero (add_pos one_pos (hpos.2 j)).ne'
      · exact absurd (List.suffix_nil.1 e) (List.cons_ne_nil j u))
    (fun u hu i => by
      rcases List.suffix_cons_iff.1 hu with rfl | e
      · rw [chartPoint_cons, chartPoint_nil]
        change (doubleMutation f.ε k _).1 i ≠ 0 ∧ (doubleMutation f.ε k _).2 i ≠ 0
        rw [hinv]
        exact ⟨(hB₁ i).ne_zero one_ne_zero, (hX₁ i).ne_zero one_ne_zero⟩
      · rw [List.suffix_nil.1 e]
        exact hnil i)
  refine ⟨θ.comp (Subring.inclusion hle), fun i => ?_, fun i => ?_⟩
  · rw [RingHom.comp_apply, hB i, chartPoint_cons, chartPoint_nil]
    exact congrFun (congrArg Prod.fst hinv) i
  · rw [RingHom.comp_apply, hX i, chartPoint_cons, chartPoint_nil]
    exact congrFun (congrArg Prod.snd hinv) i

omit [Fintype I] [DecidableEq I] in
/-- A ring homomorphism from the ring of functions of a torus to a field takes its values in
every subring that contains the values of the coordinates and their inverses. -/
theorem map_mem_of_coord_mem {K : Type*} [Field K]
    {c : (I → DoubleField I) × (I → DoubleField I)} (τ : chartRing c →+* K) (R : Subring K)
    (hB : ∀ i, τ (chartRing.coordB c i) ∈ R ∧ (τ (chartRing.coordB c i))⁻¹ ∈ R)
    (hX : ∀ i, τ (chartRing.coordX c i) ∈ R ∧ (τ (chartRing.coordX c i))⁻¹ ∈ R)
    (y : chartRing c) : τ y ∈ R := by
  have key : ∀ (z : DoubleField I) (hz : z ∈ chartRing c) (hz' : z⁻¹ ∈ chartRing c),
      (τ ⟨z, hz⟩)⁻¹ ∈ R → τ ⟨z⁻¹, hz'⟩ ∈ R := fun z hz hz' h => by
    by_cases h0 : z = 0
    · subst h0
      have e : (⟨(0 : DoubleField I)⁻¹, hz'⟩ : chartRing c) = 0 := Subtype.ext inv_zero
      rw [e, map_zero]
      exact R.zero_mem
    · rw [HasValue.map_inv_of_mem τ hz hz' h0]
      exact h
  obtain ⟨y, hy⟩ := y
  induction hy using Subring.closure_induction with
  | mem z hz =>
    rcases hz with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hB i).1
    · exact key _ (coord_mem_chartRing c i).1 _ (hB i).2
    · exact (hX i).1
    · exact key _ (coord_mem_chartRing c i).2.2.1 _ (hX i).2
  | zero => exact (map_zero τ).symm ▸ R.zero_mem
  | one => exact (map_one τ).symm ▸ R.one_mem
  | add a b ha hb iha ihb => exact (map_add τ ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ R.add_mem iha ihb
  | neg a ha iha => exact (map_neg τ ⟨a, ha⟩).symm ▸ R.neg_mem iha
  | mul a b ha hb iha ihb => exact (map_mul τ ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ R.mul_mem iha ihb

/-- A coordinate `B_k` of the torus of a feed whose exchange matrix has a nonzero entry
`ε k j` is not a function on the torus reached by the mutation in the direction `k`: it is not
a Laurent polynomial in the coordinates of that torus. -/
theorem coordB_not_mem_chartRing_step (f : Feed I) {k j : I} (h : f.ε k j ≠ 0) :
    (doubleChart f []).2.1 k ∉ chartRing (doubleChart f [k]).2 := by
  intro hz
  obtain ⟨τ, hτB, hτX⟩ := exists_generic_point_step f k
  have hvB : ∀ i, HasValue τ ((doubleChart f [k]).2.1 i) ((doubleChart f []).2.1 i) := fun i =>
    ⟨(coord_mem_chartRing _ i).1, hτB i⟩
  have hvX : ∀ i, HasValue τ ((doubleChart f [k]).2.2 i) ((doubleChart f []).2.2 i) := fun i =>
    ⟨(coord_mem_chartRing _ i).2.2.1, hτX i⟩
  have ht : τ ⟨(doubleChart f []).2.1 k, hz⟩ ∈ chartRing (doubleChart f []).2 :=
    map_mem_of_coord_mem τ _
      (fun i => by
        rw [hτB i]
        exact ⟨(coord_mem_chartRing _ i).1, (coord_mem_chartRing _ i).2.1⟩)
      (fun i => by
        rw [hτX i]
        exact ⟨(coord_mem_chartRing _ i).2.2.1, (coord_mem_chartRing _ i).2.2.2⟩) _
  have hB0 : ∀ i, (doubleChart f []).2.1 i ≠ 0 := fun i => algebraMap_X_ne_zero _
  have hden : (doubleChart f [k]).2.1 k * (1 + (doubleChart f [k]).2.2 k) ≠ 0 :=
    ((hvB k).mul (HasValue.one.add (hvX k))).ne_zero
      (mul_ne_zero (hB0 k) (one_add_algebraMap_X_ne_zero _))
  have hrel : (doubleChart f []).2.1 k *
      ((doubleChart f [k]).2.1 k * (1 + (doubleChart f [k]).2.2 k)) =
        ∏ i, (doubleChart f [k]).2.1 i ^ (-(doubleChart f [k]).1 k i).toNat +
          (doubleChart f [k]).2.2 k * ∏ i, (doubleChart f [k]).2.1 i ^
            ((doubleChart f [k]).1 k i).toNat := by
    have h1 : (doubleMutation (doubleChart f [k]).1 k (doubleChart f [k]).2).1 k =
        (doubleChart f []).2.1 k :=
      congrFun (congrArg (fun c => c.2.1) (doubleChart_cons_cons f k [])) k
    rw [doubleMutation_fst_self] at h1
    rw [← h1, div_mul_cancel₀ _ hden]
  have hv1 := HasValue.mul (show HasValue τ ((doubleChart f []).2.1 k)
    (τ ⟨(doubleChart f []).2.1 k, hz⟩) from ⟨hz, rfl⟩) ((hvB k).mul (HasValue.one.add (hvX k)))
  have hv2 := (HasValue.prod Finset.univ fun i _ =>
      (hvB i).pow (-(doubleChart f [k]).1 k i).toNat).add
    ((hvX k).mul (HasValue.prod Finset.univ fun i _ =>
      (hvB i).pow ((doubleChart f [k]).1 k i).toNat))
  have hrel' := (hrel ▸ hv1).unique hv2
  obtain ⟨ψ, hψB, hψX⟩ := exists_base_point f (fun i => if i = j then (2 : ℚ) else 1)
    (fun _ => -1) (fun i => by split_ifs <;> norm_num) fun i => by norm_num
  have wB : ∀ i, HasValue ψ ((doubleChart f []).2.1 i) (if i = j then (2 : ℚ) else 1) :=
    fun i => ⟨(coord_mem_chartRing _ i).1, hψB i⟩
  have wX : ∀ i, HasValue ψ ((doubleChart f []).2.2 i) (-1 : ℚ) := fun i =>
    ⟨(coord_mem_chartRing _ i).2.2.1, hψX i⟩
  have w1 := HasValue.mul (show HasValue ψ (τ ⟨(doubleChart f []).2.1 k, hz⟩)
    (ψ ⟨τ ⟨(doubleChart f []).2.1 k, hz⟩, ht⟩) from ⟨ht, rfl⟩)
    ((wB k).mul (HasValue.one.add (wX k)))
  have w2 := (HasValue.prod Finset.univ fun i _ =>
      (wB i).pow (-(doubleChart f [k]).1 k i).toNat).add
    ((wX k).mul (HasValue.prod Finset.univ fun i _ =>
      (wB i).pow ((doubleChart f [k]).1 k i).toNat))
  have e := (hrel' ▸ w1).unique w2
  have hprod : ∀ n : I → ℕ, ∏ i, (if i = j then (2 : ℚ) else 1) ^ n i = 2 ^ n j := fun n => by
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg hi, one_pow])
      (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl]
  have hrow : (doubleChart f [k]).1 k j = -f.ε k j :=
    matrixMutation_of_eq id f.ε k k j (Or.inl rfl)
  rw [hprod, hprod, hrow, neg_neg] at e
  have e' : (2 : ℚ) ^ (f.ε k j).toNat = 2 ^ (-f.ε k j).toNat := by
    have h0 : (1 : ℚ) + -1 = 0 := by norm_num
    rw [h0, mul_zero, mul_zero] at e
    linarith
  have e'' : (f.ε k j).toNat = (-f.ε k j).toNat :=
    pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) e'
  omega

/-- A coordinate `B_k` of the torus of a feed whose exchange matrix has a nonzero entry
`ε k j` is not a function on the symplectic double: the torus of such a feed is not the whole
symplectic double. -/
theorem coordB_not_mem_doubleRing (f : Feed I) {k j : I} (h : f.ε k j ≠ 0) :
    (doubleChart f []).2.1 k ∉ doubleRing f := fun hz =>
  coordB_not_mem_chartRing_step f h
    (iInf_le (fun w : List I => chartRing (doubleChart f w).2) [k] hz)

end Cluster.Feed
