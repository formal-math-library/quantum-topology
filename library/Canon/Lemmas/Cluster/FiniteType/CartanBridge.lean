/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixFiniteType
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generalised Cartan matrices with positive principal minors

For an integer matrix with diagonal entries `2`, nonpositive entries off the diagonal and a
symmetric zero pattern, positivity of all principal minors gives the criterion
`CartanMatrix.IsFiniteType`, a positive symmetrizer, positive definiteness after symmetrization,
and an ordering of the indices compatible with the signs of any matrix of which it is the Cartan
counterpart.  Conversely a symmetrizable positive definite matrix has positive principal minors.

## Main results

* `Cluster.cartanMatrixIsFiniteType_of_minors_pos`: the criterion `CartanMatrix.IsFiniteType`.
* `Cluster.exists_symmetrizer_of_isFiniteType`: a finite type matrix is symmetrizable.
* `Cluster.exists_rank_of_isFiniteType`: the arrows of a skew-symmetrizable matrix with finite
  type Cartan counterpart are increasing for a suitable ordering.
* `Cluster.posDef_diagonal_mul_of_minors_pos`: positive definiteness of the symmetrization.
* `Cluster.minors_pos_of_posDef`: the converse.
* `Cluster.posDef_diagonal_mul_of_dominant`: positive definiteness from a positive vector with
  positive image.
-/

open Matrix

namespace Cluster

section Determinant

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The determinant of a matrix whose row `k` is the `k`th unit vector is the principal minor
without the index `k`. -/
theorem det_updateRow_single_self {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (k : ι) :
    (A.updateRow k (Pi.single k 1)).det =
      (A.submatrix (Subtype.val : {i // i ≠ k} → ι) Subtype.val).det := by
  rw [twoBlockTriangular_det' _ (fun i => i = k) fun i hi j hj => by
    subst hi; simp [hj]]
  have h1 : (toSquareBlockProp (A.updateRow k (Pi.single k 1)) fun i => i = k).det = 1 := by
    let : Unique {i // i = k} := ⟨⟨⟨k, rfl⟩⟩, fun i => Subtype.ext i.2⟩
    rw [det_unique]
    simp [toSquareBlockProp_def, (default : {i // i = k}).2]
  refine (congrArg₂ (· * ·) ?_ rfl).trans ((one_mul _).trans ?_)
  · convert h1
  · congr 1
    ext i j
    simp [toSquareBlockProp_def, i.2]

/-- If all principal minors of a matrix are positive then so is the determinant after adding a
nonnegative diagonal matrix. -/
theorem det_add_diagonal_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (hA : ∀ s : Finset ι, 0 < (A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det)
    (t : ι → R) (ht : ∀ i, 0 ≤ t i) : 0 < (A + diagonal t).det := by
  suffices H : ∀ (T : Finset ι) (t : ι → R), (∀ i, 0 ≤ t i) → (∀ i ∉ T, t i = 0) →
      ∀ s : Finset ι,
        0 < ((A + diagonal t).submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det by
    have h := H Finset.univ t ht (by simp) Finset.univ
    rwa [← det_submatrix_equiv_self
      (Equiv.subtypeUnivEquiv (p := (· ∈ Finset.univ)) Finset.mem_univ) (A + diagonal t)]
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro t _ h0 s
    have : t = 0 := funext fun i => h0 i (Finset.notMem_empty i)
    subst this
    simpa using hA s
  | insert k T hk ih =>
    intro t ht h0 s
    set t' := Function.update t k 0 with ht'
    have ht'' : ∀ i, 0 ≤ t' i := fun i => by
      by_cases h : i = k <;> simp [ht', h, ht]
    have h0' : ∀ i ∉ T, t' i = 0 := fun i hi => by
      by_cases h : i = k
      · simp [ht', h]
      · simp [ht', h, h0 i (by simp [hi, h])]
    set M := (A + diagonal t').submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) with hMdef
    have hM : 0 < M.det := ih t' ht'' h0' s
    by_cases hks : k ∈ s
    swap
    · have e : (A + diagonal t).submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) = M := by
        ext i j
        have : (i : ι) ≠ k := fun h => hks (h ▸ i.2)
        simp [hMdef, diagonal_apply, ht', this]
      rwa [e]
    have e : (A + diagonal t).submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) =
        M.updateRow ⟨k, hks⟩ (M ⟨k, hks⟩ + t k • Pi.single ⟨k, hks⟩ 1) := by
      ext i j
      by_cases hi : i = ⟨k, hks⟩
      · subst hi
        by_cases hj : (⟨k, hks⟩ : s) = j
        · subst hj
          simp [hMdef, ht']
        · have : k ≠ (j : ι) := fun h => hj (Subtype.ext h)
          simp [hMdef, ht', this, Ne.symm hj]
      · have : (i : ι) ≠ k := fun h => hi (Subtype.ext h)
        simp [hMdef, diagonal_apply, ht', this, hi]
    rw [e, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, det_updateRow_single_self]
    refine add_pos_of_pos_of_nonneg hM (mul_nonneg (ht k) (le_of_lt ?_))
    have h := ih t' ht'' h0' (s.erase k)
    let e' : {i : s // i ≠ ⟨k, hks⟩} ≃ (s.erase k : Finset ι) :=
      { toFun := fun i => ⟨i.1, Finset.mem_erase.2 ⟨fun h => i.2 (Subtype.ext h), i.1.2⟩⟩
        invFun := fun i => ⟨⟨i, (Finset.mem_erase.1 i.2).2⟩,
          fun h => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← det_submatrix_equiv_self e'] at h
    exact h

end Determinant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- A generalised Cartan matrix with positive principal minors satisfies the finite type
criterion `CartanMatrix.IsFiniteType`. -/
theorem cartanMatrixIsFiniteType_of_minors_pos (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 → A j i = 0)
    (hA : ∀ s : Finset ι, 0 < (A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det) :
    CartanMatrix.IsFiniteType A := by
  refine ⟨hdiag, hoff, hzero, fun x hx hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  let s : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  let f : s → ι := fun i => i
  let B : Matrix s s ℚ := (A.submatrix f f).map (Int.castRingHom ℚ)
  let v : s → ℚ := fun i => (x i : ℚ)
  have hvpos : ∀ i : s, 0 < v i := fun i => by
    have h : x i ≠ 0 := (Finset.mem_filter.1 i.2).2
    change (0 : ℚ) < ((x i : ℤ) : ℚ)
    exact_mod_cast (hx i).lt_of_ne h.symm
  have hBv : ∀ i, (B *ᵥ v) i ≤ 0 := fun i => by
    have h1 : (B *ᵥ v) i = (((A *ᵥ x) i : ℤ) : ℚ) := by
      have e : (A *ᵥ x) i = ∑ j : s, A i j * x j := by
        rw [Finset.sum_coe_sort s fun j => A i j * x j]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        have : x j = 0 := by simpa [s] using hj
        simp [this]
      rw [e]
      simp [B, v, f, mulVec, dotProduct]
    rw [h1]
    have hxi : 0 < x i := Int.cast_pos.1 (hvpos i)
    exact_mod_cast nonpos_of_mul_nonpos_right (hcon i) hxi
  let t : s → ℚ := fun i => -(B *ᵥ v) i / v i
  have hB : ∀ r : Finset s, 0 < (B.submatrix (fun i : r => (i : s)) (fun i : r => (i : s))).det := by
    intro r
    let r' : Finset ι := r.map ⟨f, Subtype.val_injective⟩
    let e : r ≃ r' := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_map.2 ⟨i, i.2, rfl⟩⟩)
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : r' => (z : ι)) h)), fun b => by
        obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
    have h := hA r'
    rw [← det_submatrix_equiv_self e] at h
    have h' : (0 : ℚ) < (Int.castRingHom ℚ) _ := Int.cast_pos.2 h
    rw [RingHom.map_det] at h'
    exact h'
  have hdet := det_add_diagonal_pos B hB t fun i => div_nonneg (neg_nonneg.2 (hBv i)) (hvpos i).le
  have hker : (B + diagonal t) *ᵥ v = 0 := by
    funext i
    simp [add_mulVec, mulVec_diagonal, t, div_mul_cancel₀ _ (hvpos i).ne']
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  have hv0 : v ≠ 0 := fun h => (hvpos ⟨i, by simpa [s] using hi⟩).ne' (congrFun h _)
  exact hdet.ne' (exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hker⟩)

/-- Every nonempty set of indices of a finite type Cartan matrix has an element with at most one
neighbour in the set, joined to it by an entry `-1` in the row of the element. -/
theorem exists_leaf_of_isFiniteType (hA : CartanMatrix.IsFiniteType A) {s : Finset ι}
    (hs : s.Nonempty) :
    ∃ v ∈ s, (∀ j ∈ s, j ≠ v → A v j = 0) ∨
      ∃ q ∈ s, q ≠ v ∧ A v q = -1 ∧ ∀ j ∈ s, j ≠ v → j ≠ q → A v j = 0 := by
  have : Nonempty s := hs.to_subtype
  obtain ⟨⟨v, hv⟩, hsum⟩ :=
    (hA.submatrix (Subtype.val_injective (p := fun i => i ∈ s))).exists_forall_sum_pos
  refine ⟨v, hv, ?_⟩
  by_cases h : ∀ j ∈ s, j ≠ v → A v j = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨q, hq, hqv, hAq⟩ := h
  have hq1 := hsum {⟨q, hq⟩} (by simpa using hqv.symm)
  simp only [Finset.sum_singleton, submatrix_apply] at hq1
  have hle := hA.nonpos v q hqv.symm
  refine Or.inr ⟨q, hq, hqv, by omega, fun j hj hjv hjq => ?_⟩
  have h2 := hsum {⟨q, hq⟩, ⟨j, hj⟩} (by simp [hqv.symm, hjv.symm])
  rw [Finset.sum_pair (by simpa using Ne.symm hjq)] at h2
  simp only [submatrix_apply] at h2
  have := hA.nonpos v j hjv.symm
  omega

/-- A finite type Cartan matrix has a symmetrizer with positive integer entries. -/
theorem exists_symmetrizer_of_isFiniteType (hA : CartanMatrix.IsFiniteType A) :
    ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ ∀ i j, d i * A i j = d j * A j i := by
  suffices H : ∀ s : Finset ι, ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧
      ∀ i ∈ s, ∀ j ∈ s, d i * A i j = d j * A j i by
    obtain ⟨d, hd, h⟩ := H Finset.univ
    exact ⟨d, hd, fun i j => h i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.strongInduction with
  | _ s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 1, fun _ => one_pos, by simp⟩
  obtain ⟨v, hv, hcase⟩ := exists_leaf_of_isFiniteType hA hs
  obtain ⟨d, hd, h⟩ := ih _ (Finset.erase_ssubset hv)
  rcases hcase with hiso | ⟨q, hq, hqv, hAq, hiso⟩
  · refine ⟨d, hd, fun i hi j hj => ?_⟩
    by_cases hiv : i = v <;> by_cases hjv : j = v
    · rw [hiv, hjv]
    · rw [hiv, hiso j hj hjv, hA.zero_symm _ _ (hiso j hj hjv)]; ring
    · rw [hjv, hiso i hi hiv, hA.zero_symm _ _ (hiso i hi hiv)]; ring
    · exact h i (by simp [hi, hiv]) j (by simp [hj, hjv])
  · have hpos : 0 < -A q v := by
      have hle := hA.nonpos q v hqv
      have hne : A q v ≠ 0 := fun h0 => by simp [hA.zero_symm _ _ h0] at hAq
      omega
    let d' := Function.update d v (d q * -A q v)
    have hd' : ∀ i, i ≠ v → d' i = d i := fun i hi => Function.update_of_ne hi _ _
    have hdv : d' v = d q * -A q v := Function.update_self _ _ _
    have key : ∀ j ∈ s, j ≠ v → d' v * A v j = d j * A j v := fun j hj hjv => by
      by_cases hjq : j = q
      · subst hjq; rw [hdv, hAq]; ring
      · rw [hiso j hj hjv hjq, hA.zero_symm _ _ (hiso j hj hjv hjq)]; ring
    refine ⟨d', fun i => ?_, fun i hi j hj => ?_⟩
    · by_cases hiv : i = v
      · subst hiv; rw [hdv]; exact mul_pos (hd q) hpos
      · rw [hd' i hiv]; exact hd i
    · by_cases hiv : i = v <;> by_cases hjv : j = v
      · rw [hiv, hjv]
      · rw [hiv, hd' j hjv]; exact key j hj hjv
      · rw [hjv, hd' i hiv]; exact (key i hi hiv).symm
      · rw [hd' i hiv, hd' j hjv]; exact h i (by simp [hi, hiv]) j (by simp [hj, hjv])

/-- For a matrix with sign-skew-symmetric entries whose Cartan counterpart `A` has finite type,
some ordering of the indices makes every entry from an earlier to a later index nonnegative. -/
theorem exists_rank_of_isFiniteType (hA : CartanMatrix.IsFiniteType A) {B : Matrix ι ι ℤ}
    (hB : ∀ i j, i ≠ j → A i j = -|B i j|) (hsign : ∀ i j, 0 ≤ B i j → B j i ≤ 0)
    (hsign' : ∀ i j, B i j ≤ 0 → 0 ≤ B j i) :
    ∃ r : ι → ℕ, Function.Injective r ∧ ∀ i j, r i < r j → 0 ≤ B i j ∧ B j i ≤ 0 := by
  suffices H : ∀ s : Finset ι, ∃ r : ι → ℤ,
      Set.InjOn r s ∧ ∀ i ∈ s, ∀ j ∈ s, r i < r j → 0 ≤ B i j by
    obtain ⟨r, hr, h⟩ := H Finset.univ
    refine ⟨fun i => (Finset.univ.filter fun j => r j < r i).card, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (hr (by simp) (by simp) e)) with hlt | hlt
      · refine (Finset.card_lt_card ?_).ne hij
        refine ⟨fun k hk => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.trans hlt
        · have := hsub (show i ∈ _ by simp [hlt])
          simp at this
      · refine (Finset.card_lt_card ?_).ne' hij
        refine ⟨fun k hk => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.trans hlt
        · have := hsub (show j ∈ _ by simp [hlt])
          simp at this
    · intro i j hij
      have hlt : r i < r j := by
        by_contra hle
        push Not at hle
        refine hij.not_ge (Finset.card_le_card fun k hk => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans_le hle
      have h0 := h i (by simp) j (by simp) hlt
      exact ⟨h0, hsign i j h0⟩
  intro s
  induction s using Finset.strongInduction with
  | _ s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨v, hv, hcase⟩ := exists_leaf_of_isFiniteType hA hs
  obtain ⟨r, hr, h⟩ := ih _ (Finset.erase_ssubset hv)
  obtain ⟨q, hqz⟩ : ∃ q, ∀ j ∈ s, j ≠ v → j ≠ q → B v j = 0 := by
    have hz : ∀ j, j ≠ v → A v j = 0 → B v j = 0 := fun j hj h0 => by
      rw [hB v j hj.symm, neg_eq_zero, abs_eq_zero] at h0; exact h0
    rcases hcase with hiso | ⟨q, -, -, -, hiso⟩
    · exact ⟨v, fun j hj hjv _ => hz j hjv (hiso j hj hjv)⟩
    · exact ⟨q, fun j hj hjv hjq => hz j hjv (hiso j hj hjv hjq)⟩
  have hzs : ∀ i, B v i = 0 → B i v = 0 := fun i h0 =>
    le_antisymm (hsign v i h0.ge) (hsign' v i h0.le)
  have hins : ∀ z, (∀ i ∈ s.erase v, r i < z) ∨ (∀ i ∈ s.erase v, z < r i) →
      Set.InjOn (Function.update r v z) s := by
    intro z hz a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    by_cases hav : a = v <;> by_cases hbv : b = v
    · rw [hav, hbv]
    · rw [hav, Function.update_self, Function.update_of_ne hbv] at hab
      rcases hz with hz | hz <;>
        exact absurd hab.symm (by have := hz b (by simp [hb, hbv]); omega)
    · rw [hbv, Function.update_self, Function.update_of_ne hav] at hab
      rcases hz with hz | hz <;>
        exact absurd hab (by have := hz a (by simp [ha, hav]); omega)
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv] at hab
      exact hr (by simp [ha, hav]) (by simp [hb, hbv]) hab
  obtain ⟨hi', hhi⟩ := (s.image r).bddAbove
  obtain ⟨lo, hlo⟩ := (s.image r).bddBelow
  have hup : ∀ i ∈ s.erase v, r i < hi' + 1 := fun i hi =>
    Int.lt_add_one_iff.2 (hhi (Finset.mem_image_of_mem r (Finset.mem_of_mem_erase hi)))
  have hdown : ∀ i ∈ s.erase v, lo - 1 < r i := fun i hi =>
    Int.sub_one_lt_iff.2 (hlo (Finset.mem_image_of_mem r (Finset.mem_of_mem_erase hi)))
  by_cases hq : 0 ≤ B v q
  · refine ⟨Function.update r v (lo - 1), hins _ (Or.inr hdown), fun i hi j hj hlt => ?_⟩
    by_cases hjv : j = v
    · subst hjv
      rw [Function.update_self] at hlt
      by_cases hiv : i = j
      · subst hiv; simp at hlt
      · rw [Function.update_of_ne hiv] at hlt
        have := hdown i (by simp [hi, hiv])
        omega
    rw [Function.update_of_ne hjv] at hlt
    by_cases hiv : i = v
    · subst hiv
      by_cases hjq : j = q
      · exact hjq ▸ hq
      · exact (hqz j hj hjv hjq).ge
    · rw [Function.update_of_ne hiv] at hlt
      exact h i (by simp [hi, hiv]) j (by simp [hj, hjv]) hlt
  · refine ⟨Function.update r v (hi' + 1), hins _ (Or.inl hup), fun i hi j hj hlt => ?_⟩
    by_cases hiv : i = v
    · subst hiv
      rw [Function.update_self] at hlt
      by_cases hjv : j = i
      · subst hjv; simp at hlt
      · rw [Function.update_of_ne hjv] at hlt
        have := hup j (by simp [hj, hjv])
        omega
    rw [Function.update_of_ne hiv] at hlt
    by_cases hjv : j = v
    · subst hjv
      by_cases hiq : i = q
      · subst hiq
        exact hsign' j i (le_of_not_ge hq)
      · exact (hzs i (hqz i hi hiv hiq)).ge
    · rw [Function.update_of_ne hjv] at hlt
      exact h i (by simp [hi, hiv]) j (by simp [hj, hjv]) hlt

/-- A symmetrized matrix with positive principal minors is positive definite over the reals. -/
theorem posDef_diagonal_mul_of_minors_pos {d : ι → ℤ} (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * A i j = d j * A j i)
    (hA : ∀ s : Finset ι, 0 < (A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det) :
    ((diagonal d * A).map (Int.cast : ℤ → ℝ)).PosDef := by
  set S := (diagonal d * A).map (Int.cast : ℤ → ℝ) with hSdef
  have hS : S.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, hSdef, map_apply, star_trivial, diagonal_mul]
    exact_mod_cast hsym j i
  rw [hS.posDef_iff_eigenvalues_pos]
  intro i
  by_contra hle
  push Not at hle
  set c := hS.eigenvalues i
  let A' : Matrix ι ι ℝ := A.map (Int.castRingHom ℝ)
  have hA' : ∀ s : Finset ι,
      0 < (A'.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det := fun s => by
    have h' : (0 : ℝ) < (Int.castRingHom ℝ) _ := Int.cast_pos.2 (hA s)
    rw [RingHom.map_det] at h'
    exact h'
  have hdet := det_add_diagonal_pos A' hA' (fun j => -c / (d j : ℝ)) fun j =>
    div_nonneg (neg_nonneg.2 hle) (by exact_mod_cast (hd j).le)
  have hdd : S - c • (1 : Matrix ι ι ℝ) =
      diagonal (fun j => (d j : ℝ)) * (A' + diagonal fun j => -c / (d j : ℝ)) := by
    ext a b
    have hda : (d a : ℝ) ≠ 0 := by exact_mod_cast (hd a).ne'
    by_cases hab : a = b
    · subst hab
      simp [hSdef, A', diagonal_mul, mul_add, mul_div_cancel₀ _ hda]
      ring
    · simp [hSdef, A', diagonal_mul, hab]
  have hzero : (S - c • (1 : Matrix ι ι ℝ)).det = 0 := by
    refine exists_mulVec_eq_zero_iff.1 ⟨⇑(hS.eigenvectorBasis i), fun h0 => ?_, ?_⟩
    · exact hS.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
    · rw [sub_mulVec, smul_mulVec, one_mulVec, hS.mulVec_eigenvectorBasis, sub_self]
  rw [hdd, det_mul, det_diagonal, mul_eq_zero] at hzero
  rcases hzero with h | h
  · exact (Finset.prod_pos fun j _ => (Int.cast_pos.2 (hd j) : (0 : ℝ) < d j)).ne' h
  · exact hdet.ne' h

omit [DecidableEq ι] in
/-- Positive definiteness over the reals of an integer matrix gives positivity of its quadratic
form at nonzero integer vectors. -/
theorem sum_mul_pos_of_posDef {S : Matrix ι ι ℤ} (hS : (S.map (Int.cast : ℤ → ℝ)).PosDef)
    {x : ι → ℤ} (hx : x ≠ 0) : 0 < ∑ i, ∑ j, x i * S i j * x j := by
  have hx' : (fun i => (x i : ℝ)) ≠ 0 := fun h =>
    hx (funext fun i => by simpa using congrFun h i)
  have h := hS.dotProduct_mulVec_pos hx'
  have e : star (fun i => (x i : ℝ)) ⬝ᵥ S.map Int.cast *ᵥ (fun i => (x i : ℝ)) =
      ((∑ i, ∑ j, x i * S i j * x j : ℤ) : ℝ) := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [e] at h
  exact_mod_cast h

/-- A matrix that becomes positive definite on multiplication by a positive diagonal matrix has
positive principal minors. -/
theorem minors_pos_of_posDef {d : ι → ℤ} (hd : ∀ i, 0 < d i)
    (hS : ((diagonal d * A).map (Int.cast : ℤ → ℝ)).PosDef) (s : Finset ι) :
    0 < (A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))).det := by
  have h := (hS.submatrix (Subtype.val_injective (p := fun i => i ∈ s))).det_pos
  have e : ((diagonal d * A).map (Int.cast : ℤ → ℝ)).submatrix
      (fun i : s => (i : ι)) (fun i : s => (i : ι)) =
      (Int.castRingHom ℝ).mapMatrix
        (diagonal (fun i : s => d i) * A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))) := by
    ext i j
    simp [diagonal_mul]
  rw [e, ← RingHom.map_det] at h
  have h' := Int.cast_pos.1 (h : (0 : ℝ) < ((_ : ℤ) : ℝ))
  rw [det_mul, det_diagonal] at h'
  exact pos_of_mul_pos_right h' (Finset.prod_nonneg fun i _ => (hd i).le)

/-- A symmetrizable matrix with nonpositive entries off the diagonal that sends a positive vector to a positive one is
positive definite after symmetrization. -/
theorem posDef_diagonal_mul_of_dominant
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {d : ι → ℤ} (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * A i j = d j * A j i) {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (hAz : ∀ i, 0 < ∑ j, (A i j : ℝ) * z j) :
    ((diagonal d * A).map (Int.cast : ℤ → ℝ)).PosDef := by
  set S := (diagonal d * A).map (Int.cast : ℤ → ℝ) with hSdef
  have hSap : ∀ i j, S i j = (d i : ℝ) * (A i j : ℝ) := fun i j => by
    simp [hSdef, diagonal_mul]
  have hsymR : ∀ i j, S i j = S j i := fun i j => by
    rw [hSap, hSap]; exact_mod_cast hsym i j
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
  · simpa using (hsymR j i)
  let y : ι → ℝ := fun i => x i / z i
  have hxy : ∀ i, x i = z i * y i := fun i => by
    simp only [y]; field_simp [(hz i).ne']
  have hterm : ∀ i j, S i j * z i * z j * (y i ^ 2 + y j ^ 2) / 2 ≤ x i * (S i j * x j) := by
    intro i j
    rw [hxy i, hxy j]
    by_cases hij : i = j
    · subst hij
      exact le_of_eq (by ring)
    · have hS : S i j ≤ 0 := by
        rw [hSap]
        exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (hd i).le)
          (by exact_mod_cast hoff i j hij)
      have h1 : S i j * (z i * z j) * (y i - y j) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hS (mul_pos (hz i) (hz j)).le) (sq_nonneg _)
      nlinarith [h1]
  have hlow : ∑ i, (∑ j, S i j * z j) * (z i * y i ^ 2) ≤ star x ⬝ᵥ S *ᵥ x := by
    have e : star x ⬝ᵥ S *ᵥ x = ∑ i, ∑ j, x i * (S i j * x j) := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [e]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
    have h2 : ∑ i, ∑ j, S i j * z i * z j * y j ^ 2 = ∑ i, ∑ j, S i j * z i * z j * y i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymR j i]; ring
    calc ∑ i, (∑ j, S i j * z j) * (z i * y i ^ 2)
        = ∑ i, ∑ j, S i j * z i * z j * y i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i, ∑ j, S i j * z i * z j * y i ^ 2 + ∑ i, ∑ j, S i j * z i * z j * y j ^ 2) / 2 := by
          rw [h2]; ring
      _ = ∑ i, ∑ j, S i j * z i * z j * (y i ^ 2 + y j ^ 2) / 2 := by
          simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine lt_of_lt_of_le ?_ hlow
  have hw : ∀ i, 0 < ∑ j, S i j * z j := fun i => by
    have : ∑ j, S i j * z j = (d i : ℝ) * ∑ j, (A i j : ℝ) * z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hSap]; ring
    rw [this]
    exact mul_pos (by exact_mod_cast hd i) (hAz i)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (mul_nonneg (hz j).le (sq_nonneg _)))
    ⟨i, Finset.mem_univ i, mul_pos (hw i) (mul_pos (hz i) ?_)⟩
  have : y i ≠ 0 := fun h => hi (by rw [hxy i, h, mul_zero]; rfl)
  positivity

end Cluster
