/-
The relative index of two lattices at a place is the order of a determinant.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.RelativeIndex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Lattices at one place

The elements of order at least `n` form subspaces of codimension one in one another because the
residue field is `k`.  For an invertible matrix the index of the image of the standard lattice
against the standard lattice is minus the order of the determinant: this is multiplicative, true
for diagonal matrices, and true for transvections because these are conjugate to integral ones.

## Main definitions

* `CurveField.ordGE`, `CurveField.coordLattice`.

## Main results

* `CurveField.relIndex_ordGE`, `CurveField.relIndex_basisLattice`.
-/

open AlgebraicSet Module Matrix

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The elements of order at least `n` at a place, with zero. -/
def ordGE (x : Place k K) (n : ℤ) : Submodule k K where
  carrier := {f | f = 0 ∨ n ≤ ord x f}
  add_mem' {f g} hf hg := by
    rcases eq_or_ne (f + g) 0 with h | h
    · exact Or.inl h
    rcases eq_or_ne f 0 with rfl | hf0
    · simpa using hg
    rcases eq_or_ne g 0 with rfl | hg0
    · simpa using hf
    refine Or.inr ?_
    have := le_ord_add x h
    have := hf.resolve_left hf0
    have := hg.resolve_left hg0
    omega
  zero_mem' := Or.inl rfl
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (zero_smul k f)
    refine hf.imp (fun h => by rw [h, smul_zero]) fun h => ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · simpa using h
    rw [Algebra.smul_def, ord_mul x ((_root_.map_ne_zero _).2 hc) hf0, ord_algebraMap, zero_add]
    exact h

/-- Membership. -/
theorem mem_ordGE {x : Place k K} {n : ℤ} {f : K} : f ∈ ordGE x n ↔ f = 0 ∨ n ≤ ord x f :=
  Iff.rfl

/-- The elements of order at least zero form the ring. -/
theorem ordGE_zero (x : Place k K) : ordGE x 0 = regular x := by
  ext f
  rw [mem_ordGE, mem_regular]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp [hf, mem_ring_iff x hf]

/-- Multiplication shifts the order. -/
theorem mul_mem_ordGE {x : Place k K} {n m : ℤ} {f g : K} (hf : f ∈ ordGE x n)
    (hg : g ∈ ordGE x m) : f * g ∈ ordGE x (n + m) := by
  rcases eq_or_ne (f * g) 0 with h | h
  · exact Or.inl h
  obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.1 h
  refine Or.inr ?_
  rw [ord_mul x hf0 hg0]
  have := hf.resolve_left hf0
  have := hg.resolve_left hg0
  omega

/-- The vectors with coordinates of given orders. -/
def coordLattice {ι : Type*} (x : Place k K) (n : ι → ℤ) : Submodule k (ι → K) :=
  Submodule.pi Set.univ fun i => ordGE x (n i)

/-- Membership. -/
theorem mem_coordLattice {ι : Type*} {x : Place k K} {n : ι → ℤ} {v : ι → K} :
    v ∈ coordLattice x n ↔ ∀ i, v i ∈ ordGE x (n i) := by
  simp [coordLattice, Submodule.mem_pi]

variable [IsAlgClosed k] [IsCurveField k K]

/-- One step in one coordinate has index one. -/
theorem relIndex_coordLattice_succ {ι : Type*} [DecidableEq ι] (x : Place k K) (n : ι → ℤ)
    (i : ι) :
    IsCommensurable (coordLattice x n) (coordLattice x (Function.update n i (n i + 1))) ∧
      relIndex (coordLattice x n) (coordLattice x (Function.update n i (n i + 1))) = 1 := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hπn : ∀ m : ℤ, π ^ m ≠ 0 ∧ ord x (π ^ m) = m := fun m =>
    ⟨zpow_ne_zero _ hπ0, by rw [ord_zpow, hπ, mul_one]⟩
  refine relIndex_eq_one (v := Pi.single i (π ^ n i)) ?_ ?_ ?_ fun w hw => ?_
  · intro v hv
    rw [mem_coordLattice] at hv ⊢
    intro j
    have h := hv j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self] at h
      exact h.imp_right fun h => by omega
    · rwa [Function.update_of_ne hj] at h
  · rw [mem_coordLattice]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]; exact Or.inr (hπn _).2.ge
    · rw [Pi.single_eq_of_ne hj]; exact Or.inl rfl
  · intro h
    have h := mem_coordLattice.1 h i
    rw [Pi.single_eq_same, Function.update_self, mem_ordGE] at h
    rcases h with h | h
    · exact (hπn _).1 h
    · rw [(hπn _).2] at h; omega
  have hw' := mem_coordLattice.1 hw
  have hu : w i * π ^ (-n i) ∈ x.ring := by
    have h := mul_mem_ordGE (hw' i)
      (Or.inr (hπn (-n i)).2.ge : π ^ (-n i) ∈ ordGE x (-n i))
    rwa [add_neg_cancel, ordGE_zero, mem_regular] at h
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos x hu
  refine ⟨c, mem_coordLattice.2 fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def]
    have heq : w j - algebraMap k K c * π ^ n j =
        (w j * π ^ (-n j) - algebraMap k K c) * π ^ n j := by
      rw [sub_mul, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
    rw [heq, add_comm (n j) 1]
    refine mul_mem_ordGE ?_ (Or.inr (hπn _).2.ge)
    rcases hc with h | h
    · exact Or.inl (by rw [h, sub_self])
    · exact Or.inr h
  · rw [Function.update_of_ne hj, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero,
      sub_zero]
    exact hw' j

/-- **The index of a lattice of given orders against the standard one.** -/
theorem relIndex_coordLattice {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Place k K)
    (n : ι → ℤ) :
    IsCommensurable (coordLattice x n) (coordLattice x 0) ∧
      relIndex (coordLattice x n) (coordLattice x 0) = -∑ i, n i := by
  let P : (ι → ℤ) → Prop := fun n => IsCommensurable (coordLattice x n) (coordLattice x 0) ∧
    relIndex (coordLattice x n) (coordLattice x 0) = -∑ i, n i
  have hsum : ∀ (n : ι → ℤ) i (a : ℤ), ∑ j, Function.update n i a j = ∑ j, n j + (a - n i) := by
    intro n i a
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      ← Finset.sum_sdiff (Finset.subset_univ {i}) (f := n), Finset.sum_singleton]
    ring
  have hup : ∀ n i, P n → P (Function.update n i (n i + 1)) := fun n i h => by
    obtain ⟨h1, h2⟩ := relIndex_coordLattice_succ x n i
    obtain ⟨h3, h4⟩ := relIndex_add h1.symm h.1
    exact ⟨h3, by rw [h4, relIndex_swap, h2, h.2, hsum]; ring⟩
  have hdown : ∀ n i, P n → P (Function.update n i (n i - 1)) := fun n i h => by
    obtain ⟨h1, h2⟩ := relIndex_coordLattice_succ x (Function.update n i (n i - 1)) i
    rw [Function.update_self, Function.update_idem, sub_add_cancel, Function.update_eq_self]
      at h1 h2
    obtain ⟨h3, h4⟩ := relIndex_add h1 h.1
    exact ⟨h3, by rw [h4, h2, h.2, hsum]; ring⟩
  have hcoord : ∀ n i, P n → ∀ a : ℤ, P (Function.update n i (n i + a)) := fun n i h a => by
    induction a using Int.induction_on with
    | zero => simpa using h
    | succ a ih =>
      have := hup _ i ih
      rwa [Function.update_self, Function.update_idem, add_assoc] at this
    | pred a ih =>
      have := hdown _ i ih
      rwa [Function.update_self, Function.update_idem, add_sub_assoc] at this
  suffices h : ∀ s : Finset ι, P fun i => if i ∈ s then n i else 0 by simpa [P] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2⟩ := relIndex_self (coordLattice x (0 : ι → ℤ))
    refine ⟨?_, ?_⟩
    · simp only [Finset.notMem_empty, if_false]; exact h1
    · simp only [Finset.notMem_empty, if_false, Finset.sum_const_zero, neg_zero]; exact h2
  | insert i s hi ih =>
    convert hcoord _ i ih (n i) using 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · simp [hj]

/-- The index of orders in `K` itself. -/
theorem relIndex_ordGE (x : Place k K) (n : ℤ) :
    IsCommensurable (ordGE x n) (regular x) ∧ relIndex (ordGE x n) (regular x) = -n := by
  have h := relIndex_coordLattice x fun _ : Fin 1 => n
  have hmap : ∀ m : Fin 1 → ℤ, (coordLattice x m).map
      ((LinearEquiv.funUnique (Fin 1) k K).toLinearMap) = ordGE x (m 0) := fun m => by
    ext f
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_coordLattice.1 hv 0
    · intro hf
      exact ⟨fun _ => f, mem_coordLattice.2 fun i => by rwa [Subsingleton.elim i 0], rfl⟩
  obtain ⟨h1, h2⟩ := relIndex_map (LinearEquiv.funUnique (Fin 1) k K) h.1
  rw [hmap, hmap, Pi.zero_apply, ordGE_zero] at h1 h2
  exact ⟨h1, by rw [h2, h.2]; simp⟩

/-- The image of the standard lattice under a matrix has index minus the order of the determinant. -/
theorem relIndex_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Place k K)
    (A : Matrix ι ι K) (hA : A.det ≠ 0) :
    IsCommensurable ((coordLattice x (0 : ι → ℤ)).map (A.mulVecLin.restrictScalars k))
        (coordLattice x 0) ∧
      relIndex ((coordLattice x (0 : ι → ℤ)).map (A.mulVecLin.restrictScalars k))
        (coordLattice x 0) = -ord x A.det := by
  set Λ := coordLattice x (0 : ι → ℤ)
  let P : Matrix ι ι K → Prop := fun A => IsCommensurable (Λ.map (A.mulVecLin.restrictScalars k)) Λ ∧
    relIndex (Λ.map (A.mulVecLin.restrictScalars k)) Λ = -ord x A.det
  have hmul : ∀ A B : Matrix ι ι K, A.det ≠ 0 → B.det ≠ 0 → P A → P B → P (A * B) := by
    intro A B hA hB hPA hPB
    let e : (ι → K) ≃ₗ[k] (ι → K) :=
      (Matrix.toLinearEquiv' A (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hA))).restrictScalars k
    have he : e.toLinearMap = A.mulVecLin.restrictScalars k := by
      refine LinearMap.ext fun v => ?_
      simp [e, Matrix.toLinearEquiv']
    obtain ⟨h1, h2⟩ := relIndex_map e hPB.1
    rw [← Submodule.map_comp, he] at h1 h2
    have hcomp : A.mulVecLin.restrictScalars k ∘ₗ B.mulVecLin.restrictScalars k =
        (A * B).mulVecLin.restrictScalars k := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]
    rw [hcomp] at h1 h2
    obtain ⟨h3, h4⟩ := relIndex_add h1 hPA.1
    refine ⟨h3, ?_⟩
    rw [h4, h2, hPA.2, hPB.2, Matrix.det_mul, ord_mul x hA hB]
    ring
  have hdiag : ∀ D : ι → K, (∀ i, D i ≠ 0) → P (diagonal D) := by
    intro D hD
    have hmap : Λ.map ((diagonal D).mulVecLin.restrictScalars k) =
        coordLattice x fun i => ord x (D i) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine mem_coordLattice.2 fun i => ?_
        have h := mul_mem_ordGE (Or.inr le_rfl : D i ∈ ordGE x (ord x (D i)))
          (mem_coordLattice.1 hw i)
        rw [Pi.zero_apply, add_zero] at h
        simpa [Matrix.mulVec_diagonal] using h
      · intro hv
        refine ⟨fun i => (D i)⁻¹ * v i, mem_coordLattice.2 fun i => ?_, ?_⟩
        · have h := mul_mem_ordGE (Or.inr (ord_inv x (D i)).ge : (D i)⁻¹ ∈ ordGE x (-ord x (D i)))
            (mem_coordLattice.1 hv i)
          rwa [neg_add_cancel] at h
        · funext i
          simp [Matrix.mulVec_diagonal, hD i]
    obtain ⟨h1, h2⟩ := relIndex_coordLattice x fun i => ord x (D i)
    refine ⟨hmap ▸ h1, ?_⟩
    rw [hmap, h2, det_diagonal, neg_inj]
    have hprod : ∀ s : Finset ι, ord x (∏ i ∈ s, D i) = ∑ i ∈ s, ord x (D i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          ord_mul x (hD a) (Finset.prod_ne_zero_iff.2 fun i _ => hD i), ih]
    exact (hprod _).symm
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hint : ∀ (i j : ι) (c : K), i ≠ j → c ∈ x.ring → P (transvection i j c) := by
    intro i j c hij hc
    have hle : ∀ c ∈ x.ring, Λ.map ((transvection i j c).mulVecLin.restrictScalars k) ≤ Λ := by
      rintro c hc _ ⟨w, hw, rfl⟩
      refine mem_coordLattice.2 fun l => ?_
      have hw' := mem_coordLattice.1 hw
      simp only [Pi.zero_apply, ordGE_zero, mem_regular] at hw' ⊢
      simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, transvection,
        Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.single_mulVec]
      refine add_mem (hw' l) ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self]; exact mul_mem hc (hw' j)
      · rw [Function.update_of_ne hl]; exact zero_mem _
    have heq : Λ.map ((transvection i j c).mulVecLin.restrictScalars k) = Λ := by
      refine le_antisymm (hle c hc) fun v hv => ⟨_, hle (-c) (neg_mem hc) ⟨v, hv, rfl⟩, ?_⟩
      simp [Matrix.mulVec_mulVec, transvection_mul_transvection_same i j hij]
    refine ⟨heq.symm ▸ (relIndex_self Λ).1, ?_⟩
    rw [heq, (relIndex_self Λ).2, det_transvection_of_ne i j hij, ord_one, neg_zero]
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P A hA (fun D hD => hdiag D fun i => ?_)
    (fun ⟨i, j, hij, c⟩ => ?_) hmul
  · rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    exact hD i (Finset.mem_univ i)
  show P (transvection i j c)
  let d : ι → K := fun l => if l = i then π ^ (-ord x c) else 1
  have hd : ∀ l, d l ≠ 0 := fun l => by
    simp only [d]
    split
    · exact zpow_ne_zero _ hπ0
    · exact one_ne_zero
  have hd' : ∀ l, (d l)⁻¹ ≠ 0 := fun l => inv_ne_zero (hd l)
  have hconj : transvection i j c =
      diagonal (fun l => (d l)⁻¹) * (transvection i j (d i * c) * diagonal d) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases eq_or_ne a b with rfl | hab
    · by_cases h : i = a ∧ j = a
      · exact absurd (h.1.trans h.2.symm) hij
      · simp [transvection, Matrix.single_apply_of_ne _ _ _ _ _ h, hd a]
    · by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h
        have hdj : d j = 1 := if_neg hab.symm
        simp [transvection, hab, hdj, hd i]
      · simp [transvection, Matrix.single_apply_of_ne _ _ _ _ _ h, hab]
  have hreg : d i * c ∈ x.ring := by
    refine mem_ring_of_ord_nonneg x ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [ord_mul x (hd i) hc, show d i = π ^ (-ord x c) from if_pos rfl, ord_zpow, hπ]
    omega
  have hdet : ∀ D : ι → K, (∀ l, D l ≠ 0) → (diagonal D).det ≠ 0 := fun D hD => by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hD l
  have ht : (transvection i j (d i * c)).det ≠ 0 := by
    rw [det_transvection_of_ne i j hij]
    exact one_ne_zero
  rw [hconj]
  refine hmul _ _ (hdet _ hd') ?_ (hdiag _ hd') (hmul _ _ ht (hdet d hd) (hint i j _ hij hreg)
    (hdiag d hd))
  rw [Matrix.det_mul]
  exact mul_ne_zero ht (hdet d hd)

/-- **The index of the lattices of two bases is minus the order of the determinant.** -/
theorem relIndex_basisLattice {V : Type*} [AddCommGroup V] [Module k V] [Module K V]
    [IsScalarTower k K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b b' : Basis ι K V)
    (x : Place k K) :
    IsCommensurable (basisLattice b' x) (basisLattice b x) ∧
      relIndex (basisLattice b' x) (basisLattice b x) = -ord x (b.det b') := by
  let e : (ι → K) ≃ₗ[k] V := b.equivFun.symm.restrictScalars k
  set A := b.toMatrix b'
  have hdet : A.det ≠ 0 := by
    rw [← b.det_apply]
    exact (b.isUnit_det b').ne_zero
  obtain ⟨h1, h2⟩ := relIndex_map e (relIndex_map_mulVec x A hdet).1
  have hb : (coordLattice x (0 : ι → ℤ)).map e.toLinearMap = basisLattice b x := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      have := mem_coordLattice.1 hw i
      rw [Pi.zero_apply, ordGE_zero, mem_regular] at this
      rw [← Basis.equivFun_apply]
      change b.equivFun (b.equivFun.symm w) i ∈ x.ring
      rwa [LinearEquiv.apply_symm_apply]
    · intro hv
      refine ⟨b.equivFun v, mem_coordLattice.2 fun i => ?_, b.equivFun.symm_apply_apply v⟩
      rw [Pi.zero_apply, ordGE_zero, mem_regular, Basis.equivFun_apply]
      exact hv i
  have hb' : ((coordLattice x (0 : ι → ℤ)).map (A.mulVecLin.restrictScalars k)).map e.toLinearMap =
      basisLattice b' x := by
    have hcoord : ∀ v : V, A.mulVec (b'.equivFun v) = b.equivFun v := fun v => by
      simp only [A, Basis.equivFun_apply]
      exact b'.toMatrix_mulVec_repr b v
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩ i
      have hv : b.equivFun.symm (A.mulVec w) = b'.equivFun.symm w := by
        rw [LinearEquiv.symm_apply_eq, ← hcoord, LinearEquiv.apply_symm_apply]
      have hw' := mem_coordLattice.1 hw i
      rw [Pi.zero_apply, ordGE_zero, mem_regular] at hw'
      rw [← Basis.equivFun_apply]
      change b'.equivFun (b.equivFun.symm (A.mulVec w)) i ∈ x.ring
      rw [hv, LinearEquiv.apply_symm_apply]
      exact hw'
    · intro hv
      refine ⟨_, ⟨b'.equivFun v, mem_coordLattice.2 fun i => ?_, rfl⟩, ?_⟩
      · rw [Pi.zero_apply, ordGE_zero, mem_regular, Basis.equivFun_apply]
        exact hv i
      · change b.equivFun.symm (A.mulVec (b'.equivFun v)) = v
        rw [hcoord, LinearEquiv.symm_apply_apply]
  rw [hb, hb'] at h1 h2
  exact ⟨h1, by rw [h2, (relIndex_map_mulVec x A hdet).2, b.det_apply]⟩

end CurveField
