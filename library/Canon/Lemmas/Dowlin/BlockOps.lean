/-
The block algebra of a weighted grid at a lattice point.
-/
import Canon.Lemmas.Dowlin.BlockAlgebra
import Canon.Lemmas.Dowlin.BlockCells
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The block algebra at a lattice point

Split the grid states into those through the lattice point `c` and the others.  The operators
`Grid.blockOp` then give a `BlockAlgebra` (`Grid.blockAlgebra`), and the splitting carries the
weighted boundary to its boundary at the weights of the four cells
(`Grid.splitEquiv_weightedBoundary`).
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] (c : Fin n × Fin n)

/-- The grid states through the lattice point `c`. -/
abbrev ThroughState : Type := {x : Equiv.Perm (Fin n) // x c.1 = c.2}

/-- The grid states that do not pass through `c`. -/
abbrev OffState : Type := {x : Equiv.Perm (Fin n) // ¬ x c.1 = c.2}

/-- A map between the modules on two sets of states cut out of a map on all states. -/
noncomputable def restrictStates (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (f : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A)) :
    (Subtype P →₀ A) →ₗ[A] (Subtype Q →₀ A) :=
  Finsupp.linearCombination A fun x => Finsupp.subtypeDomain Q (f (Finsupp.single x.1 1))

/-- The entries of `restrictStates` are those of the map. -/
theorem restrictStates_single_apply (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (f : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A)) (x : Subtype P)
    (y : Subtype Q) :
    restrictStates P Q f (Finsupp.single x 1) y = f (Finsupp.single x.1 1) y.1 := by
  rw [restrictStates, Finsupp.linearCombination_single, one_smul]
  rfl

/-- A map of composites cut down to sets of states, through the two halves at `c`. -/
theorem restrictStates_comp (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (f g : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A)) :
    restrictStates P Q (g ∘ₗ f) =
      restrictStates (fun x => x c.1 = c.2) Q g ∘ₗ restrictStates P (fun x => x c.1 = c.2) f +
        restrictStates (fun x => ¬ x c.1 = c.2) Q g ∘ₗ
          restrictStates P (fun x => ¬ x c.1 = c.2) f := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, Finsupp.add_apply,
    restrictStates_single_apply]
  have hg : ∀ v : Equiv.Perm (Fin n) →₀ A,
      g v z.1 = ∑ y, v y * g (Finsupp.single y 1) z.1 := by
    intro v
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_one (v y), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]
    simp
  have hR : ∀ (R : Equiv.Perm (Fin n) → Prop) [DecidablePred R] (v : Subtype R →₀ A),
      restrictStates R Q g v z = ∑ y : Subtype R, v y * g (Finsupp.single y.1 1) z.1 := by
    intro R _ v
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_one (v y), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
      restrictStates_single_apply]
    simp
  rw [hg, hR, hR, ← Fintype.sum_subtype_add_sum_subtype (fun y => y c.1 = c.2)]
  simp only [restrictStates_single_apply]

/-- `restrictStates` of a scalar between a set of states and itself. -/
theorem restrictStates_smul_id (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (a : A) : restrictStates P P (a • (LinearMap.id :
      (Equiv.Perm (Fin n) →₀ A) →ₗ[A] Equiv.Perm (Fin n) →₀ A)) = a • LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp [restrictStates_single_apply, Finsupp.single_apply, Subtype.ext_iff]

variable (S : SignAssignment n) (w : Fin n × Fin n → A)

/-- `restrictStates` of a block operator vanishes if no rectangle of its vector joins the two
sets of states. -/
theorem restrictStates_blockOp_eq_zero (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (m : ℤ × ℤ × ℤ × ℤ)
    (h : ∀ e : EmptyRectB n, blockMult c e.rect.chain = m → P e.src → ¬ Q e.tgt) :
    restrictStates P Q (blockOp S w c m) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply, restrictStates_single_apply, blockOp, rectCount_single,
    Finsupp.finsetSum_apply]
  refine sum_eq_zero fun e he => ?_
  by_cases hm : blockMult c e.rect.chain = m
  · have hne : e.tgt ≠ y.1 := fun e' => h e hm ((mem_filter.1 he).2 ▸ x.2) (e' ▸ y.2)
    simp [hne]
  · simp [hm]

/-- A block operator of an impossible vector is zero. -/
theorem blockOp_eq_zero {m : ℤ × ℤ × ℤ × ℤ} (h : m ∉ blockClasses) : blockOp S w c m = 0 := by
  have h1 : ∀ r : EmptyRectB n, blockMult c r.rect.chain ≠ m :=
    fun r e => h (e ▸ blockMult_chain_mem c r.rect)
  simp only [blockOp, if_neg (h1 _)]
  exact rectCount_zero S

/-- From states through `c` to states through `c` there is only the vector of nothing. -/
theorem restrictStates_blockOp_through_through {m : ℤ × ℤ × ℤ × ℤ} (h : m ≠ (0, 0, 0, 0)) :
    restrictStates (fun x => x c.1 = c.2) (fun x => x c.1 = c.2) (blockOp S w c m) = 0 := by
  refine restrictStates_blockOp_eq_zero c S w _ _ m fun e hm hs ht => ?_
  have h1 := blockMult_of_src_through hs
  have h2 := blockMult_of_tgt_through ht
  rw [hm] at h1 h2
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> simp_all

/-- From states through `c` to the others there are only the vectors of `p` and `q`. -/
theorem restrictStates_blockOp_through_off {m : ℤ × ℤ × ℤ × ℤ} (h₁ : m ≠ (1, 0, 0, 0))
    (h₂ : m ≠ (0, 1, 0, 0)) :
    restrictStates (fun x => x c.1 = c.2) (fun x => ¬ x c.1 = c.2) (blockOp S w c m) = 0 := by
  refine restrictStates_blockOp_eq_zero c S w _ _ m fun e hm hs ht => ?_
  have h1 := blockMult_of_src_through hs
  rw [hm] at h1
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl
  · exact ht ((through_iff_of_blockMult_eq_zero hm).1 hs)
  all_goals simp_all

/-- From states off `c` to those through it there are only the vectors of `r` and `s`. -/
theorem restrictStates_blockOp_off_through {m : ℤ × ℤ × ℤ × ℤ} (h₁ : m ≠ (0, 0, 1, 0))
    (h₂ : m ≠ (0, 0, 0, 1)) :
    restrictStates (fun x => ¬ x c.1 = c.2) (fun x => x c.1 = c.2) (blockOp S w c m) = 0 := by
  refine restrictStates_blockOp_eq_zero c S w _ _ m fun e hm hs ht => ?_
  have h1 := blockMult_of_tgt_through ht
  rw [hm] at h1
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl
  · exact hs ((through_iff_of_blockMult_eq_zero hm).2 ht)
  all_goals simp_all

/-- Between states off `c` the single cells do not occur. -/
theorem restrictStates_blockOp_off_off {m : ℤ × ℤ × ℤ × ℤ}
    (h : m ∈ ({(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)} :
      Finset (ℤ × ℤ × ℤ × ℤ))) :
    restrictStates (fun x => ¬ x c.1 = c.2) (fun x => ¬ x c.1 = c.2) (blockOp S w c m) = 0 := by
  refine restrictStates_blockOp_eq_zero c S w _ _ m fun e hm hs ht => ?_
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact hs (src_through_of_blockMult (by rw [hm]; simp))
  · exact hs (src_through_of_blockMult (by rw [hm]; simp))
  · exact ht (tgt_through_of_blockMult (by rw [hm]; simp))
  · exact ht (tgt_through_of_blockMult (by rw [hm]; simp))

/-- `restrictStates` of zero is zero. -/
theorem restrictStates_zero (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] :
    restrictStates P Q (0 : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A)) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp [restrictStates_single_apply]

/-- `restrictStates` commutes with finite sums. -/
theorem restrictStates_sum {ι : Type*} (t : Finset ι) (P Q : Equiv.Perm (Fin n) → Prop)
    [DecidablePred Q] (f : ι → (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A)) :
    restrictStates P Q (∑ j ∈ t, f j) = ∑ j ∈ t, restrictStates P Q (f j) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp [restrictStates_single_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.finsetSum_apply]

/-- The multiplicities of a row at the four cells. -/
theorem blockMult_hAnnulus (hn : 2 ≤ n) (i : Fin n) :
    blockMult c (hAnnulus i (finRotate n i)) = if i = c.2 then (1, 0, 1, 0) else
      if i = predCircle c.2 then (0, 1, 0, 1) else (0, 0, 0, 0) := by
  have h := predCircle_ne hn c.2
  simp only [blockMult, hAnnulus_finRotate_apply hn]
  by_cases h1 : i = c.2
  · subst h1; simp [h]
  · by_cases h2 : i = predCircle c.2
    · subst h2; simp [h.symm, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The multiplicities of a column at the four cells. -/
theorem blockMult_vAnnulus (hn : 2 ≤ n) (i : Fin n) :
    blockMult c (vAnnulus i (finRotate n i)) = if i = c.1 then (1, 0, 0, 1) else
      if i = predCircle c.1 then (0, 1, 1, 0) else (0, 0, 0, 0) := by
  have h := predCircle_ne hn c.1
  simp only [blockMult, vAnnulus_finRotate_apply hn]
  by_cases h1 : i = c.1
  · subst h1; simp [h]
  · by_cases h2 : i = predCircle c.1
    · subst h2; simp [h.symm, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The product of the weights outside the block in the row `i`. -/
def rowProd (i : Fin n) : A := ∏ z, offBlock w c (z, i)

/-- The product of the weights outside the block in the column `i`. -/
def colProd (i : Fin n) : A := ∏ z, offBlock w c (i, z)

/-- The potential of the rows and columns away from `c`. -/
def awayConst : A :=
  ∑ i : Fin n, ((if i = c.2 ∨ i = predCircle c.2 then 0 else rowProd c w i) -
    (if i = c.1 ∨ i = predCircle c.1 then 0 else colProd c w i))

/-- The scalar of the composites of a given total vector. -/
theorem blockConst_eq (hn : 2 ≤ n) (m : ℤ × ℤ × ℤ × ℤ) :
    blockConst w c m =
      (if m = (0, 0, 0, 0) then awayConst c w else 0) +
      (if m = (1, 0, 1, 0) then rowProd c w c.2 else 0) +
      (if m = (0, 1, 0, 1) then rowProd c w (predCircle c.2) else 0) -
      (if m = (1, 0, 0, 1) then colProd c w c.1 else 0) -
      (if m = (0, 1, 1, 0) then colProd c w (predCircle c.1) else 0) := by
  have h1 := predCircle_ne hn c.1
  have h2 := predCircle_ne hn c.2
  have hr : ∀ i, (if blockMult c (hAnnulus i (finRotate n i)) = m then rowProd c w i else 0) =
      (if m = (0, 0, 0, 0) then (if i = c.2 ∨ i = predCircle c.2 then 0 else rowProd c w i)
        else 0) +
      (if i = c.2 then (if m = (1, 0, 1, 0) then rowProd c w i else 0) else 0) +
      (if i = predCircle c.2 then (if m = (0, 1, 0, 1) then rowProd c w i else 0) else 0) := by
    intro i
    rw [blockMult_hAnnulus c hn]
    by_cases e1 : i = c.2
    · subst e1; simp [h2.symm, eq_comm]
    · by_cases e2 : i = predCircle c.2 <;> simp [e1, e2, h2, eq_comm]
  have hc : ∀ i, (if blockMult c (vAnnulus i (finRotate n i)) = m then colProd c w i else 0) =
      (if m = (0, 0, 0, 0) then (if i = c.1 ∨ i = predCircle c.1 then 0 else colProd c w i)
        else 0) +
      (if i = c.1 then (if m = (1, 0, 0, 1) then colProd c w i else 0) else 0) +
      (if i = predCircle c.1 then (if m = (0, 1, 1, 0) then colProd c w i else 0) else 0) := by
    intro i
    rw [blockMult_vAnnulus c hn]
    by_cases e1 : i = c.1
    · subst e1; simp [h1.symm, eq_comm]
    · by_cases e2 : i = predCircle c.1 <;> simp [e1, e2, h1, eq_comm]
  change ∑ i, ((if blockMult c (hAnnulus i (finRotate n i)) = m then rowProd c w i else 0) -
    if blockMult c (vAnnulus i (finRotate n i)) = m then colProd c w i else 0) = _
  simp only [hr, hc, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, awayConst]
  split_ifs <;> (try subst m) <;> simp_all

/-- The coefficient of the square of the boundary with total vector `m`, between two sets of
states. -/
theorem sum_restrictStates_blockOp (hn : 2 ≤ n) (P Q : Equiv.Perm (Fin n) → Prop)
    [DecidablePred Q] (m : ℤ × ℤ × ℤ × ℤ) :
    ∑ a ∈ blockClasses,
      (restrictStates (fun x => x c.1 = c.2) Q (blockOp S w c (m - a)) ∘ₗ
          restrictStates P (fun x => x c.1 = c.2) (blockOp S w c a) +
        restrictStates (fun x => ¬ x c.1 = c.2) Q (blockOp S w c (m - a)) ∘ₗ
          restrictStates P (fun x => ¬ x c.1 = c.2) (blockOp S w c a)) =
      restrictStates P Q (blockConst w c m • LinearMap.id) := by
  rw [← sum_blockOp_comp_blockOp S w c hn, restrictStates_sum]
  exact sum_congr rfl fun a _ => (restrictStates_comp c P Q _ _).symm

set_option maxHeartbeats 2000000 in
/-- **The block algebra of a weighted grid at `c`.** -/
noncomputable def blockAlgebra (hn : 2 ≤ n) :
    BlockAlgebra A (ThroughState c →₀ A) (OffState c →₀ A) := by
  refine
    { rN := rowProd c w c.2
      rS := rowProd c w (predCircle c.2)
      cW := colProd c w (predCircle c.1)
      cE := colProd c w c.1
      omega := awayConst c w
      dX := restrictStates (fun x => x c.1 = c.2)
        (fun x => x c.1 = c.2) (blockOp S w c (0, 0, 0, 0))
      dY := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (0, 0, 0, 0))
      psiP := restrictStates (fun x => x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (1, 0, 0, 0))
      psiQ := restrictStates (fun x => x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (0, 1, 0, 0))
      phiR := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => x c.1 = c.2) (blockOp S w c (0, 0, 1, 0))
      phiS := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => x c.1 = c.2) (blockOp S w c (0, 0, 0, 1))
      north := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (1, 0, 1, 0))
      south := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (0, 1, 0, 1))
      west := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (0, 1, 1, 0))
      east := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (1, 0, 0, 1))
      inner := restrictStates (fun x => ¬ x c.1 = c.2)
        (fun x => ¬ x c.1 = c.2) (blockOp S w c (1, 1, 1, 1))
      dX_dX := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 0, 0, 0)) z
        ?_
      dY_dY := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 0, 0, 0)) z
        ?_
      dY_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 0, 0, 0)) z
        ?_
      dY_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 1, 0, 0)) z
        ?_
      dX_phiR := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 0, 1, 0)) z
        ?_
      dX_phiS := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 0, 0, 1)) z
        ?_
      phiR_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 0, 1, 0)) z
        ?_
      phiS_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 1, 0, 1)) z
        ?_
      phiR_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 1, 1, 0)) z
        ?_
      phiS_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 0, 0, 1)) z
        ?_
      dY_north := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 0, 1, 0)) z
        ?_
      dY_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 1, 0, 1)) z
        ?_
      dY_west := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 1, 1, 0)) z
        ?_
      dY_east := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 0, 0, 1)) z
        ?_
      dY_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 1, 1, 1)) z
        ?_
      north_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 0, 1, 0)) z
        ?_
      south_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 2, 0, 1)) z
        ?_
      west_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 2, 1, 0)) z
        ?_
      east_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 0, 0, 1)) z
        ?_
      north_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 1, 1, 0)) z
        ?_
      east_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 1, 0, 1)) z
        ?_
      inner_psiP := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 1, 1, 1)) z
        ?_
      inner_psiQ := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 2, 1, 1)) z
        ?_
      phiR_north := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 0, 2, 0)) z
        ?_
      phiS_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 1, 0, 2)) z
        ?_
      phiR_west := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 1, 2, 0)) z
        ?_
      phiS_east := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 0, 0, 2)) z
        ?_
      phiR_east := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 0, 1, 1)) z
        ?_
      phiR_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (0, 1, 1, 1)) z
        ?_
      phiR_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 1, 2, 1)) z
        ?_
      phiS_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => x c.1 = c.2) (1, 1, 1, 2)) z
        ?_
      north_north := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 0, 2, 0)) z
        ?_
      south_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 2, 0, 2)) z
        ?_
      west_west := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 2, 2, 0)) z
        ?_
      east_east := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 0, 0, 2)) z
        ?_
      inner_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 2, 2, 2)) z
        ?_
      west_north := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 1, 2, 0)) z
        ?_
      east_north := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 0, 1, 1)) z
        ?_
      west_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (0, 2, 1, 1)) z
        ?_
      east_south := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 1, 0, 2)) z
        ?_
      north_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 1, 2, 1)) z
        ?_
      south_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 2, 1, 2)) z
        ?_
      west_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (1, 2, 2, 1)) z
        ?_
      east_inner := fun z =>
        have h := LinearMap.congr_fun (sum_restrictStates_blockOp c S w hn
          (fun x => ¬ x c.1 = c.2)
          (fun x => ¬ x c.1 = c.2) (2, 1, 1, 2)) z
        ?_ }
  all_goals
    rw [blockConst_eq c w hn] at h
    simp (config := {decide := true}) only [blockClasses, Finset.sum_insert, Finset.sum_singleton,
        mem_insert, mem_singleton, Prod.mk_sub_mk, Int.reduceSub, blockOp_eq_zero,
        restrictStates_zero,
        restrictStates_blockOp_through_through, restrictStates_blockOp_through_off,
        restrictStates_blockOp_off_through, restrictStates_blockOp_off_off, not_false_eq_true,
        ne_eq,
        restrictStates_smul_id, LinearMap.zero_comp,
        LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, zero_smul, zero_add, add_zero, sub_zero,
        if_true, if_false] at h
    linear_combination (norm := module) h

/-- The states split into those through `c` and the others. -/
noncomputable def splitEquiv :
    (Equiv.Perm (Fin n) →₀ A) ≃ₗ[A] (ThroughState c →₀ A) × (OffState c →₀ A) :=
  (Finsupp.domLCongr (Equiv.sumCompl fun x : Equiv.Perm (Fin n) => x c.1 = c.2).symm).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp A)

/-- The splitting, on a state through `c` and at the entries. -/
theorem splitEquiv_apply (v : Equiv.Perm (Fin n) →₀ A) :
    splitEquiv c v = (v.subtypeDomain fun x => x c.1 = c.2,
      v.subtypeDomain fun x => ¬ x c.1 = c.2) := by
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    simp [splitEquiv, Finsupp.equivMapDomain_apply]

/-- **The weighted boundary in block form.** -/
theorem splitEquiv_weightedBoundary (hn : 2 ≤ n) (v : Equiv.Perm (Fin n) →₀ A) :
    splitEquiv c (weightedBoundary S w v) =
      (blockAlgebra c S w hn).boundary (w c) (w (predCircle c.1, predCircle c.2))
        (w (predCircle c.1, c.2)) (w (c.1, predCircle c.2)) (splitEquiv c v) := by
  refine LinearMap.congr_fun (f := (splitEquiv c).toLinearMap ∘ₗ weightedBoundary S w)
    (g := (blockAlgebra c S w hn).boundary (w c) (w (predCircle c.1, predCircle c.2))
      (w (predCircle c.1, c.2)) (w (c.1, predCircle c.2)) ∘ₗ (splitEquiv c).toLinearMap) ?_ v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, splitEquiv_apply]
  by_cases hx : x c.1 = c.2
  · have h1 : ((Finsupp.single x (1 : A)).subtypeDomain fun z => z c.1 = c.2) =
        Finsupp.single ⟨x, hx⟩ 1 := by
      ext y
      simp [Finsupp.single_apply, Subtype.ext_iff]
    have h2 : ((Finsupp.single x (1 : A)).subtypeDomain fun z => ¬ z c.1 = c.2) = 0 := by
      ext y
      have : x ≠ y.1 := fun e => y.2 (e ▸ hx)
      simp [this]
    rw [h1, h2, BlockAlgebra.boundary_apply]
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
    all_goals
      have hz := fun (m : ℤ × ℤ × ℤ × ℤ) (hm : m ≠ (0, 0, 0, 0)) =>
        restrictStates_blockOp_through_through c S w hm
      have ho := fun (m : ℤ × ℤ × ℤ × ℤ) (h₁ : m ≠ (1, 0, 0, 0)) (h₂ : m ≠ (0, 1, 0, 0)) =>
        restrictStates_blockOp_through_off c S w h₁ h₂
      simp only [weightedBoundary_eq_sum_blockOp S w c hn, Finsupp.subtypeDomain_apply,
        LinearMap.coe_sum, Finset.sum_apply, Finsupp.finsetSum_apply, LinearMap.smul_apply,
        Finsupp.smul_apply, Finsupp.add_apply, map_zero, smul_zero, add_zero]
      simp only [← restrictStates_single_apply _ _ _ (⟨x, hx⟩ : ThroughState c) y]
      simp (config := {decide := true}) [blockClasses, blockAlgebra, blockMonomial, hz, ho]
  · have h1 : ((Finsupp.single x (1 : A)).subtypeDomain fun z => z c.1 = c.2) = 0 := by
      ext y
      have : x ≠ y.1 := fun e => hx (e ▸ y.2)
      simp [this]
    have h2 : ((Finsupp.single x (1 : A)).subtypeDomain fun z => ¬ z c.1 = c.2) =
        Finsupp.single ⟨x, hx⟩ 1 := by
      ext y
      simp [Finsupp.single_apply, Subtype.ext_iff]
    rw [h1, h2, BlockAlgebra.boundary_apply]
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
    all_goals
      have hz := fun (m : ℤ × ℤ × ℤ × ℤ) (h₁ : m ≠ (0, 0, 1, 0)) (h₂ : m ≠ (0, 0, 0, 1)) =>
        restrictStates_blockOp_off_through c S w h₁ h₂
      have ho := fun (m : ℤ × ℤ × ℤ × ℤ) (h : m ∈ ({(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
          (0, 0, 0, 1)} : Finset (ℤ × ℤ × ℤ × ℤ))) =>
        restrictStates_blockOp_off_off c S w h
      simp only [weightedBoundary_eq_sum_blockOp S w c hn, Finsupp.subtypeDomain_apply,
        LinearMap.coe_sum, Finset.sum_apply, Finsupp.finsetSum_apply, LinearMap.smul_apply,
        Finsupp.smul_apply, Finsupp.add_apply, map_zero, smul_zero, zero_add]
      simp only [← restrictStates_single_apply _ _ _ (⟨x, hx⟩ : OffState c) y]
      simp (config := {decide := true}) [blockClasses, blockAlgebra, blockMonomial, hz, ho]
      try ring

end Grid
