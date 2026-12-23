import Canon.Lemmas.DerivedGeometry.Postnikov.HomogeneousIdeal
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareZeroSquare

/-!
# The Postnikov tower of a connective commutative dg algebra

For a connective `A` the stage `P n` is the quotient of `A` by the elements of degree above `n`
and the boundaries of degree `n`: it has the homology of `A` up to degree `n` and nothing above.
The cycles `I` of degree `n + 1` of `P (n + 1)` are a square-zero ideal, annihilated by the ideal
`J` of the positive degrees and the boundaries of degree zero, and `P (n + 1) ⧸ I → P n` is
surjective with acyclic kernel. So `DerivedGeometry.SquareZeroIdeals` applies to every step.

## Main definitions

* `DerivedGeometry.postnikov hA n`, `DerivedGeometry.postnikovMap`,
  `DerivedGeometry.postnikovStep`: the tower.
* `DerivedGeometry.postnikovSquareZero`: the square-zero ideals of a step.
* `DerivedGeometry.postnikovForget`: the map `P (n + 1) ⧸ I → P n`.

## Main results

* `DerivedGeometry.exists_postnikovForget_primitive`: its kernel is acyclic.
* `DerivedGeometry.exists_eq_postnikovMap`, `DerivedGeometry.eq_of_postnikovMap_eq`: the algebra
  agrees with the stage `n` below degree `n`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGQuotient

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- An element of negative degree of a connective algebra is zero. -/
theorem eq_zero_of_connective (hA : ∀ i < 0, A.obj.deg i = ⊥) {i : ℤ} {x : A.obj.carrier}
    (hi : i < 0) (hx : x ∈ A.obj.deg i) : x = 0 := by
  rwa [hA i hi, Submodule.mem_bot] at hx

/-- In a connective algebra a degree-zero multiple of a boundary is a boundary. -/
theorem mul_mem_boundaries (hA : ∀ i < 0, A.obj.deg i = ⊥) {j : ℤ} {a x : A.obj.carrier}
    (ha : a ∈ A.obj.deg 0) (hx : x ∈ (A.obj.deg j).map A.obj.d) :
    a * x ∈ (A.obj.deg j).map A.obj.d := by
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨a * w, ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded ha hw
  · rw [A.obj.d_mul w ha, eq_zero_of_connective hA (show (0 : ℤ) - 1 < 0 by omega)
      (A.obj.d_mem ha)]
    simp

/-- A degree-zero element commutes with everything homogeneous. -/
theorem mul_comm_of_mem_zero {j : ℤ} {a x : A.obj.carrier} (ha : a ∈ A.obj.deg 0)
    (hx : x ∈ A.obj.deg j) : x * a = a * x := by
  rw [A.property hx ha]
  simp

variable (A) in
/-- The part of degree `i` of the kernel of the stage `n`. -/
noncomputable def postnikovDeg (n : ℕ) (i : ℤ) : Submodule k A.obj.carrier :=
  if i < n then ⊥ else if i = n then (A.obj.deg (n + 1)).map A.obj.d else A.obj.deg i

/-- The kernel of a stage is made of homogeneous elements. -/
theorem postnikovDeg_le (n : ℕ) (i : ℤ) : postnikovDeg A n i ≤ A.obj.deg i := by
  unfold postnikovDeg
  split_ifs with h₁ h₂
  · exact bot_le
  · subst h₂
    rintro _ ⟨w, hw, rfl⟩
    simpa using A.obj.d_mem hw
  · exact le_rfl

/-- Below `n` the kernel of the stage `n` is zero. -/
theorem eq_zero_of_mem_postnikovDeg {n : ℕ} {i : ℤ} (h : i < n) {x : A.obj.carrier}
    (hx : x ∈ postnikovDeg A n i) : x = 0 := by
  rwa [postnikovDeg, if_pos h, Submodule.mem_bot] at hx

/-- In degree `n` the kernel of the stage `n` consists of the boundaries. -/
theorem postnikovDeg_self (n : ℕ) :
    postnikovDeg A n n = (A.obj.deg (n + 1)).map A.obj.d := by
  rw [postnikovDeg, if_neg (lt_irrefl _), if_pos rfl]

/-- Above `n` the kernel of the stage `n` is everything. -/
theorem postnikovDeg_of_lt {n : ℕ} {i : ℤ} (h : (n : ℤ) < i) :
    postnikovDeg A n i = A.obj.deg i := by
  rw [postnikovDeg, if_neg h.not_gt, if_neg h.ne']

/-- The kernel of a stage is stable under multiplication from the left. -/
theorem mul_mem_postnikovDeg (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) ⦃i j : ℤ⦄
    ⦃a x : A.obj.carrier⦄ (ha : a ∈ A.obj.deg i) (hx : x ∈ postnikovDeg A n j) :
    a * x ∈ postnikovDeg A n (i + j) := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [eq_zero_of_connective hA hi ha, zero_mul]
    exact zero_mem _
  · rw [zero_add]
    rcases lt_trichotomy j (n : ℤ) with hj | rfl | hj
    · rw [eq_zero_of_mem_postnikovDeg hj hx, mul_zero]
      exact zero_mem _
    · rw [postnikovDeg_self] at hx ⊢
      exact mul_mem_boundaries hA ha hx
    · rw [postnikovDeg_of_lt hj] at hx ⊢
      simpa using SetLike.mul_mem_graded ha hx
  · by_cases hj : j < n
    · rw [eq_zero_of_mem_postnikovDeg hj hx, mul_zero]
      exact zero_mem _
    · rw [postnikovDeg_of_lt (by omega)]
      exact SetLike.mul_mem_graded ha (postnikovDeg_le n j hx)

/-- The kernel of a stage is stable under multiplication from the right. -/
theorem mul_mem_postnikovDeg' (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) ⦃i j : ℤ⦄
    ⦃a x : A.obj.carrier⦄ (ha : a ∈ A.obj.deg i) (hx : x ∈ postnikovDeg A n j) :
    x * a ∈ postnikovDeg A n (j + i) := by
  rw [add_comm j i, A.property (postnikovDeg_le n j hx) ha]
  exact zsmul_mem (mul_mem_postnikovDeg hA n ha hx) _

/-- The kernel of a stage is stable under the differential. -/
theorem d_mem_postnikovDeg (n : ℕ) ⦃i : ℤ⦄ ⦃x : A.obj.carrier⦄ (hx : x ∈ postnikovDeg A n i) :
    A.obj.d x ∈ postnikovDeg A n (i - 1) := by
  rcases lt_trichotomy i (n : ℤ) with hi | rfl | hi
  · rw [eq_zero_of_mem_postnikovDeg hi hx, map_zero]
    exact zero_mem _
  · rw [postnikovDeg_self] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [A.obj.d_d]
    exact zero_mem _
  · rw [postnikovDeg_of_lt hi] at hx
    by_cases h : i = (n : ℤ) + 1
    · subst h
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by omega, postnikovDeg_self]
      exact ⟨x, hx, rfl⟩
    · rw [postnikovDeg_of_lt (by omega)]
      exact A.obj.d_mem hx

variable (hA : ∀ i < 0, A.obj.deg i = ⊥)

/-- The kernel of the stage `n`. -/
noncomputable def postnikovIdeal (n : ℕ) : TwoSidedIdeal A.obj.carrier :=
  homogeneousIdeal (postnikovDeg A n) (mul_mem_postnikovDeg hA n) (mul_mem_postnikovDeg' hA n)

/-- The kernel of a stage is a dg ideal. -/
theorem isDGIdeal_postnikovIdeal (n : ℕ) : IsDGIdeal A.obj (postnikovIdeal hA n) :=
  isDGIdeal_homogeneousIdeal (postnikovDeg_le n) (d_mem_postnikovDeg n)

/-- The stage `n` of the Postnikov tower. -/
noncomputable def postnikov (n : ℕ) : CommDGAlgCat.{u} k :=
  commQuotient (isDGIdeal_postnikovIdeal hA n)

/-- The map to the stage `n`. -/
noncomputable def postnikovMap (n : ℕ) : A ⟶ postnikov hA n :=
  commQuotientMap (isDGIdeal_postnikovIdeal hA n)

/-- The kernel of the map to a stage in one degree. -/
theorem postnikovMap_eq_zero_iff {n : ℕ} {i : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg i) :
    (postnikovMap hA n).hom.toAlgHom x = 0 ↔ x ∈ postnikovDeg A n i :=
  commQuotientMap_eq_zero_iff.trans
    ⟨mem_of_mem_homogeneousIdeal (postnikovDeg_le n) hx, mem_homogeneousIdeal_of_mem⟩

/-- Every element of a stage of degree `i` comes from one of the algebra. -/
theorem exists_eq_postnikovMap {n : ℕ} {i : ℤ} {q : (postnikov hA n).obj.carrier}
    (hq : q ∈ (postnikov hA n).obj.deg i) :
    ∃ x ∈ A.obj.deg i, (postnikovMap hA n).hom.toAlgHom x = q :=
  exists_commQuotientMap_eq hq

/-- Below degree `n` the map to the stage `n` is injective. -/
theorem eq_of_postnikovMap_eq {n : ℕ} {i : ℤ} (h : i < n) {x y : A.obj.carrier}
    (hx : x ∈ A.obj.deg i) (hy : y ∈ A.obj.deg i)
    (hxy : (postnikovMap hA n).hom.toAlgHom x = (postnikovMap hA n).hom.toAlgHom y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_mem_postnikovDeg h ((postnikovMap_eq_zero_iff hA (sub_mem hx hy)).1
    (by rw [map_sub, hxy, sub_self])))

/-- A stage vanishes above its degree. -/
theorem eq_zero_of_lt_deg {n : ℕ} {i : ℤ} (h : (n : ℤ) < i)
    {q : (postnikov hA n).obj.carrier} (hq : q ∈ (postnikov hA n).obj.deg i) : q = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_postnikovMap hA hq
  exact (postnikovMap_eq_zero_iff hA hx).2 (by rwa [postnikovDeg_of_lt h])

/-- A stage is connective. -/
theorem postnikov_connective (n : ℕ) : ∀ i < 0, (postnikov hA n).obj.deg i = ⊥ := fun i hi =>
  (Submodule.eq_bot_iff _).2 fun q hq => by
    obtain ⟨x, hx, rfl⟩ := exists_eq_postnikovMap hA hq
    rw [eq_zero_of_connective hA hi hx, map_zero]

/-- The kernels of the stages decrease. -/
theorem postnikovDeg_succ_le (n : ℕ) (i : ℤ) :
    postnikovDeg A (n + 1) i ≤ postnikovDeg A n i := fun x hx => by
  by_cases h : (n : ℤ) < i
  · rw [postnikovDeg_of_lt h]
    exact postnikovDeg_le _ i hx
  · rw [eq_zero_of_mem_postnikovDeg (by push_cast; omega) hx]
    exact zero_mem _

/-- The step `P (n + 1) → P n`. -/
noncomputable def postnikovStep (n : ℕ) : postnikov hA (n + 1) ⟶ postnikov hA n :=
  desc (isDGIdeal_postnikovIdeal hA (n + 1)) (postnikovMap hA n) fun x hx => by
    classical
    rw [← sum_support_decompose A.obj.deg x, map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      (postnikovMap_eq_zero_iff hA (decompose A.obj.deg x i).2).2
        (postnikovDeg_succ_le n i (component_mem_of_mem_homogeneousIdeal
          (postnikovDeg_le (n + 1)) hx i))

/-- The steps commute with the maps from the algebra. -/
@[reassoc (attr := simp)]
theorem postnikovMap_step (n : ℕ) :
    postnikovMap hA (n + 1) ≫ postnikovStep hA n = postnikovMap hA n :=
  commQuotientMap_desc _ _

/-- An element of degree `n` killed by a step is a boundary. -/
theorem exists_eq_d_of_step_eq_zero {n : ℕ} {x : (postnikov hA (n + 1)).obj.carrier}
    (hx : x ∈ (postnikov hA (n + 1)).obj.deg n)
    (h : (postnikovStep hA n).hom.toAlgHom x = 0) :
    ∃ w ∈ (postnikov hA (n + 1)).obj.deg (n + 1), (postnikov hA (n + 1)).obj.d w = x := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_postnikovMap hA hx
  obtain ⟨w, hw, rfl⟩ : a ∈ (A.obj.deg (n + 1)).map A.obj.d := by
    rw [← postnikovDeg_self]
    exact (postnikovMap_eq_zero_iff hA ha).1 h
  exact ⟨_, (postnikovMap hA (n + 1)).hom.map_mem hw,
    ((postnikovMap hA (n + 1)).hom.map_d w).symm⟩

/-- The cycles of degree `n + 1` of the stage `n + 1`. -/
noncomputable def topCycles (n : ℕ) (i : ℤ) : Submodule k (postnikov hA (n + 1)).obj.carrier :=
  if i = n + 1 then (postnikov hA (n + 1)).obj.deg i ⊓ LinearMap.ker (postnikov hA (n + 1)).obj.d
  else ⊥

/-- The top cycles are homogeneous. -/
theorem topCycles_le (n : ℕ) (i : ℤ) :
    topCycles hA n i ≤ (postnikov hA (n + 1)).obj.deg i := by
  unfold topCycles
  split_ifs
  · exact inf_le_left
  · exact bot_le

/-- A member of the top cycles is a cycle of degree `n + 1` or zero. -/
theorem mem_topCycles {n : ℕ} {i : ℤ} {x : (postnikov hA (n + 1)).obj.carrier}
    (hx : x ∈ topCycles hA n i) :
    x = 0 ∨ i = n + 1 ∧ (postnikov hA (n + 1)).obj.d x = 0 := by
  unfold topCycles at hx
  split_ifs at hx with h
  · exact Or.inr ⟨h, hx.2⟩
  · exact Or.inl ((Submodule.mem_bot k).1 hx)

/-- The top cycles are stable under multiplication from the left. -/
theorem mul_mem_topCycles (n : ℕ) ⦃i j : ℤ⦄ ⦃a x : (postnikov hA (n + 1)).obj.carrier⦄
    (ha : a ∈ (postnikov hA (n + 1)).obj.deg i) (hx : x ∈ topCycles hA n j) :
    a * x ∈ topCycles hA n (i + j) := by
  obtain rfl | ⟨rfl, hd⟩ := mem_topCycles hA hx
  · rw [mul_zero]
    exact zero_mem _
  have hax := SetLike.mul_mem_graded ha (topCycles_le hA n _ hx)
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi ha, zero_mul]
    exact zero_mem _
  · rw [topCycles, if_pos (zero_add _)]
    refine ⟨hax, ?_⟩
    show (postnikov hA (n + 1)).obj.d (a * x) = 0
    rw [(postnikov hA (n + 1)).obj.d_mul x ha, hd,
      eq_zero_of_connective (postnikov_connective hA (n + 1)) (show (0 : ℤ) - 1 < 0 by omega)
        ((postnikov hA (n + 1)).obj.d_mem ha)]
    simp
  · rw [eq_zero_of_lt_deg hA (by push_cast; omega) hax]
    exact zero_mem _

/-- The top cycles are stable under multiplication from the right. -/
theorem mul_mem_topCycles' (n : ℕ) ⦃i j : ℤ⦄ ⦃a x : (postnikov hA (n + 1)).obj.carrier⦄
    (ha : a ∈ (postnikov hA (n + 1)).obj.deg i) (hx : x ∈ topCycles hA n j) :
    x * a ∈ topCycles hA n (j + i) := by
  rw [add_comm j i, (postnikov hA (n + 1)).property (topCycles_le hA n j hx) ha]
  exact zsmul_mem (mul_mem_topCycles hA n ha hx) _

/-- The positive degrees and the boundaries of degree zero of a stage. -/
noncomputable def augmentationDeg (n : ℕ) (i : ℤ) :
    Submodule k (postnikov hA n).obj.carrier :=
  if i = 0 then ((postnikov hA n).obj.deg 1).map (postnikov hA n).obj.d
  else (postnikov hA n).obj.deg i

/-- The augmentation is homogeneous. -/
theorem augmentationDeg_le (n : ℕ) (i : ℤ) :
    augmentationDeg hA n i ≤ (postnikov hA n).obj.deg i := by
  unfold augmentationDeg
  split_ifs with h
  · subst h
    rintro _ ⟨w, hw, rfl⟩
    simpa using (postnikov hA n).obj.d_mem hw
  · exact le_rfl

/-- The augmentation is stable under multiplication from the left. -/
theorem mul_mem_augmentationDeg (n : ℕ) ⦃i j : ℤ⦄ ⦃a x : (postnikov hA n).obj.carrier⦄
    (ha : a ∈ (postnikov hA n).obj.deg i) (hx : x ∈ augmentationDeg hA n j) :
    a * x ∈ augmentationDeg hA n (i + j) := by
  by_cases h : i + j = 0
  · rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [eq_zero_of_connective (postnikov_connective hA n) hi ha, zero_mul]
      exact zero_mem _
    · obtain rfl : j = 0 := by omega
      rw [zero_add]
      rw [augmentationDeg, if_pos rfl] at hx ⊢
      exact mul_mem_boundaries (postnikov_connective hA n) ha hx
    · rw [eq_zero_of_connective (postnikov_connective hA n) (show j < 0 by omega)
        (augmentationDeg_le hA n j hx), mul_zero]
      exact zero_mem _
  · rw [augmentationDeg, if_neg h]
    exact SetLike.mul_mem_graded ha (augmentationDeg_le hA n j hx)

/-- The augmentation is stable under multiplication from the right. -/
theorem mul_mem_augmentationDeg' (n : ℕ) ⦃i j : ℤ⦄ ⦃a x : (postnikov hA n).obj.carrier⦄
    (ha : a ∈ (postnikov hA n).obj.deg i) (hx : x ∈ augmentationDeg hA n j) :
    x * a ∈ augmentationDeg hA n (j + i) := by
  rw [add_comm j i, (postnikov hA n).property (augmentationDeg_le hA n j hx) ha]
  exact zsmul_mem (mul_mem_augmentationDeg hA n ha hx) _

/-- The augmentation is stable under the differential. -/
theorem d_mem_augmentationDeg (n : ℕ) ⦃i : ℤ⦄ ⦃x : (postnikov hA n).obj.carrier⦄
    (hx : x ∈ augmentationDeg hA n i) :
    (postnikov hA n).obj.d x ∈ augmentationDeg hA n (i - 1) := by
  have hdx := (postnikov hA n).obj.d_mem (augmentationDeg_le hA n i hx)
  by_cases h : i - 1 = 0
  · rw [augmentationDeg, if_pos h]
    exact ⟨x, (show i = 1 by omega) ▸ augmentationDeg_le hA n i hx, rfl⟩
  · rw [augmentationDeg, if_neg h]
    exact hdx

/-- The cycles of degree `n + 1` form a square-zero ideal annihilated by the augmentation. -/
noncomputable def postnikovSquareZero (n : ℕ) : SquareZeroIdeals (postnikov hA (n + 1)) where
  ker := homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n) (mul_mem_topCycles' hA n)
  ann := homogeneousIdeal (augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg hA (n + 1))
    (mul_mem_augmentationDeg' hA (n + 1))
  isDGIdeal_ker := isDGIdeal_homogeneousIdeal (topCycles_le hA n) fun i x hx => by
    obtain rfl | ⟨-, hd⟩ := mem_topCycles hA hx
    · rw [map_zero]
      exact zero_mem _
    · rw [hd]
      exact zero_mem _
  isDGIdeal_ann := isDGIdeal_homogeneousIdeal (augmentationDeg_le hA (n + 1))
    (d_mem_augmentationDeg hA (n + 1))
  le x hx := by
    classical
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x]
    refine sum_mem fun i _ => ?_
    have h := component_mem_of_mem_homogeneousIdeal (topCycles_le hA n) hx i
    obtain h₀ | ⟨rfl, -⟩ := mem_topCycles hA h
    · rw [h₀]
      exact zero_mem _
    · refine mem_homogeneousIdeal_of_mem (i := (n : ℤ) + 1) ?_
      rw [augmentationDeg, if_neg (by omega)]
      exact topCycles_le hA n _ h
  mul_eq_zero x hx y hy := by
    classical
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x,
      ← sum_support_decompose (postnikov hA (n + 1)).obj.deg y, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hxi := component_mem_of_mem_homogeneousIdeal (augmentationDeg_le hA (n + 1)) hx i
    have hyj := component_mem_of_mem_homogeneousIdeal (topCycles_le hA n) hy j
    obtain h₀ | ⟨rfl, hd⟩ := mem_topCycles hA hyj
    · rw [h₀, mul_zero]
    have hxy := SetLike.mul_mem_graded (augmentationDeg_le hA (n + 1) i hxi)
      (topCycles_le hA n _ hyj)
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi
        (augmentationDeg_le hA (n + 1) i hxi), zero_mul]
    · rw [augmentationDeg, if_pos rfl] at hxi
      obtain ⟨w, hw, hw'⟩ := hxi
      have hwy : w * (decompose (postnikov hA (n + 1)).obj.deg y ((n : ℤ) + 1) :
          (postnikov hA (n + 1)).obj.carrier) = 0 :=
        eq_zero_of_lt_deg hA (by push_cast; omega)
          (SetLike.mul_mem_graded hw (topCycles_le hA n _ hyj))
      have := congrArg (postnikov hA (n + 1)).obj.d hwy
      rw [(postnikov hA (n + 1)).obj.d_mul _ hw, hd, mul_zero, smul_zero, add_zero,
        map_zero, hw'] at this
      exact this
    · exact eq_zero_of_lt_deg hA (by push_cast; omega) hxy

/-- An element of the stage `n + 1` in the square-zero ideal is killed by the step. -/
theorem postnikovStep_eq_zero {n : ℕ} {x : (postnikov hA (n + 1)).obj.carrier}
    (hx : x ∈ (postnikovSquareZero hA n).ker) :
    (postnikovStep hA n).hom.toAlgHom x = 0 := by
  classical
  replace hx : x ∈ homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n)
    (mul_mem_topCycles' hA n) := hx
  rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := component_mem_of_mem_homogeneousIdeal (topCycles_le hA n) hx i
  obtain h₀ | ⟨rfl, -⟩ := mem_topCycles hA h
  · rw [h₀, map_zero]
  · exact eq_zero_of_lt_deg hA (lt_add_one _)
      ((postnikovStep hA n).hom.map_mem (topCycles_le hA n _ h))

/-- The map `P (n + 1) ⧸ I → P n`. -/
noncomputable def postnikovForget (n : ℕ) :
    commQuotient (postnikovSquareZero hA n).isDGIdeal_ker ⟶ postnikov hA n :=
  desc _ (postnikovStep hA n) fun _ hx => postnikovStep_eq_zero hA hx

/-- The composite with the quotient is the step. -/
@[reassoc (attr := simp)]
theorem commQuotientMap_postnikovForget (n : ℕ) :
    commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker ≫ postnikovForget hA n =
      postnikovStep hA n :=
  commQuotientMap_desc _ _

/-- The forgetful map is surjective. -/
theorem postnikovForget_surjective (n : ℕ) :
    Function.Surjective (postnikovForget hA n).hom.toAlgHom := fun q => by
  obtain ⟨a, rfl⟩ := commQuotientMap_surjective q
  exact ⟨(commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker).hom.toAlgHom
    ((postnikovMap hA (n + 1)).hom.toAlgHom a), rfl⟩

/-- The kernel of the forgetful map is acyclic. -/
theorem exists_postnikovForget_primitive {n : ℕ} {m : ℤ}
    {q : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.carrier}
    (hq : q ∈ (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.deg m)
    (hq₀ : (postnikovForget hA n).hom.toAlgHom q = 0)
    (hdq : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.d q = 0) :
    ∃ b ∈ (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.deg (m + 1),
      (postnikovForget hA n).hom.toAlgHom b = 0 ∧
        (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.d b = q := by
  obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
  replace hq₀ : (postnikovStep hA n).hom.toAlgHom x = 0 := hq₀
  have hzero : ∀ b : (postnikov hA (n + 1)).obj.carrier, b = 0 →
      (commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker).hom.toAlgHom b = 0 :=
    fun b hb => by rw [hb, map_zero]
  rcases lt_trichotomy m (n : ℤ) with hm | rfl | hm
  · obtain ⟨a, ha, rfl⟩ := exists_eq_postnikovMap hA hx
    have ha₀ : a = 0 := eq_of_postnikovMap_eq hA hm ha (zero_mem _)
      (by rw [map_zero]; exact hq₀)
    refine ⟨0, zero_mem _, map_zero _, ?_⟩
    rw [map_zero, ha₀, map_zero, map_zero]
  · obtain ⟨w, hw, rfl⟩ := exists_eq_d_of_step_eq_zero hA hx hq₀
    exact ⟨_, (commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker).hom.map_mem hw,
      eq_zero_of_lt_deg hA (lt_add_one _) ((postnikovStep hA n).hom.map_mem hw),
      ((commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker).hom.map_d w).symm⟩
  · refine ⟨0, zero_mem _, map_zero _, ?_⟩
    rw [map_zero]
    by_cases h : m = (n : ℤ) + 1
    · subst h
      have hdx : (postnikov hA (n + 1)).obj.d x ∈ homogeneousIdeal (topCycles hA n)
          (mul_mem_topCycles hA n) (mul_mem_topCycles' hA n) :=
        (commQuotientMap_eq_zero_iff (h := (postnikovSquareZero hA n).isDGIdeal_ker)).1
          (((commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ker).hom.map_d x).trans hdq)
      have hc : (postnikov hA (n + 1)).obj.d x = 0 := by
        obtain h₀ | ⟨h₁, -⟩ := mem_topCycles hA (mem_of_mem_homogeneousIdeal (topCycles_le hA n)
          ((postnikov hA (n + 1)).obj.d_mem hx) hdx)
        · exact h₀
        · omega
      have hxI : x ∈ homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n)
          (mul_mem_topCycles' hA n) := by
        refine mem_homogeneousIdeal_of_mem (i := (n : ℤ) + 1) ?_
        rw [topCycles, if_pos rfl]
        exact ⟨hx, hc⟩
      exact ((commQuotientMap_eq_zero_iff
        (h := (postnikovSquareZero hA n).isDGIdeal_ker)).2 hxI).symm
    · exact (hzero x (eq_zero_of_lt_deg hA (by push_cast; omega) hx)).symm

/-- The degree-zero kernel of `A → P (n + 1) ⧸ J` consists of the boundaries. -/
theorem mem_boundaries_of_mem_ann {n : ℕ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg 0)
    (h : (postnikovMap hA (n + 1)).hom.toAlgHom x ∈ (postnikovSquareZero hA n).ann) :
    x ∈ (A.obj.deg 1).map A.obj.d := by
  replace h : (postnikovMap hA (n + 1)).hom.toAlgHom x ∈ homogeneousIdeal
    (augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg hA (n + 1))
      (mul_mem_augmentationDeg' hA (n + 1)) := h
  have h' := mem_of_mem_homogeneousIdeal (augmentationDeg_le hA (n + 1))
    ((postnikovMap hA (n + 1)).hom.map_mem hx) h
  rw [augmentationDeg, if_pos rfl] at h'
  obtain ⟨w, hw, hw'⟩ := h'
  obtain ⟨v, hv, rfl⟩ := exists_eq_postnikovMap hA hw
  refine ⟨v, hv, eq_of_postnikovMap_eq hA (n := n + 1) (by push_cast; omega) ?_ hx
    (((postnikovMap hA (n + 1)).hom.map_d v).trans hw')⟩
  simpa using A.obj.d_mem hv

/-- The quotient by the augmentation is discrete. -/
theorem mem_ann_of_ne_zero {n : ℕ} {i : ℤ} (hi : i ≠ 0)
    {x : (postnikov hA (n + 1)).obj.carrier} (hx : x ∈ (postnikov hA (n + 1)).obj.deg i) :
    x ∈ (postnikovSquareZero hA n).ann :=
  show x ∈ homogeneousIdeal (augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg hA (n + 1))
      (mul_mem_augmentationDeg' hA (n + 1)) from
    mem_homogeneousIdeal_of_mem (i := i) (by rwa [augmentationDeg, if_neg hi])

end DerivedGeometry
