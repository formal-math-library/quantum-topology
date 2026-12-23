/-
The two parts of the boundary of a four-dimensional handle of index two.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Cube
import Canon.Lemmas.StatementNotions.PLCollar.Collar

/-!
# The boundary of a handle of index two

The boundary of the cube `[-1, 1]⁴` is the union of two solid tori, the attaching region
`∂[-1, 1]² × [-1, 1]²` and the free region `[-1, 1]² × ∂[-1, 1]²`, which meet in the boundary of
both.

## Main definitions

* `FurtherTheorems.ShadowExistence.freeRegion`: the free region.

## Main results

* `FurtherTheorems.ShadowExistence.isLocallyCube_attachingRegion`,
  `FurtherTheorems.ShadowExistence.isLocallyCube_freeRegion`: both regions are manifolds.
* `FurtherTheorems.ShadowExistence.boundarySet_attachingRegion`,
  `FurtherTheorems.ShadowExistence.boundarySet_freeRegion`: their common boundary.
* `FurtherTheorems.ShadowExistence.boundarySet_cube`: the boundary of the cube.
-/

open Set Filter Topology PLBlob PLTopology Geometry.SimplicialComplex

namespace FurtherTheorems.ShadowExistence

/-- The free region `[-1, 1]² × ∂[-1, 1]²` of the handle of index two: the points of the cube with
one of the last two coordinates of absolute value `1`. -/
def freeRegion : Set (Fin 4 → ℝ) :=
  {p ∈ Icc (-1 : Fin 4 → ℝ) 1 | ∃ k : Fin 4, 2 ≤ (k : ℕ) ∧ |p k| = 1}

/-- A centred cube is locally a cube. -/
theorem isLocallyCube_Icc {k : ℕ} (y : Fin k → ℝ) :
    IsLocallyCube k (Icc (-1 : Fin k → ℝ) 1) y :=
  ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube fun _ => by norm_num⟩⟩

/-- The boundary points of a centred cube. -/
theorem mem_boundarySet_cube_iff {k : ℕ} [NeZero k] {y : Fin k → ℝ} :
    y ∈ boundarySet k (Icc (-1 : Fin k → ℝ) 1) ↔ y ∈ Icc (-1 : Fin k → ℝ) 1 ∧ ∃ i, |y i| = 1 := by
  have key : ∀ hy : y ∈ Icc (-1 : Fin k → ℝ) 1,
      (y ∈ boundarySet k (Icc (-1 : Fin k → ℝ) 1) ↔ ∃ i, |y i| = 1) := fun hy => by
    rw [mem_boundarySet_Icc_iff (fun _ => by norm_num) hy]
    refine exists_congr fun i => ?_
    rw [abs_eq zero_le_one, or_comm]
    rfl
  exact ⟨fun h => ⟨boundarySet_subset _ h, (key (boundarySet_subset _ h)).1 h⟩,
    fun h => (key h.1).2 h.2⟩

/-- The boundary of the cube is the union of the two regions. -/
theorem boundarySet_cube : boundarySet 4 (Icc (-1 : Fin 4 → ℝ) 1) =
    attachingRegion 4 2 ∪ freeRegion := by
  ext p
  rw [mem_boundarySet_cube_iff]
  constructor
  · rintro ⟨hp, k, hk⟩
    exact (lt_or_ge (k : ℕ) 2).imp (fun h => ⟨hp, k, h, hk⟩) fun h => ⟨hp, k, h, hk⟩
  · rintro (⟨hp, k, -, hk⟩ | ⟨hp, k, -, hk⟩) <;> exact ⟨hp, k, hk⟩

/-- The free region is a product of a square and the boundary of a square. -/
theorem freeRegion_eq_prodSet : freeRegion = prodSet (Icc (-1) 1) (prodSet (Icc (-1) 1)
    (boundarySet 2 (Icc (-1 : Fin 2 → ℝ) 1))) := by
  ext p
  simp only [freeRegion, prodSet, mem_boundarySet_cube_iff, mem_ofPred_eq, mem_Icc, Pi.le_def,
    Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.tail]
  simp
  tauto

/-- The free region is a manifold. -/
theorem isLocallyCube_freeRegion {p : Fin 4 → ℝ} (hp : p ∈ freeRegion) :
    IsLocallyCube 3 freeRegion p := by
  rw [freeRegion_eq_prodSet] at hp ⊢
  exact isLocallyCube_prodSet (by norm_num) hp (isLocallyCube_prodSet (by norm_num) hp.2
    (isLocallyCube_boundarySet (isLocallyCube_Icc _) hp.2.2))

/-- The boundary of the free region. -/
theorem boundarySet_freeRegion :
    boundarySet 3 freeRegion = attachingRegion 4 2 ∩ freeRegion := by
  ext p
  by_cases hp : p ∈ freeRegion
  swap
  · exact iff_of_false (fun h => hp (boundarySet_subset _ h)) fun h => hp h.2
  have hp' := hp
  rw [freeRegion_eq_prodSet] at hp'
  have h1 : IsLocallyCube 1 (boundarySet 2 (Icc (-1 : Fin 2 → ℝ) 1)) (Fin.tail (Fin.tail p)) :=
    isLocallyCube_boundarySet (isLocallyCube_Icc _) hp'.2.2
  have h0 : Fin.tail (Fin.tail p) ∉ rimSet 1 (boundarySet 2 (Icc (-1 : Fin 2 → ℝ) 1)) :=
    notMem_rimSet_of_sameGerm_univ
      (exists_sameGerm_boundarySet (isLocallyCube_Icc _) hp'.2.2).choose_spec
  have h2 := mem_boundarySet_prodSet_iff (by norm_num) hp'
    (isLocallyCube_prodSet (by norm_num) hp'.2 h1)
  rw [← freeRegion_eq_prodSet] at h2
  rw [h2, show rimSet 2 _ = boundarySet 2 _ from rfl,
    mem_boundarySet_prodSet_iff (by norm_num) hp'.2 h1]
  simp only [h0, or_false, mem_inter_iff, hp, and_true, attachingRegion, mem_ofPred_eq, hp.1,
    true_and, Fin.exists_fin_succ, Fin.tail, abs_eq zero_le_one]
  simp
  tauto

/-- The exchange of the two factors of the cube. -/
def swapFactors (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![p 2, p 3, p 0, p 1]

/-- The exchange of the factors is an involution. -/
theorem swapFactors_swapFactors (p : Fin 4 → ℝ) : swapFactors (swapFactors p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The exchange of the factors is linear. -/
theorem isLinearMap_swapFactors : IsLinearMap ℝ swapFactors :=
  ⟨fun p q => by ext i; fin_cases i <;> rfl, fun c p => by ext i; fin_cases i <;> rfl⟩

/-- The exchange of the factors carries the attaching region to the free region. -/
theorem swapFactors_mem_freeRegion {p : Fin 4 → ℝ} :
    swapFactors p ∈ freeRegion ↔ p ∈ attachingRegion 4 2 := by
  simp only [freeRegion, attachingRegion, mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    Fin.exists_fin_succ, swapFactors]
  simp
  tauto

/-- The exchange of the factors carries the free region to the attaching region. -/
theorem swapFactors_mem_attachingRegion {p : Fin 4 → ℝ} :
    swapFactors p ∈ attachingRegion 4 2 ↔ p ∈ freeRegion := by
  rw [← swapFactors_mem_freeRegion, swapFactors_swapFactors]

/-- The exchange of the factors carries the regions to each other. -/
theorem sameGerm_swapFactors {p : Fin 4 → ℝ} (hp : p ∈ attachingRegion 4 2) :
    SameGerm (attachingRegion 4 2) p freeRegion (swapFactors p) :=
  ⟨_, _, isGermIso_linear isLinearMap_swapFactors isLinearMap_swapFactors swapFactors_swapFactors
    swapFactors_swapFactors hp fun _ => swapFactors_mem_freeRegion⟩

/-- The attaching region is a manifold. -/
theorem isLocallyCube_attachingRegion {p : Fin 4 → ℝ} (hp : p ∈ attachingRegion 4 2) :
    IsLocallyCube 3 (attachingRegion 4 2) p :=
  isLocallyCube_of_sameGerm (sameGerm_swapFactors hp)
    (isLocallyCube_freeRegion (swapFactors_mem_freeRegion.2 hp))

/-- The boundary of the attaching region. -/
theorem boundarySet_attachingRegion :
    boundarySet 3 (attachingRegion 4 2) = attachingRegion 4 2 ∩ freeRegion := by
  ext p
  by_cases hp : p ∈ attachingRegion 4 2
  · rw [mem_boundarySet_iff_of_sameGerm (sameGerm_swapFactors hp), boundarySet_freeRegion,
      mem_inter_iff, swapFactors_mem_freeRegion, swapFactors_mem_attachingRegion, and_comm]
    rfl
  · exact iff_of_false (fun h => hp (boundarySet_subset _ h)) fun h => hp h.1

/-- The attaching region is closed. -/
theorem isClosed_attachingRegion : IsClosed (attachingRegion 4 2) := by
  refine isClosed_Icc.inter (?_ : IsClosed {p : Fin 4 → ℝ | ∃ k : Fin 4, (k : ℕ) < 2 ∧ |p k| = 1})
  simp only [ofPred_exists, ofPred_and]
  exact isClosed_iUnion_of_finite fun k =>
    isClosed_const.inter (isClosed_eq (continuous_apply k).abs continuous_const)

/-- The free region is closed. -/
theorem isClosed_freeRegion : IsClosed freeRegion := by
  refine isClosed_Icc.inter (?_ : IsClosed {p : Fin 4 → ℝ | ∃ k : Fin 4, 2 ≤ (k : ℕ) ∧ |p k| = 1})
  simp only [ofPred_exists, ofPred_and]
  exact isClosed_iUnion_of_finite fun k =>
    isClosed_const.inter (isClosed_eq (continuous_apply k).abs continuous_const)

section Heights

variable {N k : ℕ} {D : Set ℝ} {P : Set (Fin N → ℝ)}

/-- A product with a finite set of heights has the germs of the factor. -/
theorem sameGerm_prodSet_finite (hD : D.Finite) {p : Fin (N + 1) → ℝ} (hp : p ∈ prodSet D P) :
    SameGerm (prodSet D P) p P (Fin.tail p) := by
  have h := sameGerm_slice hp.2 (p 0)
  rw [Fin.cons_self_tail] at h
  refine .trans (sameGerm_of_eventually hp ?_) h
  have : IsClosed (D \ {p 0}) := (hD.subset sdiff_subset).isClosed
  filter_upwards [(this.isOpen_compl.preimage (continuous_apply 0)).mem_nhds
    fun h => h.2 (mem_singleton _)] with z hz
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact (show z 0 = p 0 from h) ▸ hp.1
  · exact not_not.1 fun h' => hz ⟨h, h'⟩

/-- A manifold at finitely many heights is a manifold. -/
theorem isLocallyCube_prodSet_finite (hD : D.Finite) {p : Fin (N + 1) → ℝ} (hp : p ∈ prodSet D P)
    (h : IsLocallyCube k P (Fin.tail p)) : IsLocallyCube k (prodSet D P) p :=
  isLocallyCube_of_sameGerm (sameGerm_prodSet_finite hD hp) h

/-- The boundary of a manifold at finitely many heights. -/
theorem boundarySet_prodSet_finite [NeZero k] (hD : D.Finite) :
    boundarySet k (prodSet D P) = prodSet D (boundarySet k P) := by
  ext p
  by_cases hp : p ∈ prodSet D P
  · rw [mem_boundarySet_iff_of_sameGerm (sameGerm_prodSet_finite hD hp)]
    exact (and_iff_right hp.1).symm
  · exact iff_of_false (fun h => hp (boundarySet_subset _ h))
      fun h => hp ⟨h.1, boundarySet_subset _ h.2⟩

end Heights

end FurtherTheorems.ShadowExistence
