/-
The prism: a homotopy of singular simplices gives a chain between them.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularCohomology.Relative
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.UnitInterval

/-!
# The prism over a singular simplex

The prism `Δⁿ × [0, 1]` over the standard `n`-simplex is the union of `n + 1` simplices of
dimension `n + 1`: the `i`-th one has the vertices `0, …, i` of the bottom and the vertices
`i, …, n` of the top.  Consecutive ones share a face, the graph of a partial sum of barycentric
coordinates; the first has the top as a face and the last has the bottom; every other face lies
over the boundary of `Δⁿ`.

So a homotopy `H : Δⁿ × [0, 1] → X` gives the `(n + 1)`-chain `∑ i, (-1) ^ i • H ∘ prismMap i`,
whose boundary is the top simplex minus the bottom simplex, up to singular simplices lying over
the boundary of `Δⁿ`.

## Main definitions

* `AlgebraicTopology.coordSum s`: the sum of the barycentric coordinates with index in `s`.
* `AlgebraicTopology.prismMap i`: the `i`-th simplex of the prism.
* `AlgebraicTopology.prismLevel m`: the common faces of the simplices of the prism.

## Main results

* `AlgebraicTopology.prismMap_map_castSucc`, `AlgebraicTopology.prismMap_map_succ`: the two
  faces of a simplex of the prism that are levels.
* `AlgebraicTopology.exists_prismMap_map_fst_eq_zero`: the other faces lie over the boundary.
* `AlgebraicTopology.exists_boundary_eq_sub_of_homotopy`: a homotopy that keeps the boundary of
  the standard simplex inside a subset `S` gives a chain whose boundary is the difference of the
  two simplices up to a chain carried by `S`.
* `AlgebraicTopology.exists_boundary_eq_sub_of_chart_ray`: in a chart onto a normed space, a
  singular simplex which is a positive multiple of an affine simplex differs from that affine
  simplex by a boundary and a chain missing the centre of the chart, when the affine simplex
  misses the origin on its boundary: the homotopy moves along the rays from the origin.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

/-! ### Barycentric coordinates -/

section Coordinates

/-- A barycentric coordinate of the image of a point under the map of standard simplices given by
a map `f` of vertices: the sum of the coordinates over the fibre of `f`. -/
theorem stdSimplex_map_apply {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (m + 1))) (k : Fin (n + 1)) :
    stdSimplex.map f t k = ∑ j ∈ Finset.univ.filter fun j => f j = k, t j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

/-- A barycentric coordinate outside the image of the map of vertices vanishes. -/
theorem stdSimplex_map_apply_eq_zero {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (m + 1))) (k : Fin (n + 1)) (hk : ∀ j, f j ≠ k) :
    stdSimplex.map f t k = 0 := by
  rw [stdSimplex_map_apply]
  exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 (hk j)

/-- The sum of the barycentric coordinates with index in a finite set `s`, as a continuous map
from the standard simplex to the unit interval. -/
noncomputable def coordSum {m : ℕ} (s : Finset (Fin (m + 1))) :
    C(stdSimplex ℝ (Fin (m + 1)), unitInterval) where
  toFun t := ⟨∑ k ∈ s, t k, Finset.sum_nonneg fun k _ => stdSimplex.zero_le t k,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun k _ _ => stdSimplex.zero_le t k).trans (stdSimplex.sum_eq_one t).le⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum _ fun k _ => (continuous_apply k).comp continuous_subtype_val) _

/-- The value of `coordSum`. -/
theorem coe_coordSum {m : ℕ} (s : Finset (Fin (m + 1))) (t : stdSimplex ℝ (Fin (m + 1))) :
    (coordSum s t : ℝ) = ∑ k ∈ s, t k :=
  rfl

/-- The sum of all barycentric coordinates is `1`. -/
theorem coordSum_univ {m : ℕ} (t : stdSimplex ℝ (Fin (m + 1))) :
    coordSum Finset.univ t = 1 :=
  Subtype.ext (stdSimplex.sum_eq_one t)

/-- The empty sum of barycentric coordinates is `0`. -/
theorem coordSum_empty {m : ℕ} (t : stdSimplex ℝ (Fin (m + 1))) : coordSum ∅ t = 0 :=
  Subtype.ext (Finset.sum_empty (f := fun k => t k))

/-- The sum of the coordinates with index in `s` of the image of a point under the map of
standard simplices given by `f` is the sum of the coordinates with index in the preimage of
`s`. -/
theorem coordSum_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (s : Finset (Fin (n + 1)))
    (t : stdSimplex ℝ (Fin (m + 1))) :
    coordSum s (stdSimplex.map f t) = coordSum (Finset.univ.filter fun j => f j ∈ s) t := by
  refine Subtype.ext ?_
  rw [coe_coordSum, coe_coordSum,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (t := s) (fun j hj => (Finset.mem_filter.1 hj).2)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [stdSimplex_map_apply]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hk, h⟩, fun h => h.2⟩

end Coordinates

/-! ### The simplices of the prism -/

section Prism

variable {n : ℕ}

/-- The `i`-th simplex of the prism `Δⁿ × [0, 1]`: the affine map from the standard
`(n + 1)`-simplex which sends the vertices `0, …, i` to the vertices `0, …, i` of the bottom
`Δⁿ × {0}`, and the vertices `i + 1, …, n + 1` to the vertices `i, …, n` of the top
`Δⁿ × {1}`. -/
noncomputable def prismMap (i : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 1)) × unitInterval) where
  toFun t :=
    (stdSimplex.map i.predAbove t, coordSum (Finset.univ.filter fun k => i.castSucc < k) t)
  continuous_toFun := (stdSimplex.continuous_map _).prodMk (coordSum _).continuous

/-- The graph over the standard `n`-simplex of the sum of the barycentric coordinates with index
at least `m`: a common face of two consecutive simplices of the prism. -/
noncomputable def prismLevel (m : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1)) × unitInterval) where
  toFun t := (t, coordSum (Finset.univ.filter fun k : Fin (n + 1) => m ≤ (k : ℕ)) t)
  continuous_toFun := continuous_id.prodMk (coordSum _).continuous

/-- The level `0` is the top of the prism. -/
theorem prismLevel_zero (t : stdSimplex ℝ (Fin (n + 1))) : prismLevel 0 t = (t, 1) := by
  refine Prod.ext rfl ?_
  change coordSum (Finset.univ.filter fun k : Fin (n + 1) => 0 ≤ (k : ℕ)) t = 1
  rw [Finset.filter_true_of_mem fun k _ => Nat.zero_le _, coordSum_univ]

/-- The level `n + 1` is the bottom of the prism. -/
theorem prismLevel_succ (t : stdSimplex ℝ (Fin (n + 1))) : prismLevel (n + 1) t = (t, 0) := by
  refine Prod.ext rfl ?_
  change coordSum (Finset.univ.filter fun k : Fin (n + 1) => n + 1 ≤ (k : ℕ)) t = 0
  rw [Finset.filter_false_of_mem fun k _ => Nat.not_le.2 k.2, coordSum_empty]

/-- The face of the `i`-th simplex of the prism opposite to its vertex `i` is the level `i`. -/
theorem prismMap_map_castSucc (i : Fin (n + 1)) (t : stdSimplex ℝ (Fin (n + 1))) :
    prismMap i (stdSimplex.map i.castSucc.succAbove t) = prismLevel (i : ℕ) t := by
  refine Prod.ext ?_ ?_
  · change stdSimplex.map i.predAbove (stdSimplex.map i.castSucc.succAbove t) = t
    rw [stdSimplex.map_comp_apply,
      show i.predAbove.comp i.castSucc.succAbove = id from funext (Fin.predAbove_succAbove i),
      stdSimplex.map_id_apply]
  · have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
        i.castSucc.succAbove j ∈ Finset.univ.filter fun k => i.castSucc < k) =
        Finset.univ.filter fun k : Fin (n + 1) => (i : ℕ) ≤ (k : ℕ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff, Fin.le_def]
    change coordSum _ (stdSimplex.map i.castSucc.succAbove t) = coordSum _ t
    rw [coordSum_map, hset]

/-- The face of the `i`-th simplex of the prism opposite to its vertex `i + 1` is the level
`i + 1`. -/
theorem prismMap_map_succ (i : Fin (n + 1)) (t : stdSimplex ℝ (Fin (n + 1))) :
    prismMap i (stdSimplex.map i.succ.succAbove t) = prismLevel ((i : ℕ) + 1) t := by
  have hid : ∀ j : Fin (n + 1), i.predAbove (i.succ.succAbove j) = j := by
    intro j
    rcases Fin.le_or_lt j i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
        Fin.predAbove_castSucc_of_le _ _ h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
        Fin.predAbove_succ_of_le _ _ h.le]
  refine Prod.ext ?_ ?_
  · change stdSimplex.map i.predAbove (stdSimplex.map i.succ.succAbove t) = t
    rw [stdSimplex.map_comp_apply, show i.predAbove.comp i.succ.succAbove = id from funext hid,
      stdSimplex.map_id_apply]
  · have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
        i.succ.succAbove j ∈ Finset.univ.filter fun k => i.castSucc < k) =
        Finset.univ.filter fun k : Fin (n + 1) => (i : ℕ) + 1 ≤ (k : ℕ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Fin.le_or_lt j i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
          Fin.castSucc_lt_castSucc_iff]
        exact ⟨fun h' => absurd h (not_le.2 h'), fun h' => absurd h (not_le.2 (Fin.lt_def.2 h'))⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
        exact ⟨fun _ => Fin.lt_def.1 h, fun _ => (Fin.castSucc_lt_succ_iff.2 h.le)⟩
    change coordSum _ (stdSimplex.map i.succ.succAbove t) = coordSum _ t
    rw [coordSum_map, hset]

/-- Every other face of the `i`-th simplex of the prism lies over the boundary of the standard
simplex: some barycentric coordinate of its projection vanishes. -/
theorem exists_prismMap_map_fst_eq_zero (i : Fin (n + 1)) {j : Fin (n + 2)}
    (h1 : j ≠ i.castSucc) (h2 : j ≠ i.succ) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ m, (prismMap i (stdSimplex.map j.succAbove t)).1 m = 0 := by
  have hns : ¬Function.Surjective (i.predAbove.comp j.succAbove) := by
    intro hs
    have hinj := Finite.injective_iff_surjective.2 hs
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h1.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h2.symm
    have hab : a = b := hinj (by
      rw [Function.comp_apply, Function.comp_apply, ha, hb, Fin.predAbove_castSucc_self,
        Fin.predAbove_succ_self])
    rw [hab, hb] at ha
    exact (Fin.castSucc_lt_succ (i := i)).ne' ha
  obtain ⟨m, hm⟩ := not_forall.1 hns
  refine ⟨m, ?_⟩
  change stdSimplex.map i.predAbove (stdSimplex.map j.succAbove t) m = 0
  rw [stdSimplex.map_comp_apply]
  exact stdSimplex_map_apply_eq_zero _ t m fun k hk => hm ⟨k, hk⟩

end Prism

/-! ### The prism operator -/

section Chains

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of a multiple of a singular simplex of positive dimension is the alternating sum
of the multiples of its faces. -/
theorem singularChainBoundary_single_succ (m : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) (c : ℤ) :
    singularChainBoundary X (m + 1) (Finsupp.single σ c) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) c := by
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A multiple of a singular simplex with image in `S` is a chain carried by `S`. -/
theorem single_mem_singularChainsIn_of_forall_mem {S : Set X} {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (h : ∀ t, SingularSimplex.toMap σ t ∈ S)
    (c : ℤ) : Finsupp.single σ c ∈ singularChainsIn X S m := by
  obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ h
  exact ⟨Finsupp.single τ c, by rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]⟩

/-- **The prism.**  A homotopy `H` between two singular `n`-simplices which keeps the boundary of
the standard simplex inside `S` gives an `(n + 1)`-chain whose boundary is the difference of the
two simplices up to a chain carried by `S`: the alternating sum of the simplices
`H ∘ prismMap i` of the prism. -/
theorem exists_boundary_eq_sub_of_homotopy (S : Set X) {n : ℕ}
    (H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X))
    (hS : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ S) :
    ∃ (w : singularChain X (n + 1)) (u : singularChain X n),
      u ∈ singularChainsIn X S n ∧
      singularChainBoundary X (n + 1) w =
        Finsupp.single (SingularSimplex.ofMap
          (H.comp ⟨fun t => (t, 1), by fun_prop⟩)) 1 -
        Finsupp.single (SingularSimplex.ofMap
          (H.comp ⟨fun t => (t, 0), by fun_prop⟩)) 1 - u := by
  classical
  -- the simplices of the prism and their common faces
  let π : Fin (n + 1) → (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ := fun i =>
    SingularSimplex.ofMap (H.comp (prismMap i))
  let ρ : ℕ → (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ := fun m =>
    SingularSimplex.ofMap (H.comp (prismLevel m))
  have hδ : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      (TopCat.toSSet.obj (TopCat.of X)).δ j (π i) = SingularSimplex.ofMap
        ((H.comp (prismMap i)).comp
          ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩) := fun i j =>
    SingularSimplex.δ_ofMap _ j
  have hδ1 : ∀ i : Fin (n + 1),
      (TopCat.toSSet.obj (TopCat.of X)).δ i.castSucc (π i) = ρ i := fun i => by
    rw [hδ]
    exact congrArg SingularSimplex.ofMap
      (ContinuousMap.ext fun t => congrArg H (prismMap_map_castSucc i t))
  have hδ2 : ∀ i : Fin (n + 1),
      (TopCat.toSSet.obj (TopCat.of X)).δ i.succ (π i) = ρ ((i : ℕ) + 1) := fun i => by
    rw [hδ]
    exact congrArg SingularSimplex.ofMap
      (ContinuousMap.ext fun t => congrArg H (prismMap_map_succ i t))
  -- the other faces lie in `S`
  let r : Fin (n + 1) → singularChain X n := fun i =>
    ∑ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, ((-1 : ℤ) ^ (j : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ j (π i)) (1 : ℤ)
  have hr : ∀ i, r i ∈ singularChainsIn X S n := fun i => by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h2 : j ≠ i.succ := (Finset.mem_erase.1 hj).1
    have h1 : j ≠ i.castSucc := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
    rw [hδ, SingularSimplex.toMap_ofMap]
    exact hS _ (exists_prismMap_map_fst_eq_zero i h1 h2 t) _
  have hb : ∀ i : Fin (n + 1),
      singularChainBoundary X (n + 1) (Finsupp.single (π i) 1) =
        ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (ρ i) (1 : ℤ) +
          (((-1 : ℤ) ^ ((i : ℕ) + 1)) • Finsupp.single (ρ ((i : ℕ) + 1)) (1 : ℤ) + r i) :=
    fun i => by
    rw [singularChainBoundary_single_succ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
      ← Finset.add_sum_erase (Finset.univ.erase i.castSucc) _
        (Finset.mem_erase.2 ⟨(Fin.castSucc_lt_succ (i := i)).ne', Finset.mem_univ _⟩),
      hδ1, hδ2]
    rfl
  have tele : ∑ i : Fin (n + 1), (Finsupp.single (ρ i) (1 : ℤ) -
      Finsupp.single (ρ ((i : ℕ) + 1)) (1 : ℤ)) =
      Finsupp.single (ρ 0) (1 : ℤ) - Finsupp.single (ρ (n + 1)) (1 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m => Finsupp.single (ρ m) (1 : ℤ) - Finsupp.single (ρ (m + 1)) (1 : ℤ)),
      Finset.sum_range_sub']
  have h0 : ρ 0 = SingularSimplex.ofMap (H.comp ⟨fun t => (t, 1), by fun_prop⟩) :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => congrArg H (prismLevel_zero t))
  have h1 : ρ (n + 1) = SingularSimplex.ofMap (H.comp ⟨fun t => (t, 0), by fun_prop⟩) :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => congrArg H (prismLevel_succ t))
  refine ⟨∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (π i) (1 : ℤ),
    -∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • r i,
    Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i)), ?_⟩
  rw [map_sum, ← h0, ← h1, ← tele, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨i, rfl⟩
  have e2 : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ ((i : ℕ) + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, e1]
    norm_num
  rw [map_smul, hb, smul_add, smul_add, smul_smul, smul_smul, e1, e2, one_smul, neg_one_smul]
  abel

/-- **A homotopy along rays in a chart.**  Let `φ` be a chart of `M` whose target is the whole
normed space and which sends `x` to `0`.  Let `ρ` be a singular `n`-simplex in the domain of the
chart which reads, in the chart, as a positive continuous multiple `κ t` of the affine simplex
with the vertices `a`, and suppose that the affine simplex misses `0` on the boundary of the
standard simplex.  Then the affine simplex read through the inverse of the chart differs from `ρ`
by a boundary and a chain that misses `x`. -/
theorem exists_boundary_eq_sub_of_chart_ray {M : Type u} [TopologicalSpace M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : PartialEquiv M F)
    (hφ : ContinuousOn φ.symm φ.target) (htgt : φ.target = Set.univ) {x : M}
    (hx0 : φ x = 0) {n : ℕ} (ρ : C(stdSimplex ℝ (Fin (n + 1)), M))
    (hρ : ∀ t, ρ t ∈ φ.source) (κ : stdSimplex ℝ (Fin (n + 1)) → ℝ) (hκ : Continuous κ)
    (hκpos : ∀ t, 0 < κ t) (a : Fin (n + 1) → F)
    (hρa : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      φ (ρ t) = κ t • ∑ k, (t : Fin (n + 1) → ℝ) k • a k)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k ≠ 0) :
    ∃ (τ : C(stdSimplex ℝ (Fin (n + 1)), M)) (w : singularChain M (n + 1))
      (u : singularChain M n),
      (∀ t : stdSimplex ℝ (Fin (n + 1)), τ t = φ.symm (∑ k, (t : Fin (n + 1) → ℝ) k • a k)) ∧
      u ∈ singularChainsIn M {x}ᶜ n ∧
      singularChainBoundary M (n + 1) w =
        Finsupp.single (SingularSimplex.ofMap τ) 1 -
          Finsupp.single (SingularSimplex.ofMap ρ) 1 - u := by
  have hsymm : Continuous φ.symm := by
    rw [← continuousOn_univ, ← htgt]
    exact hφ
  have haff : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) =>
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, M) :=
    ⟨fun p => φ.symm (((1 - (p.2 : ℝ)) * κ p.1 + (p.2 : ℝ)) •
      ∑ k, (p.1 : Fin (n + 1) → ℝ) k • a k), hsymm.comp
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (hκ.comp continuous_fst)).add (continuous_subtype_val.comp continuous_snd)).smul
        (haff.comp continuous_fst))⟩
  have hH : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ ({x}ᶜ : Set M) := by
    intro t ht s hxs
    have hc : 0 < (1 - (s : ℝ)) * κ t + (s : ℝ) := by
      rcases s.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hκpos t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (hκpos t).le) h0
    have h1 : φ (H (t, s)) = ((1 - (s : ℝ)) * κ t + (s : ℝ)) •
        ∑ k, (t : Fin (n + 1) → ℝ) k • a k :=
      φ.right_inv (by rw [htgt]; exact Set.mem_univ _)
    rw [Set.mem_singleton_iff.1 hxs, hx0] at h1
    exact smul_ne_zero hc.ne' (ha t ht) h1.symm
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set M) H hH
  refine ⟨⟨fun t => φ.symm (∑ k, (t : Fin (n + 1) → ℝ) k • a k), hsymm.comp haff⟩, w, u,
    fun _ => rfl, hu, ?_⟩
  rw [hw]
  congr 2
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change φ.symm (((1 - ((1 : unitInterval) : ℝ)) * κ t + ((1 : unitInterval) : ℝ)) • _) = _
    simp
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change φ.symm (((1 - ((0 : unitInterval) : ℝ)) * κ t + ((0 : unitInterval) : ℝ)) • _) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    exact (congrArg φ.symm (hρa t).symm).trans (φ.left_inv (hρ t))

end Chains

end AlgebraicTopology
