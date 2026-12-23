/-
A triangulation of the closed unit disc.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Disc
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Flatten
import Canon.Lemmas.Triangulation.Amalgam

/-!
# A triangulation of the closed unit disc

The closed unit disc is triangulated by the cone over the boundary of a triangle: the vertices are
the centre and three points of the unit circle, and the triangles are projected to the disc from a
half-space.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.coneComplex`: the cone over the boundary of a triangle.
* `ComplementaryLemmas.HopfExterior.discTriangulation`: the triangulation of the disc.
* `ComplementaryLemmas.HopfExterior.isOfClass_discTriangulation`: it is of class `C¹`.
-/

open Set Metric AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The cone over the boundary of a triangle: its apex is the vertex `3`, and a set of vertices is a
simplex unless it contains all three others. -/
def coneComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ¬ ({0, 1, 2} ⊆ s)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, fun h => hs.2 (h.trans hts)⟩⟩
  singleton_mem := by
    intro i
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    revert i
    decide

/-- A simplex of the cone misses one of the three vertices of the base. -/
theorem exists_notMem_of_mem_coneComplex {s : Finset (Fin 4)} (hs : s ∈ coneComplex.faces) :
    0 ∉ s ∨ 1 ∉ s ∨ 2 ∉ s := by
  have h := hs.2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at h
  exact h

/-- The linear map of the barycentric coordinates to the half-space. -/
def coneMap : (Fin 4 → ℝ) →L[ℝ] ℂ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (⟨y 0 - y 2, y 1 - y 2⟩, y 3)
      map_add' := fun x y => Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) rfl
      map_smul' := fun r x => Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) rfl }

/-- The values of the linear map. -/
theorem coneMap_apply (y : Fin 4 → ℝ) : coneMap y = (⟨y 0 - y 2, y 1 - y 2⟩, y 3) := rfl

/-- Two points of the cone, up to a factor, with the same image are equal. -/
theorem eq_smul_of_coneMap_eq {y y' : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, 0 ≤ y' i)
    (h0 : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) (h0' : y' 0 = 0 ∨ y' 1 = 0 ∨ y' 2 = 0)
    (h : coneMap y = coneMap y') : y = y' := by
  have h1 : y 0 - y 2 = y' 0 - y' 2 := congrArg (fun p : ℂ × ℝ => p.1.re) h
  have h2 : y 1 - y 2 = y' 1 - y' 2 := congrArg (fun p : ℂ × ℝ => p.1.im) h
  have h3 : y 3 = y' 3 := congrArg Prod.snd h
  have h4 : y 2 = y' 2 := by
    apply le_antisymm
    · rcases h0 with h0 | h0 | h0 <;> linarith [hy' 0, hy' 1, hy' 2]
    · rcases h0' with h0 | h0 | h0 <;> linarith [hy 0, hy 1, hy 2]
  funext i
  fin_cases i
  · show y 0 = y' 0
    linarith
  · show y 1 = y' 1
    linarith
  · exact h4
  · exact h3

/-- On the span of a simplex the linear map is injective. -/
theorem eq_zero_of_coneMap_eq_zero {s : Finset (Fin 4)} (hs : s ∈ coneComplex.faces)
    {v : Fin 4 → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (h : coneMap v = 0) : v = 0 := by
  have h1 : v 0 - v 2 = 0 := congrArg (fun p : ℂ × ℝ => p.1.re) h
  have h2 : v 1 - v 2 = 0 := congrArg (fun p : ℂ × ℝ => p.1.im) h
  have h3 : v 3 = 0 := congrArg Prod.snd h
  have h4 : v 2 = 0 := by
    rcases exists_notMem_of_mem_coneComplex hs with h0 | h0 | h0 <;> linarith [hv _ h0]
  funext i
  fin_cases i
  · show v 0 = 0
    linarith
  · show v 1 = 0
    linarith
  · exact h4
  · exact h3

/-- A point of a closed simplex of the cone has a vanishing coordinate in the base. -/
theorem eq_zero_of_mem_closedFace {s : Finset (Fin 4)} (hs : s ∈ coneComplex.faces)
    {y : Fin 4 → ℝ} (hy : y ∈ closedFace s) : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 :=
  (exists_notMem_of_mem_coneComplex hs).imp (hy.2 _) (Or.imp (hy.2 _) (hy.2 _))

/-- The image of a point of the cone in the half-space is not the origin. -/
theorem coneMap_ne_zero {s : Finset (Fin 4)} (hs : s ∈ coneComplex.faces) {y : Fin 4 → ℝ}
    (hy : y ∈ closedFace s) : coneMap y ≠ 0 := fun h => by
  have h1 := hy.1.2
  rw [eq_zero_of_coneMap_eq_zero hs hy.2 h] at h1
  simp at h1

/-- The map of the cone to the disc. -/
def coneToDisc (y : coneComplex.stdRealization) : Disc :=
  ⟨flatten (coneMap y), mem_closedBall_zero_iff.2 (norm_flatten_le
    ((coneComplex.realization_subset_stdSimplex y.2).1 3))⟩

/-- The map of the cone to the disc is continuous. -/
theorem continuous_coneToDisc : Continuous coneToDisc := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  exact ContinuousAt.comp (f := fun y : coneComplex.stdRealization => coneMap y)
    (contDiffAt_flatten (coneMap_ne_zero hs hy) (hy.1.1 3)).continuousAt
    (coneMap.continuous.comp continuous_subtype_val).continuousAt

/-- The map of the cone to the disc is injective. -/
theorem injective_coneToDisc : Function.Injective coneToDisc := by
  intro y y' h
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  obtain ⟨s', hs', hy'⟩ := mem_iUnion₂.1 y'.2
  have h1 : flatten (coneMap y) = flatten (coneMap y') := congrArg Subtype.val h
  have hr := rise_pos (coneMap_ne_zero hs hy) (hy.1.1 3)
  have hr' := rise_pos (coneMap_ne_zero hs' hy') (hy'.1.1 3)
  obtain ⟨c, u, hc, h2, hu⟩ : ∃ (c : ℝ) (u : ℂ × ℝ), 0 < c ∧ coneMap y = c • u ∧
      u = unflatten (flatten (coneMap y)) := ⟨_, _, half_pos hr, (smul_unflatten hr).symm, rfl⟩
  obtain ⟨c', hc', h3⟩ : ∃ c' : ℝ, 0 < c' ∧ coneMap y' = c' • u :=
    ⟨_, half_pos hr', by rw [hu, h1]; exact (smul_unflatten hr').symm⟩
  have h4 : coneMap (c' • y.1) = coneMap (c • y'.1) := by
    rw [map_smul, map_smul, h2, h3, smul_smul, smul_smul, mul_comm]
  have h5 := eq_smul_of_coneMap_eq (fun i => mul_nonneg hc'.le (hy.1.1 i))
    (fun i => mul_nonneg hc.le (hy'.1.1 i))
    ((eq_zero_of_mem_closedFace hs hy).imp (fun h => by simp [h])
      (Or.imp (fun h => by simp [h]) fun h => by simp [h]))
    ((eq_zero_of_mem_closedFace hs' hy').imp (fun h => by simp [h])
      (Or.imp (fun h => by simp [h]) fun h => by simp [h])) h4
  have h6 : c' = c := by
    have h7 := congrArg (fun v : Fin 4 → ℝ => ∑ i, v i) h5
    simpa [← Finset.mul_sum, hy.1.2, hy'.1.2] using h7
  rw [h6] at h5
  exact Subtype.ext (smul_right_injective _ hc.ne' h5)

/-- The map of the cone to the disc is surjective. -/
theorem surjective_coneToDisc : Function.Surjective coneToDisc := by
  intro d
  set m := min (min (2 * d.1.re) (2 * d.1.im)) 0
  have hm0 : m ≤ 2 * d.1.re := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 2 * d.1.im := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : m ≤ 0 := min_le_right _ _
  let y : Fin 4 → ℝ := ![2 * d.1.re - m, 2 * d.1.im - m, -m, 1 - ‖d.1‖ ^ 2]
  have hA : coneMap y = unflatten d.1 := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · show 2 * d.1.re - m - -m = ((2 : ℝ) • d.1).re
      simp
    · show 2 * d.1.im - m - -m = ((2 : ℝ) • d.1).im
      simp
  have hy : ∀ i, 0 ≤ y i := by
    have hd := mem_closedBall_zero_iff.1 d.2
    intro i
    fin_cases i
    · exact sub_nonneg.2 hm0
    · exact sub_nonneg.2 hm1
    · exact neg_nonneg.2 hm2
    · exact sub_nonneg.2 (by nlinarith [norm_nonneg d.1])
  have hz : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
    rcases min_choice (min (2 * d.1.re) (2 * d.1.im)) 0 with h | h
    · rcases min_choice (2 * d.1.re) (2 * d.1.im) with h' | h'
      · exact Or.inl (sub_eq_zero.2 (h.trans h').symm)
      · exact Or.inr (Or.inl (sub_eq_zero.2 (h.trans h').symm))
    · exact Or.inr (Or.inr (neg_eq_zero.2 h))
  have hS : 0 < ∑ i, y i := by
    refine (Finset.sum_nonneg fun i _ => hy i).lt_of_ne' fun h => ?_
    have h1 : y = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 h i (Finset.mem_univ i)
    have h2 := flatten_unflatten d.1
    have h3 := hA
    rw [h1, map_zero] at h3
    rw [← h3] at h2
    have h4 : (1 : ℝ) - ‖d.1‖ ^ 2 = 0 := congrFun h1 3
    rw [← h2] at h4
    simp [flatten] at h4
  have hmem : (∑ i, y i)⁻¹ • y ∈ coneComplex.stdRealization := by
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun i => y i ≠ 0, ⟨?_, fun h => ?_⟩, ⟨fun i =>
      mul_nonneg (inv_nonneg.2 hS.le) (hy i), ?_⟩, fun i hi => ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact hS.ne' (Finset.sum_eq_zero fun i hi => not_not.1 (h hi))
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at h
      exact hz.elim h.1 fun hz => hz.elim h.2.1 h.2.2
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS.ne'
    · have h : y i = 0 := by simpa using hi
      simp [h]
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show flatten (coneMap ((∑ i, y i)⁻¹ • y)) = d.1
  rw [map_smul, flatten_smul (inv_pos.2 hS), hA, flatten_unflatten]

/-- The cone is homeomorphic to the disc. -/
def coneHomeomorph : coneComplex.stdRealization ≃ₜ Disc :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_coneToDisc, surjective_coneToDisc⟩) continuous_coneToDisc

/-- The homeomorphism is of class `C¹` on every simplex, with injective differential. -/
theorem coneHomeomorph_c1 {s : Finset (Fin 4)} (hs : s ∈ coneComplex.faces) :
    ∃ g : (Fin 4 → ℝ) → Disc,
      (∀ y : coneComplex.stdRealization, (y : Fin 4 → ℝ) ∈ closedFace s → g y = coneHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) discModel 1 g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin 4 → ℝ) discModel g (closedFace s) y L →
        ∀ v : Fin 4 → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  have hd : ∀ y ∈ closedFace s, ContDiffAt ℝ ∞ flatten (coneMap y) := fun y hy =>
    contDiffAt_flatten (coneMap_ne_zero hs hy) (hy.1.1 3)
  have hmem : ∀ y ∈ closedFace s, flatten (coneMap y) ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    mem_closedBall_zero_iff.2 (norm_flatten_le (hy.1.1 3))
  refine ⟨fun y => discRetraction (flatten (coneMap y)),
    fun y _ => discRetraction_coe (coneToDisc y), ?_, fun y hy L hL v hv hsum hLv => ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℂ) 1 (fun y => flatten (coneMap y))
        (closedFace s) := fun y hy =>
      (((hd y hy).comp y coneMap.contDiff.contDiffAt).contMDiffAt.of_le (by simp)).contMDiffWithinAt
    refine discModel.contMDiffOn_symm.comp h1 fun y hy => ?_
    rw [range_discModel]
    exact hmem y hy
  · have h1 := (hasMFDerivAt_coe_disc _).comp_hasMFDerivWithinAt y hL
    have h2 := (((hd y hy).differentiableAt (by simp)).hasFDerivAt.comp y
      coneMap.hasFDerivAt).hasFDerivWithinAt (s := closedFace s)
    have h3 : ∀ w ∈ closedFace s, flatten (coneMap w) = discRetraction (flatten (coneMap w)) :=
      fun w hw => (congrArg Subtype.val (discRetraction_coe ⟨_, hmem w hw⟩)).symm
    have h4 := TriangulationB.mfderivWithin_eq_on_directions hy hv hsum h2.hasMFDerivWithinAt
      (h1.congr_mono h3 (h3 y hy) Subset.rfl)
    obtain ⟨c, hc⟩ := exists_eq_smul_of_fderiv_flatten (coneMap_ne_zero hs hy) (hy.1.1 3)
      (h4.trans hLv)
    have h5 : v - c • y = 0 := by
      refine eq_zero_of_coneMap_eq_zero hs (fun i hi => ?_) ?_
      · simp [hv i hi, hy.2 i hi]
      · rw [map_sub, map_smul]
        exact sub_eq_zero.2 hc
    have h6 : c = 0 := by
      have h7 := congrArg (fun v : Fin 4 → ℝ => ∑ i, v i) h5
      simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hy.1.2] using h7
    rwa [h6, zero_smul, sub_zero] at h5

/-- The triangulation of the closed unit disc by the cone over the boundary of a triangle. -/
abbrev discTriangulation : TriangulationB Disc := .ofHomeomorph coneComplex coneHomeomorph

/-- The triangulation of the disc is of class `C¹`. -/
theorem isOfClass_discTriangulation : discTriangulation.IsOfClass discModel 1 :=
  ⟨le_rfl, fun _ hs => coneHomeomorph_c1 hs⟩

end ComplementaryLemmas.HopfExterior
