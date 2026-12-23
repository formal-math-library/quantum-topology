/-
The singular fields of a triangulation and of a linear subdivision.
-/
import Canon.Lemmas.EulerStructure.Bijection.Proofs.SmallStars
import Canon.Lemmas.EulerStructure.CanonicalField

/-!
# The singular fields of a triangulation and of a linear subdivision

Both fields are tangent to the simplices of the coarse triangulation and point away from their
faces.  So the segments between their values avoid zero except near the interiors of these
simplices.

## Main results

* `TriangulationB.IsOfClass.exists_forall_segment_ne_zero`
-/

open Set Filter AbstractSimplicialComplex SpineCalculus SpineCalculus.Singular
open scoped Manifold Topology ContDiff

noncomputable section

namespace TriangulationB

theorem inv_le_sum_sq {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ stdSimplex ℝ (Fin n)) :
    (n : ℝ)⁻¹ ≤ ∑ i, y i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
  rw [hy.2, one_pow, Finset.card_univ, Fintype.card_fin] at h
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rwa [inv_le_iff_one_le_mul₀' (by exact_mod_cast hn)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T A : TriangulationB M}

/-- The value of the singular field, with a derivative within the closed face. -/
theorem IsCanonicalFieldOn.apply_eq {v : ∀ x : M, TangentSpace I x}
    (hv : T.IsCanonicalFieldOn I v univ) {x : M} {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (hx : coords T x ∈ closedFace s) {g : (Fin T.numVertices → ℝ) → M}
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y)
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) (coords T x) L) :
    v x = L (barycentreField (coords T x)) := by
  have key (x' : M) (hx' : x' = x) : (v x' : E) = v x := by rw [hx']
  exact (key _ (T.toHomeomorph.apply_symm_apply x)).symm.trans
    (hv s hs g hg (T.toHomeomorph.symm x) hx trivial L hL)

/-- The values of both singular fields at a point of a simplex of the coarse triangulation are the
images of tangent vectors of this simplex. -/
theorem IsOfClass.exists_apply_eq (hT : T.IsOfClass I 1) (h : IsLinearSubdivision T A)
    {v v' : ∀ x : M, TangentSpace I x} (hv : T.IsCanonicalFieldOn I v univ)
    (hv' : A.IsCanonicalFieldOn I v' univ) (x : M) :
    ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] TangentSpace I x,
      (∀ u : Fin T.numVertices → ℝ, (∀ i, coords T x i = 0 → u i = 0) → ∑ i, u i = 0 → L u = 0 →
        u = 0) ∧ v x = L (barycentreField (coords T x)) ∧
      v' x = L (∑ k, barycentreField (coords A x) k • coords T (A.vertex k)) := by
  set s := supportFace T x
  set t := supportFace A x
  have hxs : coords T x ∈ closedFace s := (coords_mem_closedFace_iff T).2 subset_rfl
  have hxt : coords A x ∈ closedFace t := (coords_mem_closedFace_iff A).2 subset_rfl
  have hs := supportFace_mem T x
  have ht := supportFace_mem A x
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 s hs
  obtain ⟨L, hL⟩ : ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] E,
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) (coords T x) L :=
    ⟨_, ((hgc _ hxs).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt⟩
  refine ⟨L, fun u hu h0 => hinj _ hxs _ hL u (fun i hi => hu i (hxs.2 i hi)) h0,
    hv.apply_eq hs hxs hg hL, ?_⟩
  -- the coordinates of the coarse triangulation are linear functions of those of the fine one
  let Φ : (Fin A.numVertices → ℝ) →L[ℝ] Fin T.numVertices → ℝ :=
    (Fintype.linearCombination ℝ fun k => coords T (A.vertex k)).toContinuousLinearMap
  have hΦ (z : A.complex.stdRealization) : coords T (A.toHomeomorph z) = Φ z := h z
  have hx : coords T x = Φ (coords A x) := by
    have := hΦ (A.toHomeomorph.symm x)
    rwa [A.toHomeomorph.apply_symm_apply] at this
  have hts : carrierFace T A t ⊆ s := fun i hi => by
    obtain ⟨k, hk, hki⟩ := (Finset.mem_filter.1 hi).2
    refine mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt ?_)
    have h1 : coords T x i = ∑ k, coords A x k * coords T (A.vertex k) i := by
      rw [hx]
      simp [Φ, Fintype.linearCombination_apply]
    rw [h1]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hxt.1.1 k) ((coords_mem_stdSimplex T _).1 i))
      ⟨k, Finset.mem_univ k, mul_pos ((hxt.1.1 k).lt_of_ne' (Finset.mem_filter.1 hk).2)
        (((coords_mem_stdSimplex T _).1 i).lt_of_ne' hki)⟩
  have hmem {z : Fin A.numVertices → ℝ} (hz : z ∈ closedFace t) : Φ z ∈ closedFace s := by
    have h1 := h.coords_mem_closedFace hts ⟨⟨z, closedFace_subset_realization A.complex ht hz⟩, hz,
      rfl⟩
    rwa [hΦ] at h1
  have hd : HasMFDerivWithinAt 𝓘(ℝ, Fin A.numVertices → ℝ) I (g ∘ Φ) (closedFace t) (coords A x)
      (L.comp Φ) :=
    HasMFDerivWithinAt.comp (u := closedFace s) _ (hx ▸ hL) Φ.hasMFDerivWithinAt fun z hz => hmem hz
  refine (hv'.apply_eq ht hxt (fun z hz => ?_) hd).trans ?_
  · have h1 := hg (T.toHomeomorph.symm (A.toHomeomorph z)) (by
      rw [show (T.toHomeomorph.symm (A.toHomeomorph z)).1 = Φ z from hΦ z]
      exact hmem hz)
    rwa [T.toHomeomorph.apply_symm_apply, show (T.toHomeomorph.symm (A.toHomeomorph z)).1 = Φ z from
      hΦ z] at h1
  · rfl

/-- **The segments between the singular fields** of a triangulation and of a linear subdivision
avoid zero except near the interior of the simplex of the point. -/
theorem IsOfClass.exists_forall_segment_ne_zero (hT : T.IsOfClass I 1)
    (h : IsLinearSubdivision T A) {v v' : ∀ x : M, TangentSpace I x}
    (hv : T.IsCanonicalFieldOn I v univ) (hv' : A.IsCanonicalFieldOn I v' univ) :
    ∃ a > 0, (∀ s ∈ T.faces, a < (s.card : ℝ)⁻¹) ∧ ∀ x ∉ T.smallStar a (supportFace T x),
      ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • v x + τ • v' x ≠ 0 := by
  have hsmall {b : ℝ} (hb : 0 < b) : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < b :=
    (gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ _i : Fin T.numVertices, a < (T.numVertices : ℝ)⁻¹ :=
    eventually_all.2 fun i => hsmall (inv_pos.2 (by exact_mod_cast i.pos))
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k i, coords T (A.vertex k) i ≠ 0 →
      a < (A.numVertices : ℝ)⁻¹ * coords T (A.vertex k) i :=
    eventually_all.2 fun k => eventually_all.2 fun i => by
      by_cases hki : coords T (A.vertex k) i = 0
      · simp [hki]
      · filter_upwards [hsmall (mul_pos (inv_pos.2 (by exact_mod_cast k.pos :
          (0 : ℝ) < A.numVertices)) (((coords_mem_stdSimplex T _).1 i).lt_of_ne' hki))] with a ha _
          using ha
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have ha : 0 < a := ha
  refine ⟨a, ha, fun s hs => ?_, fun x hx τ hτ h0 => ?_⟩
  · obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
    refine (ha1 i).trans_le (inv_anti₀ (by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩) ?_)
    exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin _)
  have hxs : coords T x ∈ closedFace (supportFace T x) := (coords_mem_closedFace_iff T).2 subset_rfl
  obtain ⟨i, hi, hia⟩ : ∃ i ∈ supportFace T x, coords T x i ≤ a := by
    by_contra! h3
    refine hx ⟨h3, ?_⟩
    rwa [Finset.sum_eq_zero fun i hi => hxs.2 i (Finset.mem_compl.1 hi)]
  obtain ⟨L, hL, hvx, hvx'⟩ := hT.exists_apply_eq h hv hv' x
  have hw (k : Fin A.numVertices) := coords_mem_stdSimplex T (A.vertex k)
  have hz (k) : 0 ≤ coords A x k := (coords_mem_stdSimplex A x).1 k
  have hxw (j) : coords T x j = ∑ k, coords A x k * coords T (A.vertex k) j := by
    have h3 := congrFun (h (A.toHomeomorph.symm x)) j
    rw [A.toHomeomorph.apply_symm_apply, Finset.sum_apply] at h3
    exact h3
  have hle (k) (j) : coords A x k * coords T (A.vertex k) j ≤ coords T x j := by
    rw [hxw]
    exact Finset.single_le_sum (f := fun k => coords A x k * coords T (A.vertex k) j)
      (fun k _ => mul_nonneg (hz k) ((hw k).1 j)) (Finset.mem_univ k)
  have hzero {k} {j} (h3 : coords A x k * coords T (A.vertex k) j = 0) :
      barycentreField (coords A x) k * coords T (A.vertex k) j = 0 := by
    rw [barycentreField, mul_right_comm, h3, zero_mul]
  rw [hvx, hvx', ← map_smul, ← map_smul, ← map_add] at h0
  have h3 := congrFun (hL _ (fun j hj => ?_) ?_ h0) i
  · have hi0 := ((coords_mem_stdSimplex T x).1 i).lt_of_ne' (Finset.mem_filter.1 hi).2
    have hp1 : 0 < barycentreField (coords T x) i := mul_pos hi0 (sub_pos.2
      ((hia.trans_lt (ha1 i)).trans_le (inv_le_sum_sq (coords_mem_stdSimplex T x))))
    have hp2 : 0 < ∑ k, barycentreField (coords A x) k * coords T (A.vertex k) i := by
      have hpos (k) (hne : coords A x k * coords T (A.vertex k) i ≠ 0) :
          0 < barycentreField (coords A x) k * coords T (A.vertex k) i := by
        have hwk := ((hw k).1 i).lt_of_ne' (right_ne_zero_of_mul hne)
        refine mul_pos (mul_pos ((hz k).lt_of_ne' (left_ne_zero_of_mul hne)) (sub_pos.2 ?_)) hwk
        refine lt_of_lt_of_le ?_ (inv_le_sum_sq (coords_mem_stdSimplex A x))
        exact lt_of_mul_lt_mul_right (((hle k i).trans hia).trans_lt (ha2 k i hwk.ne')) hwk.le
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxw i ▸ hi0.ne')
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k, Finset.mem_univ k, hpos k hk⟩
      by_cases h4 : coords A x k * coords T (A.vertex k) i = 0
      · exact (hzero h4).ge
      · exact (hpos k h4).le
    refine (mem_Ioi.1 (convex_Ioi (0 : ℝ) hp1 hp2 (sub_nonneg.2 hτ.2) hτ.1 (by ring))).ne' ?_
    simpa using h3
  · have h3 (k) : barycentreField (coords A x) k * coords T (A.vertex k) j = 0 :=
      hzero ((hj ▸ hle k j).antisymm (mul_nonneg (hz k) ((hw k).1 j)))
    have h4 : barycentreField (coords T x) j = 0 := by simp [barycentreField, hj]
    simp [h4, h3]
  · have h3 := (barycentreField_direction hxs).2
    obtain ⟨t, -, hxt⟩ := exists_coords_mem_closedFace A x
    have h4 := (barycentreField_direction hxt).2
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [h3, Finset.sum_comm]
    simp only [← Finset.mul_sum, (hw _).2, mul_one, h4, mul_zero, add_zero]

end TriangulationB
