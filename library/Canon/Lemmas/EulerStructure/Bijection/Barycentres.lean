/-
The barycentres of the simplices of a triangulated manifold: open cells and interior points.
-/
import Canon.Lemmas.EulerStructure.Correspondence.SingularTrace
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Barycentres in a triangulated manifold

Let the closed cells of a CW structure be the closed simplices of a triangulation.  Then the
barycentre of a simplex lies in the open cell.  In a `C¹` triangulation of a manifold with boundary
the barycentre of a simplex which is a face of no other one is an interior point of the manifold, so
there are barycentres in the interior of every component.

## Main results

* `TriangulationB.IsBarycentre.mem_openCell`: barycentres lie in the open cells.
* `TriangulationB.IsOfClass.mem_interior_of_maximal`: barycentres in the interior.
-/

open Set Filter Asymptotics AbstractSimplicialComplex Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

section Cells

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {s t : Finset (Fin T.numVertices)}
  {x : X}

/-- The barycentre of a simplex lies in the closed simplex. -/
theorem IsBarycentre.mem_simplex (hs : s ∈ T.complex.faces) (hx : T.IsBarycentre s x) :
    x ∈ T.simplex s := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, ?_, rfl⟩
  rw [mem_preimage, funext hy]
  exact barycentre_mem_closedFace (T.nonempty_of_mem s hs)

/-- A simplex is a face of every simplex which contains its barycentre. -/
theorem IsBarycentre.subset (hs : s ∈ T.complex.faces) (hx : T.IsBarycentre s x)
    (h : x ∈ T.simplex t) : s ⊆ t := fun i hi => by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, hzy⟩ := h
  obtain rfl := T.toHomeomorph.injective hzy
  refine mem_of_mem_closedFace_of_ne_zero hz ?_
  rw [hy i, if_pos hi]
  exact inv_ne_zero (by exact_mod_cast (T.nonempty_of_mem s hs).card_pos.ne')

/-- If the closed cells are the closed simplices, the barycentre of a simplex lies in the open
cell. -/
theorem IsBarycentre.mem_openCell [CWComplex (univ : Set X)]
    (hcell : ∀ n (i : cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s) {n : ℕ} {i : cell (univ : Set X) n}
    (hs : s ∈ T.complex.faces) (hi : closedCell n i = T.simplex s) (hx : T.IsBarycentre s x) :
    x ∈ openCell n i := by
  have h1 : x ∈ closedCell n i := hi ▸ hx.mem_simplex hs
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at h1
  refine h1.resolve_left fun h => ?_
  obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_closedCell n i
  obtain ⟨m, hm, j, -, hj⟩ : ∃ m < n, ∃ j ∈ J m, x ∈ closedCell m j := by simpa using hJ h
  obtain ⟨t, -, htm, htj⟩ := hcell m j
  obtain ⟨t', ht', htn, hti⟩ := hcell n i
  obtain rfl := eq_of_simplex_eq hs ht' (hi.symm.trans hti)
  have := Finset.card_le_card (hx.subset hs (htj ▸ hj))
  omega

/-- If the closed cells are the closed simplices, the barycentres are points in the open cells. -/
theorem exists_forall_isBarycentre [CWComplex (univ : Set X)]
    (hcell : ∀ n (i : cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s) :
    ∃ p : (Σ n, cell (univ : Set X) n) → X, (∀ c, p c ∈ openCell c.1 c.2) ∧
      ∀ c, ∀ s ∈ T.complex.faces, closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (p c) := by
  choose σ hσ _ hσc using fun c : Σ n, cell (univ : Set X) n => hcell c.1 c.2
  have hb : ∀ c, T.IsBarycentre (σ c) (T.barycentre (σ c) (hσ c)) := fun c =>
    ⟨T.barycentreCoord (σ c) (hσ c), fun _ => rfl, rfl⟩
  refine ⟨_, fun c => (hb c).mem_openCell hcell (hσ c) (hσc c), fun c s hs hc => ?_⟩
  obtain rfl := eq_of_simplex_eq hs (hσ c) (hc.symm.trans (hσc c))
  exact hb c

end Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

/-- In a `C¹` triangulation of a manifold with boundary, the barycentre of a simplex which is a face
of no other simplex is an interior point of the manifold. -/
theorem IsOfClass.mem_interior_of_maximal (hT : T.IsOfClass I 1) {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hmax : ∀ t ∈ T.complex.faces, s ⊆ t → t = s) {b : M} (hb : T.IsBarycentre s b) :
    b ∈ I.interior M := by
  by_contra hbi
  replace hbi : b ∈ I.boundary M := (I.isBoundaryPoint_iff_not_isInteriorPoint b).2 hbi
  obtain ⟨v, -, hv⟩ := hT.exists_continuous_isCanonicalFieldOn
  obtain ⟨⟨y, hyr⟩, hy, rfl⟩ := hb
  replace hy : ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := hy
  have hsn := T.nonempty_of_mem s hs
  have hpos : ∀ i ∈ s, 0 < y i := fun i hi => by
    have : (0 : ℝ) < s.card := by exact_mod_cast hsn.card_pos
    simpa [hy i, hi] using this
  have hys : y ∈ closedFace s := funext hy ▸ barycentre_mem_closedFace hsn
  obtain ⟨A, hA, -⟩ := hasFDerivAt_barycentreField y
  obtain ⟨g, D, hg, hD, hDinj, hDo, -⟩ := hT.exists_isLittleO hv hs hy hys hA
  have hgy : g y = T.toHomeomorph ⟨y, hyr⟩ := hg ⟨y, hyr⟩ hys
  rw [← hgy] at hbi
  set e := extChartAt I (g y)
  have hb0 : ℓ (e (g y)) = 0 :=
    VectorFieldTrace.apply_extChartAt_eq_zero hI (mem_extChartAt_source _) hbi
  obtain ⟨q, hq⟩ : ∃ q : E, 0 < ℓ q := by
    by_contra! h
    have h1 : range I = univ := hI.trans (eq_univ_of_forall fun z => by simpa using h (-z))
    have h2 : e (g y) ∈ frontier (range I) := hbi
    simp [h1] at h2
  -- the differential is injective in the directions of the simplex
  obtain ⟨c, hc, hcD⟩ := exists_forall_mul_norm_le (faceDirection s) (B := D) (B' := D)
    fun w hw a _ h => hDinj w hw (by rwa [← add_smul, sub_add_cancel, one_smul] at h)
  have hD0 : ∀ w ∈ faceDirection s, ℓ (D w) = 0 := fun w hw =>
    apply_eq_zero_of_mem_faceDirection hys hpos hD (fun z hz => by
      rw [hb0]
      rwa [hI] at hz) hw
  -- the points near the barycentre lie in the simplex
  let F : M → Fin T.numVertices → ℝ := fun x => T.toHomeomorph.symm x
  have hFy : F (g y) = y := by simp [F, hgy]
  have hF : Continuous F := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  have hFs : ∀ᶠ x in 𝓝 (g y), F x ∈ closedFace s := by
    have h1 : ∀ᶠ x in 𝓝 (g y), ∀ i ∈ s, F x i ≠ 0 := (Filter.eventually_all_finset s).2 fun i hi =>
      ((continuous_apply i).comp hF).continuousAt.eventually_ne (by
        simpa [hFy] using (hpos i hi).ne')
    filter_upwards [h1] with x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    rwa [hmax t ht fun i hi => mem_of_mem_closedFace_of_ne_zero hxt (hx i hi)] at hxt
  obtain ⟨ε, ⟨hεc, hεq⟩, hε⟩ : ∃ ε, (2 * ε < c ∧ 2 * ε * (‖ℓ‖ * ‖q‖) < c * ℓ q) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * ε < c := ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using hc)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * ε * (‖ℓ‖ * ‖q‖) < c * ℓ q := ContinuousAt.eventually_lt
      (by fun_prop) continuousAt_const (by simpa using mul_pos hc hq)
    exact (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hx : ∀ᶠ x in 𝓝 (g y), ‖e x - e (g y) - D (F x - y)‖ ≤ ε * ‖F x - y‖ ∧
      F x - y ∈ faceDirection s := by
    have h1 : Tendsto F (𝓝 (g y)) (𝓝[closedFace s] y) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [hFy] using hF.tendsto (g y), hFs⟩
    filter_upwards [h1.eventually (hDo.bound hε), hFs] with x h2 h3
    rw [hg (T.toHomeomorph.symm x) h3, T.toHomeomorph.apply_symm_apply] at h2
    exact ⟨h2, fun i hi => by simp [h3.2 i hi, hys.2 i hi], by
      simp [Finset.sum_sub_distrib, h3.1.2, hys.1.2]⟩
  -- a curve which leads into the interior
  have hcurve : Tendsto (fun t : ℝ => e (g y) + t • q) (𝓝[>] 0) (𝓝[range I] (e (g y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hI, mem_ofPred_eq, map_add, hb0, zero_add, map_smul, smul_eq_mul]
      exact (mul_pos ht hq).le
  have hsymm : Tendsto e.symm (𝓝[range I] (e (g y))) (𝓝 (g y)) := by
    have h1 := (continuousAt_extChartAt_symm (I := I) (g y)).tendsto
    rw [extChartAt_to_inv] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := ((hcurve.eventually ((hsymm.eventually hx).and
    (extChartAt_target_mem_nhdsWithin (I := I) (g y)))).and self_mem_nhdsWithin).exists
  replace ht : 0 < t := ht
  rw [e.right_inv h3, add_sub_cancel_left] at h1
  set w := F (e.symm (e (g y) + t • q)) - y
  have h4 : c * ‖w‖ ≤ ‖D w‖ := by simpa using hcD w h2 0 (by simp)
  have h5 : ‖D w‖ ≤ t * ‖q‖ + ε * ‖w‖ := by
    have h6 := norm_sub_le (t • q) (t • q - D w)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le] at h6
    linarith
  have h6 : t * ℓ q ≤ ‖ℓ‖ * (ε * ‖w‖) := by
    have h7 := (le_abs_self _).trans (ℓ.le_opNorm (t • q - D w))
    rw [map_sub, hD0 w h2, sub_zero, map_smul, smul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have h7 : c * ‖w‖ ≤ 2 * (t * ‖q‖) := by nlinarith [norm_nonneg w]
  have h8 : c * (t * ℓ q) ≤ ‖ℓ‖ * ε * (2 * (t * ‖q‖)) := by
    have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (norm_nonneg ℓ) hε.le)
    nlinarith [mul_le_mul_of_nonneg_left h6 hc.le]
  nlinarith [mul_lt_mul_of_pos_right hεq ht]

/-- Every component of a manifold with a `C¹` triangulation contains the barycentre of a simplex
which is an interior point of the manifold. -/
theorem IsOfClass.exists_isBarycentre_mem_interior (hT : T.IsOfClass I 1) {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) (x : M) :
    ∃ s ∈ T.complex.faces, ∃ b, T.IsBarycentre s b ∧ b ∈ connectedComponent x ∧
      b ∈ I.interior M := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  obtain ⟨s, hts, hs⟩ := Finset.exists_le_maximal (Finset.univ.filter (· ∈ T.complex.faces))
    (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)
  have hsf : s ∈ T.complex.faces := (Finset.mem_filter.1 hs.1).2
  have hb : T.IsBarycentre s (T.barycentre s hsf) := ⟨T.barycentreCoord s hsf, fun _ => rfl, rfl⟩
  have hc : IsPreconnected (T.simplex s) := by
    refine IsPreconnected.image ?_ _ T.toHomeomorph.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (closedFace_subset_realization _ hsf)]
    exact (convex_closedFace s).isPreconnected
  exact ⟨s, hsf, _, hb, hc.subset_connectedComponent
    ⟨_, closedFace_mono hts hxt, T.toHomeomorph.apply_symm_apply x⟩ (hb.mem_simplex hsf),
    hT.mem_interior_of_maximal hI hsf (fun u hu hsu => Finset.Subset.antisymm
      (hs.2 (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩) hsu) hsu) hb⟩

end TriangulationB
