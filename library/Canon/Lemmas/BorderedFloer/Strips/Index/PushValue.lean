/-
The values on the fibres of the vectors of a frame of the push forward.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushFrame

/-!
# Values on the fibres

A vector in the coordinates of a frame of the push forward has a value at every point of a chart
over its point of the strip.  The values change by the factors, are real over the edges, and over a
regular value determine the vector; near any point of the strip prescribed values are taken by the
solutions through the matrix of sheets.  So off the branch points each point has a column: the
vector whose value is one there and zero at the other points of its fibre.

## Main definitions and results

* `BorderedFloer.Strips.Index.PushFrame.value`: the values.
* `BorderedFloer.Strips.Index.PushFrame.eq_zero_of_value`: they determine the vector.
* `BorderedFloer.Strips.Index.PushFrame.value_solve`: prescribed values.
* `BorderedFloer.Strips.Index.PushFrame.exists_column`: the columns.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis HeegaardFloer StripCover RowProjection
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- The projection of a point of a chart is the reading of its coordinates. -/
theorem point_mem_fibre {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    C.point k x ∈ C.fibre (equivRealProdCLM.symm (holoMap (C.read k) x)) :=
  ⟨C.point_notMem hx, by rw [C.proj_point hx, holoMap, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- Readings map domains into the strip. -/
theorem holoMap_read_mem {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k) :
    holoMap (C.read k) x ∈ strip := by
  refine ⟨?_, trivial⟩
  simpa [holoMap, closedStrip] using C.read_mem_closedStrip hx

/-- Two charts read a common point at the same point of the strip. -/
theorem holoMap_read_coords {k i : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k)
    (hi : C.point k x ∈ (C.chart i).source) :
    holoMap (C.read i) (C.coords i (C.point k x)) = holoMap (C.read k) x := by
  simp only [holoMap, coords, ContinuousLinearEquiv.symm_apply_apply]
  rw [← C.proj_eq_read hi, C.proj_point hx]

/-- Readings are smooth. -/
theorem contDiff_holoMap_read (k : ι) : ContDiff ℝ ∞ (holoMap (C.read k)) :=
  equivRealProdCLM.contDiff.comp (((C.differentiable_read k).contDiff).restrict_scalars ℝ |>.comp
    equivRealProdCLM.symm.contDiff)

/-- The coordinates of a domain but the branch point. -/
def regularDom (k : ι) : Set (ℝ × ℝ) :=
  {x | x ∈ C.dom k ∧ (k ∈ C.branched → equivRealProdCLM.symm x ≠ C.center k)}

/-- The points over the branch values are scattered in the domains. -/
theorem dom_subset_closure (k : ι) :
    C.dom k ⊆ closure (C.regularDom k ∩ {x | holoMap (C.read k) x ∉ C.sing}) := by
  classical
  obtain ⟨U, hU, hUd⟩ := C.exists_open_dom k
  set B : Set (ℝ × ℝ) := (⋃ w ∈ C.sing, {x | holoMap (C.read k) x = w}) ∪
    {equivRealProdCLM (C.center k)}
  have hBfin : B.Finite := by
    refine (C.sing.finite_toSet.biUnion fun w _ => ?_).union (finite_singleton _)
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C.mult k + 1)
    have h := C.card_le_mult (k := k) (w := equivRealProdCLM.symm w)
      (s := s.image fun x => equivRealProdCLM.symm x) fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        rw [← (show holoMap (C.read k) x = w from hs hx), holoMap,
          ContinuousLinearEquiv.symm_apply_apply]
    rw [Finset.card_image_of_injective s equivRealProdCLM.symm.injective, hcard] at h
    omega
  have h1 : U ∩ interior strip ⊆ closure (U ∩ interior strip ∩ Bᶜ) :=
    (hBfin.countable.dense_compl ℝ).open_subset_closure_inter (hU.inter isOpen_interior)
  have h2 : C.dom k ⊆ closure (U ∩ interior strip) := by
    rw [hUd]
    exact (inter_subset_inter_right U CR.closure_interior_strip.ge).trans hU.inter_closure
  refine h2.trans (closure_minimal (h1.trans (closure_mono ?_)) isClosed_closure)
  intro x hx
  simp only [B, mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop,
    mem_singleton_iff, not_or, not_exists, not_and] at hx
  refine ⟨⟨hUd.symm.subset ⟨hx.1.1, interior_subset hx.1.2⟩, fun _ h => hx.2.2 ?_⟩, fun h =>
    hx.2.1 _ h rfl⟩
  rw [← h, ContinuousLinearEquiv.apply_symm_apply]

end BranchedCharts

variable [DecidableEq ι] {S S' : Linear.GluingSystem ι 1} {D : BranchedSystem X g S S'}

namespace PushFrame

variable (F : PushFrame D)

/-- The coefficients of the value at a point of a chart. -/
def valueRow (k : ι) (x : ℝ × ℝ) : Fin g → ℂ :=
  D.row k x ᵥ* F.frame (holoMap (D.toBranchedCharts.read k) x)

/-- **The value at a point of a chart** of a vector over its point of the strip. -/
def value (k : ι) (x : ℝ × ℝ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, F.valueRow k x j • ContinuousLinearMap.proj j

/-- It is the row applied to the vector in the frame. -/
theorem value_apply (k : ι) (x : ℝ × ℝ) (c : Fin g → ℂ) : F.value k x c =
    ∑ n, D.row k x n * (F.frame (holoMap (D.toBranchedCharts.read k) x) *ᵥ c) n := by
  simp only [value, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact (Matrix.dotProduct_mulVec _ _ _).symm

/-- It is smooth. -/
theorem smooth_value (k : ι) :
    ContDiffOn ℝ ∞ (F.value k) (D.toBranchedCharts.dom k) := by
  refine ContDiffOn.sum fun j _ => ?_
  have h : ContDiffOn ℝ ∞ (fun x => F.valueRow k x j) (D.toBranchedCharts.dom k) :=
    ContDiffOn.sum fun n _ => ?_
  · exact h.smul contDiffOn_const
  exact (D.smooth_row k n).mul ((F.smooth n j).comp
    (D.toBranchedCharts.contDiff_holoMap_read k).contDiffOn
      fun x hx => D.toBranchedCharts.holoMap_read_mem hx)

/-- The values change by the factors. -/
theorem value_eq_factor_mul {k i : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hi : D.toBranchedCharts.point k x ∈ (D.chart i).source) (c : Fin g → ℂ) :
    F.value k x c = D.factor k i (D.toBranchedCharts.point k x) *
      F.value i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)) c := by
  simp only [value_apply, D.toBranchedCharts.holoMap_read_coords hx hi,
    D.row_eq_factor_mul hx hi, mul_assoc, ← Finset.mul_sum]

/-- Over the edges real vectors have real values. -/
theorem value_im {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (he : x.1 = 0 ∨ x.1 = 1) {c : Fin g → ℂ} (hc : c ∈ CR.realSubspace g) :
    (F.value k x c).im = 0 := by
  have hk := (D.toBranchedCharts.notMem_branched_of_edge hx he
    (D.toBranchedCharts.point_mem_source hx)).1
  have hy : holoMap (D.toBranchedCharts.read k) x = x := by
    rw [holoMap, BranchedCharts.read, if_neg hk, id, ContinuousLinearEquiv.apply_symm_apply]
  have hxs := D.toBranchedCharts.dom_subset k hx
  simp [value_apply, hy, Matrix.mulVec, dotProduct, D.row_im hx he, F.real x hxs he,
    show ∀ j, (c j).im = 0 from hc]

/-- Above the height the value in an end chart is the coordinate of the frame. -/
theorem value_endTop {j : Fin g} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : D.height ≤ x.2)
    (c : Fin g → ℂ) : F.value (D.endTop j) x c =
      (F.frame x *ᵥ c) ⟨D.endTop j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ := by
  rw [value_apply, holoMap, BranchedCharts.read, if_neg (D.end_unbranched j).1, id,
    ContinuousLinearEquiv.apply_symm_apply, Finset.sum_eq_single
      (⟨D.endTop j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ : D.Column) (fun n _ hn => ?_) (by simp),
    (D.row_endTop hx hH _).2, if_pos rfl, one_mul]
  rw [(D.row_endTop hx hH n).2, if_neg fun h => hn ?_, zero_mul]
  obtain ⟨k, l⟩ := n
  obtain rfl : k = D.endTop j := h
  exact congrArg (Sigma.mk (D.endTop j)) (Fin.ext (D.toBranchedCharts.column_val_eq_zero
    (n := ⟨D.endTop j, l⟩) (D.end_unbranched j).1))

/-- So below the opposite height. -/
theorem value_endBot {j : Fin g} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : x.2 ≤ -D.height)
    (c : Fin g → ℂ) : F.value (D.endBot j) x c =
      (F.frame x *ᵥ c) ⟨D.endBot j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ := by
  rw [value_apply, holoMap, BranchedCharts.read, if_neg (D.end_unbranched j).2, id,
    ContinuousLinearEquiv.apply_symm_apply, Finset.sum_eq_single
      (⟨D.endBot j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ : D.Column) (fun n _ hn => ?_) (by simp),
    (D.row_endBot hx hH _).2, if_pos rfl, one_mul]
  rw [(D.row_endBot hx hH n).2, if_neg fun h => hn ?_, zero_mul]
  obtain ⟨k, l⟩ := n
  obtain rfl : k = D.endBot j := h
  exact congrArg (Sigma.mk (D.endBot j)) (Fin.ext (D.toBranchedCharts.column_val_eq_zero
    (n := ⟨D.endBot j, l⟩) (D.end_unbranched j).2))

section Solve

variable {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W)

/-- The vector with prescribed sheet values. -/
def solve (y : ℝ × ℝ)
    (u : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ) : Fin g → ℂ :=
  colSolve (F.frame y) *ᵥ (rowSolve (D.sheetMatrix M y) *ᵥ u)

/-- **Prescribed values.** -/
theorem sheetMatrix_frame_solve {y : ℝ × ℝ} (hy : y ∈ W ∩ strip)
    (u : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ) :
    D.sheetMatrix M y *ᵥ (F.frame y *ᵥ F.solve M y u) = u := by
  have hd := D.det_sheetMatrix_ne_zero M hy
  rw [solve, Matrix.mulVec_mulVec (M := F.frame y), F.frame_colSolve y hy.2, F.proj_eq M y hy,
    Matrix.mulVec_mulVec, mul_rowProj hd, Matrix.mulVec_mulVec, mul_rowSolve hd,
    Matrix.one_mulVec]

/-- The values of a solution: those prescribed for the sheets and the polynomials about the branch
points. -/
theorem value_solve {y x : ℝ × ℝ} (hy : y ∈ W ∩ strip) {k : ι}
    (hx : x ∈ D.toBranchedCharts.dom k) (he : holoMap (D.toBranchedCharts.read k) x = y)
    (u : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ) :
    (∃ j, D.toBranchedCharts.point k x =
        D.toBranchedCharts.point (M.sheetChart j) (M.sheet j y) ∧
      F.value k x (F.solve M y u) =
        D.factor k (M.sheetChart j) (D.toBranchedCharts.point k x) * u (.inl j)) ∨
      ∃ k' : M.centres, k = k' ∧ D.toBranchedCharts.point k x ∈ M.nbhd (.inr k') ∧
        F.value k x (F.solve M y u) = ∑ l : Fin (D.toBranchedCharts.mult k'),
          u (.inr ⟨k', l⟩) * (equivRealProdCLM.symm x - D.center k') ^ (l : ℕ) := by
  have key := F.sheetMatrix_frame_solve M hy u
  rcases M.cover y hy _ (he ▸ D.toBranchedCharts.point_mem_fibre hx) with ⟨j, hj⟩ | ⟨k', hk'⟩
  · obtain ⟨hd, hr, -, -⟩ := M.sheet_mem j y hy
    have hsrc : D.toBranchedCharts.point k x ∈ (D.chart (M.sheetChart j)).source :=
      hj ▸ D.toBranchedCharts.point_mem_source hd
    refine .inl ⟨j, hj, ?_⟩
    rw [F.value_eq_factor_mul hx hsrc, value_apply,
      D.toBranchedCharts.holoMap_read_coords hx hsrc, he, hj, D.toBranchedCharts.coords_point hd]
    exact congrArg _ (congrFun key (.inl j))
  · have hk : k = k' := by
      by_contra hne
      exact (M.core k' _ hk').2.2 k hne (D.toBranchedCharts.point_mem_source hx)
    subst hk
    refine .inr ⟨k', rfl, hk', ?_⟩
    rw [value_apply, he, D.sum_row_core M hk' hx]
    exact Finset.sum_congr rfl fun l _ => by
      rw [← D.sheetMatrix_mulVec_inr M y (F.frame y *ᵥ F.solve M y u) ⟨k', l⟩, key]

/-- Solutions of smooth prescriptions are smooth. -/
theorem smooth_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f : E → ℝ × ℝ} (hf : ContDiffOn ℝ ∞ f s) (hmaps : MapsTo f s (W ∩ strip))
    {u : E → Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ}
    (hu : ∀ a, ContDiffOn ℝ ∞ (fun e => u e a) s) :
    ContDiffOn ℝ ∞ (fun e => F.solve M (f e) (u e)) s := by
  refine contDiffOn_pi.2 fun j => ContDiffOn.sum fun n _ => ContDiffOn.mul ?_ ?_
  · exact (contDiffOn_colSolve (F.smooth) F.injective j n).comp hf fun e he => (hmaps he).2
  · exact ContDiffOn.sum fun a _ => ((contDiffOn_rowSolve (D.smooth_sheetMatrix M)
      (fun y hy => D.det_sheetMatrix_ne_zero M hy) n a).comp hf hmaps).mul (hu a)

end Solve

variable [CompactSpace X]

/-- **The values over a regular value determine the vector.** -/
theorem eq_zero_of_value {y : ℝ × ℝ} (hy : y ∈ strip) (hys : y ∉ D.toBranchedCharts.sing)
    {c : Fin g → ℂ}
    (h : ∀ k, ∀ x ∈ D.toBranchedCharts.dom k, holoMap (D.toBranchedCharts.read k) x = y →
      F.value k x c = 0) : c = 0 := by
  obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
  refine F.injective y hy c ?_
  have hker : D.sheetMatrix M y *ᵥ (F.frame y *ᵥ c) = 0 :=
    (D.sheetMatrix_mulVec_eq_zero_iff M ⟨hyW, hy⟩ hys _).2 fun k x hx he => by
      rw [← h k x hx he, value_apply, he]
  rw [← F.proj_frame y hy, ← Matrix.mulVec_mulVec, F.proj_eq M y ⟨hyW, hy⟩, rowProj,
    ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]

open Classical in
/-- **Columns.**  Off the branch point each point of a chart has a smooth column: over a regular
value its value is one at the point and zero at the other points of the fibre. -/
theorem exists_column (k : ι) :
    ∃ B : ℝ × ℝ → Fin g → ℂ, ContDiffOn ℝ ∞ B (D.toBranchedCharts.regularDom k) ∧
      ∀ x ∈ D.toBranchedCharts.regularDom k,
        holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing →
        ∀ i, ∀ x' ∈ D.toBranchedCharts.dom i,
          holoMap (D.toBranchedCharts.read i) x' = holoMap (D.toBranchedCharts.read k) x →
          F.value i x' (B x) =
            if D.toBranchedCharts.point i x' = D.toBranchedCharts.point k x then
              D.factor i k (D.toBranchedCharts.point k x) else 0 := by
  set C := D.toBranchedCharts
  have hdense : C.regularDom k ⊆ closure (C.regularDom k ∩
      {x | holoMap (C.read k) x ∉ C.sing}) := Subset.trans (fun x hx => hx.1)
        (C.dom_subset_closure k)
  refine (DenseGlue.exists_contDiffOn (n := ∞) (F := Fin g → ℂ) hdense
    (fun x b => ∀ i, ∀ x' ∈ C.dom i, holoMap (C.read i) x' = holoMap (C.read k) x →
      F.value i x' b = if C.point i x' = C.point k x then D.factor i k (C.point k x) else 0)
    (fun x hx a b ha hb => sub_eq_zero.1 (F.eq_zero_of_value (C.holoMap_read_mem hx.1.1) hx.2
      fun i x' hx' he => by rw [map_sub, ha i x' hx' he, hb i x' hx' he, sub_self]))
    fun x₀ hx₀ => ?_).imp fun B hB => ⟨hB.1, fun x hx hs => hB.2 x ⟨hx, hs⟩⟩
  obtain ⟨W, hyW, M, hM⟩ := C.exists_sheetsAt (C.holoMap_read_mem hx₀.1)
  obtain ⟨j₀, hj₀⟩ : ∃ j, C.point k x₀ =
      C.point (M.sheetChart j) (M.sheet j (holoMap (C.read k) x₀)) := by
    rcases M.cover _ ⟨hyW, C.holoMap_read_mem hx₀.1⟩ _ (C.point_mem_fibre hx₀.1) with h | ⟨k', hk'⟩
    · exact h
    exfalso
    obtain rfl : k = k' := by
      by_contra hne
      exact (M.core k' _ hk').2.2 k hne (C.point_mem_source hx₀.1)
    have h := C.eq_center (M.centres_subset k'.2) (C.point_mem_source hx₀.1)
      ((C.point_mem_fibre hx₀.1).2.trans (hM k' k'.2).symm)
    refine hx₀.2 (M.centres_subset k'.2) ?_
    have h' := congrArg (D.chart (k' : ι)).toFun h
    rwa [BranchedCharts.point, (D.chart (k' : ι)).right_inv' hx₀.1,
      (D.chart (k' : ι)).right_inv' (C.proj_center (M.centres_subset k'.2)).2.2] at h'
  obtain ⟨O, hO, hOd⟩ := C.exists_open_dom k
  obtain ⟨U, hU, hUp⟩ := continuousOn_iff'.1 (C.continuousOn_point k) _ (M.nbhd_open (.inl j₀))
  set V : Set (ℝ × ℝ) := O ∩ U ∩ holoMap (C.read k) ⁻¹' W
  have hV : ∀ x ∈ V ∩ C.regularDom k, holoMap (C.read k) x ∈ W ∩ strip ∧
      C.point k x = C.point (M.sheetChart j₀) (M.sheet j₀ (holoMap (C.read k) x)) := fun x hx => by
    have hy : holoMap (C.read k) x ∈ W ∩ strip := ⟨hx.1.2, C.holoMap_read_mem hx.2.1⟩
    have hn : C.point k x ∈ M.nbhd (.inl j₀) := (hUp.symm.subset ⟨hx.1.1.2, hx.2.1⟩).1
    refine ⟨hy, ?_⟩
    rcases M.cover _ hy _ (C.point_mem_fibre hx.2.1) with ⟨j, hj⟩ | ⟨k', hk'⟩
    · by_cases hjj : j = j₀
      · rwa [hjj] at hj
      · exact absurd (hj ▸ hn) (Set.disjoint_left.1 (M.nbhd_disjoint fun h => hjj
          (Sum.inl_injective h)) (M.sheet_mem j _ hy).2.2.1)
    · exact absurd hn (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inr_ne_inl) hk')
  refine ⟨V, (hO.inter hU).inter (M.isOpen.preimage (C.contDiff_holoMap_read k).continuous),
    ⟨⟨(hOd.subset hx₀.1).1, (hUp.subset ⟨?_, hx₀.1⟩).1⟩, hyW⟩, fun x =>
      D.factor (M.sheetChart j₀) k (C.point k x) •
        F.solve M (holoMap (C.read k) x) (Pi.single (.inl j₀) 1), ?_, ?_⟩
  · rw [mem_preimage, hj₀]
    exact (M.sheet_mem j₀ _ ⟨hyW, C.holoMap_read_mem hx₀.1⟩).2.2.1
  · have hmaps : MapsTo (holoMap (C.read k)) (V ∩ C.regularDom k) (W ∩ strip) :=
      fun x hx => (hV x hx).1
    refine (((D.smooth_factor (M.sheetChart j₀) k).comp ((M.smooth j₀).comp
      (C.contDiff_holoMap_read k).contDiffOn hmaps) fun x hx => ⟨(M.sheet_mem j₀ _ (hmaps hx)).1,
        (hV x hx).2 ▸ C.point_mem_source hx.2.1⟩).congr fun x hx => ?_).smul
      (F.smooth_solve M (C.contDiff_holoMap_read k).contDiffOn hmaps fun a => contDiffOn_const)
    exact congrArg _ (hV x hx).2
  intro x hx i x' hx' he
  obtain ⟨hy, hp⟩ := hV x ⟨hx.1, hx.2.1⟩
  rw [map_smul, smul_eq_mul]
  rcases F.value_solve M hy hx' he (Pi.single (.inl j₀) 1) with
    ⟨j, hj, hval⟩ | ⟨k', rfl, hk', hval⟩
  · rw [hval]
    by_cases hjj : j = j₀
    · subst hjj
      rw [if_pos (hj.trans hp.symm), Pi.single_eq_same, mul_one, hj, ← hp, mul_comm,
        D.factor_mul _ ((hp ▸ C.point_mem_source (M.sheet_mem j _ hy).1 :))
          (C.point_mem_source hx.2.1.1)]
      rw [hp, ← hj]
      exact C.point_mem_source hx'
    · rw [Pi.single_eq_of_ne (fun h => hjj (Sum.inl_injective h)), mul_zero, mul_zero, if_neg]
      intro h
      have h' := hj.symm.trans (h.trans hp)
      exact Set.disjoint_left.1 (M.nbhd_disjoint fun h => hjj (Sum.inl_injective h))
        (M.sheet_mem j _ hy).2.2.1 (h' ▸ (M.sheet_mem j₀ _ hy).2.2.1)
  · rw [hval, Finset.sum_eq_zero fun l _ => by rw [Pi.single_eq_of_ne Sum.inr_ne_inl, zero_mul],
      mul_zero, if_neg]
    exact fun h => Set.disjoint_left.1 (M.nbhd_disjoint Sum.inr_ne_inl) hk'
      ((h.trans hp) ▸ (M.sheet_mem j₀ _ hy).2.2.1)

end PushFrame

end BorderedFloer.Strips.Index
