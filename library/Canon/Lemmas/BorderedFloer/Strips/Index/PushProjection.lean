/-
The projections along the kernels of the rows of a branched system.
-/
import Canon.Lemmas.Analysis.Calculus.DenseGlue
import Canon.Lemmas.BorderedFloer.Strips.Index.Sheets
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The push forward of the line as a family of projections

Over a regular value the vectors killed by all rows over it form the kernel of the map onto the
`g` values on the fibre; the orthogonal projections along these kernels extend smoothly over the
branch values.  They have trace `g`, are real over the edges and constant near the ends.

## Main results

* `BorderedFloer.Strips.Index.BranchedSystem.exists_pushProjection`.
-/

open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover RowProjection
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- The regular values are dense in the strip. -/
theorem strip_subset_closure_regular : strip ⊆ closure (strip ∩ (↑C.sing : Set (ℝ × ℝ))ᶜ) := by
  refine CR.closure_interior_strip.ge.trans (closure_minimal ?_ isClosed_closure)
  exact ((C.sing.finite_toSet.countable.dense_compl ℝ).open_subset_closure_inter
    isOpen_interior).trans (closure_mono (inter_subset_inter_left _ interior_subset))

/-- A chart about a branch point does not meet the edges. -/
theorem notMem_branched_of_read {k : ι} {x y : ℝ × ℝ} (hx : x ∈ C.dom k)
    (hr : holoMap (C.read k) x = y) (he : y.1 = 0 ∨ y.1 = 1) : k ∉ C.branched := fun hk => by
  have hq := C.point_mem_source hx
  have hi : C.point k x ∉ (𝓡∂ 2).boundary X := by
    rw [(C.chart k).mem_boundary_iff _ hq]
    exact not_not_intro ((C.region_branched k hk).2.1 ((C.chart k).mem_region hq).1)
  have h := C.isStripMap.re_mem_Ioo hi
  rw [C.proj_point hx] at h
  have h1 : y.1 = (C.read k (equivRealProdCLM.symm x)).re := by
    rw [← hr]
    simp [holoMap]
  rw [← h1] at h
  rcases he with he | he <;> linarith [h.1, h.2]

end BranchedCharts

namespace BranchedSystem

variable {S S' : Linear.GluingSystem ι 1} (D : BranchedSystem X g S S') [DecidableEq ι]

/-- The projection onto the sections at the upper ends. -/
def endTopProj : Matrix D.Column D.Column ℂ :=
  Matrix.diagonal fun n => if ∃ j, n.1 = D.endTop j then 1 else 0

/-- The projection onto the sections at the lower ends. -/
def endBotProj : Matrix D.Column D.Column ℂ :=
  Matrix.diagonal fun n => if ∃ j, n.1 = D.endBot j then 1 else 0

/-- Over a point above the branch values at which charts `E` read the sheets by unit rows, the
projection is onto the sections of these charts. -/
theorem rowProj_end {y : ℝ × ℝ} (hy : y ∈ strip) {W : Set (ℝ × ℝ)}
    (M : D.toBranchedCharts.Sheets W) (hyW : y ∈ W) {E : Fin g → ι} (hE : Injective E)
    (hun : ∀ j, E j ∉ D.branched)
    (hrow : ∀ j n, y ∈ D.toBranchedCharts.dom (E j) ∧
      D.row (E j) y n = if n.1 = E j then 1 else 0)
    (hval : ∀ k ∈ D.branched, equivRealProdCLM.symm y ≠ D.value k)
    (hcov : ∀ q ∈ D.toBranchedCharts.fibre (equivRealProdCLM.symm y),
      ∃ j, q ∈ (D.chart (E j)).source) :
    rowProj (D.sheetMatrix M y) =
      Matrix.diagonal fun n : D.Column => if ∃ j, n.1 = E j then 1 else 0 := by
  have hreg : y ∉ D.toBranchedCharts.sing := fun h => by
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h
    exact hval k hk (by rw [← he, ContinuousLinearEquiv.symm_apply_apply])
  have hd : ∀ j, y ∈ D.toBranchedCharts.dom (E j) := fun j =>
    (hrow j ⟨E j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).1
  set P : Matrix (Fin g) D.Column ℂ := Matrix.of fun j n => if n.1 = E j then 1 else 0
  have hcol : ∀ j (n : D.Column), n.1 = E j ↔ n = ⟨E j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ :=
    fun j n => ⟨fun h => by
      obtain ⟨k, l⟩ := n
      obtain rfl : k = E j := h
      exact congrArg (Sigma.mk (E j)) (Fin.ext (D.toBranchedCharts.column_val_eq_zero
        (n := ⟨E j, l⟩) (hun j))), fun h => by rw [h]⟩
  have hPP : P * Pᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩
      (fun n _ hn => by simp [P, show ¬ n.1 = E i from fun h => hn ((hcol i n).1 h)]) (by simp)]
    by_cases hij : i = j
    · simp [P, hij, Matrix.one_apply]
    · simp [P, hij, hE.eq_iff]
  have hdet : (P * Pᴴ).det ≠ 0 := by simp [hPP]
  have hproj : rowProj P = Matrix.diagonal fun n : D.Column => if ∃ j, n.1 = E j then 1 else 0 := by
    ext m n
    rw [rowProj, rowSolve, hPP, inv_one, Matrix.mul_one, Matrix.mul_apply]
    by_cases hm : ∃ j, m.1 = E j
    · obtain ⟨i, hi⟩ := hm
      rw [Finset.sum_eq_single i (fun j _ hj => by
        simp [P, hi, show ¬ E i = E j from fun h => hj (hE h).symm]) (by simp)]
      by_cases hmn : m = n
      · subst hmn
        simp [P, hi]
      · have : ¬ n.1 = E i := fun h => hmn (((hcol i m).1 hi).trans ((hcol i n).1 h).symm)
        simp [P, hi, hmn, this]
    · push Not at hm
      simp [P, Matrix.diagonal_apply, hm]
  rw [← hproj]
  refine rowProj_eq_rowProj (D.det_sheetMatrix_ne_zero M ⟨hyW, hy⟩) hdet fun v => ?_
  rw [D.sheetMatrix_mulVec_eq_zero_iff M ⟨hyW, hy⟩ hreg]
  have hrowsum : ∀ j, ∑ n, D.row (E j) y n * v n = (P *ᵥ v) j := fun j =>
    Finset.sum_congr rfl fun n _ => by simp [P, (hrow j n).2]
  have hread : ∀ j, holoMap (D.toBranchedCharts.read (E j)) y = y := fun j => by
    rw [holoMap, BranchedCharts.read, if_neg (hun j), id, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun h => funext fun j => (hrowsum j).symm.trans (h _ y (hd j) (hread j)),
    fun h k x hx hxy => ?_⟩
  obtain ⟨j, hj⟩ := hcov _ ⟨D.toBranchedCharts.point_notMem hx, by
    rw [D.toBranchedCharts.proj_point hx, ← hxy, holoMap,
      ContinuousLinearEquiv.symm_apply_apply]⟩
  have hc : D.toBranchedCharts.coords (E j) (D.toBranchedCharts.point k x) = y := by
    rw [BranchedCharts.coords, D.proj_eq (E j) (hun j) hj, D.toBranchedCharts.proj_point hx, ← hxy]
    rfl
  simp only [D.row_eq_factor_mul hx hj, hc, mul_assoc, ← Finset.mul_sum, hrowsum, h, Pi.zero_apply,
    mul_zero]

/-- Above the height the projection is onto the sections at the upper ends. -/
theorem rowProj_endTop {y : ℝ × ℝ} (hy : y ∈ strip) (hH : D.height ≤ y.2) {W : Set (ℝ × ℝ)}
    (M : D.toBranchedCharts.Sheets W) (hyW : y ∈ W) :
    rowProj (D.sheetMatrix M y) = D.endTopProj :=
  D.rowProj_end hy M hyW D.end_injective.1 (fun j => (D.end_unbranched j).1)
    (fun _ n => D.row_endTop hy hH n) (fun k hk he => by
      have := D.value_lt k hk
      rw [← he, Complex.equivRealProdCLM_symm_apply] at this
      simp [abs_lt] at this
      linarith) fun q hq => (D.end_covers q hq.1).1 (by
        rw [hq.2]
        simpa [Complex.equivRealProdCLM_symm_apply] using hH)

/-- Below the opposite height it is onto those at the lower ends. -/
theorem rowProj_endBot {y : ℝ × ℝ} (hy : y ∈ strip) (hH : y.2 ≤ -D.height) {W : Set (ℝ × ℝ)}
    (M : D.toBranchedCharts.Sheets W) (hyW : y ∈ W) :
    rowProj (D.sheetMatrix M y) = D.endBotProj :=
  D.rowProj_end hy M hyW D.end_injective.2 (fun j => (D.end_unbranched j).2)
    (fun _ n => D.row_endBot hy hH n) (fun k hk he => by
      have := D.value_lt k hk
      rw [← he, Complex.equivRealProdCLM_symm_apply] at this
      simp [abs_lt] at this
      linarith) fun q hq => (D.end_covers q hq.1).2 (by
        rw [hq.2]
        simpa [Complex.equivRealProdCLM_symm_apply] using hH)

variable [CompactSpace X]

omit [DecidableEq ι] in
/-- Over a regular value there are `g` sheets and no branch points. -/
theorem exists_sheets_regular {y : ℝ × ℝ} (hy : y ∈ strip)
    (hys : y ∉ D.toBranchedCharts.sing) :
    ∃ W, y ∈ W ∧ ∃ M : D.toBranchedCharts.Sheets W, M.centres = ∅ ∧ M.count = g := by
  obtain ⟨W, hyW, M, hM⟩ := D.toBranchedCharts.exists_sheetsAt hy
  have hempty : M.centres = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => hys <|
    Finset.mem_image.2 ⟨k, M.centres_subset hk, by
      rw [hM k hk, ContinuousLinearEquiv.apply_symm_apply]⟩
  refine ⟨W, hyW, M, hempty, ?_⟩
  set P : Fin M.count → X := fun j =>
    D.toBranchedCharts.point (M.sheetChart j) (M.sheet j y)
  have hinj : Injective P := fun a b h => by
    by_contra hne
    have hb : P b ∈ M.nbhd (.inl b) := (M.sheet_mem b y ⟨hyW, hy⟩).2.2.1
    rw [← h] at hb
    exact Set.disjoint_left.1 (M.nbhd_disjoint fun h' => hne (Sum.inl_injective h'))
      (M.sheet_mem a y ⟨hyW, hy⟩).2.2.1 hb
  have hrange : range P = D.toBranchedCharts.fibre (equivRealProdCLM.symm y) := by
    refine subset_antisymm (range_subset_iff.2 fun j => ?_) fun q hq => ?_
    · obtain ⟨hd, hr, -, -⟩ := M.sheet_mem j y ⟨hyW, hy⟩
      exact ⟨D.toBranchedCharts.point_notMem hd, by
        rw [D.toBranchedCharts.proj_point hd]
        exact equivRealProdCLM.injective (hr.trans (equivRealProdCLM.apply_symm_apply y).symm)⟩
    · rcases M.cover y ⟨hyW, hy⟩ q hq with ⟨j, rfl⟩ | ⟨k, -⟩
      · exact mem_range_self j
      · exact absurd k.2 (Finset.eq_empty_iff_forall_notMem.1 hempty k)
  have h := D.ncard_fibre (equivRealProdCLM.symm y) (BranchedCharts.symm_mem_closedStrip hy)
    fun k hk he => hys <| Finset.mem_image.2
      ⟨k, hk, by rw [← he, ContinuousLinearEquiv.apply_symm_apply]⟩
  refine Eq.trans ?_ h
  rw [← Fintype.card_fin M.count, ← Nat.card_eq_fintype_card,
    ← Set.ncard_range_of_injective hinj, hrange]
  rfl

/-- **The projections of the push forward.** -/
theorem exists_pushProjection :
    ∃ Q : ℝ × ℝ → Matrix D.Column D.Column ℂ,
      (∀ m n, ContDiffOn ℝ ∞ (fun y => Q y m n) strip) ∧
      (∀ {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W), ∀ y ∈ W ∩ strip,
        Q y = rowProj (D.sheetMatrix M y)) ∧
      (∀ y ∈ strip, Q y * Q y = Q y ∧ (Q y)ᴴ = Q y ∧ (Q y).trace = g) ∧
      (∀ y ∈ strip, y.1 = 0 ∨ y.1 = 1 → ∀ m n, (Q y m n).im = 0) ∧
      (∀ y ∈ strip, D.height ≤ y.2 → Q y = D.endTopProj) ∧
      ∀ y ∈ strip, y.2 ≤ -D.height → Q y = D.endBotProj := by
  set sing : Set (ℝ × ℝ) := ↑D.toBranchedCharts.sing with hsing
  have hdense := D.toBranchedCharts.strip_subset_closure_regular
  have hdense' : strip ⊆ closure (strip ∩ (strip ∩ singᶜ)) := hdense.trans
    (closure_mono fun y hy => ⟨hy.1, hy⟩)
  let P : ℝ × ℝ → (D.Column → D.Column → ℂ) → Prop := fun y A =>
    ∀ W (M : D.toBranchedCharts.Sheets W), y ∈ W → A = rowProj (D.sheetMatrix M y)
  have heq : ∀ {W W' : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W)
      (M' : D.toBranchedCharts.Sheets W'), ∀ y ∈ W ∩ W' ∩ strip, y ∉ sing →
      rowProj (D.sheetMatrix M y) = rowProj (D.sheetMatrix M' y) := fun M M' y hy hys =>
    rowProj_eq_rowProj (D.det_sheetMatrix_ne_zero M ⟨hy.1.1, hy.2⟩)
      (D.det_sheetMatrix_ne_zero M' ⟨hy.1.2, hy.2⟩) fun v =>
      (D.sheetMatrix_mulVec_eq_zero_iff M ⟨hy.1.1, hy.2⟩ hys v).trans
        (D.sheetMatrix_mulVec_eq_zero_iff M' ⟨hy.1.2, hy.2⟩ hys v).symm
  have hcont : ∀ {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W),
      ContDiffOn ℝ ∞ (fun y m n => rowProj (D.sheetMatrix M y) m n)
        (W ∩ strip) := fun M => contDiffOn_pi.2 fun m => contDiffOn_pi.2 fun n =>
    contDiffOn_rowProj (D.smooth_sheetMatrix M) (fun y hy => D.det_sheetMatrix_ne_zero M hy) m n
  obtain ⟨Q, hQ, hQP⟩ := DenseGlue.exists_contDiffOn (F := D.Column → D.Column → ℂ) (n := ∞)
    (S := strip) (D := strip ∩ singᶜ) hdense' P (fun y hy a b ha hb => by
      obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy.1
      exact (ha W M hyW).trans (hb W M hyW).symm) fun y hy => by
      obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
      exact ⟨W, M.isOpen, hyW, _, hcont M, fun z hz W' M' hzW' =>
        heq M M' z ⟨⟨hz.1, hzW'⟩, hz.2.1⟩ hz.2.2.2⟩
  -- the glued map is the projection of every matrix of sheets
  have hkey : ∀ {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W), ∀ y ∈ W ∩ strip,
      Q y = rowProj (D.sheetMatrix M y) := fun {W} M y hy => by
    have hcl : y ∈ closure (W ∩ (strip ∩ singᶜ)) :=
      M.isOpen.inter_closure ⟨hy.1, hdense hy.2⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    set V : Set (ℝ × ℝ) := W ∩ (strip ∩ singᶜ)
    have h1 : Tendsto Q (𝓝[V] y) (𝓝 (Q y)) :=
      (hQ.continuousOn y hy.2).mono_left (nhdsWithin_mono y fun z hz => hz.2.1)
    have h2 : Tendsto (fun z m n => rowProj (D.sheetMatrix M z) m n) (𝓝[V] y)
        (𝓝 fun m n => rowProj (D.sheetMatrix M y) m n) :=
      ((hcont M).continuousOn y hy).mono_left (nhdsWithin_mono y fun z hz => ⟨hz.1, hz.2.1⟩)
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2
      (eventually_nhdsWithin_of_forall fun z hz => hQP z ⟨hz.2.1, hz.2⟩ W M hz.1)
  refine ⟨Q, fun m n => contDiffOn_pi.1 (contDiffOn_pi.1 hQ m) n, fun M y hy => hkey M y hy,
    fun y hy => ?_, fun y hy he m n => ?_, fun y hy hH => ?_, fun y hy hH => ?_⟩
  · obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
    have hd := D.det_sheetMatrix_ne_zero M ⟨hyW, hy⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hkey M y ⟨hyW, hy⟩]
      exact rowProj_mul_self hd
    · rw [hkey M y ⟨hyW, hy⟩]
      exact conjTranspose_rowProj _
    · -- near a regular value there are `g` rows, and the number of rows is locally constant
      obtain ⟨z, hz⟩ : (W ∩ (strip ∩ singᶜ)).Nonempty :=
        closure_nonempty_iff.1 ⟨y, M.isOpen.inter_closure ⟨hyW, hdense hy⟩⟩
      obtain ⟨W', hzW', M', hc, hn⟩ := D.exists_sheets_regular hz.2.1 hz.2.2
      have h1 := trace_rowProj (D.det_sheetMatrix_ne_zero M ⟨hz.1, hz.2.1⟩)
      rw [← hkey M z ⟨hz.1, hz.2.1⟩, hkey M' z ⟨hzW', hz.2.1⟩,
        trace_rowProj (D.det_sheetMatrix_ne_zero M' ⟨hzW', hz.2.1⟩)] at h1
      rw [hkey M y ⟨hyW, hy⟩, trace_rowProj hd, ← h1]
      have : IsEmpty (Σ k : M'.centres, Fin (D.toBranchedCharts.mult k)) :=
        ⟨fun kl => Finset.eq_empty_iff_forall_notMem.1 hc kl.1 kl.1.2⟩
      simp [hn]
  · -- over an edge there are no branch points and the rows are real
    obtain ⟨W, hyW, M, hM⟩ := D.toBranchedCharts.exists_sheetsAt hy
    have hreal : (D.sheetMatrix M y).map conj = D.sheetMatrix M y := by
      ext a n
      rcases a with j | kl
      · obtain ⟨hd, hr, -, -⟩ := M.sheet_mem j y ⟨hyW, hy⟩
        have hb := D.toBranchedCharts.notMem_branched_of_read hd hr he
        have hx : (M.sheet j y).1 = y.1 := by
          simpa [holoMap, BranchedCharts.read, hb] using congrArg Prod.fst hr
        simp [sheetMatrix, Complex.conj_eq_iff_im.2 (D.row_im hd (hx.symm ▸ he) n)]
      · exfalso
        have h := D.value_mem kl.1 (M.centres_subset kl.1.2)
        rw [hM kl.1 kl.1.2] at h
        rcases he with he | he <;>
          simp [openStrip, Complex.equivRealProdCLM_symm_apply, he] at h
    rw [hkey M y ⟨hyW, hy⟩, ← Complex.conj_eq_iff_im]
    have h := congrFun (congrFun (map_conj_rowProj (D.det_sheetMatrix_ne_zero M ⟨hyW, hy⟩)) m) n
    rwa [hreal] at h
  · obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
    exact (hkey M y ⟨hyW, hy⟩).trans (D.rowProj_endTop hy hH M hyW)
  · obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
    exact (hkey M y ⟨hyW, hy⟩).trans (D.rowProj_endBot hy hH M hyW)

end BranchedSystem

end BorderedFloer.Strips.Index
