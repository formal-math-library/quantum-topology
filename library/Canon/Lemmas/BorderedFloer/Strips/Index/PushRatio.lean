/-
The determinant of a frame of the push forward against a field of the line.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.BorderedFloer.Strips.Index.PushValue

/-!
# The ratio of a frame and a field

A field of the line of a branched system, without zeros off finitely many inner points, divides
the values of the vectors of a frame of the push forward.  Over a point of the
strip the square of the determinant of these quotients on the fibre depends on no chart and no
order.  Off the branch values and the values of the zeros it is continuous and has no zero, and
over the edges it is positive after the turns by the phases of the field.

## Main definitions and results

* `BorderedFloer.Strips.Index.LineField`: the fields.
* `BorderedFloer.Strips.Index.LineField.edgeSquare`: the product of the phases on a fibre.
* `BorderedFloer.Strips.Index.PushFrame.fibreDet`: the square of the determinant.
* `BorderedFloer.Strips.Index.PushFrame.fibreDet_eq`: in any charts and any order.
* `BorderedFloer.Strips.Index.PushFrame.fibreDet_regular`: its behaviour at regular values.
-/

open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : Linear.GluingSystem ι 1}

/-- A field of the line of a branched system in the complex coordinates of the charts, with
finitely many zeros inside, each with an order, and with a change of the argument across the strip
at each end. -/
structure LineField (D : BranchedSystem X g S S') where
  /-- The field in the charts. -/
  value : ι → ℂ → ℂ
  /-- It is continuous. -/
  continuousOn : ∀ k, ContinuousOn (value k) (D.chart k).target
  /-- It changes by the factors. -/
  value_eq : ∀ k i, ∀ q ∈ (D.chart k).source, q ∈ (D.chart i).source →
    value k ((D.chart k).toFun q) = D.factor k i q * value i ((D.chart i).toFun q)
  /-- The zeros. -/
  zeros : Finset X
  /-- They lie inside. -/
  zero_mem : ∀ q ∈ zeros, q ∉ D.bot ∪ D.top ∧ (D.proj q).re ∈ Ioo (0 : ℝ) 1
  /-- There are no others. -/
  ne_zero : ∀ k, ∀ q ∈ (D.chart k).source, q ∉ zeros → value k ((D.chart k).toFun q) ≠ 0
  /-- The orders of the zeros. -/
  order : X → ℤ
  /-- They are the orders in every chart. -/
  hasOrder : ∀ q ∈ zeros, ∀ k, q ∈ (D.chart k).source →
    Adjunction.HasOrder (value k) ((D.chart k).toFun q) (order q)
  /-- The changes of the argument across the upper ends. -/
  angleTop : Fin g → ℝ
  /-- Those across the lower ends. -/
  angleBot : Fin g → ℝ
  /-- A height beyond which they are taken. -/
  time : ℝ
  /-- The upper ends. -/
  change_top : ∀ j, ∀ t : ℝ, time ≤ t → ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, value (D.endTop j) (equivRealProdCLM.symm (s, t)) = Complex.exp (L s)) ∧
    (L 1).im - (L 0).im = angleTop j
  /-- The lower ends. -/
  change_bot : ∀ j, ∀ t : ℝ, t ≤ -time → ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, value (D.endBot j) (equivRealProdCLM.symm (s, t)) = Complex.exp (L s)) ∧
    (L 1).im - (L 0).im = angleBot j

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- A point of a chart over the open strip has its coordinate inside the target. -/
theorem target_mem_nhds {k : ι} {q : X} (hq : q ∈ (C.chart k).source)
    (hre : (C.proj q).re ∈ Ioo (0 : ℝ) 1) :
    (C.chart k).target ∈ 𝓝 ((C.chart k).toFun q) := by
  have hnb : q ∉ (𝓡∂ 2).boundary X := fun h => by
    rcases C.isStripMap.boundary q h (Set.disjoint_left.1 (C.disjoint_punctures k) hq) with h | h
    · exact hre.1.ne' h
    · exact hre.2.ne h
  have h : (C.chart k).toFun q ∈ openStrip := by
    by_contra h'
    exact hnb ((C.chart k).mem_boundary_iff q hq |>.2 fun h'' => h' h'')
  exact mem_of_superset ((C.chart k).isOpen_inner.1.mem_nhds ⟨((C.chart k).mem_region hq).1, h⟩)
    (C.chart k).isOpen_inner.2

variable {W : Set (ℝ × ℝ)} (M : C.Sheets W)

/-- Different sheets have different points. -/
theorem sheet_point_injective {y : ℝ × ℝ} (hy : y ∈ W ∩ strip) :
    Injective fun j => C.point (M.sheetChart j) (M.sheet j y) := fun a b h => by
  by_contra hne
  have hb : C.point (M.sheetChart b) (M.sheet b y) ∈ M.nbhd (.inl b) :=
    (M.sheet_mem b y hy).2.2.1
  rw [← show C.point (M.sheetChart a) (M.sheet a y) = C.point (M.sheetChart b) (M.sheet b y) from h]
    at hb
  exact Set.disjoint_left.1 (M.nbhd_disjoint fun h' => hne (Sum.inl_injective h'))
    (M.sheet_mem a y hy).2.2.1 hb

/-- The points of the sheets lie in the fibre. -/
theorem sheet_point_mem_fibre {y : ℝ × ℝ} (hy : y ∈ W ∩ strip) (j : Fin M.count) :
    C.point (M.sheetChart j) (M.sheet j y) ∈ C.fibre (equivRealProdCLM.symm y) := by
  obtain ⟨hd, hr, -, -⟩ := M.sheet_mem j y hy
  refine ⟨C.point_notMem hd, ?_⟩
  rw [C.proj_point hd]
  exact equivRealProdCLM.injective (hr.trans (equivRealProdCLM.apply_symm_apply y).symm)

/-- Without branch points the sheets make up the fibre. -/
theorem range_sheet_point (hM : M.centres = ∅) {y : ℝ × ℝ} (hy : y ∈ W ∩ strip) :
    range (fun j => C.point (M.sheetChart j) (M.sheet j y)) =
      C.fibre (equivRealProdCLM.symm y) := by
  refine subset_antisymm (range_subset_iff.2 (C.sheet_point_mem_fibre M hy)) fun q hq => ?_
  rcases M.cover y hy q hq with ⟨j, rfl⟩ | ⟨k, -⟩
  · exact mem_range_self j
  · exact absurd k.2 (Finset.eq_empty_iff_forall_notMem.1 hM k)

end BranchedCharts

namespace LineField

variable {D : BranchedSystem X g S S'} (v : LineField D)

open Classical in
/-- The square of the phase of the field at a point. -/
def phase (q : X) : ℂ :=
  if h : ∃ k, q ∈ (D.chart k).source then
    v.value h.choose ((D.chart h.choose).toFun q) /
      conj (v.value h.choose ((D.chart h.choose).toFun q))
  else 1

/-- Over the edges the phase does not depend on the chart. -/
theorem phase_eq {k : ι} {q : X} (hq : q ∈ (D.chart k).source)
    (he : (D.proj q).re = 0 ∨ (D.proj q).re = 1) :
    v.phase q = v.value k ((D.chart k).toFun q) / conj (v.value k ((D.chart k).toFun q)) := by
  have h : ∃ k, q ∈ (D.chart k).source := ⟨k, hq⟩
  rw [phase, dif_pos h, v.value_eq h.choose k q h.choose_spec hq, map_mul,
    Complex.conj_eq_iff_im.2 (D.factor_im h.choose_spec hq he),
    mul_div_mul_left _ _ (D.factor_ne_zero h.choose_spec hq)]

/-- The product of the squares of the phases over a point. -/
def edgeSquare (w : ℂ) : ℂ :=
  ∏ᶠ q ∈ D.toBranchedCharts.fibre w, v.phase q

end LineField

variable [DecidableEq ι] {D : BranchedSystem X g S S'}

namespace PushFrame

variable (F : PushFrame D) (v : LineField D)

/-- The entries of the row of values are the values of the basis vectors. -/
theorem valueRow_eq_value (k : ι) (x : ℝ × ℝ) (j : Fin g) :
    F.valueRow k x j = F.value k x (Pi.single j 1) := by
  simp [value, Pi.single_apply]

/-- The value of a vector is the row of values applied to it. -/
theorem value_eq_sum (k : ι) (x : ℝ × ℝ) (c : Fin g → ℂ) :
    F.value k x c = ∑ j, F.valueRow k x j * c j := by
  simp [value]

/-- The rows of values are continuous. -/
theorem continuousOn_valueRow (k : ι) (j : Fin g) :
    ContinuousOn (fun x => F.valueRow k x j) (D.toBranchedCharts.dom k) := by
  simp only [F.valueRow_eq_value]
  exact (F.smooth_value k).continuousOn.clm_apply continuousOn_const

open Classical in
/-- The quotients of the values of the basis vectors and the field at a point. -/
def ratio (q : X) (j : Fin g) : ℂ :=
  if h : ∃ k, q ∈ (D.chart k).source then
    F.valueRow h.choose (D.toBranchedCharts.coords h.choose q) j /
      v.value h.choose ((D.chart h.choose).toFun q)
  else 0

/-- The quotients do not depend on the chart. -/
theorem ratio_eq {k : ι} {q : X} (hq : q ∈ (D.chart k).source) (j : Fin g) :
    F.ratio v q j =
      F.valueRow k (D.toBranchedCharts.coords k q) j / v.value k ((D.chart k).toFun q) := by
  have h : ∃ k, q ∈ (D.chart k).source := ⟨k, hq⟩
  rw [ratio, dif_pos h]
  set i := h.choose
  have hi : q ∈ (D.chart i).source := h.choose_spec
  have hx := D.toBranchedCharts.coords_mem_dom hi
  have hp := D.toBranchedCharts.point_coords hi
  rw [v.value_eq i k q hi hq, F.valueRow_eq_value, F.valueRow_eq_value,
    F.value_eq_factor_mul hx (i := k) (hp.symm ▸ hq), hp,
    mul_div_mul_left _ _ (D.factor_ne_zero hi hq)]

open Classical in
/-- **The square of the determinant of the quotients on the fibre.** -/
def fibreDet (w : ℂ) : ℂ :=
  if h : ∃ p : Fin g → X, Injective p ∧ range p = D.toBranchedCharts.fibre w then
    (Matrix.of fun i => F.ratio v (h.choose i)).det ^ 2
  else 0

/-- **In any charts and any order** it is the square of the determinant of the values over the
square of the product of the field. -/
theorem fibreDet_eq {w : ℂ} {A : Type*} [Fintype A] (e : Fin g ≃ A) (ch : A → ι) (x : A → ℝ × ℝ)
    (hx : ∀ a, x a ∈ D.toBranchedCharts.dom (ch a))
    (hinj : Injective fun a => D.toBranchedCharts.point (ch a) (x a))
    (hran : range (fun a => D.toBranchedCharts.point (ch a) (x a)) =
      D.toBranchedCharts.fibre w) :
    F.fibreDet v w = (Matrix.of fun i => F.valueRow (ch (e i)) (x (e i))).det ^ 2 /
      (∏ a, v.value (ch a) (equivRealProdCLM.symm (x a))) ^ 2 := by
  classical
  set P : Fin g → X := fun i => D.toBranchedCharts.point (ch (e i)) (x (e i))
  have hP : Injective P ∧ range P = D.toBranchedCharts.fibre w :=
    ⟨hinj.comp e.injective, (e.surjective.range_comp _).trans hran⟩
  have h : ∃ p : Fin g → X, Injective p ∧ range p = D.toBranchedCharts.fibre w := ⟨P, hP⟩
  obtain ⟨hpi, hpr⟩ := h.choose_spec
  have hσ : ∀ i, ∃ i', h.choose i' = P i := fun i =>
    hpr.symm.subset (hP.2.subset (mem_range_self i))
  choose σ hσ using hσ
  have hσi : Injective σ := fun a b hab => hP.1 (by rw [← hσ a, ← hσ b, hab])
  set τ : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
  have hfac : ∀ i j, F.ratio v (P i) j = (v.value (ch (e i)) (equivRealProdCLM.symm (x (e i))))⁻¹ *
      F.valueRow (ch (e i)) (x (e i)) j := fun i j => by
    rw [F.ratio_eq v (D.toBranchedCharts.point_mem_source (hx (e i))),
      D.toBranchedCharts.coords_point (hx (e i)), div_eq_inv_mul]
    congr 3
    exact (D.chart _).right_inv' (hx (e i))
  have hperm : (Matrix.of fun i => F.ratio v (P i)) =
      (Matrix.of fun i => F.ratio v (h.choose i)).submatrix τ id := by
    ext i j
    simp [τ, hσ]
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : ℂ) ^ 2 = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [fibreDet, dif_pos h, ← one_mul ((Matrix.det _) ^ 2), ← hsq (Equiv.Perm.sign τ), ← mul_pow,
    ← Matrix.det_permute, ← hperm, show (Matrix.of fun i => F.ratio v (P i)) =
      Matrix.of fun i j => (v.value (ch (e i)) (equivRealProdCLM.symm (x (e i))))⁻¹ *
        (Matrix.of fun i => F.valueRow (ch (e i)) (x (e i))) i j from by
      ext i j
      exact hfac i j,
    Matrix.det_mul_column, Finset.prod_inv_distrib,
    e.prod_comp fun a => v.value (ch a) (equivRealProdCLM.symm (x a)), mul_pow, inv_pow,
    inv_mul_eq_div]

variable [CompactSpace X]

/-- The values of the basis vectors on a fibre over a regular value are independent. -/
theorem det_valueRow_ne_zero {y : ℝ × ℝ} (hys : y ∉ D.toBranchedCharts.sing) {W : Set (ℝ × ℝ)}
    (M : D.toBranchedCharts.Sheets W) (hy : y ∈ W ∩ strip) (hM : M.centres = ∅)
    (e : Fin g ≃ Fin M.count) :
    (Matrix.of fun i => F.valueRow (M.sheetChart (e i)) (M.sheet (e i) y)).det ≠ 0 := fun h0 => by
  obtain ⟨c, hc, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hc (F.eq_zero_of_value hy.2 hys fun k x hx he => ?_)
  obtain ⟨j, hj⟩ : ∃ j, D.toBranchedCharts.point k x =
      D.toBranchedCharts.point (M.sheetChart j) (M.sheet j y) :=
    (D.toBranchedCharts.range_sheet_point M hM hy).symm.subset
      (he ▸ D.toBranchedCharts.point_mem_fibre hx) |>.imp fun _ h => h.symm
  have hd := (M.sheet_mem j y hy).1
  rw [F.value_eq_factor_mul hx (hj ▸ D.toBranchedCharts.point_mem_source hd), hj,
    D.toBranchedCharts.coords_point hd, F.value_eq_sum]
  refine mul_eq_zero_of_right _ ?_
  simpa [Matrix.mulVec, dotProduct] using congrFun hzero (e.symm j)

/-- **At a regular value** the square is continuous and not zero, and over the edges it is
positive after the turn by the phases. -/
theorem fibreDet_regular {w : ℂ} (hw : w ∈ closedStrip) (hbr : ∀ k ∈ D.branched, w ≠ D.value k)
    (hz : ∀ q ∈ v.zeros, w ≠ D.proj q) :
    ContinuousWithinAt (F.fibreDet v) closedStrip w ∧ F.fibreDet v w ≠ 0 ∧
      (w.re = 0 ∨ w.re = 1 → (F.fibreDet v w * v.edgeSquare w).im = 0 ∧
        0 < (F.fibreDet v w * v.edgeSquare w).re) := by
  classical
  set C := D.toBranchedCharts
  set y := equivRealProdCLM w with hy
  have hwy : equivRealProdCLM.symm y = w := equivRealProdCLM.symm_apply_apply w
  have hys : y ∈ strip := ⟨by simpa [hy, closedStrip] using hw, trivial⟩
  have hsing : ∀ w' : ℂ, (∀ k ∈ D.branched, w' ≠ D.value k) → equivRealProdCLM w' ∉ C.sing :=
    fun w' h h' => by
      obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h'
      exact h k hk (equivRealProdCLM.injective he).symm
  obtain ⟨W, hyW, M, hM, hcount⟩ := D.exists_sheets_regular hys (hsing w hbr)
  let e : Fin g ≃ Fin M.count := finCongr hcount.symm
  set ch := M.sheetChart
  set V : ℂ → Matrix (Fin g) (Fin g) ℂ := fun w' =>
    Matrix.of fun i => F.valueRow (ch (e i)) (M.sheet (e i) (equivRealProdCLM w')) with hV
  set P : ℂ → ℂ := fun w' =>
    ∏ a, v.value (ch a) (equivRealProdCLM.symm (M.sheet a (equivRealProdCLM w'))) with hP
  set O : Set ℂ := equivRealProdCLM ⁻¹' W ∩ closedStrip
  have hO : ∀ w' ∈ O, equivRealProdCLM w' ∈ W ∩ strip := fun w' h =>
    ⟨h.1, by simpa [closedStrip] using h.2, trivial⟩
  have hform : ∀ w' ∈ O, F.fibreDet v w' = (V w').det ^ 2 / P w' ^ 2 := fun w' h => by
    refine F.fibreDet_eq v e ch (fun a => M.sheet a (equivRealProdCLM w')) (fun a =>
      (M.sheet_mem a _ (hO w' h)).1)
      (C.sheet_point_injective M (hO w' h)) ?_
    rw [C.range_sheet_point M hM (hO w' h), equivRealProdCLM.symm_apply_apply]
  have hwO : w ∈ O := ⟨hyW, hw⟩
  have hsrc : ∀ a, C.point (ch a) (M.sheet a y) ∈ (D.chart (ch a)).source ∧
      (D.chart (ch a)).toFun (C.point (ch a) (M.sheet a y)) = equivRealProdCLM.symm (M.sheet a y) ∧
      D.proj (C.point (ch a) (M.sheet a y)) = w := fun a => by
    have hd := (M.sheet_mem a y ⟨hyW, hys⟩).1
    exact ⟨C.point_mem_source hd, (D.chart _).right_inv' hd,
      (C.sheet_point_mem_fibre M ⟨hyW, hys⟩ a).2.trans hwy⟩
  have hP0 : P w ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => by
    obtain ⟨h1, h2, h3⟩ := hsrc a
    have h := v.ne_zero _ _ h1 fun hm => hz _ hm h3.symm
    rwa [h2] at h
  have hV0 : (V w).det ≠ 0 := F.det_valueRow_ne_zero (hsing w hbr) M ⟨hyW, hys⟩ hM e
  refine ⟨?_, ?_, fun he => ?_⟩
  · have hsheet : ∀ a, ContinuousOn (fun w' => M.sheet a (equivRealProdCLM w')) O := fun a =>
      (M.smooth a).continuousOn.comp equivRealProdCLM.continuous.continuousOn hO
    have hVc : ContinuousOn (fun w' => (V w').det) O :=
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2
        fun j => (F.continuousOn_valueRow (ch (e i)) j).comp (hsheet (e i)) fun w' h =>
          (M.sheet_mem (e i) _ (hO w' h)).1))
    have hPc : ContinuousOn P O := continuousOn_finsetProd _ fun a _ =>
      (v.continuousOn (ch a)).comp (equivRealProdCLM.symm.continuous.comp_continuousOn (hsheet a))
        fun w' h => (M.sheet_mem a _ (hO w' h)).1
    refine ((((hVc.pow 2) w hwO).div ((hPc.pow 2) w hwO) (pow_ne_zero 2 hP0)).congr
      (fun w' h => hform w' h) (hform w hwO)).mono_of_mem_nhdsWithin ?_
    exact inter_mem (mem_nhdsWithin_of_mem_nhds
      ((M.isOpen.preimage equivRealProdCLM.continuous).mem_nhds hyW)) self_mem_nhdsWithin
  · rw [hform w hwO]
    exact div_ne_zero (pow_ne_zero 2 hV0) (pow_ne_zero 2 hP0)
  · have he' : y.1 = 0 ∨ y.1 = 1 := by simpa [hy] using he
    have hVre : ∀ i j, ((V w i j).re : ℂ) = V w i j := fun i j => by
      refine Complex.ext rfl ?_
      simp only [hV, Matrix.of_apply, Complex.ofReal_im, F.valueRow_eq_value]
      refine (F.value_im (M.sheet_mem (e i) y ⟨hyW, hys⟩).1 ?_ fun l => ?_).symm
      · obtain ⟨hd, hr, -, -⟩ := M.sheet_mem (e i) y ⟨hyW, hys⟩
        have hb : M.sheetChart (e i) ∉ D.branched := C.notMem_branched_of_read hd hr he'
        have hx : (M.sheet (e i) y).1 = y.1 := by
          simpa [holoMap, BranchedCharts.read, hb] using congrArg Prod.fst hr
        rwa [hx]
      · by_cases hl : l = j <;> simp [hl]
    have hdet : (V w).det = (((V w).map Complex.re).det : ℂ) := by
      rw [show (((V w).map Complex.re).det : ℂ) =
        Complex.ofRealHom ((V w).map Complex.re).det from rfl, RingHom.map_det]
      congr 1
      ext i j
      exact (hVre i j).symm
    have hsq : v.edgeSquare w = P w / conj (P w) := by
      rw [LineField.edgeSquare, show C.fibre w = range (fun a => C.point (ch a) (M.sheet a y)) by
          rw [C.range_sheet_point M hM ⟨hyW, hys⟩, hwy],
        finprod_mem_range (C.sheet_point_injective M ⟨hyW, hys⟩), finprod_eq_prod_of_fintype,
        show P w = ∏ a, v.value (ch a) (equivRealProdCLM.symm (M.sheet a y)) from rfl, map_prod,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      obtain ⟨h1, h2, h3⟩ := hsrc a
      rw [v.phase_eq h1 (by rw [h3]; exact he), h2]
    have hn : (Complex.normSq (P w) : ℂ) = P w * conj (P w) := (Complex.mul_conj _).symm
    have hc0 : conj (P w) ≠ 0 := (map_ne_zero _).2 hP0
    rw [show F.fibreDet v w * v.edgeSquare w =
        ((((V w).map Complex.re).det ^ 2 / Complex.normSq (P w) : ℝ) : ℂ) by
      rw [hform w hwO, hdet, hsq, Complex.ofReal_div, Complex.ofReal_pow, hn]
      field_simp]
    rw [hdet, Complex.ofReal_ne_zero] at hV0
    have := Complex.normSq_pos.2 hP0
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

end PushFrame

end BorderedFloer.Strips.Index
