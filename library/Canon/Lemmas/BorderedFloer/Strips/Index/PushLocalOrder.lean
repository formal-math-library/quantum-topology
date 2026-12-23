/-
The order of the ratio of a frame and a field over a point of the open strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushRatio

/-!
# The order over a point inside

Over `w₀ + η ^ d`, with `d` a multiple of the orders of the branch points over `w₀`, the fibre of a
branched system is given by the sheets and by the roots, which are multiples of powers of `η`.  The
values of the solutions through the matrix of sheets form there the identity and Vandermonde blocks,
so the square of the determinant of the quotients has over `w₀` the order one less than the orders
of the branch points, added up, minus twice the orders of the zeros of the field.

## Main results

* `BorderedFloer.Strips.Index.PushFrame.hasOrder_fibreDet`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis HeegaardFloer StripCover RowProjection
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Adjunction

/-- The inverse has the opposite order. -/
theorem hasOrder_inv {G : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder G a m) :
    HasOrder (fun z => (G z)⁻¹) a (-m) := by
  obtain ⟨R, L, hL, he⟩ := h
  refine ⟨R, fun w => -L w, hL.neg, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := he w hw
  exact ⟨by simp only [h1, Complex.exp_neg], by simp only [h2]; push_cast; ring⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : Linear.GluingSystem ι 1}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- The roots near branch points, parametrised by a common root of the distance to the value. -/
theorem exists_root_family {K : Finset ι} (hK : K ⊆ C.branched) :
    ∃ (d : ℕ) (co : K → ℕ) (b : ∀ k : K, Fin (C.mult k) → ℂ),
      0 < d ∧ (∀ k : K, C.mult k * co k = d) ∧ (∀ k : K, Injective (b k)) ∧
      (∀ (k : K) i, b k i ≠ 0) ∧
      ∀ (k : K) (η z : ℂ),
        C.read k z = C.value k + η ^ d ↔ ∃ i, z = C.center k + b k i * η ^ co k := by
  classical
  set d := ∏ k : K, C.mult k
  refine ⟨d, fun k => ∏ l ∈ Finset.univ.erase k, C.mult l, fun k i =>
    Complex.exp (2 * Real.pi * Complex.I / C.mult k) ^ (i : ℕ) *
      ((C.scale k)⁻¹ ^ ((C.mult k : ℂ)⁻¹)),
    Finset.prod_pos fun k _ => C.mult_pos k,
    fun k => Finset.mul_prod_erase _ (fun l : K => C.mult l) (Finset.mem_univ k),
    fun k => ?_, fun k i => ?_, fun k η z => ?_⟩
  all_goals
    have hm := C.mult_pos k
    obtain ⟨-, hc⟩ := C.nondegenerate k (hK k.2)
    have hζ := Complex.isPrimitiveRoot_exp (C.mult k) hm.ne'
    have hs : ((C.scale k)⁻¹ ^ ((C.mult k : ℂ)⁻¹)) ^ C.mult k = (C.scale k)⁻¹ :=
      Complex.cpow_nat_inv_pow _ hm.ne'
    have hs0 : (C.scale k)⁻¹ ^ ((C.mult k : ℂ)⁻¹) ≠ 0 := fun h => by
      rw [h, zero_pow hm.ne'] at hs
      exact inv_ne_zero hc hs.symm
  · exact fun i i' h => Fin.ext (hζ.pow_inj i.2 i'.2 (mul_right_cancel₀ hs0 h))
  · exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hs0
  have hd : C.mult k * ∏ l ∈ Finset.univ.erase k, C.mult l = d :=
    Finset.mul_prod_erase _ (fun l : K => C.mult l) (Finset.mem_univ k)
  set co := ∏ l ∈ Finset.univ.erase k, C.mult l
  set t := (C.scale k)⁻¹ ^ ((C.mult k : ℂ)⁻¹) * η ^ co with ht
  have htp : t ^ C.mult k = (C.scale k)⁻¹ * η ^ d := by
    rw [ht, mul_pow, hs, ← pow_mul, mul_comm co, hd]
  have hread : C.read k z = C.value k + η ^ d ↔ (z - C.center k) ^ C.mult k = t ^ C.mult k := by
    rw [read, if_pos (hK k.2), powerMap, add_right_inj, htp, C.mult_branched (hK k.2),
      eq_inv_mul_iff_mul_eq₀ hc]
  rw [hread]
  constructor
  · intro h
    rcases eq_or_ne t 0 with h0 | h0
    · refine ⟨⟨0, hm⟩, ?_⟩
      rw [h0, zero_pow hm.ne', pow_eq_zero_iff hm.ne', sub_eq_zero] at h
      rw [mul_assoc, ← h, pow_zero, one_mul, ← ht, h0, add_zero]
    · have hr : ((z - C.center k) / t) ^ C.mult k = 1 := by
        rw [div_pow, h, div_self (pow_ne_zero _ h0)]
      have : NeZero (C.mult k) := ⟨hm.ne'⟩
      obtain ⟨i, hi, hie⟩ := hζ.eq_pow_of_pow_eq_one hr
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [mul_assoc, ← ht, hie, div_mul_cancel₀ _ h0, add_sub_cancel]
  · rintro ⟨i, rfl⟩
    rw [add_sub_cancel_left, mul_assoc, ← ht, mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul,
      hζ.pow_eq_one, one_pow, one_mul]

/-- The branch points over a value are among the centres of the sheets near it. -/
theorem mem_centres_of_value {W : Set (ℝ × ℝ)} (M : C.Sheets W) {y : ℝ × ℝ} (hy : y ∈ W ∩ strip)
    {k : ι} (hk : k ∈ C.branched) (hv : C.value k = equivRealProdCLM.symm y) : k ∈ M.centres := by
  obtain ⟨hs, hp, ht⟩ := C.proj_center hk
  have hfib : (C.chart k).invFun (C.center k) ∈ C.fibre (equivRealProdCLM.symm y) :=
    ⟨Set.disjoint_left.1 (C.disjoint_punctures k) hs, hp.trans hv⟩
  rcases M.cover y hy _ hfib with ⟨j, hj⟩ | ⟨k', hk'⟩
  · obtain ⟨hd, -, -, hne⟩ := M.sheet_mem j y hy
    have hsrc : (C.chart k).invFun (C.center k) ∈ (C.chart (M.sheetChart j)).source :=
      hj ▸ C.point_mem_source hd
    have hjk : M.sheetChart j = k := by_contra fun h => C.center_notMem hk h hsrc
    refine absurd ?_ (hne (hjk ▸ hk))
    have h1 := congrArg (C.chart (M.sheetChart j)).toFun hj
    rw [point, (C.chart _).right_inv' hd] at h1
    rw [← h1, hjk, (C.chart k).right_inv' ht]
  · by_cases h : k = k'
    · exact h ▸ k'.2
    · exact absurd hs ((M.core k' _ hk').2.2 k h)

end BranchedCharts

variable [DecidableEq ι] {D : BranchedSystem X g S S'}

namespace PushFrame

variable (F : PushFrame D) {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W)

/-- The rows of a matrix of sheets. -/
abbrev Row : Type _ :=
  Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k))

/-- The vectors of prescribed values as the columns of a matrix. -/
def solveMatrix (y : ℝ × ℝ) : Matrix (Fin g) (Row M) ℂ :=
  colSolve (F.frame y) * rowSolve (D.sheetMatrix M y)

/-- It inverts the matrix of sheets in the frame. -/
theorem sheetMatrix_mul_solveMatrix {y : ℝ × ℝ} (hy : y ∈ W ∩ strip) :
    D.sheetMatrix M y * F.frame y * F.solveMatrix M y = 1 := by
  classical
  refine Matrix.ext_of_mulVec_single fun a => ?_
  have h := F.sheetMatrix_frame_solve M hy (Pi.single a 1)
  rw [solve] at h
  simp only [Matrix.one_mulVec, solveMatrix, ← Matrix.mulVec_mulVec]
  exact h

/-- The charts of the sheets and the roots. -/
def fibreChart : (Row M) → ι :=
  Sum.elim M.sheetChart fun ki => (ki.1 : ι)

/-- The coordinates of the sheets and of roots `z`. -/
def fibreCoord (z : ∀ k : M.centres, Fin (D.toBranchedCharts.mult k) → ℂ) (y : ℝ × ℝ) :
    (Row M) → ℝ × ℝ :=
  Sum.elim (fun j => M.sheet j y) fun ki => equivRealProdCLM (z ki.1 ki.2)

/-- The values of the solutions on the sheets and roots: the identity and the powers. -/
def blockMatrix (z : ∀ k : M.centres, Fin (D.toBranchedCharts.mult k) → ℂ) :
    Matrix (Row M) (Row M) ℂ :=
  Matrix.of fun a b => Sum.elim (fun j => if b = .inl j then 1 else 0)
    (fun ki => Sum.elim (fun _ => 0)
      (fun kl => if ki.1 = kl.1 then (z ki.1 ki.2 - D.center ki.1) ^ (kl.2 : ℕ) else 0) b) a

variable {z : ∀ k : M.centres, Fin (D.toBranchedCharts.mult k) → ℂ} {y : ℝ × ℝ}
  (hy : y ∈ W ∩ strip)
  (hz : ∀ k : M.centres, ∀ x,
    D.toBranchedCharts.read k x = equivRealProdCLM.symm y ↔ ∃ i, x = z k i)
include hy hz

omit [DecidableEq ι] in
/-- The roots are coordinates of points about the branch points over the point. -/
theorem fibreCoord_inr (ki : Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) :
    fibreCoord M z y (.inr ki) ∈ D.toBranchedCharts.dom (ki.1 : ι) ∧
      D.toBranchedCharts.point (ki.1 : ι) (fibreCoord M z y (.inr ki)) ∈ M.nbhd (.inr ki.1) ∧
      holoMap (D.toBranchedCharts.read (ki.1 : ι)) (fibreCoord M z y (.inr ki)) = y := by
  have hr := (hz ki.1 (z ki.1 ki.2)).2 ⟨ki.2, rfl⟩
  obtain ⟨ht, hn⟩ := M.roots ki.1 y hy _ hr
  simp only [fibreCoord, Sum.elim_inr, BranchedCharts.dom, BranchedCharts.point, mem_preimage,
    holoMap, ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨ht, hn, by rw [hr, ContinuousLinearEquiv.apply_symm_apply]⟩

omit [DecidableEq ι] in
/-- They are coordinates of points. -/
theorem fibreCoord_mem (a : (Row M)) :
    fibreCoord M z y a ∈ D.toBranchedCharts.dom (fibreChart M a) ∧
      holoMap (D.toBranchedCharts.read (fibreChart M a)) (fibreCoord M z y a) = y := by
  rcases a with j | ki
  · exact ⟨(M.sheet_mem j y hy).1, (M.sheet_mem j y hy).2.1⟩
  · exact ⟨(fibreCoord_inr M hy hz ki).1, (fibreCoord_inr M hy hz ki).2.2⟩

/-- Different indices give different points if the roots are different. -/
theorem fibrePoint_injective (hinj : ∀ k, Injective (z k)) :
    Injective fun a => D.toBranchedCharts.point (fibreChart M a) (fibreCoord M z y a) := by
  intro a b h
  simp only at h
  rcases a with i | ki <;> rcases b with j | kj
  · exact congrArg Sum.inl (D.toBranchedCharts.sheet_point_injective M hy h)
  · exact absurd (h ▸ (fibreCoord_inr M hy hz kj).2.1 : _ ∈ M.nbhd (.inr kj.1))
      (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr) (M.sheet_mem i y hy).2.2.1)
  · exact absurd (h.symm ▸ (fibreCoord_inr M hy hz ki).2.1 : _ ∈ M.nbhd (.inr ki.1))
      (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr) (M.sheet_mem j y hy).2.2.1)
  · obtain ⟨k, i⟩ := ki
    obtain ⟨k', j⟩ := kj
    obtain rfl : k = k' := by
      by_contra hne
      exact Set.disjoint_left.1 (M.nbhd_disjoint fun e => hne (Sum.inr_injective e))
        (fibreCoord_inr M hy hz ⟨k, i⟩).2.1
        (h ▸ (fibreCoord_inr M hy hz ⟨k', j⟩).2.1)
    have h1 := congrArg (D.chart (k : ι)).toFun h
    simp only [fibreChart, fibreCoord, Sum.elim_inr, BranchedCharts.point,
      ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [(D.chart _).right_inv' (M.roots k y hy _ ((hz k _).2 ⟨i, rfl⟩)).1,
      (D.chart _).right_inv' (M.roots k y hy _ ((hz k _).2 ⟨j, rfl⟩)).1] at h1
    rw [hinj k h1]

omit [DecidableEq ι] in
/-- They make up the fibre. -/
theorem range_fibrePoint :
    range (fun a => D.toBranchedCharts.point (fibreChart M a) (fibreCoord M z y a)) =
      D.toBranchedCharts.fibre (equivRealProdCLM.symm y) := by
  refine subset_antisymm (range_subset_iff.2 fun a => ?_) fun q hq => ?_
  · obtain ⟨h1, h2⟩ := fibreCoord_mem M hy hz a
    have h := D.toBranchedCharts.point_mem_fibre h1
    rwa [h2] at h
  rcases M.cover y hy q hq with ⟨j, rfl⟩ | ⟨k, hk⟩
  · exact ⟨.inl j, rfl⟩
  · have hsrc := (M.core k q hk).2.1
    obtain ⟨i, hi⟩ := (hz k _).1 ((D.toBranchedCharts.proj_eq_read hsrc).symm.trans hq.2)
    refine ⟨.inr ⟨k, i⟩, ?_⟩
    simp only [fibreChart, fibreCoord, Sum.elim_inr, BranchedCharts.point,
      ContinuousLinearEquiv.symm_apply_apply, ← hi]
    exact (D.chart _).left_inv' hsrc

/-- **The values of the solutions** on the fibre. -/
theorem valueRow_mul_solveMatrix :
    Matrix.of (fun a => F.valueRow (fibreChart M a) (fibreCoord M z y a)) * F.solveMatrix M y =
      blockMatrix M z := by
  classical
  ext a b
  have hval : (Matrix.of (fun a => F.valueRow (fibreChart M a) (fibreCoord M z y a)) *
      F.solveMatrix M y) a b =
      F.value (fibreChart M a) (fibreCoord M z y a) (F.solve M y (Pi.single b 1)) := by
    simp [F.value_eq_sum, Matrix.mul_apply, solveMatrix, solve, Matrix.mulVec, dotProduct]
  rw [hval]
  obtain ⟨hd, he⟩ := fibreCoord_mem M hy hz a
  rcases F.value_solve M hy hd he (Pi.single b 1) with ⟨j, hj, hv⟩ | ⟨k', hk, hn, hv⟩
  · rcases a with i | ki
    · obtain rfl : i = j := D.toBranchedCharts.sheet_point_injective M hy hj
      rw [hv]
      rw [show D.factor (fibreChart M (.inl i)) (M.sheetChart i) _ = 1 from
        D.factor_self (D.toBranchedCharts.point_mem_source hd), one_mul]
      simp [blockMatrix, Pi.single_apply, eq_comm]
    · exact absurd (hj ▸ (fibreCoord_inr M hy hz ki).2.1 : _ ∈ M.nbhd (.inr ki.1))
        (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr) (M.sheet_mem j y hy).2.2.1)
  · rcases a with i | ki
    · exact absurd hn
        (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr) (M.sheet_mem i y hy).2.2.1)
    · obtain rfl : k' = ki.1 := Subtype.ext hk.symm
      rw [hv]
      rcases b with j | ⟨k, l⟩
      · simp [blockMatrix]
      · by_cases hkk : ki.1 = k
        · subst hkk
          rw [Finset.sum_eq_single l (fun l' _ hl => by simp [hl]) (by simp)]
          simp [blockMatrix, fibreCoord, Complex.equivRealProdCLM_symm_apply]
        · rw [Finset.sum_eq_zero fun l' _ => by
            rw [Pi.single_eq_of_ne (fun e => hkk (congrArg Sigma.fst (Sum.inr_injective e))),
              zero_mul]]
          simp [blockMatrix, hkk]

end PushFrame

namespace PushFrame

variable (F : PushFrame D) (v : LineField D) [CompactSpace X]

/-- **The order over a point inside:** one less than the orders of the branch points over it,
added up, minus twice the orders of the zeros of the field. -/
theorem hasOrder_fibreDet {w₀ : ℂ} (hw₀ : w₀.re ∈ Ioo (0 : ℝ) 1) :
    HasOrder (F.fibreDet v) w₀
      (∑ k ∈ D.branched.filter (fun k => D.value k = w₀), ((D.order k : ℤ) - 1) -
        2 * ∑ q ∈ v.zeros.filter (fun q => D.proj q = w₀), v.order q) := by
  classical
  set y₀ := equivRealProdCLM w₀ with hy₀
  have hws : ∀ {w : ℂ}, w.re ∈ Ioo (0 : ℝ) 1 → equivRealProdCLM w ∈ strip := fun h =>
    ⟨by simpa using Ioo_subset_Icc_self h, trivial⟩
  obtain ⟨W, hyW, M, hM⟩ := D.toBranchedCharts.exists_sheetsAt (hws hw₀)
  have hcen : M.centres = D.branched.filter fun k => D.value k = w₀ := by
    ext k
    refine ⟨fun hk => Finset.mem_filter.2 ⟨M.centres_subset hk, by
      rw [hM k hk, ContinuousLinearEquiv.symm_apply_apply]⟩, fun hk => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact D.toBranchedCharts.mem_centres_of_value M ⟨hyW, hws hw₀⟩ h1 (by
      rw [h2, ContinuousLinearEquiv.symm_apply_apply])
  have hval : ∀ k : M.centres, D.toBranchedCharts.value k = w₀ := fun k =>
    (Finset.mem_filter.1 (hcen.subset k.2)).2
  obtain ⟨d, co, b, hd0, hco, hbi, hb0, hb⟩ :=
    D.toBranchedCharts.exists_root_family M.centres_subset
  have hco0 : ∀ k, co k ≠ 0 := fun k h => by simpa [h, hd0.ne] using hco k
  set f : ℂ → ℂ := fun η => w₀ + η ^ d with hf
  set yf : ℂ → ℝ × ℝ := fun η => equivRealProdCLM (f η) with hyf
  set z : ℂ → ∀ k : M.centres, Fin (D.toBranchedCharts.mult k) → ℂ := fun η k i =>
    D.toBranchedCharts.center k + b k i * η ^ co k with hzdef
  have hz : ∀ η, ∀ k : M.centres, ∀ x,
      D.toBranchedCharts.read k x = equivRealProdCLM.symm (yf η) ↔ ∃ i, x = z η k i :=
        fun η k x => by
    rw [hyf, ContinuousLinearEquiv.symm_apply_apply, hf, ← hval k]
    exact hb k η x
  have hzi : ∀ η, η ≠ 0 → ∀ k, Injective (z η k) := fun η hη k i i' h =>
    hbi k (mul_right_cancel₀ (pow_ne_zero _ hη) (add_left_cancel h))
  -- a neighbourhood of zero
  have hfc : Continuous f := by fun_prop
  have hf0 : f 0 = w₀ := by simp [hf, hd0.ne']
  set V : Set ℂ := f ⁻¹' (equivRealProdCLM ⁻¹' W ∩ {w | w.re ∈ Ioo (0 : ℝ) 1})
  have hV : IsOpen V := ((M.isOpen.preimage equivRealProdCLM.continuous).inter
    (isOpen_Ioo.preimage Complex.continuous_re)).preimage hfc
  have h0V : (0 : ℂ) ∈ V := by
    show f 0 ∈ equivRealProdCLM ⁻¹' W ∩ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}
    rw [hf0]
    exact ⟨hyW, hw₀⟩
  have hy : ∀ η ∈ V, yf η ∈ W ∩ strip := fun η hη => ⟨hη.1, hws hη.2⟩
  -- regular values near the point
  set bad : Finset ℂ := D.branched.image D.value ∪ v.zeros.image D.proj
  have hreg : ∀ᶠ w in 𝓝[≠] w₀, w.re ∈ Ioo (0 : ℝ) 1 ∧ w ∉ bad := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw₀),
      nhdsWithin_le_nhds (((bad.erase w₀).finite_toSet.isClosed.isOpen_compl).mem_nhds
        (show w₀ ∈ ((bad.erase w₀ : Finset ℂ) : Set ℂ)ᶜ by simp)), self_mem_nhdsWithin]
      with w hw hw' hne using ⟨hw, fun hm => hw' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))⟩
  have hregular : ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ bad →
      (∀ k ∈ D.branched, w ≠ D.value k) ∧ ∀ q ∈ v.zeros, w ≠ D.proj q := fun w _ hb' =>
    ⟨fun k hk e => hb' (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, hk, e.symm⟩)),
      fun q hq e => hb' (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, e.symm⟩))⟩
  obtain ⟨Q, hQ⟩ := exists_hasOrder (G := F.fibreDet v) (a := w₀) (by
    filter_upwards [hreg] with w ⟨hw, hb'⟩
    obtain ⟨h1, h2, -⟩ := F.fibreDet_regular v (Ioo_subset_Icc_self hw) (hregular w hw hb').1
      (hregular w hw hb').2
    exact ⟨h1.continuousAt (mem_of_superset
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw)
      fun z hz => Ioo_subset_Icc_self hz), h2⟩)
  have hford : HasOrder (fun η => f η - w₀) 0 (d : ℤ) := by
    refine (hasOrder_sub_pow (0 : ℂ) d).congr (Eventually.of_forall fun η => ?_)
    simp [hf]
  have hftend : Tendsto f (𝓝[≠] 0) (𝓝[≠] w₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hf0 ▸ hfc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη he
    simp [hf, show ¬ η = 0 from hη] at he
  have hcomp := hQ.comp hford (hftend.mono_right nhdsWithin_le_nhds)
  -- the number of indices is the degree
  obtain ⟨η₁, ⟨hη₁, hη₁V⟩, hη₁r⟩ := (((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
    (nhdsWithin_le_nhds (hV.mem_nhds h0V))).and (hftend.eventually hreg)).exists
  have hcard : Fintype.card (Fin M.count ⊕ Σ k : M.centres,
    Fin (D.toBranchedCharts.mult k)) = g := by
    refine Eq.trans ?_
      (D.ncard_fibre (f η₁) (Ioo_subset_Icc_self hη₁r.1) (hregular _ hη₁r.1 hη₁r.2).1)
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective
        (fibrePoint_injective M (hy η₁ hη₁V) (hz η₁) (hzi η₁ hη₁)),
      range_fibrePoint M (hy η₁ hη₁V) (hz η₁)]
    rw [hyf, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  let e : Fin g ≃ Fin M.count ⊕ Σ k : M.centres, Fin (D.toBranchedCharts.mult k) :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  -- the constant blocks
  set B : Matrix _ _ ℂ := blockMatrix M fun k i => D.toBranchedCharts.center k + b k i with hBdef
  set p : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℕ :=
    Sum.elim (fun _ => 0) fun kl => co kl.1 * (kl.2 : ℕ) with hp
  have hblock : ∀ η, blockMatrix M (z η) = B * Matrix.diagonal fun a => η ^ p a := fun η => by
    ext a c
    rw [Matrix.mul_diagonal]
    rcases a with i | ⟨k, i⟩ <;> rcases c with j | ⟨k', l⟩
    · simp [blockMatrix, hBdef, hp]
    · simp [blockMatrix, hBdef, hp]
    · simp [blockMatrix, hBdef, hp]
    · by_cases h : k = k'
      · subst h
        simp [blockMatrix, hBdef, hp, hzdef, mul_pow, pow_mul]
      · simp [blockMatrix, hBdef, hp, h]
  have hB : B.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hc (funext fun a => ?_)
    have key : ∀ k : M.centres, ∀ i, ∑ l : Fin (D.toBranchedCharts.mult k), c (.inr ⟨k, l⟩) *
      b k i ^ (l : ℕ) = 0 := by
      intro k i
      have h := congrFun hzero (.inr ⟨k, i⟩)
      simp only [hBdef, blockMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
        Fintype.sum_sum_type, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add,
        Fintype.sum_sigma, Pi.zero_apply, ite_mul, add_sub_cancel_left] at h
      rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)] at h
      simpa [mul_comm] using h
    rcases a with j | ⟨k, l⟩
    · simpa [hBdef, blockMatrix, Matrix.mulVec, dotProduct] using congrFun hzero (.inl j)
    · exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hbi k) (key k)) l
  -- the determinant of the solutions
  set Gd : ℂ → ℂ := fun η => ((F.solveMatrix M (yf η)).submatrix id e).det with hGd
  have hG0 : ∀ η ∈ V, Gd η ≠ 0 := fun η hη h0 => by
    have h := congrArg (fun A => (A.submatrix e e).det) (F.sheetMatrix_mul_solveMatrix M (hy η hη))
    simp only [Matrix.submatrix_one_equiv, Matrix.det_one] at h
    rw [Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id, Matrix.det_mul,
      show ((F.solveMatrix M (yf η)).submatrix id e).det = 0 from h0, mul_zero] at h
    exact zero_ne_one h
  have hGc : ∀ᶠ η in 𝓝 0, ContinuousAt Gd η := by
    have hyc : ContinuousOn yf V :=
      (equivRealProdCLM.continuous.comp hfc).continuousOn
    have hc : ContinuousOn Gd V := continuous_id.matrix_det.comp_continuousOn <|
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        ((continuousOn_finsetSum _ fun n _ =>
          (((contDiffOn_colSolve F.smooth F.injective i n).continuousOn).comp hyc
            fun η hη => (hy η hη).2).mul
          (((contDiffOn_rowSolve (D.smooth_sheetMatrix M)
            (fun y hy => D.det_sheetMatrix_ne_zero M hy) n (e j)).continuousOn).comp hyc hy))
          : ContinuousOn (fun η => ∑ n, colSolve (F.frame (yf η)) i n *
            rowSolve (D.sheetMatrix M (yf η)) n (e j)) V)
    filter_upwards [hV.mem_nhds h0V] with η hη using hc.continuousAt (hV.mem_nhds hη)
  -- the field along the points
  set x : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ → ℂ := fun a η =>
    equivRealProdCLM.symm (fibreCoord M (z η) (yf η) a) with hxdef
  set P₀ : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → X := fun a =>
    D.toBranchedCharts.point (fibreChart M a) (fibreCoord M (z 0) (yf 0) a) with hP₀
  set l : Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℤ :=
    Sum.elim (fun _ => (d : ℤ)) fun ki => (co ki.1 : ℤ) with hl
  set N : X → ℤ := fun q => if q ∈ v.zeros then v.order q else 0 with hN
  have hy00 : yf 0 = y₀ := by simp [hyf, hf0, hy₀]
  have hsheet : ∀ j, HasOrder
      (fun w => equivRealProdCLM.symm (M.sheet j (equivRealProdCLM w)) -
        equivRealProdCLM.symm (M.sheet j y₀)) w₀ 1 ∧
      ContinuousAt (fun w => equivRealProdCLM.symm (M.sheet j (equivRealProdCLM w))) w₀ := by
    intro j
    set σ : ℂ → ℂ := fun w => equivRealProdCLM.symm (M.sheet j (equivRealProdCLM w))
    have hop : IsOpen (equivRealProdCLM ⁻¹' W ∩ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}) :=
      (M.isOpen.preimage equivRealProdCLM.continuous).inter
        (isOpen_Ioo.preimage Complex.continuous_re)
    have hsm : ContDiffOn ℝ ∞ σ (equivRealProdCLM ⁻¹' W ∩ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}) :=
      equivRealProdCLM.symm.contDiff.comp_contDiffOn ((M.smooth j).comp
        equivRealProdCLM.contDiff.contDiffOn fun w hw => ⟨hw.1, hws hw.2⟩)
    have hmem : w₀ ∈ equivRealProdCLM ⁻¹' W ∩ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} := ⟨hyW, hw₀⟩
    have hd : DifferentiableAt ℝ σ w₀ :=
      ((hsm.differentiableOn (by simp)) w₀ hmem).differentiableAt (hop.mem_nhds hmem)
    refine ⟨?_, hd.continuousAt⟩
    obtain ⟨-, -, -, hne⟩ := M.sheet_mem j y₀ ⟨hyW, hws hw₀⟩
    set r := deriv (D.toBranchedCharts.read (M.sheetChart j)) (σ w₀)
    have hr0 : r ≠ 0 := D.toBranchedCharts.deriv_read_ne_zero fun hk => hne hk
    have hid : D.toBranchedCharts.read (M.sheetChart j) ∘ σ =ᶠ[𝓝 w₀] id := by
      filter_upwards [hop.mem_nhds hmem] with w hw
      obtain ⟨-, hr, -, -⟩ := M.sheet_mem j _ ⟨hw.1, hws hw.2⟩
      exact equivRealProdCLM.injective hr
    have hcd := (((D.toBranchedCharts.differentiable_read (M.sheetChart j)) (σ w₀)).hasDerivAt
      |>.complexToReal_fderiv).comp w₀ hd.hasFDerivAt
    have huniq := hcd.unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq hid)
    have hL : fderiv ℝ σ w₀ = r⁻¹ • (1 : ℂ →L[ℝ] ℂ) := ContinuousLinearMap.ext fun a => by
      have h := congrArg (fun T : ℂ →L[ℝ] ℂ => T a) huniq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at h
      simp only [smul_apply, one_apply_eq_self, smul_eq_mul] at h ⊢
      rw [eq_inv_mul_iff_mul_eq₀ hr0]
      exact h
    refine hasOrder_of_hasFDerivAt (hd.hasFDerivAt.sub_const _) (by simp [hy₀]) ?_ ?_
    · rw [hL, HeegaardFloer.ModelDisk.clm_det_smul]
      exact mul_pos (Complex.normSq_pos.2 (inv_ne_zero hr0)) (by simp [ContinuousLinearMap.det])
    · filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds hmem)] with w hw
      exact (hsm.continuousOn.continuousAt (hop.mem_nhds hw)).sub continuousAt_const
  have hxord : ∀ a, HasOrder (fun η => v.value (fibreChart M a) (x a η)) 0 (N (P₀ a) * l a) := by
    intro a
    obtain ⟨hd, hr⟩ := fibreCoord_mem M (hy 0 h0V) (hz 0) a
    have hsrc := D.toBranchedCharts.point_mem_source hd
    have hfib : D.proj (P₀ a) = w₀ := (D.toBranchedCharts.point_mem_fibre hd).2.trans (by
      rw [hr, hy00, hy₀, ContinuousLinearEquiv.symm_apply_apply])
    have hpre : (D.proj (P₀ a)).re ∈ Ioo (0 : ℝ) 1 := by
      rw [hfib]
      exact hw₀
    have ht := D.toBranchedCharts.target_mem_nhds hsrc hpre
    have hx0 : (D.chart (fibreChart M a)).toFun (P₀ a) = x a 0 :=
      (D.chart (fibreChart M a)).right_inv' hd
    rw [hx0] at ht
    have hord : HasOrder (v.value (fibreChart M a)) (x a 0) (N (P₀ a)) := by
      by_cases hq : P₀ a ∈ v.zeros
      · simp only [hN, if_pos hq, ← hx0]
        exact v.hasOrder _ hq _ hsrc
      · simp only [hN, if_neg hq]
        refine hasOrder_zero_of_ne ?_ (hx0 ▸ v.ne_zero _ _ hsrc hq)
        filter_upwards [eventually_mem_nhds_iff.2 ht] with t ht'
        exact (v.continuousOn _).continuousAt ht'
    have hstep : HasOrder (fun η => x a η - x a 0) 0 (l a) ∧ ContinuousAt (x a) 0 := by
      rcases a with j | ⟨k, i⟩
      · refine ⟨?_, ?_⟩
        · have h := (hsheet j).1.comp hford ((hf0 ▸ hfc.tendsto 0).mono_left nhdsWithin_le_nhds)
          rw [one_mul] at h
          refine h.congr (Eventually.of_forall fun η => ?_)
          simp [hxdef, fibreCoord, hyf, hf0, hy₀]
        · exact (hsheet j).2.comp_of_eq hfc.continuousAt hf0
      · refine ⟨?_, ?_⟩
        · refine ((hasOrder_sub_pow (0 : ℂ) (co k)).const_mul (hb0 k i)).congr
            (Eventually.of_forall fun η => ?_)
          simp [hxdef, fibreCoord, hzdef, hco0 k, -Complex.equivRealProdCLM_apply]
        · simp only [hxdef, fibreCoord, Sum.elim_inr, hzdef,
            ContinuousLinearEquiv.symm_apply_apply]
          fun_prop
    exact hord.comp hstep.1 (hstep.2.tendsto.mono_left nhdsWithin_le_nhds)
  -- the formula
  have hform : ∀ η ∈ V, η ≠ 0 → F.fibreDet v (f η) =
      B.det ^ 2 * (∏ a, η ^ p a) ^ 2 *
        ((Gd η)⁻¹ ^ 2 * (∏ a, v.value (fibreChart M a) (x a η))⁻¹ ^ 2) := by
    intro η hη hη0
    have hm := fibreCoord_mem M (hy η hη) (hz η)
    rw [show f η = equivRealProdCLM.symm (yf η) from
        (ContinuousLinearEquiv.symm_apply_apply _ _).symm,
      F.fibreDet_eq v e (fibreChart M) (fibreCoord M (z η) (yf η)) (fun a => (hm a).1)
        (fibrePoint_injective M (hy η hη) (hz η) (hzi η hη0)) (range_fibrePoint M (hy η hη) (hz η))]
    have h := congrArg (fun A => (A.submatrix e e).det)
      ((F.valueRow_mul_solveMatrix M (hy η hη) (hz η)).trans (hblock η))
    simp only [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_diagonal] at h
    rw [← Matrix.det_submatrix_equiv_self e,
      Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id, Matrix.det_mul] at h
    rw [← mul_pow B.det, ← h, mul_pow, inv_pow, inv_pow, div_eq_mul_inv]
    simp only [hGd, hxdef]
    field_simp [hG0 η hη]
    have hG := hG0 η hη
    simp only [hGd, Matrix.submatrix, id_eq, Matrix.of_apply] at hG ⊢
    exact (mul_div_mul_right _ _ hG).symm
  -- the orders
  have hpow : HasOrder (fun η : ℂ => ∏ a, η ^ p a) 0 (∑ a, (p a : ℤ)) :=
    hasOrder_prod _ fun a _ => (hasOrder_sub_pow (0 : ℂ) (p a)).congr
      (Eventually.of_forall fun η => by simp)
  have hG : HasOrder (fun η => (Gd η)⁻¹) 0 0 := by
    simpa using hasOrder_inv (hasOrder_zero_of_ne hGc (hG0 0 h0V))
  have hvprod := hasOrder_inv (hasOrder_prod (Finset.univ) fun a _ => hxord a)
  have hrhs := ((hpow.mul hpow).mul ((hG.mul hG).mul (hvprod.mul hvprod))).const_mul
    (pow_ne_zero 2 hB)
  have hall := hcomp.unique (hrhs.congr (by
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds h0V), self_mem_nhdsWithin] with η hη hη0
    rw [hform η hη hη0]
    ring))
  -- the sums
  have hmul : ∀ k : M.centres, D.toBranchedCharts.mult k = D.order k := fun k =>
    D.toBranchedCharts.mult_branched (M.centres_subset k.2)
  have hsum_l : ∀ k : M.centres,
      2 * ∑ i : Fin (D.toBranchedCharts.mult k), ((co k * (i : ℕ) : ℕ) : ℤ) = (d : ℤ) *
        ((D.order k : ℤ) - 1) := by
    intro k
    have h1 : (∑ i : Fin (D.toBranchedCharts.mult k), ((i : ℕ) : ℤ)) * 2 =
      (D.toBranchedCharts.mult k : ℤ) * ((D.toBranchedCharts.mult k : ℤ) - 1) := by
      have h := Finset.sum_range_id_mul_two (D.toBranchedCharts.mult k)
      rw [Finset.sum_range] at h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast [Nat.cast_sub (D.toBranchedCharts.mult_pos k)] at h'
      exact h'
    push_cast
    rw [← Finset.mul_sum, ← hmul k, show (d : ℤ) = (D.toBranchedCharts.mult k : ℤ) *
      co k by exact_mod_cast (hco k).symm]
    linear_combination (co k : ℤ) * h1
  set P : Fin M.count ⊕ M.centres → X :=
    Sum.elim (fun j => D.toBranchedCharts.point (M.sheetChart j) (M.sheet j y₀))
      fun k => (D.chart (k : ι)).invFun (D.toBranchedCharts.center k) with hP
  have hPr : ∀ (k : M.centres) (i : Fin (D.toBranchedCharts.mult k)), P₀ (.inr ⟨k, i⟩) =
    P (.inr k) := fun k i => by
    simp [hP₀, hP, fibreChart, fibreCoord, hzdef, hco0 k, BranchedCharts.point,
      -Complex.equivRealProdCLM_apply]
  have hN_sum : ∑ a, N (P₀ a) * l a = (d : ℤ) * ∑ c, N (P c) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by
        simp [hP₀, hP, hl, fibreChart, fibreCoord, hy00, mul_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hPr, hl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show (d : ℤ) = (D.toBranchedCharts.mult k : ℤ) * co k by exact_mod_cast (hco k).symm]
      ring
  have hcn : ∀ k : M.centres, P (.inr k) ∈ M.nbhd (.inr k) := fun k =>
    hPr k ⟨0, D.toBranchedCharts.mult_pos k⟩ ▸
      (fibreCoord_inr M (hy 0 h0V) (hz 0) ⟨k, ⟨0, D.toBranchedCharts.mult_pos k⟩⟩).2.1
  have hPinj : Injective P := by
    rintro (i | k) (j | k') h
    · exact congrArg Sum.inl (D.toBranchedCharts.sheet_point_injective M ⟨hyW, hws hw₀⟩ h)
    · exact absurd (h ▸ hcn k' : P (.inl i) ∈ M.nbhd (.inr k'))
        (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr)
          (M.sheet_mem i y₀ ⟨hyW, hws hw₀⟩).2.2.1)
    · exact absurd (h.symm ▸ hcn k : P (.inl j) ∈ M.nbhd (.inr k))
        (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr)
          (M.sheet_mem j y₀ ⟨hyW, hws hw₀⟩).2.2.1)
    · by_contra hne
      exact Set.disjoint_left.1 (M.nbhd_disjoint fun e => hne (congrArg Sum.inr
        (Sum.inr_injective e))) (hcn k) (h ▸ hcn k')
  have hPfib : range P = D.toBranchedCharts.fibre w₀ := by
    have h := range_fibrePoint M (hy 0 h0V) (hz 0)
    rw [hy00, hy₀, ContinuousLinearEquiv.symm_apply_apply] at h
    rw [← h]
    refine subset_antisymm (range_subset_iff.2 fun c => ?_) (range_subset_iff.2 fun a => ?_)
    · rcases c with j | k
      · exact ⟨.inl j, by simp [hP, fibreChart, fibreCoord, ← hy₀]⟩
      · exact ⟨.inr ⟨k, ⟨0, D.toBranchedCharts.mult_pos k⟩⟩, by
          simpa only [hP₀, hy00] using hPr k ⟨0, D.toBranchedCharts.mult_pos k⟩⟩
    · rcases a with j | ⟨k, i⟩
      · exact ⟨.inl j, by simp [hP, fibreChart, fibreCoord, ← hy₀]⟩
      · exact ⟨.inr k, by simpa only [hP₀, hy00] using (hPr k i).symm⟩
  have hzsum : ∑ c, N (P c) = ∑ q ∈ v.zeros.filter (fun q => D.proj q = w₀), v.order q := by
    rw [← Finset.sum_image (f := N) fun a _ b _ h => hPinj h, hN, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨c, hc⟩, hq⟩ => ⟨hq, (hPfib ▸ hc ▸ mem_range_self c : q ∈
      D.toBranchedCharts.fibre w₀).2⟩,
      fun ⟨hq, hpq⟩ => ⟨?_, hq⟩⟩
    exact (hPfib.symm ▸ ⟨(v.zero_mem q hq).1, hpq⟩ : q ∈ range P)
  have hp_sum : 2 * ∑ a, (p a : ℤ) = (d : ℤ) * ∑ k ∈ M.centres, ((D.order k : ℤ) - 1) := by
    rw [← Finset.sum_coe_sort M.centres, Finset.mul_sum, Finset.mul_sum]
    simp only [hp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_add, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ => by rw [← hsum_l k, Finset.mul_sum]
  rw [← hcen, ← hzsum]
  have hQd : Q * (d : ℤ) =
      (∑ k ∈ M.centres, ((D.order k : ℤ) - 1) - 2 * ∑ c, N (P c)) * d := by
    rw [hall]
    linear_combination hp_sum - 2 * hN_sum
  rwa [mul_right_cancel₀ (by exact_mod_cast hd0.ne') hQd] at hQ

end PushFrame

end BorderedFloer.Strips.Index
