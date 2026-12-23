import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.HoleBoundary
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.Planar.CutCurves
import Canon.Lemmas.PlanarAlgebra.BoxTangles

/-!
# A planar network without the inside of a hole

When the curves and boxes in the hole of an annular tangle are removed and the hole is made a box,
the rest is a planar network again.

## Main results

* `PlanarAlgebra.PlanarNetwork.exists_of_finite`: planar networks with any names of the boxes.
* `Checks.BoxTangle.exists_hole_network`: the hole is made a box.
-/

open Set Filter Topology PlanarAlgebra
open scoped ContDiff

namespace PlanarAlgebra

/-- A planar network can be given by any finite family of boxes. -/
theorem PlanarNetwork.exists_of_finite {ι : Type*} [Finite ι] {size : ι → ℕ} {chart : ι → ℂ ≃ₜ ℂ}
    {D : CurveSystem} {P : Set ℂ} (h1 : ∀ i, IsOrientedDiffeo (chart i))
    (h2 : Pairwise fun i i' =>
      Disjoint (chart i '' standardBox (size i)) (chart i' '' standardBox (size i')))
    (h3 : Disjoint (D.support \ range D.endpoint) (⋃ i, chart i '' standardBox (size i)))
    (h4 : ∀ i x (n : Fin (2 * size i)), D.endpoint x = chart i (standardBoxMark _ n) →
      (fderiv ℝ (chart i).symm (D.endpoint x)
        (deriv (D.curve (.inl x.1)) (bif x.2 then 1 else 0))).im ≠ 0)
    (h5 : range D.endpoint = ⋃ i, chart i '' range (standardBoxMark (size i)))
    (h6 : ∀ i a (n : Fin (2 * size i)), Even (n : ℕ) →
      D.endpoint (a, true) ≠ chart i (standardBoxMark _ n))
    (h7 : D.IsCoherent (⋃ i, chart i '' standardBox (size i)) P) :
    ∃ (M : PlanarNetwork) (e : ι ≃ Fin M.b), M.curves = D ∧
      (∀ i, M.size (e i) = size i ∧ M.chart (e i) = chart i) ∧
      M.curves.IsCoherent (boxUnion M.size M.chart) P := by
  obtain ⟨b, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hB : boxUnion (fun i => size (e.symm i)) (fun i => chart (e.symm i)) =
      ⋃ i, chart i '' standardBox (size i) :=
    e.symm.surjective.iUnion_comp fun i => chart i '' standardBox (size i)
  refine ⟨{
    b := b
    size := fun i => size (e.symm i)
    chart := fun i => chart (e.symm i)
    chart_diffeo := fun i => h1 _
    disjoint := h2.comp_of_injective e.symm.injective
    curves := D
    interior := hB ▸ h3
    transversal := fun x i => h4 _ x
    ends := ⟨fun x _ => ?_, D.injective_endpoint.injOn, ?_⟩
    exits := fun a i => h6 _ a
    coherent := ⟨P, hB ▸ h7⟩ }, e, rfl, fun i => ?_, hB ▸ h7⟩
  · obtain ⟨i, _, ⟨n, rfl⟩, h⟩ := mem_iUnion.1 (h5 ▸ mem_range_self x)
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    exact ⟨i, n, h⟩
  · rintro _ ⟨i, n, rfl⟩
    rw [image_univ, h5]
    exact mem_iUnion_of_mem _ (mem_image_of_mem _ ⟨n, rfl⟩)
  · dsimp only
    rw [e.symm_apply_apply]
    exact ⟨rfl, rfl⟩

end PlanarAlgebra

namespace Checks.BoxTangle

section Hole

variable {N : PlanarNetwork} {j k : ℕ} {T P : Set ℂ} (hN : N.IsAnnularTangle j k T)
include hN

/-- The marked points of the hole lie on curves and in no box. -/
theorem notMem_boxUnion {z : ℂ} (hz : z ∈ range (standardBoxMark j)) :
    z ∉ boxUnion N.size N.chart :=
  disjoint_left.1 N.interior (hN.2.2.1 (.inl hz))

/-- A box lies in the hole or does not meet it. -/
theorem box_subset_or_disjoint (i : Fin N.b) :
    N.chart i '' standardBox (N.size i) ⊆ interior (standardBox j) ∨
      Disjoint (N.chart i '' standardBox (N.size i)) (standardBox j) := by
  have hc : Convex ℝ (standardBox (N.size i)) :=
    ((convex_Icc (0 : ℝ) (N.size i + 1)).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  rw [← subset_compl_iff_disjoint_right]
  refine (hc.isPreconnected.image _ (N.chart i).continuous.continuousOn).subset_or_subset
    isOpen_interior (isClosed_standardBox j).isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) fun z hz => ?_
  by_contra h
  rw [mem_union, not_or, mem_compl_iff, not_not] at h
  have h1 : z ∈ boxUnion N.size N.chart := mem_iUnion_of_mem i hz
  exact notMem_boxUnion hN (mem_range_mark hN ⟨subset_closure h.2, h.1⟩ (.inr h1)) h1

/-- The curves outside the hole. -/
theorem exists_hole_curves : ∃ D : CurveSystem,
    D.support = N.curves.support \ interior (standardBox j) ∧
    range D.endpoint = range (standardBoxMark j) ∪ range N.curves.endpoint \ standardBox j ∧
    (∀ x, D.endpoint x ∉ standardBox j → ∃ a, D.endpoint x = N.curves.endpoint (a, x.2)) ∧
    D.RunsAlong N.curves := by
  have hf := frontier_interior_standardBox j
  obtain ⟨-, -, -, -, P, hP, -, h0⟩ := id hN
  have hend : ∀ z ∈ range N.curves.endpoint, z ∉ frontier (standardBox j) := fun z hz hz' => by
    have h1 : z ∈ N.carrier := by
      obtain ⟨x, rfl⟩ := hz
      exact .inl (mem_iUnion_of_mem (.inl x.1) (mem_image_of_mem _ (by rcases x.2 <;> simp)))
    exact (hN.2.2.1 (.inl (mem_range_mark hN hz' h1))).2 hz
  obtain ⟨D, h1, h2, h3, h4⟩ := N.curves.exists_cut (isOpen_interior (s := standardBox j))
    (disjoint_left.2 fun z hz => hf ▸ hend z hz) fun s t ht hst => by
      obtain ⟨i, hi⟩ := mem_range_mark hN (hf ▸ hst)
        (.inl (mem_iUnion_of_mem s (mem_image_of_mem _ ht)))
      have h1 := eventually_mem_hole_iff hN hP h0 ht hi.symm
      split_ifs at h1
      · exact .inl (h1.mono fun u hu => (not_congr hu).trans not_lt)
      · exact .inr (h1.mono fun u hu => (not_congr hu).trans not_lt)
  rw [hf] at h2 h3
  refine ⟨D, h1, ?_, fun x hx => h3 x fun h => hx (frontier_standardBox_subset j h), h4⟩
  have h5 : N.curves.support ∩ frontier (standardBox j) = range (standardBoxMark j) :=
    Subset.antisymm (fun z hz => mem_range_mark hN hz.2 (.inl hz.1)) fun z hz =>
      ⟨(hN.2.2.1 (.inl hz)).1, by
        obtain ⟨i, rfl⟩ := hz
        exact standardBoxMark_mem_frontier j i⟩
  rw [h2, h5]
  congr 1
  ext z
  refine and_congr_right fun hz => not_congr ⟨fun h => interior_subset h, fun h => ?_⟩
  by_contra h'
  exact hend z hz ⟨subset_closure h, h'⟩

/-- The curves outside the hole do not end where a curve leaves the hole. -/
theorem endpoint_ne_mark {D : CurveSystem} (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    (h0 : (0 : ℂ) ∈ P) (hD : D.RunsAlong N.curves)
    (hs : Disjoint D.support (interior (standardBox j))) (a : Fin D.m) (n : Fin (2 * j))
    (hn : Even (n : ℕ)) : D.endpoint (a, true) ≠ standardBoxMark j n := fun h => by
  obtain ⟨s, t, ht, r, hr, h5, h6⟩ := hD (.inl a) 1 (right_mem_Icc.2 zero_le_one)
  have h7 : 0 < (deriv (D.curve (.inl a)) 1).im ↔ (n : ℕ) < j := by
    rw [h6, Complex.smul_im, smul_eq_mul, mul_pos_iff_of_pos_left hr,
      im_deriv_pos_iff hN hP h0 ht (h5.symm.trans h), iff_true_right hn]
  have h8 := eventually_mem_interior_iff
    ((D.smooth (.inl a)).differentiable (by simp) 1).hasDerivAt h (by
      rw [h6, Complex.smul_im, smul_ne_zero_iff_right hr.ne']
      exact hN.2.2.2.1 s t ht (.inl ⟨n, (h5.symm.trans h).symm⟩))
  simp only [if_pos h7] at h8
  obtain ⟨u, h9, h10⟩ :=
    ((h8.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact disjoint_left.1 hs (mem_iUnion_of_mem _ (mem_image_of_mem _ (Ioo_subset_Icc_self h10)))
    (h9.2 h10.2)

/-- **The hole of an annular tangle is made a box.** The curves and boxes in the hole are
removed. -/
theorem exists_hole_network (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    (h0 : (0 : ℂ) ∈ P) :
    ∃ (M : PlanarNetwork) (e : Option {i // Disjoint (N.chart i '' standardBox (N.size i))
      (standardBox j)} ≃ Fin M.b), M.size (e none) = j ∧ M.chart (e none) = .refl ℂ ∧
      (∀ i, M.size (e (some i)) = N.size i ∧ M.chart (e (some i)) = N.chart i) ∧
      M.curves.support = N.curves.support \ interior (standardBox j) ∧
      M.curves.RunsAlong N.curves ∧ M.curves.IsCoherent (boxUnion M.size M.chart)
        (P \ standardBox j) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_hole_curves hN
  have hQ : ∀ z ∈ D.support, z ∉ range D.endpoint → z ∉ range N.curves.endpoint ∧
      z ∉ standardBox j := fun z hz hz' => by
    rw [h1] at hz
    rw [h2, mem_union, not_or] at hz'
    have h5 : z ∉ standardBox j := fun h =>
      hz'.1 (mem_range_mark hN ⟨subset_closure h, hz.2⟩ (.inl hz.1))
    exact ⟨fun h => hz'.2 ⟨h, h5⟩, h5⟩
  have hout : ∀ {z i}, z ∈ N.chart i '' standardBox (N.size i) → z ∉ standardBox j →
      Disjoint (N.chart i '' standardBox (N.size i)) (standardBox j) := fun hi hz =>
    (box_subset_or_disjoint hN _).resolve_left fun h => hz (interior_subset (h hi))
  have hB : N.curves.support \ interior (standardBox j) ∪ (standardBox j ∪ ⋃ i : {i // Disjoint
      (N.chart i '' standardBox (N.size i)) (standardBox j)}, N.chart i '' standardBox (N.size i)) =
      N.curves.support ∪ boxUnion N.size N.chart ∪ standardBox j := by
    ext z
    by_cases hz : z ∈ standardBox j
    · exact iff_of_true (.inr (.inl hz)) (.inr hz)
    · rw [union_assoc]
      refine or_congr (and_iff_left fun h => hz (interior_subset h)) (or_comm.trans
        (or_congr_left ⟨fun h => ?_, fun h => ?_⟩)) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [mem_iUnion_of_mem i.1 hi, mem_iUnion_of_mem ⟨i, hout hi hz⟩ hi]
  refine Exists.elim (PlanarNetwork.exists_of_finite (ι := Option {i // Disjoint
    (N.chart i '' standardBox (N.size i)) (standardBox j)}) (size := (·.elim j fun i => N.size i))
    (chart := (·.elim (.refl ℂ) fun i => N.chart i)) (D := D) (P := P \ standardBox j) ?_ ?_ ?_ ?_
    ?_ ?_ ?_) fun M hM => ?_
  · rintro (_ | i)
    exacts [LabelledBoxTangle.Isotopic.isOrientedDiffeo_iff.2 .refl, N.chart_diffeo i]
  · rintro (_ | i) (_ | i') h
    · exact absurd rfl h
    · exact (image_id (standardBox j)).symm ▸ i'.2.symm
    · exact (image_id (standardBox j)).symm ▸ i.2
    · exact N.disjoint fun h' => h (congrArg some (Subtype.ext h'))
  · rw [iUnion_option, disjoint_left]
    rintro z ⟨hz, hz'⟩ (h | h)
    · exact (hQ z hz hz').2 (image_id (standardBox j) ▸ h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 N.interior ⟨(h1 ▸ hz).1, (hQ z hz hz').1⟩ (mem_iUnion_of_mem i.1 hi)
  · intro i x n h
    obtain ⟨s, t, ht, r, hr, h5, h6⟩ := h4 (.inl x.1) (bif x.2 then 1 else 0)
      (by rcases x.2 <;> simp)
    rw [h6, map_smul, Complex.smul_im, smul_ne_zero_iff_right hr.ne']
    rcases i with _ | i
    · change (fderiv ℝ (id : ℂ → ℂ) _ _ : ℂ).im ≠ 0
      rw [fderiv_id]
      exact hN.2.2.2.1 s t ht (.inl ⟨n, (h5.symm.trans h).symm⟩)
    · obtain ⟨y, -, hy⟩ := N.ends.2.2 ⟨i.1, n, rfl⟩
      obtain ⟨rfl, rfl⟩ := N.curves.eq_of_curve_eq_endpoint ht (h5.symm.trans (h.trans hy.symm))
      rw [show D.endpoint x = N.curves.endpoint y from h.trans hy.symm]
      exact N.transversal y i n hy
  · rw [h2, iUnion_option]
    refine congrArg₂ _ (image_id _).symm (Subset.antisymm ?_ (iUnion_subset fun i => ?_))
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨i, n, h⟩ := N.ends.1 (mem_univ x)
      rw [← h] at hx ⊢
      exact mem_iUnion_of_mem ⟨i, hout (mem_image_of_mem _ (standardBoxMark_mem n)) hx⟩
        (mem_image_of_mem _ ⟨n, rfl⟩)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      obtain ⟨x, -, hx⟩ := N.ends.2.2 ⟨i.1, n, rfl⟩
      exact ⟨⟨x, hx⟩, disjoint_left.1 i.2 (mem_image_of_mem _ (standardBoxMark_mem n))⟩
  · rintro (_ | i) a n hn h
    · exact endpoint_ne_mark hN hP h0 h4 (h1 ▸ disjoint_sdiff_left) a n hn h
    · obtain ⟨a', ha'⟩ := h3 (a, true) (h ▸ disjoint_left.1 i.2
        (mem_image_of_mem _ (standardBoxMark_mem n)))
      exact N.exits a' i n hn (ha'.symm.trans h)
  · refine hP.sdiff h4 (isClosed_standardBox j) ?_ hQ
    rw [iUnion_option, h1]
    exact (congrArg (fun S => _ ∪ (S ∪ _)) (image_id (standardBox j))).trans hB
  · obtain ⟨e, rfl, he, hM⟩ := hM
    exact ⟨M, e, (he none).1, (he none).2, fun i => he (some i), h1, h4, hM⟩

end Hole

end Checks.BoxTangle
