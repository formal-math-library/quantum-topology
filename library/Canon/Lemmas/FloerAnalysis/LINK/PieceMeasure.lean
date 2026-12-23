/-
The Euler measure of a piece of a pointed family.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SmallCircle
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.LINK.SectionCompare
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The Euler measure of a piece

Let `a` be a pointed family of circles and `b` a crossing family.  Small circles in another piece
cross `a` nowhere, and the quartic sections of `(a, b)` and of `a` with these circles have one
direction along `a`.  So the indicator of a piece has as Euler measure the Euler characteristic
of the piece, whatever `b` is.

## Main results

* `FloerAnalysis.Link.exists_small_family`: small concentric circles.
* `FloerAnalysis.Link.eulerMeasure_indicator_piece`: the Euler measure of a piece.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A coordinate circle is smooth in the angle. -/
theorem contMDiff_coordCircle_top {x : S} {r : ℝ} (hr : 0 ≤ r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => coordCircle x r (Circle.exp θ) := by
  refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x)).comp_contMDiff ?_ fun θ =>
    hb (coordCircle_mem_closedBall x hr _)
  refine contMDiff_iff_contDiff.2 ?_
  simp only [Circle.coe_exp]
  exact contDiff_const.add
    (contDiff_const.mul (((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp))

/-- Any number of disjoint smooth circles fit into a neighbourhood of a point. -/
theorem exists_small_family (d : ℕ) {U : Set S} {o : S} (hU : U ∈ 𝓝 o) :
    ∃ b : Fin d → Circle → S, IsCurveFamily b ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) ∧
      ∀ i, range (b i) ⊆ U := by
  set c := chartAt ℂ o
  have hU' : c.symm ⁻¹' U ∈ 𝓝 (c o) :=
    (c.continuousAt_symm (mem_chart_target ℂ o)).preimage_mem_nhds
      (by rwa [c.left_inv (mem_chart_source ℂ o)])
  obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (c.open_target.mem_nhds (mem_chart_target ℂ o)) hU')
  set r : Fin d → ℝ := fun i => ε * ((i.val : ℝ) + 1) / (d + 1)
  have hr : ∀ i, 0 < r i := fun i => by positivity
  have hb : ∀ i, closedBall (c o) (r i) ⊆ c.target ∩ c.symm ⁻¹' U := fun i =>
    (closedBall_subset_closedBall (by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : i.val + 1 ≤ d + 1))
        hε.le)).trans hεs
  refine ⟨fun i => coordCircle o (r i), ⟨fun i => injective_coordCircle (hr i)
      ((hb i).trans inter_subset_left), fun i i' hii => ?_,
    fun i => contMDiff_coordCircle (hr i).le ((hb i).trans inter_subset_left),
    fun i => velocity_coordCircle_ne_zero (hr i) ((hb i).trans inter_subset_left)⟩,
    fun i => contMDiff_coordCircle_top (hr i).le ((hb i).trans inter_subset_left), ?_⟩
  · refine disjoint_left.2 fun y h h' => hii (Fin.ext ?_)
    have e := ((mem_range_coordCircle_iff (hr i) ((hb i).trans inter_subset_left)).1 h).2
    rw [((mem_range_coordCircle_iff (hr i') ((hb i').trans inter_subset_left)).1 h').2] at e
    simp only [r] at e
    field_simp at e
    exact_mod_cast (by linarith : (i.val : ℝ) = i'.val)
  · rintro i _ ⟨z, rfl⟩
    exact (hb i (coordCircle_mem_closedBall o (hr i).le z)).2

variable [CompactSpace S] {k d : ℕ} {a b : Fin d → Circle → S} {w : Fin k → S}

open scoped Classical in
/-- **The Euler measure of a piece** of a pointed family with two pieces or more is its Euler
characteristic, whatever the crossing family. -/
theorem eulerMeasure_indicator_piece (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hγ : INV.IsPointedFamily w a) {j j' : Fin k} (hne : j' ≠ j) :
    eulerMeasure (range ∘ a) (range ∘ b)
        ((connectedComponentIn (⋃ i, range (a i))ᶜ (w j)).indicator fun _ => (1 : ℤ)) =
      AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn (⋃ i, range (a i))ᶜ (w j)) := by
  set K : Set S := ⋃ i, range (a i)
  set T := connectedComponentIn Kᶜ (w j)
  set f : S → ℤ := T.indicator fun _ => 1
  have hK : IsClosed K :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (ha.continuous i)).isClosed
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hTo : IsOpen T := hK.isOpen_compl.connectedComponentIn
  have hTK : T ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hsame : ∀ y ∈ T, ∀ (U : Set S), U ⊆ Kᶜ → connectedComponentIn U y ⊆ T := fun y hy U hU z hz => by
    have := connectedComponentIn_mono y hU hz
    rwa [← connectedComponentIn_eq hy] at this
  have hfr : frontier T ⊆ K := fun y hy => by_contra fun hyK =>
    hy.2 (hTo.interior_eq.symm ▸ INV.closure_connectedComponentIn_inter_subset
      (hγ.notMem j) ⟨hy.1, hyK⟩)
  obtain ⟨b', hb', hsb', hb'U⟩ := exists_small_family (S := S) d
    ((hK.isOpen_compl.connectedComponentIn (x := w j')).mem_nhds
      (mem_connectedComponentIn (hγ.notMem j')))
  have hb'T : ∀ y ∈ T, y ∉ ⋃ i, range (b' i) := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hy' := hb'U i hi
    exact hne (((hγ.component y (hTK hy)).unique
      (connectedComponentIn_eq hy' ▸ mem_connectedComponentIn (hγ.notMem j'))
      (connectedComponentIn_eq hy ▸ mem_connectedComponentIn (hγ.notMem j))))
  have hb'K : ∀ y ∈ K, y ∉ ⋃ i, range (b' i) := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact connectedComponentIn_subset _ _ (hb'U i hi) hy
  have hab' : Crosses a b' := fun i i' s t h => absurd (mem_iUnion.2 ⟨i', t, h.symm⟩ : a i s ∈ ⋃ l, range (b' l))
    (hb'K _ (mem_iUnion.2 ⟨i, s, rfl⟩))
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, -, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  obtain ⟨σ', Z', sgn', -, hσ', hzero', hsgn', hσa', -, -, -, hsum'⟩ :=
    RegionIndex.exists_quarticSection ha hb' hab' hsa hsb'
  have hdir : ∀ p ∈ K, σ p ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ σ' p = r * σ p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨r, hr, e⟩ := hσa i t
    obtain ⟨r', hr', e'⟩ := hσa' i t
    refine ⟨?_, r' / r, div_pos hr' hr, ?_⟩
    · rw [e]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (pow_ne_zero 4 (ha.velocity_ne_zero i t))
    · rw [e, e', Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.2 hr.ne')]
  have hreg : T ∈ regions (range ∘ a) (range ∘ b') := by
    have hsub : T ⊆ offCurves (range ∘ a) (range ∘ b') := fun y hy h =>
      h.elim (hTK hy) (hb'T y hy)
    refine ⟨w j, hsub (mem_connectedComponentIn (hγ.notMem j)), Subset.antisymm
      (hsame _ (mem_connectedComponentIn (hγ.notMem j)) _ fun y hy h => hy (Or.inl h)) ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hγ.notMem j)) hsub
  have hno : cornerCount (range ∘ a) (range ∘ b') T = 0 := by
    have : IsEmpty {p : S // IsCrossing (range ∘ a) (range ∘ b') p} := ⟨fun p => by
      obtain ⟨c, hc⟩ := p.2
      exact hb'K _ hc.mem_lower hc.mem_upper⟩
    simp [FurtherNotions.cornerCount_eq_ncard_crossings, eq_empty_of_isEmpty]
  have hfreg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R := by
    rintro R ⟨q, hq, rfl⟩ s hs
    set R := connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) q
    have hne' : R.Nonempty := ⟨s, hs⟩
    have hin : ∀ u ∈ R, ∀ v ∈ R, u ∈ T → v ∈ T := fun u hu v hv huT =>
      hsame u huT (offCurves (range ∘ a) (range ∘ b)) (fun y hy h => hy (Or.inl h))
        (by rw [← connectedComponentIn_eq hu]; exact hv)
    rw [regionValue, dif_pos hne']
    by_cases h : s ∈ T
    · have h2 := hin s hs _ hne'.some_mem h
      simp [f, h, h2]
    · have h2 : hne'.some ∉ T := fun h' => h (hin _ hne'.some_mem s hs h')
      simp [f, h, h2]
  have hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro q hq (h | h) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    · exact (hdir _ (mem_iUnion.2 ⟨i, t, rfl⟩)).1 ((hzero _).2 hq)
    · obtain ⟨r, hr, e⟩ := hσb i t
      rw [(hzero _).2 hq] at e
      simp [hr.ne', hb.velocity_ne_zero i t, Complex.exp_ne_zero] at e
  have e := IND.sum_mul_eq_four_mul_eulerMeasure hfreg hZ hsum
  have e' : ∑ q ∈ Z, sgn q * f q = ∑ q ∈ Z with q ∈ T, sgn q := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ => by by_cases h : q ∈ T <;> simp [f, h]
  rw [e', sum_sgn_filter_eq hσ hzero hsgn hσ' hzero' hsgn' hK hTo hfr hdir, hsum' T hreg, hno] at e
  push_cast at e
  linarith

end FloerAnalysis.Link
