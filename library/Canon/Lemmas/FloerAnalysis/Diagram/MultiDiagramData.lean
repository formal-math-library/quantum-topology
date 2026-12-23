/-
Analytic data of a multi-diagram, and the zero paths at the vertices of a triangle.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Data of a multi-diagram

As no point lies on three families, finitely many points meet every region of all the circles, and
an open set about the diagonal and their divisors avoids all the tori.  Zero
paths at the vertices belong to no family of nearly symmetric structures over a triangle, so
nothing holds for generic such families.

## Main results

* `FloerAnalysis.nonempty_multiAnalyticData`: every multi-diagram has data.
* `FloerAnalysis.not_holdsForGenericTriangleFamily_zero`: nothing holds with zero paths.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- Every multi-diagram has data. -/
theorem nonempty_multiAnalyticData {n : ℕ} (D : MultiDiagram n) :
    Nonempty (MultiAnalyticData D) := by
  set C := ⋃ i, ⋃ c, range (D.curve i c) with hC
  have hclosed : ∀ i, IsClosed (⋃ c, range (D.curve i c)) := fun i => isClosed_iUnion_of_finite
    fun c => (isCompact_range ((D.isCurveFamily_curve i).continuous c)).isClosed
  have hlocal : ∀ p : D.Surface, ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set D.Surface,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ U \ C ⊆ ⋃ σ, P σ := fun p => by
    obtain ⟨i, j, hij, hothers⟩ : ∃ i j, i ≠ j ∧
        ∀ l, l ≠ i → l ≠ j → p ∉ ⋃ c, range (D.curve l c) := by
      have hn : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 D.two_le
      by_cases h : ∃ i, p ∈ ⋃ c, range (D.curve i c)
      · obtain ⟨i, hi⟩ := h
        by_cases h' : ∃ j, j ≠ i ∧ p ∈ ⋃ c, range (D.curve j c)
        · obtain ⟨j, hji, hj⟩ := h'
          refine ⟨i, j, hji.symm, fun l hli hlj hl => ?_⟩
          obtain ⟨a, ha⟩ := mem_iUnion.1 hi
          obtain ⟨b, hb⟩ := mem_iUnion.1 hj
          obtain ⟨c, hc⟩ := mem_iUnion.1 hl
          exact (D.no_triple_point i j l hji.symm hlj.symm hli.symm a b c).le ⟨⟨ha, hb⟩, hc⟩
        · obtain ⟨j, hj⟩ := exists_ne i
          exact ⟨i, j, hj.symm, fun l hli _ hl => h' ⟨l, hli, hl⟩⟩
      · obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
        exact ⟨i, j, hij, fun l _ _ hl => h ⟨l, hl⟩⟩
    refine Diag.exists_preconnected_cover_of_eventually (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.transverse i j hij) ?_
    have hev : ∀ᶠ x in 𝓝 p, ∀ l, l ≠ i → l ≠ j → x ∉ ⋃ c, range (D.curve l c) := by
      refine Filter.eventually_all.2 fun l => ?_
      by_cases hl : l ≠ i ∧ l ≠ j
      · filter_upwards [(hclosed l).isOpen_compl.mem_nhds (hothers l hl.1 hl.2)]
          with x hx _ _ using hx
      · exact Filter.Eventually.of_forall fun x h h' => absurd ⟨h, h'⟩ hl
    filter_upwards [hev] with x hx hxC
    obtain ⟨l, hl⟩ := mem_iUnion.1 hxC
    by_cases hli : l = i
    · exact Or.inl (hli ▸ hl)
    by_cases hlj : l = j
    · exact Or.inr (hlj ▸ hl)
    exact absurd hl (hx l hli hlj)
  obtain ⟨B, hB, hWB, hoff, hmeet⟩ := Diag.exists_finite_meets_compl (W := range D.w) hlocal
    (finite_range D.w) (disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact D.w_notMem m i hi))
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := D.Surface)
  have hB' : ∀ i k, Disjoint B (range (D.curve i k)) := fun i k =>
    hoff.mono_right fun x hx => mem_iUnion₂.2 ⟨i, k, hx⟩
  have hsep : ∀ i, ∃ V : Set (SymmetricProductSpace D.Surface D.d),
      (∃ J, IsNearlySymmetric (range ∘ D.curve i) (range ∘ D.curve i) B V g J) ∧
      Disjoint (closure V) (torus (range ∘ D.curve i) ∪ torus (range ∘ D.curve i)) := fun i =>
    exists_isNearlySymmetric_disjoint_closure
      (fun k => (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed)
      (fun k => (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed)
      (D.curve_disjoint i) (D.curve_disjoint i) hB
      (disjoint_iUnion_right.2 fun k => disjoint_union_right.2 ⟨hB' i k, hB' i k⟩) g hg
  choose V hJ hdis using hsep
  have hdis' : ∀ i, Disjoint (closure (⋂ l, V l)) (torus (range ∘ D.curve i)) := fun i =>
    ((hdis i).mono_left (closure_mono (iInter_subset V i))).mono_right subset_union_left
  have hdiag : ∀ l, SymmetricProductSpace.mk ''
      {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ V l := fun l => by
    obtain ⟨-, ⟨-, -, -, h, -⟩, -⟩ := hJ l
    exact h
  refine ⟨⟨B, ⋂ l, V l, g, ⟨_, fun i j => ⟨⟨hB,
    disjoint_iUnion_right.2 fun k => disjoint_union_right.2 ⟨hB' i k, hB' j k⟩,
    isOpen_iInter_of_finite fun l => ?_, subset_iInter hdiag, subset_iInter fun l => ?_,
    disjoint_union_right.2 ⟨(hdis' i).mono_left subset_closure,
      (hdis' j).mono_left subset_closure⟩, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I (subset_iInter hdiag) g⟩⟩,
    hmeet, fun m => hWB (mem_range_self m), hdis'⟩⟩
  · obtain ⟨-, ⟨-, -, h, -⟩, -⟩ := hJ l
    exact h
  · obtain ⟨-, ⟨-, -, -, -, h, -⟩, -⟩ := hJ l
    exact h

/-- With zero paths at the vertices no property holds for generic families over a triangle. -/
theorem not_holdsForGenericTriangleFamily_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : 0 < d)
    (a b c : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : _ → Prop) :
    ¬ HoldsForGenericTriangleFamily a b c B V g (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) P := by
  intro h
  obtain ⟨⟨J, -, hsym, hin, -, -⟩, -⟩ := h 1 le_rfl
  have hexp : Real.exp Real.pi < 160 := by
    have h1 : Real.exp Real.pi ≤ Real.exp 5 :=
      Real.exp_le_exp.2 (by linarith [Real.pi_le_four])
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 2.75 := Real.exp_one_lt_d9.trans (by norm_num)
    have := pow_lt_pow_left₀ he (Real.exp_pos 1).le (n := 5) (by norm_num)
    norm_num at this
    linarith
  set z : ℂ := -((99 / 100 : ℝ) * Complex.I) with hz
  have hz1 : z ∈ puncturedTriangle := by
    refine ⟨mem_closedBall_zero_iff.2 (by simp [hz]; norm_num), ?_⟩
    simp [hz, Complex.ext_iff]
    norm_num
  have e1 : 1 - Complex.I * z = ((1 / 100 : ℝ) : ℂ) := by
    rw [hz]; apply Complex.ext <;> simp; norm_num
  have e2 : 1 + Complex.I * z = ((199 / 100 : ℝ) : ℂ) := by
    rw [hz]; apply Complex.ext <;> simp; norm_num
  have hz2 : z ∈ incomingEnd 1 := by
    show Real.exp (Real.pi * 1) * _ < _
    rw [e1, e2, Complex.norm_real, Complex.norm_real, mul_one]
    norm_num
    linarith
  obtain ⟨⟨-, ⟨hJ, -⟩, -⟩, -⟩ := hsym z hz1
  let p : SymmetricProductSpace S d := SymmetricProductSpace.mk fun _ => Classical.arbitrary S
  let v : Fin d → ℂ := fun _ => 1
  have h0 := hJ 0 (left_mem_Icc.2 zero_le_one) p v
  rw [hin z hz1 hz2] at h0
  have h1 : (0 : Fin d → ℂ) = -v := h0
  have h2 := congrFun h1 ⟨0, hd⟩
  simp [v] at h2

end FloerAnalysis

end
