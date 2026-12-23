/-
Positive planes of kernel vectors pass to limits in square mean.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionsIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlaneSign
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GapStability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Positive planes and convergence in square mean

Decaying sections which converge in square mean at each time converge at almost every point of
the manifold along a subsequence, so two evaluations which separate a plane separate the nearby
planes with the same sign of their determinant.  Hence, where the borders by two evaluations frame
and keep their signs, the positive planes are those of the limit.

## Main results

* `FarTopology.InstantonClosed.exists_evalForms_det_tendsto`: the evaluations.
* `FarTopology.InstantonClosed.eventually_isPositivePlane_iff`: positive planes near a limit.
-/

open Set Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A₀ : Form M} {hA : IsConnection A₀}

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The values of a pair are at most the square root of its square. -/
theorem norm_sq_le_pairInner_self (v : Pair M) (x : M) :
    ‖v.1 x‖ ^ 2 ≤ pairInner v v x ∧ ∀ a, ‖v.2 a x‖ ^ 2 ≤ pairInner v v x := by
  have h : pairInner v v x = ‖v.1 x‖ ^ 2 + ∑ a, ‖v.2 a x‖ ^ 2 := by simp [pairInner]
  rw [h]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => sq_nonneg _), fun a =>
    (Finset.single_le_sum (f := fun a => ‖v.2 a x‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The square of the fields of a section is the integral of the square of its pairs. -/
theorem norm_boundedFields_apply_sq (u : sectionsSubmodule e) (t : ℝ) :
    ‖boundedFields hA u t‖ ^ 2 = ∫ x, pairInner ((u : PairPath M) t) ((u : PairPath M) t) x
      ∂Manifold.frameVolume e.toFun := by
  show ‖((smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ t : PairFields e) :
    Completion (PairFields e))‖ ^ 2 = _
  rw [Completion.norm_coe, ← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner,
    toPair_smoothField]

/-- Sections which converge in square mean converge almost everywhere at a given time, along a
subsequence. -/
theorem exists_subseq_ae_tendsto {w : ℕ → sectionsSubmodule e} {w₀ : sectionsSubmodule e}
    (hw : Tendsto (fun n => boundedFields hA (w n)) atTop (𝓝 (boundedFields hA w₀))) (t : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂Manifold.frameVolume e.toFun,
      Tendsto (fun n => (((w (φ n) : PairPath M) t).1 x, fun a => ((w (φ n) : PairPath M) t).2 a x))
        atTop (𝓝 (((w₀ : PairPath M) t).1 x, fun a => ((w₀ : PairPath M) t).2 a x)) := by
  set g : ℕ → M → ℝ := fun n =>
    pairInner (((w n - w₀ : sectionsSubmodule e) : PairPath M) t)
      (((w n - w₀ : sectionsSubmodule e) : PairPath M) t)
  have hg : ∀ n, Integrable (g n) (Manifold.frameVolume e.toFun) ∧ ∀ x, 0 ≤ g n x := fun n =>
    ⟨integrable_pairInner_self (isSmoothPair_slice (sectionsSubmodule_le_smoothPaths
      (w n - w₀).2) t), fun x => (sq_nonneg _).trans (norm_sq_le_pairInner_self _ x).1⟩
  have hlim : Tendsto (fun n => ∫ x, g n x ∂Manifold.frameVolume e.toFun) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg (hg n).2) (fun n => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw).pow 2)
    rw [← norm_boundedFields_apply_sq (hA := hA), map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm _ t) 2
  have hmeas : TendstoInMeasure (Manifold.frameVolume e.toFun) g atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (hg n).1.aestronglyMeasurable) aestronglyMeasurable_const ?_
    refine Tendsto.congr (fun n => ?_) (by simpa using ENNReal.tendsto_ofReal hlim)
    rw [show (g n - fun _ => (0 : ℝ)) = g n from funext fun x => sub_zero _,
      eLpNorm_one_eq_lintegral_enorm,
      ofReal_integral_eq_lintegral_ofReal (hg n).1 (ae_of_all _ (hg n).2)]
    exact lintegral_congr fun x => (Real.enorm_of_nonneg ((hg n).2 x)).symm
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨φ, hφ, hae.mono fun x hx => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (Real.sqrt_zero ▸ hx.sqrt : Tendsto (fun n => √(g (φ n) x)) atTop (𝓝 0))
  obtain ⟨h1, h2⟩ :=
    norm_sq_le_pairInner_self (((w (φ n) - w₀ : sectionsSubmodule e) : PairPath M) t) x
  rw [Prod.norm_def]
  exact max_le (Real.le_sqrt_of_sq_le h1)
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => Real.le_sqrt_of_sq_le (h2 a))

/-- **Evaluations which separate a plane and, along a subsequence, the nearby ones**: two
evaluations with determinants converging to one which does not vanish. -/
theorem exists_evalForms_det_tendsto {u v : ℕ → sectionsSubmodule e}
    {u₀ v₀ : sectionsSubmodule e}
    (hu : Tendsto (fun n => boundedFields hA (u n)) atTop (𝓝 (boundedFields hA u₀)))
    (hv : Tendsto (fun n => boundedFields hA (v n)) atTop (𝓝 (boundedFields hA v₀)))
    (hind : LinearIndependent ℝ ![u₀, v₀]) :
    ∃ q : Fin 2 → PairPath M → ℝ, (∀ i, q i ∈ evalForms M) ∧
      q 0 u₀ * q 1 v₀ - q 1 u₀ * q 0 v₀ ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => q 0 (u (φ n)) * q 1 (v (φ n)) - q 1 (u (φ n)) * q 0 (v (φ n))) atTop
          (𝓝 (q 0 u₀ * q 1 v₀ - q 1 u₀ * q 0 v₀)) := by
  obtain ⟨q₀, hq₀, hpos₀⟩ := exists_evalForms_pos (u := (u₀ : PairPath M)) fun h =>
    hind.ne_zero 0 (Subtype.ext h)
  set r := q₀ v₀ / q₀ u₀
  obtain ⟨q₁, hq₁, hpos₁⟩ := exists_evalForms_pos (u := ((v₀ - r • u₀ : sectionsSubmodule e) :
      PairPath M)) fun h => by
    obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 hind (-r) 1 (by
      rw [neg_smul, one_smul, neg_add_eq_sub]; exact Subtype.ext h)
    exact one_ne_zero ((LinearIndependent.pair_iff.1 hind (-r) 1 (by
      rw [neg_smul, one_smul, neg_add_eq_sub]; exact Subtype.ext h)).2)
  have hdet₀ : q₀ u₀ * q₁ v₀ - q₁ u₀ * q₀ v₀ ≠ 0 := by
    have hl := isLinearMap_evalForms (sectionsSubmodule e) hq₁
    rw [hl.map_sub v₀ (r • u₀), hl.map_smul] at hpos₁
    rw [show q₀ u₀ * q₁ v₀ - q₁ u₀ * q₀ v₀ = q₀ u₀ * (q₁ v₀ - r • q₁ u₀) by
      simp only [r, smul_eq_mul]; field_simp]
    exact (mul_pos hpos₀ hpos₁).ne'
  obtain ⟨p₀, w₀, rfl⟩ := hq₀
  obtain ⟨p₁, w₁, rfl⟩ := hq₁
  set val : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) → ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) → ℝ := fun w z =>
    ⟪z.1, w.1⟫ + ∑ a, ⟪z.2 a, w.2 a⟫
  have hval : ∀ w, Continuous (val w) := fun w => (continuous_fst.inner continuous_const).add
    (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_snd).inner continuous_const)
  have hslice : ∀ (w : sectionsSubmodule e) s, Continuous fun x =>
      (((w : PairPath M) s).1 x, fun a => ((w : PairPath M) s).2 a x) := fun w s => by
    obtain ⟨⟨hs, -⟩, -⟩ := w.2
    exact (contMDiff_slice hs.1 s).continuous.prodMk
      (continuous_pi fun a => (contMDiff_slice (hs.2 a) s).continuous)
  set ev : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) → ℝ → sectionsSubmodule e → M → ℝ := fun w s z x =>
    val w (((z : PairPath M) s).1 x, fun a => ((z : PairPath M) s).2 a x)
  have hev : ∀ w s z, Continuous (ev w s z) := fun w s z => (hval w).comp (hslice z s)
  set F : M × M → ℝ := fun x => ev w₀ p₀.1 u₀ x.1 * ev w₁ p₁.1 v₀ x.2 -
    ev w₁ p₁.1 u₀ x.2 * ev w₀ p₀.1 v₀ x.1
  have hF : Continuous F := (((hev _ _ _).comp continuous_fst).mul ((hev _ _ _).comp
    continuous_snd)).sub (((hev _ _ _).comp continuous_snd).mul ((hev _ _ _).comp continuous_fst))
  obtain ⟨φ₁, hφ₁, hae₁⟩ := exists_subseq_ae_tendsto hu p₀.1
  obtain ⟨φ₂, hφ₂, hae₂⟩ := exists_subseq_ae_tendsto (hv.comp hφ₁.tendsto_atTop) p₀.1
  obtain ⟨φ₃, hφ₃, hae₃⟩ :=
    exists_subseq_ae_tendsto (hu.comp (hφ₁.comp hφ₂).tendsto_atTop) p₁.1
  obtain ⟨φ₄, hφ₄, hae₄⟩ :=
    exists_subseq_ae_tendsto (hv.comp ((hφ₁.comp hφ₂).comp hφ₃).tendsto_atTop) p₁.1
  set φ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hae := ((hae₁.and hae₂).and hae₃).and hae₄
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hd := Measure.dense_of_ae hae
  obtain ⟨⟨x, y⟩, hne, hx, hy⟩ := (hd.prod hd).inter_open_nonempty {z | F z ≠ 0}
    (isOpen_ne_fun hF continuous_const) ⟨(p₀.2, p₁.2), hdet₀⟩
  refine ⟨![fun z => ⟪(z p₀.1).1 x, w₀.1⟫ + ∑ a, ⟪(z p₀.1).2 a x, w₀.2 a⟫,
    fun z => ⟪(z p₁.1).1 y, w₁.1⟫ + ∑ a, ⟪(z p₁.1).2 a y, w₁.2 a⟫], fun i => ?_, hne, φ, hφ, ?_⟩
  · fin_cases i
    · exact ⟨(p₀.1, x), w₀, rfl⟩
    · exact ⟨(p₁.1, y), w₁, rfl⟩
  · obtain ⟨⟨⟨hxu₁, hxv₁⟩, -⟩, -⟩ := hx
    obtain ⟨⟨-, hyu₁⟩, hyv⟩ := hy
    have hxu := hxu₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
    have hxv := hxv₁.comp (hφ₃.comp hφ₄).tendsto_atTop
    have hyu := hyu₁.comp hφ₄.tendsto_atTop
    have h₁ : Tendsto (fun n => ev w₀ p₀.1 (u (φ n)) x) atTop (𝓝 (ev w₀ p₀.1 u₀ x)) :=
      ((hval w₀).tendsto _).comp hxu
    have h₂ : Tendsto (fun n => ev w₁ p₁.1 (v (φ n)) y) atTop (𝓝 (ev w₁ p₁.1 v₀ y)) :=
      ((hval w₁).tendsto _).comp hyv
    have h₃ : Tendsto (fun n => ev w₁ p₁.1 (u (φ n)) y) atTop (𝓝 (ev w₁ p₁.1 u₀ y)) :=
      ((hval w₁).tendsto _).comp hyu
    have h₄ : Tendsto (fun n => ev w₀ p₀.1 (v (φ n)) x) atTop (𝓝 (ev w₀ p₀.1 v₀ x)) :=
      ((hval w₀).tendsto _).comp hxv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (h₁.mul h₂).sub (h₃.mul h₄)

variable {L₀ : ℝ → Pair M → Pair M} {fα fβ fβ' : Border (PairPath M) (PairPath M)}

/-- **Positive planes near a limit in square mean.**  If the borders by two evaluations frame
wherever they separate the planes, and such a border keeps near the limit the sign it has there,
then near the limit the planes are positive exactly when the limit plane is. -/
theorem eventually_isPositivePlane_iff {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → ℝ → Pair M → Pair M} (hsw₀ : IsSwitchable e L₀ fα fβ)
    (hsw : ∀ᶠ n in l, IsSwitchable e (L n) fα fβ') {u v : ι → sectionsSubmodule e}
    {u₀ v₀ : sectionsSubmodule e}
    (hu : Tendsto (fun n => boundedFields hA (u n)) l (𝓝 (boundedFields hA u₀)))
    (hv : Tendsto (fun n => boundedFields hA (v n)) l (𝓝 (boundedFields hA v₀)))
    (hind : LinearIndependent ℝ ![u₀, v₀]) (hu₀ : pathOperator L₀ (fun _ => 0) u₀ = 0)
    (hv₀ : pathOperator L₀ (fun _ => 0) v₀ = 0)
    (hker : ∀ᶠ n in l, pathOperator (L n) (fun _ => 0) (u n) = 0 ∧
      pathOperator (L n) (fun _ => 0) (v n) = 0)
    (hfr₀ : ∀ q : Fin 2 → PairPath M → ℝ, (∀ i, q i ∈ evalForms M) →
      q 0 u₀ * q 1 v₀ - q 1 u₀ * q 0 v₀ ≠ 0 →
        IsPathFraming e L₀ ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩)
    (hfr : ∀ᶠ n in l, ∀ q : Fin 2 → PairPath M → ℝ, (∀ i, q i ∈ evalForms M) →
      q 0 (u n) * q 1 (v n) - q 1 (u n) * q 0 (v n) ≠ 0 →
        IsPathFraming e (L n) ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩)
    (hsign : ∀ (b : Border (PairPath M) (PairPath M)) (s : ℤ), IsPathFraming e L₀ b →
      IsPathSign e L₀ b fα fβ s →
        ∀ᶠ n in l, IsPathFraming e (L n) b → IsPathSign e (L n) b fα fβ' s) :
    ∀ᶠ n in l, (IsPositivePlane e (L n) fα fβ' (u n) (v n) ↔
      IsPositivePlane e L₀ fα fβ u₀ v₀) := by
  by_contra hne
  obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  obtain ⟨q, hq, hd₀, φ, hφ, hlim⟩ :=
    exists_evalForms_det_tendsto (hu.comp hns) (hv.comp hns) hind
  set b : Border (PairPath M) (PairPath M) := ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩
  have hb₀ := hfr₀ q hq hd₀
  obtain ⟨s, -, hs⟩ := hsw₀.exists_isPathSign hb₀
  set d₀ := q 0 u₀ * q 1 v₀ - q 1 u₀ * q 0 v₀
  have hto := hns.comp hφ.tendsto_atTop
  obtain ⟨n, ⟨hd, hdd⟩, hn, hk, hf, hs'⟩ := (((hlim.eventually (eventually_ne_nhds hd₀)).and
    ((hlim.mul_const d₀).eventually (lt_mem_nhds (mul_self_pos.2 hd₀)))).and
    ((hto.eventually hsw).and ((hto.eventually hker).and ((hto.eventually hfr).and
      (hto.eventually (hsign b s hb₀ hs)))))).exists
  have hb := hf q hq hd
  have hso : ∀ w : sectionsSubmodule e, (w : PairPath M) ∈ orientationSubmodule e := fun w =>
    sectionsSubmodule_le_orientationSubmodule w.2
  have hindn : LinearIndependent ℝ ![u (ns (φ n)), v (ns (φ n))] :=
    LinearIndependent.pair_iff.2 fun a c hac => by
      have hz : ∀ i, a * q i (u (ns (φ n))) + c * q i (v (ns (φ n))) = 0 := fun i => by
        have hl := isLinearMap_evalForms (sectionsSubmodule e) (hq i)
        have h := congrArg (fun w : sectionsSubmodule e => q i (w : PairPath M)) hac
        rwa [hl.map_add, hl.map_smul, hl.map_smul, hl.map_zero] at h
      exact ⟨mul_right_cancel₀ hd (by
          linear_combination q 1 (v (ns (φ n))) * hz 0 - q 0 (v (ns (φ n))) * hz 1),
        mul_right_cancel₀ hd (by
          linear_combination q 0 (u (ns (φ n))) * hz 1 - q 1 (u (ns (φ n))) * hz 0)⟩
  have hcoe : ∀ {w z : sectionsSubmodule e}, LinearIndependent ℝ ![w, z] →
      LinearIndependent ℝ ![(w : PairPath M), (z : PairPath M)] := fun h =>
    LinearIndependent.pair_iff.2 fun a c hac =>
      LinearIndependent.pair_iff.1 h a c (Subtype.ext hac)
  refine hbad (φ n) ?_
  simp only [Function.comp_apply] at hn hk hb hs' hd hdd hindn
  rw [hn.isPositivePlane_iff hb rfl rfl (hs' hb) (hso _) (hso _) hk.1 hk.2 (hcoe hindn),
    hsw₀.isPositivePlane_iff hb₀ rfl rfl hs (hso _) (hso _) hu₀ hv₀ (hcoe hind)]
  show (0 < (s : ℝ) * (q 0 (u (ns (φ n))) * q 1 (v (ns (φ n))) -
      q 1 (u (ns (φ n))) * q 0 (v (ns (φ n))))) ↔ 0 < (s : ℝ) * d₀
  constructor <;> intro h
  · refine pos_of_mul_pos_left ?_ (mul_self_nonneg
      (q 0 (u (ns (φ n))) * q 1 (v (ns (φ n))) - q 1 (u (ns (φ n))) * q 0 (v (ns (φ n)))))
    exact (mul_pos h hdd).trans_eq (by ring)
  · exact pos_of_mul_pos_left ((mul_pos h hdd).trans_eq (by ring)) (mul_self_nonneg d₀)

end FarTopology.InstantonClosed

end
