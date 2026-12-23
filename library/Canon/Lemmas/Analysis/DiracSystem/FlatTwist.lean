/-
Tensoring a metric bundle with a flat metric bundle.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Analysis.DiracSystem.SubCharts
import Canon.Lemmas.Manifold.FlatFrames
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bundles tensored with a flat metric bundle

A metric bundle given by readings in charts and a flat metric bundle given by frames give the
bundle of tuples of vectors, over the charts restricted to the domains of the frames: the
coordinates of a tuple are those of its components in the frame of the chart.

## Main definitions

* `DiracSystem.SectionCharts.twist`: the bundle of tuples.
* `DiracSystem.diagonalCLM`: an endomorphism acting on each component.

## Main results

* `DiracSystem.SectionCharts.reading_twist`: the components of a reading.
* `DiracSystem.SectionCharts.chartDensity_twist`: the density is unchanged.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff Manifold Matrix

noncomputable section

namespace DiracSystem

/-- An endomorphism acting on each component of a tuple. -/
def diagonalCLM (d : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    (F →L[ℝ] F) →L[ℝ] (PiLp 2 (fun _ : Fin d => F) →L[ℝ] PiLp 2 (fun _ : Fin d => F)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => F).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun a => A.comp (PiLp.proj 2 (fun _ : Fin d => F) a))
      map_add' := fun A B => by ext p a; simp
      map_smul' := fun r A => by ext p a; simp }

@[simp]
theorem diagonalCLM_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →L[ℝ] F) (p : PiLp 2 (fun _ : Fin d => F)) (a : Fin d) :
    diagonalCLM d F A p a = A (p a) :=
  rfl

namespace SectionCharts

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [IsManifold I ∞ M] in
/-- The domain of a restricted chart lies in the domain of the frame of its centre. -/
theorem mem_nhds_of_mem_source (K : Manifold.FlatFrames d M) {c x : Manifold.Refined H M K.nhds}
    (hx : x ∈ (extChartAt I c).source) :
    Manifold.Refined.toBase x ∈ K.nhds (Manifold.Refined.toBase c) :=
  ((Manifold.Refined.extChartAt_source c).subset hx).2

/-- **The bundle tensored with a flat bundle**, over the charts inside the domains of the
frames. -/
def twist (X : SectionCharts I M W F) (K : Manifold.FlatFrames d M) :
    SectionCharts I (Manifold.Refined H M K.nhds)
      (fun x => Fin d → W (Manifold.Refined.toBase x)) (PiLp 2 fun _ : Fin d => F) where
  fibre x := Submodule.pi univ fun _ => X.fibre (Manifold.Refined.toBase x)
  coord c x := (WithLp.linearEquiv 2 ℝ (Fin d → F)).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun a => (X.refine K.nhds).coord c x ∘ₗ LinearMap.proj a) ∘ₗ
      K.act (Manifold.Refined.toBase c) (Manifold.Refined.toBase x)
  vector c x := K.unact (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) ∘ₗ
    (LinearMap.pi fun a => (X.refine K.nhds).vector c x ∘ₗ LinearMap.proj a) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin d → F)).toLinearMap
  vector_mem c x hx p := fun b _ => by
    show K.unact _ _ _ b ∈ X.fibre (Manifold.Refined.toBase x)
    rw [K.unact_apply]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ ((X.refine K.nhds).vector_mem c x hx (p a))
  coord_vector c x hx p := by
    refine PiLp.ext fun a => ?_
    show (X.refine K.nhds).coord c x (K.act _ _ (K.unact _ _ _) a) = p a
    rw [K.act_unact (mem_nhds_of_mem_source K hx)]
    exact (X.refine K.nhds).coord_vector c x hx (p a)
  vector_coord c x hx w hw := by
    show K.unact _ _ (fun a => (X.refine K.nhds).vector c x ((X.refine K.nhds).coord c x
      (K.act (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) w a))) = w
    conv_rhs => rw [← K.unact_act (mem_nhds_of_mem_source K hx) w]
    refine congrArg _ (funext fun a => ?_)
    refine (X.refine K.nhds).vector_coord c x hx _ ?_
    show K.act _ _ w a ∈ X.fibre (Manifold.Refined.toBase x)
    rw [K.act_apply]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hw b (mem_univ b))
  inner_coord c e x hc he w hw w' hw' := by
    have key : ∀ c : Manifold.Refined H M K.nhds, x ∈ (extChartAt I c).source →
        ∑ a, ⟪(X.refine K.nhds).coord c x (K.act (Manifold.Refined.toBase c)
            (Manifold.Refined.toBase x) w a),
          (X.refine K.nhds).coord c x (K.act (Manifold.Refined.toBase c)
            (Manifold.Refined.toBase x) w' a)⟫ =
        ∑ b, ⟪(X.refine K.nhds).coord c x (w b), (X.refine K.nhds).coord c x (w' b)⟫ := by
      intro c hc
      simp only [Manifold.FlatFrames.act_apply, map_sum, map_smul, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single b (fun e _ he => ?_) (by simp)]
      · simp only [← mul_assoc, ← Finset.sum_mul]
        rw [show ∑ a, K.change (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) a b *
            K.change (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) a b = 1 from ?_,
          one_mul]
        simpa [Matrix.mul_apply] using congrFun (congrFun (K.transpose_mul _ _
          (mem_nhds_of_mem_source K hc)) b) b
      · simp only [← mul_assoc, ← Finset.sum_mul]
        rw [show ∑ a, K.change (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) a b *
            K.change (Manifold.Refined.toBase c) (Manifold.Refined.toBase x) a e = 0 from ?_,
          zero_mul]
        simpa [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm he)] using congrFun (congrFun
          (K.transpose_mul _ _ (mem_nhds_of_mem_source K hc)) b) e
    refine Eq.trans ?_ ((key c hc).trans (Eq.trans (Finset.sum_congr rfl fun b _ =>
      (X.refine K.nhds).inner_coord c e x hc he _ (hw b (mem_univ b)) _ (hw' b (mem_univ b)))
      (key e he).symm)) |>.trans ?_
    all_goals
      rw [PiLp.inner_apply]
      rfl
  contDiffOn_transition c e f O hO hOe hf := by
    refine (contDiffOn_piLp 2).2 fun a y hy => ?_
    set x : E → M := fun y => Manifold.Refined.toBase ((extChartAt I c).symm y)
    have hxc : x y ∈ K.nhds (Manifold.Refined.toBase c) :=
      mem_nhds_of_mem_source K ((extChartAt I c).map_target (hO hy))
    have hxe : x y ∈ K.nhds (Manifold.Refined.toBase e) := mem_nhds_of_mem_source K (hOe y hy)
    set A := K.change (Manifold.Refined.toBase c) (x y) *
      (K.change (Manifold.Refined.toBase e) (x y))ᵀ
    have hcont : ContinuousWithinAt x O y :=
      (Manifold.Refined.toBase.continuous.comp_continuousOn
        (continuousOn_extChartAt_symm (I := I) c) y (hO hy)).mono hO
    have h : ∀ b, ContDiffWithinAt ℝ ∞ (fun z => A a b • (X.refine K.nhds).coord c
        ((extChartAt I c).symm z) ((X.refine K.nhds).vector e ((extChartAt I c).symm z) (f z b)))
        O y := fun b => ((X.refine K.nhds).contDiffOn_transition c e (fun z => f z b) O hO hOe
      ((contDiffOn_piLp 2).1 hf b) y hy).const_smul (A a b)
    have key : ∀ᶠ z in 𝓝[O] y, K.change (Manifold.Refined.toBase c) (x z) *
        (K.change (Manifold.Refined.toBase e) (x z))ᵀ = A :=
      hcont.eventually (K.eventually_mul_transpose hxc hxe)
    refine (ContDiffWithinAt.sum (s := Finset.univ) fun b _ => h b).congr_of_eventuallyEq
      (key.mono fun z hz => ?_) ?_
    all_goals
      show (X.refine K.nhds).coord c _ (K.act _ _ (K.unact _ _ _) a) = _
      rw [K.act_unact_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]
    · exact congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B a b • _) hz
    · rfl
  density := (X.refine K.nhds).density
  contDiffOn_density := (X.refine K.nhds).contDiffOn_density
  density_pos := (X.refine K.nhds).density_pos

variable (X : SectionCharts I M W F) (K : Manifold.FlatFrames d M)

/-- The components of a reading are the readings of the components. -/
theorem reading_twist (c : Manifold.Refined H M K.nhds) (s : ∀ x, Fin d → W x) (y : E)
    (a : Fin d) :
    (X.twist K).reading c (fun x => s (Manifold.Refined.toBase x)) y a =
      X.reading (Manifold.Refined.toBase c)
        (fun z => K.act (Manifold.Refined.toBase c) z (s z) a) y :=
  rfl

/-- The density in a chart is that of the bundle in the whole chart. -/
theorem chartDensity_twist [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
    [CompactSpace M] (c : Manifold.Refined H M K.nhds) :
    (X.twist K).chartDensity c = X.chartDensity (Manifold.Refined.toBase c) :=
  rfl

end SectionCharts

end DiracSystem

end
