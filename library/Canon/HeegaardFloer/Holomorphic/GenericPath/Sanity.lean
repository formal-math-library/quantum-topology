/-
Tests for generic paths of nearly symmetric almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple.Sanity
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct.Sanity
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ConjugatePath
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Canon.Lemmas.HeegaardFloer.TorusShear
import Canon.Lemmas.HeegaardFloer.TorusShearFamily
import Canon.Lemmas.HeegaardFloer.TwoChartPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic
import Canon.Lemmas.ComplementaryLemmas.GenericPath.Decay

/-!
# Tests for generic paths

The `C^∞` topology of the paths of endomorphisms of the tangent spaces, and of the fields as
constant paths: the derivatives of the coefficients depend continuously on the path; only the
structures `J_s` with `0 ≤ s ≤ 1` matter; uniform convergence of the coefficients is not enough,
and convergence is uniform on compact sets only; the paths `φ(s) · id` on the line tend to zero
exactly when all the derivatives of `φ` do so uniformly; on a manifold with two charts it is
convergence of the tensor fields, whatever the preferred charts; a point of the boundary counts like
any other.

Generic paths: on a dense countable intersection of open sets of the space of the paths all of
whose structures are nearly symmetric; the paths with all structures in an open `U` form an open
subset, so that what holds for a generic path holds for a generic path contained in any open
`U`, and not conversely: on the closed torus with its meridian, longitude and one marked point,
the diagram of genus one of the three-sphere, being contained in a small neighbourhood of the
complex structure does not hold for a generic path.  There a generic path differs from the
complex structure at the crossing, also inside any neighbourhood, has an irrational coefficient
there, which no open dense set of paths has, and is equal to the complex structure where it is
prescribed.  Further examples on the plane and its symmetric square.

`AnalyticDiagram.HoldsForGenericPath` is the same notion for the paths near the complex structure.
On a Heegaard diagram the moduli spaces of countably many classes of disks, each with a property for
a generic path, have it all at once, for a dense set of paths.
-/

namespace HeegaardFloer
namespace GenericPathSanity

open scoped Manifold ContDiff Topology

/-! ### The topology of the paths -/

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

/-- In a chart, every partial derivative of the coefficients of a path, at a point of `[0, 1]`
times the chart, depends continuously on the path. -/
theorem continuous_iteratedFDerivWithin_pathInChart (x₀ : X) (k : ℕ) {p : ℝ × E}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) :
    Continuous (fun J : EndomorphismPath I X =>
      iteratedFDerivWithin ℝ k (pathInChart I J x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) p) := by
  have h1 : Continuous (fun J : EndomorphismPath I X =>
      UniformOnFun.ofFun
        {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
        (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))) :=
    continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := k) continuous_induced_dom)
  have h2 := (UniformOnFun.uniformContinuous_eval_of_mem (β := ContinuousMultilinearMap ℝ
    (fun _ : Fin k => ℝ × E) (E →L[ℝ] E))
    (𝔖 := {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target})
    (Set.mem_singleton p) ⟨isCompact_singleton, Set.singleton_subset_iff.mpr hp⟩).continuous
  exact h2.comp h1

/-- In a chart, the coefficients of a path at a point of `[0, 1]` times the chart depend
continuously on the path. -/
theorem continuous_pathInChart (x₀ : X) {p : ℝ × E}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) :
    Continuous (fun J : EndomorphismPath I X => pathInChart I J x₀ p) := by
  have h := continuous_iteratedFDerivWithin_pathInChart I x₀ 0 hp
  have h2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × E)
      (E →L[ℝ] E) => m 0) := continuous_eval_const 0
  exact (h2.comp h).congr fun J => iteratedFDerivWithin_zero_apply 0

/-- Convergence in the `C^∞` topology is uniform on compact sets.  In a chart, for a compact
subset `K` of `[0, 1]` times the chart, an order `k` and `ε > 0`, the paths whose partial
derivatives of order `k` of the coefficients are within `ε` of those of `J₀` at all the points
of `K` form a neighbourhood of `J₀`. -/
theorem setOf_forall_dist_iteratedFDerivWithin_lt_mem_nhds (x₀ : X) (k : ℕ)
    (J₀ : EndomorphismPath I X) {K : Set (ℝ × E)} (hK : IsCompact K)
    (hKS : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) {ε : ℝ} (hε : 0 < ε) :
    {J : EndomorphismPath I X | ∀ p ∈ K,
      dist (iteratedFDerivWithin ℝ k (pathInChart I J₀ x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) p)
        (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) p) < ε} ∈ 𝓝 J₀ := by
  have h1 : Continuous (fun J : EndomorphismPath I X =>
      UniformOnFun.ofFun
        {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
        (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))) :=
    continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := k) continuous_induced_dom)
  have hmem : K ∈ {K : Set (ℝ × E) |
      IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target} := ⟨hK, hKS⟩
  exact h1.continuousAt (UniformOnFun.gen_mem_nhds _ _ _ hmem (Metric.dist_mem_uniformity hε))

/-- Convergence in the `C^∞` topology: a family of paths tends to a path exactly when, in the
chart at every point and for every `k`, the partial derivatives of order `k` of its coefficients
converge uniformly on every compact subset of `[0, 1]` times the chart. -/
theorem tendsto_nhds_iff_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → EndomorphismPath I X} {J : EndomorphismPath I X} :
    Filter.Tendsto F l (𝓝 J) ↔ ∀ (x₀ : X) (k : ℕ) (K : Set (ℝ × E)), IsCompact K →
      K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target →
      TendstoUniformlyOn
        (fun i => iteratedFDerivWithin ℝ k (pathInChart I (F i) x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
          (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target)) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ k => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

/-- Only the structures `J_s` with `0 ≤ s ≤ 1` matter: two paths that agree for these `s` cannot
be told apart by the topology. -/
theorem inseparable_of_eqOn {J J' : EndomorphismPath I X}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = J' s) : Inseparable J J' := by
  have hsp : ∀ (x₀ : X) (k : ℕ) (J J' : EndomorphismPath I X),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, J s = J' s) →
      (UniformOnFun.ofFun
          {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
          (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))) ⤳
        (UniformOnFun.ofFun
          {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
          (iteratedFDerivWithin ℝ k (pathInChart I J' x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))) := by
    intro x₀ k J J' h
    have heq : Set.EqOn (pathInChart I J x₀) (pathInChart I J' x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) := by
      intro p hp
      unfold pathInChart
      rw [h p.1 hp.1]
    rw [specializes_iff_pure]
    have ht : Filter.Tendsto (fun _ : Unit => UniformOnFun.ofFun
          {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
          (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target))) (pure ())
        (𝓝 (UniformOnFun.ofFun
          {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
          (iteratedFDerivWithin ℝ k (pathInChart I J' x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target)))) := by
      rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
      intro K hK u hu
      rw [Filter.eventually_pure]
      intro z hz
      have hz' : iteratedFDerivWithin ℝ k (pathInChart I J x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) z =
          iteratedFDerivWithin ℝ k (pathInChart I J' x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) z :=
        iteratedFDerivWithin_congr heq (hK.2 hz) k
      show (iteratedFDerivWithin ℝ k (pathInChart I J' x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) z,
          iteratedFDerivWithin ℝ k (pathInChart I J x₀)
            (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target) z) ∈ u
      rw [hz']
      exact refl_mem_uniformity hu
    exact Filter.le_def.mpr fun s hs => Filter.mem_pure.mpr (Filter.tendsto_pure_left.mp ht s hs)
  unfold Inseparable
  simp only [nhds_iInf, nhds_induced]
  congr 1
  funext x₀
  congr 1
  funext k
  rw [Inseparable.nhds_eq (inseparable_iff_specializes_and.mpr
    ⟨hsp x₀ k J J' h, hsp x₀ k J' J fun s hs => (h s hs).symm⟩)]

/-- At the centre of a chart, which may be a point of the boundary of the manifold, the coefficients
of a path are its values. -/
theorem pathInChart_self [IsManifold I 1 X] (J : EndomorphismPath I X) (x : X) (s : ℝ) :
    pathInChart I J x (s, extChartAt I x x) = J s x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (extChartAt I x x) v = v :=
    DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := I)) v
  have e' : ∀ w : E, mfderiv I 𝓘(ℝ, E) (extChartAt I x) x w = w :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := I))
  change mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm (extChartAt I x x))
    (J s ((extChartAt I x).symm (extChartAt I x x))
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (extChartAt I x x) v)) = J s x v
  rw [e, extChartAt_to_inv]
  exact e' _

/-- So the coefficient of a field at the end of the half-line is its value there. -/
theorem pathInChart_halfLine (J : EndomorphismPath (𝓡∂ 1) (EuclideanHalfSpace 1)) (s : ℝ) :
    pathInChart (𝓡∂ 1) J 0 (s, 0) = J s 0 :=
  pathInChart_self (𝓡∂ 1) J 0 s

end Topology

section SelfModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The coefficients of a path in a chart are its values carried to the chart by the derivatives
of the chart and of its inverse. -/
theorem pathInChart_eq_coefficients (J : EndomorphismPath 𝓘(ℝ, E) X) (x₀ : X) :
    pathInChart 𝓘(ℝ, E) J x₀ = PathCoefficients.coefficients J x₀ := by
  funext p
  simp only [pathInChart, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The structure `J_s` at a point depends continuously on the path `J`, for `0 ≤ s ≤ 1`. -/
theorem continuous_apply_point {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    Continuous (fun J : EndomorphismPath 𝓘(ℝ, E) X => (J s x : E →L[ℝ] E)) :=
  (continuous_pathInChart 𝓘(ℝ, E) x (p := (s, extChartAt 𝓘(ℝ, E) x x))
    ⟨hs, mem_extChartAt_target x⟩).congr fun J => (congrFun (pathInChart_eq_coefficients J x)
      _).trans (PathCoefficients.coefficients_self J s x)

/-- A field is close to another only when their values at every point are close. -/
theorem continuous_field_apply (x : X) :
    Continuous (fun F : EndomorphismField 𝓘(ℝ, E) X => (F x : E →L[ℝ] E)) :=
  have hc : Continuous[smoothFieldTopology 𝓘(ℝ, E), smoothPathTopology 𝓘(ℝ, E)]
      fun F : EndomorphismField 𝓘(ℝ, E) X => ((fun _ => F) : EndomorphismPath 𝓘(ℝ, E) X) :=
    continuous_induced_dom
  Continuous.comp (g := fun J : EndomorphismPath 𝓘(ℝ, E) X => (J 0 x : E →L[ℝ] E))
    (continuous_apply_point (s := 0) ⟨le_rfl, zero_le_one⟩ x) hc

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The perturbations `J + t A + t² B` of a path tend to it when `t` tends to zero, when the
coefficients of `J`, `A` and `B` are smooth in every chart. -/
theorem tendsto_add_smul {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Filter.Tendsto t l (𝓝 0))
    {J A B : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ x₀, ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) J x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hA : ∀ x₀, ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) A x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hB : ∀ x₀, ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) B x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    Filter.Tendsto (β := EndomorphismPath 𝓘(ℝ, E) X)
      (fun i => fun s x => J s x + t i • A s x + t i ^ 2 • B s x) l (𝓝 J) := by
  refine (tendsto_nhds_iff_tendstoUniformlyOn 𝓘(ℝ, E)).2 fun x₀ k K hK hKs => ?_
  have hc : ∀ (J A B : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (a b : ℝ), PathCoefficients.coefficients (fun s x => J s x + a • A s x + b • B s x) x₀ =
        PathCoefficients.coefficients J x₀ + a • PathCoefficients.coefficients A x₀ +
          b • PathCoefficients.coefficients B x₀ := fun J A B a b => by
    rw [PathCoefficients.coefficients_add_smul (fun s x => J s x + a • A s x) B,
      PathCoefficients.coefficients_add_smul J A]
  have h : ∀ i, pathInChart 𝓘(ℝ, E)
      ((fun s x => J s x + t i • A s x + t i ^ 2 • B s x) : EndomorphismPath 𝓘(ℝ, E) X) x₀ =
      pathInChart 𝓘(ℝ, E) J x₀ + t i • pathInChart 𝓘(ℝ, E) A x₀ +
        t i ^ 2 • pathInChart 𝓘(ℝ, E) B x₀ := fun i => by
    rw [pathInChart_eq_coefficients J, pathInChart_eq_coefficients A,
      pathInChart_eq_coefficients B]
    exact (pathInChart_eq_coefficients _ x₀).trans (hc J A B (t i) (t i ^ 2))
  simp only [h]
  exact PathCoefficients.tendstoUniformlyOn_add_smul ht
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    ((hJ x₀).of_le (by exact_mod_cast le_top)) ((hA x₀).of_le (by exact_mod_cast le_top))
    ((hB x₀).of_le (by exact_mod_cast le_top)) hK hKs

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Being contained in an open set of fields is an open condition on smooth paths: if all the
structures of a path lie in it, so do those of the smooth paths near it. -/
theorem eventually_forall_mem {Q : Set (EndomorphismPath 𝓘(ℝ, E) X)}
    (hQ : ∀ J ∈ Q, ∀ x₀, ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) J x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    {U : Set (EndomorphismField 𝓘(ℝ, E) X)} (hU : IsOpen U) (J₀ : Q)
    (h₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (J₀ : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U) :
    ∀ᶠ J : Q in 𝓝 J₀, ∀ s ∈ Set.Icc (0 : ℝ) 1, (J : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U := by
  suffices h : ∀ᶠ J : Q in 𝓝 J₀, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s ∈ Set.Icc (0 : ℝ) 1 → (J : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U from
    h.mono fun J hJ s hs => hJ s hs hs
  refine isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (J : Q) s => s ∈ Set.Icc (0 : ℝ) 1 → (J : EndomorphismPath 𝓘(ℝ, E) X) s ∈ U)
    fun s₀ hs₀ => ?_
  have hl : ∀ᶠ z : Q × ℝ in 𝓝[{z | z.2 ∈ Set.Icc (0 : ℝ) 1}] (J₀, s₀),
      z.1.1 z.2 ∈ U := by
    have ht : Filter.Tendsto (β := EndomorphismField 𝓘(ℝ, E) X) (fun z : Q × ℝ => z.1.1 z.2)
        (𝓝[{z | z.2 ∈ Set.Icc (0 : ℝ) 1}] (J₀, s₀)) (𝓝 (J₀.1 s₀)) := by
      refine (Filter.tendsto_comap_iff.2 ?_).mono_right
        (nhds_induced (T := smoothPathTopology 𝓘(ℝ, E)) _ _).ge
      refine (tendsto_nhds_iff_tendstoUniformlyOn 𝓘(ℝ, E)
        (F := fun z : Q × ℝ => ((fun _ => z.1.1 z.2) : EndomorphismPath 𝓘(ℝ, E) X))
        (J := ((fun _ => J₀.1 s₀) : EndomorphismPath 𝓘(ℝ, E) X))).2 fun x₀ k K hK hKs => ?_
      have hJ₁ : Filter.Tendsto (β := EndomorphismPath 𝓘(ℝ, E) X) (fun z : Q × ℝ => z.1.1)
          (𝓝[{z | z.2 ∈ Set.Icc (0 : ℝ) 1}] (J₀, s₀)) (𝓝 J₀.1) :=
        ((continuous_subtype_val.comp continuous_fst).tendsto (J₀, s₀)).mono_left
          nhdsWithin_le_nhds
      exact PathCoefficients.tendstoUniformlyOn_slice (isOpen_extChartAt_target x₀)
        (fun z => hQ _ z.1.2 x₀) (hQ _ J₀.2 x₀) hs₀ self_mem_nhdsWithin
        ((continuous_snd.tendsto (J₀, s₀)).mono_left nhdsWithin_le_nhds) hK hKs
        fun L hL hLs => (tendsto_nhds_iff_tendstoUniformlyOn 𝓘(ℝ, E)).1 hJ₁ x₀ k L hL hLs
    exact ht.eventually (hU.mem_nhds (h₀ s₀ hs₀))
  exact eventually_nhdsWithin_iff.1 hl

end SelfModel

/-! ### Paths on a vector space -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a vector space, with its one chart, the coefficients of a path `J` are the `J_s(x)`
themselves. -/
theorem pathInChart_model (J : EndomorphismPath 𝓘(ℝ, E) E) (x₀ : E) (p : ℝ × E) :
    pathInChart 𝓘(ℝ, E) J x₀ p = J p.1 p.2 := by
  have h0 : (extChartAt 𝓘(ℝ, E) x₀ : E → E) = id := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have h0' : ((extChartAt 𝓘(ℝ, E) x₀).symm : E → E) = id := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have h1 : ∀ x : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x =
      ContinuousLinearMap.id ℝ E := by
    intro x
    rw [h0]
    exact mfderiv_id
  have h2 : ∀ y : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y =
      ContinuousLinearMap.id ℝ E := by
    intro y
    rw [h0']
    exact mfderiv_id
  rw [pathInChart_eq_coefficients]
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) p.2)
    (J p.1 p.2 ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2) v)) = J p.1 p.2 v
  rw [h1, h2]
  rfl

/-- On a vector space, convergence in the `C^∞` topology is uniform on compact sets: for a
compact set `K` of points and `ε > 0`, the paths `J` with `J_s(x)` at distance less than `ε`
from `J₀_s(x)` for all `0 ≤ s ≤ 1` and all `x` in `K` form a neighbourhood of `J₀`.  For the
topology of pointwise convergence of the coefficients and their derivatives they would not. -/
theorem setOf_forall_dist_lt_mem_nhds (J₀ : EndomorphismPath 𝓘(ℝ, E) E) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    {J : EndomorphismPath 𝓘(ℝ, E) E | ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
      dist (α := E →L[ℝ] E) (J₀ s x) (J s x) < ε} ∈ 𝓝 J₀ := by
  have h := setOf_forall_dist_iteratedFDerivWithin_lt_mem_nhds 𝓘(ℝ, E) (X := E) 0 0 J₀
    (isCompact_Icc.prod hK) (K := Set.Icc (0 : ℝ) 1 ×ˢ K)
    (Set.prod_mono subset_rfl (by rw [extChartAt_model_space_eq_id]; exact Set.subset_univ K)) hε
  refine Filter.mem_of_superset h fun J hJ s hs x hx => ?_
  have h1 := hJ (s, x) ⟨hs, hx⟩
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, LinearIsometryEquiv.dist_map, pathInChart_model, pathInChart_model]
    at h1
  exact h1

/-- On a vector space, the endomorphism `J_s(x)` depends continuously on the path `J`, for
`0 ≤ s ≤ 1`. -/
theorem continuous_apply_apply {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    Continuous (fun J : EndomorphismPath 𝓘(ℝ, E) E => (J s x : E →L[ℝ] E)) := by
  have h := continuous_pathInChart 𝓘(ℝ, E) (X := E) x (p := (s, x))
    ⟨hs, by rw [extChartAt_model_space_eq_id]; exact Set.mem_univ x⟩
  exact h.congr fun J => pathInChart_model J x (s, x)

/-- On a vector space, two paths `J`, `J'` with `J_s(x) ≠ J'_s(x)` for some `0 ≤ s ≤ 1` and some
point `x` are told apart by the topology. -/
theorem not_inseparable_of_apply_ne {J J' : EndomorphismPath 𝓘(ℝ, E) E} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {x : E} (h : (J s x : E →L[ℝ] E) ≠ J' s x) :
    ¬ Inseparable J J' := fun hins =>
  h (@Inseparable.eq (E →L[ℝ] E) _ _ _ _ (hins.map (continuous_apply_apply hs x)))

/-- The constant path at an endomorphism `L` of a vector space. -/
def constPath (L : E →L[ℝ] E) : EndomorphismPath 𝓘(ℝ, E) E :=
  fun _ _ => L

/-- On a vector space, the constant path at an endomorphism `L` depends continuously on `L`: if
`L_n` tends to `L`, the constant paths at `L_n` tend to the constant path at `L`. -/
theorem continuous_constPath : Continuous (constPath (E := E)) := by
  refine continuous_iInf_rng.mpr fun x₀ => continuous_iInf_rng.mpr fun k => ?_
  refine continuous_induced_rng.mpr ?_
  obtain ⟨g, hg, hgk⟩ : ∃ g : (E →L[ℝ] E) →
      ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E), Continuous g ∧
      ∀ L : E →L[ℝ] E, iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) (constPath L) x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) = fun _ => g L := by
    have hconst : ∀ L : E →L[ℝ] E,
        pathInChart 𝓘(ℝ, E) (constPath L) x₀ = fun _ => L :=
      fun L => funext fun p => pathInChart_model _ x₀ p
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨fun L => (continuousMultilinearCurryFin0 ℝ (ℝ × E) (E →L[ℝ] E)).symm L,
        (continuousMultilinearCurryFin0 ℝ (ℝ × E) (E →L[ℝ] E)).symm.continuous, fun L => ?_⟩
      rw [hconst, iteratedFDerivWithin_zero_eq_comp]
      rfl
    · refine ⟨fun _ => 0, continuous_const, fun L => ?_⟩
      rw [hconst, iteratedFDerivWithin_const_of_ne hk.ne']
      rfl
  rw [continuous_iff_continuousAt]
  intro L₀
  unfold ContinuousAt
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro K _ u hu
  have h := Uniform.tendsto_nhds_right.mp (hg.tendsto L₀) hu
  filter_upwards [h] with L hL z _
  show (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) (constPath L₀) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) z,
    iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) (constPath L) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) z) ∈ u
  rw [hgk, hgk]
  exact hL

/-- The constant paths at `(1 + 1 / (n + 1)) · L` tend to the constant path at `L`. -/
theorem tendsto_constPath_smul (L : E →L[ℝ] E) :
    Filter.Tendsto (fun n : ℕ => constPath ((1 + 1 / ((n : ℝ) + 1)) • L)) Filter.atTop
      (𝓝 (constPath L)) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • L) Filter.atTop (𝓝 L) := by
    have h2 : Filter.Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := h2.smul_const L
    rwa [add_zero, one_smul] at h3
  exact (continuous_constPath.tendsto L).comp h1

/-- The endomorphism `(s^(n + 1) / (n + 1)) · id` of the line. -/
noncomputable def powMap (n : ℕ) (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (s ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ

/-- The path `J_s = (s^(n + 1) / (n + 1)) · id` of endomorphisms of the tangent spaces of the
line. -/
noncomputable def powPath (n : ℕ) : EndomorphismPath 𝓘(ℝ, ℝ) ℝ :=
  fun s _ => powMap n s

/-- The endomorphisms `(s^(n + 1) / (n + 1)) · id` tend to zero uniformly in `0 ≤ s ≤ 1`. -/
theorem norm_powMap_le (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖powMap n s‖ ≤ 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [powMap, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_div,
    abs_of_pos hn, abs_of_nonneg (pow_nonneg hs.1 _)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hs.1 hs.2) hn.le

/-- The topology is finer than the uniform convergence of the coefficients: their derivatives
have to converge too.  The paths `(s^(n + 1) / (n + 1)) · id` on the line tend to zero uniformly
in `0 ≤ s ≤ 1`, but not in the `C^∞` topology: their derivative in `s` at `s = 1` is the
identity. -/
theorem not_tendsto_powPath :
    ¬ Filter.Tendsto powPath Filter.atTop (𝓝 (constPath 0)) := by
  intro h
  have hp : ((1 : ℝ), (0 : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target :=
    ⟨⟨zero_le_one, le_rfl⟩, by rw [extChartAt_model_space_eq_id]; exact Set.mem_univ _⟩
  have hS : UniqueDiffWithinAt ℝ
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((1 : ℝ), (0 : ℝ)) := by
    rw [extChartAt_model_space_eq_id]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _
      ⟨⟨zero_le_one, le_rfl⟩, Set.mem_univ _⟩
  have hval : ∀ n : ℕ, (iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, ℝ) (powPath n) 0)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((1 : ℝ), (0 : ℝ)))
      (fun _ => (1, 0)) 1 = 1 := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : pathInChart 𝓘(ℝ, ℝ) (powPath n) 0 = fun p : ℝ × ℝ =>
        (p.1 ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun p => pathInChart_model _ 0 p
    have h1 : HasDerivAt (fun s : ℝ => s ^ (n + 1) / (n + 1)) 1 (1 : ℝ) := by
      have h0 := (hasDerivAt_pow (n + 1) (1 : ℝ)).div_const ((n : ℝ) + 1)
      have h3 : ((n + 1 : ℕ) : ℝ) * 1 ^ (n + 1 - 1) / ((n : ℝ) + 1) = 1 := by
        push_cast
        rw [one_pow, mul_one]
        exact div_self hn
      rw [h3] at h0
      exact h0
    have h2 : HasFDerivAt ((fun s : ℝ => s ^ (n + 1) / (n + 1)) ∘ Prod.fst)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
      h1.comp_hasFDerivAt ((1 : ℝ), (0 : ℝ)) hasFDerivAt_fst
    have hd : HasFDerivAt (fun p : ℝ × ℝ =>
        (p.1 ^ (n + 1) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ) _ ((1 : ℝ), (0 : ℝ)) :=
      h2.smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [iteratedFDerivWithin_one_apply hS, hf, hd.hasFDerivWithinAt.fderivWithin hS]
    simp
  have hzero : (iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) 0)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((1 : ℝ), (0 : ℝ)))
      (fun _ => (1, 0)) 1 = 0 := by
    have hf : pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) 0 = fun _ => 0 :=
      funext fun p => pathInChart_model _ 0 p
    rw [hf, iteratedFDerivWithin_const_of_ne one_ne_zero]
    rfl
  have hc := continuous_iteratedFDerivWithin_pathInChart 𝓘(ℝ, ℝ) (X := ℝ) 0 1 hp
  have hc2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ)
      (ℝ →L[ℝ] ℝ) => m (fun _ => (1, 0)) 1) :=
    (continuous_eval_const (1 : ℝ)).comp (continuous_eval_const _)
  have ht := ((hc2.comp hc).tendsto (constPath 0)).comp h
  have ht' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 0) := by
    have ht2 := ht.congr fun n => hval n
    simp only [Function.comp_def] at ht2
    rw [hzero] at ht2
    exact ht2
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht')

/-- The endomorphism `(sin ((n + 1) x) / (n + 1)) · id` of the line. -/
noncomputable def sinMap (n : ℕ) (x : ℝ) : ℝ →L[ℝ] ℝ :=
  (Real.sin ((n + 1) * x) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ

/-- The path `J_s(x) = (sin ((n + 1) x) / (n + 1)) · id` of endomorphisms of the tangent spaces
of the line, the same for every `s`. -/
noncomputable def sinPath (n : ℕ) : EndomorphismPath 𝓘(ℝ, ℝ) ℝ :=
  fun _ x => sinMap n x

/-- The endomorphisms `(sin ((n + 1) x) / (n + 1)) · id` tend to zero uniformly in `x`. -/
theorem norm_sinMap_le (n : ℕ) (x : ℝ) : ‖sinMap n x‖ ≤ 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [sinMap, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_div,
    abs_of_pos hn]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hn.le

/-- The derivatives in the point have to converge too, not only those in `s`.  The paths
`J_s(x) = (sin ((n + 1) x) / (n + 1)) · id` on the line do not depend on `s` and tend to zero
uniformly, but not in the `C^∞` topology: their derivative in `x` at `x = 0` is the identity. -/
theorem not_tendsto_sinPath :
    ¬ Filter.Tendsto sinPath Filter.atTop (𝓝 (constPath 0)) := by
  intro h
  have hp : ((0 : ℝ), (0 : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target :=
    ⟨⟨le_rfl, zero_le_one⟩, by rw [extChartAt_model_space_eq_id]; exact Set.mem_univ _⟩
  have hS : UniqueDiffWithinAt ℝ
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((0 : ℝ), (0 : ℝ)) := by
    rw [extChartAt_model_space_eq_id]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _
      ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩
  have hval : ∀ n : ℕ, (iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, ℝ) (sinPath n) 0)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((0 : ℝ), (0 : ℝ)))
      (fun _ => (0, 1)) 1 = 1 := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : pathInChart 𝓘(ℝ, ℝ) (sinPath n) 0 = fun p : ℝ × ℝ =>
        (Real.sin ((n + 1) * p.2) / (n + 1)) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun p => pathInChart_model _ 0 p
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) 1
        (0 : ℝ) := by
      have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).div_const
        ((n : ℝ) + 1)
      have h3 : Real.cos (((n : ℝ) + 1) * id 0) * (((n : ℝ) + 1) * 1) / ((n : ℝ) + 1) = 1 := by
        rw [id, mul_zero, Real.cos_zero, one_mul, mul_one, div_self hn]
      rw [h3] at h0
      exact h0
    have h2 : HasFDerivAt ((fun x : ℝ => Real.sin (((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ∘
        Prod.snd) ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
      h1.comp_hasFDerivAt ((0 : ℝ), (0 : ℝ)) hasFDerivAt_snd
    have hd : HasFDerivAt (fun p : ℝ × ℝ =>
        (Real.sin (((n : ℝ) + 1) * p.2) / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ) _
        ((0 : ℝ), (0 : ℝ)) :=
      h2.smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [iteratedFDerivWithin_one_apply hS, hf, hd.hasFDerivWithinAt.fderivWithin hS]
    simp
  have hzero : (iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) 0)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target) ((0 : ℝ), (0 : ℝ)))
      (fun _ => (0, 1)) 1 = 0 := by
    have hf : pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) 0 = fun _ => 0 :=
      funext fun p => pathInChart_model _ 0 p
    rw [hf, iteratedFDerivWithin_const_of_ne one_ne_zero]
    rfl
  have hc := continuous_iteratedFDerivWithin_pathInChart 𝓘(ℝ, ℝ) (X := ℝ) 0 1 hp
  have hc2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ)
      (ℝ →L[ℝ] ℝ) => m (fun _ => (0, 1)) 1) :=
    (continuous_eval_const (1 : ℝ)).comp (continuous_eval_const _)
  have ht := ((hc2.comp hc).tendsto (constPath 0)).comp h
  have ht' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 0) := by
    have ht2 := ht.congr fun n => hval n
    simp only [Function.comp_def] at ht2
    rw [hzero] at ht2
    exact ht2
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht')

/-- The path `J_s = φ(s) · id` of endomorphisms of the tangent spaces of the line. -/
noncomputable def scalarPath (φ : ℝ → ℝ) : EndomorphismPath 𝓘(ℝ, ℝ) ℝ :=
  fun s _ => φ s • ContinuousLinearMap.id ℝ ℝ

/-- The derivatives of the coefficients of `φ(s) · id` are as large as those of `φ`. -/
theorem dist_scalarPath {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x₀ : ℝ) (k : ℕ) {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1) :
    dist (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) x₀).target) p)
      (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, ℝ) (scalarPath φ) x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) x₀).target) p) = |iteratedDeriv k φ p.1| := by
  have hu : (extChartAt 𝓘(ℝ, ℝ) x₀).target = Set.univ := by
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [hu, show pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) x₀ = fun _ => 0 from
      funext fun q => pathInChart_model _ x₀ q, iteratedFDerivWithin_fun_zero, Pi.zero_apply,
    dist_zero_left, show pathInChart 𝓘(ℝ, ℝ) (scalarPath φ) x₀ =
      fun q => φ q.1 • ContinuousLinearMap.id ℝ ℝ from funext fun q => pathInChart_model _ x₀ q]
  refine le_antisymm ((ComplementaryLemmas.GenericPath.norm_iteratedFDerivWithin_fst_smul_le hφ _ hp
    k).trans (by rw [ContinuousLinearMap.norm_id, mul_one])) ?_
  have h := ContinuousMultilinearMap.le_opNorm (iteratedFDerivWithin ℝ k
    (fun q : ℝ × ℝ => φ q.1 • ContinuousLinearMap.id ℝ ℝ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p)
    fun _ => ((1 : ℝ), (0 : ℝ))
  rw [ComplementaryLemmas.GenericPath.iteratedFDerivWithin_fst_smul_apply hφ _ hp] at h
  simpa [norm_smul] using h

/-- Value of the topology. For smooth functions `φ n` of `s` the paths `φ n (s) · id` on the line
tend to zero exactly when the derivatives of every order of the functions do so, uniformly in
`0 ≤ s ≤ 1`. -/
theorem tendsto_scalarPath_iff {φ : ℕ → ℝ → ℝ} (hφ : ∀ n, ContDiff ℝ ∞ (φ n)) :
    Filter.Tendsto (fun n => scalarPath (φ n)) Filter.atTop (𝓝 (constPath 0)) ↔
      ∀ k, TendstoUniformlyOn (fun n => iteratedDeriv k (φ n)) 0 Filter.atTop (Set.Icc 0 1) := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff,
    UniformOnFun.tendsto_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h k ε hε
    have hK : Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target :=
      Set.prod_mono le_rfl (Set.singleton_subset_iff.2 (mem_extChartAt_target (0 : ℝ)))
    filter_upwards [h 0 k _ ⟨isCompact_Icc.prod isCompact_singleton, hK⟩ ε hε] with n hn s hs
    have h1 := hn (s, 0) ⟨hs, rfl⟩
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    exact (dist_scalarPath (hφ n) 0 k (p := (s, 0)) hs).symm.trans_lt h1
  · intro h x₀ k K hK ε hε
    filter_upwards [h k ε hε] with n hn p hp
    have h1 := hn p.1 (hK.2 hp).1
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at h1
    exact (dist_scalarPath (hφ n) x₀ k (hK.2 hp).1).trans_lt h1

/-- The path `J_s(x) = (x / (n + 1)) · id` of endomorphisms of the tangent spaces of the
line. -/
noncomputable def linPath (n : ℕ) : EndomorphismPath 𝓘(ℝ, ℝ) ℝ :=
  fun _ x => (x / (n + 1)) • ContinuousLinearMap.id ℝ ℝ

/-- Convergence in the `C^∞` topology is uniform on compact sets only: the paths
`J_s(x) = (x / (n + 1)) · id` on the line tend to the zero path, although their coefficients do
not tend to zero uniformly on the line. -/
theorem tendsto_linPath : Filter.Tendsto linPath Filter.atTop (𝓝 (constPath 0)) := by
  rw [tendsto_nhds_iff_tendstoUniformlyOn]
  intro x₀ k K hK hKs
  have htarget : (extChartAt 𝓘(ℝ, ℝ) x₀).target = Set.univ := by
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [htarget] at hKs ⊢
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  let L : ℝ × ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hlin : ∀ n : ℕ, pathInChart 𝓘(ℝ, ℝ) (linPath n) x₀ = ((1 : ℝ) / (n + 1)) • ⇑L := by
    intro n
    funext p
    rw [pathInChart_model]
    show (p.2 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ =
      ((1 : ℝ) / (n + 1)) • (p.2 • ContinuousLinearMap.id ℝ ℝ)
    rw [smul_smul, one_div_mul_eq_div]
  have hzero : pathInChart 𝓘(ℝ, ℝ) (constPath (0 : ℝ →L[ℝ] ℝ)) x₀ = fun _ => 0 :=
    funext fun p => pathInChart_model _ x₀ p
  have hL : ContDiffOn ℝ ∞ (⇑L) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :=
    L.contDiff.contDiffOn
  have hcont : ContinuousOn
      (iteratedFDerivWithin ℝ k (⇑L) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))) K :=
    (hL.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs).mono hKs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
  have hn' : (0 : ℝ) < n + 1 := by positivity
  rw [hzero, hlin, iteratedFDerivWithin_const_smul_apply
    (hL.contDiffWithinAt (hKs hz) |>.of_le (by exact_mod_cast le_top)) hs (hKs hz)]
  have h0 : iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => (0 : ℝ →L[ℝ] ℝ))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) z = 0 :=
    congrFun iteratedFDerivWithin_fun_zero z
  rw [h0, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hCz := hC z hz
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hCε : C < ε * (n + 1) := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  calc 1 / ((n : ℝ) + 1) * ‖iteratedFDerivWithin ℝ k (⇑L)
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) z‖
      ≤ 1 / ((n : ℝ) + 1) * C := by gcongr
    _ < ε := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hn']
      exact hCε

/-- On a finite dimensional vector space, the conjugates `S_i ∘ J_s(x) ∘ S_i⁻¹` of a smooth path
of almost complex structures by linear automorphisms `S_i` that tend to the identity, with their
inverses, tend to the path in the `C^∞` topology. -/
theorem tendsto_conjugatePath [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {S : ι → E ≃L[ℝ] E}
    (hS : Filter.Tendsto (fun i => (S i : E →L[ℝ] E)) l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hS' : Filter.Tendsto (fun i => ((S i).symm : E →L[ℝ] E)) l
      (𝓝 (ContinuousLinearMap.id ℝ E)))
    {J : EndomorphismPath 𝓘(ℝ, E) E} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) :
    Filter.Tendsto (fun i => conjugatePath (S i) J) l (𝓝 J) := by
  rw [tendsto_nhds_iff_tendstoUniformlyOn]
  intro x₀ k K hK hKs
  have htarget : (extChartAt 𝓘(ℝ, E) x₀).target = Set.univ := by
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [htarget] at hKs ⊢
  have hconj : ∀ i, pathInChart 𝓘(ℝ, E) (conjugatePath (S i) J) x₀ = fun p =>
      (S i : E →L[ℝ] E).comp ((pathInChart 𝓘(ℝ, E) J x₀ p).comp ((S i).symm : E →L[ℝ] E)) := by
    intro i
    funext p
    rw [pathInChart_model, pathInChart_model]
    rfl
  have hsm : ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, E) J x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E)) :=
    (contDiffOn_of_isAlmostComplexPath hJ).congr fun p _ => pathInChart_model J x₀ p
  simp only [hconj]
  exact tendstoUniformlyOn_iteratedFDerivWithin_conj hS hS'
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
    (hsm.of_le (by exact_mod_cast le_top)) hK hKs

end Model

/-! ### Paths on a manifold with two charts -/

section TwoCharts

open TwoChartPlane

/-- On the plane with the two charts `z` and `z̄`, the coefficients of a path `J` in the chart at
`x₀` are the endomorphisms `J_s`, which are given in the preferred charts of the points, carried
to the chart at `x₀` by the coordinate changes. -/
theorem pathInChart_twoChartPlane (J : EndomorphismPath 𝓘(ℝ, ℂ) TwoChartPlane) (x₀ : TwoChartPlane)
    (p : ℝ × ℂ) :
    pathInChart 𝓘(ℝ, ℂ) J x₀ p =
      ((coord x₀ : ℂ →L[ℝ] ℂ).comp
        ((coord (toComplex.symm ((coord x₀).symm p.2))).symm : ℂ →L[ℝ] ℂ)).comp
      ((J p.1 (toComplex.symm ((coord x₀).symm p.2))).comp
        ((coord (toComplex.symm ((coord x₀).symm p.2)) : ℂ →L[ℝ] ℂ).comp
          ((coord x₀).symm : ℂ →L[ℝ] ℂ))) := by
  simp only [pathInChart, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [TwoChartPlane.mfderiv_extChartAt, TwoChartPlane.mfderiv_extChartAt_symm]
  rfl

/-- The charts matter.  On the plane with the two charts `z` and `z̄`, in the chart `z` at the
origin, the coefficients of a path at a point whose preferred chart is `z̄` are the conjugates,
under the complex conjugation, of the endomorphisms `J_s` at the point. -/
theorem pathInChart_twoChartPlane_of_irrational (J : EndomorphismPath 𝓘(ℝ, ℂ) TwoChartPlane) (s : ℝ)
    {z : ℂ} (hz : Irrational z.im) :
    pathInChart 𝓘(ℝ, ℂ) J (toComplex.symm 0) (s, z) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((J s (toComplex.symm z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
  have h0 : coord (toComplex.symm 0) = ContinuousLinearEquiv.refl ℝ ℂ :=
    coord_of_not_irrational (by
      show ¬ Irrational (0 : ℂ).im
      simp)
  have hz' : coord (toComplex.symm z) = Complex.conjCLE := coord_of_irrational hz
  rw [pathInChart_twoChartPlane, h0]
  show (((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp
        ((coord (toComplex.symm z)).symm : ℂ →L[ℝ] ℂ)).comp
      ((J s (toComplex.symm z)).comp
        ((coord (toComplex.symm z) : ℂ →L[ℝ] ℂ).comp
          (((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ))) = _
  have hsymm : Complex.conjCLE.symm = Complex.conjCLE :=
    ContinuousLinearEquiv.ext (funext fun w => Complex.conjCLE.symm_apply_eq.mpr (by simp))
  rw [hz', hsymm]
  rfl

/-- The path of endomorphisms of the tangent spaces of the plane with two charts that is
`((1 + s^(n + 1)) / (n + 1)) · i` in the chart `z`: a smooth tensor field for every `s`, whose
coefficients in the preferred charts of the points are nowhere continuous. -/
noncomputable def powIPath (n : ℕ) : EndomorphismPath 𝓘(ℝ, ℂ) TwoChartPlane :=
  fun s x => powI n s x

/-- The zero path on the plane with two charts. -/
noncomputable def zeroPath : EndomorphismPath 𝓘(ℝ, ℂ) TwoChartPlane := fun _ _ => 0

/-- In the chart `z` at the origin, the coefficients of the path `powIPath n` are
`((1 + s^(n + 1)) / (n + 1)) · i` at every point, whatever the preferred chart of the point. -/
theorem pathInChart_powIPath (n : ℕ) (p : ℝ × ℂ) :
    pathInChart 𝓘(ℝ, ℂ) (powIPath n) (toComplex.symm 0) p =
      ((1 + p.1 ^ (n + 1)) / ((n : ℝ) + 1)) • timesI := by
  have h0 : coord (toComplex.symm 0) = ContinuousLinearEquiv.refl ℝ ℂ :=
    coord_of_not_irrational (by
      show ¬ Irrational (0 : ℂ).im
      simp)
  rw [pathInChart_twoChartPlane, h0]
  show ((((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp
        ((coord (toComplex.symm p.2)).symm : ℂ →L[ℝ] ℂ)).comp
      ((((1 + p.1 ^ (n + 1)) / ((n : ℝ) + 1)) •
          (coord (toComplex.symm p.2) : ℂ →L[ℝ] ℂ).comp
            (timesI.comp ((coord (toComplex.symm p.2)).symm : ℂ →L[ℝ] ℂ))).comp
        ((coord (toComplex.symm p.2) : ℂ →L[ℝ] ℂ).comp
          (((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)))) = _
  ext v
  simp

/-- The endomorphisms `((1 + s^(n + 1)) / (n + 1)) · i` tend to zero uniformly in
`0 ≤ s ≤ 1`. -/
theorem norm_powI_smul_le (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖((1 + s ^ (n + 1)) / ((n : ℝ) + 1)) • timesI‖ ≤ 2 / (n + 1) * ‖timesI‖ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : s ^ (n + 1) ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h0 : 0 ≤ s ^ (n + 1) := pow_nonneg hs.1 _
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hn.le)
    (norm_nonneg _)

/-- The topology sees the derivatives of a tensor field through the charts, whatever the
preferred charts of the points.  On the plane with the two charts `z` and `z̄`, the paths that
are `((1 + s^(n + 1)) / (n + 1)) · i` in the chart `z` tend to zero uniformly, but not in the
`C^∞` topology: in the chart `z`, their derivative in `s` at `s = 1` is the multiplication by
`i`.  Their coefficients in the preferred charts of the points are nowhere continuous. -/
theorem not_tendsto_powIPath :
    ¬ Filter.Tendsto powIPath Filter.atTop (𝓝 zeroPath) := by
  intro h
  have hp : ((1 : ℝ), (0 : ℂ)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) (toComplex.symm 0)).target :=
    ⟨⟨zero_le_one, le_rfl⟩, by rw [TwoChartPlane.extChartAt_target]; exact Set.mem_univ _⟩
  have hS : UniqueDiffWithinAt ℝ
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) (toComplex.symm 0)).target)
      ((1 : ℝ), (0 : ℂ)) := by
    rw [TwoChartPlane.extChartAt_target]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _
      ⟨⟨zero_le_one, le_rfl⟩, Set.mem_univ _⟩
  have hval : ∀ n : ℕ, (iteratedFDerivWithin ℝ 1
      (pathInChart 𝓘(ℝ, ℂ) (powIPath n) (toComplex.symm 0))
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) (toComplex.symm 0)).target) ((1 : ℝ), (0 : ℂ)))
      (fun _ => (1, 0)) 1 = Complex.I := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : pathInChart 𝓘(ℝ, ℂ) (powIPath n) (toComplex.symm 0) = fun p : ℝ × ℂ =>
        ((1 + p.1 ^ (n + 1)) / ((n : ℝ) + 1)) • timesI :=
      funext fun p => pathInChart_powIPath n p
    have h1 : HasDerivAt (fun s : ℝ => (1 + s ^ (n + 1)) / ((n : ℝ) + 1)) 1 (1 : ℝ) := by
      have h0 := ((hasDerivAt_pow (n + 1) (1 : ℝ)).const_add 1).div_const ((n : ℝ) + 1)
      have h3 : ((n + 1 : ℕ) : ℝ) * 1 ^ (n + 1 - 1) / ((n : ℝ) + 1) = 1 := by
        push_cast
        rw [one_pow, mul_one]
        exact div_self hn
      rw [h3] at h0
      exact h0
    have h2 : HasFDerivAt ((fun s : ℝ => (1 + s ^ (n + 1)) / ((n : ℝ) + 1)) ∘ Prod.fst)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ) ((1 : ℝ), (0 : ℂ)) :=
      h1.comp_hasFDerivAt ((1 : ℝ), (0 : ℂ)) hasFDerivAt_fst
    have hd : HasFDerivAt (fun p : ℝ × ℂ =>
        ((1 + p.1 ^ (n + 1)) / ((n : ℝ) + 1)) • timesI) _ ((1 : ℝ), (0 : ℂ)) :=
      h2.smul_const timesI
    rw [iteratedFDerivWithin_one_apply hS, hf, hd.hasFDerivWithinAt.fderivWithin hS]
    simp [timesI_apply]
  have hzero : (iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, ℂ) zeroPath (toComplex.symm 0))
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) (toComplex.symm 0)).target) ((1 : ℝ), (0 : ℂ)))
      (fun _ => (1, 0)) 1 = 0 := by
    have hf : pathInChart 𝓘(ℝ, ℂ) zeroPath (toComplex.symm 0) = fun _ => 0 :=
      funext fun p => by
        rw [pathInChart_twoChartPlane]
        show (_ : ℂ →L[ℝ] ℂ).comp ((0 : ℂ →L[ℝ] ℂ).comp (_ : ℂ →L[ℝ] ℂ)) = 0
        rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [hf, iteratedFDerivWithin_const_of_ne one_ne_zero]
    rfl
  have hc := continuous_iteratedFDerivWithin_pathInChart 𝓘(ℝ, ℂ) (X := TwoChartPlane)
    (toComplex.symm 0) 1 hp
  have hc2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℂ)
      (ℂ →L[ℝ] ℂ) => m (fun _ => (1, 0)) 1) :=
    (continuous_eval_const (1 : ℂ)).comp (continuous_eval_const _)
  have ht := ((hc2.comp hc).tendsto zeroPath).comp h
  have ht' : Filter.Tendsto (fun _ : ℕ => Complex.I) Filter.atTop (𝓝 0) := by
    have ht2 := ht.congr fun n => hval n
    simp only [Function.comp_def] at ht2
    rw [hzero] at ht2
    exact ht2
  exact Complex.I_ne_zero (tendsto_const_nhds_iff.mp ht')

/-- The path of endomorphisms of the tangent spaces of the plane with two charts that is
`(1 / (n + 1)) · i` in the chart `z`, for every `s`. -/
noncomputable def smulIPath (n : ℕ) : EndomorphismPath 𝓘(ℝ, ℂ) TwoChartPlane :=
  fun _ x => (1 / ((n : ℝ) + 1)) •
    (coord x : ℂ →L[ℝ] ℂ).comp (timesI.comp ((coord x).symm : ℂ →L[ℝ] ℂ))

/-- On the plane with the two charts `z` and `z̄`, the paths that are `(1 / (n + 1)) · i` in the
chart `z` tend to zero in the `C^∞` topology: in every chart their coefficients are constant,
although their coefficients in the preferred charts of the points are nowhere continuous. -/
theorem tendsto_smulIPath : Filter.Tendsto smulIPath Filter.atTop (𝓝 zeroPath) := by
  rw [tendsto_nhds_iff_tendstoUniformlyOn]
  intro x₀ k K _ _
  have hf : ∀ n : ℕ, pathInChart 𝓘(ℝ, ℂ) (smulIPath n) x₀ = fun _ : ℝ × ℂ =>
      (1 / ((n : ℝ) + 1)) •
        (coord x₀ : ℂ →L[ℝ] ℂ).comp (timesI.comp ((coord x₀).symm : ℂ →L[ℝ] ℂ)) := by
    intro n
    funext p
    rw [pathInChart_twoChartPlane]
    show (((coord x₀ : ℂ →L[ℝ] ℂ).comp
          ((coord (toComplex.symm ((coord x₀).symm p.2))).symm : ℂ →L[ℝ] ℂ)).comp
        (((1 / ((n : ℝ) + 1)) •
            (coord (toComplex.symm ((coord x₀).symm p.2)) : ℂ →L[ℝ] ℂ).comp
              (timesI.comp ((coord (toComplex.symm ((coord x₀).symm p.2))).symm :
                ℂ →L[ℝ] ℂ))).comp
          ((coord (toComplex.symm ((coord x₀).symm p.2)) : ℂ →L[ℝ] ℂ).comp
            ((coord x₀).symm : ℂ →L[ℝ] ℂ)))) = _
    ext v
    simp
  have hz : pathInChart 𝓘(ℝ, ℂ) zeroPath x₀ = fun _ : ℝ × ℂ => (0 : ℂ →L[ℝ] ℂ) := by
    funext p
    rw [pathInChart_twoChartPlane]
    show (_ : ℂ →L[ℝ] ℂ).comp ((0 : ℂ →L[ℝ] ℂ).comp (_ : ℂ →L[ℝ] ℂ)) = 0
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  simp only [hf, hz]
  cases k with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hC : (0 : ℝ) < ‖(coord x₀ : ℂ →L[ℝ] ℂ).comp
        (timesI.comp ((coord x₀).symm : ℂ →L[ℝ] ℂ))‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z _
    rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.dist_map, dist_zero_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3 : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := by
      have hN0 : (0 : ℝ) < N + 1 := by positivity
      have hNn : (N : ℝ) + 1 ≤ n + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact one_div_le_one_div_of_le hN0 hNn
    have h5 : 1 / ((n : ℝ) + 1) < ε / (‖(coord x₀ : ℂ →L[ℝ] ℂ).comp
        (timesI.comp ((coord x₀).symm : ℂ →L[ℝ] ℂ))‖ + 1) := lt_of_le_of_lt h3 hN
    have h6 := (lt_div_iff₀ hC).mp h5
    have h7 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [norm_nonneg ((coord x₀ : ℂ →L[ℝ] ℂ).comp
        (timesI.comp ((coord x₀).symm : ℂ →L[ℝ] ℂ)))]
  | succ k =>
    simp only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
    exact fun u hu => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

end TwoCharts

/-! ### Generic paths -/

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {V : Set X}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)}
  {P P' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → Prop}

/-- The nearly symmetric paths contained in the set of all fields are all the nearly symmetric
paths. -/
theorem nearlySymmetricPaths_univ :
    nearlySymmetricPaths q V g Set.univ = {J | IsNearlySymmetricPathFor q V g J} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Set.mem_univ _⟩⟩

/-- Changing the structures `J_s` with `s` outside the unit interval keeps a path nearly
symmetric. -/
theorem isNearlySymmetricPathFor_congr
    {J J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = J' s) (hJ : IsNearlySymmetricPathFor q V g J) :
    IsNearlySymmetricPathFor q V g J' := by
  obtain ⟨⟨hsq, hsm⟩, hJV, htame⟩ := hJ
  refine ⟨⟨fun s hs p v => ?_, hsm.congr fun a ha => ?_⟩, fun s hs x hx v => ?_,
    fun s hs p hp v w hv hw => htame s hs p hp v w hv ?_⟩
  · rw [← h s hs]
    exact hsq s hs p v
  · rw [h a.1 ha.1]
  · rw [← h s hs]
    exact hJV s hs x hx v
  · rw [h s hs]
    exact hw

/-- Each structure `J_s`, `0 ≤ s ≤ 1`, of a nearly symmetric path is, as a constant path, a
nearly symmetric path. -/
theorem isNearlySymmetricPathFor_const_apply
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor q V g J) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor q V g fun _ => J s :=
  ⟨⟨fun _ _ => hJ.1.1 s hs,
      hJ.1.2.comp ((contMDiff_const (c := s)).prodMk contMDiff_snd).contMDiffOn
        fun _ _ => ⟨hs, Set.mem_univ _⟩⟩,
    fun _ _ => hJ.2.1 s hs, fun _ _ => hJ.2.2 s hs⟩

/-- Only the nearly symmetric structures of `U` matter: two sets of fields with the same nearly
symmetric structures give the same space of paths, so that `U` is in effect a set in the space
of the nearly symmetric almost complex structures. -/
theorem nearlySymmetricPaths_congr
    (h : ∀ F, IsNearlySymmetricPathFor q V g (fun _ => F) → (F ∈ U ↔ F ∈ U')) :
    nearlySymmetricPaths q V g U = nearlySymmetricPaths q V g U' := by
  ext J
  exact ⟨fun hJ => ⟨hJ.1, fun s hs =>
      (h _ (isNearlySymmetricPathFor_const_apply hJ.1 hs)).1 (hJ.2 s hs)⟩,
    fun hJ => ⟨hJ.1, fun s hs =>
      (h _ (isNearlySymmetricPathFor_const_apply hJ.1 hs)).2 (hJ.2 s hs)⟩⟩

/-- What holds for a generic path depends only on the space of paths. -/
theorem holdsForGenericPath_model_congr
    (h : nearlySymmetricPaths q V g U = nearlySymmetricPaths q V g U') :
    HoldsForGenericPath.model q V g U P = HoldsForGenericPath.model q V g U' P := by
  unfold HoldsForGenericPath.model
  rw [h]

/-- The coefficients of a nearly symmetric path in every chart are smooth. -/
theorem contDiffOn_pathInChart {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsNearlySymmetricPathFor q V g J) (x₀ : X) :
    ContDiffOn ℝ ∞ (pathInChart 𝓘(ℝ, Fin d → ℂ) J x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
  pathInChart_eq_coefficients J x₀ ▸ PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀

/-- The nearly symmetric paths contained in an open set of fields are an open set in the space
of the nearly symmetric paths contained in a larger one. -/
theorem isOpen_nearlySymmetricPaths (hU' : IsOpen U') :
    IsOpen {J : nearlySymmetricPaths q V g U |
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) ∈ nearlySymmetricPaths q V g U'} := by
  refine isOpen_iff_mem_nhds.2 fun J₀ hJ₀ => ?_
  exact (eventually_forall_mem (fun J hJ => contDiffOn_pathInChart hJ.1) hU' J₀ hJ₀.2).mono
    fun J hJ => ⟨J.2.1, hJ⟩

/-- What holds for a generic path contained in `U` holds for a generic path contained in every
open set of fields inside `U`: the neighbourhood may be shrunk. -/
theorem holdsForGenericPath_of_subset (hU' : IsOpen U') (hle : U' ⊆ U)
    (h : HoldsForGenericPath.model q V g U P) :
    HoldsForGenericPath.model q V g U' P := by
  obtain ⟨G, hG, hGd, hP⟩ := h
  have hsub : nearlySymmetricPaths q V g U' ⊆ nearlySymmetricPaths q V g U :=
    fun J hJ => ⟨hJ.1, fun s hs => hle (hJ.2 s hs)⟩
  have he : Topology.IsOpenEmbedding (Set.inclusion hsub) :=
    ⟨Topology.IsEmbedding.inclusion hsub, by
      rw [Set.range_inclusion]
      exact isOpen_nearlySymmetricPaths hU'⟩
  obtain ⟨f, hf, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
  refine ⟨Set.inclusion hsub ⁻¹' ⋂ n, f n, ?_, hGd.preimage he.isOpenMap,
    fun J hJ => hP _ hJ⟩
  rw [Set.preimage_iInter]
  exact IsGδ.iInter_of_isOpen fun n => (hf n).preimage he.continuous

/-- A property that holds for the paths of an open set of paths in which the nearly symmetric
paths contained in `U` are dense holds for a generic path contained in `U`. -/
theorem holdsForGenericPath_of_isOpen {G : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (hG : IsOpen G)
    (hdense : nearlySymmetricPaths q V g U ⊆ closure (nearlySymmetricPaths q V g U ∩ G))
    (h : ∀ J ∈ nearlySymmetricPaths q V g U ∩ G, P J) :
    HoldsForGenericPath.model q V g U P := by
  refine ⟨Subtype.val ⁻¹' G, (hG.preimage continuous_subtype_val).isGδ, ?_,
    fun J hJ => h J.1 ⟨J.2, hJ⟩⟩
  rw [Subtype.dense_iff]
  exact hdense.trans (closure_mono fun J hJ => ⟨⟨J, hJ.1⟩, hJ.2, rfl⟩)

/-- A property of all the nearly symmetric paths contained in `U` holds for a generic path
contained in `U`. -/
theorem holdsForGenericPath_of_forall_mem (h : ∀ J ∈ nearlySymmetricPaths q V g U, P J) :
    HoldsForGenericPath.model q V g U P :=
  ⟨Set.univ, IsGδ.univ, dense_univ, fun J _ => h J.1 J.2⟩

/-- A property of all the nearly symmetric paths holds for a generic path contained in any
`U`. -/
theorem holdsForGenericPath_of_forall (h : ∀ J, IsNearlySymmetricPathFor q V g J → P J) :
    HoldsForGenericPath.model q V g U P :=
  holdsForGenericPath_of_forall_mem fun J hJ => h J hJ.1

/-- Holding for a generic path, spelled out in the space of all paths: there are countably many
open sets of paths whose common part with the nearly symmetric paths contained in `U` is dense
among these and consists of paths with the property. -/
theorem holdsForGenericPath_iff_exists_isOpen :
    HoldsForGenericPath.model q V g U P ↔
      ∃ G : ℕ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X), (∀ n, IsOpen (G n)) ∧
        nearlySymmetricPaths q V g U ⊆ closure (nearlySymmetricPaths q V g U ∩ ⋂ n, G n) ∧
        ∀ J ∈ nearlySymmetricPaths q V g U ∩ ⋂ n, G n, P J := by
  constructor
  · rintro ⟨t, ht, htd, hP⟩
    obtain ⟨f, hf, rfl⟩ := isGδ_iff_eq_iInter_nat.1 ht
    choose G hG hGf using fun n => isOpen_induced_iff.1 (hf n)
    refine ⟨G, hG, ?_, ?_⟩
    · rw [Subtype.dense_iff] at htd
      refine htd.trans (closure_mono ?_)
      rintro _ ⟨J, hJ, rfl⟩
      refine ⟨J.2, Set.mem_iInter.2 fun n => ?_⟩
      have hn := Set.mem_iInter.1 hJ n
      rw [← hGf n] at hn
      exact hn
    · rintro J ⟨hJ, hJG⟩
      refine hP ⟨J, hJ⟩ (Set.mem_iInter.2 fun n => ?_)
      rw [← hGf n]
      exact Set.mem_iInter.1 hJG n
  · rintro ⟨G, hG, hdense, hP⟩
    refine ⟨⋂ n, Subtype.val ⁻¹' G n,
      IsGδ.iInter_of_isOpen fun n => (hG n).preimage continuous_subtype_val, ?_,
      fun J hJ => hP J.1 ⟨J.2, Set.mem_iInter.2 fun n => Set.mem_iInter.1 hJ n⟩⟩
    rw [Subtype.dense_iff]
    refine hdense.trans (closure_mono ?_)
    rintro J ⟨hJ, hJG⟩
    exact ⟨⟨J, hJ⟩, Set.mem_iInter.2 fun n => Set.mem_iInter.1 hJG n, rfl⟩

/-- A property that holds for a generic path holds on a residual subset, one that contains a
countable intersection of dense open sets, of the space of the nearly symmetric paths contained
in `U`. -/
theorem mem_residual_of_holdsForGenericPath (h : HoldsForGenericPath.model q V g U P) :
    {J : nearlySymmetricPaths q V g U | P J.1} ∈ residual (nearlySymmetricPaths q V g U) := by
  obtain ⟨t, ht, htd, hP⟩ := h
  exact Filter.mem_of_superset (residual_of_dense_Gδ ht htd) hP

/-- A property that follows, for the nearly symmetric paths, from one that holds for a generic
path contained in `U` holds for a generic path contained in `U`. -/
theorem holdsForGenericPath_mono (h : ∀ J, IsNearlySymmetricPathFor q V g J → P J → P' J)
    (hP : HoldsForGenericPath.model q V g U P) : HoldsForGenericPath.model q V g U P' := by
  obtain ⟨G, hG, hGd, hPG⟩ := hP
  exact ⟨G, hG, hGd, fun J hJ => h J.1 J.2.1 (hPG J hJ)⟩

/-- A property that holds for a generic path and one that holds on a dense open set of the space
hold together for a generic path. -/
theorem holdsForGenericPath_and_isOpen (hP : HoldsForGenericPath.model q V g U P)
    {W : Set (nearlySymmetricPaths q V g U)} (hW : IsOpen W) (hWd : Dense W)
    (hP' : ∀ J ∈ W, P' J.1) :
    HoldsForGenericPath.model q V g U fun J => P J ∧ P' J := by
  obtain ⟨G, hG, hGd, hPG⟩ := hP
  exact ⟨W ∩ G, hW.isGδ.inter hG, hWd.inter_of_isOpen_left hGd hW,
    fun J hJ => ⟨hPG J hJ.2, hP' J hJ.1⟩⟩

/-- Only the structures `J_s` with `0 ≤ s ≤ 1` matter: a property that holds for a generic path
holds for a generic path and for all the paths with the same structures `J_s`, `0 ≤ s ≤ 1`. -/
theorem holdsForGenericPath_congr (hP : HoldsForGenericPath.model q V g U P) :
    HoldsForGenericPath.model q V g U fun J =>
      ∀ J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        (∀ s ∈ Set.Icc (0 : ℝ) 1, J s = J' s) → P J' := by
  obtain ⟨G, hG, hdense, hPG⟩ := holdsForGenericPath_iff_exists_isOpen.1 hP
  refine holdsForGenericPath_iff_exists_isOpen.2
    ⟨G, hG, hdense, fun J hJ J' hJJ' => hPG J' ⟨⟨?_, fun s hs => ?_⟩, ?_⟩⟩
  · exact isNearlySymmetricPathFor_congr hJJ' hJ.1.1
  · rw [← hJJ' s hs]
    exact hJ.1.2 s hs
  · refine Set.mem_iInter.2 fun n => ?_
    exact ((inseparable_of_eqOn 𝓘(ℝ, Fin d → ℂ) hJJ').mem_open_iff (hG n)).1
      (Set.mem_iInter.1 hJ.2 n)

/-- The paths with a property that holds for a generic path are dense among the nearly
symmetric paths contained in `U`. -/
theorem mem_closure_of_holdsForGenericPath (hP : HoldsForGenericPath.model q V g U P)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ nearlySymmetricPaths q V g U) :
    J ∈ closure {J' | J' ∈ nearlySymmetricPaths q V g U ∧ P J'} := by
  obtain ⟨G, -, hdense, hPG⟩ := holdsForGenericPath_iff_exists_isOpen.1 hP
  exact closure_mono (fun J' hJ' => And.intro hJ'.1 (hPG J' hJ')) (hdense hJ)

/-- A property that holds for a generic path among all the nearly symmetric paths holds for
paths as close as one likes to any of them. -/
theorem mem_closure_of_holdsForGenericPath_univ
    (hP : HoldsForGenericPath.model q V g Set.univ P)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsNearlySymmetricPathFor q V g J) :
    J ∈ closure {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X |
      IsNearlySymmetricPathFor q V g J' ∧ P J'} := by
  have h := mem_closure_of_holdsForGenericPath hP (J := J) ⟨hJ, fun _ _ => Set.mem_univ _⟩
  exact closure_mono (fun J' hJ' => And.intro hJ'.1.1 hJ'.2) h

/-- A property that holds for a generic path holds for nearly symmetric paths contained in `U`
as close as one likes to any such path: every open set of paths that contains one contains one
with the property. -/
theorem exists_mem_of_holdsForGenericPath (hP : HoldsForGenericPath.model q V g U P)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ₀ : J₀ ∈ nearlySymmetricPaths q V g U)
    {W : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hW : IsOpen W) (h0W : J₀ ∈ W) :
    ∃ J ∈ W, J ∈ nearlySymmetricPaths q V g U ∧ P J := by
  obtain ⟨J, hJW, hJ⟩ :=
    mem_closure_iff.mp (mem_closure_of_holdsForGenericPath hP hJ₀) W hW h0W
  exact ⟨J, hJW, hJ⟩

/-- A property that holds for a generic path holds for some nearly symmetric path contained in
`U`, when there is one. -/
theorem exists_of_holdsForGenericPath (hP : HoldsForGenericPath.model q V g U P)
    (hne : (nearlySymmetricPaths q V g U).Nonempty) :
    ∃ J ∈ nearlySymmetricPaths q V g U, P J := by
  obtain ⟨J₀, hJ₀⟩ := hne
  obtain ⟨J, -, hJ, hPJ⟩ :=
    exists_mem_of_holdsForGenericPath hP hJ₀ isOpen_univ (Set.mem_univ _)
  exact ⟨J, hJ, hPJ⟩

/-- The property that no path has does not hold for a generic path, when there is a nearly
symmetric path contained in `U`. -/
theorem not_holdsForGenericPath_false (hne : (nearlySymmetricPaths q V g U).Nonempty) :
    ¬ HoldsForGenericPath.model q V g U (fun _ => False) := fun h => by
  obtain ⟨J, -, hJ⟩ := exists_of_holdsForGenericPath h hne
  exact hJ

/-- A property holds for a generic one of the paths contained in an open set of structures exactly
when a generic path has it as soon as it is contained in this set. -/
theorem holdsForGenericPath_iff_imp (hU : IsOpen U) :
    HoldsForGenericPath.model q V g U P ↔
      HoldsForGenericPath.model q V g Set.univ fun J =>
        (∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U) → P J := by
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · obtain ⟨G, hG, hdense, hPG⟩ := holdsForGenericPath_iff_exists_isOpen.1 hP
    set O : Set (nearlySymmetricPaths q V g Set.univ) :=
      {J | (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) ∈ nearlySymmetricPaths q V g U}
    have hO : IsOpen O := isOpen_nearlySymmetricPaths hU
    have hOG : O ⊆ closure (O ∩ Subtype.val ⁻¹' ⋂ n, G n) := by
      refine fun J hJ => closure_subtype.2 (closure_mono ?_ (hdense hJ))
      exact fun J' hJ' => ⟨⟨J', hJ'.1.1, fun _ _ => trivial⟩, hJ', rfl⟩
    refine ⟨O ∩ Subtype.val ⁻¹' (⋂ n, G n) ∪ (closure O)ᶜ, (hO.isGδ.inter ?_).union
      isClosed_closure.isOpen_compl.isGδ, fun J => ?_, ?_⟩
    · rw [Set.preimage_iInter]
      exact IsGδ.iInter_of_isOpen fun n => (hG n).preimage continuous_subtype_val
    · by_cases hJ : J ∈ closure O
      · exact closure_mono Set.subset_union_left (closure_minimal hOG isClosed_closure hJ)
      · exact subset_closure (Or.inr hJ)
    · rintro J (hJ | hJ) hJU
      · exact hPG J ⟨hJ.1, hJ.2⟩
      · exact (hJ (subset_closure ⟨J.2.1, hJU⟩)).elim
  · obtain ⟨G, hG, hGd, hPG⟩ := holdsForGenericPath_of_subset hU (Set.subset_univ U) hP
    exact ⟨G, hG, hGd, fun J hJ => hPG J hJ J.2.2⟩

end Generic

/-! ### Generic paths on the plane and on its symmetric square -/

section Plane

open SymmetricProductSanity
open VietaModel (vieta)
open NearlySymmetricPlane
open NearlySymmetricTripleSanity (data_vieta
  twoLines squareNeighbourhood)

/-- On the symmetric square of the plane, the complex structure is nearly symmetric for the
neighbourhood of the diagonal and of the divisors of the three marked points and the standard
area form. -/
theorem isNearlySymmetricPathFor_vieta_squareNeighbourhood :
    IsNearlySymmetricPathFor vieta squareNeighbourhood planeMetric (fun _ _ => mulI 2) :=
  ⟨isNearlySymmetricPathFor_vieta.1, fun _ _ _ _ _ => rfl, fun s hs p hp v w hv hw =>
    isNearlySymmetricPathFor_vieta.2.2 s hs p (fun h => hp (Or.inl (Or.inl h))) v w hv hw⟩

/-- On the plane, the constant path at the complex structure is the constant path at the
multiplication by `i`. -/
theorem complexStructurePath_one : complexStructurePath (Fin 1 → ℂ) = constPath (mulI 1) :=
  rfl

/-- On the plane, the complex structure is multiplication by `i`. -/
theorem complexStructure_apply (x v : Fin 1 → ℂ) :
    complexStructure (d := 1) (Fin 1 → ℂ) x v = Complex.I • v :=
  rfl

/-- On the plane, the constant path at the complex structure is a nearly symmetric path, for
every subset `V` and the standard area form, contained in every set of fields that contains the
complex structure. -/
theorem complexStructurePath_mem_nearlySymmetricPaths (V : Set (Fin 1 → ℂ))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (h0U : complexStructure (d := 1) (Fin 1 → ℂ) ∈ U) :
    complexStructurePath (Fin 1 → ℂ) ∈
      nearlySymmetricPaths (fun p : Fin 1 → ℂ => p) V planeMetric U :=
  ⟨isNearlySymmetricPathFor_one_mulI V, fun _ _ => h0U⟩

/-- On the plane, as the symmetric product of one copy of itself: a generic path consists of
almost complex structures, whatever `V` and `U`. -/
theorem holdsForGenericPath_one_sq (V : Set (Fin 1 → ℂ))
    (U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) :
    HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) V planeMetric U (fun J =>
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (x : Fin 1 → ℂ) (v : Fin 1 → ℂ), J s x (J s x v) = -v) :=
  holdsForGenericPath_of_forall fun _ hJ _ hs x v => hJ.1.1 _ hs x v

/-- On the plane with the open disk `V` of radius `1 / 2`, a generic path is the complex
structure of the plane on this disk. -/
theorem holdsForGenericPath_one_eq_on
    (U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) :
    HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) {x | ‖x 0‖ < 1 / 2} planeMetric U
      (fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin 1 → ℂ, ‖x 0‖ < 1 / 2 →
        ∀ v : Fin 1 → ℂ, J s x v = Complex.I • v) :=
  holdsForGenericPath_of_forall fun _ hJ _ hs x hx v => hJ.2.1 _ hs x hx v

/-- The real linear map `x + i y ↦ -a y + i x / a` of the plane: for `a ≠ 0` an almost complex
structure, the standard one for `a = 1`. -/
noncomputable def stretchJ (a : ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (-a) • (ContinuousLinearMap.pi fun _ =>
      Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj 0))) +
    a⁻¹ • ContinuousLinearMap.pi fun _ =>
      (Complex.I • Complex.ofRealCLM).comp (Complex.reCLM.comp (ContinuousLinearMap.proj 0))

/-- The value of the stretched structure. -/
theorem stretchJ_apply (a : ℝ) (v : Fin 1 → ℂ) (k : Fin 1) :
    stretchJ a v k = ⟨-a * (v 0).im, a⁻¹ * (v 0).re⟩ := by
  apply Complex.ext <;> simp [stretchJ]

/-- For `a = 1` the stretched structure is the standard complex structure. -/
theorem stretchJ_one : stretchJ 1 = mulI 1 := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [stretchJ_apply, mulI_apply, Subsingleton.elim k 0]
  apply Complex.ext <;> simp

/-- On the plane, the field that is the endomorphism `L` at every point. -/
def constField (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) := fun _ => L

/-- Constant fields depend continuously on the endomorphism. -/
theorem continuous_constField : Continuous constField :=
  continuous_induced_rng.2 continuous_constPath

/-- The field of the stretched structure tends to the complex structure of the plane when `a`
tends to `1`. -/
theorem continuousAt_constField_stretchJ :
    ContinuousAt (fun a : ℝ => constField (stretchJ a)) 1 := by
  refine continuous_constField.continuousAt.comp ?_
  unfold stretchJ
  exact (continuous_neg.continuousAt.smul continuousAt_const).add
    ((continuousAt_inv₀ one_ne_zero).smul continuousAt_const)

/-- On the plane, for `a > 0` the constant path at the stretched structure is nearly symmetric
for the empty set and the standard area form. -/
theorem isNearlySymmetricPathFor_one_stretchJ {a : ℝ} (ha : 0 < a) :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric
      (constPath (stretchJ a)) := by
  refine ⟨isAlmostComplexPath_const (stretchJ a) ?_,
    fun s _ x hx => absurd hx (Set.notMem_empty x), ?_⟩
  · intro v
    funext k
    rw [Subsingleton.elim k 0]
    apply Complex.ext <;> simp [stretchJ_apply] <;> field_simp
  · intro s _ p _ v w hv hw
    rw [mfderiv_id_pi_one, mfderiv_id_pi_one] at hw
    have hw' : w = stretchJ a v := hw
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by rw [Subsingleton.elim k 0, h0]; rfl)
    rw [Fin.sum_univ_one, hw', planeMetric_inner_I_mul, stretchJ_apply]
    have h1 : ((starRingEnd ℂ) (v 0) * (⟨-a * (v 0).im, a⁻¹ * (v 0).re⟩ : ℂ)).im =
        a⁻¹ * (v 0).re ^ 2 + a * (v 0).im ^ 2 := by
      simp
      ring
    rw [h1]
    have h2 : (v 0).re ≠ 0 ∨ (v 0).im ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hv0 (Complex.ext hcon.1 hcon.2)
    rcases h2 with h2 | h2
    · have := sq_pos_of_ne_zero h2
      positivity
    · have := sq_pos_of_ne_zero h2
      positivity

/-- The set `V` matters: a generic path for the empty set `V` is not the complex structure of
the plane on the disk of radius `1 / 2`, as it is for this disk as `V`, whatever the
neighbourhood `U`.  In every neighbourhood of the complex structure there are stretched
structures `x + i y ↦ -a y + i x / a`, nearly symmetric for the empty set, which are not limits
of paths that are the complex structure at the origin. -/
theorem not_holdsForGenericPath_one_eq_on_empty
    {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))} (hU : IsOpen U)
    (h0U : complexStructure (d := 1) (Fin 1 → ℂ) ∈ U) :
    ¬ HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) ∅ planeMetric U
      (fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin 1 → ℂ, ‖x 0‖ < 1 / 2 →
        ∀ v : Fin 1 → ℂ, J s x v = Complex.I • v) := by
  intro hgen
  have h1 : ∀ᶠ a in 𝓝[>] (1 : ℝ), constField (stretchJ a) ∈ U := by
    have h2 : constField (stretchJ 1) ∈ U := by
      rw [stretchJ_one]
      exact h0U
    exact (continuousAt_constField_stretchJ.eventually (hU.mem_nhds h2)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a, haU, ha1⟩ := (h1.and self_mem_nhdsWithin).exists
  have ha1' : 1 < a := ha1
  have hmem := mem_closure_of_holdsForGenericPath hgen (J := constPath (stretchJ a))
    ⟨isNearlySymmetricPathFor_one_stretchJ (lt_trans one_pos ha1'), fun _ _ => haU⟩
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hclosed : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) |
      (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1} :=
    @isClosed_eq ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) _ _ _ _ _ _ (continuous_apply_apply hs 0)
      continuous_const
  have h3 : (constPath (stretchJ a) (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1 :=
    closure_minimal (fun J' hJ' => ContinuousLinearMap.ext fun v =>
      hJ'.2 _ hs 0 (by simp) v) hclosed hmem
  have h4 : stretchJ a = mulI 1 := h3
  have h5 := congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => (L (fun _ => 1) 0).im) h4
  simp only [stretchJ_apply, mulI_apply] at h5
  have h6 : a⁻¹ = 1 := by simpa using h5
  rw [inv_eq_one] at h6
  linarith

/-- In the symmetric square `ℂ²` of the plane, with the two vertical lines of real parts `1` and
`-1` as both families of curves, the three marked points `-2`, `0`, `2`, one in each region, and
the neighbourhood of the diagonal and of the divisors of the marked points: a generic path is
the complex structure of the symmetric square at the points of the diagonal. -/
theorem holdsForGenericPath_vieta (U : Set (EndomorphismField 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ))) :
    IsNearlySymmetric.Data vieta twoLines twoLines marked squareNeighbourhood planeMetric ∧
      HoldsForGenericPath.model vieta squareNeighbourhood planeMetric U
        (fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (c : ℂ) (v : Fin 2 → ℂ),
          J s (vieta ![c, c]) v = Complex.I • v) :=
  ⟨data_vieta, holdsForGenericPath_of_forall fun _ hJ _ hs c v =>
    hJ.2.1 _ hs _ (data_vieta.2.2.2.1 ⟨![c, c],
      fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), rfl⟩) v⟩

/-- Only the structures `J_s` with `0 ≤ s ≤ 1` count, so that a property of the structure `J_2`
that fails for some endomorphism does not hold for a generic path: on the plane, the property
`J_2 = 0` does not. -/
theorem not_holdsForGenericPath_one_apply_two (V : Set (Fin 1 → ℂ))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (h0U : complexStructure (d := 1) (Fin 1 → ℂ) ∈ U) :
    ¬ HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) V planeMetric U
      (fun J => J 2 = 0) := by
  classical
  intro hgen
  obtain ⟨J, -, hJ⟩ := exists_of_holdsForGenericPath (holdsForGenericPath_congr hgen)
    ⟨_, complexStructurePath_mem_nearlySymmetricPaths V h0U⟩
  have h2 := hJ (fun s => if s ∈ Set.Icc (0 : ℝ) 1 then J s else constPath (mulI 1) s)
    fun s hs => (if_pos hs).symm
  have hif : (if (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 then J 2 else constPath (mulI 1) 2) =
      constPath (mulI 1) 2 := if_neg (by norm_num)
  have h3 : mulI 1 (fun _ => 1) 0 = 0 := by
    have h4 : mulI 1 = 0 := congrFun (hif.symm.trans h2) (0 : Fin 1 → ℂ)
    rw [h4]
    rfl
  simp [mulI_apply] at h3

/-- On the plane, the real part of the image of `i` under the structure `J_{1/2}` at the origin
depends continuously on the path `J`. -/
theorem continuous_re_apply_I :
    Continuous (fun J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) =>
      ((J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re) := by
  have h1 := continuous_apply_apply (E := Fin 1 → ℂ) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ 0
  have h2 : Continuous (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) =>
      (L (fun _ => Complex.I) 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_eval_const _))
  exact h2.comp h1

/-- A property that holds for all paths near some nearly symmetric path need not hold for a
generic path: generic paths are near the complex structure.  On the plane without marked points,
the paths `J` for which `J_{1/2}` at the origin sends `i` to a number of real part less than
`-3/2` form an open set, which contains the constant path at the skew structure
`x + i y ↦ -2 y + i x / 2`, nearly symmetric for the empty set and the standard area form. -/
theorem exists_isOpen_re_lt :
    ∃ U : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsOpen U ∧
      (∃ J ∈ U, IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric J) ∧
      ∀ J ∈ U, ((J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re <
        -3 / 2 := by
  refine ⟨_, continuous_re_apply_I.isOpen_preimage (Set.Iio (-3 / 2)) isOpen_Iio,
    ⟨constPath skewJ, ?_, isNearlySymmetricPathFor_one_skewJ⟩, fun J hJ => hJ⟩
  show (skewJ (fun _ => Complex.I) 0).re < -3 / 2
  rw [skewJ_apply]
  norm_num

/-- Yet this property does not hold for a generic path, for any `V` and the standard area
form: near the complex structure, the image of `i` under `J_{1/2}` at the origin has real part
close to `-1`. -/
theorem not_holdsForGenericPath_re_lt (V : Set (Fin 1 → ℂ))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (h0U : complexStructure (d := 1) (Fin 1 → ℂ) ∈ U) :
    ¬ HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) V planeMetric U
      (fun J => ((J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re <
        -3 / 2) := by
  intro h
  obtain ⟨J, hJW, -, hJ⟩ := exists_mem_of_holdsForGenericPath h
    (complexStructurePath_mem_nearlySymmetricPaths V h0U)
    (continuous_re_apply_I.isOpen_preimage (Set.Ioi (-3 / 2)) isOpen_Ioi) (by
      show -3 / 2 < (mulI 1 (fun _ => Complex.I) 0).re
      rw [mulI_apply]
      norm_num)
  have hJW' : -3 / 2 <
      ((J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re := hJW
  linarith

/-- Only the paths contained in the neighbourhood count.  On the plane without marked points,
take for `U` the fields that send `i`, at the origin, to a number of real part greater than
`-3/2`: an open set around the complex structure.  This property of `J_{1/2}` holds for a generic
path contained in `U`, as it holds for all of them.  Yet the paths with this property are not
dense among all the nearly symmetric paths: the constant path at the skew structure
`x + i y ↦ -2 y + i x / 2` is not a limit of such paths. -/
theorem holdsForGenericPath_re_gt :
    ∃ U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsOpen U ∧
      complexStructure (d := 1) (Fin 1 → ℂ) ∈ U ∧
      HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) ∅ planeMetric U
        (fun J => -3 / 2 <
          ((J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re) ∧
      ¬ ∀ J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ),
        IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric J →
        J ∈ closure {J' : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) |
          IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric J' ∧ -3 / 2 <
            ((J' (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re} := by
  have hc : Continuous fun F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) =>
      ((F 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => Complex.I) 0).re :=
    have h2 : Continuous (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) =>
        (L (fun _ => Complex.I) 0).re) :=
      Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_eval_const _))
    h2.comp (continuous_field_apply (E := Fin 1 → ℂ) (X := Fin 1 → ℂ) 0)
  refine ⟨_, hc.isOpen_preimage (Set.Ioi (-3 / 2)) isOpen_Ioi, ?_,
    holdsForGenericPath_of_forall_mem fun J hJ => hJ.2 (1 / 2) ⟨by norm_num, by norm_num⟩,
    fun h => ?_⟩
  · show -3 / 2 < (mulI 1 (fun _ => Complex.I) 0).re
    rw [mulI_apply]
    norm_num
  · obtain ⟨U, hU, ⟨J, hJU, hJ⟩, hlt⟩ := exists_isOpen_re_lt
    obtain ⟨J', hJ'U, -, hJ'⟩ := mem_closure_iff.mp (h J hJ) U hU hJU
    have := hlt J' hJ'U
    linarith

/-- On the plane, the conjugate of a nearly symmetric path, for the empty set and the standard
area form, by a shear `x + i y ↦ (x + t y) + i y` is nearly symmetric for the same data: the
shears preserve the area form. -/
theorem isNearlySymmetricPathFor_conjugatePath_shear (t : ℝ)
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (hJ : IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric J) :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric
      (conjugatePath (shear t) J) := by
  obtain ⟨hac, -, htame⟩ := hJ
  refine ⟨isAlmostComplexPath_conjugatePath hac (shear t),
    fun s _ x hx => absurd hx (Set.notMem_empty x), ?_⟩
  intro s hs p hp v w hv hw
  rw [mfderiv_id_pi_one, mfderiv_id_pi_one] at hw
  obtain ⟨u, rfl⟩ : ∃ u : Fin 1 → ℂ, shear t u = v := ⟨_, (shear t).apply_symm_apply v⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin 1 → ℂ, z = (J s p : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) u := ⟨_, rfl⟩
  have hw' : w = shear t z := by
    rw [hz, hw]
    show (conjugatePath (shear t) J s p : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (shear t u) = _
    rw [conjugatePath_apply, (shear t).symm_apply_apply]
  have hu0 : u ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  have h1 := htame s hs p hp u z hu0 (by
    rw [mfderiv_id_pi_one, mfderiv_id_pi_one]
    exact hz)
  rw [Fin.sum_univ_one, planeMetric_inner_I_mul] at h1 ⊢
  have h2 : ((starRingEnd ℂ) (shear t u 0) * shear t z 0).im =
      ((starRingEnd ℂ) (u 0) * z 0).im := by
    rw [shear_apply, shear_apply]
    simp [Complex.mul_im]
    ring
  rw [hw', h2]
  exact h1

/-- On the plane, when the structure `J_{1/2}` of a path at the origin is the complex structure,
the structure there of the conjugate of the path by the shear `x + i y ↦ (x + t y) + i y` sends
`1` to `t + i`: it is not the complex structure unless `t = 0`. -/
theorem conjugatePath_shear_apply_one {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (h : (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1) (t : ℝ) :
    (conjugatePath (shear t) J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => 1) 0 =
      ⟨t, 1⟩ := by
  have h1 : (conjugatePath (shear t) J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (fun _ => 1) =
      shear t (mulI 1 ((shear t).symm fun _ => 1)) :=
    congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => shear t (L ((shear t).symm fun _ => 1))) h
  rw [h1, shear_apply, mulI_apply]
  apply Complex.ext <;> simp [shear_symm_apply]

/-- A generic path on the plane.  For the plane without marked points, the empty set `V` and the
standard area form, the paths `J` whose structure `J_{1/2}` at the origin is not the complex
structure form an open set, and they are dense among all the nearly symmetric paths: a nearly
symmetric path that is the complex structure there is the limit of its conjugates by the shears
`x + i y ↦ (x + y / (n + 1)) + i y`, which are nearly symmetric and are not.  So this property
holds for a generic path, although it fails for the complex structure itself, a nearly symmetric
path. -/
theorem holdsForGenericPath_apply_half_ne :
    HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) ∅ planeMetric Set.univ
        (fun J => (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ≠ mulI 1) ∧
      IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric
        (complexStructurePath (Fin 1 → ℂ)) ∧
      (complexStructurePath (Fin 1 → ℂ) (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hclosed : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) |
      (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1} :=
    @isClosed_eq ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) _ _ _ _ _ _ (continuous_apply_apply hs 0)
      continuous_const
  refine ⟨holdsForGenericPath_of_isOpen
    (G := {J | (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ≠ mulI 1})
    hclosed.isOpen_compl (fun J hJ => ?_) fun J hJ => hJ.2,
    isNearlySymmetricPathFor_one_mulI _, rfl⟩
  by_cases h : (J (1 / 2) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = mulI 1
  · have ht : Filter.Tendsto (fun n : ℕ => conjugatePath (shear (1 / ((n : ℝ) + 1))) J)
        Filter.atTop (𝓝 J) :=
      tendsto_conjugatePath (tendsto_shear.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (tendsto_shear_symm.comp tendsto_one_div_add_atTop_nhds_zero_nat) hJ.1.1
    refine mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun n =>
      ⟨⟨isNearlySymmetricPathFor_conjugatePath_shear _ hJ.1, fun _ _ => Set.mem_univ _⟩,
        fun heq => ?_⟩)
    have h5 : (⟨1 / ((n : ℝ) + 1), 1⟩ : ℂ) = mulI 1 (fun _ => 1) 0 :=
      (conjugatePath_shear_apply_one h (1 / ((n : ℝ) + 1))).symm.trans
        (congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L (fun _ => 1) 0) heq)
    rw [mulI_apply] at h5
    have h6 : 1 / ((n : ℝ) + 1) = 0 := by simpa using congrArg Complex.re h5
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hn.ne' h6
  · exact subset_closure ⟨hJ, h⟩

/-! #### Paths whose structures stay near the complex structure -/

/-- The real part of the derivative in `s`, at `s = 1/2` and at the origin, of the image of `i`
under `J_s`: a partial derivative of a coefficient of the path `J` on the plane. -/
noncomputable def sDerivRe (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) : ℝ :=
  (((iteratedFDerivWithin ℝ 1 (pathInChart 𝓘(ℝ, Fin 1 → ℂ) J 0)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (0 : Fin 1 → ℂ)).target)
      ((1 / 2 : ℝ), (0 : Fin 1 → ℂ))) (fun _ => (1, 0)) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (fun _ => Complex.I) 0).re

/-- This partial derivative depends continuously on the path. -/
theorem continuous_sDerivRe : Continuous sDerivRe := by
  have hp : ((1 / 2 : ℝ), (0 : Fin 1 → ℂ)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (0 : Fin 1 → ℂ)).target :=
    ⟨⟨by norm_num, by norm_num⟩, by rw [extChartAt_model_space_eq_id]; exact Set.mem_univ _⟩
  have hc := continuous_iteratedFDerivWithin_pathInChart 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) 0 1 hp
  have hc2 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × (Fin 1 → ℂ))
      ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => (m (fun _ => (1, 0)) (fun _ => Complex.I) 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp
      ((continuous_eval_const (fun _ => Complex.I)).comp (continuous_eval_const _)))
  exact hc2.comp hc

/-- For a path `J_s = L s` that does not depend on the point, it is the real part of the image
of `i` under the derivative of `L` at `s = 1/2`. -/
theorem sDerivRe_of_hasDerivAt {L : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {L' : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (h : HasDerivAt L L' (1 / 2)) :
    sDerivRe (fun s _ => L s) = (L' (fun _ => Complex.I) 0).re := by
  have hS : UniqueDiffWithinAt ℝ
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (0 : Fin 1 → ℂ)).target)
      ((1 / 2 : ℝ), (0 : Fin 1 → ℂ)) := by
    rw [extChartAt_model_space_eq_id]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _
      ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
  have hf : pathInChart 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) (fun s _ => L s) (0 : Fin 1 → ℂ) =
      L ∘ Prod.fst :=
    funext fun p => pathInChart_model (E := Fin 1 → ℂ) (fun s _ => L s) 0 p
  have hd : HasFDerivAt (L ∘ Prod.fst)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L').comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℂ))) ((1 / 2 : ℝ), (0 : Fin 1 → ℂ)) :=
    h.hasFDerivAt.comp ((1 / 2 : ℝ), (0 : Fin 1 → ℂ)) hasFDerivAt_fst
  unfold sDerivRe
  rw [iteratedFDerivWithin_one_apply hS, hf, hd.hasFDerivWithinAt.fderivWithin hS]
  simp

/-- The factor `1 + sin ((n + 2) (s - 1/2)) / (n + 2)`: within `1 / (n + 2)` of `1` for every
`s`, with derivative `1` at `s = 1/2`. -/
noncomputable def wiggle (n : ℕ) (s : ℝ) : ℝ :=
  1 + Real.sin ((n + 2) * (s - 1 / 2)) / (n + 2)

/-- The factors are within `1 / (n + 2)` of `1`. -/
theorem abs_wiggle_sub_one_le (n : ℕ) (s : ℝ) : |wiggle n s - 1| ≤ 1 / (n + 2) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  rw [wiggle, add_sub_cancel_left, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hn.le

/-- The factors are positive. -/
theorem wiggle_pos (n : ℕ) (s : ℝ) : 0 < wiggle n s := by
  have h := abs_le.mp (abs_wiggle_sub_one_le n s)
  have hn : (1 : ℝ) / (n + 2) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left <;> first | positivity | linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [h.1]

/-- The factors depend smoothly on `s`. -/
theorem contDiff_wiggle (n : ℕ) : ContDiff ℝ ∞ (wiggle n) := by
  unfold wiggle
  exact contDiff_const.add ((Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)

/-- The derivative of the factor at `s = 1/2` is `1`. -/
theorem hasDerivAt_wiggle (n : ℕ) : HasDerivAt (wiggle n) 1 (1 / 2) := by
  have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => ((n : ℝ) + 2) * (s - 1 / 2)) (((n : ℝ) + 2) * 1) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul ((n : ℝ) + 2)
  have h2 := (h1.sin.div_const ((n : ℝ) + 2)).const_add 1
  have h3 : Real.cos (((n : ℝ) + 2) * (1 / 2 - 1 / 2)) * (((n : ℝ) + 2) * 1) / ((n : ℝ) + 2) =
      1 := by
    rw [sub_self, mul_zero, Real.cos_zero, one_mul, mul_one, div_self hn]
  rw [h3] at h2
  exact h2

/-- The path of the stretched structures `x + i y ↦ -a y + i x / a` with the factor
`a = 1 + sin ((n + 2) (s - 1/2)) / (n + 2)`: its structures are close to the complex structure
of the plane, uniformly in `s`, while its derivative in `s` at `s = 1/2` does not tend to
zero. -/
noncomputable def wigglePath (n : ℕ) : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun s _ => stretchJ (wiggle n s)

/-- The wiggling path is a path of nearly symmetric almost complex structures on the plane, for
the empty set and the standard area form. -/
theorem isNearlySymmetricPathFor_wigglePath (n : ℕ) :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric (wigglePath n) := by
  refine ⟨⟨fun s hs p v =>
      (isNearlySymmetricPathFor_one_stretchJ (wiggle_pos n s)).1.1 s hs p v, ?_⟩,
    fun s _ x hx => absurd hx (Set.notMem_empty x),
    fun s hs => (isNearlySymmetricPathFor_one_stretchJ (wiggle_pos n s)).2.2 s hs⟩
  refine ContMDiff.contMDiffOn fun a => ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => (a.2.2 : Fin 1 → ℂ)) :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).comp contMDiff_snd
  have hα : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => -wiggle n a.1) :=
    (contDiff_wiggle n).neg.contMDiff.comp contMDiff_fst
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => (wiggle n a.1)⁻¹) :=
    ((contDiff_wiggle n).inv fun s => (wiggle_pos n s).ne').contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) =>
        stretchJ (wiggle n a.1) (a.2.2 : Fin 1 → ℂ)) := by
    unfold stretchJ
    exact ContMDiff.add
      (ContMDiff.smul hα ((ContinuousLinearMap.contMDiff _).comp hv))
      (ContMDiff.smul hβ ((ContinuousLinearMap.contMDiff _).comp hv))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

/-- Along the wiggling path, the derivative in `s` at `s = 1/2` of the real part of the image of
`i` is `-1`, for every `n`. -/
theorem sDerivRe_wigglePath (n : ℕ) : sDerivRe (wigglePath n) = -1 := by
  let A : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ =>
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj 0))
  let B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ =>
    (Complex.I • Complex.ofRealCLM).comp (Complex.reCLM.comp (ContinuousLinearMap.proj 0))
  have hneg : HasDerivAt (fun s => -wiggle n s) (-1) (1 / 2) := (hasDerivAt_wiggle n).neg
  have hinv : HasDerivAt (fun s => (wiggle n s)⁻¹) (-1 / wiggle n (1 / 2) ^ 2) (1 / 2) :=
    (hasDerivAt_wiggle n).inv (wiggle_pos n (1 / 2)).ne'
  have h1 : HasDerivAt (fun s => (-wiggle n s) • A + (wiggle n s)⁻¹ • B)
      ((-1 : ℝ) • A + (-1 / wiggle n (1 / 2) ^ 2) • B) (1 / 2) :=
    (hneg.smul_const A).add (hinv.smul_const B)
  have h2 : wigglePath n = fun s _ => (-wiggle n s) • A + (wiggle n s)⁻¹ • B := rfl
  rw [h2, sDerivRe_of_hasDerivAt h1]
  simp [A, B]

/-- Along the constant path at the complex structure of the plane this derivative is zero. -/
theorem sDerivRe_complexStructurePath : sDerivRe (complexStructurePath (Fin 1 → ℂ)) = 0 := by
  have h := sDerivRe_of_hasDerivAt (hasDerivAt_const (1 / 2 : ℝ) (mulI 1))
  rw [complexStructurePath_one]
  exact h.trans (by simp)

/-- Every open set of fields that contains the complex structure of the plane contains all the
structures of some wiggling path. -/
theorem exists_forall_wigglePath_mem {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (hU : IsOpen U) (h0U : complexStructure (d := 1) (Fin 1 → ℂ) ∈ U) :
    ∃ n : ℕ, ∀ s : ℝ, wigglePath n s ∈ U := by
  have h1 : constField (stretchJ 1) ∈ U := by
    rw [stretchJ_one]
    exact h0U
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_constField_stretchJ.preimage_mem_nhds (hU.mem_nhds h1))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, fun s => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have h2 : 1 / ((n : ℝ) + 2) < δ := by
    rw [div_lt_iff₀ hn2]
    have h3 : 1 < δ * n := by
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    nlinarith
  exact lt_of_le_of_lt (abs_wiggle_sub_one_le n s) h2

/-- The paths contained in a neighbourhood of the complex structure are not the paths near the
constant path at the complex structure.  On the plane without marked points, the property that
the derivative in `s` at `s = 1/2` of the real part of the image of `i` under `J_s` at the
origin is greater than `-1/2` holds for all the paths in an open set of paths around the constant
path at the complex structure.  Yet it does not hold for a generic path contained in a
neighbourhood `U` of the complex structure, whatever `U`: all the structures of some wiggling
path lie in `U`, this derivative is `-1` along it, and it is not a limit of paths with the
property. -/
theorem not_holdsForGenericPath_sDerivRe :
    (∃ W : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsOpen W ∧
        complexStructurePath (Fin 1 → ℂ) ∈ W ∧ ∀ J ∈ W, -1 / 2 < sDerivRe J) ∧
      ∀ U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsOpen U →
        complexStructure (d := 1) (Fin 1 → ℂ) ∈ U →
        ¬ HoldsForGenericPath.model (fun p : Fin 1 → ℂ => p) ∅ planeMetric U
          (fun J => -1 / 2 < sDerivRe J) := by
  refine ⟨⟨sDerivRe ⁻¹' Set.Ioi (-1 / 2), continuous_sDerivRe.isOpen_preimage _ isOpen_Ioi, ?_,
    fun J hJ => hJ⟩, ?_⟩
  · show -1 / 2 < sDerivRe (complexStructurePath (Fin 1 → ℂ))
    rw [sDerivRe_complexStructurePath]
    norm_num
  · intro U hU h0U hgen
    obtain ⟨n, hn⟩ := exists_forall_wigglePath_mem hU h0U
    have hmem := mem_closure_of_holdsForGenericPath hgen (J := wigglePath n)
      ⟨isNearlySymmetricPathFor_wigglePath n, fun s _ => hn s⟩
    have hclosed : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) |
        -1 / 2 ≤ sDerivRe J} := isClosed_le continuous_const continuous_sDerivRe
    have h3 : wigglePath n ∈ {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) |
        -1 / 2 ≤ sDerivRe J} :=
      closure_minimal (fun J' hJ' => le_of_lt hJ'.2) hclosed hmem
    have h4 : -1 / 2 ≤ sDerivRe (wigglePath n) := h3
    rw [sDerivRe_wigglePath] at h4
    norm_num at h4

end Plane

/-! ### Generic paths on the symmetric product of a Riemann surface -/

section Canonical

open NearlySymmetricPlane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {h : ∃ J, IsNearlySymmetric a b B V g J}
  {U : TopologicalSpace.OpenNhdsOf (complexStructure (d := d) (SymmetricProductSpace S d))}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}

/-- Example. On the symmetric product of a Riemann surface, the complex structure is a path of
nearly symmetric almost complex structures for every triple: it is the complex structure
everywhere, and off the diagonal, where the quotient map is a local biholomorphism, it tames the
form induced by the Kähler form. -/
theorem isNearlySymmetricPathFor_complexStructurePath (h : ∃ J, IsNearlySymmetric a b B V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (complexStructurePath (SymmetricProductSpace S d)) :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.choose_spec.1.2.2.2.1 g

/-- On the symmetric product, the complex structure is one of the nearly symmetric paths of a
triple contained in a neighbourhood of it: the space of paths of a generic one is not empty. -/
theorem complexStructurePath_mem_nearlySymmetricPaths_mk (h : ∃ J, IsNearlySymmetric a b B V g J) :
    complexStructurePath (SymmetricProductSpace S d) ∈
      nearlySymmetricPaths SymmetricProductSpace.mk V g (U : Set (EndomorphismField _ _)) :=
  ⟨isNearlySymmetricPathFor_complexStructurePath h, fun _ _ => U.mem⟩

/-- A path of nearly symmetric structures is a smooth path of almost complex structures each of
which, for `0 ≤ s ≤ 1`, is a nearly symmetric structure of the triple: the space of the paths of
a generic one is the space of the paths in `𝒥(j, η, V)`. -/
theorem isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
    (h : ∃ J, IsNearlySymmetric a b B V g J)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, IsNearlySymmetric a b B V g (J s) :=
  ⟨fun hJ => ⟨hJ.1, fun _ hs => ⟨h.choose_spec.1, isNearlySymmetricPathFor_const_apply hJ hs⟩⟩,
    fun hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).2.2.1 s hs, fun s hs => (hJ.2 s hs).2.2.2 s hs⟩⟩

/-- The space of the paths of a generic one, the paths in `𝒥(j, η, V)`, is the space of all the
nearly symmetric paths. -/
theorem nearlySymmetricPaths_setOf_isNearlySymmetric (h : ∃ J, IsNearlySymmetric a b B V g J) :
    nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} =
      nearlySymmetricPaths SymmetricProductSpace.mk V g Set.univ :=
  nearlySymmetricPaths_congr fun _ hF => ⟨fun _ => trivial, fun _ => ⟨h.choose_spec.1, hF⟩⟩

/-- A property holds for a generic path exactly when it holds for a generic one of all the
nearly symmetric paths. -/
theorem holdsForGenericPath_iff_model_univ :
    HoldsForGenericPath h P ↔
      HoldsForGenericPath.model SymmetricProductSpace.mk V g Set.univ P :=
  iff_of_eq (holdsForGenericPath_model_congr (nearlySymmetricPaths_setOf_isNearlySymmetric h))

/-- Value. On the symmetric product, the property that every path has holds for a generic
path. -/
theorem holdsForGenericPath_true : HoldsForGenericPath h fun _ => True :=
  holdsForGenericPath_of_forall fun _ _ => trivial

/-- Non-example. On the symmetric product, the property that no path has does not hold for a
generic path, whatever the triple. -/
theorem not_holdsForGenericPath_false_mk : ¬ HoldsForGenericPath h fun _ => False :=
  fun hP => not_holdsForGenericPath_false
    ⟨_, complexStructurePath_mem_nearlySymmetricPaths_mk (U := ⊤) h⟩
    (holdsForGenericPath_iff_model_univ.1 hP)

/-- What holds for a generic path holds for a generic one of the paths contained in any open set
of structures.  The paths contained in a small neighbourhood of the complex structure, from which
the Floer complexes are defined, are an instance. -/
theorem holdsForGenericPath_model_of_isOpen (hP : HoldsForGenericPath h P)
    {U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hU' : IsOpen U') :
    HoldsForGenericPath.model SymmetricProductSpace.mk V g U' P :=
  holdsForGenericPath_of_subset hU' (Set.subset_univ _) (holdsForGenericPath_iff_model_univ.1 hP)

/-- Genericity as countably many dense open sets: a property holds for a generic path exactly
when there are open dense sets of paths in `𝒥(j, η, V)`, countably many, whose common part is
dense and has the property. -/
theorem holdsForGenericPath_iff_exists_dense_open :
    HoldsForGenericPath h P ↔
      ∃ G : ℕ → Set (nearlySymmetricPaths SymmetricProductSpace.mk V g
          (Set.univ : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))),
        (∀ n, IsOpen (G n) ∧ Dense (G n)) ∧ Dense (⋂ n, G n) ∧
          ∀ J ∈ ⋂ n, G n, P (J : EndomorphismPath _ _) := by
  rw [holdsForGenericPath_iff_model_univ]
  constructor
  · rintro ⟨t, ht, htd, hP⟩
    obtain ⟨f, hf, rfl⟩ := isGδ_iff_eq_iInter_nat.1 ht
    exact ⟨f, fun n => ⟨hf n, htd.mono (Set.iInter_subset f n)⟩, htd, hP⟩
  · rintro ⟨f, hf, hd, hP⟩
    exact ⟨_, IsGδ.iInter_of_isOpen fun n => (hf n).1, hd, hP⟩

/-- On the symmetric product, a property that holds for a generic path holds for some nearly
symmetric path as near the complex structure as one likes. -/
theorem exists_of_holdsForGenericPath_mk (hP : HoldsForGenericPath h P) :
    ∃ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U) ∧ P J := by
  obtain ⟨J, hJ, hPJ⟩ := exists_of_holdsForGenericPath
    (holdsForGenericPath_model_of_isOpen hP U.isOpen)
    ⟨_, complexStructurePath_mem_nearlySymmetricPaths_mk h⟩
  exact ⟨J, hJ.1, hJ.2, hPJ⟩

/-- What holds for a generic path among all the nearly symmetric paths of a triple holds for a
generic path near the complex structure. -/
theorem holdsForGenericPath_of_univ
    (hP : HoldsForGenericPath.model SymmetricProductSpace.mk V g Set.univ P) :
    HoldsForGenericPath h P :=
  holdsForGenericPath_iff_model_univ.2 hP

/-- Example. On the first symmetric product of the plane, with the vertical lines of real part
`1` and `-1`, the marked points `-2`, `0`, `2`, the unordered tuples of one point of the three
disks about the marked points and the standard area form: a generic path is the complex
structure on these tuples. -/
theorem holdsForGenericPath_mk_image_disks :
    HoldsForGenericPath (NearlySymmetricTripleSanity.exists_isNearlySymmetric_iff.2
        NearlySymmetricTripleSanity.data_mk_image_disks)
      (fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ (SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) '' disks,
        ∀ v : Fin 1 → ℂ, J s x v = Complex.I • v) :=
  holdsForGenericPath_of_forall fun _ hJ => hJ.2.1

/-- For a triple, the taming condition is a condition at tuples of distinct points only: the open
set contains the diagonal, so no tuple with a repeated point, where the derivative of the
quotient map is singular, is off it. -/
theorem isNearlySymmetricPathFor_iff_injective (h : ∃ J, IsNearlySymmetric a b B V g J)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : Fin d → S, Function.Injective p →
        SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
          J s (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
  ⟨fun hJ => ⟨hJ.1, hJ.2.1, fun s hs p _ => hJ.2.2 s hs p⟩,
    fun hJ => ⟨hJ.1, hJ.2.1, fun s hs p hp => hJ.2.2 s hs p
      (by_contra fun hinj => hp (h.choose_spec.1.2.2.2.1 ⟨p, hinj, rfl⟩)) hp⟩⟩

/-- The open set of a triple may be as small as one likes.  For finitely many marked points off
the curves, a metric for which `i` is an isometry, and any open set `W` that contains the
diagonal and the divisors of the marked points, the part of `W` off two closed tori with these
off them is the open set of a triple, and the complex structure of the symmetric product is a
path of its space, in every set of structures that contains it. -/
theorem exists_triple_subset (hB : B.Finite) (hoff : Disjoint B (⋃ k, a k ∪ b k))
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hclosed : IsClosed (torus a ∪ torus b))
    {W : Set (SymmetricProductSpace S d)} (hW : IsOpen W)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆
      W \ (torus a ∪ torus b))
    (hdiv : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆
      W \ (torus a ∪ torus b)) :
    ∃ V' ⊆ W, (∃ J, IsNearlySymmetric a b B V' g J) ∧
      ∀ U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
        complexStructure (SymmetricProductSpace S d) ∈ U' →
        complexStructurePath (SymmetricProductSpace S d) ∈
          nearlySymmetricPaths SymmetricProductSpace.mk V' g U' := by
  have hd : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B
      (W \ (torus a ∪ torus b)) g :=
    ⟨hB, hoff, hW.sdiff hclosed, hdiag, hdiv, Set.disjoint_sdiff_left, hg⟩
  have h := NearlySymmetricTripleSanity.exists_isNearlySymmetric_iff.2 hd
  exact ⟨_, Set.sdiff_subset, h, fun U' hU =>
    ⟨isNearlySymmetricPathFor_complexStructurePath h, fun _ _ => hU⟩⟩

end Canonical

/-! ### Generic paths on the symmetric square of the plane -/

section Square

open NearlySymmetricPlane
open ShearedSquare (squareJ squareBump)
open VietaModel (vieta)
open NearlySymmetricTripleSanity (twoLines squareNeighbourhood)

/-- The unordered pairs of complex numbers close to each other or with product close to zero:
a neighbourhood of the diagonal and of the divisor of the marked point `0`. -/
def pairSet : Set (SymmetricProductSpace ℂ 2) :=
  (SymmetricProductSpace.mk : (Fin 2 → ℂ) → SymmetricProductSpace ℂ 2) '' (vieta ⁻¹'
    ({x : Fin 2 → ℂ | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}))

/-- Example. On the symmetric square of the plane, with the lines of real part `1` and `-1` for
both families and the marked point `0`, there are nearly symmetric structures for this
neighbourhood of the diagonal and of the divisor. -/
theorem exists_isNearlySymmetric_pairSet :
    ∃ J, IsNearlySymmetric twoLines twoLines {0} pairSet planeMetric J :=
  NearlySymmetricTripleSanity.exists_isNearlySymmetric_iff.2
    (NearlySymmetricTripleSanity.data_image_preimage VietaModel.continuous_vieta
      (fun p σ => SymmetricProductSanity.comp_perm
        SymmetricProductSanity.isSymmetricProduct_vieta p σ)
      NearlySymmetricTripleSanity.model_squareBump_and_not_compatible.1.1)

/-- Value in dimension two. On the symmetric square of the plane a nearly symmetric path is not
the complex structure at the pair `{2, -2}`: the bumped structure of the sum and the product,
carried to the symmetric square. -/
theorem exists_isNearlySymmetricPathFor_pair_ne :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (SymmetricProductSpace ℂ 2),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk pairSet planeMetric J ∧
      ¬ ∀ v : Fin 2 → ℂ,
        J (1 / 2) (SymmetricProductSpace.mk ![2, -2]) v = Complex.I • v := by
  have hq : ∀ p : Fin 2 → ℂ,
      ModuliTransport.realDiffeomorph (CoefficientDiffeomorph.square ω) (vieta p) =
        SymmetricProductSpace.mk p :=
    CoefficientDiffeomorph.square_vieta ω
  have hI := ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.square ω)
  obtain ⟨⟨-, hJ⟩, -, -⟩ := NearlySymmetricTripleSanity.model_squareBump_and_not_compatible
  refine ⟨_, NearlySymmetricTransport.isNearlySymmetricPathFor_transport hq hI hJ, fun h => ?_⟩
  have hne : squareJ squareBump (vieta ![2, -2]) ![1, 0] ≠ Complex.I • ![1, 0] := by
    intro he
    have e : vieta ![2, -2] = ![0, -4] := by
      funext k
      fin_cases k <;> norm_num [vieta]
    rw [e, ShearedSquare.squareJ_apply, ShearedSquare.squareBump_pair] at he
    simpa using congrFun he 1
  obtain ⟨u, hu⟩ := NearlySymmetricTransport.exists_transport_apply_ne hI
    (J := fun _ => squareJ squareBump) (s := 1 / 2) hne
  rw [hq] at hu
  exact hu (h u)

/-- Example in dimension two. On the symmetric square of the plane a generic path is the complex
structure at the pairs of the neighbourhood of the diagonal and of the divisor, but being the
complex structure at the pair `{2, -2}` outside it does not hold for a generic path, although it
holds for the complex structure, a path of the space. -/
theorem holdsForGenericPath_square :
    HoldsForGenericPath exists_isNearlySymmetric_pairSet
        (fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ pairSet, ∀ v : Fin 2 → ℂ,
          J s x v = Complex.I • v) ∧
      ¬ HoldsForGenericPath exists_isNearlySymmetric_pairSet
        (fun J => ∀ v : Fin 2 → ℂ,
          J (1 / 2) (SymmetricProductSpace.mk ![2, -2]) v = Complex.I • v) ∧
      complexStructurePath (SymmetricProductSpace ℂ 2) ∈
        nearlySymmetricPaths SymmetricProductSpace.mk pairSet planeMetric Set.univ := by
  refine ⟨holdsForGenericPath_of_forall fun _ hJ => hJ.2.1, fun hP => ?_,
    isNearlySymmetricPathFor_complexStructurePath exists_isNearlySymmetric_pairSet,
    fun _ _ => Set.mem_univ _⟩
  obtain ⟨J, hJ, hne⟩ := exists_isNearlySymmetricPathFor_pair_ne
  have hmem := mem_closure_of_holdsForGenericPath_univ (holdsForGenericPath_iff_model_univ.1 hP) hJ
  refine hne fun v => ?_
  have hclosed : IsClosed {J' : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (SymmetricProductSpace ℂ 2) |
      J' (1 / 2) (SymmetricProductSpace.mk ![2, -2]) v = Complex.I • v} :=
    isClosed_eq (X := Fin 2 → ℂ)
      (((ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) v).continuous).comp
        (continuous_apply_point (E := Fin 2 → ℂ) (X := SymmetricProductSpace ℂ 2)
          ⟨by norm_num, by norm_num⟩ _))
      continuous_const
  exact closure_minimal (fun J' hJ' => hJ'.2 v) hclosed hmem

/-- Example in dimension two with a marked point in every region. With the marked points `-2`,
`0`, `2`, one in each of the three regions of the two lines, and the neighbourhood of the
diagonal and of their divisors, there are nearly symmetric structures, and the complex structure
of the symmetric square is a path of the space. -/
theorem complexStructurePath_mem_square :
    MeetsEveryRegion twoLines twoLines marked ∧
      complexStructurePath (SymmetricProductSpace ℂ 2) ∈
        nearlySymmetricPaths SymmetricProductSpace.mk
          ((SymmetricProductSpace.mk : (Fin 2 → ℂ) → SymmetricProductSpace ℂ 2) ''
            (vieta ⁻¹' squareNeighbourhood))
          planeMetric Set.univ :=
  ⟨NearlySymmetricTripleSanity.meetsEveryRegion_twoLines,
    isNearlySymmetricPathFor_complexStructurePath
      ⟨_, NearlySymmetricTripleSanity.isNearlySymmetric_square⟩,
    fun _ _ => Set.mem_univ _⟩

end Square

/-! ### Generic paths on the diagram of genus one of the three-sphere -/

section Torus

open TorusShear

/-- Example. On the closed torus with the meridian and the longitude through `(1, 1)` and the
marked point `(-1, -1)`, the corner set and the flat metric give nearly symmetric structures,
among them the complex structure, and the marked point is in the one region of the diagram. -/
theorem isNearlySymmetric_torus :
    IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet AngleTorus.flatMetric
        (complexStructure (SymmetricProductSpace AngleTorus 1)) ∧
      MeetsEveryRegion alphaCurve betaCurve markedPoint := by
  refine ⟨⟨⟨Set.finite_singleton _, ?_, isNearlySymmetricData_cornerSet⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I isNearlySymmetricData_cornerSet.2.1 _⟩,
    fun _ hx => marked_mem_connectedComponentIn hx⟩
  exact disjoint_markedPoint

/-- On the torus diagram, all the structures of a generic one of the paths contained in an open
set lie in it. -/
theorem holdsForGenericPath_model_torus_mem
    (U : TopologicalSpace.OpenNhdsOf
      (complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))) :
    HoldsForGenericPath.model SymmetricProductSpace.mk TorusShear.cornerSet AngleTorus.flatMetric
      (U : Set (EndomorphismField _ _)) fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U :=
  holdsForGenericPath_of_forall_mem fun _ hJ s hs => hJ.2 s hs

/-- On the torus diagram, being contained in a small neighbourhood of the complex structure does
not hold for a generic path: the complex structure sheared at the crossing is a nearly symmetric
path, and paths near it are not near the complex structure. -/
theorem not_holdsForGenericPath_torus_mem
    (h : ∃ J, IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet
      AngleTorus.flatMetric J) :
    ∃ U : TopologicalSpace.OpenNhdsOf
        (complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1)),
      ¬ HoldsForGenericPath h fun J => ∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U := by
  set I₀ : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1) crossing
  set J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
    shearedPath (fun s => s) (complexStructurePath (SymmetricProductSpace AngleTorus 1))
  have hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk TorusShear.cornerSet
      AngleTorus.flatMetric J :=
    isNearlySymmetricPathFor_shearedPath contDiff_id
      (fun x hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I
      (ComplexStructurePath.isNearlySymmetricPathFor_smul_I
        isNearlySymmetricData_cornerSet.2.1 AngleTorus.flatMetric)
  have hne : (J (1 / 2) crossing : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ≠ I₀ := fun he =>
    shearedPath_ne (τ := fun s => s) (s := 1 / 2) (by norm_num) (fun _ => rfl)
      fun v => ContinuousLinearMap.ext_iff.1 he v
  set r : ℝ := dist (α := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (J (1 / 2) crossing) I₀ / 2 with hr
  have hr0 : 0 < r := half_pos (dist_pos.2 hne)
  have hd : Continuous fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => dist L I₀ :=
    continuous_id.dist continuous_const
  refine ⟨⟨⟨{F | dist (α := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (F crossing) I₀ < r},
      isOpen_lt (hd.comp (continuous_field_apply (E := Fin 1 → ℂ) crossing)) continuous_const⟩,
    ?_⟩, fun hP => ?_⟩
  · show dist I₀ I₀ < r
    rw [dist_self]
    exact hr0
  · have hclosed : IsClosed {J' : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
        (SymmetricProductSpace AngleTorus 1) |
          dist (α := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (J' (1 / 2) crossing) I₀ ≤ r} :=
      isClosed_le (hd.comp (continuous_apply_point (E := Fin 1 → ℂ) (s := 1 / 2)
        ⟨by norm_num, by norm_num⟩ crossing)) continuous_const
    have h2 := closure_minimal (fun J' hJ' => by
        have hlt : dist (α := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (J' (1 / 2) crossing) I₀ < r :=
          hJ'.2 (1 / 2) ⟨by norm_num, by norm_num⟩
        exact hlt.le)
      hclosed (mem_closure_of_holdsForGenericPath_univ
        (holdsForGenericPath_iff_model_univ.1 hP) hJ)
    have h3 : 2 * r ≤ r := by
      rw [hr, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      exact h2
    linarith

/-- On the torus diagram, the property that no path has does not hold for a generic path. -/
theorem not_holdsForGenericPath_torus_false
    (h : ∃ J, IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet
      AngleTorus.flatMetric J) :
    ¬ HoldsForGenericPath h fun _ => False :=
  not_holdsForGenericPath_false_mk

/-- The shear field times a number has smooth coefficients in every chart. -/
theorem contDiffOn_shearGenerator (c : ℝ) (x₀ : SymmetricProductSpace AngleTorus 1) :
    ContDiffOn ℝ ∞ (PathCoefficients.coefficients (E := Fin 1 → ℂ)
        (fun _ x => c • shearGenerator x) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target) := by
  refine PathCoefficients.contDiffOn_coefficients ?_ x₀
  refine ((contMDiff_shearVector 0 (τ := fun _ => c) contDiff_const).contMDiffOn).congr
    fun a _ => ?_
  have key : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ),
      (c • L) v = (0 : ℝ) • v + c • L v := fun L v => by simp
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ _))

/-- A conjugate by shears is a polynomial of degree two in their parameter. -/
theorem shearAt_comp_eq (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (t : ℝ)
    (x : SymmetricProductSpace AngleTorus 1) :
    (shearAt t x).comp (L.comp (shearAt (-t) x)) =
      L + t • (((1 : ℝ) • shearGenerator x).comp L +
          (1 : ℝ) • L.comp ((-1 : ℝ) • shearGenerator x)) +
        t ^ 2 • ((1 : ℝ) • shearGenerator x).comp (L.comp ((-1 : ℝ) • shearGenerator x)) := by
  ext v
  simp [shearAt, smul_smul, sq]
  ring

/-- Composites of families with smooth coefficients have smooth coefficients. -/
theorem contDiffOn_comp {F G : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {x₀ : SymmetricProductSpace AngleTorus 1}
    (hF : ContDiffOn ℝ ∞ (PathCoefficients.coefficients F x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target))
    (hG : ContDiffOn ℝ ∞ (PathCoefficients.coefficients G x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target)) :
    ContDiffOn ℝ ∞ (PathCoefficients.coefficients (fun s x => (F s x).comp (G s x)) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target) :=
  (hF.clm_comp hG).congr fun _ hp => PathCoefficients.coefficients_comp _ _ _ hp.2

/-- The conjugates of a nearly symmetric path by the shears with small parameters tend to it. -/
theorem tendsto_shearedPath
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk TorusShear.cornerSet
      AngleTorus.flatMetric J) :
    Filter.Tendsto (β := EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))
      (fun n : ℕ => shearedPath (fun _ => 1 / ((n : ℝ) + 1)) J) Filter.atTop (𝓝 J) := by
  let N : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun _ x => (1 : ℝ) • shearGenerator x
  let M : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun _ x => (-1 : ℝ) • shearGenerator x
  let K : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x := J
  have hK := fun x₀ => PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀
  have hA : ∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients
      (fun s x => (N s x).comp (K s x) + (1 : ℝ) • (K s x).comp (M s x)) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target) := fun x₀ => by
    rw [PathCoefficients.coefficients_add_smul (fun s x => (N s x).comp (K s x))
      (fun s x => (K s x).comp (M s x))]
    exact (contDiffOn_comp (contDiffOn_shearGenerator 1 x₀) (hK x₀)).add
      ((contDiffOn_comp (hK x₀) (contDiffOn_shearGenerator (-1) x₀)).const_smul (1 : ℝ))
  have hB : ∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients
      (fun s x => (N s x).comp ((K s x).comp (M s x))) x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target) := fun x₀ =>
    contDiffOn_comp (contDiffOn_shearGenerator 1 x₀)
      (contDiffOn_comp (hK x₀) (contDiffOn_shearGenerator (-1) x₀))
  have ht := tendsto_add_smul (E := Fin 1 → ℂ) (X := SymmetricProductSpace AngleTorus 1)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (J := J) (A := fun s x => (N s x).comp (K s x) + (1 : ℝ) • (K s x).comp (M s x))
    (B := fun s x => (N s x).comp ((K s x).comp (M s x)))
    (fun x₀ => (hK x₀).congr fun p _ =>
      congrFun (pathInChart_eq_coefficients (E := Fin 1 → ℂ) _ x₀) p)
    (fun x₀ => (hA x₀).congr fun p _ =>
      congrFun (pathInChart_eq_coefficients (E := Fin 1 → ℂ) _ x₀) p)
    (fun x₀ => (hB x₀).congr fun p _ =>
      congrFun (pathInChart_eq_coefficients (E := Fin 1 → ℂ) _ x₀) p)
  refine ht.congr fun n => ?_
  funext s x
  exact (shearAt_comp_eq (J s x) _ x).symm

/-- A generic path on the torus diagram differs from the complex structure at the crossing of
the two curves, and so does a generic one of the paths contained in any neighbourhood of the
complex structure, although the complex structure itself is such a path: this property holds on
an open set of paths, in which the nearly symmetric paths are dense, because their conjugates by
small shears are again such paths. -/
theorem holdsForGenericPath_torus_crossing_ne
    (h : ∃ J, IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet
      AngleTorus.flatMetric J)
    (U : TopologicalSpace.OpenNhdsOf
      (complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))) :
    HoldsForGenericPath.model SymmetricProductSpace.mk TorusShear.cornerSet AngleTorus.flatMetric
        (U : Set (EndomorphismField _ _))
        (fun J => ¬ ∀ v : Fin 1 → ℂ, J (1 / 2) crossing v = Complex.I • v) ∧
      HoldsForGenericPath h (fun J => ¬ ∀ v : Fin 1 → ℂ,
        J (1 / 2) crossing v = Complex.I • v) ∧
      complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈
        nearlySymmetricPaths SymmetricProductSpace.mk TorusShear.cornerSet AngleTorus.flatMetric
          (U : Set (EndomorphismField _ _)) := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc : ∀ v : Fin 1 → ℂ, Continuous fun J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
      (SymmetricProductSpace AngleTorus 1) => (J (1 / 2) crossing v : Fin 1 → ℂ) := fun v =>
    ((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) v).continuous).comp
      (continuous_apply_point (E := Fin 1 → ℂ) (X := SymmetricProductSpace AngleTorus 1) hs
        crossing)
  have hG : IsOpen {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) |
      ¬ ∀ v : Fin 1 → ℂ, J (1 / 2) crossing v = Complex.I • v} := by
    refine isOpen_compl_iff.2 (?_ : IsClosed {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
      (SymmetricProductSpace AngleTorus 1) | ∀ v : Fin 1 → ℂ,
        J (1 / 2) crossing v = Complex.I • v})
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v =>
      isClosed_eq (X := Fin 1 → ℂ) (hc v) continuous_const
  suffices hmodel : ∀ U : TopologicalSpace.OpenNhdsOf
      (complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1)),
      HoldsForGenericPath.model SymmetricProductSpace.mk TorusShear.cornerSet
        AngleTorus.flatMetric (U : Set (EndomorphismField _ _))
        (fun J => ¬ ∀ v : Fin 1 → ℂ, J (1 / 2) crossing v = Complex.I • v) from
    ⟨hmodel U, holdsForGenericPath_iff_model_univ.2 (hmodel ⊤),
      complexStructurePath_mem_nearlySymmetricPaths_mk h⟩
  intro U
  refine holdsForGenericPath_of_isOpen hG (fun J hJ => ?_) fun J hJ => hJ.2
  by_cases hJc : ∀ v : Fin 1 → ℂ, J (1 / 2) crossing v = Complex.I • v
  · have hns : ∀ n : ℕ, IsNearlySymmetricPathFor SymmetricProductSpace.mk TorusShear.cornerSet
        AngleTorus.flatMetric
        (shearedPath (fun _ => 1 / ((n : ℝ) + 1)) J) := fun n =>
      isNearlySymmetricPathFor_shearedPath contDiff_const
        (fun x hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I hJ.1
    have ht : Filter.Tendsto (fun n : ℕ =>
        (⟨shearedPath (fun _ => 1 / ((n : ℝ) + 1)) J, hns n, fun _ _ => Set.mem_univ _⟩ :
          nearlySymmetricPaths SymmetricProductSpace.mk TorusShear.cornerSet
              AngleTorus.flatMetric Set.univ))
        Filter.atTop (𝓝 ⟨J, hJ.1, fun _ _ => Set.mem_univ _⟩) :=
      tendsto_subtype_rng.2 (tendsto_shearedPath hJ.1)
    have hmem := ht.eventually ((isOpen_nearlySymmetricPaths U.isOpen).mem_nhds hJ)
    refine mem_closure_of_tendsto (tendsto_shearedPath hJ.1) (hmem.mono fun n hn => ⟨hn, ?_⟩)
    exact shearedPath_ne (by positivity) hJc
  · exact subset_closure ⟨hJ, hJc⟩

/-- So being the complex structure at the crossing does not hold for a generic path. -/
theorem not_holdsForGenericPath_torus_crossing_eq
    (h : ∃ J, IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet
      AngleTorus.flatMetric J) :
    ¬ HoldsForGenericPath h fun J => ∀ v : Fin 1 → ℂ,
        J (1 / 2) crossing v = Complex.I • v := by
  intro hq
  have heq := holdsForGenericPath_iff_model_univ.1 hq
  obtain ⟨hne, -, hi⟩ := holdsForGenericPath_torus_crossing_ne h ⊤
  obtain ⟨J, hJ, hPJ⟩ := exists_of_holdsForGenericPath hne ⟨_, hi⟩
  have hc := continuous_apply_point (E := Fin 1 → ℂ) (X := SymmetricProductSpace AngleTorus 1)
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩ crossing
  refine hPJ fun v => ?_
  have hclosed : IsClosed {J' : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
      (SymmetricProductSpace AngleTorus 1) | J' (1 / 2) crossing v = Complex.I • v} :=
    isClosed_eq (X := Fin 1 → ℂ)
      (((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) v).continuous).comp hc)
      continuous_const
  exact closure_minimal (fun J' hJ' => hJ'.2 v) hclosed
    (mem_closure_of_holdsForGenericPath heq hJ)

/-- Generic is a countable condition: on the torus diagram a generic path sends the horizontal
vector at the crossing, at the time `1/2`, to one with irrational horizontal part.  The paths for
which this part is rational are dense too, so no open dense set of paths would do. -/
theorem holdsForGenericPath_torus_irrational
    (h : ∃ J, IsNearlySymmetric alphaCurve betaCurve markedPoint TorusShear.cornerSet
      AngleTorus.flatMetric J) :
    HoldsForGenericPath h fun J => Irrational (horizontalImage (J (1 / 2) crossing)).re := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine holdsForGenericPath_iff_model_univ.2
    ⟨{J | Irrational (horizontalImage (J.1 (1 / 2) crossing)).re},
      IsGδ.setOfPred_irrational.preimage (Complex.continuous_re.comp
        (continuous_horizontalImage.comp ((continuous_apply_point (E := Fin 1 → ℂ)
          (X := SymmetricProductSpace AngleTorus 1) hs crossing).comp continuous_subtype_val))),
      ?_, fun _ hJ => hJ⟩
  rintro ⟨J, hJ, hU⟩
  set w : ℂ := horizontalImage (J (1 / 2) crossing)
  choose q hq hwq hqw using fun n : ℕ => exists_irrational_btwn
    (lt_add_of_pos_right w.re (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  have hlim : Filter.Tendsto (fun n => (q n - w.re) / w.im) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto q Filter.atTop (𝓝 w.re) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add w.re)
        (fun n => (hwq n).le) fun n => (hqw n).le
    simpa using (h1.sub_const w.re).div_const w.im
  let F : ℕ → EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) := fun n =>
    shearedFamily (fun _ => (q n - w.re) / w.im * 1) J
  have hF : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk TorusShear.cornerSet
      AngleTorus.flatMetric (F n) := fun n => isNearlySymmetricPathFor_shearedPath contDiff_const
    (fun x hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I hJ
  have hFJ : Filter.Tendsto F Filter.atTop (𝓝 J) :=
    (tendsto_nhds_iff_tendstoUniformlyOn _).2 fun x₀ k K hK hKs => by
      simp only [pathInChart_eq_coefficients]
      exact tendstoUniformlyOn_shearedFamily (b := fun _ => 1) contDiff_const
        (uniqueDiffOn_Icc zero_lt_one) hJ.1.2 hlim x₀ k hK hKs
  have hre : ∀ n, (horizontalImage (F n (1 / 2) crossing)).re = q n := fun n =>
    re_horizontalImage_shearedFamily (τ := fun _ => (q n - w.re) / w.im * 1) (J := J)
      (fun v => hJ.1.1 _ hs crossing v) (mul_one _)
  have hsub : Filter.Tendsto (fun n => (⟨F n, hF n, fun _ _ => Set.mem_univ _⟩ :
      nearlySymmetricPaths SymmetricProductSpace.mk TorusShear.cornerSet AngleTorus.flatMetric
        Set.univ)) Filter.atTop (𝓝 ⟨J, hJ, hU⟩) := tendsto_subtype_rng.2 hFJ
  exact mem_closure_of_tendsto hsub (Filter.Eventually.of_forall fun n =>
    (congrArg Irrational (hre n)).mpr (hq n))

end Torus

/-! ### Heegaard diagrams with analytic data -/

/-- For a Heegaard diagram of a three-manifold with analytic data, the property `P` holds for a
generic path in the sense of `AnalyticDiagram.HoldsForGenericPath`, that is near the complex
structure, exactly when for some neighbourhood `U` of the complex structure a generic path has the
property as soon as it is contained in `U`. -/
theorem analyticDiagram_holdsForGenericPath_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) {P : D.StructurePath → Prop} :
    D.HoldsForGenericPath P ↔
      ∃ U : TopologicalSpace.OpenNhdsOf (complexStructure D.SymProduct),
        HoldsForGenericPath D.exists_isNearlySymmetric fun J =>
          (∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U) → P J := by
  have h (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct))
      (hU : IsOpen U) :
      HoldsForGenericPath.model SymmetricProductSpace.mk D.nearDiagonal D.metric
          ({F | IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked
            D.nearDiagonal D.metric F} ∩ U) P ↔
        HoldsForGenericPath D.exists_isNearlySymmetric fun J =>
          (∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U) → P J := by
    refine Iff.trans (iff_of_eq (holdsForGenericPath_model_congr (nearlySymmetricPaths_congr ?_)))
      ((holdsForGenericPath_iff_imp hU).trans holdsForGenericPath_iff_model_univ.symm)
    exact fun F hF => ⟨fun h => h.2, fun h => ⟨⟨D.exists_isNearlySymmetric.choose_spec.1, hF⟩, h⟩⟩
  exact ⟨fun ⟨U, hU, hj, hP⟩ => ⟨⟨⟨U, hU⟩, hj⟩, (h U hU).1 hP⟩,
    fun ⟨U, hP⟩ => ⟨U, U.isOpen, U.mem, (h U U.isOpen).2 hP⟩⟩

/-- **The form of Theorem 3.4.** On a Heegaard diagram whose curves cross transversally, with fixed
`(j, η, V)`, let the moduli space `M_J(φ)` of each of countably many classes `φ` of disks have a
property, such as being smoothly cut out, for a generic path `J`.  Then for a generic path all of
them have it, and the paths of `(j, η, V)`-nearly symmetric structures for which all have it are
dense in the `C^∞` topology. -/
theorem holdsForGenericPath_forall_moduliSpace {D : FloerAnalysis.PointedDiagram}
    (A : FloerAnalysis.NearlySymmetricData D) {ι : Type*} [Countable ι] {x y : ι → D.Generator}
    (φ : ∀ i, WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x i).1
      (y i).1)
    (P : ι → Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → Prop)
    (h : ∀ i, HoldsForGenericPath A.exists_isNearlySymmetric fun J =>
      P i (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ _ _ (φ i))) :
    HoldsForGenericPath A.exists_isNearlySymmetric (fun J =>
        ∀ i, P i (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ _ _ (φ i))) ∧
      Dense {J : {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) //
        A.IsPath J} | ∀ i, P i (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 _ _ _ _ (φ i))} := by
  have hP := A.holdsForGenericPath_forall h
  refine ⟨hP, fun J => closure_subtype.2 (closure_mono ?_ (mem_closure_of_holdsForGenericPath
    (holdsForGenericPath_iff_model_univ.1 hP) ⟨J.2, fun _ _ => Set.mem_univ _⟩))⟩
  exact fun K hK => ⟨⟨K, hK.1.1⟩, hK.2, rfl⟩

end GenericPathSanity
end HeegaardFloer
