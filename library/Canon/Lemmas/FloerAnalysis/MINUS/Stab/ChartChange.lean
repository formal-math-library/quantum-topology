/-
A path of almost complex structures changed inside one chart.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Changing a path inside a chart

Let `Z` be a diffeomorphism of an open set of a manifold `M` onto one of `X` and `A` a field of
endomorphisms of the tangent spaces of `M`.  The path that is `J` outside the image of `Z` and
the image of `A` on it is a path of almost complex structures when `A` squares to `-1` and its
image is `J` off a compact subset of the domain.

## Main definitions and results

* `FloerAnalysis.Stab.chartChange`: the changed path.
* `FloerAnalysis.Stab.chartChange_apply`: it is the image of `A`.
* `FloerAnalysis.Stab.isAlmostComplexPath_chartChange`: it is an almost complex path.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Stab

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

variable (IM E) in
/-- The derivative of a map into `X`, between the model spaces. -/
abbrev chartDeriv (Z : M → X) (q : M) : EM →L[ℝ] E :=
  mfderiv IM 𝓘(ℝ, E) Z q

variable (IM E) in
/-- The derivative of a map from `X`, between the model spaces. -/
abbrev chartDerivInv (W : X → M) (x : X) : E →L[ℝ] EM :=
  mfderiv 𝓘(ℝ, E) IM W x

open Classical in
variable (IM) in
/-- The changed path between the model spaces. -/
def chartChangeMap (Z : OpenPartialHomeomorph M X) (A : M → EM →L[ℝ] EM)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (s : ℝ) (x : X) :
    E →L[ℝ] E :=
  if x ∈ Z.target then
    (chartDeriv IM E Z (Z.symm x)).comp ((A (Z.symm x)).comp (chartDerivInv IM E Z.symm x))
  else (show E →L[ℝ] E from J s x)

variable (IM) in
/-- The path that is the image of the field `A` on the target of `Z` and `J` elsewhere. -/
def chartChange (Z : OpenPartialHomeomorph M X) (A : M → EM →L[ℝ] EM)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun s x => (chartChangeMap IM Z A J s x : E →L[ℝ] E)

variable {Z : OpenPartialHomeomorph M X} {A : M → EM →L[ℝ] EM}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Off the target the path is unchanged. -/
theorem chartChange_of_notMem (s : ℝ) {x : X} (hx : x ∉ Z.target) (u : E) :
    chartChange IM Z A J s x u = J s x u := by
  show chartChangeMap IM Z A J s x u = _
  rw [chartChangeMap, if_neg hx]
  rfl

variable [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X]
  (hZ : ContMDiffOn IM 𝓘(ℝ, E) ∞ Z Z.source) (hZ' : ContMDiffOn 𝓘(ℝ, E) IM ∞ Z.symm Z.target)

include hZ hZ' in
omit [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The chart is differentiable both ways. -/
theorem mdifferentiable_chart : Z.MDifferentiable IM 𝓘(ℝ, E) :=
  ⟨hZ.mdifferentiableOn (by simp), hZ'.mdifferentiableOn (by simp)⟩

include hZ hZ' in
omit [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivatives of the chart and of its inverse are inverse to each other. -/
theorem chartDeriv_inverse {q : M} (hq : q ∈ Z.source) :
    (∀ u : EM, chartDerivInv IM E Z.symm (Z q) (chartDeriv IM E Z q u) = u) ∧
      ∀ v : E, chartDeriv IM E Z q (chartDerivInv IM E Z.symm (Z q) v) = v := by
  refine ⟨fun u => ContinuousLinearMap.ext_iff.1
    ((mdifferentiable_chart hZ hZ').symm_comp_deriv hq) u, fun v => ?_⟩
  have h := (mdifferentiable_chart hZ hZ').comp_symm_deriv (Z.map_source hq)
  rw [Z.left_inv hq] at h
  exact ContinuousLinearMap.ext_iff.1 h v

include hZ hZ' in
omit [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **On the target the path is the image of `A`.** -/
theorem chartChange_apply (s : ℝ) {q : M} (hq : q ∈ Z.source) (u : EM) :
    chartChange IM Z A J s (Z q) (chartDeriv IM E Z q u) = chartDeriv IM E Z q (A q u) := by
  show chartChangeMap IM Z A J s (Z q) _ = _
  rw [chartChangeMap, if_pos (Z.map_source hq), Z.left_inv hq]
  show chartDeriv IM E Z q (A q (chartDerivInv IM E Z.symm (Z q) (chartDeriv IM E Z q u))) = _
  rw [(chartDeriv_inverse hZ hZ' hq).1 u]

include hZ hZ' in
omit [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where the image of `A` is `J` the path is unchanged. -/
theorem chartChange_eq {s : ℝ} {x : X}
    (h : ∀ q ∈ Z.source, Z q = x → ∀ u : EM,
      chartDeriv IM E Z q (A q u) = J s (Z q) (chartDeriv IM E Z q u))
    (v : E) : chartChange IM Z A J s x v = J s x v := by
  by_cases hx : x ∈ Z.target
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Z.source, Z q = x :=
      ⟨Z.symm x, Z.map_target hx, Z.right_inv hx⟩
    rw [← (chartDeriv_inverse hZ hZ' hq).2 v]
    exact (chartChange_apply hZ hZ' s hq _).trans (h q hq rfl _)
  · exact chartChange_of_notMem s hx v

include hZ hZ' in
/-- The changed path is smooth over the target. -/
theorem contMDiffOn_chartChange_target
    (hA : ContMDiffOn IM.tangent IM.tangent ∞
      (fun w : TangentBundle IM M => (⟨w.1, A w.1 w.2⟩ : TangentBundle IM M))
      (Bundle.TotalSpace.proj ⁻¹' Z.source)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z A J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Z.target) := by
  set D : Set (ℝ × TangentBundle 𝓘(ℝ, E) X) :=
    (Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Z.target
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) IM.tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        tangentMapWithin 𝓘(ℝ, E) IM Z.symm Z.target a.2) D :=
    (hZ'.contMDiffOn_tangentMapWithin le_rfl Z.open_target.uniqueMDiffOn).comp
      contMDiff_snd.contMDiffOn fun a ha => ha.2
  have h2 := hA.comp h1 fun a ha => Z.map_target ha.2
  have h3 := (hZ.contMDiffOn_tangentMapWithin le_rfl Z.open_source.uniqueMDiffOn).comp h2
    fun a ha => Z.map_target ha.2
  refine h3.congr fun a ha => ?_
  have ht : a.2.1 ∈ Z.target := ha.2
  refine Bundle.TotalSpace.ext (Z.right_inv ht).symm (heq_of_eq ?_)
  show chartChangeMap IM Z A J a.1 a.2.1 a.2.2 =
    mfderivWithin IM 𝓘(ℝ, E) Z Z.source (Z.symm a.2.1)
      (A (Z.symm a.2.1) (mfderivWithin 𝓘(ℝ, E) IM Z.symm Z.target a.2.1 a.2.2))
  rw [chartChangeMap, if_pos ht,
    mfderivWithin_of_mem_nhds (Z.open_source.mem_nhds (Z.map_target ht)),
    mfderivWithin_of_mem_nhds (Z.open_target.mem_nhds ht)]
  rfl

include hZ hZ' in
/-- **The changed path is a smooth path of almost complex structures.** -/
theorem isAlmostComplexPath_chartChange [T2Space X]
    (hA : ContMDiffOn IM.tangent IM.tangent ∞
      (fun w : TangentBundle IM M => (⟨w.1, A w.1 w.2⟩ : TangentBundle IM M))
      (Bundle.TotalSpace.proj ⁻¹' Z.source))
    (hsq : ∀ q ∈ Z.source, ∀ u : EM, A q (A q u) = -u) (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    {K : Set M} (hK : IsCompact K) (hKZ : K ⊆ Z.source)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Z.source, q ∉ K → ∀ u : EM,
      chartDeriv IM E Z q (A q u) = J s (Z q) (chartDeriv IM E Z q u)) :
    IsAlmostComplexPath 𝓘(ℝ, E) (chartChange IM Z A J) := by
  refine ⟨fun s hs x v => ?_, ?_⟩
  · suffices h : ∀ w : E,
        chartChange IM Z A J s x (chartChange IM Z A J s x w) = -w from h v
    intro w
    by_cases hx : x ∈ Z.target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Z.source, Z q = x :=
        ⟨Z.symm x, Z.map_target hx, Z.right_inv hx⟩
      rw [← (chartDeriv_inverse hZ hZ' hq).2 w, chartChange_apply hZ hZ' s hq]
      exact (chartChange_apply hZ hZ' s hq _).trans
        ((congrArg _ (hsq q hq _)).trans (map_neg _ _))
    · exact (chartChange_of_notMem s hx _).trans
        ((congrArg _ (chartChange_of_notMem s hx w)).trans (hJ.1 s hs x w))
  · have hcl : IsClosed (Z '' K) :=
      (hK.image_of_continuousOn (Z.continuousOn.mono hKZ)).isClosed
    have hproj : Continuous (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X => a.2.1) :=
      (FiberBundle.continuous_proj _ _).comp continuous_snd
    have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
          (⟨a.2.1, chartChange IM Z A J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
        ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' (Z '' K)ᶜ) := by
      refine (hJ.2.mono inter_subset_left).congr fun a ha => ?_
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      exact chartChange_eq hZ hZ'
        (fun q hq he u => hoff _ ha.1.1 q hq (fun hk => ha.2 ⟨q, hk, he⟩) u) _
    intro a ha
    by_cases hy : a.2.1 ∈ Z.target
    · exact (contMDiffWithinAt_inter ((Z.open_target.preimage hproj).mem_nhds hy)).1
        (contMDiffOn_chartChange_target hZ hZ' hA a ⟨ha, hy⟩)
    · have hn : a.2.1 ∉ Z '' K := by
        rintro ⟨q, hq, he⟩
        exact hy (he ▸ Z.map_source (hKZ hq))
      exact (contMDiffWithinAt_inter ((hcl.isOpen_compl.preimage hproj).mem_nhds hn)).1
        (hN a ⟨ha, hn⟩)

end FloerAnalysis.Stab
