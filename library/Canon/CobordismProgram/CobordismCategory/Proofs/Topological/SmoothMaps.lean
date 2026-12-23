import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FibreCalculus
import Canon.Geometry.Manifold.Bordism.Embedded

/-!
# Continuous families of smooth maps

A family of maps on a manifold `M` which is locally the restriction along `ι : M → V` of a family
on `V` smooth along the fibres is a continuous family of smooth maps, in the weak `C^∞` topology.

## Main definitions

* `FurtherTheorems.TopologicalCobordism.IsLocalRestriction`: such families.

## Main results

* `FurtherTheorems.TopologicalCobordism.IsLocalRestriction.contMDiff`
* `FurtherTheorems.TopologicalCobordism.IsLocalRestriction.continuous_mk`
-/

open Set Filter Manifold Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : Type*} [TopologicalSpace P]
  {B H : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : M → V} {G : M → P → W}

/-- The maps `G · s` are locally composites of `ι` with maps smooth along the fibres. -/
def IsLocalRestriction (ι : M → V) (G : M → P → W) : Prop :=
  ∀ m s, ∃ (N : Set (V × P)) (F : V × P → W), IsOpen N ∧ (ι m, s) ∈ N ∧ IsSmoothAlongFibres F N ∧
    ∀ m' s', (ι m', s') ∈ N → G m' s' = F (ι m', s')

omit [ChartedSpace H M] in
/-- Such a family is continuous in the point and the parameter. -/
theorem IsLocalRestriction.continuous (h : IsLocalRestriction ι G) (hι : Continuous ι) :
    Continuous fun q : M × P ↦ G q.1 q.2 := continuous_iff_continuousAt.2 fun q ↦ by
  obtain ⟨N, F, hN, hm, hF, hG⟩ := h q.1 q.2
  have hφ : Continuous fun q : M × P ↦ (ι q.1, q.2) :=
    (hι.comp continuous_fst).prodMk continuous_snd
  refine (ContinuousAt.comp (g := F) (f := fun q : M × P ↦ (ι q.1, q.2))
    ((continuousOn_of_isSmoothAlongFibres hF).continuousAt (hN.mem_nhds hm))
    hφ.continuousAt).congr ?_
  exact eventually_of_mem ((hN.preimage hφ).mem_nhds hm) fun q' hq' ↦ (hG _ _ hq').symm

/-- The members of such a family are smooth. -/
theorem IsLocalRestriction.contMDiff (h : IsLocalRestriction ι G) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι)
    (s : P) : ContMDiff I 𝓘(ℝ, W) ∞ fun m ↦ G m s := fun m ↦ by
  obtain ⟨N, F, hN, hm, hF, hG⟩ := h m s
  have h₁ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (fun e ↦ F (e, s)) (ι m) := (hF.1 _ hm).contMDiffAt
  refine (ContMDiffAt.comp (g := fun e ↦ F (e, s)) m h₁ (hι m)).congr_of_eventuallyEq ?_
  exact eventually_of_mem ((hN.preimage (hι.continuous.prodMk continuous_const)).mem_nhds hm)
    fun m' hm' ↦ hG m' s hm'

/-- The family depends continuously on the parameter. -/
theorem IsLocalRestriction.continuous_mk [IsManifold I ∞ M] (h : IsLocalRestriction ι G)
    (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    Continuous[_, smoothMapTopology W I M] fun s ↦
      (⟨fun m ↦ G m s, h.contMDiff hι s⟩ : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) := by
  refine continuous_iInf_rng.2 fun p ↦ continuous_induced_rng.2 ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_iff_continuousAt.2 ?_)
  rintro ⟨s, y, hy⟩
  set T := (extChartAt I p.1).target
  set c := (extChartAt I p.1).symm
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target p.1
  have hg : ContDiffOn ℝ ∞ (ι ∘ c) T := contMDiffOn_iff_contDiffOn.1
    (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm p.1))
  obtain ⟨N, F, hN, hm, hF, hG⟩ := h (c y) s
  let φ : P × T → B × P := fun q ↦ (q.2, q.1)
  have hφ : Continuous φ := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  let ψ : P × T → V × P := fun q ↦ (ι (c q.2), q.1)
  have hψ : Continuous ψ := ((continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).comp
    continuous_snd).prodMk continuous_fst
  have hc := continuousOn_iteratedFDerivWithin_comp hF hT hg
    (B := {q | q.1 ∈ T ∧ ((ι ∘ c) q.1, q.2) ∈ N}) (fun q hq ↦ hq) p.2
  refine ((hc.comp (s := ψ ⁻¹' N) hφ.continuousOn fun q hq ↦ ⟨q.2.2, hq⟩).continuousAt
    ((hN.preimage hψ).mem_nhds hm)).congr ?_
  filter_upwards [(hN.preimage hψ).mem_nhds hm] with q hq
  refine (Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ (hG _ _ hq) _).symm
  have h₁ : ContinuousWithinAt (fun y ↦ ((ι ∘ c) y, q.1)) T q.2 :=
    (hg.continuousOn q.2 q.2.2).prodMk continuousWithinAt_const
  filter_upwards [h₁.preimage_mem_nhdsWithin (hN.mem_nhds hq)] with y hy using hG _ _ hy

end FurtherTheorems.TopologicalCobordism
