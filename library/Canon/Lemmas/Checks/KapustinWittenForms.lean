/-
The Kapustin–Witten equations as equations between differential forms.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.ChartBridge.Duality
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The Kapustin–Witten equations without coordinates

Mazzeo and Witten write the equations as `F - φ ∧ φ + ⋆ d_A φ = 0` and `d_A ⋆ φ = 0`, and then in
local coordinates. `KapustinWitten.IsSolution` asks for the coordinate form in every oriented chart.
Here it is shown to be the first form, with the library's curvature, Hodge star and covariant
exterior derivative.

## Main results

* `Checks.KapustinWittenForms.isSolution_iff`.
* `Checks.KapustinWittenForms.isSolution_of_exists_chart`: one chart round each point is enough.
-/

open Set Filter Module Bundle KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Checks.KapustinWittenForms

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a Riemannian metric to an open subset. -/
def restrictMetric (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (U : TopologicalSpace.Opens M) :
    ContMDiffRiemannianMetric I ∞ E (fun x : U => TangentSpace I x) where
  inner x := g.inner (x : M)
  symm x := g.symm (x : M)
  pos x := g.pos (x : M)
  isVonNBounded x := g.isVonNBounded (x : M)
  contMDiff x₀ := by
    rw [contMDiffAt_section]
    refine (((contMDiffAt_section (x₀ : M)).1 (g.contMDiff (x₀ : M))).comp x₀
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
    have hy' : (y : M) ∈ (chartAt H (x₀ : M)).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hy
      exact hy
    have hs : (y : M) ∈ (extChartAt I (x₀ : M)).source := by rwa [extChartAt_source]
    have hs' : y ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have key : ∀ v : E, tangentCoordChange I x₀ y y v =
        tangentCoordChange I (x₀ : M) (y : M) (y : M) v := fun v => by
      have h := tangentCoordChange_comp (I := I) (w := x₀) (x := y) (y := x₀) (z := y) (v := v)
        ⟨⟨hs', mem_extChartAt_source y⟩, hs'⟩
      rw [tangentCoordChange_self hs', Manifold.tangentCoordChange_opens] at h
      rw [← tangentCoordChange_self (I := I) (x := (y : M)) (v := tangentCoordChange I x₀ y y v)
        (mem_extChartAt_source _), ← tangentCoordChange_comp
          ⟨⟨mem_extChartAt_source _, hs⟩, mem_extChartAt_source _⟩, h]
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace, hy, hy']
    exact congrArg₂ (fun a b => g.inner (y : M) a b) (key v) (key w)

end Restrict

section Alternating

/-- An alternating map on a space with a finite basis is a sum of fixed linear functions of its
values on the basis. -/
theorem exists_eq_sum_values {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (k : ℕ) : ∃ K : (Fin k → ι) → V →L[ℝ] E [⋀^Fin k]→L[ℝ] V,
      ∀ α : E [⋀^Fin k]→L[ℝ] V, α = ∑ s, K s (α (b ∘ s)) := by
  have : FiniteDimensional ℝ E := .of_basis b
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (Fin k → ι) → ℝ :=
    LinearMap.pi fun s => (ContinuousAlternatingMap.apply ℝ E ℝ (b ∘ s)).toLinearMap
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun β hβ =>
    ContinuousAlternatingMap.toAlternatingMap_injective
      (b.ext_alternating fun s _ => congrFun hβ s)
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective hL
  have hβ : ∀ β : E [⋀^Fin k]→L[ℝ] ℝ, β = ∑ s, β (b ∘ s) • R (Pi.single s 1) := fun β => by
    have h := LinearMap.congr_fun hR β
    rw [LinearMap.comp_apply, pi_eq_sum_univ' (L β), map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  refine ⟨fun s => (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ V (Fin k)).flip
    (R (Pi.single s 1)) ∘L (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)), fun α => ?_⟩
  ext v
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun f => ?_
  have h := DFunLike.congr_fun (hβ (f.compContinuousAlternatingMap α)) v
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
  rw [h, ContinuousAlternatingMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => (mul_comm _ _).trans (map_smul f _ _).symm

/-- A form of top degree is zero when it vanishes on a basis. -/
theorem eq_zero_of_apply_basis {E V : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (d : Basis (Fin n) ℝ E)
    {α : E [⋀^Fin n]→L[ℝ] V} (h : α d = 0) : α = 0 := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective (d.ext_alternating fun v hv => ?_)
  refine (α.toAlternatingMap.map_perm d
    (Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv))).trans ?_
  rw [show α.toAlternatingMap d = 0 from h, smul_zero]
  rfl

end Alternating

section Star

open Gauge.ChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) {x : M}
  (d : Basis (Fin 4) ℝ (TangentSpace I x))

/-- The Gram matrix of a basis times its inverse. -/
theorem sum_inner_mul_inv (k p : Fin 4) :
    ∑ j, g.inner x (d k) (d j) * (Matrix.of fun p q => g.inner x (d p) (d q))⁻¹ j p =
      if k = p then 1 else 0 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h : IsUnit (Matrix.of fun p q => g.inner x (d p) (d q)).det :=
    (Matrix.posDef_gram_of_linearIndependent d.linearIndependent).det_pos.ne'.isUnit
  exact (congrFun (congrFun (Matrix.mul_nonsing_inv _ h) k) p).trans (Matrix.one_apply ..)

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I M) (h4 : finrank ℝ E = 4)
  (hd : (d.reindex (finCongr h4.symm)).orientation = o.toFun x)
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

include hd

/-- The star of a two-form on a positive basis is given by the coordinate formula. -/
theorem hodgeStar_two_apply (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸) (k l : Fin 4) :
    Manifold.hodgeStar g o 2 η x ![d k, d l] =
      starTwo (Matrix.of fun p q => g.inner x (d p) (d q)) (fun p q => η x ![d p, d q]) k l := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q => g.inner x (d p) (d q)
  refine (hodgeStar_two_form_apply_basis (o.toFun x) h4.symm d (fun i j => G⁻¹ i j)
    (sum_inner_mul_inv g d) hd (η x) k l).trans ?_
  simp only [Gauge.CurvatureEstimates.dualForm, starTwo, leviCivita, det_one_submatrix,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => congrArg (· • _) ?_
  show Gauge.CurvatureEstimates.alternator k l i j / 2 * (√G.det * (G⁻¹ i r * G⁻¹ j s)) =
    √G.det / 2 * (Gauge.CurvatureEstimates.alternator k l i j * G⁻¹ i r * G⁻¹ j s)
  ring

/-- The star of a one-form on vectors of a positive basis. -/
theorem hodgeStar_one_apply (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    (f : Fin 3 → Fin 4) :
    Manifold.hodgeStar g o 3 η x (fun j => d (f j)) =
      ∑ p, ∑ r, (leviCivita ![p, f 0, f 1, f 2] *
        √(Matrix.of fun p q => g.inner x (d p) (d q)).det *
          (Matrix.of fun p q => g.inner x (d p) (d q))⁻¹ p r) • η x ![d r] := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q => g.inner x (d p) (d q)
  refine (Orientation.hodgeStar_one_form_apply_eq_sum_std (o.toFun x) (l := 3) h4.symm (η x)
    fun j => d (f j)).trans ?_
  let vol := (o.toFun x).volumeFormL h4.symm
  let φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] 𝔸 :=
    LinearMap.mk₂ ℝ (fun u w => vol (Matrix.vecCons u fun j => d (f j)) • η x ![w])
      (fun u u' w => by
        rw [← add_smul]
        exact congrArg (· • _) (vol.toAlternatingMap.map_vecCons_add _ u u'))
      (fun c u w => by
        rw [← smul_assoc]
        exact congrArg (· • _) (vol.toAlternatingMap.map_vecCons_smul _ c u))
      (fun u w w' => by
        rw [← smul_add]
        exact congrArg (_ • ·) ((η x).toAlternatingMap.map_vecCons_add ![] w w'))
      (fun c u w => by
        rw [smul_comm]
        exact congrArg (_ • ·) ((η x).toAlternatingMap.map_vecCons_smul ![] c w))
  refine (sum_bilin_orthonormal d (fun i j => G⁻¹ i j) (sum_inner_mul_inv g d)
    (stdOrthonormalBasis ℝ _) φ).trans ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  have hvol : vol (Matrix.vecCons (d p) fun j => d (f j)) =
      leviCivita ![p, f 0, f 1, f 2] * √G.det := by
    rw [leviCivita, det_one_submatrix]
    refine Eq.trans (congrArg vol (funext fun j => ?_))
      (volumeFormL_basis_comp (o.toFun x) h4.symm d hd ![p, f 0, f 1, f 2])
    fin_cases j <;> rfl
  have hφ : φ (d p) (d r) = (leviCivita ![p, f 0, f 1, f 2] * √G.det) • η x ![d r] :=
    congrArg (· • η x ![d r]) hvol
  rw [hφ, smul_smul, mul_comm]

end Star

/-- The alternating symbol on an index followed by three others in order. -/
theorem leviCivita_succAbove (p i : Fin 4) :
    leviCivita ![p, i.succAbove 0, i.succAbove 1, i.succAbove 2] =
      if p = i then (-1) ^ (i : ℕ) else 0 := by
  rw [leviCivita, Gauge.ChartBridge.det_one_submatrix]
  fin_cases p <;> fin_cases i <;> simp [Gauge.CurvatureEstimates.alternator, Fin.succAbove] <;>
    norm_num

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The map `q` gives the interior points of the chart `φ` by their coordinates. -/
def IsInteriorParam (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (q : Coord → interiorOpens W) : Prop :=
  ∀ w ∈ domain φ ∩ {w | 0 < w 3},
    (q w : W) = param φ w ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w ∧
      ∀ μ, (mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) q w (Pi.single μ 1 : Coord) : EuclideanSpace ℝ (Fin 4)) =
        frame φ w μ

/-- The interior points of a chart have such a parametrisation. -/
theorem exists_isInteriorParam (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) : ∃ q, IsInteriorParam φ q := by
  classical
  let x : interiorOpens W := ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩
  let q : Coord → interiorOpens W :=
    fun w => if h : param φ w ∈ interiorOpens W then ⟨param φ w, h⟩ else x
  have hmem : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, param φ w ∈ interiorOpens W :=
    fun w hw => (param_mem_interior_iff hφ hw.1).2 hw.2
  have hval : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, (q w : W) = param φ w := fun w hw => by
    simp only [q, dif_pos (hmem w hw)]
  have hqs : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w := by
    intro w hw
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have hwn := (isOpen_domain_inter_pos φ).mem_nhds hw
    refine (((contMDiffOn_param hφ) w hw.1).contMDiffAt
      (mem_of_superset hwn inter_subset_left)).congr_of_eventuallyEq ?_
    filter_upwards [hwn] with v hv using hval v hv
  have hcoords : ∀ y : interiorOpens W, (y : W) ∈ φ.source →
      coords φ y ∈ domain φ ∩ {w | 0 < w 3} := fun y hy =>
    ⟨coords_mem_domain hy, (param_mem_interior_iff hφ (coords_mem_domain hy)).1 (by
      rw [param_coords hy]
      exact y.2)⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, Coord) (𝓡∂ 4) Coord (interiorOpens W) ∞ :=
    { toFun := q
      invFun := fun y => coords φ y
      source := domain φ ∩ {w | 0 < w 3}
      target := Subtype.val ⁻¹' φ.source
      map_source' := fun w hw => by
        rw [mem_preimage, hval w hw]
        exact param_mem_source hw.1
      map_target' := hcoords
      left_inv' := fun w hw => by rw [hval w hw, coords_param hw.1]
      right_inv' := fun y hy => Subtype.ext (by rw [hval _ (hcoords y hy), param_coords hy])
      open_source := isOpen_domain_inter_pos φ
      open_target := φ.open_source.preimage continuous_subtype_val
      contMDiffOn_toFun := fun w hw => (hqs w hw).contMDiffWithinAt
      contMDiffOn_invFun := (contMDiffOn_coords hφ).comp contMDiff_subtype_val.contMDiffOn
        fun _ hy => hy }
  refine ⟨q, fun w hw => ⟨hval w hw, ⟨Φ, hw, fun _ _ => rfl⟩, fun μ => ?_⟩⟩
  have hwn := (isOpen_domain_inter_pos φ).mem_nhds hw
  have h1 := mfderiv_comp w ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((hqs w hw).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (Subtype.val ∘ q) w =
      mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) w := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hwn] with v hv using hval v hv
  rw [h2, Manifold.mfderiv_opens_subtype_val,
    ← mfderivWithin_of_mem_nhds (mem_of_superset hwn inter_subset_left)] at h1
  exact (DFunLike.congr_fun (h1.trans (ContinuousLinearMap.id_comp _)) _).symm

variable {q : Coord → interiorOpens W} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {z : Coord}

/-- The value of a one-form on the frame of a chart is its component. -/
theorem apply_frame_eq_component (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hz : z ∈ domain φ ∩ {w | 0 < w 3}) {x : interiorOpens W} (hx : (x : W) = param φ z)
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) (μ : Fin 4) :
    η x ![frame φ z μ] = component φ η z μ := by
  rw [component, dif_pos (show param φ z ∈ interiorOpens W from
    (param_mem_interior_iff hφ hz.1).2 hz.2)]
  exact apply_congr_point η hx _

/-- The exterior derivative of a one-form on the frame of a chart. -/
theorem IsInteriorParam.extDeriv_apply (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hq : IsInteriorParam φ q)
    {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hz : z ∈ domain φ ∩ {w | 0 < w 3})
    (hη : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) (q z) η) (range (𝓡∂ 4))
      (extChartAt (𝓡∂ 4) (q z) (q z))) (μ ν : Fin 4) :
    Manifold.extDeriv (𝓡∂ 4) η (q z) ![frame φ z μ, frame φ z ν] =
      (jet (component φ η) z).2 μ ν - (jet (component φ η) z).2 ν μ := by
  have hD := (isOpen_domain_inter_pos φ).mem_nhds hz
  have hs : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w :=
    eventually_of_mem hD fun w hw => (hq w hw).2.1.contMDiffAt
  let Q : Coord → Coord [⋀^Fin 1]→L[ℝ] 𝔸 := Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q η
  have h1 : Manifold.extDeriv 𝓘(ℝ, Coord) (M := Coord) Q z =
      Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q (Manifold.extDeriv (𝓡∂ 4) η) z :=
    Manifold.extDeriv_pullback_apply hs (hη.differentiableWithinAt (by simp))
  have hd : DifferentiableAt ℝ Q z := by
    have hp := Manifold.contDiffWithinAt_formInChart_pullback hs hη
    rw [Manifold.formInChart_modelSpace] at hp
    simp only [id_eq, modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe] at hp
    exact (contDiffWithinAt_univ.1 hp).differentiableAt (by simp)
  have h2 : Manifold.extDeriv (𝓡∂ 4) η (q z) ![frame φ z μ, frame φ z ν] =
      Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q (Manifold.extDeriv (𝓡∂ 4) η) z
        ![(Pi.single μ 1 : Coord), (Pi.single ν 1 : Coord)] := by
    refine congrArg (Manifold.extDeriv (𝓡∂ 4) η (q z)) (funext fun k => ?_)
    fin_cases k
    · exact ((hq z hz).2.2 μ).symm
    · exact ((hq z hz).2.2 ν).symm
  have h3 : ∀ ν, (fun w => component φ η w ν) =ᶠ[𝓝 z]
      fun w => Q w ![(Pi.single ν 1 : Coord)] := fun ν =>
    eventually_of_mem hD fun w hw => by
      refine (apply_frame_eq_component hφ hw (hq w hw).1 η ν).symm.trans
        (congrArg (η (q w)) (funext fun k => ?_))
      fin_cases k
      exact ((hq w hw).2.2 ν).symm
  rw [h2, ← h1, Manifold.extDeriv_oneForm_apply hd]
  simp only [jet, (h3 _).fderiv_eq]

variable {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x))

/-- The frame of an oriented chart is a positive basis at an interior point, with the Gram matrix
of the chart. -/
theorem exists_basis (hφ : IsOrientedChart o φ) (hz : z ∈ domain φ) {x : interiorOpens W}
    (hx : (x : W) = param φ z) :
    ∃ d : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), (∀ μ, d μ = frame φ z μ) ∧
      (d.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (o.restrictOpens (interiorOpens W)).toFun x ∧
      (Matrix.of fun μ ν => (restrictMetric g (interiorOpens W)).inner x (d μ) (d ν)) =
        gram g φ z := by
  obtain ⟨y, hy⟩ := x
  obtain rfl : y = param φ z := hx
  obtain ⟨b, hb, ho⟩ := hφ.2 z hz
  let d := b.reindex (finCongr finrank_euclideanSpace_fin)
  have hd : ∀ μ, d μ = frame φ z μ := fun μ => by
    refine (Basis.reindex_apply _ _ _).trans ((hb _).trans ?_)
    rw [Equiv.apply_symm_apply]
  refine ⟨d, hd, ?_, ?_⟩
  · have h1 : d.reindex (finCongr finrank_euclideanSpace_fin.symm) = b := by
      refine Basis.eq_of_apply_eq fun j => ?_
      refine (Basis.reindex_apply _ _ _).trans ((Basis.reindex_apply _ _ _).trans ?_)
      rfl
    exact (congrArg Basis.orientation h1).trans ho
  · ext μ ν
    exact congrArg₂ (fun u v => g.inner (param φ z) u v) (hd μ) (hd ν)

variable (o) in
/-- The Hodge star on the interior, for the restricted metric and orientation. -/
abbrev interiorStar {k : ℕ} (l : ℕ)
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin k]→L[ℝ] 𝔸) :
    (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin l]→L[ℝ] 𝔸 :=
  Manifold.hodgeStar (restrictMetric g (interiorOpens W)) (o.restrictOpens (interiorOpens W)) l η

/-- The star of a two-form on the frame of an oriented chart. -/
theorem interiorStar_two_apply (hφ : IsOrientedChart o φ) (hz : z ∈ domain φ)
    {x : interiorOpens W} (hx : (x : W) = param φ z)
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 2]→L[ℝ] 𝔸) (k l : Fin 4) :
    interiorStar o g 2 η x ![frame φ z k, frame φ z l] =
      starTwo (gram g φ z) (fun p r => η x ![frame φ z p, frame φ z r]) k l := by
  obtain ⟨d, hd, ho, hG⟩ := exists_basis g hφ hz hx
  have h := hodgeStar_two_apply (restrictMetric g (interiorOpens W)) d
    (o.restrictOpens (interiorOpens W)) finrank_euclideanSpace_fin ho η k l
  rw [hG] at h
  simp only [hd] at h
  exact h

/-- The star of a one-form on vectors of the frame of an oriented chart. -/
theorem interiorStar_one_apply (hφ : IsOrientedChart o φ) (hz : z ∈ domain φ ∩ {w | 0 < w 3})
    {x : interiorOpens W} (hx : (x : W) = param φ z)
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) (f : Fin 3 → Fin 4) :
    interiorStar o g 3 η x (fun j => frame φ z (f j)) =
      ∑ p, ∑ r, (leviCivita ![p, f 0, f 1, f 2] * (√(gram g φ z).det * (gram g φ z)⁻¹ p r)) •
        component φ η z r := by
  obtain ⟨d, hd, ho, hG⟩ := exists_basis g hφ hz.1 hx
  have h := hodgeStar_one_apply (restrictMetric g (interiorOpens W)) d
    (o.restrictOpens (interiorOpens W)) finrank_euclideanSpace_fin ho η f
  rw [hG] at h
  simp only [hd, mul_assoc, apply_frame_eq_component hφ.1 hz hx] at h
  exact h

/-- The star of a one-form on three vectors of the frame in order. -/
theorem interiorStar_one_apply_succAbove (hφ : IsOrientedChart o φ)
    (hz : z ∈ domain φ ∩ {w | 0 < w 3}) {x : interiorOpens W} (hx : (x : W) = param φ z)
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) (i : Fin 4) :
    interiorStar o g 3 η x (fun j => frame φ z (i.succAbove j)) =
      (-1 : ℝ) ^ (i : ℕ) • ∑ r, (√(gram g φ z).det * (gram g φ z)⁻¹ i r) • component φ η z r := by
  rw [interiorStar_one_apply g hφ hz hx]
  simp only [leviCivita_succAbove]
  rw [Finset.sum_eq_single i (fun p _ hp => by simp [hp]) (by simp)]
  simp only [if_true, Finset.smul_sum, smul_smul]

/-- On the frame of an oriented chart the value of `d ⋆ η` is `√det g` times the divergence. -/
theorem IsInteriorParam.extDeriv_interiorStar_apply (hφ : IsOrientedChart o φ)
    (hq : IsInteriorParam φ q)
    {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hz : z ∈ domain φ ∩ {w | 0 < w 3})
    (hη : ∀ μ, ContDiffAt ℝ ∞ (fun w => component φ η w μ) z) :
    Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 η) (q z) (fun μ => frame φ z μ) =
      √(gram g φ z).det • (∑ ν, divCoeff (gram g φ) (domain φ) z ν • (jet (component φ η) z).1 ν +
        ∑ μ, ∑ ν, (gram g φ z)⁻¹ μ ν • (jet (component φ η) z).2 μ ν) := by
  classical
  have hD := (isOpen_domain_inter_pos φ).mem_nhds hz
  have hdom : domain φ ∈ 𝓝 z := mem_of_superset hD inter_subset_left
  let T : Coord → Coord [⋀^Fin 3]→L[ℝ] 𝔸 :=
    Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q (interiorStar o g 3 η)
  let c : Fin 4 → Fin 4 → Coord → ℝ := fun p r w => √(gram g φ w).det * (gram g φ w)⁻¹ p r
  have hc : ∀ p r, ContDiffAt ℝ ∞ (c p r) z := fun p r =>
    (((contDiffOn_sqrt_det g hφ).mul (contDiffOn_gram_inv g hφ p r)) z hz.1).contDiffAt hdom
  have hT' : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, ∀ f : Fin 3 → Fin 4,
      T w (fun j => (Pi.single (f j) 1 : Coord)) =
        interiorStar o g 3 η (q w) fun j => frame φ w (f j) :=
    fun w hw f => congrArg (interiorStar o g 3 η (q w)) (funext fun j => (hq w hw).2.2 (f j))
  obtain ⟨K, hK⟩ := exists_eq_sum_values (V := 𝔸) (Pi.basisFun ℝ (Fin 4)) 3
  let S : Coord → Coord [⋀^Fin 3]→L[ℝ] 𝔸 := fun w => ∑ f : Fin 3 → Fin 4,
    K f (∑ p, ∑ r, (leviCivita ![p, f 0, f 1, f 2] * c p r w) • component φ η w r)
  have hS : ContDiffAt ℝ ∞ S z := ContDiffAt.sum fun f _ => (K f).contDiff.contDiffAt.comp z <|
    ContDiffAt.sum fun p _ => ContDiffAt.sum fun r _ => (contDiffAt_const.mul (hc p r)).smul (hη r)
  have hTS : T =ᶠ[𝓝 z] S := eventually_of_mem hD fun w hw => by
    rw [hK (T w)]
    refine Finset.sum_congr rfl fun f _ => congrArg (K f) ?_
    rw [← interiorStar_one_apply g hφ hw (hq w hw).1 η f, ← hT' w hw f]
    exact congrArg (T w) (funext fun j => Pi.basisFun_apply ℝ (Fin 4) (f j))
  have h1 : Manifold.extDeriv 𝓘(ℝ, Coord) (M := Coord) T z =
      Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q (Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 η)) z :=
    Manifold.extDeriv_pullback_apply (eventually_of_mem hD fun w hw => (hq w hw).2.1.contMDiffAt)
      ((Manifold.contDiffWithinAt_formInChart_of_pullback
        (hq z hz).2.1 hS hTS).differentiableWithinAt (by simp))
  have h2 : Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 η) (q z) (fun μ => frame φ z μ) =
      Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q (Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 η)) z
        (fun μ => (Pi.single μ 1 : Coord)) :=
    congrArg (Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 η) (q z))
      (funext fun μ => ((hq z hz).2.2 μ).symm)
  rw [h2, ← h1, Manifold.extDeriv_self]
  refine (_root_.extDeriv_apply
    ((hS.differentiableAt (by simp)).congr_of_eventuallyEq hTS) _).trans ?_
  have h3 : ∀ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (fun w => T w (i.removeNth fun μ => (Pi.single μ 1 : Coord))) z (Pi.single i 1) =
        ∑ r, (c i r z • (jet (component φ η) z).2 i r +
          fderivWithin ℝ (c i r) (domain φ) z (Pi.single i 1) • (jet (component φ η) z).1 r) := by
    intro i
    have h4 : (fun w => T w (i.removeNth fun μ => (Pi.single μ 1 : Coord))) =ᶠ[𝓝 z]
        fun w => (-1 : ℝ) ^ (i : ℕ) • ∑ r, c i r w • component φ η w r :=
      eventually_of_mem hD fun w hw => (hT' w hw i.succAbove).trans
        (interiorStar_one_apply_succAbove g hφ hw (hq w hw).1 η i)
    have h5 : HasFDerivAt (fun w => (-1 : ℝ) ^ (i : ℕ) • ∑ r, c i r w • component φ η w r)
        ((-1 : ℝ) ^ (i : ℕ) • ∑ r, (c i r z • fderiv ℝ (fun w => component φ η w r) z +
          (fderiv ℝ (c i r) z).smulRight (component φ η z r))) z :=
      (HasFDerivAt.fun_sum fun r _ => ((hc i r).differentiableAt (by simp)).hasFDerivAt.fun_smul
        ((hη r).differentiableAt (by simp)).hasFDerivAt).fun_const_smul _
    rw [h4.fderiv_eq, h5.fderiv, smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp [jet, sum_apply, fderivWithin_of_mem_nhds hdom]
  have hdet : √(gram g φ z).det ≠ 0 :=
    (Real.sqrt_pos.2 (posDef_gram g hφ hz.1).det_pos).ne'
  rw [Finset.sum_congr rfl fun i _ => h3 i]
  simp only [divCoeff, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
    mul_inv_cancel_left₀ hdet, Finset.sum_smul]
  rw [add_comm, Finset.sum_comm]

variable {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} (F : Fields P)

/-- The two-form `F - φ ∧ φ + ⋆ d_A φ` has the components of the first equation. -/
theorem apply_frame_eq_equations_fst (hφ : IsOrientedChart o φ)
    (hz : z ∈ domain φ ∩ {w | 0 < w 3}) {i : P.ι} (hi : param φ z ∈ P.baseSet i)
    {x : interiorOpens W} (hx : (x : W) = param φ z) (μ ν : Fin 4) :
    (F.connection.curvature i x -
        Manifold.wedgeOne (𝓡∂ 4) (ContinuousLinearMap.mul ℝ 𝔸) (F.higgs.1 i) (F.higgs.1 i) x +
      interiorStar o g 2 (F.connection.covariantExtDeriv F.higgs.1 i) x)
        ![frame φ z μ, frame φ z ν] = (equations g F φ i z).1 μ ν := by
  obtain ⟨q, hq⟩ := exists_isInteriorParam hφ.1 hz.1 hz.2
  obtain rfl : x = q z := Subtype.ext (hx.trans (hq z hz).1.symm)
  have hb : ((q z : interiorOpens W) : W) ∈ P.baseSet i := hx ▸ hi
  have hA := hq.extDeriv_apply hφ.1 hz (contDiffWithinAt_formInChartB (F.connection.smoothOn i) hb)
  have hH := hq.extDeriv_apply hφ.1 hz (contDiffWithinAt_formInChartB (F.higgs.2.1 i) hb)
  have hc := fun η => apply_frame_eq_component (𝔸 := 𝔸) hφ.1 hz hx η
  have hcurv : F.connection.curvature i (q z) ![frame φ z μ, frame φ z ν] =
      (jet (F.connectionIn φ i) z).2 μ ν - (jet (F.connectionIn φ i) z).2 ν μ +
        (F.connectionIn φ i z μ * F.connectionIn φ i z ν -
          F.connectionIn φ i z ν * F.connectionIn φ i z μ) := by
    refine congrArg₂ (· + ·) (hA μ ν) ((Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸)
      (F.connection.form i) (F.connection.form i) (q z) (frame φ z μ) (frame φ z ν)).trans ?_)
    rw [hc, hc]
    rfl
  have hcov : ∀ κ l, F.connection.covariantExtDeriv F.higgs.1 i (q z)
      ![frame φ z κ, frame φ z l] =
      (jet (F.higgsIn φ i) z).2 κ l - (jet (F.higgsIn φ i) z).2 l κ +
        (F.connectionIn φ i z κ * F.higgsIn φ i z l - F.higgsIn φ i z l * F.connectionIn φ i z κ) -
        (F.connectionIn φ i z l * F.higgsIn φ i z κ -
          F.higgsIn φ i z κ * F.connectionIn φ i z l) := fun κ l => by
    have h : F.connection.covariantExtDeriv F.higgs.1 i (q z) =
        Manifold.extDeriv (𝓡∂ 4) (F.higgs.1 i) (q z) + Manifold.wedgeOne (𝓡∂ 4)
          (Gauge.commutator 𝔸) (F.connection.form i) (F.higgs.1 i) (q z) := if_pos hb
    rw [h, add_sub_assoc]
    refine congrArg₂ (· + ·) (hH κ l) ((Manifold.wedgeOne_apply_one (Gauge.commutator 𝔸)
      (F.connection.form i) (F.higgs.1 i) (q z) (frame φ z κ) (frame φ z l)).trans ?_)
    rw [hc, hc, hc, hc]
    rfl
  have hwedge : Manifold.wedgeOne (𝓡∂ 4) (ContinuousLinearMap.mul ℝ 𝔸) (F.higgs.1 i) (F.higgs.1 i)
      (q z) ![frame φ z μ, frame φ z ν] =
      F.higgsIn φ i z μ * F.higgsIn φ i z ν - F.higgsIn φ i z ν * F.higgsIn φ i z μ := by
    refine (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸) (F.higgs.1 i) (F.higgs.1 i)
      (q z) (frame φ z μ) (frame φ z ν)).trans ?_
    rw [hc, hc]
    rfl
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) hcurv hwedge)
    (interiorStar_two_apply g hφ hz.1 hx _ μ ν)).trans ?_
  simp only [hcov]
  rfl

/-- The four-form `d_A ⋆ φ` is the divergence of the second equation times the volume form. -/
theorem apply_frame_eq_equations_snd (hφ : IsOrientedChart o φ)
    (hz : z ∈ domain φ ∩ {w | 0 < w 3}) {i : P.ι} (hi : param φ z ∈ P.baseSet i)
    {x : interiorOpens W} (hx : (x : W) = param φ z) :
    F.connection.covariantExtDeriv (fun j => interiorStar o g 3 (F.higgs.1 j)) i x
      (fun μ => frame φ z μ) = √(gram g φ z).det • (equations g F φ i z).2 := by
  obtain ⟨q, hq⟩ := exists_isInteriorParam hφ.1 hz.1 hz.2
  obtain rfl : x = q z := Subtype.ext (hx.trans (hq z hz).1.symm)
  have hd := hq.extDeriv_interiorStar_apply g hφ hz fun μ => contDiffAt_component hφ.1 hz.1 hz.2
    (fun y hy => contDiffWithinAt_formInChartB (F.higgs.2.1 i) (hy ▸ hi)) μ
  have h : F.connection.covariantExtDeriv (fun j => interiorStar o g 3 (F.higgs.1 j)) i (q z) =
      Manifold.extDeriv (𝓡∂ 4) (interiorStar o g 3 (F.higgs.1 i)) (q z) +
        Manifold.wedgeOne (𝓡∂ 4) (Gauge.commutator 𝔸) (F.connection.form i)
          (interiorStar o g 3 (F.higgs.1 i)) (q z) :=
    if_pos (show ((q z : interiorOpens W) : W) ∈ P.baseSet i from hx ▸ hi)
  have hw : Manifold.wedgeOne (𝓡∂ 4) (Gauge.commutator 𝔸) (F.connection.form i)
      (interiorStar o g 3 (F.higgs.1 i)) (q z) (fun μ => frame φ z μ) =
        √(gram g φ z).det • ∑ μ, ∑ ν, (gram g φ z)⁻¹ μ ν •
          (F.connectionIn φ i z μ * F.higgsIn φ i z ν -
            F.higgsIn φ i z ν * F.connectionIn φ i z μ) := by
    refine (Manifold.wedgeOne_apply (Gauge.commutator 𝔸) (F.connection.form i) _ (q z) _).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    refine (congrArg (fun t => (-1 : ℤ) ^ (μ : ℕ) • Gauge.commutator 𝔸
      (F.connection.form i (q z) ![frame φ z μ]) t)
        (interiorStar_one_apply_succAbove g hφ hz hx (F.higgs.1 i) μ)).trans ?_
    rw [apply_frame_eq_component hφ.1 hz hx]
    simp only [map_smul, map_sum, mul_smul, ← Finset.smul_sum]
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
    rfl
  rw [h]
  refine (congrArg₂ (· + ·) hd hw).trans ?_
  rw [← smul_add, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (fun t => √(gram g φ z).det • (_ + t)) (Finset.sum_congr rfl fun μ _ => ?_)
  simp only [← Finset.sum_add_distrib, ← smul_add]
  rfl

/-- Where the equations hold in one oriented chart round each interior point, they hold between
forms. -/
theorem forms_eq_zero_of_exists_chart
    (h : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord),
        IsOrientedChart o φ ∧ z ∈ domain φ ∩ {w | 0 < w 3} ∧ (x : W) = param φ z ∧
          param φ z ∈ P.baseSet i ∧ equations g F φ i z = 0) :
    (∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
      F.connection.curvature i x -
          Manifold.wedgeOne (𝓡∂ 4) (ContinuousLinearMap.mul ℝ 𝔸) (F.higgs.1 i) (F.higgs.1 i) x +
        interiorStar o g 2 (F.connection.covariantExtDeriv F.higgs.1 i) x = 0) ∧
    F.connection.covariantExtDeriv (fun i => interiorStar o g 3 (F.higgs.1 i)) = 0 := by
  refine ⟨fun i x hx => ?_, funext fun i => funext fun x => ?_⟩
  · obtain ⟨φ, z, hφ, hz, hxp, hi, he⟩ := h i x hx
    obtain ⟨d, hd, -, -⟩ := exists_basis g hφ hz.1 hxp
    refine ContinuousAlternatingMap.ext_pair_of_basis d fun μ ν _ => ?_
    rw [hd, hd, apply_frame_eq_equations_fst g F hφ hz hi hxp, he]
    rfl
  · by_cases hx : x ∈ (interiorBundle P).baseSet i
    · obtain ⟨φ, z, hφ, hz, hxp, hi, he⟩ := h i x hx
      obtain ⟨d, hd, -, -⟩ := exists_basis g hφ hz.1 hxp
      refine eq_zero_of_apply_basis d ((congrArg _ (funext hd)).trans
        ((apply_frame_eq_equations_snd g F hφ hz hi hxp).trans ?_))
      rw [he]
      exact smul_zero _
    · exact if_neg hx

variable (o) in
/-- **The Kapustin–Witten equations between forms.**  Fields are a solution exactly when
`F - φ ∧ φ + ⋆ d_A φ = 0` in every trivialisation and `d_A ⋆ φ = 0` on the interior. -/
theorem isSolution_iff :
    IsSolution g o F ↔
      (∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
        F.connection.curvature i x -
            Manifold.wedgeOne (𝓡∂ 4) (ContinuousLinearMap.mul ℝ 𝔸) (F.higgs.1 i) (F.higgs.1 i) x +
          interiorStar o g 2 (F.connection.covariantExtDeriv F.higgs.1 i) x = 0) ∧
      F.connection.covariantExtDeriv (fun i => interiorStar o g 3 (F.higgs.1 i)) = 0 := by
  constructor
  · intro h
    refine forms_eq_zero_of_exists_chart g F fun i x hx => ?_
    obtain ⟨φ, hxφ, -, hφ⟩ := exists_isOrientedChart_subset o (x₀ := (x : W)) univ_mem
    have hz := coords_mem_domain hxφ
    have hxp := param_coords hxφ
    have hpos : 0 < coords φ x 3 := (param_mem_interior_iff hφ.1 hz).1 (by rw [hxp]; exact x.2)
    have hi : param φ (coords φ x) ∈ P.baseSet i := by rw [hxp]; exact hx
    exact ⟨φ, coords φ x, hφ, ⟨hz, hpos⟩, hxp.symm, hi, h φ hφ i _ hz hpos hi⟩
  · rintro ⟨h1, h2⟩ φ hφ i z hz hpos hi
    let x : interiorOpens W := ⟨param φ z, (param_mem_interior_iff hφ.1 hz).2 hpos⟩
    refine Prod.ext (funext fun μ => funext fun ν => ?_) ?_
    · rw [← apply_frame_eq_equations_fst g F hφ ⟨hz, hpos⟩ hi (x := x) rfl, h1 i x hi]
      rfl
    · have h3 := apply_frame_eq_equations_snd g F hφ ⟨hz, hpos⟩ hi (x := x) rfl
      rw [h2] at h3
      exact (smul_eq_zero.1 h3.symm).resolve_left
        (Real.sqrt_pos.2 (posDef_gram g hφ hz).det_pos).ne'

variable {g F} in
/-- The equations need only be checked in one oriented chart round each interior point. -/
theorem isSolution_of_exists_chart
    (h : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord),
        IsOrientedChart o φ ∧ z ∈ domain φ ∩ {w | 0 < w 3} ∧ (x : W) = param φ z ∧
          param φ z ∈ P.baseSet i ∧ equations g F φ i z = 0) : IsSolution g o F :=
  (isSolution_iff o g F).2 (forms_eq_zero_of_exists_chart g F h)

end Checks.KapustinWittenForms

end
