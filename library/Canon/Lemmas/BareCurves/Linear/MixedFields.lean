/-
Fields of linear maps between a vector space and the tangent spaces along a curve.
-/
import Canon.Lemmas.BareCurves.Linear.Dbar
import Canon.Lemmas.BareCurves.Linear.Fields
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# Linear maps between functions and fields along a curve

A field of linear maps from the tangent spaces along a curve to a vector space carries smooth or
continuous fields over any other space to smooth or continuous functions, and a field of linear maps
in the other direction carries smooth functions to smooth fields, for which the linearised equation
follows from the product rule.

## Main results

* `BareCurves.contMDiff_apply_field`, `BareCurves.continuous_apply_field`: from fields to functions.
* `BareCurves.contMDiff_field_of_apply`: from functions to fields.
* `BareCurves.alongDeriv_clm_apply`, `BareCurves.linearisedEquation_clm_apply`,
  `BareCurves.dbar_clm_apply`: the product rule.
-/

open SkeinCount Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

/-- Fields of linear maps are smooth when their values are. -/
theorem contMDiffAt_clm {G H N F V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : N → F →L[ℝ] V} {p : N}
    (hB : ∀ c, ContMDiffAt K 𝓘(ℝ, V) ∞ (fun q => B q c) p) :
    ContMDiffAt K 𝓘(ℝ, F →L[ℝ] V) ∞ B p := by
  set b := Module.finBasis ℝ F
  have h1 : B = fun q => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (B q (b j)) := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [h1]
  exact contMDiffAt_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ F V
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp p (hB _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F V : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {p : S}

section Product

variable [FiniteDimensional ℝ F] {B : S → F →L[ℝ] V} {z : S → F}

/-- The product rule for linear maps and functions. -/
private theorem mvfderiv_clm_apply
    (hB : ∀ c, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) ∞ (fun q => B q c) p)
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) z p) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) (fun q => B q (z q)) p v =
      B p (mvfderiv (𝓡∂ 2) z p v) + mvfderiv (𝓡∂ 2) B p v (z p) :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V => L v) (hasMFDerivAt_clm_apply
    ((contMDiffAt_clm hB).mdifferentiableAt (by simp)).hasMFDerivAt hz.hasMFDerivAt).mfderiv

/-- The derivative of the values of a field of linear maps. -/
private theorem mvfderiv_clm_const
    (hB : ∀ c, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) ∞ (fun q => B q c) p) (c : F)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) (fun q => B q c) p v = mvfderiv (𝓡∂ 2) B p v c := by
  have h1 : mvfderiv (𝓡∂ 2) (fun _ : S => c) p v = 0 :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] F => L v) (hasMFDerivAt_const c p).mfderiv
  rw [mvfderiv_clm_apply hB mdifferentiableAt_const, h1, map_zero, zero_add]

variable {n : ℕ} {A : S → F →L[ℝ] (Fin n → ℂ)}

/-- The product rule for the operators on functions. -/
theorem dbar_clm_apply (hA : ∀ c, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => A p c)
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) z p) (v : EuclideanSpace ℝ (Fin 2)) :
    dbar (fun q => A q (z q)) p v = A p (mvfderiv (𝓡∂ 2) z p v) +
      Complex.I • A p (mvfderiv (𝓡∂ 2) z p (turn v)) + dbar (fun q => A q (z p)) p v := by
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) (fun q => A q (z q)) p v =
      A p (mvfderiv (𝓡∂ 2) z p v) + mvfderiv (𝓡∂ 2) (fun q => A q (z p)) p v := by
    rw [mvfderiv_clm_apply (fun c => hA c p) hz, mvfderiv_clm_const fun c => hA c p]
  refine (congrArg₂ (fun a b => a + Complex.I • b) (h1 v) (h1 (turn v))).trans ?_
  rw [smul_add]
  exact add_add_add_comm _ _ _ _

/-- The operator on functions is linear on the values of a field of linear maps. -/
theorem isLinearMap_dbar (hA : ∀ c, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => A p c) (p : S) :
    IsLinearMap ℝ fun c => dbar (fun q => A q c) p := by
  have h1 (c v) : dbar (fun q => A q c) p v =
      mvfderiv (𝓡∂ 2) A p v c + Complex.I • mvfderiv (𝓡∂ 2) A p (turn v) c :=
    congrArg₂ (fun a b => a + Complex.I • b) (mvfderiv_clm_const (fun c => hA c p) c v)
      (mvfderiv_clm_const (fun c => hA c p) c (turn v))
  constructor
  · refine fun c c' => ContinuousLinearMap.ext fun v => (h1 _ v).trans ?_
    rw [add_apply, h1, h1, map_add, map_add, smul_add, add_add_add_comm]
  · refine fun r c => ContinuousLinearMap.ext fun v => (h1 _ v).trans ?_
    rw [smul_apply, h1, map_smul, map_smul, smul_add, smul_comm Complex.I]

end Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {u : S → X}

section Values

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {B : S → F →L[ℝ] E}
  (hB : ∀ c, IsSmoothAlong u fun p => B p c)
include hB

/-- The linearised equation is linear on the values of a field of linear maps. -/
theorem isLinearMap_linearisedEquation (p : S) :
    IsLinearMap ℝ fun c => linearisedEquation J u (fun q => B q c) p where
  map_add c c' := (congrArg (linearisedEquation J u · p) (funext fun q => map_add (B q) c c')).trans
    (linearisedEquation_add (hB c) (hB c') p)
  map_smul r c := (congrArg (linearisedEquation J u · p) (funext fun q => map_smul (B q) r c)).trans
    (linearisedEquation_smul (hB c) r p)

variable [FiniteDimensional ℝ F]

section Rule

variable {z : S → F} (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) z p) (v : EuclideanSpace ℝ (Fin 2))
include hz

/-- **The product rule** for derivatives along a curve. -/
theorem alongDeriv_clm_apply : alongDeriv u (fun q => B q (z q)) p v =
    B p (mvfderiv (𝓡∂ 2) z p v) + alongDeriv u (fun q => B q (z p)) p v := by
  have h1 (c) := (contMDiff_field_iff.1 (hB c) p).2
  refine (mvfderiv_clm_apply (B := fun q => (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)).comp
    (B q)) h1 hz v).trans ?_
  exact congrArg₂ (· + ·) (tangentCoordChange_self (mem_extChartAt_source (u p)))
    (mvfderiv_clm_const h1 (z p) v).symm

/-- **The product rule** for the linearised equation. -/
theorem linearisedEquation_clm_apply : linearisedEquation J u (fun q => B q (z q)) p v =
    B p (mvfderiv (𝓡∂ 2) z p v) + structureAt J (u p) (B p (mvfderiv (𝓡∂ 2) z p (turn v))) +
      linearisedEquation J u (fun q => B q (z p)) p v := by
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply,
    alongDeriv_clm_apply hB hz, map_add]
  abel

end Rule

/-- Fields of linear maps that carry constants to smooth fields carry smooth functions over other
manifolds to smooth fields. -/
theorem contMDiff_field_of_apply {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {h : N → S} (hh : ContMDiff K (𝓡∂ 2) ∞ h) {z : N → F} (hz : ContMDiff K 𝓘(ℝ, F) ∞ z) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (h q), B (h q) (z q)⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  set b := Module.finBasis ℝ F
  refine contMDiff_field_iff.2 fun q => ⟨(contMDiff_field_iff.1 ((hB 0).comp hh) q).1,
    (contMDiffAt_finsetSum (t := Finset.univ) fun j _ =>
      (((b.coord j).toContinuousLinearMap.contMDiff.comp hz) q).smul
        (contMDiff_field_iff.1 ((hB (b j)).comp hh) q).2).congr_of_eventuallyEq
          (.of_forall fun r => ?_)⟩
  beta_reduce
  conv_lhs => rw [← b.sum_repr (z r), map_sum, map_sum]
  simp

end Values

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The values of a field of linear maps in the chart at a near point. -/
private theorem apply_eq_comp_tangentCoordChange {T : S → E →L[ℝ] V} {Z : Type*} {h : Z → S}
    {w : Z → E} {l : Filter Z} (hl : Tendsto (fun q => u (h q)) l (𝓝 (u p))) :
    ∀ᶠ q in l, T (h q) (w q) =
      (T (h q)).comp (tangentCoordChange 𝓘(ℝ, E) (u p) (u (h q)) (u (h q)))
        (tangentCoordChange 𝓘(ℝ, E) (u (h q)) (u p) (u (h q)) (w q)) := by
  filter_upwards [hl.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))] with q hq
  have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u (h q))
  rw [ContinuousLinearMap.comp_apply, tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩,
    tangentCoordChange_self hq']

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {T : S → E →L[ℝ] V}
  (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
  (hT : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ fun p => T p (w p))
include hu hT

/-- A field of linear maps that carries smooth fields to smooth functions is smooth in charts. -/
private theorem contMDiffAt_comp_tangentCoordChange (p : S) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] V) ∞
      (fun q => (T q).comp (tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q))) p :=
  contMDiffAt_clm fun e => by
    obtain ⟨w, hw, he⟩ := exists_isSmoothAlong hu p e
    refine (hT w hw p).congr_of_eventuallyEq ?_
    filter_upwards [he] with q hq
    rw [ContinuousLinearMap.comp_apply, hq]

/-- Smooth fields of linear maps carry smooth fields over other manifolds to smooth functions. -/
theorem contMDiff_apply_field {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {h : N → S} (hh : ContMDiff K (𝓡∂ 2) ∞ h) {w : N → E}
    (hw : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, V) ∞ fun q => T (h q) (w q) := fun q =>
  (((contMDiffAt_comp_tangentCoordChange hu hT (h q)).comp q (hh q)).clm_apply
    (contMDiff_field_iff.1 hw q).2).congr_of_eventuallyEq
      (apply_eq_comp_tangentCoordChange (hu.comp hh q).continuousAt)

/-- Smooth fields of linear maps carry continuous fields over other spaces to continuous
functions. -/
theorem continuous_apply_field {Z : Type*} [TopologicalSpace Z] {h : Z → S} {w : Z → E}
    (hh : Continuous h)
    (hw : Continuous fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    Continuous fun q => T (h q) (w q) := continuous_iff_continuousAt.2 fun q =>
  (((contMDiffAt_comp_tangentCoordChange hu hT (h q)).continuousAt.comp
    hh.continuousAt).clm_apply ((FiberBundle.continuousAt_totalSpace E _).1
      hw.continuousAt).2).congr_of_eventuallyEq
        (apply_eq_comp_tangentCoordChange (hu.continuous.comp hh).continuousAt)

end BareCurves
