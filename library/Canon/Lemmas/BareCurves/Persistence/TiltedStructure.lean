/-
Complex structures of a surface near a given one.
-/
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# Complex structures near a given one

Antilinear fields of endomorphisms of the tangent planes are the first order changes of the complex
structure of a surface.  Each of them belongs to a path of complex structures.

## Main definition

* `BareCurves.tilted`: the complex structure with a given antilinear part.  It is for lemmas only.

## Main results

* `BareCurves.tilted_tilted`: it is a complex structure.
* `BareCurves.hasFDerivAt_tilted`: its derivative.
* `BareCurves.contMDiff_tilted`: it is smooth.
-/

open SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Plane

/-- The complex structure of the plane that differs from the standard one by the antilinear map `μ`
and a multiple of the standard one. -/
def tilted (μ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  √(1 + ‖μ (EuclideanSpace.single 1 1)‖ ^ 2) • turn + μ

/-- Without an antilinear part it is the standard structure. -/
theorem tilted_zero : tilted 0 = turn := by
  simp [tilted]

variable {μ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hμ : ∀ v, μ (turn v) = -turn (μ v))
include hμ

/-- The coordinates of the values of an antilinear map. -/
private theorem antilinear_apply (v : EuclideanSpace ℝ (Fin 2)) :
    μ v 0 = v 1 * μ (EuclideanSpace.single 1 1) 0 - v 0 * μ (EuclideanSpace.single 1 1) 1 ∧
      μ v 1 = v 1 * μ (EuclideanSpace.single 1 1) 1 + v 0 * μ (EuclideanSpace.single 1 1) 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
  have h1 : v = v 1 • e + v 0 • turn e := by
    ext k
    fin_cases k <;> simp [turn, he]
  have h2 : μ v = v 1 • μ e - v 0 • turn (μ e) := by
    conv_lhs => rw [h1, map_add, map_smul, map_smul, hμ]
    module
  rw [h2]
  constructor <;> simp [turn]

/-- The square of an antilinear map is a multiple of the identity. -/
theorem antilinear_antilinear (v : EuclideanSpace ℝ (Fin 2)) :
    μ (μ v) = ‖μ (EuclideanSpace.single 1 1)‖ ^ 2 • v := by
  obtain ⟨h1, h2⟩ := antilinear_apply hμ v
  obtain ⟨h3, h4⟩ := antilinear_apply hμ (μ v)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, h3, h1, h2]
    ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, h4, h1, h2]
    ring

/-- **The new structure is complex.** -/
theorem tilted_tilted (v : EuclideanSpace ℝ (Fin 2)) : tilted μ (tilted μ v) = -v := by
  have h := congrArg (· • v) (Real.mul_self_sqrt
    (show 0 ≤ 1 + ‖μ (EuclideanSpace.single 1 1)‖ ^ 2 by positivity))
  simp only [tilted, add_apply, smul_apply, map_add, map_smul, hμ, turn_turn,
    antilinear_antilinear hμ]
  linear_combination (norm := module) -h

end Plane

section Family

variable {m : ℕ} {μ : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The derivative of the structures at the standard one. -/
theorem hasFDerivAt_tilted (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : Fin m → ℝ => tilted (∑ k, y k • μ k) v)
      (∑ k, (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (μ k v)) 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
  have h1 (v : EuclideanSpace ℝ (Fin 2)) (y : Fin m → ℝ) :
      HasFDerivAt (fun y : Fin m → ℝ => (∑ k, y k • μ k) v)
        (∑ k, (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (μ k v)) y :=
    (∑ k, (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).smulRight
      (μ k v)).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y => by simp)
  have h3 : HasFDerivAt (fun y : Fin m → ℝ => √(1 + ‖(∑ k, y k • μ k) e‖ ^ 2))
      (0 : (Fin m → ℝ) →L[ℝ] ℝ) 0 := by
    have h4 := ((h1 e 0).norm_sq.const_add 1).sqrt (by positivity)
    refine h4.congr_fderiv ?_
    simp
  refine (((h3.smul_const (turn v)).add (h1 v 0)).congr_fderiv ?_).congr_of_eventuallyEq
    (.of_forall fun y => ?_)
  · simp
  · simp [tilted, he]

end Family

section Smooth

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {g : N → S}
  {w w' : N → EuclideanSpace ℝ (Fin 2)} {q₀ : N}

section Vectors

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Smooth families of tangent vectors of a surface, in charts. -/
theorem contMDiffAt_vectors_iff :
    ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle (𝓡∂ 2) S)) q₀ ↔
      ContMDiffAt K (𝓡∂ 2) ∞ g q₀ ∧ ContMDiffAt K 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q => tangentCoordChange (𝓡∂ 2) (g q) (g q₀) (g q) (w q)) q₀ :=
  Bundle.contMDiffAt_totalSpace

/-- Sums of smooth families of tangent vectors with smooth coefficients. -/
theorem contMDiffAt_vectors_sum {m : ℕ} {y : N → Fin m → ℝ}
    {w : Fin m → N → EuclideanSpace ℝ (Fin 2)} (hg : ContMDiffAt K (𝓡∂ 2) ∞ g q₀)
    (hy : ContMDiffAt K 𝓘(ℝ, Fin m → ℝ) ∞ y q₀)
    (hw : ∀ k, ContMDiffAt K (𝓡∂ 2).tangent ∞
      (fun q => (⟨g q, w k q⟩ : TangentBundle (𝓡∂ 2) S)) q₀) :
    ContMDiffAt K (𝓡∂ 2).tangent ∞
      (fun q => (⟨g q, ∑ k, y q k • w k q⟩ : TangentBundle (𝓡∂ 2) S)) q₀ := by
  refine contMDiffAt_vectors_iff.2 ⟨hg, (contMDiffAt_finsetSum (t := Finset.univ)
    fun k _ => (contMDiffAt_pi_space.1 hy k).smul
      (contMDiffAt_vectors_iff.1 (hw k)).2).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    tangentCoordChange (𝓡∂ 2) (g q) (g q₀) (g q)
  change T (∑ k, y q k • w k q) = ∑ k, y q k • T (w k q)
  simp only [map_sum, map_smul]

end Vectors

variable [BorderedRiemannSurface S] {m : ℕ}
  {μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The complex structures that are given by antilinear fields are smooth. -/
theorem contMDiff_tilted (hμ : ∀ k, ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, μ k v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S))
    (hμ' : ∀ k p v, μ k p (turn v) = -turn (μ k p v)) :
    ContMDiff (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      fun x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, tilted (∑ k, x.1 k • μ k x.2.1) x.2.2⟩ : TangentBundle (𝓡∂ 2) S) := by
  intro x₀
  set p₀ := x₀.2.1
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
  have hp₀ := mem_extChartAt_source (I := 𝓡∂ 2) p₀
  have hg : ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2) ∞
      (fun x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S => x.2.1) x₀ :=
    ((Bundle.contMDiff_proj _).comp contMDiff_snd) x₀
  have hgp : ∀ᶠ x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S in 𝓝 x₀,
      x.2.1 ∈ (extChartAt (𝓡∂ 2) p₀).source :=
    hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀)
  -- the antilinear fields on smooth families of vectors
  have h1 {w : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S → EuclideanSpace ℝ (Fin 2)}
      (hw : ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
        (fun x => (⟨x.2.1, w x⟩ : TangentBundle (𝓡∂ 2) S)) x₀) :
      ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
        (fun x => (⟨x.2.1, (∑ k, x.1 k • μ k x.2.1) (w x)⟩ : TangentBundle (𝓡∂ 2) S)) x₀ := by
    refine (contMDiffAt_vectors_sum hg contMDiffAt_fst fun k =>
      ((hμ k).contMDiffAt (x := ⟨x₀.2.1, w x₀⟩)).comp x₀ hw).congr_of_eventuallyEq
        (.of_forall fun x => ?_)
    simp only [sum_apply, smul_apply]
    rfl
  have hanti (x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S) (v : EuclideanSpace ℝ (Fin 2)) :
      (∑ k, x.1 k • μ k x.2.1) (turn v) = -turn ((∑ k, x.1 k • μ k x.2.1) v) := by
    simp [hμ', map_sum]
  -- a field without zeros near the point
  have h2 : ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, tangentCoordChange (𝓡∂ 2) p₀ x.2.1 x.2.1 e⟩ : TangentBundle (𝓡∂ 2) S)) x₀ := by
    refine contMDiffAt_vectors_iff.2 ⟨hg, (contMDiffAt_const (c := e)).congr_of_eventuallyEq ?_⟩
    filter_upwards [hgp] with x hx
    exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have h3 : ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) 𝓘(ℝ, ℝ) ∞
      (fun x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S => √(1 + ‖(∑ k, x.1 k • μ k x.2.1) e‖ ^ 2))
      x₀ := by
    have h4 : ContMDiffAt (𝓘(ℝ, Fin m → ℝ).prod (𝓡∂ 2).tangent) 𝓘(ℝ, ℝ) ∞
        (fun x : (Fin m → ℝ) × TangentBundle (𝓡∂ 2) S => ‖(∑ k, x.1 k • μ k x.2.1) e‖ ^ 2) x₀ := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.contMDiffAt.comp x₀
        (contMDiffAt_vectors_iff.1 (h1 (h1 h2))).2).congr_of_eventuallyEq ?_
      filter_upwards [hgp] with x hx
      rw [Function.comp_apply, antilinear_antilinear (hanti x), map_smul,
        tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩, tangentCoordChange_self hx]
      simp [he]
    exact (Real.contDiffAt_sqrt (by positivity)).contMDiffAt.comp x₀ (contMDiffAt_const.add h4)
  refine contMDiffAt_vectors_iff.2 ⟨hg, ((h3.smul (contMDiffAt_vectors_iff.1
    ((contMDiff_turn.comp contMDiff_snd) x₀)).2).add
      (contMDiffAt_vectors_iff.1 (h1 contMDiffAt_snd)).2).congr_of_eventuallyEq
        (.of_forall fun x => ?_)⟩
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    tangentCoordChange (𝓡∂ 2) x.2.1 x₀.2.1 x.2.1
  change T (√(1 + ‖(∑ k, x.1 k • μ k x.2.1) e‖ ^ 2) • turn x.2.2 + (∑ k, x.1 k • μ k x.2.1) x.2.2) =
    √(1 + ‖(∑ k, x.1 k • μ k x.2.1) e‖ ^ 2) • T (turn x.2.2) + T ((∑ k, x.1 k • μ k x.2.1) x.2.2)
  rw [map_add, map_smul]

end Smooth

end BareCurves
