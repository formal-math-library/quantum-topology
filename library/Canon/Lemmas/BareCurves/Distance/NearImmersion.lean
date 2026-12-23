/-
Surfaces near a holomorphic immersion are nearly conformal to it.
-/
import Canon.Lemmas.BareCurves.Distance.Distortion
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.BareCurves.Linear.Turn

/-!
# Surfaces near a holomorphic immersion

Let surfaces tend to a holomorphic immersion with their tangent planes, while the almost complex
structure moves.  If they run in holomorphic curves, then the maps to the domains of these curves
are nearly conformal.

## Main results

* `BareCurves.isConformalUpTo_of_norm_lt`: one tangent vector tells how conformal a linear map is.
* `BareCurves.eventually_isConformalUpTo`: surfaces near a holomorphic immersion.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_smul_add_smul_turn (α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖α • y + β • turn y‖ = √(α ^ 2 + β ^ 2) * ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  congr 1
  simp [turn]
  ring

private theorem exists_norm_sq_smul_eq (x b : EuclideanSpace ℝ (Fin 2)) : ∃ α β : ℝ,
    ‖x‖ ^ 2 • b = α • x + β • turn x ∧ √(α ^ 2 + β ^ 2) = ‖x‖ * ‖b‖ := by
  refine ⟨x 0 * b 0 + x 1 * b 1, x 1 * b 0 - x 0 * b 1, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq]
    ext k
    fin_cases k <;> simp [turn] <;> ring
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
    congr 1
    simp
    ring

/-- A linear map `A` of the plane that nearly commutes with the quarter turn at one vector `x`, in
the coordinates `V`, is nearly conformal. -/
theorem isConformalUpTo_of_norm_lt {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] F} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : r ≤ 1)
    (h : 2 * (‖V (A (turn x) - turn (A x))‖ + ‖V (turn (A (turn x) - turn (A x)))‖) <
      r * ‖V (A x)‖) : IsConformalUpTo r A := by
  set y := A (turn x) - turn (A x) with hy
  have hV : 0 < r * ‖V (A x)‖ := lt_of_le_of_lt (by positivity) h
  have hr0 : 0 < r := pos_of_mul_pos_left hV (norm_nonneg _)
  have hn (α β : ℝ) : |α| ≤ √(α ^ 2 + β ^ 2) ∧ |β| ≤ √(α ^ 2 + β ^ 2) :=
    ⟨Real.abs_le_sqrt (by nlinarith), Real.abs_le_sqrt (by nlinarith)⟩
  have h1 : 2 * ‖y‖ ≤ r * ‖A x‖ := by
    obtain hy0 | hy0 := (norm_nonneg y).eq_or_lt
    · rw [← hy0, mul_zero]
      exact mul_nonneg hr0.le (norm_nonneg _)
    obtain ⟨α, β, hz, hαβ⟩ := exists_norm_sq_smul_eq y (A x)
    have h2 : ‖y‖ ^ 2 * ‖V (A x)‖ ≤ ‖y‖ * ‖A x‖ * (‖V y‖ + ‖V (turn y)‖) := by
      have h3 := congrArg (fun z => ‖V z‖) hz
      simp only [map_add, map_smul, norm_smul, norm_pow, norm_norm] at h3
      rw [h3, ← hαβ, mul_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hn α β).1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hn α β).2 (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h.le (mul_nonneg (norm_nonneg y) (norm_nonneg (A x)))
    refine le_of_mul_le_mul_left (a := ‖y‖ * ‖V (A x)‖) ?_
      (mul_pos hy0 (pos_of_mul_pos_right hV hr0.le))
    linarith
  intro b
  have hx : 0 < ‖x‖ := norm_pos_iff.2 fun h => by simp [h] at hV
  obtain ⟨α, β, hb, -⟩ := exists_norm_sq_smul_eq x b
  have h2 : ‖x‖ ^ 2 * ‖A (turn b) - turn (A b)‖ = √(α ^ 2 + β ^ 2) * ‖y‖ := by
    rw [← neg_sq β, ← norm_smul_add_smul_turn, ← abs_of_nonneg (sq_nonneg ‖x‖), ← Real.norm_eq_abs,
      ← norm_smul, smul_sub, ← map_smul, ← map_smul, ← map_smul, ← map_smul, hb]
    simp only [hy, map_add, map_sub, map_smul, turn_turn, map_neg]
    congr 1
    module
  have h3 : √(α ^ 2 + β ^ 2) * (‖A x‖ - ‖y‖) ≤ ‖x‖ ^ 2 * ‖A b‖ := by
    have h4 : ‖x‖ ^ 2 • A b = α • A x + β • turn (A x) + β • y := by
      rw [← map_smul, hb, map_add, map_smul, map_smul, hy]
      module
    rw [← abs_of_nonneg (sq_nonneg ‖x‖), ← Real.norm_eq_abs, ← norm_smul, h4, mul_sub,
      ← norm_smul_add_smul_turn]
    have h5 := norm_sub_le (α • A x + β • turn (A x) + β • y) (β • y)
    rw [add_sub_cancel_right, norm_smul] at h5
    have h6 := mul_le_mul_of_nonneg_right (hn α β).2 (norm_nonneg y)
    rw [← Real.norm_eq_abs] at h6
    linarith
  refine le_of_mul_le_mul_left (a := ‖x‖ ^ 2) ?_ (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
  have h5 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (α ^ 2 + β ^ 2))
  have h6 := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (Real.sqrt_nonneg (α ^ 2 + β ^ 2)) (norm_nonneg y))
  linarith

end Plane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X} {e₀ : P}

/-- The almost complex structures of a smooth family act continuously. -/
theorem IsSmoothFamily.continuousAt_apply (hJ : IsSmoothFamily J' e₀)
    (η : TangentBundle 𝓘(ℝ, E) X) : ContinuousAt (fun m : P × TangentBundle 𝓘(ℝ, E) X =>
      (⟨m.2.1, J' m.1 m.2.1 m.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (e₀, η) := by
  obtain ⟨O, hO, -, hJO⟩ := hJ
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun m : P × TangentBundle 𝓘(ℝ, E) X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) m.2.1
        (J' m.1 m.2.1)) (e₀, η) :=
    (hJO.contMDiffAt (x := (e₀, η.1)) (prod_mem_nhds hO univ_mem)).comp (e₀, η)
      (contMDiffAt_fst.prodMk ((Bundle.contMDiff_proj _).contMDiffAt.comp (e₀, η) contMDiffAt_snd))
  exact (h1.clm_bundle_apply (v := fun m : P × TangentBundle 𝓘(ℝ, E) X => m.2.2)
    contMDiffAt_snd).continuousAt

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **Surfaces near a holomorphic immersion.**  Let the surfaces `f k` tend to `u` at `p` with their
tangent planes, where `u` is a holomorphic immersion, and let the almost complex structures tend to
that of `u`.  If near `p` the surface runs in a holomorphic curve, of which `D` is the derivative,
then the derivative `A` of the map to the domain of this curve is conformal up to `r`. -/
theorem eventually_isConformalUpTo (hJ : IsSmoothFamily J' e₀) {κ : Type*} {l : Filter κ}
    {e : κ → P} (he : Tendsto e l (𝓝 e₀)) {f : κ → S → X} {u : S → X} {p : S}
    (hf : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f u {p}) (hi : Function.Injective (curveDeriv (E := E) u p))
    (hh : ∀ b, curveDeriv (E := E) u p (turn b) = structureAt (J' e₀) (u p) (curveDeriv u p b))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∀ᶠ q in l ×ˢ 𝓝 p, ∀ (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ b, D (turn b) = structureAt (J' (e q.1)) (f q.1 q.2) (D b)) →
        (∀ b, D (A b) = curveDeriv (f q.1) q.2 b) → IsConformalUpTo r A := by
  let ξ : TangentBundle (𝓡∂ 2) S := ⟨p, EuclideanSpace.single 1 1⟩
  rw [show 𝓝 p = map Bundle.TotalSpace.proj (𝓝 ξ) from
    (FiberBundle.map_proj_nhds (EuclideanSpace ℝ (Fin 2)) ξ).symm, prod_map_right]
  refine eventually_map.2 ?_
  -- the vectors tangent to the surfaces, in coordinates
  set x₀ := u p
  set a : E := curveDeriv u p ξ.2
  set I₀ := structureAt (J' e₀) x₀
  have ha : a ≠ 0 := fun h => by
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi (h.trans (map_zero _).symm))
    simp [ξ] at h3
  have hI₀ : I₀ (I₀ a) = -a := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact congrArg (fun L : E →L[ℝ] E => L a) ((hO' e₀ (mem_of_mem_nhds hO)).comp_self x₀)
  let T (η : TangentBundle 𝓘(ℝ, E) X) : E := tangentCoordChange 𝓘(ℝ, E) η.1 x₀ η.1 η.2
  have hT (z : E) : Tendsto T (𝓝 ⟨x₀, z⟩) (𝓝 z) := by
    have h1 : ContinuousAt T ⟨x₀, z⟩ :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousAt (by simp)).snd
    rwa [ContinuousAt, show T ⟨x₀, z⟩ = z from
      tangentCoordChange_self (mem_extChartAt_source _)] at h1
  have h1 : Tendsto (fun q : κ × TangentBundle (𝓡∂ 2) S => tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (f q.1) q.2)
      (l ×ˢ 𝓝 ξ) (𝓝 ⟨x₀, a⟩) := hf ξ rfl
  have h2 : Tendsto (fun q : κ × TangentBundle (𝓡∂ 2) S =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (f q.1) ⟨q.2.1, turn q.2.2⟩) (l ×ˢ 𝓝 ξ) (𝓝 ⟨x₀, I₀ a⟩) := by
    rw [← hh]
    exact (hf ⟨p, turn ξ.2⟩ rfl).comp
      (tendsto_fst.prodMk ((contMDiff_turn.continuous.tendsto ξ).comp tendsto_snd))
  have he' := he.comp (tendsto_fst (f := l) (g := 𝓝 ξ))
  have h3 := (hT _).comp ((hJ.continuousAt_apply ⟨x₀, a⟩).tendsto.comp (he'.prodMk_nhds h1))
  have h4 := (hT _).comp ((hJ.continuousAt_apply ⟨x₀, I₀ a⟩).tendsto.comp (he'.prodMk_nhds h2))
  have h5 := ((((hT _).comp h2).sub h3).norm.add (h4.add ((hT _).comp h1)).norm).const_mul 2
    |>.eventually_lt (((hT _).comp h1).norm.const_mul r) (by
      rw [show J' e₀ x₀ a = I₀ a from rfl, sub_self, show J' e₀ x₀ (I₀ a) = I₀ (I₀ a) from rfl, hI₀,
        neg_add_cancel, norm_zero, add_zero, mul_zero]
      exact mul_pos hr.1 (norm_pos_iff.2 ha))
  have h6 : ∀ᶠ q : κ × TangentBundle (𝓡∂ 2) S in l ×ˢ 𝓝 ξ,
      IsAlmostComplexStructure (J' (e q.1)) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact he'.eventually (mem_of_superset hO hO')
  filter_upwards [h5, h6] with q hq hJq D A hD hA
  let x : EuclideanSpace ℝ (Fin 2) := q.2.2
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := curveDeriv (f q.1) q.2.1
  let I : E →L[ℝ] E := structureAt (J' (e q.1)) (f q.1 q.2.1)
  let L : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (f q.1 q.2.1) x₀ (f q.1 q.2.1)
  have hq' : 2 * (‖L (D' (turn x)) - L (I (D' x))‖ + ‖L (I (D' (turn x))) + L (D' x)‖) <
    r * ‖L (D' x)‖ := hq
  have hD' (b : EuclideanSpace ℝ (Fin 2)) : D (turn b) = I (D b) := hD b
  have hA' (b : EuclideanSpace ℝ (Fin 2)) : D (A b) = D' b := hA b
  have hI (z : E) : I (I z) = -z :=
    congrArg (fun L : E →L[ℝ] E => L z) (hJq.comp_self (f q.1 q.2.1))
  refine isConformalUpTo_of_norm_lt (V := L.comp D) (x := x) hr.2 ?_
  simpa only [ContinuousLinearMap.comp_apply, map_sub, hD', hA', hI, map_neg, sub_neg_eq_add]
    using hq'

end BareCurves
