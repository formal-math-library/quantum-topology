/-
Paths from the complex structure of the resolved conifold to flat structures.
-/
import Canon.Lemmas.BareCurves.Path.FlatFamily
import Canon.Lemmas.BareCurves.Path.TorusLagrangian

/-!
# The paths to flat structures

For a small multiple of a cut area form, the paths from the complex structure of the resolved
conifold to flat structures are Lagrangian paths: the shifted conormal of a knot does not move.

## Main results

* `Supplements.isTorusDeformation_const`: a shifted conormal is a constant deformation.
* `BareCurves.exists_isLagrangianPath_flat`: the paths.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

section Torus

variable (hF : IsShiftedConormal γ F) (hF' : IsProperSolidTorus F)

include hF hF'

/-- A shifted conormal is a Lagrangian off the zero section. -/
theorem isLagrangianImmersion_of_isShiftedConormal :
    (∀ x, F x ∈ cotangentSphere ∧ (F x).2 ≠ 0) ∧
      IsLagrangianImmersion cotangentSphereTangent canonicalForm F := by
  obtain ⟨T, N, N', c, hc, hK, -, rfl⟩ := hF.exists_isKnotFrame
  refine ⟨fun x => ?_, hK.displacedTorus_isLagrangianImmersion c⟩
  obtain ⟨h1, h2, -⟩ := hK.inner_combination x.1 c x.2.re x.2.im
  refine ⟨⟨(hK.inner_table x.1).1, h1⟩, fun h => hc.ne' ?_⟩
  have h3 : (displacedTorus γ T N N' c x).2 = c • T x.1 + x.2.re • N x.1 + x.2.im • N' x.1 := rfl
  rw [← h2, ← h3, h, inner_zero_right]

variable (hτ : IsCutArea τ F) (a : ℝ)

include hτ

/-- Multiples of a cut area form change nothing on the tangent vectors at the torus. -/
theorem coneForm_add_smul_apply (x : ℝ × ℂ)
    {u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ cotangentSphereTangent (F x)) (hv : v ∈ cotangentSphereTangent (F x)) :
    (coneForm + a • τ (conifoldMap (F x))) ![fderiv ℝ conifoldMap (F x) u,
      fderiv ℝ conifoldMap (F x) v] = canonicalForm (F x) ![u, v] := by
  obtain ⟨hm, hm0⟩ := (isLagrangianImmersion_of_isShiftedConormal hF hF').1 x
  obtain ⟨ε, hε, h⟩ := hτ.eq_zero
  have h1 := norm_pos_iff.2 (conifoldMap_snd_ne_zero ⟨hm, hm0⟩)
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    h x _ (conifoldMap_mem hm hm0).1 (by rw [sub_self, norm_zero]; positivity) _
      (fderiv_conifoldMap_mem hm hm0 hu) _ (fderiv_conifoldMap_mem hm hm0 hv), smul_zero, add_zero]
  exact ResolvedConifoldTest.coneForm_conifoldMap _ _ _ hm hm0 hu hv

/-- A shifted conormal is a constant deformation for the form of the cone and a cut area form. -/
theorem _root_.Supplements.isTorusDeformation_const :
    IsTorusDeformation (fun x => coneForm + a • τ x) γ 1 0 fun _ => F := by
  obtain ⟨hm, hL⟩ := isLagrangianImmersion_of_isShiftedConormal hF hF'
  refine ⟨one_pos, hF'.1.comp contDiff_snd, hF, fun _ _ => hF', fun _ _ => hm, fun u _ =>
    ⟨hF'.1, fun x => ⟨(hL.2 x).1, fun v => ?_⟩⟩, fun k u _ θ φ s _ => ?_⟩
  · refine Iff.trans (and_congr_right fun hv => forall_congr' fun y => ?_) ((hL.2 x).2 v)
    have hy := hL.fderiv_mem x y
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, conifoldDiscrepancy_tangent _ (hm x).1 (hm x).2 hy hv,
      coneForm_add_smul_apply hF hF' hτ a x hy hv, sub_self, smul_zero, add_zero]
  · have h (s : ℝ) : liouvilleFlow s 0 = 0 := Prod.ext rfl (smul_zero _)
    simp [h]

end Torus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {i : thickening Homfly.Annulus.region → X} {e : X → Coord}

/-- **The paths from the complex structure to flat structures**: a family `J' θ κ R` for the times
`θ`, the slopes `κ` and the radii `R`. -/
theorem exists_isLagrangianPath_flat (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) (hF : IsShiftedConormal γ F) (hF' : IsProperSolidTorus F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {J : EndoField E X} (hJ : IsStandard e J)
    (hτ : IsCutArea τ F) {h : ℝ} (hh : 0 < h) :
    ∃ J' : ℝ → ℝ → ℝ → EndoField E X, (∀ κ R, J' 0 κ R = J) ∧
      (∀ κ > 0, ∀ R > 0, IsFlatOn e (J' 1 κ R) κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖}) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ∀ κ > 0, ∀ R > 0, ∀ x v,
        0 ≤ coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J' θ κ R x v)] ∧
        ((e x).2 ≠ 0 → v ≠ 0 → 0 < coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J' θ κ R x v)])) ∧
      ∀ {θ κ R : ℝ → ℝ} {m : ℝ}, 0 < m → ContDiff ℝ ∞ θ → ContDiff ℝ ∞ κ → ContDiff ℝ ∞ R →
        (∀ t, θ t ∈ Icc 0 1 ∧ κ t ∈ Icc m m⁻¹ ∧ R t ∈ Icc m m⁻¹) →
        ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
          IsRestriction e σ (fun x => coneForm + a • τ x) →
            IsLagrangianPath i (fun _ => e) (fun _ => σ) fun t => J' (θ t) (κ t) (R t) := by
  obtain ⟨r, hr0, hτa⟩ := hτ.eq_areaForm
  obtain ⟨J', hJ0, hJ1, hJ'⟩ := exists_isConePath_flat he hr hJ hh
  have hr1 := lt_min hr0 (half_pos hh)
  refine ⟨J', hJ0, hJ1, fun θ hθ κ hκ R hR x v => ?_, fun {θ κ R m} hm hθ hκ hR H => ?_⟩
  · have hm : 0 < min (min κ κ⁻¹) (min R R⁻¹) := by positivity
    obtain ⟨C, hC, h1⟩ := hJ' hr1 (min_le_right _ _) hm
    have h2 {a : ℝ} (ha : 0 < a) (h : min (min κ κ⁻¹) (min R R⁻¹) ≤ min a a⁻¹) :
        a ∈ Icc (min (min κ κ⁻¹) (min R R⁻¹)) (min (min κ κ⁻¹) (min R R⁻¹))⁻¹ :=
      ⟨h.trans (min_le_left _ _), (le_inv_comm₀ hm ha).1 (h.trans (min_le_right _ _))⟩
    have h3 := h1 (θ := fun _ => θ) (κ := fun _ => κ) (R := fun _ => R) contDiff_const
      contDiff_const contDiff_const fun _ =>
        ⟨hθ, h2 hκ (min_le_left _ _), h2 hR (min_le_right _ _)⟩
    exact ⟨(h3.nonneg hJ hC 0 x v).trans_eq (conePullback_apply _ _ _ _), fun hx hv =>
      (h3.pos he hr hJ hC 0 hx hv).trans_eq (conePullback_apply _ _ _ _)⟩
  obtain ⟨C, hC, hJ'⟩ := hJ' hr1 (min_le_right _ _) hm
  replace hJ' := hJ' hθ hκ hR H
  obtain ⟨a₀, ha₀, hσ⟩ := hJ'.exists_isEnergyBound he hr hJ hC hτ
    fun x hx hxr => hτa x hx (hxr.trans_le (min_le_left _ _))
  refine ⟨a₀, ha₀, fun a ha σ hσa => ?_⟩
  obtain ⟨ht, M, hM⟩ := hσ a ha σ hσa
  obtain ⟨hm, hL⟩ := isLagrangianImmersion_of_isShiftedConormal hF hF'
  obtain ⟨c, hc, C', R', -, hR'⟩ := exists_forall_hasPrimitiveNear_end (s₀ := 0) (s₁ := 0)
    (F := fun _ _ => F) (η := fun _ x => coneForm + a • τ x)
    (hF'.1.comp (contDiff_snd.comp contDiff_snd))
    (fun _ => Supplements.isTorusDeformation_const hF hF' hτ a)
    (fun _ => ⟨he, hr⟩) (fun _ => hσa) (fun _ x => (hi x).symm)
    (((isConicalOn_coneForm univ).add (hτ.isConicalOn.smul (c := fun _ => a)
      fun _ _ => le_rfl)).mono (subset_univ _))
  refine ⟨⟨he.contMDiff.comp contMDiff_snd, fun _ => he.isEmbedding.injective,
    isProperMap_id.prodMap (isProperMap_of_isSmoothEmbedding he hr), fun t => ?_, ht,
    ⟨M, fun t _ => hM t⟩, c, hc, C', R', fun _ _ => hR' 0 (by simp)⟩, hJ'.isSmoothFamily,
    fun t K _ ε hε => ?_, fun _ => isLagrangianEmbedding_of_torusPoint he
      (isProperSolidTorus_conifoldMap hF' hm) hi hr hσa fun x u v => ?_⟩
  · obtain ⟨O, hO, h1, -⟩ := hJ'.isSmoothFamily t
    exact h1 t (mem_of_mem_nhds hO)
  · refine .of_forall fun s x _ v v' => ?_
    rw [sub_self, abs_zero]
    have h1 := apply_nonneg_of_isTamed σ (ht t) x v
    have h2 := apply_nonneg_of_isTamed σ (ht t) x v'
    positivity
  · rw [fderiv_conifoldMap_comp hF'.1 hm]
    exact (coneForm_add_smul_apply hF hF' hτ a x (hL.fderiv_mem x u) (hL.fderiv_mem x v)).trans
      (hL.isotropic x u v)

end BareCurves
