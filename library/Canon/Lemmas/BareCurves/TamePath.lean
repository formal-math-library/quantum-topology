/-
Paths of almost complex structures along which curves of bounded area stay in a compact set.
-/
import Canon.Lemmas.BareCurves.Confinement
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Tame paths

Let a symplectic form, an almost complex structure and a proper embedding `w` into a vector space
depend on the time.  If the area bounds the energy, and if far out the form has primitives at the
scale of the distance, both with constants that do not depend on the time, then the curves of
bounded area stay in one compact set.

## Main definitions and results

* `BareCurves.IsTamePath L w σ J`: the paths.
* `BareCurves.IsTamePath.exists_isCompact`: curves of bounded area stay in a compact set.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form `σ` **bounds the energy** in the coordinates `w` at the point `x`, with the constant
`M`: the values of `σ` on the complex lines of `J` bound those of `σ` and the squares of the lengths
in `w`. -/
def IsEnergyBound (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (w : X → V) (M : ℝ)
    (x : X) : Prop :=
  (∀ v v' : TangentSpace 𝓘(ℝ, E) x, |σ.toFun x ![v, v']| ≤
    M * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v', J x v'])) ∧
  ∀ v : TangentSpace 𝓘(ℝ, E) x, ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v)‖ ^ 2 ≤
    M * σ.toFun x ![v, J x v]

/-- **A tame path** of data on `X` with the subset `L`: forms `σ t`, structures `J t` tamed by them,
and proper embeddings `w t` into a vector space, in which the forms bound the energy and have, far
out, primitives that vanish on `L`, at the scale of the distance.  The constants are the same for
all times between `0` and `1`. -/
structure IsTamePath (L : Set X) (w : ℝ → X → V) (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ fun q : ℝ × X => w q.1 q.2
  injective : ∀ t, Function.Injective (w t)
  isProperMap : IsProperMap fun q : ℝ × X => (q.1, w q.1 q.2)
  isAlmostComplexStructure : ∀ t, IsAlmostComplexStructure (J t)
  isTamed : ∀ t, (σ t).IsTamed (J t)
  exists_isEnergyBound : ∃ M, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsEnergyBound (σ t) (J t) (w t) M x
  exists_hasPrimitiveNear : ∃ c > 0, ∃ C R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R ≤ ‖w t x‖ →
    HasPrimitiveNear (σ t) L (w t) C (c * ‖w t x‖) x

/-- The constant of primitives can be enlarged. -/
theorem HasPrimitiveNear.mono {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {w : X → V} {C C' r : ℝ}
    {x : X} (h : HasPrimitiveNear σ L w C r x) (hC : C ≤ C') : HasPrimitiveNear σ L w C' r x := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := h
  exact ⟨κ, h1, h2, fun y y' hy hy' => (h3 y y' hy hy').trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _)), h4⟩

/-- **Confinement along a tame path**: for structures near those of the path, the curves of bounded
area stay in one compact set. -/
theorem IsTamePath.exists_isCompact [FiniteDimensional ℝ V] {L : Set X} {w : ℝ → X → V}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsTamePath L w σ J) (a : ℝ) : ∃ K, IsCompact K ∧ ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ (u : BareMap L)
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
      u.IsHolomorphic J' → area u (σ t) ≤ a → ∀ p, u.toFun p ∈ K := by
  obtain ⟨M, hM⟩ := h.exists_isEnergyBound
  obtain ⟨c, hc, C, R, hR⟩ := h.exists_hasPrimitiveNear
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_le_max E X V (max C (10 * max M 0)) a hc
  have hw (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (w t) :=
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨Prod.snd '' ((fun q : ℝ × X => (q.1, w q.1 q.2)) ⁻¹'
    (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 (max R R₀))), (h.isProperMap.isCompact_preimage
      (isCompact_Icc.prod (isCompact_closedBall 0 _))).image continuous_snd,
    1 / (2 * (max M 0 + 1)), by positivity, fun t ht u J' hJ' hu ha p =>
      ⟨(t, u.toFun p), ⟨ht, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩⟩
  have hq := apply_nonneg_of_isTamed (σ t) (h.isTamed t)
  refine hR₀ (σ t) L (w t) R u (hw t) (h.injective t)
    (fun x hx => (hR t ht x hx).mono (le_max_left _ _)) (IsTameMap.mono ?_ (le_max_right _ _)) ha p
  refine isTameMap_of_isHolomorphic (σ t) (h.isAlmostComplexStructure t) (h.isTamed t) (hw t) hM0
    hM0 (by positivity) ?_ ?_ hJ' hu (fun p v v' => ((hM t ht _).1 v v').trans ?_)
    fun p v => ((hM t ht _).2 v).trans ?_
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · gcongr
    exact le_max_left _ _
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq _ v)

end BareCurves
