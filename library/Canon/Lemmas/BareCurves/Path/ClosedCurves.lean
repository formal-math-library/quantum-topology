/-
Closed holomorphic curves in the resolved conifold, for other almost complex structures.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.NonnegForms

/-!
# Closed curves in the resolved conifold

The form of the cone is exact.  So the closed curves in the resolved conifold lie in the zero
section, for each almost complex structure that this form tames off the zero section.

## Main result

* `BareCurves.mem_zeroSection_of_isHolomorphic`
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm coneForm_apply)
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- **Closed curves lie in the zero section** of the resolved conifold, when the form of the cone
tames the almost complex structure off this section. -/
theorem mem_zeroSection_of_isHolomorphic {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    {J : EndoField E X} (hJ : ∀ x v, 0 ≤ coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)])
    (hJ' : ∀ x, (e x).2 ≠ 0 → ∀ v, v ≠ 0 → 0 < coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)]) {u : BareMap (∅ : Set X)}
    (hu : u.IsHolomorphic fun _ => J) (p : u.carrier) : e (u.toFun p) ∈ zeroSection := by
  let f : u.carrier → Coord := fun q => e (u.toFun q)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Coord) ∞ f := he.contMDiff.comp hu.1
  -- the form of the cone as a bilinear form
  let B : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord) (F := ℝ)
      (0 : Fin 1)).symm : _ →L[ℝ] Coord →L[ℝ] ℝ).comp coneForm.curryLeft
  have hB : ∀ v w, B v w = coneForm ![v, w] := fun v w =>
    congrArg coneForm (funext fun i => by fin_cases i <;> rfl)
  have hB' : ∀ v w, B v w - B w v = 2 * coneForm ![v, w] := fun v w => by
    rw [hB, hB, coneForm_apply, coneForm_apply]
    simp only [Fin.sum_univ_two]
    ring
  let d := fun q => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))
  have hd : ∀ q, partialDeriv f 1 q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun q) (d q) ∧
      partialDeriv f 0 q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun q) (J (u.toFun q) (d q)) :=
    fun q => by
      have h := (((he.contMDiff (u.toFun q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      exact ⟨DFunLike.congr_fun h _, (DFunLike.congr_fun h _).trans (congrArg _ (hu.2 q))⟩
  have hκ : ∀ q j, partialDeriv (fun q => B (f q)) j q = B (partialDeriv f j q) := fun q j =>
    DFunLike.congr_fun (B.hasFDerivAt.hasMFDerivAt.comp q
      ((hf q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
  have h0 : ∀ q, partialDeriv (fun q => B (f q)) 1 q (partialDeriv f 0 q) -
      partialDeriv (fun q => B (f q)) 0 q (partialDeriv f 1 q) =
        2 * coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun q) (d q),
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u.toFun q) (J (u.toFun q) (d q))] := fun q => by
    rw [hκ, hκ, hB', (hd q).1, (hd q).2]
  have h1 := wedge_eq_zero_of_nonneg hf (B.contDiff.contMDiff.comp hf)
    (fun q hq => (u.mapsTo_boundary hq).elim)
    fun q => (mul_nonneg zero_le_two (hJ _ _)).trans_eq (h0 q).symm
  -- the curve is constant where it is off the zero section
  have h2 : ∀ q, (f q).2 ≠ 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, Coord) f q = 0 := fun q hq => by
    have h3 : d q = 0 := by
      by_contra h
      linarith [hJ' (u.toFun q) hq _ h, (h0 q).symm.trans (sub_eq_zero.2 (h1 q))]
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
    have hi : partialDeriv f i q = 0 := by
      fin_cases i
      · exact (hd q).2.trans (by rw [h3, map_zero, map_zero]; rfl)
      · exact (hd q).1.trans (by rw [h3, map_zero]; rfl)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hi
  by_contra h4
  have h5 : (f p).2 ≠ 0 := fun h => h4 ⟨hr ▸ mem_range_self _, h⟩
  have h6 : IsClopen {q | f q = f p} := by
    refine ⟨isClosed_eq hf.continuous continuous_const, isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    have hq' : (f q).2 ≠ 0 := (congrArg Prod.snd hq).trans_ne h5
    filter_upwards [eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) (U := {q | (f q).2 ≠ 0})
      (isOpen_ne_fun (continuous_snd.comp hf.continuous) continuous_const)
      (fun q _ => (hf q).mdifferentiableAt (by simp)) h2 hq'] with q' h
    exact h.trans hq
  obtain ⟨q, hq, hne⟩ := u.isBare p
  exact hne (he.isEmbedding.injective (h6.connectedComponent_subset rfl hq))

end BareCurves
