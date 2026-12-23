/-
The sign of the solutions of the linearised equation: other bases and other parametrisations.
-/
import Canon.Lemmas.BareCurves.Linear.NearSign
import Canon.Lemmas.BareCurves.Linear.TangentSign

/-!
# Changes of a basis of solutions

The sign of a basis of the solutions of the linearised equation along a curve changes by the sign of
the determinant of the change of the basis.  It does not depend on the parametrisation of the curve.

## Main results

* `BareCurves.HasTangentSign.mul_sign_det`: **another basis**.
* `BareCurves.HasTangentSign.comp`: **another parametrisation**.
-/

open Filter FloerAnalysis.Orientation Manifold Set SingularInstanton SkeinCount Topology
open scoped ContDiff Matrix

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J : EndoField E X} {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {s : ℤˣ}

/-- **The sign of another basis** of solutions. -/
theorem HasTangentSign.mul_sign_det {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → X}
    {ψ : Fin d → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {ξ ξ' : Fin d → S → E}
    (h : HasTangentSign J i u closes ψ ξ A s) {B : Matrix (Fin d) (Fin d) ℝ}
    (hξ : ∀ j p, ξ' j p - ∑ k, B k j • ξ k p ∈ range (curveDeriv (E := E) u p)) {s' : ℤˣ}
    (hs' : (s' : ℤ) = s * SignType.sign B.det) :
    HasTangentSign J i u closes ψ ξ' (A * B) s' := by
  obtain ⟨I, f, hI, hf, hA, Q, M', σ, hσ, hs⟩ := h
  refine ⟨I, f, hI, hf, hA, Q, M', σ, hσ, ?_⟩
  -- the functionals of the border are linear
  have hQ (k : Fin d) : (fun w => Q w k) ∈ pointForms S E := by
    obtain ⟨_, -, ht⟩ := id hσ
    exact (ht.isFraming σ.ne_zero).1.2.1 k
  have h1 : (Matrix.of fun k j => Q (fun p => -I p (I p (ξ' j p))) k) + M' * (A * B) =
      ((Matrix.of fun k j => Q (fun p => -I p (I p (ξ j p))) k) + M' * A) * B := by
    rw [add_mul, Matrix.mul_assoc]
    congr 1
    ext k j
    obtain ⟨p, a, hp⟩ := hQ k
    have h2 (w : S → E) : Q w k = a (w p) := congrFun hp w
    have h3 := (neg_comp_apply_eq_zero_iff hI p _).2 (hξ j p)
    rw [map_sub, sub_eq_zero] at h3
    simp only [Matrix.of_apply, Matrix.mul_apply, h2]
    refine (congrArg a h3).trans ?_
    simp [mul_comm]
  rw [h1, Matrix.det_mul, sign_mul, hs', hs]
  push_cast
  ring

/-- **The sign of a basis** of solutions does not depend on the parametrisation of the curve. -/
theorem HasTangentSign.comp [FiniteDimensional ℝ E] {u v : BareMap (range i)}
    {ψ : Fin d → u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {ξ : Fin d → u.carrier → E}
    (h : HasTangentSign J i u.toFun closes ψ ξ A s) (hc : IsSpinTest closes)
    (hu : IsBorderedCurve J i u.toFun) {Ω : u.carrier → E [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolume J i u.toFun Ω) (hv : v.IsHolomorphic fun _ => J)
    (e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier) (he : u.toFun ∘ e = v.toFun) :
    HasTangentSign J i v.toFun closes (fun k q => (ψ k (e q)).comp (surfaceDeriv e q))
      (fun j q => ξ j (e q)) A s := by
  obtain ⟨I, f, hI, hf, hA, Q, M', σ, hσ, hs⟩ := h
  have hJ := hu.isAlmostComplexStructure
  have he' : v.toFun ∘ e.symm = u.toFun := by
    rw [← he]
    exact funext fun p => congrArg u.toFun (e.apply_symm_apply p)
  -- transport to the curve itself
  have hΘ : IsTransport (fun _ : ℝ => J) i 0 (fun _ => u.toFun) univ (fun _ _ => .id ℝ E)
      fun _ _ => .id ℝ E :=
    ⟨fun _ _ => .of_forall fun _ _ h => h, fun _ _ => .of_forall fun _ _ h => h,
      fun _ _ => .of_forall fun _ => rfl, fun _ _ => .of_forall fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => .of_forall fun _ _ => rfl, fun _ _ => .of_forall fun _ a => ⟨a, rfl⟩,
      fun _ _ => .of_forall fun _ _ m v hm => ⟨m, v, hm, rfl⟩⟩
  have hψ (k : Fin d) : (fun p => (-(I p).comp (I p)).comp (ψ k p)) ∈
      bundleForms J u.toFun fun p => -(I p).comp (I p) := by
    obtain ⟨U0, T0, -, -, -, -, -, -, -, -, -, -, -, hU, hT, -⟩ := exists_normalRealisation hu hI
    obtain ⟨_, -, ht⟩ := id hσ
    rw [← hT] at ht
    exact hT ▸ (ht.isFraming σ.ne_zero).1.1 k
  obtain ⟨I', f', h1, hI', hf', hA', h2⟩ := (hΘ.eventually_exists_hasBorderSign hc
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩ hu hΩ
    (.of_forall fun _ => ⟨v, hv, e.symm, he'⟩) hI hf hA hσ
    (η := fun _ k p => (-(I p).comp (I p)).comp (ψ k p)) rfl univ_mem fun k =>
      ⟨fun _ _ => hψ k, ((hψ k).1.continuous.comp continuous_snd).continuousOn⟩).self_of_nhds
        v hv e.symm he'
  have h3 (q) : I' q = I (e q) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h4 := h1.turn_map (e q) (mem_univ _) x
    rwa [e.symm_apply_apply] at h4
  -- the border in the other parametrisation
  have h4 (k : Fin d) : carryForm (E := E) u.toFun v.toFun e.symm e.symm.symm (fun _ => .id ℝ E)
      (fun _ => .id ℝ E) univ (fun p => (-(I p).comp (I p)).comp (ψ k p)) =
        fun q => (-(I' q).comp (I' q)).comp ((ψ k (e q)).comp (surfaceDeriv e q)) := by
    refine funext fun q => ContinuousLinearMap.ext fun b => ?_
    have h5 := h1.carryForm_apply hu.injective (fun p hp => (hp trivial).elim) (mem_univ (e q))
      (f := fun p => (-(I p).comp (I p)).comp (ψ k p)) (D := univ) (a := surfaceDeriv e q b)
      (b := b) (by
        rw [e.symm_apply_apply, ← he, curveDeriv_comp]
        rfl)
    rw [e.symm_apply_apply] at h5
    rw [h5, h3]
    rfl
  refine ⟨I', f', hI', hf', hA', fun w => Q fun p => w (e.symm p), M', σ, ?_, ?_⟩
  · simp only [h4] at h2
    exact h2
  · simpa only [h3, e.apply_symm_apply] using hs

end BareCurves
