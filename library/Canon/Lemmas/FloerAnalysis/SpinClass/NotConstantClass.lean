/-
A circle between the lower and the upper circles keeps constant fields out of the classes.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.ExtremumEnd
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftOffTrajectories

/-!
# A circle that keeps the constant fields out

On the surface of a diagram let a circle miss all lower and upper circles, let a connected part of
the surface off the lower circles hold the base point and lie on one side of the circle, and let a
connected part off the upper circles hold the base point and lie on the other side.  Then for
every compatible field the circle flows backwards to a loop about the source and forwards to a
loop about the sink, and a lift of the field to spinors turns its velocity once in opposite senses
at the two ends.  So no tuple with one point on each circle has the class of a field which is
constant in a trivialisation of the tangent bundle.

## Main results

* `FloerAnalysis.SpinClass.not_isGeneratorSpinClass_of_sides`: the class is not the constant one.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis

namespace SpinClass

/-- A curve with limits at both ends and its limits make a closed set. -/
theorem closure_range_subset {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X} {p p' : X}
    (hγ : Continuous γ) (hp : Tendsto γ atBot (𝓝 p)) (hp' : Tendsto γ atTop (𝓝 p')) :
    closure (range γ) ⊆ range γ ∪ {p, p'} := by
  have habs : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop : Tendsto (norm : ℝ → ℝ) (cocompact ℝ) atTop)
  have hneg : Tendsto (fun t : ℝ => -|t|) (cocompact ℝ) atBot :=
    tendsto_neg_atTop_atBot.comp habs
  have h1 := (hp.comp hneg).isCompact_insert_range_of_cocompact
    (f := fun t => γ (-|t|)) (hγ.comp (by fun_prop))
  have h2 := (hp'.comp habs).isCompact_insert_range_of_cocompact
    (f := fun t => γ |t|) (hγ.comp (by fun_prop))
  refine (closure_minimal ?_ (h1.union h2).isClosed).trans ?_
  · rintro _ ⟨t, rfl⟩
    rcases le_total t 0 with h | h
    · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonpos h]⟩)
    · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonneg h]⟩)
  · rintro q ((rfl | ⟨t, rfl⟩) | (rfl | ⟨t, rfl⟩))
    exacts [Or.inr (Or.inl rfl), Or.inl ⟨_, rfl⟩, Or.inr (Or.inr rfl), Or.inl ⟨_, rfl⟩]

/-- Exchanging a sign changes the sign of the determinant. -/
theorem triple_neg_mid (u v y : ℝ × ℂ) : triple u (-v) y = -triple u v y := by
  simp [triple]
  ring

/-- The three axes have determinant one, so an injective linear image of them has a determinant
other than zero. -/
theorem triple_ne_zero (f : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℂ) (hf : Injective f) :
    triple (f (1, 0, 0)) (f (0, 1, 0)) (f (0, 0, 1)) ≠ 0 := by
  let ι : ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℂ).prod ((Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).prod
      (Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)))
  have hι : Injective ι := fun u v h => by
    simp [ι] at h
    exact Prod.ext h.1 (Complex.ext h.2.1 h.2.2)
  have h := triple_map (f.comp ι) (1, 0) (0, 1) (0, Complex.I)
  have e : triple ((1, 0) : ℝ × ℂ) (0, 1) (0, Complex.I) = 1 := by simp [triple]
  rw [e, mul_one] at h
  have hdet : LinearMap.det (f.comp ι) ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 ((hf.comp hι) ((LinearMap.mem_ker.1 hv).trans (map_zero _).symm))
  rw [← h] at hdet
  simpa [ι] using hdet

section Velocity

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q} {Θ : ℝ → M → M} {ψ : ℝ × ℝ → M}

omit [T2Space M] in
/-- The opposite flow is a flow of the opposite field. -/
theorem IsFlow.rev (hΘ : IsFlow w Θ) : IsFlow (fun q => -w q) (fun t => Θ (-t)) := by
  refine ⟨ContMDiff.neg_section hΘ.smooth_field,
    hΘ.smooth.comp (((contDiff_neg (n := ∞)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun q => by simp [hΘ.zero], fun q => ?_, fun s t q => by rw [neg_add, hΘ.add]⟩
  have h := (hΘ.isIntegralCurve q).comp_mul (-1)
  rw [neg_one_smul] at h
  have e : (fun t => Θ t q) ∘ (fun t : ℝ => t * -1) = fun t => Θ (-t) q := funext fun t => by simp
  rw [e] at h
  exact h

omit [T2Space M] in
/-- The velocity along the time is the field. -/
theorem velocity_fst (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (a : ℝ × ℝ × ℝ) : velocity Θ ψ a (1, 0, 0) = w (moved Θ ψ a) := by
  obtain ⟨t, x⟩ := a
  have h1 := ((contMDiff_moved hΘ.smooth hψ).mdifferentiableAt (by simp)
    (x := (t, x))).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ => (s, x)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)).hasMFDerivAt
  have h := (h1.comp t h2).mfderiv.symm.trans (hΘ.isIntegralCurve (ψ x) t).mfderiv
  have h' := congrArg (fun A => A (1 : ℝ)) h
  exact h'.trans (one_smul ℝ _)

omit [T2Space M] in
/-- A field without zeros across a surface of constant values of a function makes the
differential of the flowed surface injective. -/
theorem injective_velocity (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} (hfc : ∀ x, f (ψ x) = c) {x : ℝ × ℝ}
    (hpos : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ψ x) (w (ψ x))))
    (hψd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ x)) (t : ℝ) :
    Injective (velocity Θ ψ (t, x)) := by
  have hΦ := contMDiff_moved hΘ.smooth hψ
  have hd : ∀ t, MDifferentiable (𝓡 3) (𝓡 3) (Θ t) := fun t =>
    (hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hat : ∀ a, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) a := fun a =>
    hΦ.mdifferentiableAt (by simp)
  have h0 : Injective (velocity Θ ψ (0, x)) := by
    refine (injective_iff_map_eq_zero
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (0, x))).2 fun v hv => ?_
    obtain ⟨r, y⟩ := v
    have hinr : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : ℝ × ℝ => ((0 : ℝ), y)) x
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
      ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)).hasMFDerivAt
    have hcomp := ((hat (0, x)).hasMFDerivAt.comp x hinr).mfderiv
    rw [show moved Θ ψ ∘ (fun y => ((0 : ℝ), y)) = ψ from funext fun y => hΘ.zero _] at hcomp
    set A : ℝ × ℝ × ℝ →L[ℝ] R3 := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (0, x)
    set B : ℝ × ℝ →L[ℝ] R3 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ x
    set D : R3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ψ x)
    have hy : B y = A (0, y) := congrArg (fun A => A y) hcomp
    set W : R3 := w (ψ x)
    have hw : A (1, 0, 0) = W :=
      (velocity_fst hΘ hψ (0, x)).trans (congrArg (fun q => (show R3 from w q)) (hΘ.zero _))
    have hv' : A (r, y) = 0 := hv
    rw [show ((r, y) : ℝ × ℝ × ℝ) = r • (1, 0, 0) + (0, y) by simp, map_add, map_smul, hw,
      ← hy] at hv'
    have hfψ : D (B y) = 0 := by
      have h := mfderiv_comp x (hf.mdifferentiableAt (by simp) (x := ψ x))
        (hψ.mdifferentiableAt (by simp) (x := x))
      rw [show f ∘ ψ = fun _ => c from funext hfc, mfderiv_const] at h
      exact (congrArg (fun A => A y) h).symm
    have hr : r = 0 := by
      have h := congrArg D hv'
      rw [map_add, map_smul, hfψ, add_zero, map_zero, smul_eq_zero] at h
      exact h.resolve_right hpos.ne'
    rw [hr, zero_smul, zero_add] at hv'
    exact Prod.ext hr (hψd (hv'.trans (map_zero B).symm))
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun a : ℝ × ℝ × ℝ => (t, (0 : ℝ × ℝ)) + a) (0, x)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) :=
    ((hasFDerivAt_id (0, x)).const_add (t, (0 : ℝ × ℝ))).hasMFDerivAt
  have h1 := ((hat _).hasMFDerivAt.comp (0, x) hτ).mfderiv
  have hfun : moved Θ ψ ∘ (fun a : ℝ × ℝ × ℝ => (t, (0 : ℝ × ℝ)) + a) = Θ t ∘ moved Θ ψ :=
    funext fun a => by
      simp only [Function.comp_apply, moved, Prod.fst_add, Prod.snd_add, zero_add, hΘ.add]
  rw [hfun, mfderiv_comp _ (hd t _) (hat _)] at h1
  have hinv : Injective (mfderiv (𝓡 3) (𝓡 3) (Θ t) (moved Θ ψ (0, x))) := by
    have h := mfderiv_comp (moved Θ ψ (0, x)) (hd (-t) _) (hd t _)
    rw [show Θ (-t) ∘ Θ t = id from funext fun q => by
      rw [Function.comp_apply, ← hΘ.add, neg_add_cancel, hΘ.zero, id], mfderiv_id] at h
    intro u v huv
    exact (congrArg (fun A => A u) h).trans ((congrArg
      (mfderiv (𝓡 3) (𝓡 3) (Θ (-t)) (Θ t (moved Θ ψ (0, x)))) huv).trans
      (congrArg (fun A => A v) h).symm)
  have h2 : Injective (velocity Θ ψ ((t, (0 : ℝ × ℝ)) + (0, x))) := fun u v huv =>
    h0 (hinv ((congrArg (fun A => A u) h1).trans
      (huv.trans (congrArg (fun A => A v) h1).symm)))
  have key : ∀ a, a = ((t, x) : ℝ × ℝ × ℝ) → Injective (velocity Θ ψ a) →
      Injective (velocity Θ ψ (t, x)) := by
    rintro a rfl h
    exact h
  exact key _ (by simp) h2

omit [T2Space M] in
/-- The velocities read in a trivialisation depend continuously on time and angle. -/
theorem continuous_apply_velocity (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (v : ℝ × ℝ × ℝ) :
    Continuous fun q : ℝ × ℝ => L _ (velocity Θ ψ (q.1, q.2, 0) v) := by
  have hc : Continuous fun q : ℝ × ℝ =>
      (⟨(q.1, q.2, 0), v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
      ((show Continuous fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)) by fun_prop).prodMk continuous_const)
  exact hLc.comp (((contMDiff_moved hΘ.smooth hψ).continuous_tangentMap (by simp)).comp hc)

omit [T2Space M] in
/-- The velocity along the circle repeats itself after a turn. -/
theorem periodic_velocity (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (hper : ∀ θ, ψ (θ + 2 * π, 0) = ψ (θ, 0)) (t : ℝ) :
    Periodic (fun θ => (⟨moved Θ ψ (t, θ, 0), velocity Θ ψ (t, θ, 0) (0, 1, 0)⟩ :
      TangentBundle (𝓡 3) M)) (2 * π) := by
  have hat : ∀ θ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => moved Θ ψ (t, θ, 0)) θ
      ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (t, θ, 0)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0))) := fun θ =>
    ((contMDiff_moved hΘ.smooth hψ).mdifferentiableAt (by simp)
      (x := (t, θ, 0))).hasMFDerivAt.comp θ (f := fun θ : ℝ => (t, θ, (0 : ℝ)))
      ((hasFDerivAt_const t θ).prodMk
        ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const (0 : ℝ) θ))).hasMFDerivAt
  intro θ
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + 2 * π) θ
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id θ).add_const (2 * π)).hasMFDerivAt
  have h := (hat (θ + 2 * π)).comp θ hs
  have e : (fun θ => moved Θ ψ (t, θ, 0)) ∘ (fun x : ℝ => x + 2 * π) =
      fun θ => moved Θ ψ (t, θ, 0) := funext fun x => congrArg (Θ t) (hper x)
  rw [e] at h
  refine Bundle.TotalSpace.ext (congrArg (Θ t) (hper θ)) (heq_of_eq ?_)
  exact congrArg (fun A => A (1 : ℝ)) (h.mfderiv.symm.trans (hat θ).mfderiv)

omit [T2Space M] in
/-- The velocity of the flowed reflected surface under the opposite flow. -/
theorem velocity_rev (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (t θ : ℝ) (v : ℝ × ℝ × ℝ) :
    (⟨moved (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) (t, θ, 0),
        velocity (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) (t, θ, 0) v⟩ :
      TangentBundle (𝓡 3) M) =
      ⟨moved Θ ψ (-t, θ, 0), velocity Θ ψ (-t, θ, 0) (-v.1, v.2.1, -v.2.2)⟩ := by
  set ρ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ))
  have e : moved (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) = moved Θ ψ ∘ ρ := rfl
  have h := ((contMDiff_moved hΘ.smooth hψ).mdifferentiableAt (by simp)
    (x := ρ (t, θ, 0))).hasMFDerivAt.comp (t, θ, 0)
      (ρ.hasFDerivAt (x := ((t, θ, 0) : ℝ × ℝ × ℝ))).hasMFDerivAt
  have h' := congrArg (fun A => A v) h.mfderiv
  rw [← e] at h'
  refine Bundle.TotalSpace.ext (congrArg (fun l => Θ (-t) (ψ (θ, l))) neg_zero) (heq_of_eq ?_)
  have key : ∀ a, a = ρ (t, θ, 0) → (show R3 from velocity Θ ψ a (ρ v)) =
      velocity (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) (t, θ, 0) v := by
    rintro a rfl
    exact h'.symm
  exact (key (-t, θ, 0) (by simp [ρ])).symm

end Velocity

section Cylinder

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q} {Θ : ℝ → M → M} {ψ : ℝ × ℝ → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [T2Space M] in
/-- The determinant of the field, the velocity of the circle and that towards the side keeps one
sign. -/
theorem exists_sign (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (hLi : ∀ q, Injective (L q)) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hinjd : ∀ t θ, Injective (velocity Θ ψ (t, θ, 0))) :
    ∃ ν : ℤ, (ν = 1 ∨ ν = -1) ∧ ∀ t θ, 0 < (ν : ℝ) * triple (L _ (w (moved Θ ψ (t, θ, 0))))
      (L _ (velocity Θ ψ (t, θ, 0) (0, 1, 0))) (L _ (velocity Θ ψ (t, θ, 0) (0, 0, 1))) := by
  set D : ℝ × ℝ → ℝ := fun q => triple (L _ (w (moved Θ ψ (q.1, q.2, 0))))
    (L _ (velocity Θ ψ (q.1, q.2, 0) (0, 1, 0))) (L _ (velocity Θ ψ (q.1, q.2, 0) (0, 0, 1)))
  have hD0 : ∀ q, D q ≠ 0 := fun q => by
    have h := triple_ne_zero ((L (moved Θ ψ (q.1, q.2, 0))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (q.1, q.2, 0)).toLinearMap)
      ((hLi _).comp (hinjd q.1 q.2))
    show triple (L _ (w _)) _ _ ≠ 0
    rw [← velocity_fst hΘ hψ]
    exact h
  have hDc : Continuous D := by
    have h := fun v => continuous_apply_velocity hΘ hψ hLc v
    have h0 : Continuous fun q : ℝ × ℝ => L _ (w (moved Θ ψ (q.1, q.2, 0))) := by
      simpa only [velocity_fst hΘ hψ] using h (1, 0, 0)
    have htriple : Continuous fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) => triple p.1 p.2.1 p.2.2 := by
      simp only [triple]
      fun_prop
    exact htriple.comp (h0.prodMk ((h (0, 1, 0)).prodMk (h (0, 0, 1))))
  suffices h : ∃ ν : ℤ, (ν = 1 ∨ ν = -1) ∧ ∀ q, 0 < (ν : ℝ) * D q from
    h.imp fun ν h => ⟨h.1, fun t θ => h.2 (t, θ)⟩
  rcases (hD0 0).lt_or_gt with h | h
  · refine ⟨-1, Or.inr rfl, fun q => ?_⟩
    by_contra hq
    obtain ⟨q', hq'⟩ := intermediate_value_univ 0 q hDc
      (show (0 : ℝ) ∈ Icc (D 0) (D q) from ⟨h.le, by push_cast at hq; linarith⟩)
    exact hD0 q' hq'
  · refine ⟨1, Or.inl rfl, fun q => ?_⟩
    by_contra hq
    obtain ⟨q', hq'⟩ := intermediate_value_univ q 0 hDc
      (show (0 : ℝ) ∈ Icc (D q) (D 0) from ⟨by push_cast at hq; linarith, h.le⟩)
    exact hD0 q' hq'

omit [T2Space M] in
/-- Along a cylinder on which the field has a lift to spinors the velocity of the circle keeps
its number of turns. -/
theorem winds_eq_of_cylinder (hΘ : IsFlow w Θ) (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (hper : ∀ θ, ψ (θ + 2 * π, 0) = ψ (θ, 0))
    (hLi : ∀ q, Injective (L q)) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hinjd : ∀ t θ, Injective (velocity Θ ψ (t, θ, 0))) {P : Set M} {s : M → ℂ × ℂ}
    (hs : ContinuousOn s P) (hsp : ∀ q ∈ P, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) {t₀ t₁ : ℝ}
    (hmem : ∀ t ∈ uIcc t₀ t₁, ∀ θ, moved Θ ψ (t, θ, 0) ∈ P) {m n : ℤ}
    (hm : Winds (fun θ => normal (s (moved Θ ψ (t₀, θ, 0)))
      (L _ (velocity Θ ψ (t₀, θ, 0) (0, 1, 0)))) m)
    (hn : Winds (fun θ => normal (s (moved Θ ψ (t₁, θ, 0)))
      (L _ (velocity Θ ψ (t₁, θ, 0) (0, 1, 0)))) n) : m = n := by
  set T : ℝ → ℝ := fun r => t₀ + r * (t₁ - t₀) with hT
  have hTI : ∀ r ∈ Icc (0 : ℝ) 1, T r ∈ uIcc t₀ t₁ := fun r hr => by
    rcases le_total t₀ t₁ with h | h
    · rw [uIcc_of_le h]
      constructor <;> simp only [hT] <;> nlinarith [hr.1, hr.2]
    · rw [uIcc_of_ge h]
      constructor <;> simp only [hT] <;> nlinarith [hr.1, hr.2]
  set G : ℝ → ℝ → ℂ := fun t θ =>
    normal (s (moved Θ ψ (t, θ, 0))) (L _ (velocity Θ ψ (t, θ, 0) (0, 1, 0))) with hGdef
  have hG := winds_of_homotopy (G := fun r => G (T r)) ?_ ?_ ?_ (n := m)
    (show Winds (G (T 0)) m by rw [show T 0 = t₀ by simp [hT]]; exact hm)
  · exact (show Winds (G t₁) m by rw [show t₁ = T 1 by simp [hT]]; exact hG).unique hn
  · have hΦc : Continuous fun q : ℝ × ℝ => moved Θ ψ (T q.1, q.2, 0) :=
      (contMDiff_moved hΘ.smooth hψ).continuous.comp
        (f := fun q : ℝ × ℝ => (T q.1, q.2, (0 : ℝ))) (by fun_prop)
    have hsc : ContinuousOn (fun q : ℝ × ℝ => s (moved Θ ψ (T q.1, q.2, 0)))
        (Icc 0 1 ×ˢ univ) :=
      hs.comp hΦc.continuousOn fun q hq => hmem _ (hTI q.1 hq.1) q.2
    have hvc : Continuous fun q : ℝ × ℝ => L _ (velocity Θ ψ (T q.1, q.2, 0) (0, 1, 0)) :=
      (continuous_apply_velocity hΘ hψ hLc (0, 1, 0)).comp
        (f := fun q : ℝ × ℝ => (T q.1, q.2)) (by fun_prop)
    exact continuous_normal.comp_continuousOn
      (f := fun q : ℝ × ℝ => (s (moved Θ ψ (T q.1, q.2, 0)),
        L _ (velocity Θ ψ (T q.1, q.2, 0) (0, 1, 0)))) (hsc.prodMk hvc.continuousOn)
  · intro r hr θ
    obtain ⟨hsp1, hsp2⟩ := hsp _ (hmem _ (hTI r hr) θ)
    have hlin := fun ρ : ℝ =>
      (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (T r, θ, 0)) ρ (1, 0, 0))
    refine normal_ne_zero (fun h => ?_) hsp1 hsp2 fun ρ e => ?_
    · rw [← velocity_fst hΘ hψ] at h
      have e := hinjd (T r) θ (a₁ := (1, 0, 0)) (a₂ := 0) ((hLi _ (h.trans (map_zero _).symm)).trans
        (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (T r, θ, 0))).symm)
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
    · rw [← velocity_fst hΘ hψ, ← map_smul] at e
      have e' := hinjd (T r) θ (a₁ := (0, 1, 0)) (a₂ := ρ • (1, 0, 0))
        ((hLi _ e).trans (hlin ρ).symm)
      have e'' : ((0, 1, 0) : ℝ × ℝ × ℝ) = ρ • ((1, 0, 0) : ℝ × ℝ × ℝ) := e'
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e''
  · intro r _ θ
    have h : ∀ {p q : TangentBundle (𝓡 3) M}, p = q →
        normal (s p.1) (L p.1 p.2) = normal (s q.1) (L q.1 q.2) := fun e => e ▸ rfl
    have h' := h (periodic_velocity hΘ hψ hper (T r) θ)
    simp only at h'
    simp only [hGdef]
    exact h'

end Cylinder

section Obstruction

variable {M : Type*} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z : M} {x : Fin g → M} {u₀ : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **A circle that keeps the constant class out.**  If a circle of the surface off all the circles
has on one side a connected part of the surface off the lower circles and on the other side one
off the upper circles, both holding the base point, then the class of a field with constant
coordinates in a trivialisation is the class of no tuple with one point on each lower and each
upper circle. -/
theorem not_isGeneratorSpinClass_of_sides
    (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (hLi : ∀ q, Injective (L q))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {ψ : ℝ × ℝ → M} (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ)
    (hper : ∀ θ, ψ (θ + 2 * π, 0) = ψ (θ, 0))
    (hinj : InjOn (fun θ => ψ (θ, 0)) (Ico 0 (2 * π)))
    (hψs : ∀ x, ψ x ∈ H₁ ∩ H₂)
    (hψd : ∀ θ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (θ, 0)))
    {Ra Rb : Set M} (hRa : Ra ⊆ H₁ ∩ H₂) (hRb : Rb ⊆ H₁ ∩ H₂)
    (hRac : IsPreconnected Ra) (hRbc : IsPreconnected Rb) (hza : z ∈ Ra) (hzb : z ∈ Rb)
    (hα : ∀ i, ∀ q ∈ Ra ∪ range (fun θ => ψ (θ, 0)), q ∉ range (α i))
    (hβ : ∀ j, ∀ q ∈ Rb ∪ range (fun θ => ψ (θ, 0)), q ∉ range (β j))
    (hca : ∀ θ, ψ (θ, 0) ∉ Ra) (hcb : ∀ θ, ψ (θ, 0) ∉ Rb)
    (hsa : ∀ θ, ∀ᶠ l in 𝓝[>] (0 : ℝ), ψ (θ, l) ∈ Ra)
    (hsb : ∀ θ, ∀ᶠ l in 𝓝[<] (0 : ℝ), ψ (θ, l) ∈ Rb)
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k)))
    (hu₀ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u₀) {c₀ : ℝ × ℂ}
    (hc₀ : ∀ q, L q (u₀ q) = c₀) :
    ¬ HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x
      (Manifold.VectorFieldClass.mk u₀ hu₀) := by
  intro hgen
  obtain ⟨w, hw, v, hv, hball, hclass⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hgen
  obtain ⟨hwc, a₀, b₀, a, b, f, c, ha, hb, -, -, ha₀, hb₀, hZ, ⟨hst₀, -, -, hst₃⟩, hf, hpos,
    ⟨hfc, hflt, hfgt⟩, hαdef, hβdef⟩ := id hw
  obtain ⟨Θ, hΘs, hΘ0, hint, hadd, huniq⟩ := exists_flow hwc
  have hflow : IsFlow w Θ := ⟨hwc, hΘs, hΘ0, hint, hadd⟩
  have hfd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by simp)
  have hfin : (insert a₀ (range a) ∪ insert b₀ (range b)).Finite :=
    ((finite_range a).insert a₀).union ((finite_range b).insert b₀)
  have hne : ∀ q ∈ H₁ ∩ H₂, w q ≠ 0 := fun q hq h => by
    rcases (hZ q).1 h with h | h
    exacts [(ha h).2 hq.2, (hb h).2 hq.1]
  have hneΘ : ∀ q ∈ H₁ ∩ H₂, ∀ t, w (Θ t q) ≠ 0 := fun q hq t h => hne q hq (by
    have := eq_const_of_zero hwc (hint q) h 0
    simp only [hΘ0] at this
    rw [this]
    exact h)
  have honce : ∀ q ∈ H₁ ∩ H₂, ∀ q' ∈ H₁ ∩ H₂, ∀ t, Θ t q = q' → q = q' := fun q hq q' hq' t h => by
    have hmono := strictMono_comp hfd hpos (hint q) (hneΘ q hq)
    have h0 : t = 0 := hmono.injective (by simp [hΘ0, h, hfc q hq, hfc q' hq'])
    rw [← h, h0, hΘ0]
  have hback : ∀ q ∈ H₁ ∩ H₂, ∃ p ∈ insert a₀ (range a),
      Tendsto (fun t => Θ t q) atBot (𝓝 p) := fun q hq => by
    obtain ⟨p, hp, hlim, hlt⟩ := exists_tendsto_atBot hwc hfd hfin hZ hpos (hint q)
      (hneΘ q hq 0)
    refine ⟨p, hp.resolve_right fun h => ?_, hlim⟩
    have := hlt 0
    rw [hΘ0, hfc q hq] at this
    linarith [hfgt p (hb h)]
  have hfwd : ∀ q ∈ H₁ ∩ H₂, ∃ p ∈ insert b₀ (range b),
      Tendsto (fun t => Θ t q) atTop (𝓝 p) := fun q hq => by
    obtain ⟨p, hp, hlim, hlt⟩ := exists_tendsto_atTop hwc hfd hfin hZ hpos (hint q)
      (hneΘ q hq 0)
    refine ⟨p, hp.resolve_left fun h => ?_, hlim⟩
    have := hlt 0
    rw [hΘ0, hfc q hq] at this
    linarith [hflt p (ha h)]
  have hlima : ∀ q ∈ H₁ ∩ H₂, (∀ i, q ∉ range (α i)) →
      Tendsto (fun t => Θ t q) atBot (𝓝 a₀) := fun q hq hqα => by
    obtain ⟨p, rfl | ⟨i, rfl⟩, hlim⟩ := hback q hq
    · exact hlim
    · exact absurd ((hαdef i).ge ⟨hq, _, hint q, hΘ0 q, hlim⟩) (hqα i)
  have hlimb : ∀ q ∈ H₁ ∩ H₂, (∀ j, q ∉ range (β j)) →
      Tendsto (fun t => Θ t q) atTop (𝓝 b₀) := fun q hq hqβ => by
    obtain ⟨p, rfl | ⟨j, rfl⟩, hlim⟩ := hfwd q hq
    · exact hlim
    · exact absurd ((hβdef j).ge ⟨hq, _, hint q, hΘ0 q, hlim⟩) (hqβ j)
  have hSa : IsSided w Θ ψ Ra a₀ z := by
    have hsub : Ra ∪ range (fun θ => ψ (θ, 0)) ⊆ H₁ ∩ H₂ :=
      union_subset hRa (range_subset_iff.2 fun θ => hψs _)
    exact ⟨hψ, hper, hinj, hRac, hza, hca, hsa,
      fun q hq => ⟨hne q (hsub hq), hlima q (hsub hq) fun i => hα i q hq⟩,
      fun q hq q' hq' => honce q (hsub hq) q' (hsub hq')⟩
  have hSb : IsSided (fun q => -w q) (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) Rb b₀ z := by
    have hr : (fun θ : ℝ => ψ (θ, -0)) = fun θ => ψ (θ, 0) := by simp
    have hsub : Rb ∪ range (fun θ => ψ (θ, 0)) ⊆ H₁ ∩ H₂ :=
      union_subset hRb (range_subset_iff.2 fun θ => hψs _)
    refine ⟨hψ.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff,
      fun θ => by simpa using hper θ, by simpa [hr] using hinj, hRbc, hzb,
      fun θ => by simpa using hcb θ, fun θ => ?_, ?_, ?_⟩
    · exact (show Tendsto (fun l : ℝ => -l) (𝓝[>] 0) (𝓝[<] 0) by
        simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually (hsb θ)
    all_goals simp only [neg_zero]
    · exact fun q hq => ⟨neg_ne_zero.2 (hne q (hsub hq)),
        (hlimb q (hsub hq) fun j => hβ j q hq).comp tendsto_neg_atBot_atTop⟩
    · exact fun q hq q' hq' t => honce q (hsub hq) q' (hsub hq') (-t)
  have hinjd : ∀ t θ, Injective (velocity Θ ψ (t, θ, 0)) := fun t θ =>
    injective_velocity hflow hψ hf (fun x => hfc _ (hψs x)) (hpos _ (hne _ (hψs _))) (hψd θ) t
  -- the sign of the circle followed by the side
  obtain ⟨ν, hν, hνD⟩ := exists_sign hflow hψ hLi hLc hinjd
  -- the two ends
  obtain ⟨ea, hea, hea0, hlina⟩ := exists_isLinearIn hst₀
  obtain ⟨eb, heb, heb0, hlinb⟩ := exists_isLinearIn hst₃
  have hlina' : IsLinearIn w ea fun _ => 1 := by
    simpa using hlina
  have hlinb' : IsLinearIn (fun q => -w q) eb fun _ => 1 := by
    refine (show (fun i : Fin 3 => -if (i : ℕ) < 3 then (-1 : ℝ) else 1) = fun _ => 1 from
      funext fun i => by simp) ▸ hlinb.neg
  have hwa : w a₀ = 0 := (hZ _).2 (Or.inl (mem_insert _ _))
  have hwb : w b₀ = 0 := (hZ _).2 (Or.inr (mem_insert _ _))
  obtain ⟨Pa, Ta, hPac, hPa, -, hPaW⟩ := exists_cap_winds hflow hSa hLi hLc hlina' hea hea0 hwa
    hν hνD
  have hrev := fun t θ v => velocity_rev hflow hψ t θ v
  have hν' : -ν = 1 ∨ -ν = -1 := by omega
  obtain ⟨Pb, Tb, hPbc, hPb, -, hPbW⟩ := exists_cap_winds (L := fun q => -L q) hflow.rev hSb
    (fun q => neg_injective.comp (hLi q)) hLc.neg hlinb' heb heb0 (by simp [hwb]) hν' (by
      intro t θ
      have e1 := congrArg (fun p : TangentBundle (𝓡 3) M => -L p.1 p.2) (hrev t θ (0, 1, 0))
      have e2 := congrArg (fun p : TangentBundle (𝓡 3) M => -L p.1 p.2) (hrev t θ (0, 0, 1))
      have e3 : (-L _) (-w (moved (fun t => Θ (-t)) (fun x => ψ (x.1, -x.2)) (t, θ, 0))) =
          L _ (w (moved Θ ψ (-t, θ, 0))) := by
        have key : ∀ m m', m = m' → (-L m) (-w m) = L m' (w m') := by
          rintro m _ rfl
          simp
        exact key _ _ (congrArg (fun l => Θ (-t) (ψ (θ, l))) neg_zero)
      simp only at e1 e2
      simp only [LinearMap.neg_apply] at e3 ⊢
      rw [e1, e2, e3]
      have h1 : velocity Θ ψ (-t, θ, 0) (-0, 1, -0) = velocity Θ ψ (-t, θ, 0) (0, 1, 0) := by simp
      have h2 : velocity Θ ψ (-t, θ, 0) (-0, 0, -1) = -velocity Θ ψ (-t, θ, 0) (0, 0, 1) := by
        rw [show ((-0, 0, -1) : ℝ × ℝ × ℝ) = -(0, 0, 1) by simp]
        exact map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) (-t, θ, 0)) _
      erw [h1, h2, map_neg, neg_neg, triple_neg_mid]
      have := hνD (-t) θ
      push_cast
      linarith)
  -- the compact set between the ends
  set Cyl : Set M := (fun q : ℝ × ℝ => moved Θ ψ (q.1, q.2, 0)) ''
    (uIcc (-Ta) Tb ×ˢ Icc 0 (2 * π)) with hCyl
  have hcyl : ∀ t ∈ uIcc (-Ta) Tb, ∀ θ, moved Θ ψ (t, θ, 0) ∈ Cyl := fun t ht θ => by
    have hp : Periodic (fun θ => moved Θ ψ (t, θ, 0)) (2 * π) := fun θ => congrArg (Θ t) (hper θ)
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ (by positivity) θ
    exact ⟨(t, y), ⟨ht, Ico_subset_Icc_self hy⟩, e.symm⟩
  have hP : IsCompact (Pa ∪ Pb ∪ Cyl) :=
    (hPac.union hPbc).union ((isCompact_uIcc.prod isCompact_Icc).image
      ((contMDiff_moved hΘs hψ).continuous.comp (by fun_prop)))
  have hPne : ∀ q ∈ Pa ∪ Pb ∪ Cyl, w q ≠ 0 := by
    rintro q ((hq | hq) | ⟨⟨t, θ⟩, -, rfl⟩)
    exacts [(hPa q hq).1, neg_ne_zero.1 (hPb q hq).1, hneΘ _ (hψs _) t]
  have hoff : ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = z ∨ ∃ k, γ 0 = x k) →
      Disjoint (Pa ∪ Pb ∪ Cyl) (closure (range γ)) := by
    intro γ hγ h0
    obtain ⟨q₀, hq₀s, hγ0⟩ : ∃ q₀ ∈ H₁ ∩ H₂, γ 0 = q₀ := ⟨γ 0, by
      rcases h0 with h | ⟨k, h⟩ <;> rw [h]
      exacts [hRa hza, ((hαdef _).le (hxα k)).1], rfl⟩
    have hγeq : γ = fun t => Θ t q₀ := funext fun t => hγ0 ▸ huniq γ hγ t
    subst hγeq
    obtain ⟨p, hp, hlim⟩ := hback q₀ hq₀s
    obtain ⟨p', hp', hlim'⟩ := hfwd q₀ hq₀s
    refine disjoint_left.2 fun q hq hqc => ?_
    rcases closure_range_subset hγ.continuous hlim hlim' hqc with ⟨t, rfl⟩ | rfl | rfl
    · simp only at hq
      rcases h0 with h | ⟨k, h⟩ <;> simp only [hΘ0] at h <;> subst h
      · rcases hq with (hq | hq) | ⟨⟨t', θ⟩, -, e⟩
        · exact (hPa _ hq).2.2 t rfl
        · exact (hPb _ hq).2.2 (-t) (by simp)
        · have h1 := congrArg (Θ (-t')) e
          simp only [moved, ← hadd, neg_add_cancel, hΘ0] at h1
          exact hSa.circle_ne θ (honce _ hq₀s _ (hψs _) _ h1.symm).symm
      · obtain ⟨-, γ', hγ', hγ'0, hla⟩ := (hαdef _).le (hxα k)
        obtain ⟨-, γ'', hγ'', hγ''0, hlb⟩ := (hβdef _).le (hxβ k)
        rcases hq with (hq | hq) | ⟨⟨t', θ⟩, -, e⟩
        · have h1 : Tendsto (fun s => Θ (s + t) (x k)) atBot (𝓝 (a (σ k))) := by
            rw [show γ' = fun s => Θ s (x k) from funext fun s => hγ'0 ▸ huniq γ' hγ' s] at hla
            exact hla.comp (tendsto_atBot_add_const_right atBot t tendsto_id)
          exact ha₀ ⟨σ k, tendsto_nhds_unique h1
            (by simpa only [hadd] using (hPa _ hq).2.1)⟩
        · have h1 : Tendsto (fun s => Θ (s + t) (x k)) atTop (𝓝 (b (τ k))) := by
            rw [show γ'' = fun s => Θ s (x k) from funext fun s => hγ''0 ▸ huniq γ'' hγ'' s] at hlb
            exact hlb.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
          have h2 := (hPb _ hq).2.1.comp tendsto_neg_atTop_atBot
          simp only [Function.comp_def, neg_neg, ← hadd] at h2
          exact hb₀ ⟨τ k, tendsto_nhds_unique h1 h2⟩
        · have h1 := congrArg (Θ (-t')) e
          simp only [moved, ← hadd, neg_add_cancel, hΘ0] at h1
          exact hα (σ k) (ψ (θ, 0)) (Or.inr ⟨θ, rfl⟩)
            (honce _ hq₀s _ (hψs _) _ h1.symm ▸ hxα k)
    · exact hPne _ hq ((hZ _).2 (Or.inl hp))
    · exact hPne _ hq ((hZ _).2 (Or.inr hp'))
  obtain ⟨s, hs, hsp⟩ := exists_spinor_off_trajectories L hLi hLc hw σ τ hxα hxβ ⟨(hRa hza).1,
    (hRa hza).2⟩ hv hball hu₀ hc₀ hclass hP hoff
  -- the two numbers of turns
  have hWa := hPaW s (hs.mono (subset_union_left.trans subset_union_left))
    fun q hq => hsp q (Or.inl (Or.inl hq))
  have hWb : Winds (fun θ => normal (s (moved Θ ψ (Tb, θ, 0)))
      (L _ (velocity Θ ψ (Tb, θ, 0) (0, 1, 0)))) ν := by
    have h := hPbW s (hs.mono (subset_union_right.trans subset_union_left))
      fun q hq => ⟨by simpa using (hsp q (Or.inl (Or.inr hq))).1, (hsp q (Or.inl (Or.inr hq))).2⟩
    have hneg : Winds (fun _ => (-1 : ℂ)) 0 :=
      ⟨fun _ => π * Complex.I, continuous_const, fun _ => Complex.exp_pi_mul_I, by simp⟩
    have h' := hneg.mul h
    rw [zero_add, neg_neg] at h'
    convert h' using 1
    funext θ
    have e := congrArg (fun p : TangentBundle (𝓡 3) M => normal (s p.1) (L p.1 p.2))
      (hrev (-Tb) θ (0, 1, 0))
    simp only [neg_zero] at e
    replace e := e.trans (congrArg (fun t => normal (s (moved Θ ψ (t, θ, 0)))
      (L _ (velocity Θ ψ (t, θ, 0) (0, 1, 0)))) (neg_neg Tb))
    have hnn : ∀ (σ : ℂ × ℂ) (Y : ℝ × ℂ), normal σ (-Y) = -normal σ Y := fun σ Y => by
      simpa using normal_smul (-1) σ Y
    rw [LinearMap.neg_apply, hnn, e]
    ring
  have := winds_eq_of_cylinder hflow hψ hper hLi hLc hinjd hs hsp
    (fun t ht θ => Or.inr (hcyl t ht θ)) hWa hWb
  omega

end Obstruction

end SpinClass

end FloerAnalysis
