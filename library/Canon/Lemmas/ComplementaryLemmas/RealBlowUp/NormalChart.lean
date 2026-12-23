/-
Coordinates of a manifold around a submanifold and their transition maps.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.ManifoldLift

/-!
# Coordinates around a submanifold

Coordinates of a manifold `X` around a submanifold `ι : Y → X`, near a point `y`, are a local
diffeomorphism `Φ` from `Y × ℝᵏ` to `X` that is `ι` on the zero section.  They identify `ℝᵏ` with
the normal space of `Y` at `y`.  Two such coordinates differ by a local diffeomorphism that is the
identity on the zero section.

## Main results

* `ComplementaryLemmas.RealBlowUp.IsNormalAt`: coordinates around a submanifold.
* `ComplementaryLemmas.RealBlowUp.IsNormalAt.exists_transition`: the transition map.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k m : ℕ}

/-- The derivative of a map of manifolds, as a linear map of the model vector spaces. -/
def deriv (f : B → X) (b : B) : E' →L[ℝ] E := mfderiv I' I f b

variable {I I'} in
/-- A map that is a local diffeomorphism at a point is one at all points near it. -/
theorem eventually_isLocalDiffeomorphAt {f : B → X} {b : B} (h : IsLocalDiffeomorphAt I' I ∞ f b) :
    ∀ᶠ c in 𝓝 b, IsLocalDiffeomorphAt I' I ∞ f c := by
  obtain ⟨e, hb, he⟩ := h
  filter_upwards [e.open_source.mem_nhds hb] with c hc using ⟨e, hc, he⟩

/-- The map `Φ` gives coordinates of `X` around the submanifold `ι : Y → X` near `y`: it is a local
diffeomorphism from `Y × ℝᵏ` and agrees with `ι` on the zero section. -/
structure IsNormalAt (ι : Y → X) (Φ : Y × 𝔼 k → X) (y : Y) : Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt (normalModel K k) I ∞ Φ (y, 0)
  eventually_eq : ∀ᶠ z in 𝓝 y, Φ (z, 0) = ι z

/-- The tangent vectors of `X` at `ι y` that are tangent to `Y`. -/
abbrev tangentImage (ι : Y → X) (y : Y) : Submodule ℝ (TangentSpace I (ι y)) :=
  LinearMap.range (mfderiv K I ι y : TangentSpace K y →ₗ[ℝ] TangentSpace I (ι y))

/-- The normal vector of `Y` at `y` that the coordinates `Φ` assign to a vector of `ℝᵏ`. -/
def normalDir (ι : Y → X) (Φ : Y × 𝔼 k → X) (y : Y) :
    𝔼 k →ₗ[ℝ] TangentSpace I (ι y) ⧸ tangentImage I K ι y :=
  (tangentImage I K ι y).mkQ.comp ((deriv I (normalModel K k) Φ (y, 0)).toLinearMap.comp
    (LinearMap.inr ℝ F (𝔼 k)) : 𝔼 k →ₗ[ℝ] E)

/-- The class of the sum of a vector of a subspace and a multiple of a vector. -/
theorem mkQ_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} {x y z : V}
    {s : ℝ} (h : x = z + s • y) (hz : z ∈ S) : S.mkQ x = s • S.mkQ y := by
  rw [h, map_add, map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hz, zero_add]

namespace IsNormalAt

variable {I K} {ι : Y → X} {Φ : Y × 𝔼 k → X} {Φ' : Y × 𝔼 m → X} {y : Y}

/-- Coordinates around a submanifold near a point are coordinates near each point near it. -/
theorem eventually (h : IsNormalAt I K ι Φ y) : ∀ᶠ z in 𝓝 y, IsNormalAt I K ι Φ z := by
  have h1 : Tendsto (fun z : Y => (z, (0 : 𝔼 k))) (𝓝 y) (𝓝 (y, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h1.eventually (eventually_isLocalDiffeomorphAt h.isLocalDiffeomorphAt),
    eventually_eventually_nhds.2 h.eventually_eq] with z hz₁ hz₂ using ⟨hz₁, hz₂⟩

/-- The derivative of `ι` is the derivative of the coordinates along the zero section. -/
theorem deriv_zero (h : IsNormalAt I K ι Φ y) (w : F) :
    deriv I K ι y w = deriv I (normalModel K k) Φ (y, 0) (w, 0) := by
  have h1 : HasMFDerivAt K (normalModel K k) (fun y : Y => (y, (0 : 𝔼 k))) y
      ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] 𝔼 k)) :=
    (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
  have h2 := HasMFDerivAt.comp (f := fun y : Y => (y, (0 : 𝔼 k))) y
    (h.isLocalDiffeomorphAt.mdifferentiableAt (by simp)).hasMFDerivAt h1
  have h3 : ι =ᶠ[𝓝 y] Φ ∘ fun y => (y, 0) := h.eventually_eq.mono fun y hy => hy.symm
  exact congrArg (fun L : F →L[ℝ] E => L w) (h3.mfderiv_eq.trans h2.mfderiv)

/-- The coordinates assign a nonzero normal vector to a nonzero vector. -/
theorem normalDir_injective (h : IsNormalAt I K ι Φ y) :
    Function.Injective (normalDir I K ι Φ y) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
  have h1 : deriv I (normalModel K k) Φ (y, 0) (w, 0) =
      deriv I (normalModel K k) Φ (y, 0) (0, u) := (h.deriv_zero w).symm.trans hw
  have h2 := (h.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).injective h1
  exact (congrArg Prod.snd h2).symm

/-- **The transition map of two coordinates around a submanifold.**  It is smooth and the identity
on the zero section, and its derivative relates the normal vectors assigned by the two
coordinates. -/
theorem exists_transition (h : IsNormalAt I K ι Φ y) (h' : IsNormalAt I K ι Φ' y) :
    ∃ Ψ : Y × 𝔼 k → Y × 𝔼 m, (∀ᶠ x in 𝓝 (y, (0 : 𝔼 k)),
      ContMDiffAt (normalModel K k) (normalModel K m) ∞ Ψ x ∧ Φ' (Ψ x) = Φ x) ∧
      ∀ᶠ z in 𝓝 y, Ψ (z, 0) = (z, 0) ∧
        ∀ u, normalDir I K ι Φ z u = normalDir I K ι Φ' z (normalDeriv K Ψ z u) := by
  have h1 : Tendsto (fun z : Y => (z, (0 : 𝔼 k))) (𝓝 y) (𝓝 (y, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h1' : Tendsto (fun z : Y => (z, (0 : 𝔼 m))) (𝓝 y) (𝓝 (y, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  let σ := h'.isLocalDiffeomorphAt.localInverse
  have hσ : σ.source ∈ 𝓝 (Φ (y, 0)) := by
    rw [h.eventually_eq.self_of_nhds, ← h'.eventually_eq.self_of_nhds]
    exact σ.open_source.mem_nhds h'.isLocalDiffeomorphAt.localInverse_mem_source
  have hΨ : ∀ᶠ x in 𝓝 (y, (0 : 𝔼 k)),
      ContMDiffAt (normalModel K k) (normalModel K m) ∞ (σ ∘ Φ) x ∧ Φ' (σ (Φ x)) = Φ x := by
    filter_upwards [eventually_isLocalDiffeomorphAt h.isLocalDiffeomorphAt,
      h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually_mem hσ] with x hx₁ hx₂
    exact ⟨(σ.contMDiffOn.contMDiffAt (σ.open_source.mem_nhds hx₂)).comp x hx₁.contMDiffAt,
      h'.isLocalDiffeomorphAt.localInverse_right_inv hx₂⟩
  refine ⟨σ ∘ Φ, hΨ, ?_⟩
  have h0 : ∀ᶠ z in 𝓝 y, σ (Φ (z, 0)) = (z, 0) := by
    filter_upwards [h.eventually_eq, h'.eventually_eq, h1'.eventually_mem
      (σ.open_target.mem_nhds h'.isLocalDiffeomorphAt.localInverse_mem_target)] with z hz₁ hz₂ hz₃
    rw [hz₁, ← hz₂]
    exact h'.isLocalDiffeomorphAt.localInverse_left_inv hz₃
  filter_upwards [h0, h'.eventually, h1.eventually (eventually_eventually_nhds.2 hΨ)]
    with z hz₁ hz₂ hz₃
  refine ⟨hz₁, fun u => ?_⟩
  let D : F × 𝔼 k →L[ℝ] F × 𝔼 m := mfderiv (normalModel K k) (normalModel K m) (σ ∘ Φ) (z, 0)
  have h2 : deriv I (normalModel K k) Φ (z, 0) (0, u) =
      deriv I (normalModel K m) Φ' (z, 0) (D (0, u)) := by
    have h3 : MDifferentiableAt (normalModel K m) I Φ' ((σ ∘ Φ) (z, 0)) :=
      (congrArg (MDifferentiableAt (normalModel K m) I Φ') hz₁).mpr
        (hz₂.isLocalDiffeomorphAt.mdifferentiableAt (by simp))
    have h4 := h3.hasMFDerivAt.comp (z, (0 : 𝔼 k))
      (hz₃.self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 : Φ =ᶠ[𝓝 (z, 0)] Φ' ∘ (σ ∘ Φ) := hz₃.mono fun x hx => hx.2.symm
    refine (congrArg (fun L : F × 𝔼 k →L[ℝ] E => L (0, u))
      (h5.mfderiv_eq.trans h4.mfderiv)).trans ?_
    exact congrArg (fun x => deriv I (normalModel K m) Φ' x (D (0, u))) hz₁
  have h6 : deriv I (normalModel K k) Φ (z, 0) (0, u) = deriv I K ι z (D (0, u)).1 +
      (1 : ℝ) • deriv I (normalModel K m) Φ' (z, 0) (0, (D (0, u)).2) := by
    rw [h2, hz₂.deriv_zero, one_smul, ← map_add]
    simp
  have h7 : deriv I K ι z (D (0, u)).1 ∈ tangentImage I K ι z := ⟨(D (0, u)).1, rfl⟩
  exact (mkQ_eq_smul (S := tangentImage I K ι z) h6 h7).trans (one_smul ℝ _)

end IsNormalAt

end ComplementaryLemmas.RealBlowUp
