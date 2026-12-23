/-
Variations of Cauchy-Riemann equations with parameters.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Equation
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.BareCurves.Persistence.MixedDerivatives

/-!
# Variations of Cauchy-Riemann equations

The linearised equation at any parameter and at any map.

## Main definition

* `BareCurves.HasVariation`: the change of the left side of the equation.

## Main results

* `BareCurves.hasVariation_zero`: the linearised equation at zero.
* `BareCurves.IsCurveFamily.exists_hasVariation`: smooth maps have variations.
* `BareCurves.hasVariation_fderiv`: the derivatives of a smooth family of parameters and maps are a
  variation.
-/

open Metric Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

/-- The derivative of `s a(s)` at zero. -/
theorem hasDerivAt_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E}
    (ha : ContinuousAt a 0) : HasDerivAt (fun s => s • a s) (a 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact (ha.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall
    fun s hs => by simp [slope_def_module, smul_smul, inv_mul_cancel₀ hs])

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The left side of the equation of `z` at the parameter `q` changes by `f` when the parameter
moves by `η` and the map by `ζ`. -/
def HasVariation (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (q : Q) (z : S → Fin n → ℂ)
    (η : Q) (ζ : S → Fin n → ℂ) (f : S → EuclideanSpace ℝ (Fin 2) → (Fin n → ℂ)) : Prop :=
  ∀ p v, HasDerivAt (fun s : ℝ => familyTerm (j (q + s • η)) (J (q + s • η)) (b (q + s • η))
    (z + s • ζ) p v) (f p v) 0

variable {ρ : ℝ} {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)} {q : Q}

/-- Variations can be multiplied by numbers. -/
theorem HasVariation.smul {z ζ : S → Fin n → ℂ} {η : Q}
    {f : S → EuclideanSpace ℝ (Fin 2) → (Fin n → ℂ)} (h : HasVariation j J b q z η ζ f) (a : ℝ) :
    HasVariation j J b q z (a • η) (a • ζ) (a • f) := fun p v => by
  have h1 : HasDerivAt (fun s : ℝ => s * a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) (h p v) h1 (zero_mul a).symm
  simpa only [smul_smul] using! h2

variable [BorderedRiemannSurface S]

/-- The structures of the surface are smooth in the parameter. -/
theorem differentiableAt_surface (h : IsCurveFamily ρ j J b) (hq : q ∈ ball 0 ρ) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (fun q => j q p v) q := by
  have hc := patchInv_self_mem p
  have hc0 := patchInv_re_nonneg p p
  obtain ⟨ζ, rfl⟩ := patchVector_surjective hc hc0 v
  have h1 : ContDiffOn ℝ ∞ (fun q => patchTurn p (j q) (patchInv p p) ζ) (ball 0 ρ) :=
    (contDiffOn_patchTurn h p ζ).comp (f := fun q => (q, patchInv p p)) (by fun_prop)
      fun q hq => ⟨hq, hc, hc0⟩
  refine ((patchVector p (patchInv p p)).differentiableAt.comp q
    ((h1.contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt (by simp))).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  have h2 := patchVector_patchTurn (j := j q) hc hc0 ζ
  rw [patch_patchInv (mem_extChartAt_source p)] at h2
  exact h2.symm

/-- The map zero is a solution for the parameter zero. -/
theorem familyTerm_zero (h : IsCurveFamily ρ j J b) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    familyTerm (j 0) (J 0) (b 0) 0 p v = 0 := by
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (0 : S → Fin n → ℂ) p = 0 := mfderiv_const
  have h2 : b 0 (⟨p, v⟩, 0) = 0 := (h.zero p).2.2 v
  simp only [familyTerm, h1, Pi.zero_apply, h2, add_zero]
  exact (congrArg₂ (· + ·) rfl (map_zero (J 0 (p, 0)))).trans (add_zero 0)

/-- **The linearised equation at zero** is a variation. -/
theorem hasVariation_zero (h : IsCurveFamily ρ j J b) (η : Q) {ζ : S → Fin n → ℂ}
    (hζ : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ) :
    HasVariation j J b 0 0 η ζ fun p v => linearTerm b η ζ p v := by
  intro p v
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ p
  let H (s : ℝ) : Fin n → ℂ := d v + J (s • η) (p, s • ζ p) (d (j (s • η) p v))
  have h1 : ContinuousAt H 0 := by
    have e1 := (h.contMDiffOn_structure.contMDiffAt (x := (0, p, 0))
      ((isOpen_ball.prod (isOpen_univ.prod isOpen_ball)).mem_nhds
        ⟨mem_ball_self h.pos, mem_univ _, mem_ball_self h.pos⟩)).continuousAt
    have e2 : ContinuousAt (fun s : ℝ => J (s • η) (p, s • ζ p)) 0 :=
      ContinuousAt.comp_of_eq e1 (f := fun s : ℝ => (s • η, p, s • ζ p)) (by fun_prop) (by simp)
    have e3 : ContinuousAt (fun s : ℝ => j (s • η) p v) 0 :=
      ContinuousAt.comp_of_eq (differentiableAt_surface h (mem_ball_self h.pos) p v).continuousAt
        (f := fun s : ℝ => s • η) (by fun_prop) (zero_smul ℝ η)
    exact continuousAt_const.add (e2.clm_apply (d.continuous.continuousAt.comp e3))
  have h2 : HasDerivAt (fun s : ℝ => (s • η, s • ζ p)) (η, ζ p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const (ζ p))
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (differentiableAt_inhomogeneous h ⟨p, v⟩).hasFDerivAt h2 (by rw [zero_smul, zero_smul]; rfl)
  have h4 : H 0 = dbar ζ p v := by
    simp only [H, zero_smul, (h.zero p).1, (h.zero p).2.1]
    rfl
  refine (((hasDerivAt_smul_zero h1).add h3).congr_of_eventuallyEq
    (.of_forall fun s => ?_)).congr_deriv (congrArg (· + _) h4)
  have h5 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (0 + s • ζ) p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) = s • d := by
    rw [zero_add]
    exact const_smul_mfderiv (hζ p) s
  simp only [familyTerm, h5, zero_add, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, H, smul_add,
    smul_apply, map_smul]
  rfl

variable (j J b) in
/-- The left side of the equation for a parameter, a value of the map and its derivative. -/
private def leftSide (p : S) (v : EuclideanSpace ℝ (Fin 2))
    (x : Q × (Fin n → ℂ) × (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ))) : Fin n → ℂ :=
  x.2.2 v + J x.1 (p, x.2.1) (x.2.2 (j x.1 p v)) + b x.1 (⟨p, v⟩, x.2.1)

/-- The left side of the equation is smooth in the parameter, the map and its derivative. -/
private theorem differentiableAt_leftSide (h : IsCurveFamily ρ j J b) (hq : q ∈ ball 0 ρ) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) {w : Fin n → ℂ} (hw : w ∈ ball 0 ρ)
    (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) :
    DifferentiableAt ℝ (leftSide j J b p v) (q, w, a) := by
  have h1 : DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) => J x.1 (p, x.2)) (q, w) := by
    have h2 := h.contMDiffOn_structure.contMDiffAt (x := (q, p, w))
      ((isOpen_ball.prod (isOpen_univ.prod isOpen_ball)).mem_nhds ⟨hq, mem_univ _, hw⟩)
    exact (ContMDiffAt.comp (q, w) (f := fun x : Q × (Fin n → ℂ) => (x.1, p, x.2)) h2
      (contDiff_fst.contMDiff.prodMk (contMDiff_const.prodMk
        contDiff_snd.contMDiff)).contMDiffAt).contDiffAt.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, v⟩, x.2)) (q, w) := by
    have h3 := h.contMDiffOn_inhomogeneous.contMDiffAt
      (x := (q, (⟨p, v⟩ : TangentBundle (𝓡∂ 2) S), w))
      ((isOpen_ball.prod (isOpen_univ.prod isOpen_ball)).mem_nhds ⟨hq, mem_univ _, hw⟩)
    exact (ContMDiffAt.comp (q, w) (f := fun x : Q × (Fin n → ℂ) =>
      (x.1, (⟨p, v⟩ : TangentBundle (𝓡∂ 2) S), x.2)) h3 (contDiff_fst.contMDiff.prodMk
        (contMDiff_const.prodMk contDiff_snd.contMDiff)).contMDiffAt).contDiffAt.differentiableAt
          (by simp)
  have h3 : DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) × (EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (Fin n → ℂ)) => (x.1, x.2.1)) (q, w, a) := by fun_prop
  have h4 : DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) × (EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (Fin n → ℂ)) => x.2.2) (q, w, a) := by fun_prop
  have h5 : DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) × (EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (Fin n → ℂ)) => j x.1 p v) (q, w, a) :=
    DifferentiableAt.comp (g := fun q => j q p v) (q, w, a) (differentiableAt_surface h hq p v)
      differentiableAt_fst
  exact ((h4.clm_apply (differentiableAt_const v)).add ((DifferentiableAt.comp (q, w, a) h1
    h3).clm_apply (h4.clm_apply h5))).add (DifferentiableAt.comp (g := fun x : Q × (Fin n → ℂ) =>
      b x.1 (⟨p, v⟩, x.2)) (q, w, a) h2 h3)

/-- The change of the left side is the value of its derivative. -/
private theorem hasDerivAt_familyTerm (h : IsCurveFamily ρ j J b) (hq : q ∈ ball 0 ρ)
    {z ζ : S → Fin n → ℂ} {p : S} (hzρ : z p ∈ ball 0 ρ)
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p)
    (hζ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ p) (η : Q) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => familyTerm (j (q + s • η)) (J (q + s • η)) (b (q + s • η))
      (z + s • ζ) p v) (fderiv ℝ (leftSide j J b p v) (q, z p, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p)
        (η, ζ p, mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ p)) 0 := by
  let D (w : S → Fin n → ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p
  have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
      HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h2 : HasDerivAt (fun s : ℝ => (q + s • η, z p + s • ζ p, D (z + s • ζ))) (η, ζ p, D ζ) 0 :=
    (h1 _ _).prodMk ((h1 _ _).prodMk ((h1 (D z) (D ζ)).congr_of_eventuallyEq
      (.of_forall fun s => (mfderiv_add hz (hζ.const_smul s)).trans
        (congrArg (D z + ·) (const_smul_mfderiv hζ s)))))
  exact (differentiableAt_leftSide h hq p v hzρ (D z)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
    (by simp)

/-- Smooth maps have variations. -/
theorem IsCurveFamily.exists_hasVariation (h : IsCurveFamily ρ j J b) (hq : q ∈ ball 0 ρ)
    {z ζ : S → Fin n → ℂ} (hzρ : ∀ p, z p ∈ ball 0 ρ)
    (hz : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z)
    (hζ : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ) (η : Q) :
    ∃ f, HasVariation j J b q z η ζ f :=
  ⟨_, fun p v => hasDerivAt_familyTerm h hq (hzρ p) (hz p) (hζ p) η v⟩

/-- Variations can be subtracted. -/
theorem HasVariation.sub (h : IsCurveFamily ρ j J b) (hq : q ∈ ball 0 ρ) {z ζ ζ' : S → Fin n → ℂ}
    (hzρ : ∀ p, z p ∈ ball 0 ρ) (hz : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z)
    (hζ : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ)
    (hζ' : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ') {η η' : Q}
    {f f' : S → EuclideanSpace ℝ (Fin 2) → (Fin n → ℂ)} (h1 : HasVariation j J b q z η ζ f)
    (h2 : HasVariation j J b q z η' ζ' f') :
    HasVariation j J b q z (η - η') (ζ - ζ') (f - f') := fun p v => by
  have h3 := (h1 p v).unique (hasDerivAt_familyTerm h hq (hzρ p) (hz p) (hζ p) η v)
  have h4 := (h2 p v).unique (hasDerivAt_familyTerm h hq (hzρ p) (hz p) (hζ' p) η' v)
  refine (hasDerivAt_familyTerm h hq (hzρ p) (hz p) ((hζ p).sub (hζ' p)) _ v).congr_deriv
    (Eq.trans ((congrArg _ ?_).trans (map_sub _ _ _)) (congrArg₂ (· - ·) h3 h4).symm)
  exact congrArg (fun a => (η - η', ζ p - ζ' p, a)) (mfderiv_sub (hζ p) (hζ' p))

/-- The derivatives of a smooth family of maps are smooth. -/
theorem contMDiffAt_fderiv_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X → S → Fin n → ℂ} {x : X} {p : S} (hz : ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2))
      𝓘(ℝ, Fin n → ℂ) ∞ (fun q : X × S => z q.1 q.2) (x, p)) (c : X) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (fun p => fderiv ℝ (fun x => z x p) x c) p := by
  have h1 := (contMDiffAt_mfderiv_family (K := 𝓘(ℝ, X)) (f := fun p x => z x p)
    (v := (p, (⟨x, c⟩ : TangentBundle 𝓘(ℝ, X) X))) (hz.comp (p, x) (f := fun q => (q.2, q.1))
      (contMDiffAt_snd.prodMk contMDiffAt_fst))).comp p
        (f := fun p => (p, (⟨x, c⟩ : TangentBundle 𝓘(ℝ, X) X)))
          (contMDiffAt_id.prodMk contMDiffAt_const)
  refine h1.congr_of_eventuallyEq (.of_forall fun p => ?_)
  exact congrArg (fun L : X →L[ℝ] (Fin n → ℂ) => L c) mfderiv_eq_fderiv.symm

/-- The derivatives of functions that are real on the boundary are real there. -/
theorem fderiv_mem_realFunctions {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X → S → Fin n → ℂ} {x : X} (hz : ∀ p, ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2))
      𝓘(ℝ, Fin n → ℂ) ∞ (fun q : X × S => z q.1 q.2) (x, p))
    (hzr : ∀ᶠ x in 𝓝 x, z x ∈ realFunctions S n) (c : X) :
    (fun p => fderiv ℝ (fun x => z x p) x c) ∈ realFunctions S n := by
  refine ⟨fun p => contMDiffAt_fderiv_family (hz p) c, fun p hp k => ?_⟩
  have h1 : HasFDerivAt (fun x => z x p) (fderiv ℝ (fun x => z x p) x) x :=
    (((hz p).comp x (f := fun x => (x, p)) (contMDiffAt_id.prodMk
      contMDiffAt_const)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 := ((Complex.imCLM ∘L .proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).hasFDerivAt.comp x
    h1).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hzr.mono fun x hx => hx.2 p hp k))
  exact congrArg (fun L : X →L[ℝ] ℝ => L c) h2

/-- **The derivatives of a smooth family** of parameters and maps are a variation. -/
theorem hasVariation_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsCurveFamily ρ j J b) {y : X → Q} {z : X → S → Fin n → ℂ} {x c : X}
    (hy : DifferentiableAt ℝ y x) (hz : ∀ p, ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun q : X × S => z q.1 q.2) (x, p)) (hyρ : y x ∈ ball 0 ρ) (hzρ : ∀ p, z x p ∈ ball 0 ρ)
    {f : S → EuclideanSpace ℝ (Fin 2) → (Fin n → ℂ)}
    (hf : ∀ p v, HasDerivAt (fun s : ℝ => familyTerm (j (y (x + s • c))) (J (y (x + s • c)))
      (b (y (x + s • c))) (z (x + s • c)) p v) (f p v) 0) :
    HasVariation j J b (y x) (z x) (fderiv ℝ y x c) (fun p => fderiv ℝ (fun x => z x p) x c) f := by
  intro p v
  let ζ (p : S) : Fin n → ℂ := fderiv ℝ (fun x => z x p) x c
  let D (w : S → Fin n → ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p
  have hG := (differentiableAt_leftSide h hyρ p v (hzρ p) (D (z x))).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => x + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add x
  have h2 (p : S) : DifferentiableAt ℝ (fun x => z x p) x :=
    ((hz p).comp x (f := fun x => (x, p))
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun x => D (z x)) x := by
    refine (contMDiffAt_clm fun v => ?_).contDiffAt.differentiableAt (by simp)
    exact (contMDiffAt_mfderiv_family (v := (x, (⟨p, v⟩ : TangentBundle (𝓡∂ 2) S))) (hz p)).comp x
      (f := fun x => (x, (⟨p, v⟩ : TangentBundle (𝓡∂ 2) S)))
        (contMDiffAt_id.prodMk contMDiffAt_const)
  have h4 : fderiv ℝ (fun x => D (z x)) x c = D ζ := by
    refine ContinuousLinearMap.ext fun v => (fderiv_apply_apply h3 c v).trans ?_
    exact fderiv_mfderiv_comm (f := fun p x => z x p)
      ((hz p).comp (p, x) (f := fun q => (q.2, q.1)) (contMDiffAt_snd.prodMk contMDiffAt_fst)) v c
  have h5 : HasDerivAt (fun s : ℝ => (y (x + s • c), z (x + s • c) p, D (z (x + s • c))))
      (fderiv ℝ y x c, ζ p, D ζ) 0 := by
    have h6 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F}
        (hg : DifferentiableAt ℝ g x) :
        HasDerivAt (fun s : ℝ => g (x + s • c)) (fderiv ℝ g x c) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    exact (h6 hy).prodMk ((h6 (h2 p)).prodMk (h4 ▸ h6 h3))
  have h6 := (contMDiffAt_fderiv_family (hz p) c).mdifferentiableAt (by simp)
  have h7 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (z x) p := ((hz p).comp p
    (f := fun p => (x, p)) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  exact (hasDerivAt_familyTerm h hyρ (hzρ p) h7 h6 _ v).congr_deriv
    ((hG.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)).unique (hf p v))

end BareCurves
