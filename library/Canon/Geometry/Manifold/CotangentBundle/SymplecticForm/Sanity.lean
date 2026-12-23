/-
Tests and examples for the canonical symplectic form of a cotangent bundle and the Hamiltonian flows
on it.
-/
import Canon.Geometry.Manifold.AlmostComplex.Conical
import Canon.Geometry.Manifold.CotangentBundle.SymplecticForm
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Widening.FurtherChecks
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction
import Canon.Lemmas.ComplementaryLemmas.Cotangent.FlowPreserves
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Line
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

noncomputable section

namespace CotangentSymplecticFormSanity

open Manifold Set ComplementaryLemmas ComplementaryLemmas.CotangentLine
open MicrolocalSheaf (ofPair toPair)
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- At a covector the form is the canonical symplectic form `α b - β a` of the space of pairs of a
tangent vector and a covector of `M`. -/
theorem cotangentSymplecticForm_eq (p : CotangentBundle I M) (u v : E × (E →L[ℝ] ℝ)) :
    (cotangentSymplecticForm I M).toFun p ![u, v] = CotangentSpace.symplecticForm u v :=
  cotangentSymplecticForm_apply p u v

/-- The fibres are isotropic. -/
theorem cotangentSymplecticForm_fibre (p : CotangentBundle I M) (α β : E →L[ℝ] ℝ) :
    (cotangentSymplecticForm I M).toFun p
      ![((0, α) : E × (E →L[ℝ] ℝ)), ((0, β) : E × (E →L[ℝ] ℝ))] = 0 := by
  rw [cotangentSymplecticForm_apply, map_zero, map_zero, sub_zero]

/-- **The graph of a one-form** `α` on `M` pulls the symplectic form back to `dα`. So the graph is
Lagrangian exactly when `α` is closed. -/
theorem pullback_graph {α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun x => (⟨x, α x⟩ : CotangentBundle I M)) :
    pullback I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun x => (⟨x, α x⟩ : CotangentBundle I M))
        (cotangentSymplecticForm I M).toFun =
      Manifold.extDeriv I fun x =>
        ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (α x) := by
  refine (extDeriv_pullback (isSmoothForm_cotangentOneForm I) hα).symm.trans (congrArg _ ?_)
  funext x
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  exact canonicalForm_mfderiv_section I (hα.mdifferentiableAt (by simp)) v

/-- **Conservation of energy**: a function is constant along its own flow. -/
theorem hamiltonianFlow_energy {F : CotangentBundle I M → ℝ}
    (hF : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F) {t : ℝ} {p q : CotangentBundle I M}
    (h : (p, q) ∈ hamiltonianFlow I F t) : F q = F p :=
  eq_of_mem_hamiltonianFlow hF h

/-- The flow of a function `f` of the base point adds `-t df` to every covector. -/
theorem hamiltonianFlow_base {f : M → ℝ} {x : M} {D : E →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x D) (ξ : E →L[ℝ] ℝ) (t : ℝ) :
    ((⟨x, ξ⟩ : CotangentBundle I M), (⟨x, ξ - t • D⟩ : CotangentBundle I M)) ∈
      hamiltonianFlow I (fun q => f q.proj) t :=
  mem_hamiltonianFlow_comp_proj hf ξ t

/-- The flow for the time `-t` is the inverse of the flow for the time `t`. -/
theorem hamiltonianFlow_neg {F : CotangentBundle I M → ℝ} {t : ℝ} {p q : CotangentBundle I M}
    (h : (p, q) ∈ hamiltonianFlow I F t) : (q, p) ∈ hamiltonianFlow I F (-t) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  refine ⟨fun s => c (s + t), (IsMIntegralCurveOn.comp_add hc t).mono fun s hs => ?_, ?_, ?_⟩
  · have h1 : s + t ∈ (fun s => s + t) '' uIcc 0 (-t) := mem_image_of_mem _ hs
    rwa [image_add_const_uIcc, zero_add, neg_add_cancel, uIcc_comm] at h1
  · exact congrArg c (zero_add t)
  · exact congrArg c (neg_add_cancel t)

/-- **Hamiltonian flows preserve the symplectic form**: for a smooth family of solutions of
Hamilton's equations, the pull-back of the form to the parameters does not depend on the time. -/
theorem hamiltonianFlow_preserves [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : CotangentBundle I M → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ F) {Φ : ℝ × V → CotangentBundle I M}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Φ)
    (h : ∀ y, IsMIntegralCurve (fun s => Φ (s, y))
      ((cotangentSymplecticForm I M).hamiltonianVectorField fun q => -F q)) (t : ℝ) (y a b : V) :
    (cotangentSymplecticForm I M).toFun (Φ (t, y))
        ![mfderiv 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (t, y) ((0, a) : ℝ × V),
          mfderiv 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (t, y) ((0, b) : ℝ × V)] =
      (cotangentSymplecticForm I M).toFun (Φ (0, y))
        ![mfderiv 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (0, y) ((0, a) : ℝ × V),
          mfderiv 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (0, y) ((0, b) : ℝ × V)] := by
  refine hamiltonian_family_preserves (cotangentSymplecticForm I M) (ψ := fun q => -F q)
    (contDiff_neg.contMDiff.comp hF) hΦ (fun s _ y w => ?_) y a b
  have hι : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × V) (fun s => (s, y)) s (.inl ℝ ℝ V) :=
    (hasFDerivAt_prodMk_left s y).hasMFDerivAt
  have h1 := (((hΦ (s, y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hι).mfderiv.symm.trans
    (h y s).mfderiv
  have h2 : mfderiv 𝓘(ℝ, ℝ × V) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (s, y) ((1, 0) : ℝ × V) =
      (cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) (Φ (s, y)) :=
    (DFunLike.congr_fun h1 (1 : ℝ)).trans (one_smul ℝ _)
  rw [h2]
  exact SymplecticForm.toFun_hamiltonianVectorField _ _ _ w

end General

section Examples

/-- The flow of `ξ ↦ ξ v` moves the base points along `v`. -/
theorem hamiltonianFlow_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    {t : ℝ} {p q : CotangentBundle 𝓘(ℝ, E) E} :
    (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E) (fun r => (toPair r).2 v) t ↔
      toPair q = ((toPair p).1 + t • v, (toPair p).2) :=
  mem_hamiltonianFlow_momentum_iff (f := fun ξ => ξ v) (v := fun _ => v) fun z w =>
    DFunLike.congr_fun (mfderiv_cotangentModel (F := fun r => r.2 v) (p := ofPair z)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))).hasFDerivAt) w

/-- The derivative of a function of the base point and the coefficient of the covectors `u dx`. -/
theorem mfderiv_line {F : ℝ × ℝ → ℝ} {z : ℝ × (ℝ →L[ℝ] ℝ)} {a b : ℝ}
    (h : HasFDerivAt F
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (z.1, z.2 1))
    (w : ℝ × (ℝ →L[ℝ] ℝ)) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
      (fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => F (p.proj, coeff p)) (ofPair z) w =
        w.2 b - (-a • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) w.1 := by
  have h0 : HasFDerivAt (fun z : ℝ × (ℝ →L[ℝ] ℝ) => (z.1, z.2 1)) _ z :=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).hasFDerivAt
  refine (DFunLike.congr_fun (mfderiv_cotangentModel
    (F := fun p => F (p.proj, coeff p)) (p := ofPair z) (h.comp z h0)) w).trans ?_
  have h2 : w.2 b = b * w.2 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h2]
  change a * w.1 + b * w.2 1 = b * w.2 1 - -a * w.1
  ring

/-- The flow of the harmonic oscillator `(x² + u²)/2` on the covectors `u dx` of the line rotates
the plane. -/
theorem hamiltonianFlow_oscillator (x u t : ℝ) :
    (covector x u, covector (x * Real.cos t + u * Real.sin t) (u * Real.cos t - x * Real.sin t)) ∈
      hamiltonianFlow 𝓘(ℝ, ℝ) (fun p => (p.proj ^ 2 + coeff p ^ 2) / 2) t := by
  have h := mem_hamiltonianFlow_of_hasDerivWithinAt
    (F := fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => (p.proj ^ 2 + coeff p ^ 2) / 2) (t := t)
    (z := fun s => (x * Real.cos s + u * Real.sin s,
      (u * Real.cos s - x * Real.sin s) • ContinuousLinearMap.id ℝ ℝ))
    (z' := fun s => (u * Real.cos s - x * Real.sin s,
      -(x * Real.cos s + u * Real.sin s) • ContinuousLinearMap.id ℝ ℝ))
    (fun s _ => ?_) fun s _ w => ?_
  · simpa [covector] using h
  · have h1 := ((Real.hasDerivAt_cos s).const_mul x).add ((Real.hasDerivAt_sin s).const_mul u)
    have h2 := (((Real.hasDerivAt_cos s).const_mul u).sub
      ((Real.hasDerivAt_sin s).const_mul x)).smul_const (ContinuousLinearMap.id ℝ ℝ)
    refine ((h1.prodMk h2).congr_deriv (Prod.ext ?_ ?_)).hasDerivWithinAt
    · dsimp only
      ring
    · dsimp only
      congr 1
      ring
  · have h1 : ∀ y : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => (y.1 ^ 2 + y.2 ^ 2) / 2)
        (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := fun y => by
      have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).add ((hasFDerivAt_snd (p := y)).pow 2)
      refine (h2.mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
      ext <;> simp
    refine mfderiv_line (F := fun y => (y.1 ^ 2 + y.2 ^ 2) / 2)
      (z := (x * Real.cos s + u * Real.sin s,
        (u * Real.cos s - x * Real.sin s) • ContinuousLinearMap.id ℝ ℝ)) ?_ w
    simpa using h1 (x * Real.cos s + u * Real.sin s, u * Real.cos s - x * Real.sin s)

/-- **Flows need not be complete**: for `x² u` on the covectors `u dx` of the line the solution
`x = 1 / (1 - t)` that starts at `x = 1` ends before the time `1`. -/
theorem hamiltonianFlow_incomplete (u : ℝ) (q : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (covector 1 u, q) ∉ hamiltonianFlow 𝓘(ℝ, ℝ) (fun p => p.proj ^ 2 * coeff p) 1 := by
  intro h
  obtain ⟨z, hp, -, hz⟩ := exists_of_mem_hamiltonianFlow h
  have h0 : (z 0).1 = 1 := congrArg Bundle.TotalSpace.proj hp
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (z s).1) ((z s).1 ^ 2) (Icc 0 1) s := by
    intro s hs
    have h2 : ∀ y : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2 * y.2)
        ((2 * y.1 * y.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          y.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := fun y => by
      refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).mul hasFDerivAt_snd).congr_fderiv ?_
      ext <;> simp
      ring
    have h3 := (ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
      (hz s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
    rw [uIcc_of_le zero_le_one] at h3
    exact h3.congr_deriv (congrArg Prod.fst (hamiltonianVectorField_cotangent
      (F := fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => p.proj ^ 2 * coeff p)
      (v := ((z s).1 ^ 2, -(2 * (z s).1 * (z s).2 1) • ContinuousLinearMap.id ℝ ℝ))
      (mfderiv_line (h2 _))))
  have h2 : MonotoneOn (fun s => (z s).1) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs => (h1 s hs).continuousWithinAt)
      (fun s hs => (h1 s (interior_subset hs)).mono interior_subset) fun s _ => sq_nonneg _
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ (z s).1 := fun s hs =>
    h0.ge.trans (h2 (left_mem_Icc.2 zero_le_one) hs hs.1)
  have h4 := eq_of_hasDerivWithinAt_zero (f := fun s => ((z s).1)⁻¹ + s) (t := 1) (fun s hs => ?_)
    (s := 1) right_mem_uIcc
  · have h5 := h3 1 (right_mem_Icc.2 zero_le_one)
    have h6 : ((z 1).1)⁻¹ + 1 = ((z 0).1)⁻¹ + 0 := h4
    rw [h0, inv_one] at h6
    have h7 : 0 < ((z 1).1)⁻¹ := inv_pos.2 (by linarith)
    linarith
  · rw [uIcc_of_le zero_le_one] at hs ⊢
    have h5 : (z s).1 ≠ 0 := by linarith [h3 s hs]
    refine (((h1 s hs).inv h5).add (hasDerivWithinAt_id s _)).congr_deriv ?_
    field_simp
    ring

end Examples

end CotangentSymplecticFormSanity

end
