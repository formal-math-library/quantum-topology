/-
Hamiltonian flows preserve the symplectic form.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Hamiltonian flows preserve the symplectic form

Let `Φ (s, y)` be a smooth family of solutions of Hamilton's equations, with the time `s` and a
parameter `y`.  The pull-back of the closed form `ω` along `Φ` is closed, and its contraction with
the direction of time is the differential of the Hamiltonian along `Φ`.  So the pull-back of `ω` to
the parameters does not depend on the time.

## Main results

* `ComplementaryLemmas.hamiltonian_family_preserves_of_isOpen`: for solutions that are defined for some
  times and parameters only, and a Hamiltonian that may depend on the time.
* `ComplementaryLemmas.hamiltonian_family_preserves`: for solutions that are defined everywhere.
-/

open Filter Manifold Set
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A symplectic form is a smooth and closed differential form.  (The same lemma stands above the
moduli spaces in `FurtherTheory.Faithful.isSmoothForm_and_extDeriv_eq_zero`.) -/
theorem isSmoothForm_and_extDeriv_eq_zero (σ : SymplecticForm I M) :
    IsSmoothForm I σ.toFun ∧ Manifold.extDeriv I σ.toFun = 0 := by
  have h (x : M) : formInChartB I x σ.toFun =ᶠ[𝓝[range I] (extChartAt I x x)]
      localTwoForm I M σ.toFun x := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have hz' := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hz'
    have hd := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hz'
    rw [(extChartAt I x).right_inv hz] at hd
    exact congrArg (σ.toFun ((extChartAt I x).symm z)).compContinuousLinearMap hd.symm
  exact ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (σ.contDiffWithinAt x)
      |>.congr_of_eventuallyEq (h x) ((h x).self_of_nhdsWithin (mem_range_self _)),
    funext fun x => ((h x).extDerivWithin_eq_of_mem (mem_range_self _)).trans (σ.closed x)⟩

/-- The exterior derivative of a two-form on a normed space, on three vectors.  (With the second
term turned round this is `FurtherTheory.Faithful.extDeriv_twoForm_apply`.) -/
theorem extDeriv_twoForm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : W → W [⋀^Fin 2]→L[ℝ] ℝ} {x : W} (h : DifferentiableAt ℝ α x) (u v w : W) :
    _root_.extDeriv α x ![u, v, w] = fderiv ℝ (fun z => α z ![v, w]) x u -
      fderiv ℝ (fun z => α z ![u, w]) x v + fderiv ℝ (fun z => α z ![u, v]) x w := by
  have h0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  rw [_root_.extDeriv_apply h, Fin.sum_univ_three, h0, h1, h2]
  simp [sub_eq_add_neg]

/-- Two functions of the time and a parameter that agree at one time have the same derivatives
there in the directions of the parameter. -/
theorem fderiv_eq_of_eventuallyEq_slice {f g : ℝ × V → ℝ} {s : ℝ} {y : V}
    (hf : DifferentiableAt ℝ f (s, y)) (hg : DifferentiableAt ℝ g (s, y))
    (h : ∀ᶠ z in 𝓝 y, f (s, z) = g (s, z)) (a : V) :
    fderiv ℝ f (s, y) (0, a) = fderiv ℝ g (s, y) (0, a) := by
  have hι : HasFDerivAt (fun z : V => (s, z)) (ContinuousLinearMap.inr ℝ ℝ V) y :=
    hasFDerivAt_prodMk_right s y
  have h1 := (hf.hasFDerivAt.comp y hι).congr_of_eventuallyEq
    (f₁ := fun z => g (s, z)) (h.mono fun z hz => hz.symm)
  have h2 := hg.hasFDerivAt.comp y hι
  simpa using congrArg (fun L : V →L[ℝ] ℝ => L a) (h1.unique h2)

/-- **A Hamiltonian flow preserves the symplectic form**, where it is defined.  Let `Φ (s, z)` be a
family of solutions of Hamilton's equations for the functions `ψ s`, with the time `s` and the
parameter `z`, that is defined and smooth on an open set of times and parameters.  If this set
contains the parameter `y` for all times between `0` and `t`, then the pull-backs of the form to
the parameters at the times `t` and `0` agree at `y`. -/
theorem hamiltonian_family_preserves_of_isOpen (σ : SymplecticForm I M) {ψ : ℝ → M → ℝ} {t : ℝ}
    (hψ : ∀ s ∈ uIcc 0 t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ s)) {U : Set (ℝ × V)} (hU : IsOpen U)
    {Φ : ℝ × V → M} (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ Φ U) {y : V}
    (hy : ∀ s ∈ uIcc 0 t, (s, y) ∈ U)
    (hflow : ∀ s ∈ uIcc 0 t, ∀ z, (s, z) ∈ U → ∀ w : TangentSpace I (Φ (s, z)),
      σ.toFun (Φ (s, z)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (s, z) ((1, 0) : ℝ × V), w] =
        mfderiv I 𝓘(ℝ, ℝ) (ψ s) (Φ (s, z)) w) (a b : V) :
    σ.toFun (Φ (t, y)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (t, y) ((0, a) : ℝ × V),
        mfderiv 𝓘(ℝ, ℝ × V) I Φ (t, y) ((0, b) : ℝ × V)] =
      σ.toFun (Φ (0, y)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (0, y) ((0, a) : ℝ × V),
        mfderiv 𝓘(ℝ, ℝ × V) I Φ (0, y) ((0, b) : ℝ × V)] := by
  obtain ⟨hσ, hσ0⟩ := isSmoothForm_and_extDeriv_eq_zero σ
  let α : ℝ × V → (ℝ × V) [⋀^Fin 2]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℝ × V) I Φ σ.toFun
  have hα (x u v : ℝ × V) : α x ![u, v] = σ.toFun (Φ x)
      ![mfderiv 𝓘(ℝ, ℝ × V) I Φ x u, mfderiv 𝓘(ℝ, ℝ × V) I Φ x v] := by
    refine (pullback_apply Φ σ.toFun x ![u, v]).trans
      (congrArg (σ.toFun (Φ x)) (funext fun j => ?_))
    fin_cases j <;> rfl
  have key (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun r => α (r, y) ![(0, a), (0, b)]) 0 s := by
    have hnear : ∀ᶠ x in 𝓝 (s, y), ContMDiffAt 𝓘(ℝ, ℝ × V) I ∞ Φ x :=
      (hU.eventually_mem (hy s hs)).mono fun x hx => hΦ.contMDiffAt (hU.mem_nhds hx)
    have hd : DifferentiableAt ℝ α (s, y) := by
      have h := contDiffWithinAt_formInChart_pullback hnear (hσ.contDiffWithinAt (Φ (s, y)))
      rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id] at h
      have h' : ContDiffAt ℝ ∞ α (s, y) := h.contDiffAt univ_mem
      exact h'.differentiableAt (by simp)
    have hclosed : _root_.extDeriv α (s, y) = 0 := by
      refine (congrFun (extDeriv_self α) (s, y)).symm.trans ?_
      refine (extDeriv_pullback_apply hnear (hσ.differentiableWithinAt (Φ (s, y)))).trans ?_
      rw [hσ0, pullback_zero]
      rfl
    -- the Hamiltonian along the solutions
    have hh (x : ℝ × V) (hx : x ∈ U) : ContDiffAt ℝ ∞ (fun x => ψ s (Φ x)) x :=
      ((hψ s hs).contMDiffAt.comp x (hΦ.contMDiffAt (hU.mem_nhds hx))).contDiffAt
    have hslice (v : V) : ∀ᶠ z in 𝓝 y, α (s, z) ![(1, 0), (0, v)] =
        fderiv ℝ (fun x => ψ s (Φ x)) (s, z) (0, v) := by
      have : ∀ᶠ z in 𝓝 y, (s, z) ∈ U :=
        (Continuous.prodMk_right s).continuousAt.eventually (hU.eventually_mem (hy s hs))
      filter_upwards [this] with z hz
      rw [hα, hflow s hs z hz, ← mfderiv_eq_fderiv]
      have h := mfderiv_comp (s, z) ((hψ s hs).mdifferentiable (by simp) (Φ (s, z)))
        ((hΦ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      exact (congrArg (fun L : ℝ × V →L[ℝ] ℝ => L (0, v)) h).symm
    have h2 : DifferentiableAt ℝ (fderiv ℝ fun x => ψ s (Φ x)) (s, y) :=
      ((hh _ (hy s hs)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hcross (u v : V) : fderiv ℝ (fun x => α x ![(1, 0), (0, v)]) (s, y) (0, u) =
        fderiv ℝ (fderiv ℝ fun x => ψ s (Φ x)) (s, y) (0, u) (0, v) := by
      rw [fderiv_eq_of_eventuallyEq_slice (hd.continuousAlternatingMap_apply_const _)
        (h2.clm_apply (differentiableAt_const _)) (hslice v)]
      rw [fderiv_clm_apply h2 (differentiableAt_const _)]
      simp
    have hsymm := (hh _ (hy s hs)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (0, a) (0, b)
    have h3 := extDeriv_twoForm_apply hd (1, 0) (0, a) (0, b)
    rw [hclosed, hcross, hcross, hsymm] at h3
    have h4 : fderiv ℝ (fun x => α x ![(0, a), (0, b)]) (s, y) (1, 0) = 0 := by
      simpa using h3.symm
    have h5 : HasFDerivAt (fun r : ℝ => (r, y)) (ContinuousLinearMap.inl ℝ ℝ V) s :=
      hasFDerivAt_prodMk_left s y
    exact ((hd.continuousAlternatingMap_apply_const ![(0, a), (0, b)]).hasFDerivAt.comp s
      h5).hasDerivAt.congr_deriv (by simpa using h4)
  have hconst := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs => (key s hs).hasDerivWithinAt) (fun _ _ => norm_zero.le) left_mem_uIcc
    right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hα, hα] at hconst
  exact hconst

/-- **A Hamiltonian flow preserves the symplectic form.**  If `Φ (s, y)` is a smooth family of
solutions of Hamilton's equations for the function `ψ`, with the time `s` and a parameter `y`, then
the pull-back of the form to the parameters is the same at all times. -/
theorem hamiltonian_family_preserves (σ : SymplecticForm I M) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {Φ : ℝ × V → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × V) I ∞ Φ) {t : ℝ}
    (hflow : ∀ s ∈ uIcc 0 t, ∀ (y : V) (w : TangentSpace I (Φ (s, y))),
      σ.toFun (Φ (s, y)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (s, y) ((1, 0) : ℝ × V), w] =
        mfderiv I 𝓘(ℝ, ℝ) ψ (Φ (s, y)) w) (y a b : V) :
    σ.toFun (Φ (t, y)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (t, y) ((0, a) : ℝ × V),
        mfderiv 𝓘(ℝ, ℝ × V) I Φ (t, y) ((0, b) : ℝ × V)] =
      σ.toFun (Φ (0, y)) ![mfderiv 𝓘(ℝ, ℝ × V) I Φ (0, y) ((0, a) : ℝ × V),
        mfderiv 𝓘(ℝ, ℝ × V) I Φ (0, y) ((0, b) : ℝ × V)] :=
  hamiltonian_family_preserves_of_isOpen σ (fun _ _ => hψ) isOpen_univ hΦ.contMDiffOn
    (fun _ _ => mem_univ _) (fun s hs z _ => hflow s hs z) a b

end ComplementaryLemmas
