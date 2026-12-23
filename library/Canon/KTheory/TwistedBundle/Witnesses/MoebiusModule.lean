import Canon.KTheory.CliffordTwisting.Sanity
import Canon.Lemmas.KTheory.CliffordModule

/-!
# A Clifford module over the Möbius line

The lines of the square roots of the points of the circle lie in the plane, which acts on
`ℂ^{1|1}` by two odd operators of square `-1`. So the trivial bundle with fibre `ℂ^{1|1}` is a
bundle of graded modules over the Clifford algebras of these lines.

## Main results

* `KTheory.MoebiusBundle.isOrthogonal_unitAtlas`: an atlas of orthonormal frames of the lines.
* `KTheory.MoebiusBundle.exists_module`: the bundle of graded modules.
-/

noncomputable section

open Bundle TensorProduct

namespace KTheory.MoebiusBundle

/-- The frame of unit length. -/
def unitFrame (b : Bool) (z : Circle) (hz : vec b z ≠ 0) : (Fin 1 → ℝ) ≃ₗ[ℝ] line z :=
  (LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) ‖vec b z‖⁻¹
    (inv_ne_zero (norm_ne_zero_iff.2 hz))).trans (frame b z hz)

theorem coe_unitFrame (b : Bool) (z : Circle) (hz : vec b z ≠ 0) (v : Fin 1 → ℝ) :
    (unitFrame b z hz v : ℂ) = (‖vec b z‖⁻¹ * v 0) • vec b z := rfl

theorem norm_unitFrame (b : Bool) (z : Circle) (hz : vec b z ≠ 0) (v : Fin 1 → ℝ) :
    ‖(unitFrame b z hz v : ℂ)‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [coe_unitFrame, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_right_comm,
    ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), one_pow, one_mul]
  simp

/-- The atlas of the frames of unit length of the Möbius bundle. -/
def unitAtlas : LinearAtlas fun z : Circle => line z where
  Chart := Bool
  dom := atlas.dom
  isOpen_dom := atlas.isOpen_dom
  exists_mem_dom := atlas.exists_mem_dom
  rank _ := 1
  frame := unitFrame
  continuous_transition c c' v := by
    have h : ∀ b (s : ↥(atlas.dom c ∩ atlas.dom c')), vec b s ≠ 0 → ‖vec b s‖ ≠ 0 := fun b s hs =>
      norm_ne_zero_iff.2 hs
    have hc := fun b => (continuous_vec b).comp
      (continuous_subtype_val (p := fun s => s ∈ atlas.dom c ∩ atlas.dom c'))
    refine continuous_pi fun _ => ?_
    exact (((hc c').norm.inv₀ fun s => h c' s s.2.2).inv₀ fun s => inv_ne_zero (h c' s s.2.2)).mul
      (Complex.continuous_re.comp ((((hc c).norm.inv₀ fun s => h c s s.2.1).mul
        (continuous_const (y := v 0))).smul (hc c) |>.div (hc c') fun s => s.2.2))

theorem isOrthogonal_unitAtlas : unitAtlas.IsOrthogonal := fun c c' z hz hz' v => by
  have h := norm_unitFrame c' z hz' ((unitFrame c' z hz').symm (unitFrame c z hz v))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm.trans (norm_unitFrame c z hz v)

/-- The form of minus the Möbius bundle. -/
theorem virtualForm_unitAtlas (z : Circle) (v : (Fin 0 → ℝ) × line z) :
    LinearAtlas.virtualForm (constAtlas Circle 0) unitAtlas z v = -‖(v.2 : ℂ)‖ ^ 2 := by
  obtain ⟨b, hb⟩ := unitAtlas.exists_mem_dom z
  obtain ⟨x, hx⟩ := (unitFrame b z hb).surjective v.2
  have h₁ := isOrthogonal_unitAtlas.fiberForm_frame hb x
  have h₂ : (constAtlas Circle 0).fiberForm z v.1 = 0 := by
    rw [Subsingleton.elim v.1 0, map_zero]
  have h₃ : unitAtlas.fiberForm z v.2 = ‖(v.2 : ℂ)‖ ^ 2 := by
    rw [← hx]
    exact h₁.trans ((LinearAtlas.sumSquares_apply x).trans (norm_unitFrame b z hb x).symm)
  change (constAtlas Circle 0).fiberForm z v.1 + -unitAtlas.fiberForm z v.2 = _
  rw [h₂, h₃, zero_add]

/-- The action of the plane on `ℂ^{1|1}` by two anticommuting operators of square `-1`. -/
def planeAct : ℂ →ₗ[ℝ] Module.End ℂ (Fin 2 → ℂ) :=
  Complex.reLm.smulRight (Matrix.mulVecLin !![0, Complex.I; Complex.I, 0]) +
    Complex.imLm.smulRight (Matrix.mulVecLin !![0, 1; -1, 0])

theorem planeAct_apply (w : ℂ) (u : Fin 2 → ℂ) :
    planeAct w u = ![(w.re * Complex.I + w.im) * u 1, (w.re * Complex.I - w.im) * u 0] := by
  ext i
  fin_cases i <;> simp [planeAct, dotProduct, Fin.sum_univ_two] <;> ring

/-- **A bundle of graded Clifford modules over the Möbius line**: the trivial bundle with fibre
`ℂ^{1|1}` is twisted by the algebras `τ_{-N}` for the lines `N` of the square roots of the points of
the circle, a square root `w` acting by `Re w` times the first operator of `planeAct` and `Im w`
times the second one. -/
theorem exists_module :
    ∃ (T : GradedTwistedBundle (.ofSpace Circle)
        (.clifford (isOrthogonal_constAtlas Circle 0) isOrthogonal_unitAtlas))
      (f : ∀ z : Circle, (Fin 2 → ℂ) ≃ₗ[ℂ] T.toTwistedBundle.bundle.E z),
      IsHomeomorph (fun p : Circle × (Fin 2 → ℂ) =>
        (⟨p.1, f p.1 p.2⟩ : TotalSpace ℂ T.toTwistedBundle.bundle.E)) ∧
      (∀ (z : Circle) u, T.grading.toFun z (f z u) = f z ![u 0, -u 1]) ∧
      ∀ (z : Circle) (w : line z) u, T.moduleStructure.smul z (CliffordAlgebra.ι
        ((LinearAtlas.virtualForm (constAtlas Circle 0) unitAtlas z).baseChange ℂ) (1 ⊗ₜ (0, w)))
          (f z u) = f z (planeAct w u) := by
  let ξ : ComplexVectorBundle Circle := ComplexVectorBundle.trivial 2
  have hi : Topology.IsInducing fun p : TotalSpace ℂ ξ.E => (p.proj, (p.snd : Fin 2 → ℂ)) :=
    (Trivial.isInducing_toProd Circle (Fin 2 → ℂ)).comp (Topology.IsInducing.induced
      fun p : TotalSpace ℂ ξ.E =>
        (⟨p.1, p.2⟩ : TotalSpace (Fin 2 → ℂ) (Trivial Circle (Fin 2 → ℂ))))
  let k : TotalSpace ℂ ξ.E ≃ₜ Circle × (Fin 2 → ℂ) := Equiv.toHomeomorphOfIsInducing
    ⟨fun p => (p.1, p.2), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩ hi
  let ε : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.mulVecLin !![1, 0; 0, -1]
  have hε : ∀ u, ε u = ![u 0, -u 1] := fun u => by
    ext i
    fin_cases i <;> simp [ε, dotProduct, Fin.sum_univ_two]
  have hact : Continuous fun p : ℂ × (Fin 2 → ℂ) => planeAct p.1 p.2 := by
    simp only [planeAct_apply]
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have h₁ : ∀ u, ε (ε u) = u := fun u => by
    rw [hε, hε]
    ext i
    fin_cases i <;> simp
  have h₃ : ∀ w u, ε (planeAct w u) = -planeAct w (ε u) := fun w u => by
    rw [hε, hε, planeAct_apply, planeAct_apply]
    ext i
    fin_cases i <;> simp
  have h₄ : ∀ (w : ℂ) u, planeAct w (planeAct w u) = ((-‖w‖ ^ 2 : ℝ) : ℂ) • u := fun w u => by
    rw [planeAct_apply, planeAct_apply, Complex.sq_norm, Complex.normSq_apply]
    ext i
    fin_cases i
    · simp
      linear_combination (w.re : ℂ) ^ 2 * u 0 * Complex.I_sq
    · simp
      linear_combination (w.re : ℂ) ^ 2 * u 1 * Complex.I_sq
  have hproj := continuous_fst.comp hi.continuous
  have hsnd := continuous_snd.comp hi.continuous
  have h₅ : ∀ {Y : Type} [TopologicalSpace Y] {g : Y → ℂ} {h : Y → TotalSpace ℂ ξ.E},
      Continuous g → Continuous h →
        Continuous fun y => (⟨(h y).proj, planeAct (g y) (h y).snd⟩ : TotalSpace ℂ ξ.E) :=
    fun hg hh => k.symm.continuous.comp ((hproj.comp hh).prodMk
      (hact.comp (hg.prodMk (hsnd.comp hh))))
  have hframe : ∀ (U : Set Circle) (j : Bool) (v : Fin 1 → ℝ),
      Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U ∩ atlas.dom j} =>
        (unitFrame j p.1.proj p.2.2 v : ℂ) := fun U j v => by
    have hv : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U ∩ atlas.dom j} =>
        vec j p.1.proj := (continuous_vec j).comp (hproj.comp continuous_subtype_val)
    have h₀ : ∀ p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U ∩ atlas.dom j}, ‖vec j p.1.proj‖ ≠ 0 :=
      fun p => norm_ne_zero_iff.2 p.2.2
    exact (((hv.norm.inv₀ h₀).mul (continuous_const (y := v 0))).smul hv).congr
      fun p => (coe_unitFrame j p.1.proj p.2.2 v).symm
  obtain ⟨T, f, hf, hT, hc⟩ := (AlgebraTwist.exists_iff_clifford_action (τ := .ofSpace Circle)
    (isOrthogonal_constAtlas Circle 0) isOrthogonal_unitAtlas ξ (fun _ => ε)
    fun z => planeAct.comp ((line z).subtype.comp (LinearMap.snd ℝ (Fin 0 → ℝ) (line z)))).2
    ⟨fun _ => h₁, hi.continuous_iff.2 (hproj.prodMk
        ((LinearMap.continuous_of_finiteDimensional ε).comp hsnd)),
      fun z v => h₃ v.2, fun z v u => (h₄ v.2 u).trans (by rw [← virtualForm_unitAtlas]; rfl),
      fun i j v => h₅ (hframe _ j v.2) continuous_subtype_val⟩
  exact ⟨T, f, hf.comp k.symm.isHomeomorph, fun z u => (hT z u).trans (congrArg (f z) (hε u)),
    fun z w u => hc z (0, w) u⟩

end KTheory.MoebiusBundle

end
