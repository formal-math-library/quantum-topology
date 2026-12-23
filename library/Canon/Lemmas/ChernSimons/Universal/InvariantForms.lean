/-
Invariant forms on a manifold with a right action of a Lie group.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.LieGroupModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariant forms on a manifold with a right action

A Lie group `G` acts smoothly from the right on a manifold `M` without boundary.  An element `X`
of the Lie algebra gives at each point the velocity `X^♯` of its orbit, and forms invariant under
all right translations can be contracted with it.

## Main results

* `ChernSimons.Universal.pullback_interiorProduct`: `R_g^* ι_X η = ι_{Ad g X} η`.
* `ChernSimons.Universal.interiorProduct_pullback`: contraction commutes with equivariant maps.
* `ChernSimons.Universal.extDeriv_interiorProduct`: `d ι_X η = -ι_X dη` for invariant `η`.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction Gᵐᵒᵖ M] {k : ℕ}

/-- The velocity at `p` of the orbit of a Lie algebra element. -/
def orbitVector (p : M) : GroupLieAlgebra I G →L[ℝ] EM :=
  mfderiv I IM (fun a : G => op a • p) 1

variable (G) in
/-- A form is invariant when every right translation pulls it back to itself. -/
def IsInvariantForm (η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ g : G, pullback IM IM (fun p : M => op g • p) η = η

/-- The contraction of a form with the velocity of a Lie algebra element. -/
def interiorProduct (X : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ := fun p =>
  show EM [⋀^Fin k]→L[ℝ] ℝ from
    (show EM [⋀^Fin (k + 1)]→L[ℝ] ℝ from η p).curryLeft (orbitVector I IM p X)

variable {I IM}

/-- The value of a contraction. -/
theorem interiorProduct_apply (X : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) (p : M)
    (v : Fin k → TangentSpace IM p) :
    interiorProduct I IM X η p v = η p (Matrix.vecCons (orbitVector I IM p X) v) :=
  rfl

/-- The contraction is linear in the Lie algebra element. -/
theorem interiorProduct_add_left (X Y : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    interiorProduct I IM (X + Y) η = interiorProduct I IM X η + interiorProduct I IM Y η := by
  funext p
  simp only [interiorProduct, map_add]
  rfl

/-- The contraction is linear in the Lie algebra element. -/
theorem interiorProduct_smul_left (c : ℝ) (X : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    interiorProduct I IM (c • X) η = c • interiorProduct I IM X η := by
  funext p
  simp only [interiorProduct, map_smul]
  rfl

/-- The contraction is linear in the form. -/
theorem interiorProduct_sub (X : GroupLieAlgebra I G)
    (η η' : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    interiorProduct I IM X (η - η') = interiorProduct I IM X η - interiorProduct I IM X η' := by
  funext p
  ext v
  rfl

omit [MulAction Gᵐᵒᵖ M] in
/-- Values of a form at equal points agree. -/
theorem form_apply_eq (η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ) {p q : M} (h : p = q)
    (v : Fin k → EM) :
    (show EM [⋀^Fin k]→L[ℝ] ℝ from η p) v = (show EM [⋀^Fin k]→L[ℝ] ℝ from η q) v := by
  subst h
  rfl

variable [LieGroup I ∞ G]

/-- `Ad g⁻¹` undoes `Ad g`. -/
theorem adjoint_inv_adjoint_apply (g : G) (X : GroupLieAlgebra I G) :
    LieGroup.adjoint I G g⁻¹ (LieGroup.adjoint I G g X) = X := by
  have h : (fun h : G => (1 : G) * h * 1⁻¹) = id := funext fun h => by simp
  rw [← LieGroup.adjoint_mul_apply, inv_mul_cancel, LieGroup.adjoint, h, mfderiv_id]
  rfl

variable [IsManifold IM ∞ M]
  (hact : ContMDiff (IM.prod I) IM ∞ fun x : M × G => op x.2 • x.1)

include hact

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- Orbit maps are smooth. -/
theorem contMDiff_orbit (p : M) : ContMDiff I IM ∞ fun a : G => op a • p :=
  hact.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- Right translations are smooth. -/
theorem contMDiff_translate (g : G) : ContMDiff IM IM ∞ fun p : M => op g • p :=
  hact.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold IM ∞ M] in
/-- A right translation carries the velocity of `X` to that of `Ad g⁻¹ X`. -/
theorem mfderiv_translate_orbitVector (g : G) (p : M) (X : GroupLieAlgebra I G) :
    (mfderiv IM IM (fun q : M => op g • q) p (orbitVector I IM p X) : EM) =
      orbitVector I IM (op g • p) (LieGroup.adjoint I G g⁻¹ X) := by
  have hc : MDifferentiableAt I I (fun a : G => g⁻¹ * a * g⁻¹⁻¹) 1 :=
    (((contMDiff_const (c := g⁻¹)).mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := mfderiv_comp_apply_of_eq (g := fun q : M => op g • q)
    (f := fun a : G => op a • p) (y := p) 1
    ((contMDiff_translate hact g).mdifferentiableAt (by simp))
    ((contMDiff_orbit hact p).mdifferentiableAt (by simp)) (by simp) X
  have h2 := mfderiv_comp_apply_of_eq (g := fun a : G => op a • op g • p)
    (f := fun a : G => g⁻¹ * a * g⁻¹⁻¹) (y := 1) 1
    ((contMDiff_orbit hact (op g • p)).mdifferentiableAt (by simp)) hc (by simp) X
  have e : (fun q : M => op g • q) ∘ (fun a : G => op a • p) =
      (fun a : G => op a • op g • p) ∘ fun a : G => g⁻¹ * a * g⁻¹⁻¹ := by
    funext a
    simp [smul_smul, ← op_mul, mul_assoc]
  rw [e] at h1
  exact h1.symm.trans h2

omit [IsManifold IM ∞ M] in
/-- A translate of a contraction is a contraction of the translate. -/
theorem pullback_interiorProduct_of_eq
    {η η' : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ} (g : G)
    (hη : pullback IM IM (fun p : M => op g • p) η = η') (X : GroupLieAlgebra I G) :
    pullback IM IM (fun p : M => op g • p) (interiorProduct I IM X η) =
      interiorProduct I IM (LieGroup.adjoint I G g X) η' := by
  funext p
  ext v
  rw [pullback_apply, interiorProduct_apply, interiorProduct_apply, ← hη, pullback_apply]
  refine congrArg (η (op g • p)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · refine Eq.symm ((mfderiv_translate_orbitVector hact g p _).trans ?_)
    rw [adjoint_inv_adjoint_apply]
    rfl
  · rfl

omit [IsManifold IM ∞ M] in
/-- The translates of a contraction of an invariant form. -/
theorem pullback_interiorProduct
    {η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hη : IsInvariantForm G IM η)
    (g : G) (X : GroupLieAlgebra I G) :
    pullback IM IM (fun p : M => op g • p) (interiorProduct I IM X η) =
      interiorProduct I IM (LieGroup.adjoint I G g X) η :=
  pullback_interiorProduct_of_eq hact g (hη g) X

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- Forms pulled back along a map that is constant on orbits have no contraction with the
velocities of orbits. -/
theorem interiorProduct_pullback_of_forall_smul {EB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {π : M → B}
    (hπ : MDifferentiable IM IB π) (hπg : ∀ (g : G) (p : M), π (op g • p) = π p)
    (η : (b : B) → TangentSpace IB b [⋀^Fin (k + 1)]→L[ℝ] ℝ) (X : GroupLieAlgebra I G) :
    interiorProduct I IM X (pullback IM IB π η) = 0 := by
  funext p
  ext v
  rw [interiorProduct_apply, pullback_apply]
  refine (η (π p)).map_coord_zero (0 : Fin (k + 1)) ?_
  have h := mfderiv_comp_apply_of_eq (g := π) (f := fun a : G => op a • p) 1 (hπ p)
    ((contMDiff_orbit hact p).mdifferentiableAt (by simp)) (by simp) X
  rw [show π ∘ (fun a : G => op a • p) = fun _ : G => π p from funext fun a => hπg a p,
    mfderiv_const] at h
  exact h.symm

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- A form pulled back from the orbits' quotient is invariant. -/
theorem isInvariantForm_pullback_of_forall_smul {EB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {π : M → B}
    (hπ : MDifferentiable IM IB π) (hπg : ∀ (g : G) (p : M), π (op g • p) = π p)
    (η : (b : B) → TangentSpace IB b [⋀^Fin k]→L[ℝ] ℝ) :
    IsInvariantForm G IM (pullback IM IB π η) := fun g => by
  rw [← pullback_comp hπ ((contMDiff_translate hact g).mdifferentiable (by simp)),
    show π ∘ (fun p : M => op g • p) = π from funext fun p => hπg g p]

omit [LieGroup I ∞ G] in
/-- The exterior derivative of an invariant form is invariant. -/
theorem IsInvariantForm.extDeriv {η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ}
    (hinv : IsInvariantForm G IM η) (hη : IsSmoothForm IM η) :
    IsInvariantForm G IM (Manifold.extDeriv IM η) := fun g => by
  rw [← extDeriv_pullback hη (contMDiff_translate hact g), hinv g]

section Equivariant

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [MulAction Gᵐᵒᵖ N] {f : N → M} (hf : ContMDiff IN IM ∞ f)
  (hfg : ∀ (g : G) (x : N), f (op g • x) = op g • f x)
  (hactN : ContMDiff (IN.prod I) IN ∞ fun x : N × G => op x.2 • x.1)

include hf hfg hactN

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
omit hact in
/-- Contraction commutes with the pull-back along an equivariant map. -/
theorem interiorProduct_pullback (X : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    interiorProduct I IN X (pullback IN IM f η) =
      pullback IN IM f (interiorProduct I IM X η) := by
  funext x
  ext v
  rw [interiorProduct_apply, pullback_apply, pullback_apply, interiorProduct_apply]
  refine congrArg (η (f x)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := mfderiv_comp_apply_of_eq (g := f) (f := fun a : G => op a • x) 1
      ((hf x).mdifferentiableAt (by simp))
      ((contMDiff_orbit hactN x).mdifferentiableAt (by simp)) (by simp) X
    rw [show f ∘ (fun a : G => op a • x) = fun a : G => op a • f x from
      funext fun a => hfg a x] at h
    exact h.symm
  · rfl

omit [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- The pull-back of an invariant form along an equivariant map is invariant. -/
theorem IsInvariantForm.pullback {η : (p : M) → TangentSpace IM p [⋀^Fin k]→L[ℝ] ℝ}
    (hinv : IsInvariantForm G IM η) : IsInvariantForm G IN (Manifold.pullback IN IM f η) :=
  fun g => by
  rw [← pullback_comp (hf.mdifferentiable (by simp))
      ((contMDiff_translate hactN g).mdifferentiable (by simp)),
    show f ∘ (fun x : N => op g • x) = (fun p : M => op g • p) ∘ f from funext fun x => hfg g x,
    pullback_comp ((contMDiff_translate hact g).mdifferentiable (by simp))
      (hf.mdifferentiable (by simp)), hinv g]

end Equivariant

omit hact in
omit [TopologicalSpace M] [ChartedSpace HM M] [MulAction Gᵐᵒᵖ M] [IsManifold IM ∞ M] [Group G]
  [LieGroup I ∞ G] in
/-- Through a point of a manifold without boundary passes a smooth curve, defined for all times,
with a given velocity. -/
theorem exists_contMDiff_curve [IsManifold I ∞ G] [BoundarylessManifold I G] (a : G) (X : E) :
    ∃ γ : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = a ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = X := by
  set ψ := extChartAt I a with hψ
  have hint : ψ a ∈ interior ψ.target :=
    (ModelWithCorners.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (ψ a) hint
  set ε : ℝ := r / (‖X‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  set line : ℝ → E := fun u => ψ a + (ε * Real.sin (u / ε)) • X with hline
  have hsmall : ∀ u, line u ∈ ψ.target := fun u => interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, hline, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hε0]
    calc ε * |Real.sin (u / ε)| * ‖X‖ ≤ ε * 1 * ‖X‖ := by
          gcongr
          exact Real.abs_sin_le_one _
      _ < r := by
          rw [mul_one, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg X]))
  have hls : ContDiff ℝ ∞ line :=
    contDiff_const.add ((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_id.div_const ε))).smul contDiff_const)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u => ψ.symm (line u) :=
    (contMDiffOn_extChartAt_symm a).comp_contMDiff hls.contMDiff hsmall
  refine ⟨_, hγ, by simp [hline, hψ], ?_⟩
  have hd : HasFDerivAt line (ContinuousLinearMap.toSpanSingleton ℝ X) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => ε * Real.sin (u / ε)) 1 0 := by
      have := ((Real.hasDerivAt_sin _).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const ε)).const_mul ε
      simpa [Function.comp_def, hε0.ne'] using this
    have h2 := (h1.smul_const X).const_add (ψ a)
    rw [one_smul] at h2
    exact h2.hasFDerivAt
  have ha : (fun u => ψ.symm (line u)) 0 = a := by simp [hline, hψ]
  have hcomp := mfderiv_comp_apply_of_eq (g := ψ) (f := fun u => ψ.symm (line u)) (y := a) (0 : ℝ)
    (mdifferentiableAt_extChartAt (mem_chart_source H a))
    (hγ.mdifferentiableAt (by simp)) ha (1 : ℝ)
  rw [show (ψ ∘ fun u => ψ.symm (line u)) = line from funext fun u => ψ.right_inv (hsmall u),
    mfderiv_extChartAt_self, mfderiv_eq_fderiv, hd.fderiv] at hcomp
  exact hcomp.symm.trans (one_smul ℝ X)

section Cartan

variable [IM.Boundaryless] {η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
  (hη : IsSmoothForm IM η)

include hη

omit [LieGroup I ∞ G] in
/-- The contraction of a smooth form is smooth; where the translates along a curve with velocity
`X` have the derivative `δ`, one has `d ι_X η + ι_X dη = δ`. -/
theorem interiorProduct_cartan (X : GroupLieAlgebra I G) {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ0 : γ 0 = 1)
    (hγd : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = X) :
    IsSmoothForm IM (interiorProduct I IM X η) ∧
      ∀ (x : M) (v : Fin (k + 1) → TangentSpace IM x) (δ : ℝ),
        HasDerivAt (fun t => pullback IM IM (fun p : M => op (γ t) • p) η x v) δ 0 →
          extDeriv IM (interiorProduct I IM X η) x v =
            δ - interiorProduct I IM X (extDeriv IM η) x v := by
  set Ψ : M × ℝ → M := fun q => op (γ q.2) • q.1 with hΨ
  have hΨs : ContMDiff (IM.prod 𝓘(ℝ)) IM ∞ Ψ :=
    hact.comp (contMDiff_fst.prodMk (hγ.comp contMDiff_snd))
  -- the differential of `Ψ` at time zero
  have hd : ∀ (x : M) (u : EM) (s : ℝ),
      (mfderiv (IM.prod 𝓘(ℝ)) IM Ψ (x, (0 : ℝ)) ((u, s) : EM × ℝ) : EM) =
        u + s • orbitVector I IM x X := by
    intro x u s
    have h := mfderiv_prod_eq_add_apply (I := IM) (I' := 𝓘(ℝ)) (I'' := IM) (f := Ψ)
      (p := (x, (0 : ℝ))) (v := ((u, s) : EM × ℝ)) (hΨs.mdifferentiableAt (by simp))
    have h1 : (fun z : M => Ψ (z, (0 : ℝ))) = id := funext fun z => by simp [hΨ, hγ0]
    have h2 := mfderiv_comp_apply_of_eq (g := fun a : G => op a • x) (f := γ) (y := 1) (0 : ℝ)
      ((contMDiff_orbit hact x).mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) hγ0
      (1 : ℝ)
    have h3 : (mfderiv 𝓘(ℝ) IM (fun t : ℝ => Ψ (x, t)) 0 s : EM) = s • orbitVector I IM x X := by
      let L : ℝ →L[ℝ] EM := mfderiv 𝓘(ℝ) IM (fun t : ℝ => Ψ (x, t)) 0
      show L s = _
      rw [show L s = s • L 1 from by rw [← map_smul, smul_eq_mul, mul_one]]
      exact congrArg (s • ·) (h2.trans (congrArg (orbitVector I IM x) hγd))
    refine h.trans (congrArg₂ (· + ·) ?_ h3)
    show mfderiv IM IM (fun z : M => Ψ (z, (0 : ℝ))) x u = u
    rw [h1, mfderiv_id]
    rfl
  set σ := pullback (IM.prod 𝓘(ℝ)) IM Ψ η with hσ
  have hσs : IsSmoothForm (IM.prod 𝓘(ℝ)) σ := hη.pullback hΨs
  -- the slices are the translates
  have hslice : ∀ t, pullback IM (IM.prod 𝓘(ℝ)) (fun y : M => (y, t)) σ =
      pullback IM IM (fun p : M => op (γ t) • p) η := fun t => by
    rw [hσ, ← pullback_comp (hΨs.mdifferentiable (by simp))
      ((contMDiff_slice t).mdifferentiable (by simp))]
    rfl
  -- the time direction inserted at time zero
  have hcons : ∀ {q : ℕ} (α : (p : M) → TangentSpace IM p [⋀^Fin (q + 1)]→L[ℝ] ℝ) (x : M)
      (v : Fin q → EM),
      pullback (IM.prod 𝓘(ℝ)) IM Ψ α (x, (0 : ℝ))
          (Fin.cons ((0, 1) : EM × ℝ) fun i => ((v i, 0) : EM × ℝ)) =
        interiorProduct I IM X α x v := by
    intro q α x v
    rw [pullback_apply]
    refine (form_apply_eq α (show Ψ (x, (0 : ℝ)) = x by simp [hΨ, hγ0]) _).trans ?_
    refine congrArg (α x) (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hd x 0 1).trans (by rw [zero_add, one_smul]; rfl)
    · exact (hd x (v j) 0).trans (by rw [zero_smul, add_zero]; rfl)
  set Φ : ((EM × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] EM [⋀^Fin k]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ EM ℝ)).comp
      ((ContinuousLinearMap.apply ℝ _ ((0, 1) : EM × ℝ)).comp
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := EM × ℝ) (F := ℝ)
          (n := k)).toContinuousLinearMap)
  have hchart : ∀ (x₀ : M) {z : EM}, z ∈ (extChartAt IM x₀).target →
      formInChartB IM x₀ (interiorProduct I IM X η) z =
        Φ (formInChartB (IM.prod 𝓘(ℝ)) (x₀, 0) σ (z, 0)) := by
    intro x₀ z hz
    ext v
    refine (hcons η ((extChartAt IM x₀).symm z) fun i =>
      tangentCoordChange IM x₀ _ ((extChartAt IM x₀).symm z) (v i)).symm.trans ?_
    show _ = formInChartB (IM.prod 𝓘(ℝ)) (x₀, 0) σ (z, 0)
      (Fin.cons ((0, 1) : EM × ℝ) fun i => ((v i, 0) : EM × ℝ))
    rw [formInChartB_cylinder σ x₀ hz 0 0]
    refine congrArg (σ ((extChartAt IM x₀).symm z, 0)) (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact Prod.ext (map_zero (tangentCoordChange IM x₀ _ _)).symm rfl
    · simp only [Fin.cons_succ]
      rfl
  have hsm : ∀ x₀ : M, ContDiffOn ℝ ∞ (formInChartB (IM.prod 𝓘(ℝ)) (x₀, 0) σ)
      ((extChartAt IM x₀).target ×ˢ univ) := fun x₀ => by
    have h := hσs (x₀, (0 : ℝ))
    rwa [extChartAt_cylinder_target] at h
  refine ⟨fun x₀ => ?_, ?_⟩
  · exact (Φ.contDiff.comp_contDiffOn ((hsm x₀).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, mem_univ _⟩)).congr
        fun z hz => hchart x₀ hz
  intro x
  show ∀ (v : Fin (k + 1) → EM) (δ : ℝ), _
  intro v δ hδ
  set z₀ : EM := extChartAt IM x x with hz₀
  have hz : z₀ ∈ (extChartAt IM x).target := mem_extChartAt_target x
  have hUo := isOpen_extChartAt_target (I := IM) x
  set w : EM × ℝ → (EM × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ := formInChartB (IM.prod 𝓘(ℝ)) (x, 0) σ
  have hwd : DifferentiableAt ℝ w (z₀, 0) :=
    ((hsm x).differentiableOn (by simp)).differentiableAt
      ((hUo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  set v' : Fin (k + 1) → EM × ℝ := fun i => (v i, 0) with hv'
  -- the chart expression at fixed horizontal arguments is that of the translates
  have hconst : ∀ t : ℝ,
      w (z₀, t) v' = pullback IM IM (fun p : M => op (γ t) • p) η x v := fun t => by
    refine (formInChartB_cylinder σ x hz 0 t v').trans ?_
    have h0 : (extChartAt IM x).symm z₀ = x := (extChartAt IM x).left_inv (mem_extChartAt_source x)
    rw [h0]
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe (congrFun (hslice t) x)) v)
    refine Eq.trans ?_ (pullback_slice_apply σ t x v).symm
    refine congrArg (σ (x, t)) (funext fun i => ?_)
    exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source x)) rfl
  have htime : fderiv ℝ (w · v') (z₀, 0) (0, 1) = δ := by
    have h : HasDerivAt (fun t : ℝ => w (z₀, t) v') (fderiv ℝ (w · v') (z₀, 0) (0, 1)) 0 :=
      ((ContinuousAlternatingMap.apply ℝ (EM × ℝ) ℝ v').hasFDerivAt.comp _
        hwd.hasFDerivAt).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) z₀).prodMk (hasDerivAt_id (0 : ℝ)))
    exact h.unique (hδ.congr_of_eventuallyEq (Eventually.of_forall fun t => hconst t))
  have hF : formInChartB IM x (interiorProduct I IM X η) =ᶠ[𝓝 z₀] fun z => Φ (w (z, 0)) :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun z hz => hchart x hz
  have hFd : DifferentiableAt ℝ (fun z => Φ (w (z, 0))) z₀ :=
    Φ.differentiableAt.comp z₀ (hwd.comp z₀ (f := fun z : EM => (z, (0 : ℝ))) (by fun_prop))
  show extDerivWithin (formInChartB IM x (interiorProduct I IM X η)) (range IM) z₀ v = _
  rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, hF.extDeriv_eq,
    _root_.extDeriv_apply hFd]
  have hterm : ∀ i : Fin (k + 1),
      fderiv ℝ (fun z => Φ (w (z, 0)) (i.removeNth v)) z₀ (v i) =
        fderiv ℝ (w · (Fin.cons (0, 1) (i.removeNth v'))) (z₀, 0) (v' i) := fun i => by
    set A := ContinuousAlternatingMap.apply ℝ (EM × ℝ) ℝ
      (Fin.cons ((0, 1) : EM × ℝ) (i.removeNth v'))
    have h := HasFDerivAt.comp (f := fun z : EM => (id z, (0 : ℝ))) z₀
      (A.hasFDerivAt.comp (z₀, 0) hwd.hasFDerivAt)
      ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const (0 : ℝ) z₀))
    rw [show (fun z => Φ (w (z, 0)) (i.removeNth v)) = (A ∘ w) ∘ fun z : EM => (id z, (0 : ℝ))
      from rfl, h.fderiv, show (fun y => w y (Fin.cons (0, 1) (i.removeNth v'))) = A ∘ w from rfl,
      (A.hasFDerivAt.comp _ hwd.hasFDerivAt).fderiv]
    rfl
  simp only [hterm]
  have hsplit := extDeriv_apply_cons_time hwd v' (0, 1)
  rw [htime] at hsplit
  have hdσ : _root_.extDeriv w (z₀, 0) =
      formInChartB (IM.prod 𝓘(ℝ)) (x, 0) (extDeriv (IM.prod 𝓘(ℝ)) σ) (z₀, 0) := by
    have htar : ((z₀, 0) : EM × ℝ) ∈ (extChartAt (IM.prod 𝓘(ℝ)) (x, (0 : ℝ))).target := by
      rw [extChartAt_cylinder_target]
      exact ⟨hz, mem_univ _⟩
    rw [formInChart_extDeriv hσs (x, (0 : ℝ)) htar, ModelWithCorners.Boundaryless.range_eq_univ,
      extDerivWithin_univ]
  rw [hdσ, formInChartB_cylinder_self, hσ, extDeriv_pullback hη hΨs] at hsplit
  replace hsplit := (hcons (extDeriv IM η) x v).symm.trans hsplit
  linarith

/-- The contraction of a smooth form is smooth. -/
theorem isSmoothForm_interiorProduct (X : GroupLieAlgebra I G) :
    IsSmoothForm IM (interiorProduct I IM X η) := by
  have := LieGroup.boundarylessManifold I G
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_contMDiff_curve (I := I) (1 : G) X
  exact (interiorProduct_cartan hact hη X hγ hγ0 hγd).1

/-- **Cartan's formula for an invariant form**: `d ι_X η = -ι_X dη`. -/
theorem extDeriv_interiorProduct (hinv : IsInvariantForm G IM η) (X : GroupLieAlgebra I G) :
    extDeriv IM (interiorProduct I IM X η) = -interiorProduct I IM X (extDeriv IM η) := by
  have := LieGroup.boundarylessManifold I G
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_contMDiff_curve (I := I) (1 : G) X
  funext x
  ext v
  refine ((interiorProduct_cartan hact hη X hγ hγ0 hγd).2 x v 0 ?_).trans (zero_sub _)
  exact (hasDerivAt_const (0 : ℝ) (η x v)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrFun (congrArg DFunLike.coe (congrFun (hinv (γ t)) x)) v)

end Cartan

end ChernSimons.Universal
