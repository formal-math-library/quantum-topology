import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.NormNum

open Bundle InstantonFloer.Cobordism
open scoped Manifold ContDiff

namespace InstantonFloerCobordismModuliSanity

/-- `-1` has no gauge representative when the gauge classes are `x ↦ x²`: no marked choice.
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
theorem isEmpty_markedChoice :
    IsEmpty
      (MarkedChoice (fun _ : Unit => True) (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) (-1) 1) :=
  ⟨fun c => by
    have h := c.q₁_conn₁
    have := sq_nonneg c.conn₁
    linarith⟩

/-- With collar restrictions `fst`, `snd` on `ℝ × ℝ`: `(1, 2)` interpolates from `1` to `2`, and
`(1, 7)` does not (it fails at the outgoing end).
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
theorem isInterpolating_fst_snd :
    IsInterpolating Prod.fst Prod.snd id id (1 : ℝ) (2 : ℝ) ((1 : ℝ), (2 : ℝ)) ∧
      ¬ IsInterpolating Prod.fst Prod.snd id id (1 : ℝ) (2 : ℝ) ((1 : ℝ), (7 : ℝ)) :=
  ⟨⟨rfl, rfl⟩, fun h => by norm_num [IsInterpolating] at h⟩

/-- With Sobolev space `0`, `6 ∉ C_k(5)`.
Catalogue: qt-con-affine-space-of-connections-ck-p-a0-on-a-cobordism. -/
theorem six_notMem_connectionSpace : (6 : ℝ) ∉ connectionSpace (5 : ℝ) (⊥ : Submodule ℝ ℝ) := by
  simp only [connectionSpace, InstantonFloer.connectionSpace, Set.mem_ofPred_eq, vsub_eq_sub,
    Submodule.mem_bot]
  norm_num

/-- `A₀ + ω ∈ C_k(A₀)` for every `ω` in the Sobolev space.
Catalogue: qt-con-affine-space-of-connections-ck-p-a0-on-a-cobordism. -/
theorem vadd_mem_connectionSpace {Ω 𝒜 : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜]
    (A₀ : 𝒜) (L : Submodule ℝ Ω) (a : Ω) (h : a ∈ L) : a +ᵥ A₀ ∈ connectionSpace A₀ L := by
  simpa only [connectionSpace, InstantonFloer.connectionSpace, Set.mem_ofPred_eq, vadd_vsub]
    using h

/-- The class of `x` in `C_k(0) / 𝒢₁` for `𝒜 = ℝ`, `W = ⊤` and `𝒢₁ ≤ ℝˣ`. -/
def pt (G : Subgroup ℝˣ) (x : ℝ) : ConfigurationSpace G (0 : ℝ) (⊤ : Submodule ℝ ℝ) :=
  Quotient.mk _ ⟨x, trivial⟩

/-- With determinant-1 gauge group trivial inside `ℝˣ`, `[1] ≠ [2]` in `B_z`, although `1`, `2`
are in one orbit of the full gauge group `ℝˣ`.
Catalogue: qt-con-quotient-configuration-space-bz-w-s-p-1-0-for-a-cobordism. -/
theorem pt_bot_one_ne_two : pt ⊥ 1 ≠ pt ⊥ 2 := by
  intro h
  obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact h)
  rw [Subgroup.mem_bot] at hg
  subst hg
  norm_num [Subgroup.smul_def] at hgx

/-- With the whole of `ℝˣ` as determinant-1 gauge group, `[1] = [2]` in `B_z`.
Catalogue: qt-con-quotient-configuration-space-bz-w-s-p-1-0-for-a-cobordism. -/
theorem pt_top_one_eq_two : pt ⊤ 1 = pt ⊤ 2 :=
  Quotient.sound (MulAction.mem_orbit_iff.2
    ⟨⟨Units.mk0 (1 / 2) (by norm_num), Subgroup.mem_top _⟩, by
      norm_num [Subgroup.smul_def, Units.smul_def]⟩)

/-- With Sobolev space `0`, `B_z` is a single point.
Catalogue: qt-con-quotient-configuration-space-bz-w-s-p-1-0-for-a-cobordism. -/
theorem subsingleton_configurationSpace_bot :
    Subsingleton (ConfigurationSpace (⊥ : Subgroup ℝˣ) (5 : ℝ) (⊥ : Submodule ℝ ℝ)) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun A B => congrArg (Quotient.mk _) ?_⟩
  have hA := A.2
  have hB := B.2
  simp only [InstantonFloer.connectionSpace, Set.mem_ofPred_eq, Submodule.mem_bot, vsub_eq_sub,
    sub_eq_zero] at hA hB
  exact Subtype.ext (hA.trans hB.symm)

/-- The cutoffs exist: `φ(t) = σ(2t - 1)` for Mathlib's smooth transition `σ`, and the bump
`ψ(t) = σ(4t - 1) σ(3 - 4t)`, supported in `[1/4, 3/4]` and equal to `1` at `t = 1/2`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem nonempty_endCutoffs : Nonempty EndCutoffs :=
  ⟨{ φ := fun t => Real.smoothTransition (2 * t - 1)
     ψ := fun t => Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)
     contDiff_φ := Real.smoothTransition.contDiff.comp
       ((contDiff_const.mul contDiff_id).sub contDiff_const)
     contDiff_ψ := (Real.smoothTransition.contDiff.comp
       ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
       (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
     φ_eq_one := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
     φ_eq_zero := ⟨1 / 2, by norm_num, fun t ht =>
       Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])⟩
     support_ψ := fun t ht => by
       rw [Function.mem_support, mul_ne_zero_iff] at ht
       have h1 : ¬ 4 * t - 1 ≤ 0 := fun h => ht.1 (Real.smoothTransition.zero_of_nonpos h)
       have h2 : ¬ 3 - 4 * t ≤ 0 := fun h => ht.2 (Real.smoothTransition.zero_of_nonpos h)
       constructor <;> linarith [not_le.1 h1, not_le.1 h2]
     ψ_ne_zero := fun h => by
       have := congrFun h (1 / 2)
       rw [Real.smoothTransition.one_of_one_le (by norm_num),
         Real.smoothTransition.one_of_one_le (by norm_num)] at this
       norm_num at this }⟩

/-- The secondary cutoff `ψ` is never identically zero, so the secondary perturbation `π'` always
enters equation (17).
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem not_exists_endCutoffs_ψ_eq_zero : ¬ ∃ c : EndCutoffs, c.ψ = 0 :=
  fun ⟨c, h⟩ => c.ψ_ne_zero h

private theorem ψ_eq_zero (c : EndCutoffs) {t : ℝ} (ht : 1 < t) : c.ψ t = 0 :=
  Function.notMem_support.1 fun h => absurd (c.support_ψ h).2 (not_le.2 ht)

/-- Far out on an outgoing end (`t > 1`) the perturbing term is the primary `V̂_π(A)`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem endTerm_outgoing {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs)
    (V V' : ℝ → U) {t : ℝ} (ht : 1 < t) : c.endTerm 1 V V' t = V t := by
  simp only [EndCutoffs.endTerm, one_mul, c.φ_eq_one t ht.le, ψ_eq_zero c ht, one_smul,
    zero_smul, add_zero]

/-- Far out on an incoming end (`t < -1`) the perturbing term is the primary `V̂_π(A)`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem endTerm_incoming {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs)
    (V V' : ℝ → U) {t : ℝ} (ht : t < -1) : c.endTerm (-1) V V' t = V t := by
  have h : 1 < -1 * t := by linarith
  simp only [EndCutoffs.endTerm, c.φ_eq_one _ h.le, ψ_eq_zero c h, one_smul, zero_smul, add_zero]

/-- Near the compact part (`t ∈ [0, δ)`) only the secondary term `ψ(t) V̂_{π'}(A)` survives.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem endTerm_near_zero {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs)
    (V V' : ℝ → U) : ∃ δ > 0, ∀ t ∈ Set.Ico 0 δ, c.endTerm 1 V V' t = c.ψ t • V' t := by
  obtain ⟨δ, hδ, h⟩ := c.φ_eq_zero
  exact ⟨δ, hδ, fun t ht => by simp only [EndCutoffs.endTerm, one_mul, h t ht, zero_smul,
    zero_add]⟩

/-- Reading the two ends at `t = -2` and `t = 2`, `V̂(A) = V̂_{π₁}(A)(-2) + V̂_{π₀}(A)(2)`.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem perturbation_eval (c : EndCutoffs) (V₁ V₁' V₀ V₀' : ℝ → ℝ → ℝ) (A : ℝ) :
    perturbation c (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) (-2))
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) 2) V₁ V₁' V₀ V₀' A = V₁ A (-2) + V₀ A 2 := by
  simp only [perturbation, LinearMap.coe_proj, Function.eval]
  rw [endTerm_incoming c _ _ (by norm_num), endTerm_outgoing c _ _ (by norm_num)]

/-- With `F_A^+ = A` and `V̂ = 1` on `𝒜 = ℝ`, `A = -1` solves (16) and `A = 1` does not.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
theorem isPerturbedASD_sign :
    IsPerturbedASD (fun A : ℝ => A) (fun _ => 1) (-1) ∧
      ¬ IsPerturbedASD (fun A : ℝ => A) (fun _ => 1) 1 :=
  ⟨by norm_num [IsPerturbedASD], by norm_num [IsPerturbedASD]⟩

/-- On `int(W) ∖ Y_c`, reading the new ends at `2` (on `(-ε, 0) × Y_c`) and `-2` (on
`(0, ε) × Y_c`) gives `V̂_{π_c}(A)(2) + V̂_{π_c}(A)(-2)`.
Catalogue: qt-con-perturbed-asd-equations-on-int-w-yc. -/
theorem cutPerturbation_eval (c : EndCutoffs) (V₁ V₁' V₀ V₀' Vc Vcm Vcp : ℝ → ℝ → ℝ) (A : ℝ) :
    cutPerturbation c (0 : (ℝ → ℝ) →ₗ[ℝ] ℝ) (0 : (ℝ → ℝ) →ₗ[ℝ] ℝ)
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) 2)
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) (-2)) V₁ V₁' V₀ V₀' Vc Vcm Vcp A =
      Vc A 2 + Vc A (-2) := by
  simp only [cutPerturbation, perturbation, LinearMap.zero_apply, add_zero, zero_add,
    LinearMap.coe_proj, Function.eval]
  rw [endTerm_outgoing c _ _ (by norm_num), endTerm_incoming c _ _ (by norm_num)]

/-- With no terms on the new ends, the perturbation on `int(W) ∖ Y_c` is that of `W`.
Catalogue: qt-con-perturbed-asd-equations-on-int-w-yc. -/
theorem cutPerturbation_zero (c : EndCutoffs) (V₁ V₁' V₀ V₀' Vc Vcm Vcp : ℝ → ℝ → ℝ) (A : ℝ)
    (ext₁ ext₀ : (ℝ → ℝ) →ₗ[ℝ] ℝ) :
    cutPerturbation c ext₁ ext₀ 0 0 V₁ V₁' V₀ V₀' Vc Vcm Vcp A =
      perturbation c ext₁ ext₀ V₁ V₁' V₀ V₀' A := by
  simp only [cutPerturbation, LinearMap.zero_apply, add_zero]

/-- Toy bundle maps: `ℝˣ`, acting on boundary connections `ℝ` by scaling. -/
abbrev Gau : Unit → Unit → Type := fun _ _ => ℝˣ

/-- Scaling by a unit. -/
def scale : ∀ P P' : Unit, Gau P P' → ℝ → ℝ := fun _ _ u x => (u : ℝ) * x

/-- The marked choice `(pt, a, b)` with `a² = b² = 1`. -/
def choice (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    MarkedChoice (fun _ : Unit => True) (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) 1 1 :=
  ⟨(), trivial, a, b, ha, hb⟩

/-- When only the identity is determinant-1, `(1, 1)` and `(-1, -1)` are different classes `z`,
although the bundle map `-1` relates them.
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem class_ne_of_detOne :
    (Quot.mk _ (choice 1 1 (by norm_num) (by norm_num)) :
      MarkedChoice.Class Gau (fun _ _ u => u = 1) scale scale (fun _ : Unit => True)
        (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) 1 1) ≠
      Quot.mk _ (choice (-1) (-1) (by norm_num) (by norm_num)) := by
  intro h
  have := congrArg (Quot.lift (fun c : MarkedChoice (fun _ : Unit => True) (fun x : ℝ => x ^ 2)
      (fun x : ℝ => x ^ 2) 1 1 => c.conn₁) (by
    rintro a b ⟨u, hu, h₁, -⟩
    subst hu
    simpa only [scale, Units.val_one, one_mul] using h₁.symm)) h
  norm_num [choice] at this

/-- Every bundle map allowed: `(1, 1) ≅ (-1, -1)` by `-1`, so they are one class `z`.
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem class_eq_of_true :
    (Quot.mk _ (choice 1 1 (by norm_num) (by norm_num)) :
      MarkedChoice.Class Gau (fun _ _ _ => True) scale scale (fun _ : Unit => True)
        (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) 1 1) =
      Quot.mk _ (choice (-1) (-1) (by norm_num) (by norm_num)) :=
  Quot.sound ⟨-1, trivial, by norm_num [scale, choice], by norm_num [scale, choice]⟩

/-- Even with every bundle map allowed, `(1, 1)` and `(1, -1)` are different classes: the
isomorphism must match both ends (`B₁'/B₀'` is invariant).
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem class_ne_of_end :
    (Quot.mk _ (choice 1 1 (by norm_num) (by norm_num)) :
      MarkedChoice.Class Gau (fun _ _ _ => True) scale scale (fun _ : Unit => True)
        (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) 1 1) ≠
      Quot.mk _ (choice 1 (-1) (by norm_num) (by norm_num)) := by
  intro h
  have := congrArg (Quot.lift (fun c : MarkedChoice (fun _ : Unit => True) (fun x : ℝ => x ^ 2)
      (fun x : ℝ => x ^ 2) 1 1 => c.conn₁ / c.conn₀) (by
    rintro a b ⟨u, -, h₁, h₀⟩
    simp only [scale] at h₁ h₀
    rw [← h₁, ← h₀, mul_div_mul_left _ _ u.ne_zero])) h
  norm_num [choice] at this

/-- `[-1] ∈ M_z` for `F_A^+ = A`, `V̂ = 1`.
Catalogue: qt-con-moduli-space-of-instantons-on-a-cobordism. -/
theorem pt_neg_one_mem_moduliSpace :
    pt ⊥ (-1) ∈ moduliSpace (⊥ : Subgroup ℝˣ) (0 : ℝ) ⊤ (fun A : ℝ => A) (fun _ => 1) :=
  ⟨⟨-1, trivial⟩, rfl, by norm_num [IsPerturbedASD]⟩

/-- `[1] ∉ M_z` for `F_A^+ = A`, `V̂ = 1`.
Catalogue: qt-con-moduli-space-of-instantons-on-a-cobordism. -/
theorem pt_one_notMem_moduliSpace :
    pt ⊥ 1 ∉ moduliSpace (⊥ : Subgroup ℝˣ) (0 : ℝ) ⊤ (fun A : ℝ => A) (fun _ => 1) := by
  rintro ⟨A, hA, h⟩
  obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact hA)
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp only [Subgroup.smul_def, one_smul] at hgx
  simp only [← hgx] at h
  norm_num at h

/-- The projection `ℝ² → ℝ`, as a constant family of operators `D_A`. -/
noncomputable def projD : ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The inclusion `ℝ → ℝ²`, as a constant family of operators `D_A`. -/
noncomputable def inclD : ℝ → ℝ →L[ℝ] (ℝ × ℝ) := fun _ => ContinuousLinearMap.inl ℝ ℝ ℝ

/-- `gr_z = 1` for the projection `ℝ² → ℝ` and `-1` for the inclusion `ℝ → ℝ²`.
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem grading_proj_incl : grading projD 0 = 1 ∧ grading inclD 0 = -1 := by
  constructor <;> rw [grading, InstantonFloer.relativeGrading,
    LinearMap.index_eq_of_finiteDimensional] <;> norm_num

/-- `D_A = 0 : ℝ → ℝ` at the solution `A = 1` of `A - 1 = 0`: not regular (though `A₀ = 0` is
not a solution).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem not_isRegular_zero :
    ¬ IsRegular (0 : ℝ) ⊤ (fun A : ℝ => A) (fun _ => -1) (fun _ => (0 : ℝ →L[ℝ] ℝ)) := by
  intro h
  obtain ⟨x, hx⟩ := h 1 trivial (by norm_num [IsPerturbedASD]) 1
  simp only [zero_apply, zero_ne_one] at hx

/-- With `D_A` the projection `ℝ² → ℝ` (surjective, not injective) the moduli space is regular.
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem isRegular_proj : IsRegular (0 : ℝ) ⊤ (fun A : ℝ => A) (fun _ => -1) projD :=
  fun _ _ _ y => ⟨(y, 0), rfl⟩

/-- With `D_A` the projection (index 1), all of `M` has grading 1 (one class, `Z = Unit`).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem fixedGradingModuliSpace_proj :
    fixedGradingModuliSpace (fun _ : Unit => (⊥ : Subgroup ℝˣ)) (fun _ => (0 : ℝ)) (fun _ => ⊤)
      (fun _ (A : ℝ) => A) (fun _ _ => (1 : ℝ)) (fun _ => projD) 1 = Set.univ :=
  Set.eq_univ_of_forall fun _ => grading_proj_incl.1

/-- With `D_A` the projection (index 1), no point has grading `0`: the fixed-grading set excludes
the classes of the wrong grading (one class, `Z = Unit`).
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem fixedGradingModuliSpace_proj_zero :
    fixedGradingModuliSpace (fun _ : Unit => (⊥ : Subgroup ℝˣ)) (fun _ => (0 : ℝ)) (fun _ => ⊤)
      (fun _ (A : ℝ) => A) (fun _ _ => (1 : ℝ)) (fun _ => projD) 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hm => one_ne_zero (grading_proj_incl.1.symm.trans hm)

/-- The domains of the operators of two classes: `ℝ²` for `true`, `ℝ` for `false`. -/
abbrev BoolDom : Bool → Type
  | true => ℝ × ℝ
  | false => ℝ

/-- The codomains of the operators of two classes: `ℝ` for `true`, `ℝ²` for `false`. -/
abbrev BoolCod : Bool → Type
  | true => ℝ
  | false => ℝ × ℝ

noncomputable instance (b : Bool) : NormedAddCommGroup (BoolDom b) :=
  match b with
  | true => inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
  | false => inferInstanceAs (NormedAddCommGroup ℝ)

noncomputable instance (b : Bool) : NormedSpace ℝ (BoolDom b) :=
  match b with
  | true => inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
  | false => inferInstanceAs (NormedSpace ℝ ℝ)

noncomputable instance (b : Bool) : NormedAddCommGroup (BoolCod b) :=
  match b with
  | true => inferInstanceAs (NormedAddCommGroup ℝ)
  | false => inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))

noncomputable instance (b : Bool) : NormedSpace ℝ (BoolCod b) :=
  match b with
  | true => inferInstanceAs (NormedSpace ℝ ℝ)
  | false => inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))

/-- Two classes `z : Bool`: `D_A` the projection `ℝ² → ℝ` (index 1) on `true`, the inclusion
`ℝ → ℝ²` (index -1) on `false`. -/
noncomputable def boolD : ∀ b : Bool, ℝ → BoolDom b →L[ℝ] BoolCod b
  | true => projD
  | false => inclD

/-- With two classes of indices 1 and -1, the grading-1 set is exactly the first class.
Catalogue: qt-def-regular-moduli-space-grading-and-fixed-grading-moduli-space. -/
theorem fixedGradingModuliSpace_bool :
    fixedGradingModuliSpace (fun _ : Bool => (⊥ : Subgroup ℝˣ)) (fun _ => (0 : ℝ)) (fun _ => ⊤)
      (fun _ (A : ℝ) => A) (fun _ _ => (1 : ℝ)) boolD 1 = {m | m.1 = true} := by
  ext ⟨b, m⟩
  cases b
  · exact iff_of_false (fun h => absurd (grading_proj_incl.2.symm.trans h) (by norm_num))
      Bool.false_ne_true
  · exact iff_of_true grading_proj_incl.1 rfl

/-- `Λ(W, S, P)` for `D_{A_θ} = 0 : ℝ → ℝ` (`ker ⊕ coker = ℝ²`) has exactly two elements,
exchanged by reversal.
Catalogue: qt-def-orientation-set-w-s-p-of-a-cobordism. -/
theorem orientationSet_zero (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A}) :
    (∃ o : OrientationSet id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ,
      ∀ o', o' = o ∨ o' = -o) ∧
    ∀ o : OrientationSet id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ, o ≠ -o :=
  ⟨⟨(Module.finBasis ℝ _).orientation, fun _ => Orientation.eq_or_eq_neg _ _ (Fintype.card_fin _)⟩,
    fun o => Module.Ray.ne_neg_self o⟩

/-- `Λ(W, S, P)` for an invertible `D_{A_θ} = id` (zero index, `det = ℝ`) still has exactly two
elements.
Catalogue: qt-def-orientation-set-w-s-p-of-a-cobordism. -/
theorem orientationSet_id (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A}) :
    (∃ o : OrientationSet id id id id (0 : ℝ) (0 : ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) Aθ,
      ∀ o', o' = o ∨ o' = -o) ∧
    ∀ o : OrientationSet id id id id (0 : ℝ) (0 : ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) Aθ,
      o ≠ -o :=
  ⟨⟨(Module.finBasis ℝ _).orientation, fun _ => Orientation.eq_or_eq_neg _ _ (Fintype.card_fin _)⟩,
    fun o => Module.Ray.ne_neg_self o⟩

/-- A cobordism with `D_{A_θ} = 0 : ℝ → ℝ` has exactly two I-orientations, `o` and `-o`.
Catalogue: qt-def-i-orientation-of-a-cobordism. -/
theorem iOrientation_zero (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A}) :
    (∃ o : IOrientation id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ,
      ∀ o', o' = o ∨ o' = -o) ∧
    ∀ o : IOrientation id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ, o ≠ -o :=
  ⟨⟨(Module.finBasis ℝ _).orientation, fun _ => Orientation.eq_or_eq_neg _ _ (Fintype.card_fin _)⟩,
    fun o => Module.Ray.ne_neg_self o⟩

/-- A cobordism with invertible `D_{A_θ} = id` has an I-orientation.
Catalogue: qt-def-i-orientation-of-a-cobordism. -/
theorem iOrientation_id (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A}) :
    Nonempty (IOrientation id id id id (0 : ℝ) (0 : ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) Aθ) :=
  ⟨(Module.finBasis ℝ _).orientation⟩

/-- The module `ker 0 × coker 0 = ℝ × ℝ` whose orientations are `det 0` for `0 : ℝ → ℝ`. -/
abbrev Carrier0 : Type := LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) ×
    (ℝ ⧸ LinearMap.range ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ))

/-- Negation on the kernel factor of `ker 0 × coker 0`. -/
def negKer : Carrier0 ≃ₗ[ℝ] Carrier0 := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ _)

/-- Negation on the cokernel factor of `ker 0 × coker 0`. -/
def negCoker : Carrier0 ≃ₗ[ℝ] Carrier0 := (LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.neg ℝ)

private theorem finrank_ker_zero :
    Module.finrank ℝ (LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 1 := by
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, finrank_top, Module.finrank_self]

private theorem finrank_coker_zero :
    Module.finrank ℝ (ℝ ⧸ LinearMap.range ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 1 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot,
    Module.finrank_self] at h
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  omega

private theorem det_neg_of_finrank_one {M : Type} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (h : Module.finrank ℝ M = 1) :
    LinearMap.det ((LinearEquiv.neg ℝ : M ≃ₗ[ℝ] M) : M →ₗ[ℝ] M) = -1 := by
  have he : ((LinearEquiv.neg ℝ : M ≃ₗ[ℝ] M) : M →ₗ[ℝ] M) = (-1 : ℝ) • LinearMap.id := by
    ext x
    simp only [LinearEquiv.coe_coe, LinearEquiv.coe_neg, Pi.neg_apply, id_eq, neg_smul,
      one_smul, LinearMap.neg_apply, LinearMap.id_apply]
  rw [he, LinearMap.det_smul, LinearMap.det_id, h]
  norm_num

/-- For `T = 0 : ℝ → ℝ`, negating the `ker T` factor, or the `coker T` factor, reverses every
orientation of `det T`: the carrier is `ker T × coker T`, with both factors one-dimensional. -/
theorem detOrientation_zero_map_neg (o : DetOrientation (0 : ℝ →L[ℝ] ℝ)) :
    Orientation.map _ negKer o = -o ∧ Orientation.map _ negCoker o = -o := by
  constructor
  · rw [Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _), negKer,
      LinearEquiv.coe_prodCongr, LinearMap.det_prodMap, det_neg_of_finrank_one finrank_ker_zero,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    norm_num
  · rw [Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _), negCoker,
      LinearEquiv.coe_prodCongr, LinearMap.det_prodMap, det_neg_of_finrank_one finrank_coker_zero,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    norm_num

/-- `Λ(W, S, P)` for `D_{A_θ} = 0 : ℝ → ℝ` orients `ker D × coker D`: negating either factor
reverses each element.
Catalogue: qt-def-orientation-set-w-s-p-of-a-cobordism. -/
theorem orientationSet_zero_map_neg
    (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A})
    (o : OrientationSet id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ) :
    Orientation.map _ negKer o = -o ∧ Orientation.map _ negCoker o = -o :=
  detOrientation_zero_map_neg o

/-- An I-orientation for `D_{A_θ} = 0 : ℝ → ℝ` orients `ker D × coker D`: negating either factor
reverses it.
Catalogue: qt-def-i-orientation-of-a-cobordism. -/
theorem iOrientation_zero_map_neg
    (Aθ : {A : ℝ // IsInterpolating id id id id (0 : ℝ) (0 : ℝ) A})
    (o : IOrientation id id id id (0 : ℝ) (0 : ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) Aθ) :
    Orientation.map _ negKer o = -o ∧ Orientation.map _ negCoker o = -o :=
  detOrientation_zero_map_neg o

/-- Toy singular bundle data on the cobordism: the instanton and monopole charges `(k, l)` of
`P'`, relative to `P = (0, 0)`. -/
abbrev Charges := ℤ × ℤ

/-- `P'` is obtained from `P` by adding instantons and monopoles: both charges are nonnegative. -/
def addsCharges (p : Charges) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

/-- The gauge class of a toy boundary connection `x : ℝ` under the gauge group `{±1}`: `x²`. -/
def gaugeClass (x : ℝ) : ℝ := x ^ 2

/-- The marked choice `(P', B₁', B₀') = ((1, 1), 1, -2)`: one instanton and one monopole added to
`P`, with gauge representatives `1` of `β₁ = 1` and `-2` of `β₀ = 4`.
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
def markedChoice_charges : MarkedChoice addsCharges gaugeClass gaugeClass 1 4 where
  bundle := (1, 1)
  adm_bundle := by norm_num [addsCharges]
  conn₁ := 1
  conn₀ := -2
  q₁_conn₁ := by norm_num [gaugeClass]
  q₀_conn₀ := by norm_num [gaugeClass]

/-- A second marked choice for the same `(β₁, β₀)`: `P' = (2, 0)` (two instantons, no monopole)
with the other gauge representatives `-1` of `β₁ = 1` and `2` of `β₀ = 4`.
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
def markedChoice_charges' : MarkedChoice addsCharges gaugeClass gaugeClass 1 4 where
  bundle := (2, 0)
  adm_bundle := by norm_num [addsCharges]
  conn₁ := -1
  conn₀ := 2
  q₁_conn₁ := by norm_num [gaugeClass]
  q₀_conn₀ := by norm_num [gaugeClass]

/-- The two marked choices differ (in the bundle data and in both representatives): a marked
choice is a choice, not determined by `(β₁, β₀)`.
Catalogue: qt-con-marked-bundle-data-and-interpolating-connection-on-a-cobordi. -/
theorem markedChoice_charges_ne : markedChoice_charges ≠ markedChoice_charges' := fun h => by
  have := congrArg MarkedChoice.conn₁ h
  norm_num [markedChoice_charges, markedChoice_charges'] at this

end InstantonFloerCobordismModuliSanity

namespace InstantonFloerCobordismModuliSanity

/-- Over free inputs `MarkedChoice.Iso` need not be reflexive: when the only determinant-1 bundle
map is `2`, the choice `(pt, 1, 1)` is not isomorphic to itself (`2 · 1 ≠ 1`).
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
theorem not_iso_refl_two :
    ¬ MarkedChoice.Iso Gau (fun _ _ u => (u : ℝ) = 2) scale scale
      (choice 1 1 (one_pow 2) (one_pow 2)) (choice 1 1 (one_pow 2) (one_pow 2)) := by
  rintro ⟨u, hu, h₁, -⟩
  norm_num [scale, choice, hu] at h₁

end InstantonFloerCobordismModuliSanity
