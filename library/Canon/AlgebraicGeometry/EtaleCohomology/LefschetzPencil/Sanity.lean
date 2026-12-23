import Canon.AlgebraicGeometry.EtaleCohomology.LefschetzPencil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

open TensorProduct CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

universe v₁ u₁ v u

namespace AlgebraicGeometry.LefschetzPencil

namespace VanishingCycleData

variable {R : Type u} [CommRing R] {n : ℕ} (D : VanishingCycleData R n)

/-- The set of vanishing cycles is closed under negation (they are defined up to sign). -/
theorem neg_mem_vanishingCycles {x : D.H ⊗[R] ⨂[R]^(n / 2) D.L} (hx : x ∈ D.vanishingCycles) :
    -x ∈ D.vanishingCycles := by
  obtain ⟨t, c, rfl | rfl⟩ := hx
  exacts [⟨t, c, Or.inr rfl⟩, ⟨t, c, Or.inl (neg_neg _)⟩]

/-- The set of vanishing cycles is stable under the monodromy action of `π₁(U, u)`. -/
theorem rTensor_mem_vanishingCycles (γ : D.π) {x : D.H ⊗[R] ⨂[R]^(n / 2) D.L}
    (hx : x ∈ D.vanishingCycles) :
    (D.ρ γ).rTensor (⨂[R]^(n / 2) D.L) x ∈ D.vanishingCycles := by
  have key : ∀ t c (y : D.Hloc t ⊗[R] ⨂[R]^(n / 2) D.L),
      (D.ρ γ).rTensor (⨂[R]^(n / 2) D.L) ((D.transport t c).rTensor _ y) =
        (D.transport t (γ • c)).rTensor _ y := by
    intro t c y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [LinearEquiv.rTensor_tmul, D.transport_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨t, c, rfl | rfl⟩ := hx
  · exact ⟨t, γ • c, Or.inl (key t c _)⟩
  · exact ⟨t, γ • c, Or.inr (by rw [map_neg, key])⟩

/-- Degenerate case: a pencil without critical points has no vanishing cycles. -/
theorem vanishingCycles_eq_empty [IsEmpty D.S] : D.vanishingCycles = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, -⟩
  exact isEmptyElim t

/-- Degenerate case: without critical points `Ev = 0`, so `Ev^⊥` is all of `Hⁿ`. -/
theorem orthogonalVanishingPart_eq_top [IsEmpty D.S] : D.orthogonalVanishingPart = ⊤ := by
  have hEv : D.vanishingPart = ⊥ := by
    rw [vanishingPart, Submodule.span_eq_bot]
    rintro _ ⟨δ, ⟨t, -⟩, -⟩
    exact isEmptyElim t
  rw [eq_top_iff]
  intro y _
  rw [orthogonalVanishingPart, Submodule.mem_orthogonalBilin_iff]
  intro x hx
  rw [hEv, Submodule.mem_bot] at hx
  simp only [hx, map_zero, LinearMap.zero_apply]

/-- Degenerate case: without critical points `Ev = 0`. -/
theorem vanishingPart_eq_bot [IsEmpty D.S] : D.vanishingPart = ⊥ := by
  rw [vanishingPart, Submodule.span_eq_bot]
  rintro _ ⟨δ, ⟨t, -⟩, -⟩
  exact isEmptyElim t

/-- Degenerate case: without critical points `G` is trivial. -/
theorem subsingleton_isometryGroup [IsEmpty D.S] : Subsingleton D.isometryGroup := by
  have : Subsingleton D.vanishingPart :=
    Submodule.subsingleton_iff_eq_bot.2 D.vanishingPart_eq_bot
  exact ⟨fun g h => Subtype.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩

/-- `G` preserves the intersection form on `Ev`. -/
theorem form_apply_of_mem_isometryGroup {g : D.vanishingPart ≃ₗ[R] D.vanishingPart}
    (hg : g ∈ D.isometryGroup) (x y : D.vanishingPart) :
    D.form (g x) (g y) = D.form x y :=
  hg x y

/-- `M` is the image of `π₁(U, u)`: every loop `γ` preserves `Ev` and acts on it by an element
of `M`. -/
theorem exists_mem_monodromyGroup (γ : D.π) :
    ∃ g ∈ D.monodromyGroup, ∀ x : D.vanishingPart, (g.1 x : D.H) = D.ρ γ x := by
  have nat : ∀ (γ : D.π) (φ : Module.Dual R (⨂[R]^(n / 2) D.L))
      (y : D.H ⊗[R] ⨂[R]^(n / 2) D.L),
      (D.ρ γ : D.H →ₗ[R] D.H) (TensorProduct.rid R D.H (LinearMap.lTensor D.H φ y)) =
        TensorProduct.rid R D.H (LinearMap.lTensor D.H φ ((D.ρ γ).rTensor _ y)) := by
    intro γ φ y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      LinearEquiv.coe_coe, LinearEquiv.rTensor_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hle : ∀ γ : D.π,
      D.vanishingPart.map (D.ρ γ : D.H →ₗ[R] D.H) ≤ D.vanishingPart := by
    intro γ
    rw [vanishingPart, Submodule.map_span_le]
    rintro _ ⟨δ, hδ, φ, rfl⟩
    exact Submodule.subset_span
      ⟨(D.ρ γ).rTensor _ δ, D.rTensor_mem_vanishingCycles γ hδ, φ, nat γ φ δ⟩
  have heq : D.vanishingPart.map (D.ρ γ : D.H →ₗ[R] D.H) = D.vanishingPart := by
    refine le_antisymm (hle γ) fun x hx => Submodule.mem_map.2 ⟨D.ρ γ⁻¹ x,
      hle γ⁻¹ (Submodule.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
    rw [map_inv]
    exact (D.ρ γ).apply_symm_apply x
  let e := LinearEquiv.ofSubmodules (D.ρ γ) D.vanishingPart D.vanishingPart heq
  exact ⟨⟨e, fun x y => D.form_ρ γ x y⟩, ⟨γ, fun _ => rfl⟩, fun _ => rfl⟩

/-- Degenerate case: if `π₁(U, u)` is trivial, so is `M`. -/
theorem monodromyGroup_eq_bot [Subsingleton D.π] : D.monodromyGroup = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro g ⟨γ, hγ⟩
  rw [Subsingleton.elim γ 1, map_one] at hγ
  exact Subtype.ext (LinearEquiv.ext fun x => Subtype.ext (hγ x))

/-- Poincaré duality with rational coefficients: a non-zero class has a non-zero intersection with
some class. So the isometries of `Hⁿ(X_u)` are a symplectic or an orthogonal group. -/
theorem exists_form_ne_zero {n : ℕ} (D : VanishingCycleData ℚ n) {x : D.H} (hx : x ≠ 0) :
    ∃ y, D.form x y ≠ 0 := by
  by_contra! h
  have : x ∈ Submodule.torsion ℚ D.H := D.ker_form_le (LinearMap.ext h)
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance] at this
  exact hx this

/-- The pairing `(y, δ_c) ∈ R` of `y ∈ Hⁿ(m + 1)` with `δ_c ∈ Hⁿ(m)`, `n = 2m + 1`, as it
enters the odd Picard–Lefschetz law `rTensor_localMonodromy_odd`. -/
def oddPairing (h : n / 2 + 1 + n / 2 = n) (t : D.S) (c : D.Path t)
    (y : D.H ⊗[R] ⨂[R]^(n / 2 + 1) D.L) : R :=
  contractLeft R (⨂[R]^n D.L)
    (TensorProduct.map (TensorProduct.lift D.form) ((TensorPower.cast R D.L h).toLinearMap ∘ₗ
      (TensorPower.mulEquiv :
        ⨂[R]^(n / 2 + 1) D.L ⊗[R] ⨂[R]^(n / 2) D.L ≃ₗ[R] ⨂[R]^(n / 2 + 1 + n / 2) D.L).toLinearMap)
      (TensorProduct.tensorTensorTensorComm R D.H (⨂[R]^(n / 2 + 1) D.L) D.H (⨂[R]^(n / 2) D.L)
        (y ⊗ₜ (D.transport t c).rTensor _ (D.δ t))))

/-- An odd datum is constrained (Picard–Lefschetz, `n = 2m + 1`): if some `y ∈ Hⁿ(m + 1)` pairs
nontrivially with `δ_c` and `δ_c ⊗ t_ℓ(σ_t) ≠ 0`, the local monodromy `σ_c` acts nontrivially.
This excludes `n = 1`, a nondegenerate form, `δ ≠ 0` and trivial local monodromy. -/
theorem localMonodromy_ne_one_of_odd [IsDomain R]
    [Module.IsTorsionFree R (D.H ⊗[R] ⨂[R]^(n / 2 + 1) D.L)]
    (h : n / 2 + 1 + n / 2 = n) (t : D.S) (c : D.Path t) (y : D.H ⊗[R] ⨂[R]^(n / 2 + 1) D.L)
    (hy : D.oddPairing h t c y ≠ 0)
    (hδ : (D.transport t c).rTensor _ (D.δ t) ⊗ₜ[R] D.tameGen t ≠ 0) :
    D.ρ (D.localMonodromy t c) ≠ 1 := by
  intro h1
  have e := D.rTensor_localMonodromy_odd t c h y
  have e1 : ∀ z : D.H ⊗[R] ⨂[R]^(n / 2 + 1) D.L,
      (1 : D.H ≃ₗ[R] D.H).rTensor (⨂[R]^(n / 2 + 1) D.L) z = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [LinearEquiv.rTensor_tmul, LinearEquiv.coe_one, id_eq]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [h1, e1] at e
  change y = y + ((-1) ^ (n / 2 + 1) * D.oddPairing h t c y) • _ at e
  rw [left_eq_add, smul_eq_zero] at e
  rcases e with e | e
  · exact hy (((isUnit_neg_one.pow _).mul_right_eq_zero).1 e)
  · apply hδ
    apply (TensorProduct.assoc R D.H _ _).injective
    apply (LinearEquiv.lTensor D.H (TensorPower.mulEquiv :
      ⨂[R]^(n / 2) D.L ⊗[R] ⨂[R]^1 D.L ≃ₗ[R] ⨂[R]^(n / 2 + 1) D.L)).injective
    rw [map_zero, map_zero]
    exact e

end VanishingCycleData

section Isometry

/-- `-1` is an isometry of every bilinear map. -/
theorem neg_mem_isometryGroup {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (B : LinearMap.BilinMap R M N) :
    LinearEquiv.neg R ∈ LinearMap.BilinMap.isometryGroup B := fun x y => by
  simp only [LinearEquiv.coe_neg, Pi.neg_apply, id_eq, map_neg, LinearMap.neg_apply, neg_neg]

/-- Multiplication by `2` is not an isometry of the form `(x, y) ↦ xy` on `ℚ`. -/
theorem smulOfNeZero_two_notMem_isometryGroup :
    LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero ∉
      LinearMap.BilinMap.isometryGroup (LinearMap.mul ℚ ℚ) := fun h => by
  have := h 1 1
  norm_num [LinearMap.mul_apply'] at this

end Isometry

namespace Sanity

/-- The generator `R(0)^∨ = Hom(⨂⁰ ℚ, ℚ) ∋ ε₀` of the untwisted dual. -/
def ε₀ : Module.Dual ℚ (⨂[ℚ]^0 ℚ) := (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap

/-- The unit `1 ∈ ⨂⁰ ℚ`. -/
def one₀ : ⨂[ℚ]^0 ℚ := PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)

/-- `ε₀` sends the unit `1 ∈ ⨂⁰ ℚ` to `1`. -/
theorem ε₀_one₀ : ε₀ one₀ = 1 := by
  simp only [ε₀, one₀, LinearEquiv.coe_coe, PiTensorProduct.isEmptyEquiv_apply_tprod]

/-- Every element of `⨂ᵏ ℚ` is a multiple of `1 = tprod 1`. -/
theorem exists_eq_smul_tprod_one {k : ℕ} (a : ⨂[ℚ]^k ℚ) :
    ∃ r : ℚ, a = r • PiTensorProduct.tprod ℚ fun _ => (1 : ℚ) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine ⟨r * ∏ i, f i, ?_⟩
    rw [mul_smul, ← MultilinearMap.map_smul_univ]
    simp only [smul_eq_mul, mul_one]
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨r', rfl⟩ := hb
    exact ⟨r + r', (add_smul _ _ _).symm⟩

/-- `1 = tprod 1` spans `⨂ᵏ ℚ`. -/
theorem span_tprod_one (k : ℕ) :
    Submodule.span ℚ {(PiTensorProduct.tprod ℚ fun _ => (1 : ℚ) : ⨂[ℚ]^k ℚ)} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨r, rfl⟩ := exists_eq_smul_tprod_one a
  exact Submodule.smul_mem _ r (Submodule.subset_span rfl)

/-- The product `⨂ᵃ ℚ ⊗ ⨂ᵇ ℚ → ⨂ᵃ⁺ᵇ ℚ` sends `1 ⊗ 1` to `1`. -/
theorem mulEquiv_tprod_one (a b : ℕ) :
    (TensorPower.mulEquiv ((PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) ⊗ₜ[ℚ]
      (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ))) : ⨂[ℚ]^(a + b) ℚ) =
        PiTensorProduct.tprod ℚ fun _ => (1 : ℚ) := by
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  congr 1
  funext i
  exact Fin.addCases (motive := fun j => Fin.append (fun _ => (1 : ℚ)) (fun _ => 1) j = 1)
    (Fin.append_left _ _) (Fin.append_right _ _) i

/-- Every element of `H ⊗ ⨂ᵏ ℚ` is `x ⊗ 1` for some `x ∈ H`. -/
theorem exists_eq_tmul_tprod_one {H : Type*} [AddCommGroup H] [Module ℚ H] {k : ℕ}
    (y : H ⊗[ℚ] ⨂[ℚ]^k ℚ) : ∃ x : H, y = x ⊗ₜ PiTensorProduct.tprod ℚ fun _ => (1 : ℚ) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul x a =>
    obtain ⟨r, rfl⟩ := exists_eq_smul_tprod_one a
    exact ⟨r • x, (TensorProduct.smul_tmul _ _ _).symm⟩
  | add y z hy hz =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hz
    exact ⟨x + x', (TensorProduct.add_tmul _ _ _).symm⟩

/-- On `x ⊗ 1` and `y ⊗ 1` the Tate-twisted form is `ψ(x, y)(1)`. -/
theorem tateTwistForm_tmul_tprod_one {H : Type*} [AddCommGroup H] [Module ℚ H] {n : ℕ}
    (ψ : H →ₗ[ℚ] H →ₗ[ℚ] Module.Dual ℚ (⨂[ℚ]^n ℚ)) (m : ℕ) (h : m + m = n) (x y : H) :
    tateTwistForm ψ m h (x ⊗ₜ PiTensorProduct.tprod ℚ fun _ => (1 : ℚ))
      (y ⊗ₜ PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) =
        ψ x y (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) := by
  simp only [tateTwistForm, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, contractLeft_apply]
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
  congr 2
  funext i
  rw [Function.comp_apply]
  exact Fin.addCases (motive := fun j => Fin.append (fun _ => (1 : ℚ)) (fun _ => 1) j = 1)
    (Fin.append_left _ _) (Fin.append_right _ _) _

/-- The two permutations of `Fin 2`. -/
theorem perm_fin_two (c : Equiv.Perm (Fin 2)) : c = 1 ∨ c = Equiv.swap 0 1 := by
  revert c
  decide

/-- `π₁` of the conic pencil acts through `Perm (Fin 2)` on `H⁰ = ℚ²` by permuting the points. -/
def permRep : Equiv.Perm (Fin 2) →* ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) where
  toFun σ := LinearEquiv.funCongrLeft ℚ ℚ σ.symm
  map_one' := by ext f i; rfl
  map_mul' _ _ := by ext f i; rfl

/-- `permRep σ` moves coordinates: `(σx)ᵢ = x_{σ⁻¹i}`. -/
theorem permRep_apply (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℚ) (i : Fin 2) :
    permRep σ x i = x (σ⁻¹ i) :=
  rfl

/-- The cup-product pairing on `H⁰` of two points: the dot product, valued in `ℚ(0)`. -/
def dotForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] Module.Dual ℚ (⨂[ℚ]^0 ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x ⬝ᵥ y) • ε₀)
    (fun _ _ _ => by rw [add_dotProduct, add_smul])
    (fun _ _ _ => by rw [smul_dotProduct, smul_eq_mul, mul_smul])
    (fun _ _ _ => by rw [dotProduct_add, add_smul])
    (fun _ _ _ => by rw [dotProduct_smul, smul_eq_mul, mul_smul])

/-- The dot product is non-degenerate. -/
theorem ker_dotForm : LinearMap.ker dotForm = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun i => ?_
  have h : (x ⬝ᵥ Pi.single i 1) • ε₀ one₀ = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun hx (Pi.single i 1)) one₀
  rwa [ε₀_one₀, smul_eq_mul, mul_one, dotProduct_single_one] at h

/-- A non-symmetric form `(x, y) ↦ x₀y₁`, to detect the order of the arguments. -/
def cornerForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] Module.Dual ℚ (⨂[ℚ]^0 ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x 0 * y 1) • ε₀)
    (fun _ _ _ => by simp only [Pi.add_apply, add_mul, add_smul])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul])
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, add_smul])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (_ : ℚ), mul_smul])

/-- The vector `e₀ - e₁ ∈ H⁰` of the two merging points. -/
def v : Fin 2 → ℚ := Pi.single 0 1 - Pi.single 1 1

/-- The conic pencil: lines through a general point of `ℙ²` cutting a smooth conic, `n = 0`;
two critical values (the tangent lines), fibre two points, `δ_t = e₀ - e₁`, the form the dot
product, `π₁(ℙ¹ - S)` replaced by its monodromy image `Perm (Fin 2)`. -/
def conicPencil : VanishingCycleData ℚ 0 where
  L := ℚ
  H := Fin 2 → ℚ
  S := Fin 2
  Hloc _ := Fin 2 → ℚ
  δ _ := v ⊗ₜ PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)
  π := Equiv.Perm (Fin 2)
  ρ := permRep
  Path _ := Equiv.Perm (Fin 2)
  nonempty_path _ := ⟨1⟩
  isPretransitive _ := inferInstance
  transport _ c := permRep c
  transport_smul _ γ c x := by rw [smul_eq_mul, map_mul]; rfl
  localMonodromy _ c := c * Equiv.swap 0 1 * c⁻¹
  localMonodromy_smul _ γ c := by simp only [smul_eq_mul, mul_inv_rev, mul_assoc]
  form := dotForm
  form_swap x y := by
    change (y ⬝ᵥ x) • ε₀ = (-1 : ℚ) ^ 0 • ((x ⬝ᵥ y) • ε₀)
    rw [pow_zero, one_smul, dotProduct_comm]
  ker_form_le := ker_dotForm.le.trans bot_le
  form_ρ σ x y := by
    change ((x ∘ σ.symm) ⬝ᵥ (y ∘ σ.symm)) • ε₀ = (x ⬝ᵥ y) • ε₀
    rw [show (x ∘ σ.symm) ⬝ᵥ (y ∘ σ.symm) = x ⬝ᵥ y from
      Equiv.sum_comp σ.symm fun i => x i * y i]
  rTensor_localMonodromy _ c h y := by
    obtain ⟨x, rfl⟩ := exists_eq_tmul_tprod_one y
    change (permRep _).rTensor _ _ = _ + _ • (permRep c).rTensor _ _
    rw [LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, tateTwistForm_tmul_tprod_one,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    change _ = x + ((-1) ^ (0 / 2 + 1) * ((x ⬝ᵥ permRep c v) • ε₀) one₀) • permRep c v
    have hσ : c * Equiv.swap 0 1 * c⁻¹ = Equiv.swap 0 1 := by
      revert c
      decide
    rw [hσ, LinearMap.smul_apply, ε₀_one₀]
    funext i
    rcases perm_fin_two c with rfl | rfl <;> fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, permRep_apply, Equiv.swap_inv,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.zero_div, zero_add, pow_one, dotProduct,
        map_one, v, LinearEquiv.coe_one, id_eq, Pi.sub_apply, Fin.sum_univ_two, Pi.single_eq_same,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, sub_zero, mul_one,
        zero_sub, mul_neg, smul_eq_mul, neg_mul, one_mul, neg_add_rev, neg_neg, map_sub,
        Pi.add_apply, Pi.smul_apply, add_neg_cancel_comm_assoc, add_neg_cancel_left]
  tateTwistForm_δ_self _ c h := by
    change tateTwistForm dotForm (0 / 2) h ((permRep c).rTensor _ (v ⊗ₜ one₀))
      ((permRep c).rTensor _ (v ⊗ₜ one₀)) = _
    rw [LinearEquiv.rTensor_tmul, one₀, tateTwistForm_tmul_tprod_one]
    change ((permRep c v ⬝ᵥ permRep c v) • ε₀) one₀ = _
    rw [LinearMap.smul_apply, ε₀_one₀, smul_eq_mul, mul_one]
    rcases perm_fin_two c with rfl | rfl <;>
      simp only [dotProduct, map_one, v, Fin.isValue, LinearEquiv.coe_one, id_eq, permRep_apply,
        Equiv.swap_inv, Pi.sub_apply, Fin.sum_univ_two, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, sub_zero, mul_one, zero_sub, mul_neg, neg_neg,
        Nat.zero_div, pow_zero, one_mul] <;>
      norm_num
  tameGen _ := PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)
  span_tameGen _ := span_tprod_one 1
  rTensor_localMonodromy_odd _ _ h _ := absurd h (by decide)

/-- `δ = e₀ - e₁` lies in the vanishing part of the conic pencil. -/
theorem v_mem_vanishingPart : v ∈ conicPencil.vanishingPart := by
  refine Submodule.subset_span
    ⟨conicPencil.δ (0 : Fin 2), ⟨(0 : Fin 2), (1 : Equiv.Perm (Fin 2)), Or.inl ?_⟩, ε₀, ?_⟩
  · change v ⊗ₜ one₀ = (permRep 1).rTensor _ (v ⊗ₜ one₀)
    rw [LinearEquiv.rTensor_tmul, map_one]
    rfl
  · change v = TensorProduct.rid ℚ _ (LinearMap.lTensor _ ε₀ (v ⊗ₜ one₀))
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ε₀_one₀, one_smul]

/-- The dot product of `δ = e₀ - e₁` with itself is `2`. -/
theorem dotForm_v_v : dotForm v v one₀ = 2 := by
  change ((v ⬝ᵥ v) • ε₀) one₀ = 2
  rw [LinearMap.smul_apply, ε₀_one₀, smul_eq_mul, mul_one]
  simp only [dotProduct, v, Fin.isValue, Pi.sub_apply, Fin.sum_univ_two, Pi.single_eq_same, ne_eq,
    zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, sub_zero, mul_one, one_ne_zero, zero_sub,
    mul_neg, neg_neg]
  norm_num

/-- Test (Weil II 4.4.8, `m = 0`): the vanishing cycle `δ = v ⊗ 1` of the conic pencil has
`(δ, δ) = (-1)^m · 2` for the Tate twist of its form `dotForm`. -/
theorem tateTwistForm_conic_δ :
    tateTwistForm dotForm 0 rfl (v ⊗ₜ one₀) (v ⊗ₜ one₀) = (-1) ^ 0 * 2 := by
  simp only [tateTwistForm, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, contractLeft_apply]
  have h : TensorPower.cast ℚ ℚ (rfl : 0 + 0 = 0) (TensorPower.mulEquiv (one₀ ⊗ₜ one₀)) = one₀ := by
    rw [← TensorPower.gMul_def, one₀, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
    congr 1
    funext i
    exact i.elim0
  rw [h]
  change dotForm v v one₀ = _
  rw [dotForm_v_v]
  norm_num

/-- The twisted form takes its first argument first: for `(x, y) ↦ x₀y₁`,
`(e₀ ⊗ 1, e₁ ⊗ 1) = 1` (the reversed order would give `0`). -/
theorem tateTwistForm_cornerForm :
    tateTwistForm cornerForm 0 rfl (Pi.single 0 1 ⊗ₜ one₀) (Pi.single 1 1 ⊗ₜ one₀) = 1 := by
  simp only [tateTwistForm, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, contractLeft_apply]
  have h : TensorPower.cast ℚ ℚ (rfl : 0 + 0 = 0) (TensorPower.mulEquiv (one₀ ⊗ₜ one₀)) = one₀ := by
    rw [← TensorPower.gMul_def, one₀, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
    congr 1
    funext i
    exact i.elim0
  rw [h]
  change ((Pi.single 0 1 : Fin 2 → ℚ) 0 * (Pi.single 1 1 : Fin 2 → ℚ) 1) • ε₀ one₀ = 1
  simp only [Fin.isValue, Pi.single_eq_same, mul_one, ε₀_one₀, smul_eq_mul]

/-- Non-instance: `δ` is not orthogonal to `Ev` (as `(δ, δ) = 2 ≠ 0`), so `δ ∉ Ev^⊥`. -/
theorem v_notMem_orthogonalVanishingPart : v ∉ conicPencil.orthogonalVanishingPart := by
  intro h
  have h' := h v v_mem_vanishingPart
  have := congrArg (fun φ : Module.Dual ℚ (⨂[ℚ]^0 ℚ) => φ one₀) h'
  change dotForm v v one₀ = 0 at this
  rw [dotForm_v_v] at this
  norm_num at this

/-- Non-instance: multiplication by `2` on `Ev` is not in `G` for the conic pencil. -/
theorem smulOfNeZero_two_notMem_conic_isometryGroup :
    LinearEquiv.smulOfNeZero ℚ _ 2 two_ne_zero ∉ conicPencil.isometryGroup := by
  intro h
  have h' := h ⟨v, v_mem_vanishingPart⟩ ⟨v, v_mem_vanishingPart⟩
  have := congrArg (fun φ : Module.Dual ℚ (⨂[ℚ]^0 ℚ) => φ one₀) h'
  change dotForm ((2 : ℚ) • v) ((2 : ℚ) • v) one₀ = dotForm v v one₀ at this
  simp only [map_smul, LinearMap.smul_apply, dotForm_v_v, smul_eq_mul] at this
  norm_num at this

/-- The monodromy of the conic pencil is nontrivial: the swap of the two points acts on `Ev` by
`δ ↦ -δ`. -/
theorem conic_monodromyGroup_ne_bot : conicPencil.monodromyGroup ≠ ⊥ := by
  intro h
  obtain ⟨g, hg, hgx⟩ := conicPencil.exists_mem_monodromyGroup (Equiv.swap 0 1)
  rw [h, Subgroup.mem_bot] at hg
  have := hgx ⟨v, v_mem_vanishingPart⟩
  rw [hg] at this
  change v = v ∘ (Equiv.swap (0 : Fin 2) 1).symm at this
  have h0 := congrFun this 0
  simp only [v, Fin.isValue, Pi.sub_apply, Pi.single_eq_same, ne_eq, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne, sub_zero, Equiv.symm_swap, Function.comp_apply,
    Equiv.swap_apply_left, one_ne_zero, zero_sub] at h0
  norm_num at h0

/-- The generator `ε₂ ∈ ℚ(-2) = Hom(⨂² ℚ, ℚ)`, `a ⊗ b ↦ ab`. -/
def ε₂ : Module.Dual ℚ (⨂[ℚ]^2 ℚ) := PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ)

/-- `ε₂` sends the unit `1 ∈ ⨂² ℚ` to `1`. -/
theorem ε₂_tprod_one : ε₂ (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) = 1 := by
  simp only [ε₂, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_const_one]

/-- The unit `1 ∈ ⨂¹ ℚ = ℚ(1)`. -/
def one₁ : ⨂[ℚ]^1 ℚ := PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)

def rulingForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] Module.Dual ℚ (⨂[ℚ]^2 ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x 0 * y 1 + x 1 * y 0) • ε₂)
    (fun _ _ _ => by rw [← add_smul]; congr 1; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_smul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [← add_smul]; congr 1; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_smul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The form of the two rulings is non-degenerate. -/
theorem ker_rulingForm : LinearMap.ker rulingForm = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h (y : Fin 2 → ℚ) : (x 0 * y 1 + x 1 * y 0) •
      ε₂ (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun hx y) _
  simp only [ε₂_tprod_one, smul_eq_mul, mul_one] at h
  have h0 := h (Pi.single 1 1)
  have h1 := h (Pi.single 0 1)
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- `π₁(ℙ¹ - S)` is replaced by its monodromy image
`Perm (Fin 2)` and `ℚ(1)` by `ℚ`. -/
def quadrics : VanishingCycleData ℚ 2 where
  L := ℚ
  H := Fin 2 → ℚ
  S := Fin 4
  Hloc _ := Fin 2 → ℚ
  δ _ := v ⊗ₜ one₁
  π := Equiv.Perm (Fin 2)
  ρ := permRep
  Path _ := Equiv.Perm (Fin 2)
  nonempty_path _ := ⟨1⟩
  isPretransitive _ := inferInstance
  transport _ c := permRep c
  transport_smul _ γ c x := by rw [smul_eq_mul, map_mul]; rfl
  localMonodromy _ c := c * Equiv.swap 0 1 * c⁻¹
  localMonodromy_smul _ γ c := by simp only [smul_eq_mul, mul_inv_rev, mul_assoc]
  form := rulingForm
  form_swap x y := by
    change (y 0 * x 1 + y 1 * x 0) • ε₂ = (-1 : ℚ) ^ 2 • ((x 0 * y 1 + x 1 * y 0) • ε₂)
    rw [smul_smul]
    congr 1
    ring
  ker_form_le := ker_rulingForm.le.trans bot_le
  form_ρ σ x y := by
    change (x (σ⁻¹ 0) * y (σ⁻¹ 1) + x (σ⁻¹ 1) * y (σ⁻¹ 0)) • ε₂ = (x 0 * y 1 + x 1 * y 0) • ε₂
    rcases perm_fin_two σ with rfl | rfl
    · rfl
    · simp only [Equiv.swap_inv, Fin.isValue, Equiv.swap_apply_left, Equiv.swap_apply_right]
      congr 1
      ring
  rTensor_localMonodromy _ c h y := by
    obtain ⟨x, rfl⟩ := exists_eq_tmul_tprod_one y
    change (permRep _).rTensor _ _ = _ + _ • (permRep c).rTensor _ (v ⊗ₜ one₁)
    rw [one₁, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, tateTwistForm_tmul_tprod_one,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    have hσ : c * Equiv.swap 0 1 * c⁻¹ = Equiv.swap 0 1 := by
      revert c
      decide
    change _ = x + ((-1) ^ 2 * ((x 0 * permRep c v 1 + x 1 * permRep c v 0) • ε₂)
      (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ))) • permRep c v
    rw [hσ, LinearMap.smul_apply, ε₂_tprod_one]
    funext i
    rcases perm_fin_two c with rfl | rfl <;> fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, permRep_apply, Equiv.swap_inv,
        Equiv.swap_apply_left, Equiv.swap_apply_right, neg_one_sq, map_one, v, LinearEquiv.coe_one,
        id_eq, Pi.sub_apply, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, zero_sub, mul_neg, mul_one, sub_zero, smul_eq_mul,
        one_mul, map_sub, Pi.add_apply, Pi.smul_apply, neg_add_rev, neg_neg, add_neg_cancel_left,
        add_neg_cancel_comm_assoc]
  tateTwistForm_δ_self _ c h := by
    change tateTwistForm rulingForm (2 / 2) h ((permRep c).rTensor _ (v ⊗ₜ one₁))
      ((permRep c).rTensor _ (v ⊗ₜ one₁)) = _
    rw [LinearEquiv.rTensor_tmul, one₁, tateTwistForm_tmul_tprod_one]
    change (permRep c v 0 * permRep c v 1 + permRep c v 1 * permRep c v 0) •
      ε₂ (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) = _
    rw [ε₂_tprod_one]
    rcases perm_fin_two c with rfl | rfl <;>
      simp only [map_one, v, Fin.isValue, LinearEquiv.coe_one, id_eq, permRep_apply,
        Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right, Pi.sub_apply,
        Pi.single_eq_same, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
        sub_zero, zero_sub, mul_neg, mul_one, smul_eq_mul, Order.lt_two_iff, zero_le,
        Nat.div_self, pow_one, neg_mul, one_mul] <;>
      norm_num
  tameGen _ := one₁
  span_tameGen _ := span_tprod_one 1
  rTensor_localMonodromy_odd _ _ h _ := absurd h (by decide)

/-- Test (Weil II 4.4.8, `m = 1`): the vanishing cycle `δ = (ℓ₁ - ℓ₂) ⊗ 1 ∈ H²(1)` of the
quadric pencil has `(δ, δ) = (-1)^m · 2 = -2` for the Tate twist of its form `rulingForm`. -/
theorem tateTwistForm_quadric_δ :
    tateTwistForm rulingForm 1 rfl (v ⊗ₜ one₁) (v ⊗ₜ one₁) = (-1) ^ 1 * 2 := by
  rw [one₁, tateTwistForm_tmul_tprod_one]
  change (v 0 * v 1 + v 1 * v 0) • ε₂ (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ)) = _
  rw [ε₂_tprod_one]
  simp only [v, Fin.isValue, Pi.sub_apply, Pi.single_eq_same, ne_eq, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne, sub_zero, one_ne_zero, zero_sub, mul_neg, mul_one,
    smul_eq_mul, pow_one, neg_mul, one_mul]
  norm_num

/-- The evaluation `ℚ(-1) = Hom(⨂¹ ℚ, ℚ) ∋ ev₁`, `a ↦ a`. -/
def ev₁ : Module.Dual ℚ (⨂[ℚ]^1 ℚ) := PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 1) ℚ)

/-- `ev₁` sends the unit `1 ∈ ⨂¹ ℚ` to `1`. -/
theorem ev₁_one₁ : ev₁ one₁ = 1 := by
  simp only [ev₁, one₁, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_const_one]

/-- The cup-product pairing on `H¹` of an elliptic curve, `ℚ²` with the symplectic form
`(x, y) ↦ x₀y₁ - x₁y₀`, valued in `ℚ(-1)`. -/
def symplecticForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] Module.Dual ℚ (⨂[ℚ]^1 ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x 0 * y 1 - x 1 * y 0) • ev₁)
    (fun _ _ _ => by rw [← add_smul]; congr 1; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_smul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [← add_smul]; congr 1; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by rw [smul_smul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The symplectic form is non-degenerate. -/
theorem ker_symplecticForm : LinearMap.ker symplecticForm = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h (y : Fin 2 → ℚ) : (x 0 * y 1 - x 1 * y 0) • ev₁ one₁ = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun hx y) _
  simp only [ev₁_one₁, smul_eq_mul, mul_one] at h
  have h0 := h (Pi.single 1 1)
  have h1 := h (Pi.single 0 1)
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The transvection `x ↦ x + k x₁ e₀` of `ℚ²`, the `k`-th power of the Picard–Lefschetz
transvection in `δ = e₀`. -/
def shear (k : ℚ) : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := x + (k * x 1) • Pi.single 0 1
  invFun x := x - (k * x 1) • Pi.single 0 1
  map_add' x y := by simp only [Pi.add_apply, mul_add, add_smul]; abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    ring_nf
  left_inv x := by
    funext i
    fin_cases i <;> simp only [Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ne_eq,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, smul_eq_mul, mul_zero,
      mul_one, add_zero, sub_zero, Fin.zero_eta, Fin.mk_one, add_sub_cancel_right]
  right_inv x := by
    funext i
    fin_cases i <;> simp only [Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ne_eq,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, smul_eq_mul, mul_zero,
      mul_one, sub_zero, add_zero, Fin.zero_eta, Fin.mk_one, sub_add_cancel]

/-- `shear k x = x + k x₁ e₀`. -/
theorem shear_apply (k : ℚ) (x : Fin 2 → ℚ) : shear k x = x + (k * x 1) • Pi.single 0 1 :=
  rfl

/-- `π₁` of the stand-in for an elliptic pencil, `ℤ`, acting by powers of the transvection. -/
def shearRep : Multiplicative ℤ →* ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) where
  toFun k := shear ((Multiplicative.toAdd k : ℤ) : ℚ)
  map_one' := by
    ext x i
    simp only [toAdd_one, Int.cast_zero, shear_apply, Fin.isValue, zero_mul, zero_smul,
      Pi.add_apply, Pi.zero_apply, add_zero, LinearEquiv.coe_one, id_eq]
  map_mul' a b := by
    ext x i
    fin_cases i <;> simp only [toAdd_mul, Int.cast_add, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      shear_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      LinearEquiv.mul_apply, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
      add_zero]
    ring

/-- The transvections fix `e₀ = δ`. -/
theorem shearRep_single_zero (c : Multiplicative ℤ) :
    shearRep c (Pi.single 0 1) = Pi.single 0 1 := by
  change shear _ _ = _
  simp only [Fin.isValue, shear_apply, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, zero_smul, add_zero]

/-- A stand-in for a pencil of elliptic curves (`n = 1`) with one critical point: `H¹ = ℚ²` with
the symplectic cup product, `δ = e₀ ∈ H¹(0)`, `π₁` replaced by `ℤ` acting through powers of the
transvection `σ : x ↦ x + x₁e₀ = x - (x, δ)δ`, the odd Picard–Lefschetz law with `m = 0`, sign
`(-1)^(0+1)` and `t_ℓ(σ_t) = 1`. The form is nondegenerate and `δ ≠ 0`, so `σ ≠ 1`. -/
def ellipticPencil : VanishingCycleData ℚ 1 where
  L := ℚ
  H := Fin 2 → ℚ
  S := Unit
  Hloc _ := Fin 2 → ℚ
  δ _ := Pi.single 0 1 ⊗ₜ one₀
  π := Multiplicative ℤ
  ρ := shearRep
  Path _ := Multiplicative ℤ
  nonempty_path _ := ⟨1⟩
  isPretransitive _ := inferInstance
  transport _ c := shearRep c
  transport_smul _ γ c x := by rw [smul_eq_mul, map_mul]; rfl
  localMonodromy _ c := c * Multiplicative.ofAdd 1 * c⁻¹
  localMonodromy_smul _ γ c := by simp only [smul_eq_mul, mul_inv_rev, mul_assoc]
  form := symplecticForm
  form_swap x y := by
    change (y 0 * x 1 - y 1 * x 0) • ev₁ = (-1 : ℚ) ^ 1 • ((x 0 * y 1 - x 1 * y 0) • ev₁)
    rw [smul_smul]
    congr 1
    ring
  ker_form_le := ker_symplecticForm.le.trans bot_le
  form_ρ γ x y := by
    change ((shear _ x) 0 * (shear _ y) 1 - (shear _ x) 1 * (shear _ y) 0) • ev₁ =
      (x 0 * y 1 - x 1 * y 0) • ev₁
    congr 1
    simp only [Fin.isValue, shear_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
      add_zero]
    ring
  rTensor_localMonodromy _ _ h _ := absurd h (by decide)
  tateTwistForm_δ_self _ _ h := absurd h (by decide)
  tameGen _ := one₁
  span_tameGen _ := span_tprod_one 1
  rTensor_localMonodromy_odd _ c h y := by
    obtain ⟨x, rfl⟩ := exists_eq_tmul_tprod_one y
    have hσ : c * Multiplicative.ofAdd (1 : ℤ) * c⁻¹ = Multiplicative.ofAdd 1 := by
      rw [mul_comm c, mul_inv_cancel_right]
    change (shearRep (c * Multiplicative.ofAdd 1 * c⁻¹)).rTensor _ _ =
      _ + ((-1) ^ (1 / 2 + 1) * contractLeft ℚ (⨂[ℚ]^1 ℚ) (TensorProduct.map
        (TensorProduct.lift symplecticForm) _ (TensorProduct.tensorTensorTensorComm ℚ _ _ _ _
          (_ ⊗ₜ (shearRep c).rTensor _ (Pi.single 0 1 ⊗ₜ one₀))))) •
        LinearMap.lTensor _ _ (TensorProduct.assoc ℚ _ _ _
          ((shearRep c).rTensor _ (Pi.single 0 1 ⊗ₜ one₀) ⊗ₜ one₁))
    rw [hσ, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, shearRep_single_zero,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
      contractLeft_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      one₀, one₁, mulEquiv_tprod_one, LinearEquiv.coe_coe, mulEquiv_tprod_one,
      TensorPower.cast_tprod,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    change shear 1 x = x + ((-1) ^ 1 * ((x 0 * (Pi.single 0 1 : Fin 2 → ℚ) 1 -
      x 1 * (Pi.single 0 1 : Fin 2 → ℚ) 0) • ev₁) one₁) • Pi.single 0 1
    rw [LinearMap.smul_apply, ev₁_one₁, shear_apply]
    congr 2
    simp only [Fin.isValue, one_mul, pow_one, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, Pi.single_eq_same, mul_one, zero_sub, smul_eq_mul, mul_neg,
      neg_mul, neg_neg]

/-- In the model, `e₁ ⊗ 1` pairs with `δ = e₀` to `(e₁, e₀) = -1` (first argument first). -/
theorem ellipticPencil_oddPairing :
    ellipticPencil.oddPairing rfl () (1 : Multiplicative ℤ) (Pi.single 1 1 ⊗ₜ one₁) = -1 := by
  change contractLeft ℚ (⨂[ℚ]^1 ℚ) (TensorProduct.map (TensorProduct.lift symplecticForm)
    ((TensorPower.cast ℚ ℚ (rfl : 1 + 0 = 1)).toLinearMap ∘ₗ
      (TensorPower.mulEquiv : ⨂[ℚ]^1 ℚ ⊗[ℚ] ⨂[ℚ]^0 ℚ ≃ₗ[ℚ] ⨂[ℚ]^(1 + 0) ℚ).toLinearMap)
    (TensorProduct.tensorTensorTensorComm ℚ (Fin 2 → ℚ) (⨂[ℚ]^1 ℚ) (Fin 2 → ℚ) (⨂[ℚ]^0 ℚ)
      (Pi.single 1 1 ⊗ₜ one₁ ⊗ₜ (shearRep 1).rTensor _ (Pi.single 0 1 ⊗ₜ one₀)))) = -1
  rw [LinearEquiv.rTensor_tmul, shearRep_single_zero, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, contractLeft_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, one₀, one₁, mulEquiv_tprod_one,
    TensorPower.cast_tprod]
  change ((((Pi.single 1 1 : Fin 2 → ℚ) 0 * (Pi.single 0 1 : Fin 2 → ℚ) 1 -
    (Pi.single 1 1 : Fin 2 → ℚ) 1 * (Pi.single 0 1 : Fin 2 → ℚ) 0) • ev₁) one₁) = -1
  rw [LinearMap.smul_apply, ev₁_one₁]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
    one_ne_zero, mul_zero, Pi.single_eq_same, mul_one, zero_sub, smul_eq_mul]

/-- The model's hypotheses meet `localMonodromy_ne_one_of_odd`: its local monodromy is nontrivial
(`δ_c ⊗ t_ℓ(σ_t) = e₀ ⊗ 1 ⊗ 1 ≠ 0` and `(e₁ ⊗ 1, δ_c) = -1`). -/
theorem ellipticPencil_localMonodromy_ne_one :
    ellipticPencil.ρ (ellipticPencil.localMonodromy () (1 : Multiplicative ℤ)) ≠ 1 := by
  refine ellipticPencil.localMonodromy_ne_one_of_odd rfl () (1 : Multiplicative ℤ)
    (Pi.single 1 1 ⊗ₜ one₁) ?_ ?_
  · rw [ellipticPencil_oddPairing]
    norm_num
  · intro h0
    change (shearRep 1).rTensor (⨂[ℚ]^0 ℚ) (Pi.single 0 1 ⊗ₜ one₀) ⊗ₜ[ℚ] one₁ = 0 at h0
    rw [LinearEquiv.rTensor_tmul, shearRep_single_zero] at h0
    have := congrArg (TensorProduct.lid ℚ ℚ ∘ TensorProduct.map
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 ∘ₗ
        (TensorProduct.rid ℚ (Fin 2 → ℚ)).toLinearMap ∘ₗ LinearMap.lTensor (Fin 2 → ℚ) ε₀) ev₁) h0
    simp only [Function.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, ε₀_one₀, one_smul,
      LinearMap.proj_apply, Pi.single_eq_same, ev₁_one₁, TensorProduct.lid_tmul, smul_eq_mul,
      mul_one, map_zero] at this
    exact one_ne_zero this

/-- Monoid morphism of precomposition `(Y → M) →* (X → M)` along `f : X ⟶ Y`. -/
def precomp (M : Type u) [Monoid M] {X Y : Type u} (f : X ⟶ Y) : (Y → M) →* (X → M) where
  toFun g x := g (f x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Morphisms in a discrete category are all equal. -/
theorem discrete_hom_eq {α : Type u} {X Y : Discrete α} (f g : X ⟶ Y) : f = g :=
  Subsingleton.elim f g

/-- Precomposition along an identity is the identity functor. -/
def precompIdIso (M : Type u) [Monoid M] (X : (Type u)ᵒᵖ) :
    Discrete.monoidalFunctor (precomp M (𝟙 X).unop) ≅ 𝟭 (Discrete (X.unop → M)) :=
  Discrete.natIso fun _ => Iso.refl _

/-- Precomposition along a composite is the composite of the precompositions. -/
def precompCompIso (M : Type u) [Monoid M] {X Y Z : (Type u)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Discrete.monoidalFunctor (precomp M (f ≫ g).unop) ≅
      Discrete.monoidalFunctor (precomp M f.unop) ⋙ Discrete.monoidalFunctor (precomp M g.unop) :=
  Discrete.natIso fun _ => Iso.refl _

/-- The function–sheaf dictionary as a pullback–tensor formalism on `Type u`: `D(X)` the
discrete monoidal category on `X → M`, `f^*` precomposition, `⊗` pointwise product. -/
def functions (M : Type u) [Monoid M] : PullbackTensorFormalism (Type u) :=
  { sheaves := LocallyDiscrete.mkPseudofunctor
        (fun X : (Type u)ᵒᵖ => Cat.of (Discrete (X.unop → M)))
        (fun f => (Discrete.monoidalFunctor (precomp M f.unop)).toCatHom)
        (fun X => Cat.Hom.isoMk (precompIdIso M X))
        (fun f g => Cat.Hom.isoMk (precompCompIso M f g))
        (by intros; ext; exact discrete_hom_eq _ _)
        (by intros; ext; exact discrete_hom_eq _ _)
        (by intros; ext; exact discrete_hom_eq _ _),
    monoidal := fun a => Discrete.monoidal (a.as.unop → M),
    inverseImageMonoidal := fun φ => Discrete.monoidalFunctorMonoidal (precomp M φ.as.unop) }

/-- The terminal map from `Bool`. -/
def toUnit : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ => PUnit.unit

/-- The point `(true, false)` of `Bool × Bool`. -/
def truePoint : pullback toUnit toUnit :=
  (Types.pullbackIsoPullback toUnit toUnit).inv ⟨(true, false), rfl⟩

/-- `(K ⊠ K)(true, false) = K(true) · K(false)` with `K = of : Bool → FreeMonoid Bool`;
it is `[true, false]`, not `[true, true]` (`pr₁` twice), `[false, true]` (reversed) or `[true]`
(second factor dropped). -/
theorem externalSquare_freeMonoid :
    (((functions (FreeMonoid Bool)).externalSquare toUnit ⟨FreeMonoid.of⟩).as truePoint) =
      FreeMonoid.ofList [true, false] := by
  have h₁ : pullback.fst toUnit toUnit truePoint = true := by
    simp only [truePoint, Types.pullbackIsoPullback_inv_fst_apply]
  have h₂ : pullback.snd toUnit toUnit truePoint = false := by
    simp only [truePoint, Types.pullbackIsoPullback_inv_snd_apply]
  change FreeMonoid.of (pullback.fst toUnit toUnit truePoint) *
    FreeMonoid.of (pullback.snd toUnit toUnit truePoint) = _
  rw [h₁, h₂]
  rfl

end Sanity

end AlgebraicGeometry.LefschetzPencil

namespace CategoryTheory.PullbackTensorFormalism

/-- Degenerate case: the external square of the unit (`Q_ℓ ⊠ Q_ℓ`) is the unit. -/
theorem nonempty_externalSquare_unit_iso {C : Type u} [Category.{v} C]
    (F : PullbackTensorFormalism.{v₁, u₁} C) {S X : C} (p : X ⟶ S) [HasPullback p p] :
    Nonempty (F.externalSquare p (𝟙_ (F.Fiber X)) ≅ 𝟙_ (F.Fiber (pullback p p))) :=
  ⟨tensorIso (Functor.Monoidal.εIso (F.inverseImage (pullback.fst p p))).symm
      (Functor.Monoidal.εIso (F.inverseImage (pullback.snd p p))).symm ≪≫ λ_ _⟩

end CategoryTheory.PullbackTensorFormalism
