import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Canon.AlgebraicTopology.TQFT.Gerbe
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open CategoryTheory MeasureTheory TensorProduct

universe u w

noncomputable section

namespace ChernSimons

structure Level (G : Type u) [Group G] where
  ω : G → G → G → AddCircle (1 : ℝ)
  cocycle : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0
  one_left : ∀ q r, ω 1 q r = 0
  one_mid : ∀ p r, ω p 1 r = 0
  one_right : ∀ p q, ω p q 1 = 0

variable {G : Type u} [Group G]

def Level.transgression (ℓ : Level G) (y h k : G) : AddCircle (1 : ℝ) :=
  ℓ.ω h (k * y * k⁻¹) k - ℓ.ω (h * k * y * (h * k)⁻¹) h k - ℓ.ω h k y

def Level.conjugationLine (ℓ : Level G) : ActionBField (ConjAct G) G where
  b y h k := Circle.toUnits (AddCircle.toCircle
    (ℓ.transgression y (ConjAct.ofConjAct h) (ConjAct.ofConjAct k)))
  cocycle x a b c := by
    simp only [ConjAct.smul_def, ConjAct.ofConjAct_mul]
    rw [← map_mul Circle.toUnits, ← map_mul Circle.toUnits, ← AddCircle.toCircle_add,
      ← AddCircle.toCircle_add]
    congr 2
    have h1 := ℓ.cocycle (c.ofConjAct * b.ofConjAct * a.ofConjAct * x *
      (c.ofConjAct * b.ofConjAct * a.ofConjAct)⁻¹) c.ofConjAct b.ofConjAct a.ofConjAct
    have h2 := ℓ.cocycle c.ofConjAct b.ofConjAct a.ofConjAct x
    have h3 := ℓ.cocycle c.ofConjAct (b.ofConjAct * (a.ofConjAct * x * a.ofConjAct⁻¹) *
      b.ofConjAct⁻¹) b.ofConjAct a.ofConjAct
    have h4 := ℓ.cocycle c.ofConjAct b.ofConjAct (a.ofConjAct * x * a.ofConjAct⁻¹) a.ofConjAct
    simp only [Level.transgression, mul_assoc, mul_inv_rev, inv_mul_cancel, mul_one]
      at h1 h2 h3 h4 ⊢
    linear_combination (norm := abel) -h1 + h2 + h3 - h4
  one_left y g := by
    simp only [Level.transgression, ℓ.one_left, ℓ.one_mid, sub_self, AddCircle.toCircle_zero,
      map_one]
  one_right y g := by
    simp only [Level.transgression, ℓ.one_right, ℓ.one_mid, sub_self, AddCircle.toCircle_zero,
      map_one]

section Weyl
variable {S : Type w} [AddCommGroup S] [Module ℝ S] (c : S → S → ℝ)

inductive WeylRel : FreeAlgebra ℂ S → FreeAlgebra ℂ S → Prop
  | add (a b : S) : WeylRel (FreeAlgebra.ι ℂ (a + b)) (FreeAlgebra.ι ℂ a + FreeAlgebra.ι ℂ b)
  | smul (r : ℝ) (a : S) : WeylRel (FreeAlgebra.ι ℂ (r • a)) ((r : ℂ) • FreeAlgebra.ι ℂ a)
  | comm (a b : S) : WeylRel (FreeAlgebra.ι ℂ a * FreeAlgebra.ι ℂ b)
      (FreeAlgebra.ι ℂ b * FreeAlgebra.ι ℂ a + algebraMap ℂ _ (c a b))

abbrev WeylAlgebra := RingQuot (WeylRel c)

def WeylAlgebra.gen (a : S) : WeylAlgebra c := RingQuot.mkAlgHom ℂ (WeylRel c) (FreeAlgebra.ι ℂ a)

variable {c}

theorem WeylAlgebra.gen_add (a b : S) : gen c (a + b) = gen c a + gen c b := by
  have := RingQuot.mkAlgHom_rel ℂ (WeylRel.add (c := c) a b)
  rwa [map_add] at this

theorem WeylAlgebra.gen_smul (r : ℝ) (a : S) : gen c (r • a) = (r : ℂ) • gen c a := by
  have := RingQuot.mkAlgHom_rel ℂ (WeylRel.smul (c := c) r a)
  rwa [map_smul] at this

theorem WeylAlgebra.gen_comm (a b : S) :
    gen c a * gen c b = gen c b * gen c a + algebraMap ℂ _ (c a b) := by
  have := RingQuot.mkAlgHom_rel ℂ (WeylRel.comm (c := c) a b)
  rwa [map_mul, map_add, map_mul, AlgHom.commutes] at this

variable {S' : Type*} [AddCommGroup S'] [Module ℝ S'] {c' : S' → S' → ℝ}

def WeylAlgebra.map (f : S →ₗ[ℝ] S') (hf : ∀ a b, c' (f a) (f b) = c a b) :
    WeylAlgebra c →ₐ[ℂ] WeylAlgebra c' :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun a => gen c' (f a), fun x y h => by
    induction h with
    | add a b => simp only [map_add, FreeAlgebra.lift_ι_apply, gen_add]
    | smul r a => simp only [map_smul, FreeAlgebra.lift_ι_apply, gen_smul]
    | comm a b =>
      simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      rw [gen_comm, hf]⟩

theorem WeylAlgebra.map_gen (f : S →ₗ[ℝ] S') (hf : ∀ a b, c' (f a) (f b) = c a b) (a : S) :
    map f hf (gen c a) = gen c' (f a) := by
  simp only [map, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
end Weyl

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

def loopAlgebra (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (ℝ → V) where
  carrier := {ξ | ContDiff ℝ (⊤ : ℕ∞) ξ ∧ Function.Periodic ξ (2 * Real.pi)}
  add_mem' ha hb := ⟨ha.1.add hb.1, fun x => by simp only [Pi.add_apply, ha.2 x, hb.2 x]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  smul_mem' r _ h := ⟨h.1.const_smul r, fun x => by simp only [Pi.smul_apply, h.2 x]⟩

def loopCocycle (τ : TwistedSkyscraper.Twisting L) (ξ η : loopAlgebra V) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, τ.form ((ξ : ℝ → V) θ) (deriv (η : ℝ → V) θ)

theorem differentiable_loop (ξ : loopAlgebra ℝ) : Differentiable ℝ (ξ : ℝ → ℝ) :=
  ξ.2.1.differentiable (mod_cast ENat.top_ne_zero)

theorem continuous_deriv_loop (ξ : loopAlgebra ℝ) : Continuous (deriv (ξ : ℝ → ℝ)) :=
  ξ.2.1.continuous_deriv (mod_cast le_top)

def derivLoop : loopAlgebra ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun ξ := deriv (ξ : ℝ → ℝ)
  map_add' ξ η := funext fun θ => by
    rw [Submodule.coe_add, Pi.add_apply]
    exact deriv_add (differentiable_loop ξ θ) (differentiable_loop η θ)
  map_smul' r ξ := funext fun θ => by
    rw [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply]
    exact deriv_const_smul r (differentiable_loop ξ θ)

def casLoop (n : ℤ) : loopAlgebra ℝ :=
  ⟨fun θ => Real.cos (n * θ) + Real.sin (n * θ),
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
    fun θ => by simp only [mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]⟩

theorem casLoop_apply (n : ℤ) (θ : ℝ) :
    (casLoop n : ℝ → ℝ) θ = Real.cos (n * θ) + Real.sin (n * θ) := rfl

theorem hasDerivAt_casLoop (n : ℤ) (θ : ℝ) :
    HasDerivAt (casLoop n : ℝ → ℝ) (n * (Real.cos (n * θ) - Real.sin (n * θ))) θ := by
  have h := (hasDerivAt_id θ).const_mul (n : ℝ)
  exact (h.cos.add h.sin).congr_deriv (by rw [id_eq]; ring)

theorem integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (k * θ) = if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · simp only [hk, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) (Int.cast_ne_zero.2 hk),
      integral_cos, mul_zero, Real.sin_zero, sub_zero,
      Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩, smul_zero]

theorem integral_sin_int_mul (k : ℤ) : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin (k * θ) = 0 := by
  by_cases hk : k = 0
  · simp only [hk, Int.cast_zero, zero_mul, Real.sin_zero, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) (Int.cast_ne_zero.2 hk),
      integral_sin, mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self, smul_zero]

theorem integral_casLoop_mul_deriv (m n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (casLoop m : ℝ → ℝ) θ * deriv (casLoop n : ℝ → ℝ) θ =
      if m = -n then 2 * Real.pi * n else 0 := by
  have h : ∀ θ, (casLoop m : ℝ → ℝ) θ * deriv (casLoop n : ℝ → ℝ) θ =
      n * Real.cos (((m + n : ℤ) : ℝ) * θ) + n * Real.sin (((m - n : ℤ) : ℝ) * θ) := fun θ => by
    rw [(hasDerivAt_casLoop n θ).deriv, casLoop_apply]
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, Real.cos_add, Real.sin_sub]
    ring
  simp only [h]
  rw [intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_sin_int_mul, mul_zero,
    add_zero]
  by_cases hmn : m = -n
  · rw [if_pos (by omega), if_pos hmn]
    ring
  · rw [if_neg (by omega), if_neg hmn, mul_zero]

def trigLoop : (ℤ →₀ ℝ) →ₗ[ℝ] loopAlgebra ℝ := Finsupp.linearCombination ℝ casLoop

theorem trigLoop_single (n : ℤ) (r : ℝ) : trigLoop (Finsupp.single n r) = r • casLoop n := by
  rw [trigLoop, Finsupp.linearCombination_single]

def trigForm (B : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ (ℤ →₀ V) :=
  LinearMap.mk₂ ℝ (fun ξ η => 2 * Real.pi * η.sum fun n v => (n : ℝ) * B (ξ (-n)) v)
    (fun ξ₁ ξ₂ η => by
      simp only [Finsupp.coe_add, Pi.add_apply, map_add, LinearMap.add_apply, mul_add,
        Finsupp.sum_add])
    (fun r ξ η => by
      simp only [Finsupp.coe_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun ξ η₁ η₂ => by
      rw [Finsupp.sum_add_index' (fun n => by simp only [map_zero, mul_zero])
        (fun n v w => by simp only [map_add, mul_add]), mul_add])
    (fun r ξ η => by
      rw [Finsupp.sum_smul_index' (fun n => by simp only [map_zero, mul_zero])]
      simp only [map_smul, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

theorem trigForm_single (B : LinearMap.BilinForm ℝ V) (m n : ℤ) (u v : V) :
    trigForm B (Finsupp.single m u) (Finsupp.single n v) =
      if m = -n then 2 * Real.pi * n * B u v else 0 := by
  rw [trigForm, LinearMap.mk₂_apply, Finsupp.sum_single_index (by rw [map_zero, mul_zero]),
    Finsupp.single_apply]
  split_ifs
  · ring
  · simp only [map_zero, LinearMap.zero_apply, mul_zero]

theorem trigForm_eq_integral (ξ η : ℤ →₀ ℝ) :
    trigForm (LinearMap.mul ℝ ℝ) ξ η =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (trigLoop ξ : ℝ → ℝ) θ * derivLoop (trigLoop η) θ := by
  have hi : ∀ ξ η : loopAlgebra ℝ, IntervalIntegrable
      (fun θ => (ξ : ℝ → ℝ) θ * derivLoop η θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun ξ η => (ξ.2.1.continuous.mul (continuous_deriv_loop η)).intervalIntegrable _ _
  induction η using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero]
  | add η₁ η₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, ← intervalIntegral.integral_add (hi _ _) (hi _ _)]
    simp only [map_add, Pi.add_apply, mul_add]
  | single n b =>
    induction ξ using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply, zero_mul,
        intervalIntegral.integral_zero]
    | add ξ₁ ξ₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, h₁, h₂,
        ← intervalIntegral.integral_add (hi _ _) (hi _ _)]
      simp only [map_add, Submodule.coe_add, Pi.add_apply, add_mul]
    | single m a =>
      have h : ∀ θ, (trigLoop (Finsupp.single m a) : ℝ → ℝ) θ *
          derivLoop (trigLoop (Finsupp.single n b)) θ =
          a * b * ((casLoop m : ℝ → ℝ) θ * deriv (casLoop n : ℝ → ℝ) θ) := fun θ => by
        rw [trigLoop_single, trigLoop_single, map_smul, Submodule.coe_smul, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        show a * (casLoop m : ℝ → ℝ) θ * (b * deriv (casLoop n : ℝ → ℝ) θ) = _
        ring
      simp only [h]
      rw [intervalIntegral.integral_const_mul, integral_casLoop_mul_deriv, trigForm_single,
        LinearMap.mul_apply']
      split_ifs
      · ring
      · rw [mul_zero]

def trigDeriv : (ℤ →₀ V) →ₗ[ℝ] (ℤ →₀ V) :=
  Finsupp.lsum ℝ fun n : ℤ => (n : ℝ) • Finsupp.lsingle (-n)

theorem trigDeriv_single (n : ℤ) (v : V) :
    trigDeriv (Finsupp.single n v) = Finsupp.single (-n) ((n : ℝ) • v) := by
  rw [trigDeriv, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.smul_single]

abbrev trigCocycle (τ : TwistedSkyscraper.Twisting L) (ξ η : ℤ →₀ V) : ℝ := trigForm τ.form ξ η

structure PositiveEnergyModule (τ : TwistedSkyscraper.Twisting L) where
  M : Type u
  [addCommGroup : AddCommGroup M]
  [module : Module ℂ M]
  ρ : WeylAlgebra (trigCocycle τ) →ₐ[ℂ] Module.End ℂ M
  energy : Module.End ℂ M
  energy_comm : ∀ ξ : ℤ →₀ V,
    energy * ρ (WeylAlgebra.gen _ ξ) - ρ (WeylAlgebra.gen _ ξ) * energy =
      Complex.I • ρ (WeylAlgebra.gen _ (trigDeriv ξ))
  iSup_eigenspace : ⨆ E : ℝ, Module.End.eigenspace energy (E : ℂ) = ⊤
  finiteDimensional : ∀ E : ℝ, FiniteDimensional ℂ (Module.End.eigenspace energy (E : ℂ))
  bddBelow : ∃ E₀ : ℝ, ∀ E < E₀, Module.End.eigenspace energy (E : ℂ) = ⊥
  semisimple : ∀ N : Submodule ℂ M, (∀ w, N ≤ N.comap (ρ w)) →
    ∃ N' : Submodule ℂ M, (∀ w, N' ≤ N'.comap (ρ w)) ∧ IsCompl N N'

attribute [instance] PositiveEnergyModule.addCommGroup PositiveEnergyModule.module

namespace PositiveEnergyModule
variable {τ : TwistedSkyscraper.Twisting L}

@[ext]
structure Hom (M N : PositiveEnergyModule.{u} τ) where
  f : M.M →ₗ[ℂ] N.M
  comm_ρ : ∀ w, f ∘ₗ M.ρ w = N.ρ w ∘ₗ f

instance : Category (PositiveEnergyModule.{u} τ) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp φ ψ := ⟨ψ.f ∘ₗ φ.f,
    fun w => by rw [LinearMap.comp_assoc, φ.comm_ρ, ← LinearMap.comp_assoc, ψ.comm_ρ,
      LinearMap.comp_assoc]⟩
  id_comp φ := Hom.ext (LinearMap.comp_id φ.f)
  comp_id φ := Hom.ext (LinearMap.id_comp φ.f)
  assoc φ ψ χ := Hom.ext (LinearMap.comp_assoc φ.f ψ.f χ.f).symm

end PositiveEnergyModule

structure BoundedSurface (n : ℕ) where
  Ω₁ : Type u
  [addCommGroup₁ : AddCommGroup Ω₁]
  [module₁ : Module ℝ Ω₁]
  Ω₀ : Type u
  [addCommGroup₀ : AddCommGroup Ω₀]
  [module₀ : Module ℝ Ω₀]
  d : Ω₀ →ₗ[ℝ] Ω₁
  wedge : LinearMap.BilinForm ℝ Ω₁
  wedge_swap : ∀ φ ψ, wedge φ ψ = -wedge ψ φ
  stokes : ∀ f ψ, wedge (d f) ψ = 0
  boundary : Fin n → Ω₁ →ₗ[ℝ] (ℝ → ℝ)
  boundary_d : ∀ i f, boundary i (d f) = 0
  boundary_trig : ∀ i φ, ∃ ξ : ℤ →₀ ℝ, boundary i φ = (trigLoop ξ : ℝ → ℝ)
  ext : Fin n → (ℤ →₀ ℝ) →ₗ[ℝ] Ω₁
  boundary_ext : ∀ i j ξ, boundary j (ext i ξ) = if j = i then derivLoop (trigLoop ξ) else 0
  wedge_ext : ∀ i ξ φ,
    wedge (ext i ξ) φ = ∫ θ in (0 : ℝ)..2 * Real.pi, (trigLoop ξ : ℝ → ℝ) θ * boundary i φ θ
  ext_const : (∑ i, ext i (Finsupp.single 0 1)) ∈ LinearMap.range d
  nondegenerate : ∀ φ, (∀ ψ, wedge φ ψ = 0) → φ ∈ LinearMap.range d

attribute [instance] BoundedSurface.addCommGroup₁ BoundedSurface.module₁
  BoundedSurface.addCommGroup₀ BoundedSurface.module₀

namespace BoundedSurface
variable {n : ℕ} (X : BoundedSurface.{u} n)

abbrev SymplecticSpace := X.Ω₁ ⧸ LinearMap.range X.d

def symplecticForm : LinearMap.BilinForm ℝ X.SymplecticSpace :=
  ((LinearMap.range X.d).liftQ ((LinearMap.range X.d).liftQ X.wedge (by
    rintro _ ⟨f, rfl⟩; exact LinearMap.ext (X.stokes f))).flip (by
    rintro _ ⟨f, rfl⟩
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun φ => ?_
    simp only [LinearMap.flip_apply, Submodule.liftQ_apply, X.wedge_swap φ, X.stokes, neg_zero,
      LinearMap.zero_apply])).flip

def reducedSymplecticSpace : Submodule ℝ X.SymplecticSpace :=
  Submodule.map (LinearMap.range X.d).mkQ
    { carrier := {φ | ∀ i, ∃ a : ℝ, X.boundary i φ = fun _ => a}
      add_mem' ha hb i := ⟨_, by rw [map_add, (ha i).choose_spec, (hb i).choose_spec]; rfl⟩
      zero_mem' i := ⟨0, by rw [map_zero]; rfl⟩
      smul_mem' r _ h i := by obtain ⟨a, ha⟩ := h i; exact ⟨r * a, by rw [map_smul, ha]; rfl⟩ }

abbrev WeylValue (τ : TwistedSkyscraper.Twisting L) :=
  WeylAlgebra fun x y : X.SymplecticSpace ⊗[ℝ] V =>
    LinearMap.BilinForm.tmul X.symplecticForm τ.form x y

theorem symplecticForm_ext (i j : Fin n) (ξ η : ℤ →₀ ℝ) :
    X.symplecticForm (Submodule.Quotient.mk (X.ext i ξ)) (Submodule.Quotient.mk (X.ext j η)) =
      if i = j then trigForm (LinearMap.mul ℝ ℝ) ξ η else 0 := by
  change X.wedge _ _ = _
  rw [X.wedge_ext, X.boundary_ext]
  split_ifs
  · exact (trigForm_eq_integral ξ η).symm
  · simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero]

def extTensor (i : Fin n) : (ℤ →₀ V) →ₗ[ℝ] X.SymplecticSpace ⊗[ℝ] V :=
  Finsupp.lsum ℝ fun m => TensorProduct.mk ℝ X.SymplecticSpace V
    ((LinearMap.range X.d).mkQ (X.ext i (Finsupp.single m 1)))

theorem extTensor_single (i : Fin n) (m : ℤ) (v : V) :
    X.extTensor i (Finsupp.single m v) =
      (LinearMap.range X.d).mkQ (X.ext i (Finsupp.single m 1)) ⊗ₜ[ℝ] v := by
  rw [extTensor, Finsupp.lsum_single, TensorProduct.mk_apply]

theorem form_extTensor (B : LinearMap.BilinForm ℝ V) (i j : Fin n) (ξ η : ℤ →₀ V) :
    LinearMap.BilinForm.tmul X.symplecticForm B (X.extTensor i ξ) (X.extTensor j η) =
      if i = j then trigForm B ξ η else 0 := by
  have h : (LinearMap.BilinForm.tmul X.symplecticForm B).compl₁₂ (X.extTensor i)
      (X.extTensor j) = if i = j then trigForm B else 0 := by
    refine Finsupp.lhom_ext' fun m => LinearMap.ext fun u =>
      Finsupp.lhom_ext' fun k => LinearMap.ext fun v => ?_
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, LinearMap.comp_apply, LinearMap.compl₁₂_apply,
        Finsupp.lsingle_apply, extTensor_single, LinearMap.BilinForm.tmul,
        LinearMap.BilinForm.tensorDistrib_tmul, Submodule.mkQ_apply, symplecticForm_ext,
        trigForm_single, LinearMap.mul_apply', mul_one]
      split_ifs
      · rw [smul_eq_mul]
        ring
      · rw [smul_eq_mul, mul_zero]
    · simp only [hij, ↓reduceIte, LinearMap.comp_apply, LinearMap.compl₁₂_apply,
        Finsupp.lsingle_apply, extTensor_single, LinearMap.BilinForm.tmul,
        LinearMap.BilinForm.tensorDistrib_tmul, Submodule.mkQ_apply, symplecticForm_ext,
        smul_zero, LinearMap.zero_apply]
  have h' := LinearMap.congr_fun₂ h ξ η
  rw [LinearMap.compl₁₂_apply] at h'
  rw [h']
  split_ifs
  · rfl
  · rfl

def boundaryWeyl (τ : TwistedSkyscraper.Twisting L) (i : Fin n) :
    WeylAlgebra (trigCocycle τ) →ₐ[ℂ] X.WeylValue τ :=
  WeylAlgebra.map (X.extTensor i) fun ξ η => by rw [form_extTensor, if_pos rfl]
end BoundedSurface

structure PairOfPants where
  P : BoundedSurface.{u} 3
  genus_zero : ∀ φ ψ : P.Ω₁, (∀ i, P.boundary i φ = 0) → (∀ i, P.boundary i ψ = 0) →
    P.wedge φ ψ = 0
  period_surjective : ∀ a : Fin 3 → ℝ, ∑ i, a i = 0 →
    ∃ φ : P.Ω₁, ∀ i, ∫ θ in (0 : ℝ)..2 * Real.pi, P.boundary i φ θ = a i

abbrev PairOfPants.boundary (P : PairOfPants.{u}) (τ : TwistedSkyscraper.Twisting L) (i : Fin 3) :
    WeylAlgebra (trigCocycle τ) →ₐ[ℂ] P.P.WeylValue τ :=
  P.P.boundaryWeyl τ i

section Induced
variable {W R M₁ M₂ : Type*} [Ring W] [Algebra ℂ W] [Ring R] [Algebra ℂ R]
  [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] (ι₀ ι₁ : W →ₐ[ℂ] R)
  (ρ₁ : W →ₐ[ℂ] Module.End ℂ M₁) (ρ₂ : W →ₐ[ℂ] Module.End ℂ M₂)

def inducedRel : Submodule R (R ⊗[ℂ] (M₁ ⊗[ℂ] M₂)) :=
  Submodule.span R {z | ∃ r w m₁ m₂,
    z = (r * ι₀ w) ⊗ₜ[ℂ] (m₁ ⊗ₜ[ℂ] m₂) - r ⊗ₜ[ℂ] (ρ₁ w m₁ ⊗ₜ[ℂ] m₂) ∨
      z = (r * ι₁ w) ⊗ₜ[ℂ] (m₁ ⊗ₜ[ℂ] m₂) - r ⊗ₜ[ℂ] (m₁ ⊗ₜ[ℂ] ρ₂ w m₂)}

def InducedModule : Type _ := (R ⊗[ℂ] (M₁ ⊗[ℂ] M₂)) ⧸ inducedRel ι₀ ι₁ ρ₁ ρ₂

instance : AddCommGroup (InducedModule ι₀ ι₁ ρ₁ ρ₂) := Submodule.Quotient.addCommGroup _

instance : Module R (InducedModule ι₀ ι₁ ρ₁ ρ₂) := Submodule.Quotient.module _

instance : Module ℂ (InducedModule ι₀ ι₁ ρ₁ ρ₂) := Submodule.Quotient.module' _

instance : IsScalarTower ℂ R (InducedModule ι₀ ι₁ ρ₁ ρ₂) := Submodule.Quotient.isScalarTower _ _

def InducedModule.leftAction : R →ₐ[ℂ] Module.End ℂ (InducedModule ι₀ ι₁ ρ₁ ρ₂) :=
  Algebra.lsmul ℂ ℂ (InducedModule ι₀ ι₁ ρ₁ ρ₂)

end Induced

end ChernSimons

namespace KV2Vect
variable (B : Type*) [Bicategory B] (k : Type*) [Field k]

abbrev TruncatedMorphism (A A' : Pseudofunctor B (KV2Vect k)) :=
  Lax.OplaxTrans A.toLax A'.toLax

end KV2Vect

namespace ChernSimons
variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

variable [MeasurableSpace V] (τ : TwistedSkyscraper.Twisting L) {g : ℕ}

/-- The multiplier by which the lattice element `l` acts on the fibre at `v` of the trivial line
bundle over `H¹(Σ; t)`; the quotient is the theta line bundle of the level `τ` over the torus of
flat bundles.  A class is given by its periods in a symplectic basis of the cycles of `Σ`. -/
def thetaMultiplier [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (l v : Fin g × Fin 2 → V) : ℂ :=
  Circle.exp (Real.pi * ∑ i, (τ.form (l (i, 0)) (v (i, 1)) - τ.form (l (i, 1)) (v (i, 0)) +
    τ.form (l (i, 0)) (l (i, 1))))

/-- The sections of the theta line bundle that are square-integrable over the torus of flat
bundles, as functions on `H¹(Σ; t)`. -/
def thetaSections [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure (Fin g × Fin 2 → V)) [μ.IsAddHaarMeasure] :
    Submodule ℂ ((Fin g × Fin 2 → V) → ℂ) where
  carrier := {f | (∀ l, (∀ i, l i ∈ L) → ∀ v, f (v + l) = thetaMultiplier τ l v * f v) ∧
    ∀ K, IsCompact K → MemLp f 2 (μ.restrict K)}
  add_mem' ha hb := ⟨fun l hl v => by simp only [Pi.add_apply, ha.1 l hl v, hb.1 l hl v, mul_add],
    fun K hK => (ha.2 K hK).add (hb.2 K hK)⟩
  zero_mem' := ⟨fun _ _ _ => by simp only [Pi.zero_apply, mul_zero], fun _ _ => MemLp.zero⟩
  smul_mem' r _ h := ⟨fun l hl v => by
      simp only [Pi.smul_apply, smul_eq_mul, h.1 l hl v, mul_left_comm],
    fun K hK => (h.2 K hK).const_smul r⟩

/-- The sections that vanish almost everywhere. -/
def nullSections [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure (Fin g × Fin 2 → V)) [μ.IsAddHaarMeasure] :
    Submodule ℂ (thetaSections τ μ) where
  carrier := {f | Filter.EventuallyEq (ae μ) (f : (Fin g × Fin 2 → V) → ℂ) 0}
  add_mem' {a b} ha hb := by
    change Filter.EventuallyEq (ae μ) a.1 0 at ha
    change Filter.EventuallyEq (ae μ) b.1 0 at hb
    change Filter.EventuallyEq (ae μ) (a.1 + b.1) 0
    simpa only [add_zero] using ha.add hb
  zero_mem' :=
    (Filter.EventuallyEq.rfl : Filter.EventuallyEq (ae μ) (0 : (Fin g × Fin 2 → V) → ℂ) 0)
  smul_mem' r a h := by
    change Filter.EventuallyEq (ae μ) a.1 0 at h
    change Filter.EventuallyEq (ae μ) (r • a.1) 0
    simpa only [smul_zero] using h.const_smul r

end ChernSimons
