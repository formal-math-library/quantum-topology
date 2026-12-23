import Canon.Algebra.Lie.Loop.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic

noncomputable section

open scoped TensorProduct

open LieAlgebra LieAlgebra.FormalLoopAlgebra

namespace LieAlgebra.FormalLoopAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The coefficient of `tⁿ` in an element of `R((t)) ⊗ 𝔤`, an element of `𝔤`. -/
def Sanity.coeffAt (n : ℤ) : LaurentSeries R ⊗[R] L →ₗ[R] L :=
  TensorProduct.lid R L ∘ₗ (HahnSeries.coeff.linearMap (R := R) (V := R) n).rTensor L

open Sanity

/-- The coefficient of `tⁿ` in `f ⊗ x` is `fₙ x`. -/
theorem Sanity.coeffAt_tmul (n : ℤ) (f : LaurentSeries R) (x : L) :
    coeffAt n (f ⊗ₜ[R] x) = f.coeff n • x := by
  simp [coeffAt]

/-- `𝔤((t))` contains genuine Laurent series, not only Laurent polynomials: `(∑_{k ≥ 0} tᵏ) ⊗ x`
has coefficient `x` at every `tⁿ`, `n ≥ 0`.
Catalogue: rt-def-formal-loop-algebra. -/
theorem formalLoopAlgebra_coeffAt_geometric (x : L) (n : ℕ) :
    coeffAt (n : ℤ) (HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun _ => 1) ⊗ₜ[R] x :
      formalLoopAlgebra R L) = x := by
  rw [coeffAt_tmul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, one_smul]

/-- The bracket of `𝔤((t))` is that of the base change: `⁅x ⊗ t⁻¹, y ⊗ t⁆ = ⁅x, y⁆ ⊗ 1`.
Catalogue: rt-def-formal-loop-algebra. -/
theorem formalLoopAlgebra_lie_single (x y : L) :
    ⁅(HahnSeries.single (-1 : ℤ) (1 : R) ⊗ₜ[R] x : formalLoopAlgebra R L),
      HahnSeries.single (1 : ℤ) (1 : R) ⊗ₜ[R] y⁆ =
      HahnSeries.single (0 : ℤ) (1 : R) ⊗ₜ[R] ⁅x, y⁆ := by
  simp

/-- `x ⊗ tⁿ ∈ 𝔩[[t]]` for `n ≥ 0`.
Catalogue: rt-not-notation-l-l-lie-subalgebra-l-t-loop-algebra-ll. -/
theorem single_tmul_mem_positivePart (n : ℕ) (x : L) :
    HahnSeries.single (n : ℤ) (1 : R) ⊗ₜ[R] x ∈ positivePart R L := by
  rw [positivePart, LieHom.mem_range]
  refine ⟨(PowerSeries.X ^ n) ⊗ₜ[R] x, ?_⟩
  show HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ n) ⊗ₜ[R] x = _
  rw [HahnSeries.ofPowerSeries_X_pow]

/-- `x ⊗ 1 ∈ 𝔩[[t]]`.
Catalogue: rt-not-notation-l-l-lie-subalgebra-l-t-loop-algebra-ll. -/
theorem one_tmul_mem_positivePart (x : L) : (1 : LaurentSeries R) ⊗ₜ[R] x ∈ positivePart R L := by
  rw [positivePart, LieHom.mem_range]
  exact ⟨1 ⊗ₜ[R] x, by rw [ExtendScalars.map_apply_tmul, map_one, LieHom.id_apply]⟩

/-- Non-instance: `x ⊗ t⁻¹ ∉ 𝔩[[t]]` for `x ≠ 0`.
Catalogue: rt-not-notation-l-l-lie-subalgebra-l-t-loop-algebra-ll. -/
theorem single_neg_one_tmul_not_mem_positivePart {x : L} (hx : x ≠ 0) :
    HahnSeries.single (-1 : ℤ) (1 : R) ⊗ₜ[R] x ∉ positivePart R L := by
  rw [positivePart, LieHom.mem_range]
  rintro ⟨w, hw⟩
  have key : ∀ w, coeffAt (-1) (ExtendScalars.map
      (IsScalarTower.toAlgHom R (PowerSeries R) (LaurentSeries R)) (LieHom.id : L →ₗ⁅R⁆ L) w) =
      0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul f y =>
      show coeffAt (-1) (HahnSeries.ofPowerSeries ℤ R f ⊗ₜ[R] y) = 0
      rw [coeffAt_tmul, PowerSeries.coeff_coe]
      simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have h0 := key w
  rw [hw, coeffAt_tmul, HahnSeries.coeff_single_same, one_smul] at h0
  exact hx h0

/-- The coefficient of `z^{-n-1}` in `A(z)` is `A_n`.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
theorem current_coeff (A : L) (n : ℤ) :
    current R A (Finsupp.single () (-n - 1)) = mode R A n := by
  show mode R A (-(Finsupp.single () (-n - 1) ()) - 1) = mode R A n
  rw [Finsupp.single_eq_same]
  congr 1
  ring

/-- `A_n = Res_{z=0} zⁿ A(z) dz`: multiplication by `zⁿ` is the index shift `(zⁿ A)_m = A_{m-n}`,
and the residue of `zⁿ A(z)` is `A_n`.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
theorem residue_current_shift (A : L) (n : ℤ) :
    MvFormalDistribution.residue R ()
        (fun m => current R A (m - Finsupp.single () n) :
          MvFormalDistribution (LaurentSeries R ⊗[R] L) Unit) =
      fun _ => mode R A n := by
  funext m
  refine (congrArg (current R A) ?_).trans (current_coeff A n)
  ext
  simp [Finsupp.extendDomain_apply]
  ring

/-- Non-instance: the current of `A ≠ 0` is not the zero series (its `z⁻¹`-coefficient `A ⊗ 1`
has `A` as coefficient of `t⁰`).
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
theorem current_ne_zero {A : L} (hA : A ≠ 0) : current R A ≠ 0 := by
  intro h
  have h0 := congrArg (coeffAt 0) (congrFun h (Finsupp.single () (-0 - 1)))
  rw [current_coeff] at h0
  change coeffAt 0 (mode R A 0) = coeffAt 0 (0 : LaurentSeries R ⊗[R] L) at h0
  rw [mode, coeffAt_tmul, HahnSeries.coeff_single_same, one_smul, map_zero] at h0
  exact hA h0

/-- The modes bracket as `⁅A_m, B_n⁆ = ⁅A, B⁆_{m+n}` in `𝔤((t))`.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
theorem lie_mode (A B : L) (m n : ℤ) : ⁅mode R A m, mode R B n⁆ = mode R ⁅A, B⁆ (m + n) := by
  simp [mode]

/-- `A_n = A ⊗ tⁿ` lies in `𝔤[[t]]` for `n ≥ 0`.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
theorem mode_mem_positivePart (A : L) (n : ℕ) : mode R A n ∈ positivePart R L :=
  single_tmul_mem_positivePart n A

/-- For `𝔤` finite over `R`, `𝔤[[t]]` (the `R[[t]]`-span of `𝔤 ⊗ R[[t]]`) is an order.
Catalogue: rt-def-order. -/
theorem isOrder_span_positivePart [Module.Finite R L] :
    IsOrder (Submodule.span (PowerSeries R) (positivePart R L : Set (LaurentSeries R ⊗[R] L))) where
  isLattice := by
    classical
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := L)
      refine ⟨s.image fun x => (1 : LaurentSeries R) ⊗ₜ[R] x, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le, Finset.coe_image]
        rintro _ ⟨x, -, rfl⟩
        exact Submodule.subset_span (one_tmul_mem_positivePart x)
      · rw [Submodule.span_le]
        intro z hz
        rw [SetLike.mem_coe, positivePart, LieHom.mem_range] at hz
        obtain ⟨w, rfl⟩ := hz
        have h1 : ∀ y : L, (1 : LaurentSeries R) ⊗ₜ[R] y ∈ Submodule.span (PowerSeries R)
            (↑(s.image fun x => (1 : LaurentSeries R) ⊗ₜ[R] x) : Set (LaurentSeries R ⊗[R] L)) := by
          intro y
          have hy : y ∈ Submodule.span R (s : Set L) := by rw [hs]; exact Submodule.mem_top
          induction hy using Submodule.span_induction with
          | mem y hy =>
            exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
          | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
          | add y₁ y₂ _ _ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂
          | smul a y _ h => rw [TensorProduct.tmul_smul]; exact Submodule.smul_of_tower_mem _ a h
        induction w using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact zero_mem _
        | tmul f y =>
          show algebraMap (PowerSeries R) (LaurentSeries R) f ⊗ₜ[R] y ∈ _
          rw [show algebraMap (PowerSeries R) (LaurentSeries R) f ⊗ₜ[R] y =
              f • ((1 : LaurentSeries R) ⊗ₜ[R] y) by
              rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]]
          exact Submodule.smul_mem _ f (h1 y)
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · rw [eq_top_iff]
      rintro z -
      induction z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul f y =>
        rw [show f ⊗ₜ[R] y = f • ((1 : LaurentSeries R) ⊗ₜ[R] y) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ f
          (Submodule.subset_span (Submodule.subset_span (one_tmul_mem_positivePart y)))
      | add a b ha hb => exact add_mem ha hb
  lie_mem {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem x hx' =>
      induction hy using Submodule.span_induction with
      | mem y hy' => exact Submodule.subset_span ((positivePart R L).lie_mem hx' hy')
      | zero =>
        have e : ⁅x, (0 : LaurentSeries R ⊗[R] L)⁆ = 0 := lie_zero x
        rw [e]; exact zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ =>
        have e : ⁅x, y₁ + y₂⁆ = ⁅x, y₁⁆ + ⁅x, y₂⁆ := lie_add x y₁ y₂
        rw [e]; exact add_mem h₁ h₂
      | smul c y _ h =>
        have e : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
          rw [← IsScalarTower.algebraMap_smul (LaurentSeries R) c y,
            ← IsScalarTower.algebraMap_smul (LaurentSeries R) c ⁅x, y⁆]
          exact lie_smul (algebraMap (PowerSeries R) (LaurentSeries R) c) x y
        rw [e]; exact Submodule.smul_mem _ c h
    | zero =>
      have e : ⁅(0 : LaurentSeries R ⊗[R] L), y⁆ = 0 := zero_lie y
      rw [e]; exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ =>
      have e : ⁅x₁ + x₂, y⁆ = ⁅x₁, y⁆ + ⁅x₂, y⁆ := add_lie x₁ x₂ y
      rw [e]; exact add_mem h₁ h₂
    | smul c x _ h =>
      have e : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
        rw [← IsScalarTower.algebraMap_smul (LaurentSeries R) c x,
          ← IsScalarTower.algebraMap_smul (LaurentSeries R) c ⁅x, y⁆]
        exact smul_lie (algebraMap (PowerSeries R) (LaurentSeries R) c) x y
      rw [e]; exact Submodule.smul_mem _ c h

/-- Non-instance: for `𝔤 ≠ 0` the zero submodule is bracket-closed but not an order (it does not
span `𝔤((t))`).
Catalogue: rt-def-order. -/
theorem not_isOrder_bot [Nontrivial L] :
    ¬ IsOrder (⊥ : Submodule (PowerSeries R) (LaurentSeries R ⊗[R] L)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have htop := h.isLattice.2
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at htop
  have hmem : (1 : LaurentSeries R) ⊗ₜ[R] x ∈
      (⊥ : Submodule (LaurentSeries R) (LaurentSeries R ⊗[R] L)) := by
    rw [htop]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  apply hx
  simpa [coeffAt_tmul] using congrArg (coeffAt 0) hmem

/-- The standard order `𝔰𝔩₂(ℂ)[[t]] ⊂ 𝔰𝔩₂(ℂ)((t))`: the source's lattice `L₀ = 𝔤′ ⊗ ℂ[[t]]` for
`𝔤′ = 𝔰𝔩₂`, every parameter concrete.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§11, unnumbered (p. 227, prose).
Catalogue: rt-def-order. -/
theorem isOrder_sl2_powerSeries :
    IsOrder (Submodule.span (PowerSeries ℂ)
      (positivePart ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
        Set (LaurentSeries ℂ ⊗[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))) :=
  isOrder_span_positivePart

end LieAlgebra.FormalLoopAlgebra

namespace LieSubalgebra

open LieAlgebra.FormalLoopAlgebra.Sanity

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- `x ⊗ t ∈ 𝔟̃₊` for every `x ∈ 𝔤`.
Catalogue: rt-def-lie-subalgebra-ebp-g-t. -/
theorem X_tmul_mem_iwahori (B : LieSubalgebra R L) (x : L) :
    PowerSeries.X ⊗ₜ[R] x ∈ B.iwahori := by
  rw [iwahori, mem_comap, LieHom.mem_range]
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact (TensorProduct.zero_tmul R x).symm.trans
    (congrArg (· ⊗ₜ[R] x) (PowerSeries.constantCoeff_X (R := R)).symm)

/-- `x ⊗ 1 ∈ 𝔟̃₊` for `x ∈ 𝔟₊`.
Catalogue: rt-def-lie-subalgebra-ebp-g-t. -/
theorem one_tmul_mem_iwahori {B : LieSubalgebra R L} {x : L} (hx : x ∈ B) :
    (1 : PowerSeries R) ⊗ₜ[R] x ∈ B.iwahori := by
  rw [iwahori, mem_comap, LieHom.mem_range]
  exact ⟨1 ⊗ₜ[R] ⟨x, hx⟩, by simp⟩

/-- Non-instance: for `𝔟₊ = 0`, `x ⊗ 1 ∉ 𝔟̃₊` when `x ≠ 0`.
Catalogue: rt-def-lie-subalgebra-ebp-g-t. -/
theorem one_tmul_not_mem_iwahori_bot {x : L} (hx : x ≠ 0) :
    (1 : PowerSeries R) ⊗ₜ[R] x ∉ (⊥ : LieSubalgebra R L).iwahori := by
  rw [iwahori, mem_comap, LieHom.mem_range]
  rintro ⟨w, hw⟩
  have h0 : ∀ w, ExtendScalars.map (AlgHom.id R R) (⊥ : LieSubalgebra R L).incl w = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul r y =>
      obtain ⟨y, hy⟩ := y
      rw [LieSubalgebra.mem_bot] at hy
      subst hy
      simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  rw [h0, ExtendScalars.map_apply_tmul, map_one] at hw
  apply hx
  simpa using (congrArg (TensorProduct.lid R L) hw).symm

end LieSubalgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Degenerate case: `0 ∈ U(𝔤)_{-1}` has no PBW order.
Catalogue: rt-def-pbw-filtration-degree. -/
theorem not_hasPBWOrder_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (i : ℕ) :
    ¬ HasPBWOrder (0 : UniversalEnvelopingAlgebra R L) i :=
  fun h => h.1 rfl

namespace PBWSanity

/-- `𝔰𝔩₂(ℚ)`, the trace-zero rational `2 × 2` matrices. -/
abbrev Sl2 : Type := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)

/-- A trace-zero matrix lies in `𝔰𝔩₂`. -/
theorem mem_sl2 {A : Matrix (Fin 2) (Fin 2) ℚ} (h : Matrix.trace A = 0) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ := h

/-- `e`. -/
def e : Sl2 := ⟨!![0, 1; 0, 0], mem_sl2 (by rw [Matrix.trace_fin_two_of]; norm_num)⟩

/-- `f`. -/
def f : Sl2 := ⟨!![0, 0; 1, 0], mem_sl2 (by rw [Matrix.trace_fin_two_of]; norm_num)⟩

/-- `h`. -/
def h : Sl2 := ⟨!![1, 0; 0, -1], mem_sl2 (by rw [Matrix.trace_fin_two_of]; norm_num)⟩

/-- The Casimir element `ef + fe + h²/2` of `U(𝔰𝔩₂)` for the trace form. -/
def casimir : UniversalEnvelopingAlgebra ℚ Sl2 :=
  ι ℚ e * ι ℚ f + ι ℚ f * ι ℚ e + (1 / 2 : ℚ) • (ι ℚ h * ι ℚ h)

/-- The standard representation `U(𝔰𝔩₂) → M₂(ℚ)`. -/
def ρStd : UniversalEnvelopingAlgebra ℚ Sl2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  lift ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).incl

/-- The trivial representation `U(𝔰𝔩₂) → ℚ`. -/
def ρTriv : UniversalEnvelopingAlgebra ℚ Sl2 →ₐ[ℚ] ℚ := lift ℚ 0

/-- The Casimir element lies in `U(𝔰𝔩₂)_2`.
Catalogue: rt-def-pbw-filtration-degree. -/
theorem casimir_mem_two : casimir ∈ standardFiltration ℚ Sl2 2 := by
  have hι : ∀ y : Sl2,
      ι ℚ y ∈ (1 ⊔ LinearMap.range (ι ℚ : Sl2 →ₗ⁅ℚ⁆ _).toLinearMap) :=
    fun y => Submodule.mem_sup_right (LinearMap.mem_range_self _ y)
  rw [standardFiltration, pow_two]
  exact add_mem (add_mem (Submodule.mul_mem_mul (hι _) (hι _))
    (Submodule.mul_mem_mul (hι _) (hι _))) (Submodule.smul_mem _ _
      (Submodule.mul_mem_mul (hι _) (hι _)))

/-- The Casimir element does not lie in `U(𝔰𝔩₂)_1 = ℚ + 𝔰𝔩₂`.
Catalogue: rt-def-pbw-filtration-degree. -/
theorem casimir_not_mem_one : casimir ∉ standardFiltration ℚ Sl2 1 := by
  intro hC
  rw [standardFiltration, pow_one, Submodule.mem_sup] at hC
  obtain ⟨y, hy, z, hz, hyz⟩ := hC
  obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
  have ha : a = 0 := by simpa [ρTriv, casimir] using congrArg ρTriv hyz
  subst ha
  rw [map_zero, zero_add, LieHom.coe_toLinearMap] at hyz
  have hx0 : Matrix.trace (ρStd (ι ℚ x)) = 0 := by
    rw [ρStd, lift_ι_apply]
    exact x.2
  rw [hyz] at hx0
  simp [ρStd, casimir, e, f, h, Matrix.trace_fin_two_of] at hx0
  norm_num at hx0

/-- The Casimir element of `U(𝔰𝔩₂)` has PBW order `2`.
Catalogue: rt-def-pbw-filtration-degree. -/
theorem hasPBWOrder_casimir : HasPBWOrder casimir 2 := by
  refine ⟨fun h0 => casimir_not_mem_one (by rw [h0]; exact zero_mem _), casimir_mem_two,
    fun j hj => ?_⟩
  interval_cases j
  · intro h0
    rw [standardFiltration, pow_zero] at h0
    exact casimir_not_mem_one (by rw [standardFiltration, pow_one]; exact Submodule.mem_sup_left h0)
  · exact casimir_not_mem_one

/-- `1 + e` has PBW order `1`: scalars lie in `U(𝔤)_1`.
Catalogue: rt-def-pbw-filtration-degree. -/
theorem hasPBWOrder_one_add_e : HasPBWOrder (1 + ι ℚ e) 1 := by
  refine ⟨fun h0 => ?_, ?_, fun j hj => ?_⟩
  · have := congrArg ρTriv h0
    simp [ρTriv] at this
  · rw [standardFiltration, pow_one]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_one.mpr ⟨1, map_one _⟩))
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  · obtain rfl : j = 0 := by omega
    rw [standardFiltration, pow_zero]
    intro h1
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp h1
    have := congrArg (fun u => ρStd u 0 1) ha
    simp [ρStd, e, Matrix.algebraMap_matrix_apply] at this

end PBWSanity

end UniversalEnvelopingAlgebra
