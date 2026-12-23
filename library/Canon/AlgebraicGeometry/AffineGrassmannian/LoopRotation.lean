import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open scoped Pointwise
open HopfAlgebra

namespace IsLocalRing

variable (A : Type*) [CommRing A] [IsLocalRing A]

/-- The formal disc `D_x = Spec Ô_x` at a point with local ring `A = O_{X,x}`, by its ring of
functions: the completion `Ô_x` of `A` at its maximal ideal (`≃ k[[t]]` at a smooth curve point).
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-not-formal-disk-punctured-disk. -/
abbrev FormalDisc := AdicCompletion (maximalIdeal A) A

/-- The punctured disc `D_x^× = Spec K_x`, `K_x` the fraction field of `Ô_x` (its total ring of
fractions when `Ô_x` is not a domain; `≃ k((t))` at a smooth curve point).
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-not-formal-disk-punctured-disk. -/
abbrev PuncturedFormalDisc := FractionRing (FormalDisc A)

end IsLocalRing

/-- A formal series `f(z) = Σ_{n ∈ ℤ} f_n z^n ∈ V[[z^{±1}]]`, unbounded in both directions, by its
coefficients (Mathlib's `LaurentSeries` bounds the support below).
See more: frenkel-langlands-loop-groups, p. 49, prose.
Catalogue: rt-not-positive-negative-parts-formal-power-series. -/
abbrev FormalDistribution (V : Type*) := ℤ → V

namespace FormalDistribution

variable {V : Type*} [Zero V]

/-- The positive part `f(z)_+ = Σ_{n ≥ 0} f_n z^n` (the constant term included).
See more: frenkel-langlands-loop-groups, p. 49, prose.
Catalogue: rt-not-positive-negative-parts-formal-power-series. -/
def posPart (f : FormalDistribution V) : FormalDistribution V := fun n => if 0 ≤ n then f n else 0

/-- The negative part `f(z)_- = Σ_{n < 0} f_n z^n`.
See more: frenkel-langlands-loop-groups, p. 49, prose.
Catalogue: rt-not-positive-negative-parts-formal-power-series. -/
def negPart (f : FormalDistribution V) : FormalDistribution V := fun n => if n < 0 then f n else 0

end FormalDistribution

namespace LaurentSeries

variable (R : Type*) [CommRing R]

/-- `t^n R[[t]] ⊆ R((t))`, the series with no coefficient below `t^n` (`R[[t]]` for `n = 0`).
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-pro-unipotent-radical-aut. -/
def orderGE (n : ℤ) : Set (LaurentSeries R) := {f | ∀ m < n, f.coeff m = 0}

variable {R}

/-- Multiplication of the coefficient of `t^n` by `a^n`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-rotation-torus. -/
def rescaleFun (a : Rˣ) (f : LaurentSeries R) : LaurentSeries R :=
  ⟨fun n => ((a ^ n : Rˣ) : R) * f.coeff n, f.isPWO_support.mono fun _ h => right_ne_zero_of_mul h⟩

/-- The rotation `f(t) ↦ f(at)` of `R((t))` by a unit `a`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-rotation-torus. -/
def rescale (a : Rˣ) : LaurentSeries R ≃ₐ[R] LaurentSeries R where
  toFun := rescaleFun a
  invFun := rescaleFun a⁻¹
  left_inv f := HahnSeries.ext <| funext fun n => by
    show ((a⁻¹ ^ n : Rˣ) : R) * (((a ^ n : Rˣ) : R) * f.coeff n) = f.coeff n
    rw [← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]
  right_inv f := HahnSeries.ext <| funext fun n => by
    show ((a ^ n : Rˣ) : R) * (((a⁻¹ ^ n : Rˣ) : R) * f.coeff n) = f.coeff n
    rw [← mul_assoc, ← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  map_add' f g := HahnSeries.ext <| funext fun n => mul_add _ _ _
  map_mul' f g := HahnSeries.ext <| funext fun n => by
    rw [HahnSeries.coeff_mul_left' (x := rescaleFun a f) f.isPWO_support
      fun _ h => right_ne_zero_of_mul h]
    show ((a ^ n : Rˣ) : R) * (f * g).coeff n = _
    rw [HahnSeries.coeff_mul_right' (x := f) (y := g) (rescaleFun a g).isPWO_support
      fun _ h h' => h ((Units.mul_right_eq_zero _).1 h'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    show _ = ((a ^ ij.1 : Rˣ) : R) * f.coeff ij.1 * (((a ^ ij.2 : Rˣ) : R) * g.coeff ij.2)
    rw [← (Finset.mem_antidiagonal.1 hij).2.2, zpow_add, Units.val_mul]
    ring
  commutes' r := HahnSeries.ext <| funext fun n => by
    show ((a ^ n : Rˣ) : R) * (algebraMap R (LaurentSeries R) r).coeff n = _
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, zpow_zero, Units.val_one, one_mul]
    · rw [mul_zero]

/-- An `R`-algebra map of `R((t))` as a `k`-algebra map (`R((t))` is a `k`-algebra through `R[[t]]`;
Mathlib's scalar tower `k → R → R((t))` is for the module structure, not this one).
See more: zhu-intro-affine-grassmannians, (1.3.16).
Catalogue: rt-con-aut-action-affine-grassmannian. -/
def algHomOver (k : Type*) [CommRing k] [Algebra k R] (σ : LaurentSeries R →ₐ[R] LaurentSeries R) :
    LaurentSeries R →ₐ[k] LaurentSeries R :=
  { (σ : LaurentSeries R →+* LaurentSeries R) with
    commutes' r := by
      have e : algebraMap k (LaurentSeries R) r =
          algebraMap R (LaurentSeries R) (algebraMap k R r) := by
        rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
          PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply]
      rw [e]; exact σ.commutes _ }

/-- The coefficient of `t^n` in `f(at)` is `a^n f_n`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-rotation-torus. -/
@[simp] theorem coeff_rescale (a : Rˣ) (f : LaurentSeries R) (n : ℤ) :
    (rescale a f).coeff n = ((a ^ n : Rˣ) : R) * f.coeff n := rfl

end LaurentSeries

namespace AlgebraicGeometry

open LaurentSeries

variable (R : Type*) [CommRing R]

/-- `Aut(D)(R)`: automorphisms `t ↦ a₀ + a₁t + ⋯` (`a₀` nilpotent, `a₁` a unit) of the formal
disc, realised on `R((t))` (see the module docstring).
See more: zhu-intro-affine-grassmannians, (1.3.16).
Catalogue: rt-con-aut-action-affine-grassmannian. -/
def discAut : Subgroup (LaurentSeries R ≃ₐ[R] LaurentSeries R) :=
  MulAction.stabilizer _ (orderGE R 0) ⊓
    MulAction.stabilizer _ {f | f ∈ orderGE R 0 ∧ IsNilpotent (f.coeff 0)}

/-- `Aut⁺(D)(R)`: the automorphisms fixing the origin, `t ↦ a₁t + a₂t² + ⋯`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-pro-unipotent-radical-aut. -/
def discAutPlus : Subgroup (LaurentSeries R ≃ₐ[R] LaurentSeries R) :=
  discAut R ⊓ MulAction.stabilizer _ (orderGE R 1)

/-- `Aut⁺⁺(D)(R) = Spec k[a₂, a₃, …](R)`, the pro-unipotent radical of `Aut⁺(D)`: the
automorphisms `t ↦ t + a₂t² + ⋯`, i.e. those fixing every coset `f + t²R[[t]]`, `f ∈ R[[t]]`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-pro-unipotent-radical-aut. -/
def discAutPlusPlus : Subgroup (discAutPlus R) :=
  (⨅ f ∈ orderGE R 0, MulAction.stabilizer _ {g : LaurentSeries R | g - f ∈ orderGE R 2}).subgroupOf
    (discAutPlus R)

/-- The rotation torus `𝔾_m^rot = Spec k[a₁^{±1}] ⊆ Aut⁺(D)`: `a ↦ (t ↦ at)`.
See more: zhu-intro-affine-grassmannians, §1.3, p.16, prose.
Catalogue: rt-def-rotation-torus. -/
def rotation : Rˣ →* discAutPlus R where
  toFun a :=
    have h : ∀ S : Set (LaurentSeries R), (∀ f, rescaleFun a⁻¹ f ∈ S ↔ f ∈ S) →
        rescale a ∈ MulAction.stabilizer _ S := fun S hS =>
      MulAction.mem_stabilizer_iff.2
        (Set.ext fun f => Set.mem_smul_set_iff_inv_smul_mem.trans (hS f))
    have hO : ∀ n f, rescaleFun a⁻¹ f ∈ orderGE R n ↔ f ∈ orderGE R n := fun _ _ =>
      forall₂_congr fun _ _ => Units.mul_right_eq_zero _
    ⟨rescale a, ⟨h _ (hO _), h _ fun f => and_congr (hO _ f) (by
      show IsNilpotent (((a⁻¹ ^ (0 : ℤ) : Rˣ) : R) * f.coeff 0) ↔ _
      rw [zpow_zero, Units.val_one, one_mul])⟩, h _ (hO _)⟩
  map_one' := Subtype.ext <| AlgEquiv.ext fun f => HahnSeries.ext <| funext fun n => by
    show (((1 : Rˣ) ^ n : Rˣ) : R) * f.coeff n = f.coeff n
    rw [one_zpow, Units.val_one, one_mul]
  map_mul' a b := Subtype.ext <| AlgEquiv.ext fun f => HahnSeries.ext <| funext fun n => by
    show (((a * b) ^ n : Rˣ) : R) * f.coeff n =
      ((a ^ n : Rˣ) : R) * (((b ^ n : Rˣ) : R) * f.coeff n)
    rw [mul_zpow, Units.val_mul, mul_assoc]

namespace AffineGrassmannian

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H] [Algebra k R]

/-- `σ ∈ Aut(D)(R)` acting on `G(R((t)))` by `γ ↦ σ ∘ γ`.
See more: zhu-intro-affine-grassmannians, (1.3.16).
Catalogue: rt-con-aut-action-affine-grassmannian. -/
def discAutLoop (σ : discAut R) : LoopGroup k H R →* LoopGroup k H R :=
  pointsMap k H (algHomOver k (σ : LaurentSeries R ≃ₐ[R] LaurentSeries R).toAlgHom)

/-- The action `Aut(D) × Gr_G → Gr_G`, `σ · γG(O) = (σ ∘ γ)G(O)`, for constant `G` (`σ` preserves
`R[[t]]`, so `G(O)`); through `rotation`, the rotation torus acts.
See more: zhu-intro-affine-grassmannians, (1.3.16).
Catalogue: rt-con-aut-action-affine-grassmannian. -/
instance : MulAction (discAut R) (AffineGrassmannian k H R) where
  smul σ := Quotient.map' (discAutLoop R k H σ) fun a b hab => by
    let ι := LaurentSeries.ofPowerSeriesAlgHom R R
    have hι : Function.Injective ι := HahnSeries.ofPowerSeries_injective
    have hσ : ∀ p, (σ : LaurentSeries R ≃ₐ[R] LaurentSeries R) (ι p) ∈ ι.range := fun p => by
      have h := Set.smul_mem_smul_set (a := (σ : LaurentSeries R ≃ₐ[R] LaurentSeries R))
        (show ι p ∈ orderGE R 0 from fun m hm => by
          show (HahnSeries.ofPowerSeries ℤ R p).coeff m = 0
          rw [PowerSeries.coeff_coe, if_pos hm])
      rw [MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 σ.2).1] at h
      refine ⟨PowerSeries.mk fun m => HahnSeries.coeff (σ.1 (ι p)) m,
        HahnSeries.ext <| funext fun m => ?_⟩
      show (HahnSeries.ofPowerSeries ℤ R _).coeff m = _
      rw [PowerSeries.coeff_coe]
      split_ifs with hm
      · exact (h m hm).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hm)]
    let e := AlgEquiv.ofInjective ι hι
    let τ : PowerSeries R →ₐ[R] PowerSeries R := (e.symm : ι.range →ₐ[R] PowerSeries R).comp
      (((σ : LaurentSeries R ≃ₐ[R] LaurentSeries R).toAlgHom.comp ι).codRestrict ι.range hσ)
    have compat : ∀ p, ι (τ p) = σ.1 (ι p) := fun p =>
      (AlgEquiv.ofInjective_apply ι hι (e.symm ⟨_, hσ p⟩)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨_, hσ p⟩))
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.1 hab
    refine QuotientGroup.leftRel_apply.2 ⟨pointsMap k H (τ.restrictScalars k) c, ?_⟩
    rw [← map_inv, ← map_mul, ← hc]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => compat _))
  one_smul x := Quotient.inductionOn' x fun g => congrArg QuotientGroup.mk
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)))
  mul_smul σ τ x := Quotient.inductionOn' x fun g => congrArg QuotientGroup.mk
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)))

/-- Constant loops `G(R) → G(R((t)))`.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-extended-torus-t-c-t-acting-gr-contracting-subgroup. -/
def constLoop : Points k H R →* LoopGroup k H R :=
  pointsMap k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
    ((Algebra.ofId R (PowerSeries R)).restrictScalars k))

/-- `𝔾_m^rot × G(R)` acting on `Gr_G(R)` by `(z, g) · x = g · rot_z(x)`: rotation fixes constant
loops, so this product sits in `𝔾_m ⋉ LG`, and it contains `T̂ = 𝔾_m × T` (`extendedTorus`).
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-extended-torus-t-c-t-acting-gr-contracting-subgroup. -/
instance : MulAction (Rˣ × Points k H R) (AffineGrassmannian k H R) where
  smul zg x := constLoop R k H zg.2 •
    ((Subgroup.inclusion inf_le_left).comp (rotation R) zg.1 : discAut R) • x
  one_smul x := by
    change constLoop R k H 1 • ((Subgroup.inclusion inf_le_left).comp (rotation R) 1 : discAut R) •
      x = x
    rw [map_one, map_one, one_smul, one_smul]
  mul_smul a b x := by
    have comm : ∀ (σ : discAut R) (g : Points k H R) (y : AffineGrassmannian k H R),
        σ • (constLoop R k H g • y) = constLoop R k H g • σ • y := fun σ g y =>
      Quotient.inductionOn' y fun γ => congrArg QuotientGroup.mk ((map_mul _ _ _).trans
        (congrArg (· * _) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
          σ.1.commutes _)))))
    change constLoop R k H (a.2 * b.2) •
        ((Subgroup.inclusion inf_le_left).comp (rotation R) (a.1 * b.1) : discAut R) • x =
      constLoop R k H a.2 • ((Subgroup.inclusion inf_le_left).comp (rotation R) a.1 : discAut R) •
        constLoop R k H b.2 •
          ((Subgroup.inclusion inf_le_left).comp (rotation R) b.1 : discAut R) • x
    rw [map_mul, map_mul, mul_smul, mul_smul, comm]

/-- The extended torus `T̂ = 𝔾_m^rot × T` of a (maximal) torus `T ⊆ G`, inside `𝔾_m^rot × G(R)`;
it acts on `Gr_G(R)` by restriction of the action above.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-extended-torus-t-c-t-acting-gr-contracting-subgroup. -/
def extendedTorus (T : Subgroup (Points k H R)) : Subgroup (Rˣ × Points k H R) :=
  (⊤ : Subgroup Rˣ).prod T

end AffineGrassmannian

/-- The `R`-points of `X_S = X ×_{𝔸¹} S`, `X = 𝔸² → 𝔸¹`, `(τ₁, τ₂) ↦ τ₁τ₂`, for `S` over `𝔸¹` with
`R`-points `S` and structure map `π : S → R` (`X` itself: `S = R`, `π = id`).
See more: drinfeld-gaitsgory-braden, §2.1.4.
Catalogue: rt-con-anti-diagonal-gm-action-x-s. -/
@[ext] structure HyperbolaFamily {S : Type*} (π : S → R) where
  /-- The coordinate `τ₁`. -/
  τ₁ : R
  /-- The coordinate `τ₂`. -/
  τ₂ : R
  /-- The point of `S`. -/
  s : S
  /-- The defining equation `τ₁τ₂ = π(s)` of the fibre product. -/
  eq : τ₁ * τ₂ = π s

/-- The anti-diagonal `𝔾_m`-action `λ · (τ₁, τ₂) = (λτ₁, λ⁻¹τ₂)` on `X_S` (it preserves `τ₁τ₂`).
See more: drinfeld-gaitsgory-braden, §2.1.4.
Catalogue: rt-con-anti-diagonal-gm-action-x-s. -/
instance {S : Type*} (π : S → R) : MulAction Rˣ (HyperbolaFamily R π) where
  smul a x := ⟨a * x.τ₁, (a⁻¹ : Rˣ) * x.τ₂, x.s, by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul, x.eq]⟩
  one_smul x := HyperbolaFamily.ext
    (by show ((1 : Rˣ) : R) * x.τ₁ = x.τ₁; rw [Units.val_one, one_mul])
    (by show (((1 : Rˣ)⁻¹ : Rˣ) : R) * x.τ₂ = x.τ₂; rw [inv_one, Units.val_one, one_mul]) rfl
  mul_smul a b x := HyperbolaFamily.ext (by
      show ((a * b : Rˣ) : R) * x.τ₁ = a * (b * x.τ₁); rw [Units.val_mul, mul_assoc])
    (by show (((a * b)⁻¹ : Rˣ) : R) * x.τ₂ = ((a⁻¹ : Rˣ) : R) * (((b⁻¹ : Rˣ) : R) * x.τ₂)
        rw [mul_inv, Units.val_mul, mul_assoc]) rfl

end AlgebraicGeometry

namespace LieAlgebra

variable (k : Type*) [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- The degree-`d` part of `𝔤((t))` for the `(L₀ + ρ̌)`-grading, `L₀ = t∂_t`, `ρ̌` acting by `ad h`:
`x t^m` with `[h, x] = jx` has degree `m + j`, so `f` has degree `d` iff each `f_m` lies in the
`ad h`-eigenspace of eigenvalue `d - m`.
The source does not specify a characteristic. Here `k` is a field of characteristic `0`. Over
rings where `ℤ → k` is not injective, the integer degree `d - m` cannot be read off from its
image in `k` (over `ZMod 2` with `h = 0` the degree-0 and degree-2 pieces coincide; over `ℤ`
with `L = ZMod 2` the eigenspace for `2` is all of `L`).
See more: 5.8.1.
Catalogue: rt-not-grading-g. -/
def loopRotationGrading [CharZero k] (h : L) (d : ℤ) : Submodule k (LaurentSeries L) :=
  ⨅ m : ℤ, (Module.End.eigenspace (ad k L h) ((d - m : ℤ) : k)).comap
    (HahnSeries.coeff.linearMap (R := k) m)

end LieAlgebra
