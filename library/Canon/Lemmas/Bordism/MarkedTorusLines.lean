/-
Wall's triple index of three lines spanned by integral classes, and the torus marked at the
origin with the identity and the Dehn twist between its Lagrangian subgroups.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.LinearAlgebra.WallTripleIndexLines
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Three lines of integral classes, and the torus marked at the origin

The correction term of the composition of morphisms of marked surfaces is Wall's triple index
of the real spans of three subgroups of the first integral cohomology, for the real-bilinear
extension of the cup product pairing.  This file computes it for three cyclic subgroups, and
sets up the torus `ℝ² / ℤ²` marked at the origin as a place to evaluate it.

## Main definitions

* `BordismB.MarkedSurface.originTorus hL`: the torus marked at the origin with the ray of
  `∂/∂x` and the Lagrangian subgroup `L`; `originTorusOne`, `originTorusTwo` and `originTorusSum`
  carry the subgroups `ℤ a`, `ℤ b` and `ℤ (a + b)` spanned by the winding classes.
* `BordismB.MarkedSurface.originTorusRefl hL hL'`, `originTorusDehnTwist hL hL'`: the identity
  and the Dehn twist `(x, y) ↦ (x + y, y)`, as diffeomorphisms of marked surfaces between two
  such tori.

## Main results

* `LinearMap.BilinForm.wallTripleIndex_baseChange_span_singleton`: for `x + y + z = 0`, the
  triple index of the real spans of `ℤ x`, `ℤ y` and `ℤ z` is the sign of the pairing of `x`
  and `y`.
* `BordismB.wallTripleIndex_baseChange_flatTorus`: on the torus, for three classes in general
  position, it is the sign of `[x, y] [y, z] [z, x]`.
* `BordismB.MarkedSurface.Morphism.MarkedDiffeo.comap_map_span_singleton`: the subgroup of the
  classes whose pull-back lies in `ℤ v` is `ℤ u`, when `u` pulls back to `v`.
-/

open scoped TensorProduct

namespace Submodule

variable {M : Type*} [AddCommGroup M]

/-- The real span of the subgroup spanned by `u` is the line of `1 ⊗ u`. -/
theorem baseChange_real_span_singleton (u : M) :
    (Submodule.span ℤ {u}).baseChange ℝ = ℝ ∙ ((1 : ℝ) ⊗ₜ[ℤ] u) := by
  rw [Submodule.baseChange_span, Set.image_singleton]
  rfl

/-- The real span of a cyclic subgroup does not change when the generator is multiplied by an
integer which is not zero. -/
theorem baseChange_real_span_singleton_zsmul {n : ℤ} (hn : n ≠ 0) (u : M) :
    (Submodule.span ℤ {n • u}).baseChange ℝ = (Submodule.span ℤ {u}).baseChange ℝ := by
  rw [baseChange_real_span_singleton, baseChange_real_span_singleton, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul ℝ n]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hn)) _

end Submodule

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] (β : LinearMap.BilinForm ℤ M)

/-- **Wall's triple index of three lines of integral classes.**  For `x + y + z = 0`, Wall's
triple index, for the real-bilinear extension of the integral form `β`, of the real spans of
the subgroups spanned by `x`, `y` and `z` is the sign of `β(x, y)`. -/
theorem wallTripleIndex_baseChange_span_singleton {x y z : M} (h : x + y + z = 0)
    {A B C : Submodule ℝ (ℝ ⊗[ℤ] M)} (eA : A = (Submodule.span ℤ {x}).baseChange ℝ)
    (eB : B = (Submodule.span ℤ {y}).baseChange ℝ)
    (eC : C = (Submodule.span ℤ {z}).baseChange ℝ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, β.baseChange ℝ a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, β.baseChange ℝ a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, β.baseChange ℝ a b = 0) :
    wallTripleIndex (β.baseChange ℝ) hA hB hC = SignType.sign (β x y) := by
  rw [Submodule.baseChange_real_span_singleton] at eA eB eC
  subst eA eB eC
  have h0 : (1 : ℝ) ⊗ₜ[ℤ] x + (1 : ℝ) ⊗ₜ[ℤ] y + (1 : ℝ) ⊗ₜ[ℤ] z = (0 : ℝ ⊗[ℤ] M) := by
    rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, h, TensorProduct.tmul_zero]
  rw [wallTripleIndex_lines h0, LinearMap.BilinForm.baseChange_tmul, one_mul, zsmul_eq_mul,
    mul_one, sign_intCast]

/-- **Three lines in general position.**  If `p x + q y + r z = 0` with integers `p`, `q`, `r`
which are not zero, Wall's triple index of the real spans of the subgroups spanned by `x`, `y`
and `z` is the sign of `p q β(x, y)`. -/
theorem wallTripleIndex_baseChange_span_singleton_of_zsmul {x y z : M} {p q r : ℤ} (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (h : p • x + q • y + r • z = 0)
    {A B C : Submodule ℝ (ℝ ⊗[ℤ] M)} (eA : A = (Submodule.span ℤ {x}).baseChange ℝ)
    (eB : B = (Submodule.span ℤ {y}).baseChange ℝ)
    (eC : C = (Submodule.span ℤ {z}).baseChange ℝ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, β.baseChange ℝ a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, β.baseChange ℝ a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, β.baseChange ℝ a b = 0) :
    wallTripleIndex (β.baseChange ℝ) hA hB hC = SignType.sign (p * q * β x y) := by
  have e : β (p • x) (q • y) = p * q * β x y := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [wallTripleIndex_baseChange_span_singleton β h
    (eA.trans (Submodule.baseChange_real_span_singleton_zsmul hp x).symm)
    (eB.trans (Submodule.baseChange_real_span_singleton_zsmul hq y).symm)
    (eC.trans (Submodule.baseChange_real_span_singleton_zsmul hr z).symm) hA hB hC, e]

end LinearMap.BilinForm

namespace BordismB

open scoped Manifold ContDiff
open AlgebraicTopology Manifold.FlatTorus LinearMap.BilinForm

section Torus

/-- The cup product pairing of the classes `m a + n b` and `m' a + n' b` of the torus, for the
winding classes `a` and `b`, is `m n' - n m'`. -/
theorem periodForm_smul_add_smul (m n m' n' : ℤ) :
    periodForm ℤ (m • windingClassOne ℤ + n • windingClassTwo ℤ)
      (m' • windingClassOne ℤ + n' • windingClassTwo ℤ) = m * n' - n * m' := by
  rw [periodForm_apply]
  simp only [map_add, map_zsmul, periodOne_windingClassOne, periodTwo_windingClassOne,
    periodOne_windingClassTwo, periodTwo_windingClassTwo, smul_eq_mul]
  ring

/-- The Dehn twist pulls the class `m a + n b` back to `m a + (m + n) b`. -/
theorem map_dehnTwist_smul_add_smul (m n : ℤ) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨dehnTwist, dehnTwist.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      m • windingClassOne ℤ + (m + n) • windingClassTwo ℤ := by
  rw [map_add, map_zsmul, map_zsmul, map_dehnTwist_windingClassOne,
    map_dehnTwist_windingClassTwo, zsmul_add, add_zsmul, add_assoc]

/-- The subgroup spanned by the sum of the two winding classes of the torus is a Lagrangian
subgroup. -/
theorem isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo :
    flatTorus.IsCupLagrangian
      (Submodule.span ℤ {windingClassOne ℤ + windingClassTwo ℤ}) :=
  isIntegralLagrangian_flatTorus_span_singleton (by
    rw [map_add, map_add, periodOne_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassOne, periodTwo_windingClassTwo, add_zero, zero_add]
    exact isCoprime_one_left)

/-- **Three lines of the torus, in general position.**  For three classes `x`, `y`, `z` of the
torus, write `[v, w] = p₁(v) p₂(w) - p₂(v) p₁(w)` for the period form, which is its cup product
pairing.  If `[x, y]`, `[y, z]` and `[z, x]` are not zero, Wall's triple index, for the
real-bilinear extension of a cup product pairing of the torus, of the real spans of the
subgroups spanned by `x`, `y` and `z` is the sign of `[x, y] [y, z] [z, x]`: the classes
`[y, z] x`, `[z, x] y` and `[x, y] z` add up to zero. -/
theorem wallTripleIndex_baseChange_flatTorus
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hβ : flatTorus.IsCupPairing (p := 1) (q := 1) ℤ β)
    {x y z : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (hxy : periodForm ℤ x y ≠ 0) (hyz : periodForm ℤ y z ≠ 0) (hzx : periodForm ℤ z x ≠ 0)
    {A B C : Submodule ℝ (ℝ ⊗[ℤ] singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (eA : A = (Submodule.span ℤ {x}).baseChange ℝ)
    (eB : B = (Submodule.span ℤ {y}).baseChange ℝ)
    (eC : C = (Submodule.span ℤ {z}).baseChange ℝ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, β.baseChange ℝ a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, β.baseChange ℝ a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, β.baseChange ℝ a b = 0) :
    wallTripleIndex (β.baseChange ℝ) hA hB hC =
      SignType.sign (periodForm ℤ x y * periodForm ℤ y z * periodForm ℤ z x) := by
  obtain rfl : β = periodForm ℤ :=
    ClosedOrientedManifold.IsCupPairing.eq (M := flatTorus) (k := 1) hβ
      (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)
  have h0 : periodForm ℤ y z • x + periodForm ℤ z x • y + periodForm ℤ x y • z = 0 := by
    refine eq_of_periodOne_eq_of_periodTwo_eq ℤ ?_ ?_
    · simp only [map_add, map_zsmul, map_zero, smul_eq_mul, periodForm_apply]
      ring
    · simp only [map_add, map_zsmul, map_zero, smul_eq_mul, periodForm_apply]
      ring
  refine (wallTripleIndex_baseChange_span_singleton_of_zsmul (periodForm ℤ) hyz hzx hxy h0 eA eB
    eC hA hB hC).trans (congrArg (fun n : ℤ => ((SignType.sign n : SignType) : ℤ))
      (mul_rotate (periodForm ℤ x y) (periodForm ℤ y z) (periodForm ℤ z x)).symm)

end Torus

namespace MarkedSurface

variable {S₁ S₂ : MarkedSurface}
  {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- The pull-back along a diffeomorphism of marked surfaces is injective on the first
cohomology. -/
theorem Morphism.MarkedDiffeo.map_injective (f : Morphism.MarkedDiffeo S₁ S₂) :
    Function.Injective (singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))) :=
  singularCohomologyB.map_injective_of_comp_eq_id ℤ ℤ 1
    (j := (⟨f.1.symm, f.1.symm.continuous⟩ : C(S₂.surface.carrier, S₁.surface.carrier)))
    (ContinuousMap.ext fun x => f.1.apply_symm_apply x)

/-- If the class `u` pulls back to `v` along a diffeomorphism of marked surfaces, the classes
whose pull-back lies in the subgroup spanned by `v` are those of the subgroup spanned by `u`. -/
theorem Morphism.MarkedDiffeo.comap_map_span_singleton (f : Morphism.MarkedDiffeo S₁ S₂)
    {u : singularCohomologyB ℤ S₂.surface.carrier ℤ 1}
    {v : singularCohomologyB ℤ S₁.surface.carrier ℤ 1}
    (h : singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) u = v) :
    (Submodule.span ℤ {v}).comap (singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))) =
      Submodule.span ℤ {u} := by
  ext a
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, f.map_injective ((map_smul _ n u).trans ((congrArg (n • ·) h).trans hn))⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, ((map_smul _ n u).trans (congrArg (n • ·) h)).symm⟩

/-- The torus `ℝ² / ℤ²` marked at the origin with the ray of `∂/∂x`, with the Lagrangian
subgroup `L`. -/
noncomputable abbrev originTorus (hL : flatTorus.IsCupLagrangian L) : MarkedSurface :=
  markedTorus {proj 0} single_zero_one_ne_zero hL

/-- The torus marked at the origin with the Lagrangian subgroup `ℤ a` spanned by the first
winding class. -/
noncomputable abbrev originTorusOne : MarkedSurface :=
  originTorus isIntegralLagrangian_flatTorus_span_windingClassOne

/-- The torus marked at the origin with the Lagrangian subgroup `ℤ b` spanned by the second
winding class. -/
noncomputable abbrev originTorusTwo : MarkedSurface :=
  originTorus isIntegralLagrangian_flatTorus_span_windingClassTwo

/-- The torus marked at the origin with the Lagrangian subgroup `ℤ (a + b)` spanned by the sum
of the two winding classes. -/
noncomputable abbrev originTorusSum : MarkedSurface :=
  originTorus isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo

/-- The identity of the torus, as a diffeomorphism of marked surfaces between the tori marked
at the origin with the ray of `∂/∂x` which carry any two Lagrangian subgroups. -/
noncomputable def originTorusRefl (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    Morphism.MarkedDiffeo (originTorus hL) (originTorus hL') :=
  ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞,
    (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
      ⟨(Manifold.FlatTorus.orientation 2).preserves_diffeomorph_refl, Set.image_id _,
        fun p _ => by
          have h : mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) p
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
            change mfderiv (𝓡 2) (𝓡 2) id p _ = _
            rw [mfderiv_id]
            rfl
          rw [h]
          exact SameRay.refl _⟩⟩

/-- The Dehn twist `(x, y) ↦ (x + y, y)` of the torus, as a diffeomorphism of marked surfaces
between the tori marked at the origin with the ray of `∂/∂x` which carry any two Lagrangian
subgroups: it fixes the origin and its differential fixes `∂/∂x`. -/
noncomputable def originTorusDehnTwist (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    Morphism.MarkedDiffeo (originTorus hL) (originTorus hL') :=
  ⟨dehnTwist, (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
    ⟨preserves_dehnTwist, by
      rw [Finset.coe_singleton, Set.image_singleton, dehnTwist_proj_zero], fun p _ => by
      rw [mfderiv_dehnTwist_single]
      exact SameRay.refl _⟩⟩

/-- The identity pulls every class back to itself. -/
theorem map_originTorusRefl (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L')
    (u : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1) :
    singularCohomologyB.map ℤ ℤ 1
      (⟨(originTorusRefl hL hL').1, (originTorusRefl hL hL').1.continuous⟩ :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) u = u := by
  change singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id (Manifold.FlatTorus 2)) u = u
  rw [singularCohomologyB.map_id]
  rfl

end MarkedSurface

end BordismB
