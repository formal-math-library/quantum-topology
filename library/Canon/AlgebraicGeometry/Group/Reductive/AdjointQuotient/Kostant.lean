import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Gradation
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct

namespace AlgebraicGeometry

variable {k : Type*} [CommRing k] {H : Type*} [Group H] {𝔤 : Type*} [AddCommGroup 𝔤]
  [Module k 𝔤] (ρ : Representation k H 𝔤)

/-- The `𝔾ₘ`-weight-`d` part of the coordinate ring `Sym(𝔤)^H` of `C = Spec Sym(𝔤)^H`: the
invariants of degree `d`, on which `λ` acts by `λ^d` (the homotheties `ξ ↦ λ ξ` of `𝔤*`).
Homogeneous generators `p_i` of degree `d_i` identify `C` with `𝔸^I`, `λ` acting by `λ^{d_i}`.
See more: beilinson-drinfeld-hitchin, §2.2.1.
Catalogue: rt-con-chevalley-quotient-adjoint-quotient-lie-algebra. -/
def symInvariantsGrading (d : ℕ) : Submodule k (symInvariants ρ) :=
  (LinearMap.range (SymmetricAlgebra.ι k 𝔤) ^ d).comap (symInvariants ρ).val.toLinearMap

end AlgebraicGeometry

namespace Representation

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
  [Module k V] (ρ : Representation k G V)

/-- The `𝔾ₘ`-weight-`d` part of the coordinate ring `(Sym V*)^G = symInvariants ρ.dual` of the
Chevalley space `a = V // G = ρ.adjointQuotient` (`V = 𝔤`, `ρ = Ad`): invariant polynomial
functions of degree `d`, on which `λ` acts by `λ^d` (`p ↦ p(λ ·)`, from the scaling `x ↦ λ x` of
`𝔤`). An alias of `AlgebraicGeometry.symInvariantsGrading` of the dual representation, as
`adjointQuotient` is of `characteristicVariety`.
See more: agkrrv-restricted-variation, §6.4.7, unnumbered.
Catalogue: rt-con-chevalley-space-lie-algebra. -/
abbrev adjointQuotientGrading (d : ℕ) :
    Submodule k (AlgebraicGeometry.symInvariants (Representation.dual ρ)) :=
  AlgebraicGeometry.symInvariantsGrading (Representation.dual ρ) d

end Representation

namespace LinearMap.BilinForm

variable {k : Type*} [Field k] {V 𝔥 : Type*} [AddCommGroup V] [Module k V] [AddCommGroup 𝔥]
  [Module k 𝔥]

/-- The form on a Cartan `𝔥 ≅ ť*` of `𝔤` induced by `κ̌` on `ᴸ𝔤`: `κ̌|ť` identifies `ť ≅ ť*`,
and `κ_𝔥(x, y) = κ̌(κ̌|ť⁻¹(e x), κ̌|ť⁻¹(e y))` is the inverse form on `ť*` moved along `e`.
See more: frenkel-lectures-langlands-cft, §6.3, p. 69, prose.
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
def dualCartanForm (κ : LinearMap.BilinForm k V) (t : Submodule k V) [FiniteDimensional k t]
    (hκ : (κ.restrict t).Nondegenerate) (e : 𝔥 ≃ₗ[k] Module.Dual k t) :
    LinearMap.BilinForm k 𝔥 :=
  (κ.restrict t).comp (e.trans ((κ.restrict t).toDual hκ).symm).toLinearMap
    (e.trans ((κ.restrict t).toDual hκ).symm).toLinearMap

/-- `κ₀` on `𝔤` is induced by `κ̌` on `ᴸ𝔤`: it is invariant and restricts on the Cartan `𝔥` to
`dualCartanForm κ̌ ť hκ e`. Invariant forms are determined by their restriction to a Cartan, so
`κ₀` is unique when it exists.
See more: frenkel-lectures-langlands-cft, §6.3, p. 69, prose.
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
def IsInducedInvariantForm {L : Type*} [LieRing L] [LieAlgebra k L]
    (κ : LinearMap.BilinForm k V) (t : Submodule k V) [FiniteDimensional k t]
    (hκ : (κ.restrict t).Nondegenerate) (𝔥 : Submodule k L) (e : 𝔥 ≃ₗ[k] Module.Dual k t)
    (κ₀ : LinearMap.BilinForm k L) : Prop :=
  κ₀.lieInvariant L ∧ κ₀.restrict 𝔥 = dualCartanForm κ t hκ e

end LinearMap.BilinForm

namespace LieAlgebra.PrincipalSl2Triple

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (j : PrincipalSl2Triple K L)

/-- `𝔱 = Z_𝔤(h)`, the centraliser of the neutral element `h` of a principal `sl₂`-triple, a
Cartan subalgebra (`h` is regular semisimple).
See more: ginzburg-perverse-loop-group, §1.8, prose.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
def neutralCentralizer : LieSubalgebra K L := centralizer K {j.neutral}

/-- `T = Z_G(𝔱)`, the `g ∈ G` with `Ad g x = x` for all `x ∈ 𝔱`: the Cartan subgroup (maximal
torus) of `G` with Lie algebra `𝔱`.
See more: ginzburg-perverse-loop-group, §1.8, prose.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
def cartanSubgroup {G : Type*} [Group G] (Ad : Representation K G L) : Subgroup G where
  carrier := {g | ∀ x ∈ j.neutralCentralizer, Ad g x = x}
  one_mem' _ _ := by rw [map_one, Module.End.one_apply]
  mul_mem' {a b} ha hb x hx := by rw [map_mul, Module.End.mul_apply, hb x hx, ha x hx]
  inv_mem' {a} ha x hx := by
    conv_lhs => rw [← ha x hx]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end LieAlgebra.PrincipalSl2Triple

namespace LieAlgebra.Sl2Homomorphism

variable {k G L : Type*} [Field k] [Infinite k] [Group G] [LieRing L] [LieAlgebra k L]
  {Ad : Representation k G L} (ϕ : Sl2Homomorphism k G L Ad)

/-- The Slodowy slice `S_e = e + Z_𝔤(f)` through `e = dϕ(E₁₂)`, with `f = dϕ(E₂₁)`, an affine
subspace of `𝔤` transversal to the orbit of `e`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.2.2, unnumbered.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
def slodowySlice : AffineSubspace k L :=
  AffineSubspace.mk' ϕ.nilpotent (LinearMap.ker (ad k L (ϕ.diff (single 1 0 one_ne_zero 1))))

/-- The action `(c, t) · x = t⁻² Ad(c φ(t)) x` of `C̃ = C × 𝔾ₘ` on `𝔤`, through
`i(c, t) = (c φ(t), t⁻¹) ∈ G̃ = G × 𝔾ₘ` (`sliceTorusHom`), for `C` commuting with the image of
`ϕ`. The source's `C` is a maximal torus of that centraliser. It preserves `S_e` when moreover
`Ad c e = e` for `c ∈ C` (automatic for the adjoint action, not implied by `hC` for a group of
points with a representation `Ad`), and contracts `S_e` to `e` as `t → ∞`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.2.2, unnumbered.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
def sliceTorusAction (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) :
    Representation k (C × kˣ) L where
  toFun p := ((p.2⁻¹ : kˣ) : k) ^ 2 • Ad (p.1 * ϕ.cocharacter p.2)
  map_one' := by
    simp only [Prod.snd_one, Prod.fst_one, inv_one, Units.val_one, one_pow, one_smul,
      OneMemClass.coe_one, map_one, one_mul]
  map_mul' p q := by
    have hc : (q.1 : G) * ϕ.cocharacter p.2 = ϕ.cocharacter p.2 * q.1 :=
      hC _ q.1.2 (Matrix.SpecialLinearGroup.diagCocharacter p.2)
    have h : ((p.1 * q.1 : C) : G) * ϕ.cocharacter (p.2 * q.2) =
        (p.1 * ϕ.cocharacter p.2) * (q.1 * ϕ.cocharacter q.2) := by
      rw [Subgroup.coe_mul, map_mul, mul_assoc, ← mul_assoc (q.1 : G), hc]
      simp only [mul_assoc]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [h, map_mul, smul_mul_smul_comm, mul_inv, Units.val_mul, mul_pow]

/-- The morphism `i : C̃ = C × 𝔾ₘ → G̃ = G × 𝔾ₘ`, `i(c, t) = (c φ(t), t⁻¹)`, for `C` commuting
with the image of `ϕ`; `sliceTorusAction` is `t⁻² Ad` of its first component.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.2.2, unnumbered.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
def sliceTorusHom (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) : C × kˣ →* G × kˣ where
  toFun p := (p.1 * ϕ.cocharacter p.2, p.2⁻¹)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, map_one, one_mul, inv_one,
      Prod.mk_one_one]
  map_mul' p q := by
    have hc : (q.1 : G) * ϕ.cocharacter p.2 = ϕ.cocharacter p.2 * q.1 :=
      hC _ q.1.2 (Matrix.SpecialLinearGroup.diagCocharacter p.2)
    refine Prod.ext ?_ (mul_inv _ _)
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, Prod.fst_mul]
    rw [mul_assoc, ← mul_assoc (q.1 : G), hc]
    simp only [mul_assoc]

/-- The element `m = (φ(-1) z, -1) ∈ C̃`, for `z ∈ Z(G)` with `φ(-1) z ∈ C`. It maps to
`(z, -1) ∈ G̃`, so it acts on `𝔤` by `Ad z`, trivially, and the `C̃`-action factors through
`C̃ / ⟨m⟩`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.2.2, unnumbered.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
def sliceKernelElement (C : Subgroup G) (z : G) (hz : ϕ.cocharacter (-1) * z ∈ C) : C × kˣ :=
  (⟨ϕ.cocharacter (-1) * z, hz⟩, -1)

end LieAlgebra.Sl2Homomorphism

namespace Subgroup

variable (k : Type*) [Field k] {G : Type*} [Group G] (H : Subgroup G)

/-- `ϖ : 𝔾ₘ → N(H)/H` is the cocharacter of a `𝔾ₘ`-action `a` on the closed orbit `M₀ ≅ H\G`
commuting with `G`: `a(λ)` is left multiplication by `ϖ(λ)`, `a λ (H g) = H n g` for every
`n ∈ N(H)` representing `ϖ(λ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.4, unnumbered.
Catalogue: rt-con-cocharacter-attached-ggr-action-near-closed-orbit. -/
def IsOrbitCocharacter (a : kˣ →* Equiv.Perm (Quotient (QuotientGroup.rightRel H)))
    (ϖ : kˣ →* normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G))) : Prop :=
  ∀ t (n : normalizer (H : Set G)),
    (n : normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G))) = ϖ t →
      ∀ g : G, a t (Quotient.mk _ g) = Quotient.mk _ (n * g)

end Subgroup

namespace LieAlgebra

variable (K : Type*) [CommRing K] (L : Type*) [LieRing L] [LieAlgebra K L] {B : Type*}
  [CommRing B] [Algebra K B]

/-- The kernel of the coadjoint map at a `B`-point `ξ : Sym 𝔤 → B` of `𝔤*`: the kernel of
`B ⊗ 𝔤 → Hom(𝔤, B)`, `x ↦ (y ↦ ξ⁅x, y⁆)`, i.e. the `x` with `ad*_x ξ = 0`, a Lie subalgebra of
`B ⊗ 𝔤`. At a field-valued point this is the stabiliser of `ξ` under the coadjoint action. It is
the kernel sheaf on all of `𝔤*`; the source's `z` is its restriction to `(𝔤*)^reg`
(`centralizerSheafSections`).
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
def coadjointKernel (ξ : SymmetricAlgebra K L →ₐ[K] B) : LieSubalgebra B (B ⊗[K] L) where
  toSubmodule := LinearMap.ker (LinearMap.liftBaseChange B
    (LinearMap.llcomp K L L B (ξ.toLinearMap ∘ₗ SymmetricAlgebra.ι K L) ∘ₗ
      (ad K L : L →ₗ[K] Module.End K L)))
  lie_mem' {x y} hx hy := by
    set Φ := LinearMap.liftBaseChange B
      (LinearMap.llcomp K L L B (ξ.toLinearMap ∘ₗ SymmetricAlgebra.ι K L) ∘ₗ
        (ad K L : L →ₗ[K] Module.End K L))
    set ξB := LinearMap.liftBaseChange B (ξ.toLinearMap ∘ₗ SymmetricAlgebra.ι K L)
    have hΦ (z : B ⊗[K] L) (w : L) : Φ z w = ξB ⁅z, (1 : B) ⊗ₜ w⁆ := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply, zero_lie]
      | tmul b v =>
        simp only [Φ, ξB, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.llcomp_apply, ExtendScalars.bracket_tmul, mul_one,
          AlgHom.toLinearMap_apply]
        rfl
      | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_lie, h₁, h₂]
    have hker (z : B ⊗[K] L) (hz : Φ z = 0) (u : B ⊗[K] L) : ξB ⁅z, u⁆ = 0 := by
      induction u using TensorProduct.induction_on with
      | zero => simp only [lie_zero, map_zero]
      | tmul b w =>
        rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul', lie_smul, map_smul, ← hΦ, hz,
          LinearMap.zero_apply, smul_zero]
      | add u₁ u₂ h₁ h₂ => rw [lie_add, map_add, h₁, h₂, add_zero]
    change Φ x = 0 at hx
    change Φ y = 0 at hy
    change Φ ⁅x, y⁆ = 0
    refine LinearMap.ext fun w => ?_
    rw [hΦ, lie_lie, map_sub, hker x hx, hker y hy, sub_zero, LinearMap.zero_apply]

/-- A field-valued point `ξ : Sym 𝔤 → F` of `𝔤*` is regular: its coadjoint stabiliser has the
least dimension among the `F`-points of `𝔤*` (for `𝔤` finite-dimensional; in the style of
`IsPrincipalNilpotent`). For `𝔤` semisimple this least dimension is `rk 𝔤`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
def IsCoadjointRegular {F : Type*} [Field F] [Algebra K F] (ξ : SymmetricAlgebra K L →ₐ[K] F) :
    Prop :=
  ∀ η : SymmetricAlgebra K L →ₐ[K] F,
    Module.finrank F (coadjointKernel K L ξ).toSubmodule ≤
      Module.finrank F (coadjointKernel K L η).toSubmodule

/-- A `B`-point `ξ : Sym 𝔤 → B` of `𝔤*` lands in the regular locus `(𝔤*)^reg`: at every prime
`Q` of `B` the point `Sym 𝔤 → B → κ(Q)` is regular.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
def IsCoadjointRegularPoint (ξ : SymmetricAlgebra K L →ₐ[K] B) : Prop :=
  ∀ Q : PrimeSpectrum B,
    IsCoadjointRegular K L ((IsScalarTower.toAlgHom K B Q.asIdeal.ResidueField).comp ξ)

/-- The sections of the centraliser sheaf `z ⊂ 𝔤 ⊗ O` on `(𝔤*)^reg` at a `B`-point
`ξ : Sym 𝔤 → B` of the regular locus: the coadjoint kernel `{x ∈ B ⊗ 𝔤 | ad*_x ξ = 0}`, a Lie
subalgebra of `B ⊗ 𝔤` (commutative for `𝔤` semisimple). At a field-valued point this is the
stabiliser of `ξ` under the coadjoint action.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
def centralizerSheafSections
    (ξ : {ξ : SymmetricAlgebra K L →ₐ[K] B // IsCoadjointRegularPoint K L ξ}) :
    LieSubalgebra B (B ⊗[K] L) :=
  coadjointKernel K L ξ.1

end LieAlgebra
