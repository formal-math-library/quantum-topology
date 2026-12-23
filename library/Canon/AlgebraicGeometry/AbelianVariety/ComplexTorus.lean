import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

universe u

open CategoryTheory

namespace Submodule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subgroup `L` of a real vector space `V` is a *lattice* if `L = ℤe₁ + ⋯ + ℤe_r` for vectors
`e₁, …, e_r` linearly independent over `ℝ` (`r = 0` allowed: `0` is a lattice). This is not
Mathlib's `Submodule.IsLattice ℝ L` (finitely generated and spanning), which admits `ℤ + ℤ√2`.
See more: Sharifi, Algebraic Number Theory, Definitions 4.1.1, 4.1.2; Edixhoven, van der Geer, Moonen,
Abelian Varieties (preliminary version).
See more: Sharifi, Algebraic Number Theory, Definitions 4.1.1 and 4.1.2.
Catalogue: nt-def-lattice-in-a-real-vector-space. -/
def IsRealLattice (L : Submodule ℤ V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), LinearIndependent ℝ e ∧ span ℤ (Set.range e) = L

/-- A lattice `L` in a real vector space `V` is *full* if it spans `V` over `ℝ` (`r = dim_ℝ V`).
See more: Sharifi, Algebraic Number Theory, Definitions 4.1.1, 4.1.2; Edixhoven, van der Geer, Moonen,
Abelian Varieties (preliminary version).
See more: Sharifi, Algebraic Number Theory, Definitions 4.1.1 and 4.1.2.
Catalogue: nt-def-lattice-in-a-real-vector-space. -/
def IsFullRealLattice (L : Submodule ℤ V) : Prop :=
  L.IsRealLattice ∧ span ℝ (L : Set V) = ⊤

end Submodule

/-- A *complex torus* `X = V/L`: a finite-dimensional complex vector space `V` (with a norm, to
carry its topology) and a full lattice `L` in the underlying real space. `V = 0` gives the
one-point torus.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (1.11); Ribet,
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), 9.2; Genestier, Ngô,
Lectures on Shimura varieties, 1.1.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties, p. 317,
prose.
See more: Milne, Introduction to Shimura varieties, p. 71, prose and footnote 49.
See more: Milne, Introduction to Shimura varieties, p. 71, prose.
Catalogue: nt-def-complex-torus. -/
structure ComplexTorus : Type (u + 1) where
  /-- The complex vector space `V` covering the torus. -/
  V : Type u
  [normedAddCommGroup : NormedAddCommGroup V]
  [normedSpace : NormedSpace ℂ V]
  [finiteDimensional : FiniteDimensional ℂ V]
  /-- The lattice `L`. -/
  L : Submodule ℤ V
  /-- `L` is a full lattice in `V` viewed as a real vector space. -/
  isFull : L.IsFullRealLattice

namespace ComplexTorus

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

/-- The points of the complex torus `X = V/L`: the quotient group, with the quotient topology.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (1.11); Ribet,
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), 9.2; Genestier, Ngô,
Lectures on Shimura varieties, 1.1.
Catalogue: nt-def-complex-torus. -/
abbrev Carrier (X : ComplexTorus.{u}) : Type u := X.V ⧸ X.L.toAddSubgroup

/-- A complex torus `X = V/L` is used as the type of its points, the quotient group `V ⧸ L`.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (1.11); Ribet,
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), 9.2; Genestier, Ngô,
Lectures on Shimura varieties, 1.1.
Catalogue: nt-def-complex-torus. -/
instance : CoeSort ComplexTorus.{u} (Type u) := ⟨Carrier⟩

/-- A morphism `X → Y` of complex tori: a map of the quotients induced by a `ℂ`-linear map
`α : V → V'` with `α(L) ⊆ L'`, i.e. `f (v + L) = α v + L'`.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-con-category-of-polarizable-complex-tori. -/
@[ext]
structure Hom (X Y : ComplexTorus.{u}) where
  /-- The underlying map `V/L → V'/L'`. -/
  toFun : X → Y
  /-- `toFun` is induced by a `ℂ`-linear map carrying `L` into `L'`. -/
  exists_linear : ∃ α : X.V →ₗ[ℂ] Y.V, (∀ v ∈ X.L, α v ∈ Y.L) ∧
    ∀ v : X.V, toFun (QuotientAddGroup.mk v) = QuotientAddGroup.mk (α v)

/-- Complex tori with the induced maps form a category; composition is composition of maps.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-con-category-of-polarizable-complex-tori. -/
instance : Category ComplexTorus.{u} where
  Hom := Hom
  id X := ⟨id, LinearMap.id, fun _ hv => hv, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by
    obtain ⟨α, hα, hf⟩ := f.exists_linear
    obtain ⟨β, hβ, hg⟩ := g.exists_linear
    exact ⟨β ∘ₗ α, fun v hv => hβ _ (hα v hv), fun v => by
      simp only [Function.comp_apply, hf, hg, LinearMap.comp_apply]⟩⟩

/-- A complex torus `V/L` is *polarizable* if it has a Riemann form: an alternating `ℝ`-bilinear
`E` on `V`, integral on `L × L`, with `E(iu, iv) = E(u, v)` and `E(iu, u) > 0` for `u ≠ 0` (so
`H(u, v) = E(iu, v) + iE(u, v)` is positive Hermitian). Sources putting `E(u, iu) > 0` define the
same class (replace `E` by `-E`).
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-con-category-of-polarizable-complex-tori. -/
def IsPolarizable (X : ComplexTorus.{u}) : Prop :=
  ∃ E : X.V →ₗ[ℝ] X.V →ₗ[ℝ] ℝ, (∀ v, E v v = 0) ∧ (∀ u ∈ X.L, ∀ v ∈ X.L, ∃ n : ℤ, E u v = n) ∧
    (∀ u v, E (Complex.I • u) (Complex.I • v) = E u v) ∧ ∀ u, u ≠ 0 → 0 < E (Complex.I • u) u

/-- A homomorphism `f : X → Y` of complex tori is an *isogeny* if it is surjective with finite
kernel; stated for all complex tori, it applies to polarizable ones through `f.hom`.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-def-isogeny-2. -/
def IsIsogeny {X Y : ComplexTorus.{u}} (f : X ⟶ Y) : Prop :=
  Function.Surjective (Hom.toFun f) ∧ {x : X | Hom.toFun f x = 0}.Finite

/-- The *degree* of a homomorphism of complex tori: the order of its kernel (`0` if infinite).
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-def-isogeny-2. -/
noncomputable def degree {X Y : ComplexTorus.{u}} (f : X ⟶ Y) : ℕ :=
  Nat.card {x : X // Hom.toFun f x = 0}

/-- Complex tori `X` and `Y` are *isogenous* if there is an isogeny `X → Y`.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-def-isogenous. -/
def Isogenous (X Y : ComplexTorus.{u}) : Prop :=
  ∃ f : X ⟶ Y, IsIsogeny f

section ConjDual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The conjugate-linear functional `v ↦ -μ(iv) + iμ(v)` on `V` whose imaginary part is a given
`ℝ`-linear `μ : V → ℝ` (continuous, as `V` is finite-dimensional).
See more: Genestier, Ngô, Lectures on Shimura varieties; Ribet, Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 9.4.3 (construction of the dual torus).
Catalogue: nt-def-dual-abelian-variety-dual-torus. -/
noncomputable def Aux.conjDualOfIm (μ : Module.Dual ℝ V) : V →L⋆[ℂ] ℂ where
  toFun v := ((-μ (Complex.I • v) : ℝ) : ℂ) + ((μ v : ℝ) : ℂ) * Complex.I
  map_add' u v := by
    simp only [smul_add, map_add, neg_add, Complex.ofReal_add, add_mul]
    ring
  map_smul' a v := by
    have ha : a • v = a.re • v + a.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im a]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hI : Complex.I • a • v = a.re • (Complex.I • v) - a.im • v := by
      rw [ha, smul_add, smul_comm Complex.I a.re, smul_comm Complex.I a.im, smul_smul,
        Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
    rw [hI, ha]
    generalize Complex.I • v = w
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im] <;> ring
  cont := by
    have hμ : Continuous μ := LinearMap.continuous_of_finiteDimensional μ
    fun_prop

/-- `f ↦ Im ∘ f` is an `ℝ`-linear isomorphism from the conjugate-linear functionals on `V` to
`Hom_ℝ(V, ℝ)`; the inverse is `μ ↦ (v ↦ -μ(iv) + iμ(v))`.
See more: Genestier, Ngô, Lectures on Shimura varieties; Ribet, Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 9.4.3 (construction of the dual torus).
Catalogue: nt-def-dual-abelian-variety-dual-torus. -/
noncomputable def Aux.conjDualEquiv : (V →L⋆[ℂ] ℂ) ≃ₗ[ℝ] Module.Dual ℝ V where
  toFun f :=
    { toFun v := (f v).im
      map_add' u v := by simp only [map_add, Complex.add_im]
      map_smul' r v := by
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.im_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] }
  map_add' f g := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, add_apply, Complex.add_im,
      LinearMap.add_apply]
  map_smul' r f := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply,
      Complex.smul_im, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
  invFun := Aux.conjDualOfIm
  left_inv f := by
    ext v
    apply Complex.ext
    · show ((-(f (Complex.I • v)).im : ℝ) + ((f v).im : ℂ) * Complex.I).re = (f v).re
      rw [map_smulₛₗ, Complex.conj_I, smul_eq_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
      ring
    · show ((-(f (Complex.I • v)).im : ℝ) + ((f v).im : ℂ) * Complex.I).im = (f v).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
  right_inv μ := by
    ext v
    show (((-μ (Complex.I • v) : ℝ) : ℂ) + ((μ v : ℝ) : ℂ) * Complex.I).im = μ v
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring

end ConjDual

/-- The dual lattice `L^∨ = {f ∈ V^∨ : Im f(L) ⊆ ℤ}` in the space `V^∨` of conjugate-linear
functionals `f : V → ℂ` (`f(αv) = ᾱ f(v)`), a complex vector space with `(αf)(v) = α f(v)`.
`V^∨` is `V →L⋆[ℂ] ℂ`, normed by the operator norm; since `V` is finite-dimensional every
conjugate-linear functional is continuous, so this is all of Milne's `V^∨`.
See more: Genestier, Ngô, Lectures on Shimura varieties; Ribet, Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 9.4.3 (construction of the dual torus).
Catalogue: nt-def-dual-abelian-variety-dual-torus. -/
def dualLattice (X : ComplexTorus.{u}) : Submodule ℤ (X.V →L⋆[ℂ] ℂ) where
  carrier := {f | ∀ v ∈ X.L, ∃ n : ℤ, (f v).im = n}
  add_mem' {f g} hf hg v hv := by
    obtain ⟨a, ha⟩ := hf v hv
    obtain ⟨b, hb⟩ := hg v hv
    exact ⟨a + b, by simp only [add_apply, Complex.add_im, ha, hb,
      Int.cast_add]⟩
  zero_mem' _ _ := ⟨0, by simp only [zero_apply, Complex.zero_im,
    Int.cast_zero]⟩
  smul_mem' c f hf v hv := by
    obtain ⟨a, ha⟩ := hf v hv
    exact ⟨c * a, by simp only [FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, ha, zero_mul, add_zero,
      Int.cast_mul]⟩

/-- The *dual torus* `X^∨ = V^∨/L^∨` of `X = V/L`, bundled as a complex torus: `V^∨` is the space
of conjugate-linear functionals `V → ℂ` with the operator norm (finite-dimensional, as it is
`ℝ`-isomorphic to `Hom_ℝ(V, ℝ)`), and `L^∨` is the dual lattice. `L^∨` is full (`X.dual.isFull`):
if `e₁, …, e_r` is a `ℤ`-basis of `L` (an `ℝ`-basis of `V`), then the `f_j ∈ V^∨` with
`Im f_j = e_j^*` form a `ℤ`-basis of `L^∨` and an `ℝ`-basis of `V^∨`.
See more: Genestier, Ngô, Lectures on Shimura varieties; Ribet, Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 9.4.3 (construction of the dual torus).
Catalogue: nt-def-dual-abelian-variety-dual-torus. -/
noncomputable abbrev dual (X : ComplexTorus.{u}) : ComplexTorus.{u} where
  V := X.V →L⋆[ℂ] ℂ
  finiteDimensional := by
    have : FiniteDimensional ℝ (X.V →L⋆[ℂ] ℂ) := Aux.conjDualEquiv.symm.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
  L := X.dualLattice
  isFull := by
    obtain ⟨⟨r, e, he, hL⟩, hspan⟩ := X.isFull
    rw [← hL, Submodule.span_span_of_tower] at hspan
    let b := Module.Basis.mk he hspan.ge
    have hb : Submodule.span ℤ (Set.range b) = X.L := by rw [Module.Basis.coe_mk, hL]
    let B := b.dualBasis.map Aux.conjDualEquiv.symm
    have hB : ∀ j v, (B j v).im = b.coord j v := fun j v => by
      rw [← Module.Basis.coe_dualBasis]
      exact LinearMap.congr_fun (Aux.conjDualEquiv.apply_symm_apply (b.dualBasis j)) v
    have key : Submodule.span ℤ (Set.range B) = X.dualLattice := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩ v hv
        rw [← hb] at hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          refine ⟨if i = j then 1 else 0, ?_⟩
          rw [hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
        | zero => exact ⟨0, by rw [map_zero, Complex.zero_im, Int.cast_zero]⟩
        | add x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨c, hc⟩ := hy
          exact ⟨a + c, by rw [map_add, Complex.add_im, ha, hc, Int.cast_add]⟩
        | smul n x _ hx =>
          obtain ⟨a, ha⟩ := hx
          refine ⟨n * a, ?_⟩
          rw [map_zsmul, zsmul_eq_mul, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            ha, zero_mul, add_zero, Int.cast_mul]
      · intro f hf
        rw [← B.sum_repr f]
        refine Submodule.sum_mem _ fun j _ => ?_
        obtain ⟨n, hn⟩ := hf (b j) (hb ▸ Submodule.subset_span ⟨j, rfl⟩)
        have hrepr : B.repr f j = n := by
          rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
            Module.Basis.dualBasis_repr]
          exact hn
        rw [hrepr, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ n (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨⟨r, B, B.linearIndependent, key⟩, ?_⟩
    rw [← key, Submodule.span_span_of_tower, B.span_eq]

/-- The points of the dual torus `X^∨ = V^∨/L^∨`, the carrier of `X.dual`.
See more: Genestier, Ngô, Lectures on Shimura varieties; Ribet, Stein, Modular Forms, Hecke Operators,
and Modular Abelian Varieties (2003), 9.4.3 (construction of the dual torus).
Catalogue: nt-def-dual-abelian-variety-dual-torus. -/
abbrev Dual (X : ComplexTorus.{u}) : Type u := X.dual

/-- The *Weil pairing* `X_m × (X^∨)_m → ℤ/mℤ`: for `x = v + L` with `mv ∈ L` and `y = f + L^∨`
with `mf ∈ L^∨`, `e_m(x, y) = Im((mf)(mv)) = m² Im f(v) mod m`, independent of the lifts. It is
the reduction mod `m` of `L × L^∨ → ℤ, (v, f) ↦ Im f(v)` through `X_m ≅ m⁻¹L/L`. For `m = 0`
(usually excluded) it is `0`.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version).
Catalogue: nt-def-weil-pairing. -/
noncomputable def weilPairing (X : ComplexTorus.{u}) (m : ℕ) (x : {x : X // m • x = 0})
    (y : {y : X.Dual // m • y = 0}) : ZMod m :=
  (round ((m : ℝ) ^ 2 * (y.1.out x.1.out).im) : ZMod m)

/-- The subtorus `W/(L ∩ W)` of `X = V/L` cut out by a complex subspace `W` in which `L ∩ W` is
a full lattice.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 9.3.10; Lemma 9.3.6, proof of Theorem 9.3.8; Poonen, Lectures on rational points on
curves.
Catalogue: nt-def-simple-abelian-variety-2. -/
noncomputable def subtorus (X : ComplexTorus.{u}) (W : Submodule ℂ X.V)
    (hW : (X.L.comap W.subtype.toAddMonoidHom.toIntLinearMap).IsFullRealLattice) :
    ComplexTorus.{u} :=
  ⟨W, X.L.comap W.subtype.toAddMonoidHom.toIntLinearMap, hW⟩

/-- A complex torus is *simple* if it is polarizable, nonzero, and has no polarizable subtorus
other than `0` and itself. Nonzero is imposed, as for simple abelian varieties.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 9.3.10; Lemma 9.3.6, proof of Theorem 9.3.8; Poonen, Lectures on rational points on
curves.
Catalogue: nt-def-simple-abelian-variety-2. -/
def IsSimple (X : ComplexTorus.{u}) : Prop :=
  X.IsPolarizable ∧ Nontrivial X.V ∧ ∀ (W : Submodule ℂ X.V)
    (hW : (X.L.comap W.subtype.toAddMonoidHom.toIntLinearMap).IsFullRealLattice),
      (X.subtorus W hW).IsPolarizable → W = ⊥ ∨ W = ⊤

end ComplexTorus

/-- The category of polarizable complex tori: the full subcategory of complex tori on the
polarizable ones (morphisms: maps induced by `ℂ`-linear `α` with `α(L) ⊆ L'`).
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), §9.2.1;
Definitions 9.2.5, 9.3.3; Proposition 9.3.2.
Catalogue: nt-con-category-of-polarizable-complex-tori. -/
abbrev PolarizableComplexTorus : Type (u + 1) :=
  ObjectProperty.FullSubcategory ComplexTorus.IsPolarizable.{u}
