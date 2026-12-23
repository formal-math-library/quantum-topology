import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

universe u

/-- `E : ⋀²V → ℂ` is a Riemann form for the lattice `Λ` (the Riemann period relations): `E` is
real-valued, `E(Λ × Λ) ⊆ ℤ`, `E(Ju, Jv) = E(u, v)` and `E(u, Ju) > 0` for `u ≠ 0`, `J`
multiplication by `i`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 22, prose.
Catalogue: nt-def-abelian-variety. -/
def Submodule.IsRiemannForm {V : Type*} [AddCommGroup V] [Module ℂ V] (Λ : Submodule ℤ V)
    (E : V [⋀^Fin 2]→ₗ[ℝ] ℂ) : Prop :=
  (∀ u ∈ Λ, ∀ v ∈ Λ, ∃ n : ℤ, E ![u, v] = n) ∧
    (∀ u v : V, E ![Complex.I • u, Complex.I • v] = E ![u, v]) ∧
    (∀ u : V, u ≠ 0 → 0 < (E ![u, Complex.I • u]).re) ∧
    ∀ v : Fin 2 → V, (E v).im = 0

/-- A complex abelian variety, analytically: `A(ℂ) = V/Λ` with `V ≅ ℂ^g` a finite-dimensional
complex vector space (the tangent space at `0`) and `Λ` a lattice of rank `2g` (a full lattice)
satisfying the Riemann period relations (it admits a Riemann form): a polarizable complex torus.
`A.obj : ComplexTorus` carries `V = A.obj.V` and `Λ = A.obj.L`; `A.property` is polarizability.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 22, prose.
Catalogue: nt-def-abelian-variety. -/
abbrev ComplexAbelianVariety : Type (u + 1) := PolarizableComplexTorus.{u}

namespace ComplexAbelianVariety

variable (A : ComplexAbelianVariety.{u})

/-- The complex points `A(ℂ) = V/Λ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 22, prose.
Catalogue: nt-def-abelian-variety. -/
abbrev points : Type u := A.obj.V ⧸ A.obj.L.toAddSubgroup

/-- `H^m(A, S) = Hom(⋀^m Λ, S)` inside `H^m(A, ℂ)`, for a subring `S ⊆ ℂ`: the `ℝ`-alternating
forms on `V = Λ ⊗ ℝ` taking values in `S` on `Λ^m` (`S = ⊥` is `ℤ`).
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322 (Hodge decomposition of the cohomology).
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
def cohomologyIn (S : Subring ℂ) (m : ℕ) : AddSubgroup (A.obj.V [⋀^Fin m]→ₗ[ℝ] ℂ) where
  carrier := {ω | ∀ v : Fin m → A.obj.V, (∀ i, v i ∈ A.obj.L) → ω v ∈ S}
  add_mem' ha hb v hv := S.add_mem (ha v hv) (hb v hv)
  zero_mem' _ _ := S.zero_mem
  neg_mem' ha v hv := S.neg_mem (ha v hv)

/-- The complex structure `J : V → V`, `v ↦ iv`, as an `ℝ`-linear map.
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322 (Hodge decomposition of the cohomology).
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
def complexStructure : A.obj.V →ₗ[ℝ] A.obj.V :=
  (Complex.I • LinearMap.id : A.obj.V →ₗ[ℂ] A.obj.V).restrictScalars ℝ

/-- The Hodge component `H^{p,q} = Hom(⋀^p T ⊗ ⋀^q T̄, ℂ)` of `H^m(A, ℂ)`, `T = V`: the forms
with `ω(zv₁, …, zv_m) = z^p z̄^q ω(v₁, …, v_m)` for all `z ∈ ℂˣ`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322.
See more: Clay Math. Proc. 4 (Milne), Remark 7.5, p. 322 (Hodge decomposition of the cohomology).
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
def hodgeComponent (m : ℕ) (p q : ℤ) : Submodule ℂ (A.obj.V [⋀^Fin m]→ₗ[ℝ] ℂ) where
  carrier := {ω | ∀ (z : ℂˣ) (v : Fin m → A.obj.V),
    ω (fun i => (z : ℂ) • v i) = (z : ℂ) ^ p * starRingEnd ℂ z ^ q * ω v}
  add_mem' ha hb z v := by
    simp only [AlternatingMap.add_apply, ha z v, hb z v, mul_add]
  zero_mem' _ _ := by simp only [AlternatingMap.zero_apply, mul_zero]
  smul_mem' c ω h z v := by
    simp only [AlternatingMap.smul_apply, h z v, smul_eq_mul]
    ring

/-- The projection `H²(A, ℂ) → H^{0,2}`:
`ω ↦ ((u, v) ↦ ¼ (ω(u, v) − ω(Ju, Jv) + i (ω(u, Jv) + ω(Ju, v))))`.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose, eq. (44).
Catalogue: nt-con-exponential-sequence. -/
def proj02 : (A.obj.V [⋀^Fin 2]→ₗ[ℝ] ℂ) →+ (A.obj.V [⋀^Fin 2]→ₗ[ℝ] ℂ) :=
  AddMonoidHom.mk' (fun ω => (4 : ℂ)⁻¹ • (ω - ω.compLinearMap A.complexStructure +
    Complex.I • (ω.compLinearMap (LinearMap.id + A.complexStructure) - ω -
      ω.compLinearMap A.complexStructure))) fun ω η => by
    ext v
    simp only [AlternatingMap.add_apply, AlternatingMap.sub_apply, AlternatingMap.smul_apply,
      AlternatingMap.compLinearMap_apply, smul_eq_mul]
    ring

/-- The map `H²(A, ℤ) → H²(A, 𝒪_A) = H^{0,2}` of the cohomology sequence of the exponential
sequence `0 → ℤ → 𝒪_A → 𝒪_A^× → 0`, `f ↦ exp(2πi f)`: the `(0,2)`-part of an integral class.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose, eq. (44).
Catalogue: nt-con-exponential-sequence. -/
def expSeqH2 : A.cohomologyIn ⊥ 2 →+ (A.obj.V [⋀^Fin 2]→ₗ[ℝ] ℂ) :=
  A.proj02.comp (A.cohomologyIn ⊥ 2).subtype

/-- The Néron–Severi group `NS(A) ⊆ H²(A, ℤ) = Hom(⋀²Λ, ℤ)`: the classes mapping to `0` in
`H²(A, 𝒪_A)`, i.e. the image of `Pic(A)` by exactness of (44); its embedding in `H²(A, ℤ)` is
`AddSubgroup.subtype`.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose.
Catalogue: nt-def-n-ron-severi-group-3. -/
def neronSeveri : AddSubgroup (A.cohomologyIn ⊥ 2) := A.expSeqH2.ker

/-- A polarization of `A`: an element of `NS(A)` whose image in `H²(A, ℤ) = Hom(⋀²H₁(A, ℤ), ℤ)`
is a polarization of `H₁(A, ℤ)`, i.e. a Riemann form.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose.
Catalogue: nt-def-polarization-of-an-abelian-variety-3. -/
def IsPolarization (c : A.neronSeveri) : Prop := A.obj.L.IsRiemannForm c.1.1

/-- The Hodge tensors of degree `2r`: `H^{2r}(A, ℚ) ∩ H^{r,r}` inside `H^{2r}(A, ℂ)`.
See more: Milne, *Introduction to Shimura Varieties*, pp. 77–78, prose.
See more: Clay Math. Proc. 4 (Milne), p. 321, prose.
See more: Clay Math. Proc. 4 (Milne), p. 321, prose (Hodge tensor on an abelian variety).
Catalogue: nt-def-hodge-tensor-on-an-abelian-variety. -/
def hodgeTensors (r : ℕ) : AddSubgroup (A.obj.V [⋀^Fin (2 * r)]→ₗ[ℝ] ℂ) :=
  A.cohomologyIn (algebraMap ℚ ℂ).range (2 * r) ⊓ (A.hodgeComponent (2 * r) r r).toAddSubgroup

/-- Membership in `H^m(A, S)`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
@[simp] theorem mem_cohomologyIn {S : Subring ℂ} {m : ℕ} {ω : A.obj.V [⋀^Fin m]→ₗ[ℝ] ℂ} :
    ω ∈ A.cohomologyIn S m ↔ ∀ v : Fin m → A.obj.V, (∀ i, v i ∈ A.obj.L) → ω v ∈ S := Iff.rfl

/-- Membership in `H^{p,q}`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
@[simp] theorem mem_hodgeComponent {m : ℕ} {p q : ℤ} {ω : A.obj.V [⋀^Fin m]→ₗ[ℝ] ℂ} :
    ω ∈ A.hodgeComponent m p q ↔ ∀ (z : ℂˣ) (v : Fin m → A.obj.V),
      ω (fun i => (z : ℂ) • v i) = (z : ℂ) ^ p * starRingEnd ℂ z ^ q * ω v := Iff.rfl

/-- `J v = i v`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 7.5, p. 77.
Catalogue: nt-con-hodge-decomposition-of-h-m-of-a-complex-abelian-variety-via. -/
@[simp] theorem complexStructure_apply (v : A.obj.V) : A.complexStructure v = Complex.I • v := rfl

/-- The formula for the `(0,2)`-projection.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose, eq. (44).
Catalogue: nt-con-exponential-sequence. -/
@[simp] theorem proj02_apply (ω : A.obj.V [⋀^Fin 2]→ₗ[ℝ] ℂ) : A.proj02 ω = (4 : ℂ)⁻¹ •
    (ω - ω.compLinearMap A.complexStructure + Complex.I • (ω.compLinearMap
      (LinearMap.id + A.complexStructure) - ω - ω.compLinearMap A.complexStructure)) := rfl

/-- The exponential-sequence map is the `(0,2)`-projection of the class.
See more: Milne, *Introduction to Shimura Varieties*, p. 78, prose, eq. (44).
Catalogue: nt-con-exponential-sequence. -/
@[simp] theorem expSeqH2_apply (ω : A.cohomologyIn ⊥ 2) : A.expSeqH2 ω = A.proj02 ω.1 := rfl

end ComplexAbelianVariety

end
