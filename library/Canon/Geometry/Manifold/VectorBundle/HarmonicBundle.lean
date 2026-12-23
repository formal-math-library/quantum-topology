import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.NoncommRing

open CategoryTheory

namespace HarmonicBundle

/-- The forms `A^•(E)` with coefficients in a harmonic bundle `E` (with harmonic metric) on a
compact Kähler manifold: types `(p, q)`, operators `∂, ∂̄, θ, θ̄`, the `L²` product, adjoints, `Λ`.
Laws: the type components of `D² = (D')² = (D'')² = 0` (flatness, Hitchin's equations) and of the
Kähler identities `(D'')* = -i[Λ, D']`, `(D')* = i[Λ, D'']`.
See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-def-harmonic-form. -/
structure FormComplex (A : Type*) [AddCommGroup A] [Module ℂ A] where
  /-- The forms of type `(p, q)`, `A^{p,q}(E)`. -/
  type : ℕ × ℕ → Submodule ℂ A
  isInternal : DirectSum.IsInternal type
  /-- `∂`, of bidegree `(1, 0)`. -/
  del : Module.End ℂ A
  /-- `∂̄`, of bidegree `(0, 1)`. -/
  delBar : Module.End ℂ A
  /-- The Higgs field `θ`, of bidegree `(1, 0)`. -/
  theta : Module.End ℂ A
  /-- `θ̄`, the adjoint of `θ` for the harmonic metric, of bidegree `(0, 1)`. -/
  thetaBar : Module.End ℂ A
  del_mem : ∀ {p q : ℕ} {x : A}, x ∈ type (p, q) → del x ∈ type (p + 1, q)
  delBar_mem : ∀ {p q : ℕ} {x : A}, x ∈ type (p, q) → delBar x ∈ type (p, q + 1)
  theta_mem : ∀ {p q : ℕ} {x : A}, x ∈ type (p, q) → theta x ∈ type (p + 1, q)
  thetaBar_mem : ∀ {p q : ℕ} {x : A}, x ∈ type (p, q) → thetaBar x ∈ type (p, q + 1)
  (del_sq : del * del = 0) (delBar_sq : delBar * delBar = 0)
  (theta_sq : theta * theta = 0) (thetaBar_sq : thetaBar * thetaBar = 0)
  del_theta : del * theta + theta * del = 0
  delBar_thetaBar : delBar * thetaBar + thetaBar * delBar = 0
  del_thetaBar : del * thetaBar + thetaBar * del = 0
  delBar_theta : delBar * theta + theta * delBar = 0
  curvature : del * delBar + delBar * del + (theta * thetaBar + thetaBar * theta) = 0
  /-- The `L²` product, linear in the first variable. -/
  inner : A →ₗ[ℂ] A →ₛₗ[starRingEnd ℂ] ℂ
  inner_conj : ∀ x y : A, starRingEnd ℂ (inner x y) = inner y x
  inner_self_pos : ∀ x : A, x ≠ 0 → 0 < (inner x x).re
  type_orthogonal : ∀ i j : ℕ × ℕ, i ≠ j → ∀ x ∈ type i, ∀ y ∈ type j, inner x y = 0
  /-- `∂*`, the formal adjoint of `∂`. -/
  delStar : Module.End ℂ A
  /-- `∂̄*`, the formal adjoint of `∂̄`. -/
  delBarStar : Module.End ℂ A
  /-- `θ*`, the formal adjoint of `θ`. -/
  thetaStar : Module.End ℂ A
  /-- `θ̄*`, the formal adjoint of `θ̄`. -/
  thetaBarStar : Module.End ℂ A
  del_adjoint : LinearMap.IsAdjointPair inner inner del delStar
  delBar_adjoint : LinearMap.IsAdjointPair inner inner delBar delBarStar
  theta_adjoint : LinearMap.IsAdjointPair inner inner theta thetaStar
  thetaBar_adjoint : LinearMap.IsAdjointPair inner inner thetaBar thetaBarStar
  /-- `Λ`, the adjoint of the Lefschetz operator. -/
  lambda : Module.End ℂ A
  delStar_eq : delStar = Complex.I • (lambda * delBar - delBar * lambda)
  delBarStar_eq : delBarStar = -Complex.I • (lambda * del - del * lambda)
  thetaStar_eq : thetaStar = -Complex.I • (lambda * thetaBar - thetaBar * lambda)
  thetaBarStar_eq : thetaBarStar = Complex.I • (lambda * theta - theta * lambda)

namespace FormComplex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : FormComplex A)

/-- `D' = ∂ + θ̄`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dPrime : Module.End ℂ A := E.del + E.thetaBar

/-- `D'' = ∂̄ + θ`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dDoublePrime : Module.End ℂ A := E.delBar + E.theta

/-- `D = D' + D''`, the flat connection. See more: Simpson, Higgs bundles and local systems, p. 22.
Catalogue: rt-con-hodge-laplacian. -/
def d : Module.End ℂ A := E.dPrime + E.dDoublePrime

/-- `D^c = D'' - D'`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dC : Module.End ℂ A := E.dDoublePrime - E.dPrime

/-- `(D')* = ∂* + θ̄*`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dPrimeStar : Module.End ℂ A := E.delStar + E.thetaBarStar

/-- `(D'')* = ∂̄* + θ*`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dDoublePrimeStar : Module.End ℂ A := E.delBarStar + E.thetaStar

/-- `D* = (D')* + (D'')*`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def dStar : Module.End ℂ A := E.dPrimeStar + E.dDoublePrimeStar

/-- The Laplacian `Δ = D D* + D* D`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def laplacian : Module.End ℂ A := E.d * E.dStar + E.dStar * E.d

/-- `Δ' = D' (D')* + (D')* D'`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def laplacianPrime : Module.End ℂ A := E.dPrime * E.dPrimeStar + E.dPrimeStar * E.dPrime

/-- `Δ'' = D'' (D'')* + (D'')* D''`. See more: Simpson, Higgs bundles and local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def laplacianDoublePrime : Module.End ℂ A :=
  E.dDoublePrime * E.dDoublePrimeStar + E.dDoublePrimeStar * E.dDoublePrime

/-- `Δ^c = D^c (D^c)* + (D^c)* D^c`, `(D^c)* = (D'')* - (D')*`. See more: Simpson, Higgs bundles and
local systems, p. 22, prose.
Catalogue: rt-con-hodge-laplacian. -/
def laplacianC : Module.End ℂ A :=
  E.dC * (E.dDoublePrimeStar - E.dPrimeStar) + (E.dDoublePrimeStar - E.dPrimeStar) * E.dC

/-- Harmonic forms `ℋ(E) = ker D ∩ ker D*`. See more: Simpson, Higgs bundles and local systems, p. 22.
Catalogue: rt-def-harmonic-form. -/
def harmonicForms : Submodule ℂ A := LinearMap.ker E.d ⊓ LinearMap.ker E.dStar

/-- The operator acting by the scalar `c (p, q)` on forms of type `(p, q)`.
See more: Simpson, Higgs bundles and local systems, Remark following Lemma 2.11, prose.
Catalogue: rt-def-operator-c-harmonic-forms-coefficients-harmonic-bundle. -/
noncomputable def typeScale (c : ℕ × ℕ → ℂ) : Module.End ℂ A :=
  DirectSum.toModule ℂ (ℕ × ℕ) A (fun i => c i • (E.type i).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap E.type) E.isInternal).symm.toLinearMap

/-- Simpson's `C α = Σ_{p,q} (-1)^q α^{p,q}`, on all forms (it maps `ℋ(E)` to `ℋ(E^c)`,
`E^c = (E, -θ)`).
See more: Simpson, Higgs bundles and local systems, Remark following Lemma 2.11, prose.
Catalogue: rt-def-operator-c-harmonic-forms-coefficients-harmonic-bundle. -/
noncomputable def weilC : Module.End ℂ A := E.typeScale fun i => (-1) ^ i.2

end FormComplex

/-- Harmonic bundles with `U ⟶ V = A^•(Hom(U, V))`, each a `FormComplex`; composition adds
bidegrees and `𝟙` is a `0`-form; `D'`, `D''` are graded derivations killing identities;
`harmonicProj` is the `L²`-orthogonal projection onto `ℋ`, and (`X` compact) a `D`-closed form
differs from its harmonic part by a `D`-exact form (Hodge decomposition).
See more: Simpson, Higgs bundles and local systems, §3.4.3.
Catalogue: rt-def-d-g-c-harmonic-bundles-zero-differential-cohomology-class-mo. -/
structure FormCategory (C : Type*) [Category C] [Preadditive C] [Linear ℂ C] where
  /-- The form complex `A^•(Hom(U, V))` carried by each Hom space. -/
  forms : ∀ U V : C, FormComplex (U ⟶ V)
  id_mem : ∀ U : C, 𝟙 U ∈ (forms U U).type (0, 0)
  comp_mem : ∀ {U V W : C} {i j : ℕ × ℕ} {f : U ⟶ V} {g : V ⟶ W}, f ∈ (forms U V).type i →
    g ∈ (forms V W).type j → f ≫ g ∈ (forms U W).type (i + j)
  dPrime_id : ∀ U : C, (forms U U).dPrime (𝟙 U) = 0
  dDoublePrime_id : ∀ U : C, (forms U U).dDoublePrime (𝟙 U) = 0
  dPrime_comp : ∀ {U V W : C} (f : U ⟶ V) (g : V ⟶ W), (forms U W).dPrime (f ≫ g) =
    f ≫ (forms V W).dPrime g + (forms U V).dPrime f ≫
      (forms V W).typeScale (fun i => (-1) ^ (i.1 + i.2)) g
  dDoublePrime_comp : ∀ {U V W : C} (f : U ⟶ V) (g : V ⟶ W), (forms U W).dDoublePrime (f ≫ g) =
    f ≫ (forms V W).dDoublePrime g + (forms U V).dDoublePrime f ≫
      (forms V W).typeScale (fun i => (-1) ^ (i.1 + i.2)) g
  /-- The `L²`-orthogonal projection onto the harmonic forms `ℋ(Hom(U, V))`. -/
  harmonicProj : ∀ U V : C, Module.End ℂ (U ⟶ V)
  harmonicProj_mem : ∀ {U V : C} (f : U ⟶ V), harmonicProj U V f ∈ (forms U V).harmonicForms
  harmonicProj_of_mem : ∀ {U V : C} {f : U ⟶ V}, f ∈ (forms U V).harmonicForms →
    harmonicProj U V f = f
  harmonicProj_adjoint : ∀ U V : C,
    LinearMap.IsAdjointPair (forms U V).inner (forms U V).inner (harmonicProj U V)
      (harmonicProj U V)
  sub_harmonicProj_mem_range : ∀ {U V : C} {f : U ⟶ V}, (forms U V).d f = 0 →
    f - harmonicProj U V f ∈ LinearMap.range (forms U V).d

namespace FormCategory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] (H : FormCategory C)

/-- Composition in `V_H` (Hom complexes `(ℋ(Hom(U, V)), 0)`): the harmonic part of the composite.
See more: Simpson, Higgs bundles and local systems, §3.4.3.
Catalogue: rt-def-d-g-c-harmonic-bundles-zero-differential-cohomology-class-mo. -/
def cohomComp {U V W : C} (f : (H.forms U V).harmonicForms) (g : (H.forms V W).harmonicForms) :
    (H.forms U W).harmonicForms :=
  ⟨H.harmonicProj U W (f.1 ≫ g.1), H.harmonicProj_mem _⟩

/-- The identity of `V_H`: `𝟙 U`, harmonic since `D 𝟙 = 0` and `𝟙`, of type `(0, 0)`, is
`L²`-orthogonal to `im D` (so `D* 𝟙 = 0`).
See more: Simpson, Higgs bundles and local systems, §3.4.3.
Catalogue: rt-def-d-g-c-harmonic-bundles-zero-differential-cohomology-class-mo. -/
def cohomId (U : C) : (H.forms U U).harmonicForms :=
  ⟨𝟙 U, by
    let E := H.forms U U
    have hd : E.d (𝟙 U) = 0 := by
      rw [FormComplex.d, LinearMap.add_apply, H.dPrime_id, H.dDoublePrime_id, add_zero]
    have h00 : ∀ {j : ℕ × ℕ} {z : U ⟶ U}, z ∈ E.type j → j ≠ (0, 0) → E.inner z (𝟙 U) = 0 :=
      fun hz hj => E.type_orthogonal _ _ hj _ hz _ (H.id_mem U)
    have hpure : ∀ p q : ℕ, ∀ x ∈ E.type (p, q), E.inner (E.d x) (𝟙 U) = 0 := fun p q x hx => by
      simp only [FormComplex.d, FormComplex.dPrime, FormComplex.dDoublePrime,
        LinearMap.add_apply, map_add]
      rw [h00 (E.del_mem hx) (by simp only [ne_eq, Prod.mk.injEq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, false_and, not_false_eq_true]),
        h00 (E.thetaBar_mem hx) (by simp only [ne_eq, Prod.mk.injEq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, not_false_eq_true]),
        h00 (E.delBar_mem hx) (by simp only [ne_eq, Prod.mk.injEq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, not_false_eq_true]),
        h00 (E.theta_mem hx) (by simp only [ne_eq, Prod.mk.injEq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, false_and, not_false_eq_true])]
      simp only [add_zero]
    have horth : ∀ x, E.inner (E.d x) (𝟙 U) = 0 := fun x => by
      have hx : x ∈ ⨆ i, E.type i := by rw [E.isInternal.submodule_iSup_eq_top]; trivial
      refine Submodule.iSup_induction E.type (motive := fun x => E.inner (E.d x) (𝟙 U) = 0) hx
        (fun i y hy => hpure i.1 i.2 y hy) (by simp only [map_zero, LinearMap.zero_apply])
        (fun y z hy hz => ?_)
      rw [map_add, map_add, LinearMap.add_apply, hy, hz, add_zero]
    have hadj : LinearMap.IsAdjointPair E.inner E.inner E.d E.dStar :=
      (E.del_adjoint.add E.thetaBar_adjoint).add (E.delBar_adjoint.add E.theta_adjoint)
    have hs : E.dStar (𝟙 U) = 0 := by
      by_contra hne
      have hpos := E.inner_self_pos _ hne
      rw [← hadj, horth, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos
    exact Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 hd, LinearMap.mem_ker.2 hs⟩⟩

/-- `Hom_{Ṽ_H}(U, V) = ker D' ⊆ A^•(Hom(U, V))`.
See more: Simpson, Higgs bundles and local systems, §3.4.4.
Catalogue: rt-def-second-d-g-c-structure-harmonic-bundles-genuine-differential. -/
def tildeHom (U V : C) : Submodule ℂ (U ⟶ V) := LinearMap.ker (H.forms U V).dPrime

/-- The differential of `Ṽ_H`: `D''` restricted to `ker D'` (which it preserves, `D'D'' = -D''D'`).
See more: Simpson, Higgs bundles and local systems, §3.4.4.
Catalogue: rt-def-second-d-g-c-structure-harmonic-bundles-genuine-differential. -/
def tildeD (U V : C) : H.tildeHom U V →ₗ[ℂ] H.tildeHom U V :=
  (H.forms U V).dDoublePrime.restrict fun f hf => by
    let E := H.forms U V
    have hf' : E.dPrime f = 0 := LinearMap.mem_ker.1 hf
    have key : E.dPrime * E.dDoublePrime + E.dDoublePrime * E.dPrime =
        (E.del * E.delBar + E.delBar * E.del + (E.theta * E.thetaBar + E.thetaBar * E.theta)) +
          (E.del * E.theta + E.theta * E.del) +
            (E.delBar * E.thetaBar + E.thetaBar * E.delBar) := by
      simp only [FormComplex.dPrime, FormComplex.dDoublePrime]; noncomm_ring
    rw [E.curvature, E.del_theta, E.delBar_thetaBar, add_zero, add_zero] at key
    have h := congrArg (fun T : Module.End ℂ (U ⟶ V) => T f) key
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at h
    rw [hf', map_zero, add_zero] at h
    exact LinearMap.mem_ker.2 h

/-- The identity of `Ṽ_H`. See more: Simpson, Higgs bundles and local systems, §3.4.4.
Catalogue: rt-def-second-d-g-c-structure-harmonic-bundles-genuine-differential. -/
def tildeId (U : C) : H.tildeHom U U := ⟨𝟙 U, LinearMap.mem_ker.2 (H.dPrime_id U)⟩

/-- Composition in `Ṽ_H`: the composite of forms (`ker D'` is closed under it).
See more: Simpson, Higgs bundles and local systems, §3.4.4.
Catalogue: rt-def-second-d-g-c-structure-harmonic-bundles-genuine-differential. -/
def tildeComp {U V W : C} (f : H.tildeHom U V) (g : H.tildeHom V W) : H.tildeHom U W :=
  ⟨f.1 ≫ g.1, LinearMap.mem_ker.2 (by
    rw [H.dPrime_comp, LinearMap.mem_ker.1 f.2, LinearMap.mem_ker.1 g.2]
    simp only [Limits.comp_zero, Limits.zero_comp, add_zero])⟩

end FormCategory

end HarmonicBundle
