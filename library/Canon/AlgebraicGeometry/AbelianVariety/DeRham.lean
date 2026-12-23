import Canon.AlgebraicGeometry.AbelianVariety.CrystallineSite
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.AlgebraicGeometry.Group.PDivisible.Dieudonne
import Canon.NumberTheory.PAdicHodge.Isocrystal
import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme

universe u

open CategoryTheory Opposite
open scoped TensorProduct Isocrystal

noncomputable section

namespace AlgebraicGeometry.AbelianScheme

open ComplementaryLemmas ComplementaryLemmas.DeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] (A : Over (Spec (.of R)))

/-- The de Rham cohomology `H^i_DR(A/S) = Γ(S, R^i a_* Ω^•_{A/S})` of an abelian scheme
`a : A → S = Spec R`, with the edge map of the Hodge–de Rham spectral sequence in degree one.
* `H^1_DR(A/S)` is the first hypercohomology of the de Rham complex `O_A → Ω¹ → Ω²`, computed by
  the affine opens of `A` (`ComplementaryLemmas.DeRham.CohomologyOne`).
* The edge map `ω_A = Γ(A, Ω¹_{A/S}) → H^1_DR(A/S)` sends a form to its class. It is injective, and
  its cokernel is `H^1(A, O_A)`.
* `H^0_DR(A/S) = R`. In degree `i ≥ 2` the module `H^i_DR(A/S)` is given by its value
  `⋀^i H^1_DR(A/S)`, not by the de Rham complex.

The spectral sequence degenerates, and `H^1_DR(A/S)` and `H^1(A, O_A)` are locally free, the first
of rank `2g`: these theorems on abelian schemes (Berthelot–Breen–Messing, §2.5) are recorded as
fields.
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-def-de-rham-cohomology. -/
structure DeRhamCohomology [GrpObj A] [IsAbelianScheme A] where
  /-- `H^i_DR(A/S)`. -/ H : ℕ → Type u
  /-- The group law on `H^i_DR(A/S)`. -/ [addCommGroup (i : ℕ) : AddCommGroup (H i)]
  /-- The `R`-module structure on `H^i_DR(A/S)`. -/ [module (i : ℕ) : Module R (H i)]
  /-- `H^0_DR(A/S) = Γ(S, a_* O_A) = R`. -/ zeroEquiv : H 0 ≃ₗ[R] R
  /-- `H^1_DR(A/S)` is the first hypercohomology of the de Rham complex. -/
  oneEquiv : H 1 ≃ₗ[R] CohomologyOne A fun U : A.left.affineOpens => U.1
  /-- The edge map `Γ(A, Ω¹_{A/S}) → H^1_DR(A/S)`. -/ hodge : globalOneForms A →ₗ[R] H 1
  /-- A global one-form is closed, and the edge map sends it to its class. -/
  oneEquiv_hodge (ω : globalOneForms A) :
    ∃ c : LinearMap.ker (differentialOne A fun U : A.left.affineOpens => U.1),
      c.1 = (ω.1, 0) ∧ oneEquiv (hodge ω) = CohomologyOne.mk A _ c
  /-- The edge map is injective (Hodge–de Rham degenerates). -/
  hodge_injective : Function.Injective hodge
  /-- `H^1_DR(A/S) → H^1(A, O_A)` is surjective (Hodge–de Rham degenerates). -/
  surjective_toCechCohomologyOne :
    Function.Surjective (toCechCohomologyOne A fun U : A.left.affineOpens => U.1)
  /-- `H^1_DR(A/S)` is finitely generated. -/ [finite : Module.Finite R (H 1)]
  /-- `H^1_DR(A/S)` is projective (locally free). -/ [projective : Module.Projective R (H 1)]
  /-- `ω_A` is a direct summand of `H^1_DR(A/S)`: the cokernel `H^1(A, O_A)` is projective. -/
  [projective_cokernel : Module.Projective R (H 1 ⧸ LinearMap.range hodge)]
  /-- `H^1_DR(A/S)` has rank `2g`, twice the rank `g` of `ω_A`, at every prime of `R`. -/
  rankAtStalk_H_one :
    Module.rankAtStalk (R := R) (H 1) = 2 • Module.rankAtStalk (R := R) (globalOneForms A)
  /-- `H^i_DR(A/S) = ⋀^i H^1_DR(A/S)` for `i ≥ 2`. -/
  exteriorPowerEquiv (i : ℕ) (hi : 2 ≤ i) : H i ≃ₗ[R] ⋀[R]^i (H 1)

attribute [instance] DeRhamCohomology.addCommGroup DeRhamCohomology.module
  DeRhamCohomology.finite DeRhamCohomology.projective DeRhamCohomology.projective_cokernel

namespace DeRhamCohomology

variable {A} [GrpObj A] [IsAbelianScheme A] (D : DeRhamCohomology A)

/-- The Hodge filtration on `H^1_DR(A/S)`: `F^i = H^1_DR` (`i ≤ 0`), `ω_A` (`i = 1`), `0` (`i ≥ 2`).
See more: clay-harmonic-analysis-trace-formula, §6.3.1, unnumbered.
Catalogue: nt-def-hodge-filtration-on-the-de-rham-cohomology-of-an-abelian-sch. -/
def hodgeFiltration (i : ℤ) : Submodule R (D.H 1) :=
  if i ≤ 0 then ⊤ else if i = 1 then LinearMap.range D.hodge else ⊥

/-- The covariant module `M(A) = H^1_DR(A/S)^∨ = Hom_R(H^1_DR(A/S), R)`.
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-def-the-covariant-module-m-a-dual-of-de-rham-cohomology. -/
abbrev covariantModule : Type u := Module.Dual R (D.H 1)

/-- The Hodge filtration `Lie(A^∨)^∨ ⊆ M(A)`, the annihilator of `ω_A ⊆ H^1_DR(A/S)`.
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-def-the-covariant-module-m-a-dual-of-de-rham-cohomology. -/
def covariantHodgeFiltration : Submodule R D.covariantModule :=
  (LinearMap.range D.hodge).dualAnnihilator

/-- The quotient map `M(A) → ω_A^∨ (≅ Lie(A))`, restriction of functionals to `ω_A`.
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-def-the-covariant-module-m-a-dual-of-de-rham-cohomology. -/
def covariantHodgeQuotient : D.covariantModule →ₗ[R] Module.Dual R (globalOneForms A) :=
  D.hodge.dualMap

end DeRhamCohomology

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

/-- `D(A) = H^1_crys(A/W(k))` of an abelian variety over a perfect field `k` of characteristic `p`,
with the Frobenius `F` induced by that of `A` and the Verschiebung `V = p F⁻¹`.
* `D(A)` is the first cohomology of the structure sheaf on the crystalline site of `A` over `W(k)`
  (`ComplementaryLemmas.Crystalline.CohomologyOne`), on which the Frobenius of `A` acts by pull-back.
* The reduction `D(A)/p ≅ H^1_DR(A/k)` sends a crystalline class to that of its values on the affine
  opens of `A` and on the first infinitesimal neighbourhoods of their diagonals.

That `D(A)` is finite free over `W(k)`, that `V` exists on it, that the reduction is an isomorphism
and that it carries the image of `V` onto the Hodge filtration `ω_A` (Oda, source Theorem 14.2) are
theorems, recorded here as fields. The isocrystal `(H_L, Φ = V⁻¹)` is
`WittVector.dualIsocrystalFrobenius`, packaged as Mathlib's isocrystal by
`WittVector.DualIsocrystal.isocrystal` from `F`, `V` (whose `FV = VF = p` make `Φ` and `V_L`
inverse).
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered (referring to §14).
Catalogue: nt-def-dieudonn-module-f-isocrystal-of-an-abelian-variety. -/
structure CrystallineCohomology (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianScheme A] where
  /-- `H^•_DR(A/k)`. -/ deRham : DeRhamCohomology A
  /-- The `W(k)`-module `D(A)`. -/ D : Type u
  /-- The group law on `D(A)`. -/ [addCommGroup : AddCommGroup D]
  /-- The `W(k)`-module structure on `D(A)`. -/ [module : Module (WittVector p k) D]
  /-- `D(A)` is free over `W(k)`. -/ [free : Module.Free (WittVector p k) D]
  /-- `D(A)` is finitely generated over `W(k)`. -/ [finite : Module.Finite (WittVector p k) D]
  /-- `D(A)` is the first crystalline cohomology of `A`. -/
  crystal : D ≃ₗ[WittVector p k] Crystalline.CohomologyOne p A
  /-- The Frobenius `F`, `σ`-linear. -/
  frob : D →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] D
  /-- `F` is induced by the Frobenius of `A`. -/
  crystal_frob (d : D) : crystal (frob d) = Crystalline.frobeniusOne p A (crystal d)
  /-- The Verschiebung `V`, `σ⁻¹`-linear. -/
  ver : D →ₛₗ[((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)] D
  /-- `FV = p`. -/ frob_ver (d : D) : frob (ver d) = (p : WittVector p k) • d
  /-- `VF = p`. -/ ver_frob (d : D) : ver (frob d) = (p : WittVector p k) • d
  /-- `D(A)/p D(A) ≅ H^1_DR(A/k)`. -/ reduction :
    (D ⧸ (Ideal.span {(p : WittVector p k)} • ⊤ : Submodule (WittVector p k) D)) ≃+ deRham.H 1
  /-- The reduction is semilinear along `W(k) → k`. -/ reduction_smul (c : WittVector p k) (x) :
    reduction (c • x) = WittVector.constantCoeff c • reduction x
  /-- The reduction is the comparison map from crystalline to de Rham cohomology. -/
  reduction_crystal : Crystalline.IsComparison p fun x =>
    deRham.oneEquiv (reduction (Submodule.Quotient.mk (crystal.symm x)))
  /-- Oda: `D(A)/p ≅ H^1_DR(A/k)` carries `V D(A) / p D(A)` onto `ω_A = F^1 H^1_DR(A/k)`.
  See more: clay-harmonic-analysis-trace-formula, §14.3, Theorem 14.2 (Oda). -/
  hodge_reduction (x : D ⧸ (Ideal.span {(p : WittVector p k)} • ⊤ : Submodule (WittVector p k) D)) :
    reduction x ∈ LinearMap.range deRham.hodge ↔ ∃ d, Submodule.Quotient.mk (ver d) = x

attribute [instance] CrystallineCohomology.addCommGroup CrystallineCohomology.module

end AlgebraicGeometry.AbelianScheme

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {D : Type*} [AddCommGroup D] [Module (WittVector p k) D]

local notation "σ" => (WittVector.frobenius : WittVector p k →+* WittVector p k)
local notation "σ⁻¹" =>
  (RingEquiv.symm (WittVector.frobeniusEquiv p k) : WittVector p k →+* WittVector p k)
local notation "𝓗" => Module.Dual (WittVector p k) D

/-- The Frobenius on the dual `H = Hom_{W(k)}(D, W(k))`, `⟨Fu, a⟩ = σ⟨u, Va⟩`, a `σ`-linear map.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered (14.4.2)-(14.4.3).
Catalogue: nt-con-frobenius-and-verschiebung-on-the-dual-isocrystal-h-a. -/
def dualFrobenius (V : D →ₛₗ[σ⁻¹] D) : 𝓗 →ₛₗ[σ] 𝓗 where
  toFun u :=
    { toFun := fun a => σ (u (V a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply]
        exact congrArg (· * _) ((frobeniusEquiv p k).apply_symm_apply c) }
  map_add' u v := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' c u := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul]

/-- The Verschiebung on the dual `H`, `⟨Vu, a⟩ = σ⁻¹⟨u, Fa⟩`, a `σ⁻¹`-linear map.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered (14.4.2)-(14.4.3).
Catalogue: nt-con-frobenius-and-verschiebung-on-the-dual-isocrystal-h-a. -/
def dualVerschiebung (F : D →ₛₗ[σ] D) : 𝓗 →ₛₗ[σ⁻¹] 𝓗 where
  toFun u :=
    { toFun := fun a => σ⁻¹ (u (F a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply]
        exact congrArg (· * _) ((frobeniusEquiv p k).symm_apply_apply c) }
  map_add' u v := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' c u := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul]

/-- The dual isocrystal `H_L = L ⊗_{W(k)} H`, `L = K(p, k) = W(k)[1/p]`.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered (14.4.1).
Catalogue: nt-con-dual-isocrystal-h-a. -/
abbrev DualIsocrystal (D : Type*) [AddCommGroup D] [Module (WittVector p k) D] : Type _ :=
  K(p, k) ⊗[WittVector p k] Module.Dual (WittVector p k) D

/-- The `σ`-linear bijection `Φ = V⁻¹` of the isocrystal `H_L`, `Φ(x ⊗ u) = p⁻¹σ(x) ⊗ Fu`.
Since `FV = p` on `H`, this is `V⁻¹`, and `p⁻¹H ⊇ ΦH ⊇ H`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered (referring to §14).
Catalogue: nt-def-dieudonn-module-f-isocrystal-of-an-abelian-variety. -/
def dualIsocrystalFrobenius (V : D →ₛₗ[σ⁻¹] D) :
    DualIsocrystal (p := p) (k := k) D →ₛₗ[φ(p, k)] DualIsocrystal (p := p) (k := k) D where
  toFun := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
        (fun u => ((p : K(p, k))⁻¹ * φ(p, k) x) ⊗ₜ dualFrobenius V u)
        fun u v => by rw [map_add, TensorProduct.tmul_add])
      fun x y => by
        ext u
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, mul_add,
          TensorProduct.add_tmul])
    fun c x u => by
      have h : φ(p, k) (algebraMap _ _ c) = algebraMap _ K(p, k) (σ c) :=
        IsFractionRing.ringEquivOfRingEquiv_algebraMap (frobeniusEquiv p k) c
      simp only [AddMonoidHom.mk'_apply, map_smulₛₗ, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, map_mul, h]; congr 1; ring
  map_add' x y := map_add _ x y
  map_smul' c t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul x u =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.liftAddHom_tmul, map_mul,
        AddMonoidHom.mk'_apply]; congr 1; ring
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The Verschiebung `V_L(x ⊗ u) = σ⁻¹(x) ⊗ Vu` of `H_L`, a `σ⁻¹`-linear map, with `V` the dual
Verschiebung of a `σ`-linear `F` on `D`; it is `Φ⁻¹` when `FV = VF = p` on `D`.
See more: clay-harmonic-analysis-trace-formula, §14.4, unnumbered (14.4.2)-(14.4.3).
Catalogue: nt-def-dieudonn-module-f-isocrystal-of-an-abelian-variety. -/
def dualIsocrystalVerschiebung (F : D →ₛₗ[σ] D) :
    DualIsocrystal (p := p) (k := k) D
      →ₛₗ[((FractionRing.frobenius p k).symm : K(p, k) →+* K(p, k))]
      DualIsocrystal (p := p) (k := k) D where
  toFun := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
        (fun u => (FractionRing.frobenius p k).symm x ⊗ₜ dualVerschiebung F u)
        fun u v => by rw [map_add, TensorProduct.tmul_add])
      fun x y => by
        ext u
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add,
          TensorProduct.add_tmul])
    fun c x u => by
      have h : (FractionRing.frobenius p k).symm (algebraMap _ _ c) =
          algebraMap _ K(p, k) (σ⁻¹ c) := by
        rw [RingEquiv.symm_apply_eq]
        exact ((IsFractionRing.ringEquivOfRingEquiv_algebraMap (frobeniusEquiv p k) _).trans
          (congrArg _ ((frobeniusEquiv p k).apply_symm_apply c))).symm
      simp only [AddMonoidHom.mk'_apply, map_smulₛₗ, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, map_mul, h]
  map_add' x y := map_add _ x y
  map_smul' c t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul x u =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.liftAddHom_tmul, map_mul,
        AddMonoidHom.mk'_apply, RingEquiv.coe_toRingHom]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- `Φ = V⁻¹` as a `φ(p, k)`-semilinear automorphism of `H_L`, with inverse `V_L`, given the two
inverse laws; they hold for a `σ`-linear `F` and a `σ⁻¹`-linear `V` on `D` with `FV = VF = p`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered (referring to §14).
Catalogue: nt-def-dieudonn-module-f-isocrystal-of-an-abelian-variety. -/
def dualIsocrystalFrobeniusEquiv (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (left_inv : ∀ t, dualIsocrystalVerschiebung F (dualIsocrystalFrobenius V t) = t)
    (right_inv : ∀ t, dualIsocrystalFrobenius V (dualIsocrystalVerschiebung F t) = t) :
    DualIsocrystal (p := p) (k := k) D ≃ᶠˡ[p, k] DualIsocrystal (p := p) (k := k) D where
  __ := dualIsocrystalFrobenius V
  invFun := dualIsocrystalVerschiebung F
  left_inv := left_inv
  right_inv := right_inv

/-- The isocrystal `(H_L, Φ)` as Mathlib's `WittVector.Isocrystal`, given that `Φ` and `V_L` are
inverse (as for `F`, `V` on `D` with `FV = VF = p`, e.g. `F = c.frob`, `V = c.ver` for
`c : CrystallineCohomology p A`).
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered (referring to §14).
Catalogue: nt-def-dieudonn-module-f-isocrystal-of-an-abelian-variety. -/
@[instance_reducible]
def DualIsocrystal.isocrystal (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (left_inv : ∀ t, dualIsocrystalVerschiebung F (dualIsocrystalFrobenius V t) = t)
    (right_inv : ∀ t, dualIsocrystalFrobenius V (dualIsocrystalVerschiebung F t) = t) :
    Isocrystal p k (DualIsocrystal (p := p) (k := k) D) :=
  { (inferInstance : Module K(p, k) (DualIsocrystal (p := p) (k := k) D)) with
    frob := dualIsocrystalFrobeniusEquiv F V left_inv right_inv }

end WittVector
