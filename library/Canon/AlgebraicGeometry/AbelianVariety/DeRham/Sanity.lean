import Canon.AlgebraicGeometry.AbelianVariety.CrystallineSite.Sanity
import Canon.AlgebraicGeometry.AbelianVariety.DeRham
import Canon.AlgebraicGeometry.AbelianVariety.DeRhamComplex.Sanity
import Canon.Lemmas.ComplementaryLemmas.AbelianReduction.Elliptic
import Canon.Lemmas.ComplementaryLemmas.Crystalline.DeRhamValue
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Point
import Canon.Lemmas.ComplementaryLemmas.Crystalline.StructureSheaf
import Canon.Lemmas.ComplementaryLemmas.DeRham.ExteriorPower
import Canon.Lemmas.ComplementaryLemmas.EllipticDeRham.Frobenius
import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.DeRham
import Mathlib.LinearAlgebra.ExteriorPower.Basis

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct Isocrystal

namespace AlgebraicGeometry.AbelianScheme

attribute [local instance] sectionsAlgebra

namespace DeRhamCohomology

variable {R : Type u} [CommRing R] {A : Over (Spec (.of R))} [GrpObj A] [IsAbelianScheme A]
  (D : DeRhamCohomology A)

/-- `H^1_DR(A/S)` and its Hodge filtration are determined by `A`: two data are identified by an
isomorphism that is the identity on `ω_A`. -/
theorem exists_equiv_H_one (D' : DeRhamCohomology A) :
    ∃ e : D.H 1 ≃ₗ[R] D'.H 1, ∀ ω, e (D.hodge ω) = D'.hodge ω := by
  refine ⟨D.oneEquiv.trans D'.oneEquiv.symm, fun ω => ?_⟩
  obtain ⟨c, hc, h⟩ := D.oneEquiv_hodge ω
  obtain ⟨c', hc', h'⟩ := D'.oneEquiv_hodge ω
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, h, h', Subtype.ext (hc.trans hc'.symm)]

open ComplementaryLemmas.DeRham in
/-- The Hodge–de Rham sequence `0 → ω_A → H^1_DR(A/S) → H^1(A, O_A) → 0`: the cokernel of the edge
map is the first cohomology of the structure sheaf. -/
theorem nonempty_quotient_equiv : Nonempty ((D.H 1 ⧸ LinearMap.range D.hodge) ≃ₗ[R]
    CechCohomologyOne A fun U : A.left.affineOpens => U.1) := by
  let f := toCechCohomologyOne A (fun U : A.left.affineOpens => U.1) ∘ₗ D.oneEquiv.toLinearMap
  have hf : LinearMap.ker f = LinearMap.range D.hodge := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨ω, c, hc, h⟩ := exists_globalOneForms_of_toCechCohomologyOne_eq_zero hx
      obtain ⟨c', hc', h'⟩ := D.oneEquiv_hodge ω
      exact ⟨ω, D.oneEquiv.injective (h'.trans ((congrArg _ (Subtype.ext (hc'.trans hc.symm))).trans
        h))⟩
    · rintro _ ⟨ω, rfl⟩
      obtain ⟨c, hc, h⟩ := D.oneEquiv_hodge ω
      change toCechCohomologyOne A _ (D.oneEquiv (D.hodge ω)) = 0
      rw [h, toCechCohomologyOne_mk, CechCohomologyOne.mk_eq_zero]
      exact ⟨0, (map_zero _).trans (congrArg Prod.snd hc).symm⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hf.symm).trans (f.quotKerEquivOfSurjective
    (D.surjective_toCechCohomologyOne.comp D.oneEquiv.surjective))⟩

/-- Over a field `k`, `H^1_DR(A/k)` with its Hodge filtration is the first hypercohomology of every
complex of sheaves that is the de Rham complex on the affine opens of `A`. -/
theorem exists_equiv_cohomology {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianScheme A] (D : DeRhamCohomology A) (K : Scheme.DeRhamComplex A.hom)
    [HasDerivedCategory (Sheaf (Opens.grothendieckTopology A.left) (ModuleCat k))] :
    ∃ e : D.H 1 ≃ₗ[k] K.cohomology 1,
      (D.hodgeFiltration 1).map e.toLinearMap = K.hodgeFiltration 1 1 := by
  have : IsProper A.hom := inferInstance
  have : A.left.IsSeparated := ⟨(Subsingleton.elim _ _ :
    A.hom ≫ Limits.terminal.from (Spec (.of k)) = Limits.terminal.from _) ▸ inferInstance⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨e, he⟩ := ComplementaryLemmas.Hypercohomology.exists_equiv_cohomology K
  refine ⟨D.oneEquiv.trans e, Submodule.ext fun x => ?_⟩
  obtain ⟨d, rfl⟩ := (D.oneEquiv.trans e).surjective x
  rw [LinearEquiv.trans_apply, he, hodgeFiltration, if_neg (by norm_num), if_pos rfl]
  constructor
  · rintro ⟨_, ⟨ω, rfl⟩, h⟩
    obtain ⟨c, hc, h'⟩ := D.oneEquiv_hodge ω
    exact ⟨ω, c, hc, h'.symm.trans (e.injective h)⟩
  · rintro ⟨ω, c, hc, h⟩
    obtain ⟨c', hc', h'⟩ := D.oneEquiv_hodge ω
    obtain rfl : c' = c := Subtype.ext (hc'.trans hc.symm)
    exact ⟨_, ⟨ω, rfl⟩, congrArg e (h'.trans h)⟩

/-- Over a field `k`, `H^0_DR(A/k)` is one-dimensional. -/
theorem finrank_H_zero {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianScheme A] (D : DeRhamCohomology A) : Module.finrank k (D.H 0) = 1 :=
  D.zeroEquiv.finrank_eq.trans (Module.finrank_self k)

/-- The first step of the Hodge filtration is `ω_A = Γ(A, Ω¹_{A/S})`: `F^1 H^1_DR ≅ ω_A`. -/
theorem nonempty_hodgeFiltration_one_equiv :
    Nonempty (globalOneForms A ≃ₗ[R] D.hodgeFiltration 1) :=
  ⟨(LinearEquiv.ofInjective D.hodge D.hodge_injective).trans
    (LinearEquiv.ofEq _ _ (by simp [hodgeFiltration]))⟩

/-- Over a field `k`, `dim H^1_DR(A/k) = 2 dim ω_A` (`= 2g`). -/
theorem finrank_H_one {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianScheme A] (D : DeRhamCohomology A) :
    Module.finrank k (D.H 1) = 2 * Module.finrank k (globalOneForms A) := by
  have : Module.Finite k (globalOneForms A) :=
    Module.Finite.of_injective D.hodge D.hodge_injective
  have h := congrFun D.rankAtStalk_H_one (Nonempty.some inferInstance)
  simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.smul_apply, smul_eq_mul,
    Pi.natCast_apply, Nat.cast_id] using h

/-- Over a field `k`, `dim H^i_DR(A/k) = C(2g, i)` for `i ≥ 2`, `g = dim ω_A`: the law
`H^i_DR = ⋀^i H^1_DR` with `dim H^1_DR = 2g`. -/
theorem finrank_H {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianScheme A] (D : DeRhamCohomology A) (i : ℕ) (hi : 2 ≤ i) :
    Module.finrank k (D.H i) = (2 * Module.finrank k (globalOneForms A)).choose i := by
  rw [(D.exteriorPowerEquiv i hi).finrank_eq, exteriorPower.finrank_eq, finrank_H_one]

/-- The Hodge filtration is proper, `F^1 = ω_A ≠ H^1_DR(A/S)`, as soon as `ω_A ≠ 0`. -/
theorem hodgeFiltration_one_ne_top (h : globalOneForms A ≠ ⊥) : D.hodgeFiltration 1 ≠ ⊤ := by
  intro htop
  rw [hodgeFiltration, if_neg (by norm_num), if_pos rfl] at htop
  let e : globalOneForms A ≃ₗ[R] D.H 1 :=
    LinearEquiv.ofBijective D.hodge ⟨D.hodge_injective, LinearMap.range_eq_top.1 htop⟩
  have : Module.Finite R (globalOneForms A) := Module.Finite.equiv e.symm
  have : Module.Projective R (globalOneForms A) := Module.Projective.of_equiv e.symm
  have hrk := D.rankAtStalk_H_one
  rw [← Module.rankAtStalk_eq_of_equiv e] at hrk
  have h0 : Module.rankAtStalk (R := R) (globalOneForms A) = 0 := by
    funext x
    have hx := congrFun hrk x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    omega
  exact h ((Submodule.subsingleton_iff_eq_bot).1
    (Module.rankAtStalk_eq_zero_iff_subsingleton.1 h0))

/-- The Hodge filtration is decreasing, with `F^0 = H^1_DR(A/S)` and `F^2 = 0`. -/
theorem hodgeFiltration_antitone_top_bot :
    Antitone D.hodgeFiltration ∧ D.hodgeFiltration 0 = ⊤ ∧ D.hodgeFiltration 2 = ⊥ := by
  refine ⟨fun i j hij => ?_, by simp [hodgeFiltration], by simp [hodgeFiltration]⟩
  simp only [hodgeFiltration]
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

/-- Exactness of `0 → Lie(A^∨)^∨ → M(A) → ω_A^∨` in the middle: the kernel of the quotient map
`M(A) → ω_A^∨` is the covariant Hodge filtration of `M(A)`. -/
theorem ker_covariantHodgeQuotient :
    LinearMap.ker D.covariantHodgeQuotient = D.covariantHodgeFiltration :=
  LinearMap.ker_dualMap_eq_dualAnnihilator_range _

/-- Exactness on the right of `0 → Lie(A^∨)^∨ → M(A) → ω_A^∨ → 0`: every functional on `ω_A`
extends to `H^1_DR(A/S)`, since `ω_A` is a direct summand. -/
theorem surjective_covariantHodgeQuotient : Function.Surjective D.covariantHodgeQuotient := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range D.hodge).mkQ
    LinearMap.id (Submodule.mkQ_surjective _)
  have htfae := (LinearMap.exact_map_mkQ_range D.hodge).split_tfae D.hodge_injective
    (Submodule.mkQ_surjective _)
  obtain ⟨l, hl⟩ := (htfae.out 0 1).mp
    (⟨s, hs⟩ : ∃ s, (LinearMap.range D.hodge).mkQ ∘ₗ s = LinearMap.id)
  intro φ
  refine ⟨φ ∘ₗ l, LinearMap.ext fun x => ?_⟩
  change φ (l (D.hodge x)) = φ x
  rw [← LinearMap.comp_apply l D.hodge, hl, LinearMap.id_apply]

/-- Degenerate: if `ω_A = 0` (relative dimension `0`), then `Lie(A^∨)^∨ = M(A)`. -/
theorem covariantHodgeFiltration_eq_top_of_eq_bot (h : globalOneForms A = ⊥) :
    D.covariantHodgeFiltration = ⊤ := by
  have hr : LinearMap.range D.hodge = ⊥ := by
    refine LinearMap.range_eq_bot.2 (LinearMap.ext fun x => ?_)
    have hx : x = 0 := Subtype.ext (by simpa [h] using x.2)
    rw [hx, map_zero, LinearMap.zero_apply]
  rw [covariantHodgeFiltration, hr, Submodule.dualAnnihilator_bot]

end DeRhamCohomology

section EllipticCurve

open ComplementaryLemmas ComplementaryLemmas.DeRham FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Projective R) [W.IsElliptic]

/-- The de Rham cohomology of an elliptic curve `E` in Weierstrass form over any ring. -/
noncomputable def deRhamCohomologyCurve [GrpObj (curve W)] [IsAbelianScheme (curve W)] :
    DeRhamCohomology (curve W) :=
  let e := (EllipticDeRham.nonempty_linearEquiv_globalOneForms W).some
  let e' := (EllipticDeRham.nonempty_linearEquiv_cechCohomologyOne W).some
  let e₁ := exteriorPower.oneEquiv R
    (CohomologyOne (curve W) fun U : (curve W).left.affineOpens => U.1)
  let e₂ := e₁.trans (EllipticDeRham.nonempty_linearEquiv_cohomologyOne W).some
  have := Module.Projective.of_equiv e'
  have := EllipticDeRham.surjective_toCechCohomologyOne_curve W
  { H i := ⋀[R]^i (CohomologyOne (curve W) fun U : (curve W).left.affineOpens => U.1)
    zeroEquiv := exteriorPower.zeroEquiv R _
    oneEquiv := e₁
    hodge := e₁.symm.toLinearMap ∘ₗ formClass (EllipticDeRham.exteriorDerivative_eq_zero W)
    oneEquiv_hodge ω := ⟨_, rfl, e₁.apply_symm_apply _⟩
    hodge_injective := e₁.symm.injective.comp (EllipticDeRham.injective_formClass_curve W)
    surjective_toCechCohomologyOne := this
    finite := .equiv e₂.symm
    projective := .of_equiv e₂.symm
    projective_cokernel := projective_quotient e₁ (exact_formClass_toCechCohomologyOne _) this
    rankAtStalk_H_one := by
      rw [Module.rankAtStalk_eq_of_equiv e₂, Module.rankAtStalk_prod,
        ← Module.rankAtStalk_eq_of_equiv e, two_smul]
    exteriorPowerEquiv i _ := exteriorPowerEquiv e₁ i }

/-- Every elliptic curve in Weierstrass form is an abelian scheme, with the zero section as its
unit, that has a de Rham cohomology. -/
theorem exists_deRhamCohomology_curve : ∃ (g : GrpObj (curve W)) (_ : IsAbelianScheme (curve W)),
    g.one = zeroSection W ∧ Nonempty (DeRhamCohomology (curve W)) := by
  obtain ⟨g, hg, h⟩ := AbelianReduction.exists_isAbelianScheme_curve W
  exact ⟨g, h, hg, ⟨deRhamCohomologyCurve W⟩⟩

variable {W} [GrpObj (curve W)] [IsAbelianScheme (curve W)] (D : DeRhamCohomology (curve W))

/-- For an elliptic curve `E` over a ring `R`, `H^1_DR(E/R)` is free of rank two. -/
theorem DeRhamCohomology.nonempty_H_one_curve_equiv : Nonempty (D.H 1 ≃ₗ[R] R × R) :=
  ⟨D.oneEquiv.trans (EllipticDeRham.nonempty_linearEquiv_cohomologyOne W).some⟩

/-- The invariant differentials of an elliptic curve are free of rank one, and so is the quotient of
`H^1_DR` by them. For a line bundle `L` on `Spec R` that is not trivial the module `ω_E × L` is not
the de Rham cohomology. -/
theorem DeRhamCohomology.nonempty_quotient_curve_equiv :
    Nonempty (D.hodgeFiltration 1 ≃ₗ[R] R) ∧
      Nonempty ((D.H 1 ⧸ LinearMap.range D.hodge) ≃ₗ[R] R) := by
  obtain ⟨e⟩ := D.nonempty_hodgeFiltration_one_equiv
  obtain ⟨e'⟩ := D.nonempty_quotient_equiv
  exact ⟨⟨e.symm.trans (EllipticDeRham.nonempty_linearEquiv_globalOneForms W).some.symm⟩,
    ⟨e'.trans (EllipticDeRham.nonempty_linearEquiv_cechCohomologyOne W).some.symm⟩⟩

end EllipticCurve

end AlgebraicGeometry.AbelianScheme

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {D : Type*} [AddCommGroup D] [Module (WittVector p k) D]

local notation "σ" => (WittVector.frobenius : WittVector p k →+* WittVector p k)
local notation "σ⁻¹" =>
  (RingEquiv.symm (WittVector.frobeniusEquiv p k) : WittVector p k →+* WittVector p k)

private lemma frobenius_symm (x : WittVector p k) :
    frobenius ((frobeniusEquiv p k).symm x) = x :=
  (frobeniusEquiv p k).apply_symm_apply x

private lemma symm_frobenius (x : WittVector p k) :
    (frobeniusEquiv p k).symm (frobenius x) = x :=
  (frobeniusEquiv p k).symm_apply_apply x

/-- On `H = D^∨`, `FV = p` when `FV = p` on `D`. -/
theorem dualFrobenius_dualVerschiebung (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (hFV : ∀ d, F (V d) = (p : WittVector p k) • d) (u : Module.Dual (WittVector p k) D) :
    dualFrobenius V (dualVerschiebung F u) = (p : WittVector p k) • u := by
  refine LinearMap.ext fun a => ?_
  simp only [dualFrobenius, dualVerschiebung, LinearMap.coe_mk, AddHom.coe_mk, hFV, map_smul,
    smul_eq_mul, LinearMap.smul_apply, RingEquiv.coe_toRingHom, frobenius_symm]

/-- On `H = D^∨`, `VF = p` when `VF = p` on `D`. -/
theorem dualVerschiebung_dualFrobenius (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (hVF : ∀ d, V (F d) = (p : WittVector p k) • d) (u : Module.Dual (WittVector p k) D) :
    dualVerschiebung F (dualFrobenius V u) = (p : WittVector p k) • u := by
  refine LinearMap.ext fun a => ?_
  simp only [dualFrobenius, dualVerschiebung, LinearMap.coe_mk, AddHom.coe_mk, hVF, map_smul,
    smul_eq_mul, LinearMap.smul_apply, RingEquiv.coe_toRingHom, symm_frobenius]

/-- `Φ = V⁻¹` on `H ⊆ H_L`: `Φ(1 ⊗ Vu) = 1 ⊗ u` when `FV = p`. -/
theorem dualIsocrystalFrobenius_one_tmul_dualVerschiebung (F : D →ₛₗ[σ] D)
    (V : D →ₛₗ[σ⁻¹] D) (hFV : ∀ d, F (V d) = (p : WittVector p k) • d)
    (u : Module.Dual (WittVector p k) D) :
    dualIsocrystalFrobenius V ((1 : K(p, k)) ⊗ₜ dualVerschiebung F u) = (1 : K(p, k)) ⊗ₜ u := by
  have hp : (p : K(p, k)) ≠ 0 := by
    have h := (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p k) K(p, k))).2
      (WittVector.p_nonzero p k)
    simpa only [map_natCast] using h
  simp only [dualIsocrystalFrobenius, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply, map_one, mul_one,
    dualFrobenius_dualVerschiebung F V hFV, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  rw [Algebra.smul_def, map_natCast, mul_inv_cancel₀ hp]

/-- The Frobenius `σ` of `W(k)`, as a `σ`-linear endomorphism of the rank-one module `W(k)`. -/
noncomputable def rankOneFrob : WittVector p k →ₛₗ[σ] WittVector p k where
  toFun := σ
  map_add' := map_add _
  map_smul' c x := by simp only [smul_eq_mul, map_mul]

/-- `p σ⁻¹`, as a `σ⁻¹`-linear endomorphism of the rank-one module `W(k)`. -/
noncomputable def rankOneVer : WittVector p k →ₛₗ[σ⁻¹] WittVector p k where
  toFun x := (p : WittVector p k) * σ⁻¹ x
  map_add' x y := by simp only [map_add, mul_add]
  map_smul' c x := by simp only [smul_eq_mul, map_mul]; ring

/-- For `D = W(k)` with `(F, V) = (σ, pσ⁻¹)` (slope `0`), the dual has `F = pσ` (slope
`1`): `F` sends the identity functional to `p` times it. -/
theorem dualFrobenius_rankOneVer_id :
    dualFrobenius (rankOneVer (p := p) (k := k)) LinearMap.id =
      (p : WittVector p k) • LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  simp only [dualFrobenius, rankOneVer, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    map_mul, map_natCast, RingEquiv.coe_toRingHom, frobenius_symm, LinearMap.smul_apply,
    smul_eq_mul]

/-- For `D = W(k)` with `F = σ`, the dual has `V = σ⁻¹`, which fixes the identity
functional (so the dual of slope `0` has slope `1`). -/
theorem dualVerschiebung_rankOneFrob_id :
    dualVerschiebung (rankOneFrob (p := p) (k := k)) LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  simp only [dualVerschiebung, rankOneFrob, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    RingEquiv.coe_toRingHom, symm_frobenius]

omit [PerfectRing k p] in
private lemma natCast_ne_zero : (p : K(p, k)) ≠ 0 := FractionRing.p_nonzero p k

/-- `V_L Φ = 1` on `H_L` when `VF = p` on `D`. -/
theorem dualIsocrystalVerschiebung_dualIsocrystalFrobenius (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (hVF : ∀ d, V (F d) = (p : WittVector p k) • d) (t : DualIsocrystal (p := p) (k := k) D) :
    dualIsocrystalVerschiebung F (dualIsocrystalFrobenius V t) = t := by
  have hφ (y : K(p, k)) : (FractionRing.frobenius p k).symm (φ(p, k) y) = y :=
    (FractionRing.frobenius p k).symm_apply_apply y
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x u =>
    simp only [dualIsocrystalFrobenius, dualIsocrystalVerschiebung, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply,
      dualVerschiebung_dualFrobenius F V hVF, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, map_natCast, map_mul, map_inv₀, hφ]
    rw [← mul_assoc, mul_inv_cancel₀ natCast_ne_zero, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `Φ V_L = 1` on `H_L` when `FV = p` on `D`. -/
theorem dualIsocrystalFrobenius_dualIsocrystalVerschiebung (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (hFV : ∀ d, F (V d) = (p : WittVector p k) • d) (t : DualIsocrystal (p := p) (k := k) D) :
    dualIsocrystalFrobenius V (dualIsocrystalVerschiebung F t) = t := by
  have hφ (y : K(p, k)) : φ(p, k) ((FractionRing.frobenius p k).symm y) = y :=
    (FractionRing.frobenius p k).apply_symm_apply y
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x u =>
    simp only [dualIsocrystalFrobenius, dualIsocrystalVerschiebung, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply,
      dualFrobenius_dualVerschiebung F V hFV, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, map_natCast, hφ]
    rw [← mul_assoc, mul_inv_cancel₀ natCast_ne_zero, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `Φ` is a bijection of `H_L` (with inverse `V_L`) when `FV = VF = p` on `D`. -/
theorem bijective_dualIsocrystalFrobenius (F : D →ₛₗ[σ] D) (V : D →ₛₗ[σ⁻¹] D)
    (hFV : ∀ d, F (V d) = (p : WittVector p k) • d)
    (hVF : ∀ d, V (F d) = (p : WittVector p k) • d) :
    Function.Bijective (dualIsocrystalFrobenius V) :=
  (dualIsocrystalFrobeniusEquiv F V (dualIsocrystalVerschiebung_dualIsocrystalFrobenius F V hVF)
    (dualIsocrystalFrobenius_dualIsocrystalVerschiebung F V hFV)).bijective

/-- For `D = W(k)` with `(F, V) = (σ, pσ⁻¹)`, `Φ = p⁻¹σ ⊗ F_H` fixes `1 ⊗ id`, since
`F_H id = p id`. -/
theorem dualIsocrystalFrobenius_rankOneVer_one_tmul_id :
    dualIsocrystalFrobenius (rankOneVer (p := p) (k := k)) ((1 : K(p, k)) ⊗ₜ LinearMap.id) =
      (1 : K(p, k)) ⊗ₜ LinearMap.id := by
  simp only [dualIsocrystalFrobenius, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply, map_one, mul_one,
    dualFrobenius_rankOneVer_id, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  congr 1
  rw [Algebra.smul_def, map_natCast, mul_inv_cancel₀ natCast_ne_zero]

omit [CharP k p] [PerfectRing k p] in
/-- For `D = W(k)^n` free of rank `n`, `H_L` has dimension `n` over `K(p, k)`. -/
theorem finrank_dualIsocrystal_pi (n : ℕ) :
    Module.finrank K(p, k) (DualIsocrystal (p := p) (k := k) (Fin n → WittVector p k)) = n := by
  unfold DualIsocrystal
  rw [Module.finrank_baseChange,
    ← (Pi.basisFun (WittVector p k) (Fin n)).toDualEquiv.finrank_eq, Module.finrank_fin_fun]

omit [CharP k p] [PerfectRing k p] in
/-- Degenerate: for `D = 0`, `H_L = 0`. -/
theorem subsingleton_dualIsocrystal_punit :
    Subsingleton (DualIsocrystal (p := p) (k := k) PUnit) :=
  inferInstance

/-- Degenerate: for `D = 0`, `Φ = 0`. -/
theorem dualIsocrystalFrobenius_punit (V : PUnit →ₛₗ[σ⁻¹] PUnit) :
    dualIsocrystalFrobenius (p := p) (k := k) V = 0 :=
  LinearMap.ext fun _ => Subsingleton.elim _ _

end WittVector

namespace AlgebraicGeometry.AbelianScheme.CrystallineCohomology

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianScheme A] (c : CrystallineCohomology p A)

/-- `(D(A), F, V)` is determined by `A`: two data are identified by an isomorphism that commutes
with `F` and `V`. -/
theorem exists_equiv_D (c' : CrystallineCohomology p A) : ∃ e : c.D ≃ₗ[WittVector p k] c'.D,
    (∀ d, e (c.frob d) = c'.frob (e d)) ∧ ∀ d, e (c.ver d) = c'.ver (e d) := by
  let e := c.crystal.trans c'.crystal.symm
  have he (d : c.D) : e (c.frob d) = c'.frob (e d) := by
    apply c'.crystal.injective
    rw [c'.crystal_frob]
    change c'.crystal (c'.crystal.symm (c.crystal (c.frob d))) =
      ComplementaryLemmas.Crystalline.frobeniusOne p A (c'.crystal (c'.crystal.symm (c.crystal d)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, c.crystal_frob]
  refine ⟨e, he, fun d => ?_⟩
  have := c'.free
  refine smul_right_injective c'.D (WittVector.p_nonzero p k) ?_
  change (p : WittVector p k) • e (c.ver d) = (p : WittVector p k) • c'.ver (e d)
  rw [← c'.ver_frob, ← he, c.frob_ver, map_smul, map_smulₛₗ, map_natCast]

/-- On `H(A) = D(A)^∨`, `FV = p`, from the law `FV = p` on `D(A)`. -/
theorem dualFrobenius_dualVerschiebung (u : Module.Dual (WittVector p k) c.D) :
    WittVector.dualFrobenius c.ver (WittVector.dualVerschiebung c.frob u) =
      (p : WittVector p k) • u :=
  WittVector.dualFrobenius_dualVerschiebung c.frob c.ver c.frob_ver u

/-- On `H(A) = D(A)^∨`, `VF = p`, from the law `VF = p` on `D(A)`. -/
theorem dualVerschiebung_dualFrobenius (u : Module.Dual (WittVector p k) c.D) :
    WittVector.dualVerschiebung c.frob (WittVector.dualFrobenius c.ver u) =
      (p : WittVector p k) • u :=
  WittVector.dualVerschiebung_dualFrobenius c.frob c.ver c.ver_frob u

/-- The dual isocrystal `(H(A)_L, Φ)` of `A`: `Φ = V⁻¹` on `H(A)`. -/
theorem dualIsocrystalFrobenius_one_tmul (u : Module.Dual (WittVector p k) c.D) :
    WittVector.dualIsocrystalFrobenius c.ver
        ((1 : K(p, k)) ⊗ₜ WittVector.dualVerschiebung c.frob u) = (1 : K(p, k)) ⊗ₜ u :=
  WittVector.dualIsocrystalFrobenius_one_tmul_dualVerschiebung c.frob c.ver c.frob_ver u

/-- The `φ`-semilinear automorphism `Φ` of `H(A)_L`. -/
noncomputable def isocrystalFrobenius :
    WittVector.DualIsocrystal (p := p) (k := k) c.D ≃ᶠˡ[p, k]
      WittVector.DualIsocrystal (p := p) (k := k) c.D :=
  WittVector.dualIsocrystalFrobeniusEquiv c.frob c.ver
    (WittVector.dualIsocrystalVerschiebung_dualIsocrystalFrobenius c.frob c.ver c.ver_frob)
    (WittVector.dualIsocrystalFrobenius_dualIsocrystalVerschiebung c.frob c.ver c.frob_ver)

/-- The dual isocrystal `(H(A)_L, Φ)` of `A`, as Mathlib's isocrystal. -/
@[instance_reducible]
noncomputable def isocrystal :
    WittVector.Isocrystal p k (WittVector.DualIsocrystal (p := p) (k := k) c.D) :=
  WittVector.DualIsocrystal.isocrystal c.frob c.ver
    (WittVector.dualIsocrystalVerschiebung_dualIsocrystalFrobenius c.frob c.ver c.ver_frob)
    (WittVector.dualIsocrystalFrobenius_dualIsocrystalVerschiebung c.frob c.ver c.frob_ver)

/-- `Φ` is a bijection of `H(A)_L`. -/
theorem bijective_dualIsocrystalFrobenius :
    Function.Bijective (WittVector.dualIsocrystalFrobenius (p := p) (k := k) c.ver) :=
  WittVector.bijective_dualIsocrystalFrobenius c.frob c.ver c.frob_ver c.ver_frob

open scoped Pointwise in
/-- `D(A)` has `W(k)`-rank `2g = 2 dim ω_A`, through `D(A)/p ≅ H^1_DR(A/k)`. -/
theorem finrank_D :
    Module.finrank (WittVector p k) c.D = 2 * Module.finrank k (globalOneForms A) := by
  rw [← DeRhamCohomology.finrank_H_one c.deRham]
  have := c.free
  have := c.finite
  let N : Submodule (WittVector p k) c.D := Ideal.span {(p : WittVector p k)} • ⊤
  let b := Module.Free.chooseBasis (WittVector p k) c.D
  let v : Module.Free.ChooseBasisIndex (WittVector p k) c.D → c.deRham.H 1 :=
    fun i => c.reduction (N.mkQ (b i))
  have hc (w : WittVector p k) (d : c.D) :
      c.reduction (N.mkQ (w • d)) = WittVector.constantCoeff w • c.reduction (N.mkQ d) := by
    rw [map_smul]
    exact c.reduction_smul w _
  have hmem (d : c.D) (hd : N.mkQ d = 0) (i) : WittVector.constantCoeff (b.repr d i) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hd
    have hd' : d ∈ (p : WittVector p k) • (⊤ : Submodule (WittVector p k) c.D) := by
      rw [← Submodule.ideal_span_singleton_smul]
      exact hd
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hd'
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_natCast, CharP.cast_eq_zero,
      zero_mul]
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let w := fun j => WittVector.mk p fun _ => g j
    have hw (j) : WittVector.constantCoeff (w j) = g j := rfl
    have h0 : N.mkQ (∑ j, w j • b j) = 0 := by
      refine c.reduction.injective ?_
      rw [map_sum, map_sum, map_zero, ← hg]
      exact Finset.sum_congr rfl fun j _ => by rw [hc, hw]
    have := hmem _ h0 i
    rwa [b.repr_sum_self, hw] at this
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro h -
    obtain ⟨x, rfl⟩ := c.reduction.surjective h
    obtain ⟨d, rfl⟩ := N.mkQ_surjective x
    rw [← b.sum_repr d, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    Module.finrank_eq_card_chooseBasisIndex]

attribute [local instance] sectionsAlgebra in
/-- Oda excludes étale `D(A)`: if `ω_A ≠ 0` then `F` is not surjective on `D(A)` (a surjective `F`
gives `V D(A) = VF D(A) ⊆ p D(A)`, so `ω_A = V D(A) / p D(A) = 0`). -/
theorem not_surjective_frob (hω : globalOneForms A ≠ ⊥) : ¬ Function.Surjective c.frob := by
  intro hF
  obtain ⟨ω, hωm, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
  obtain ⟨x, hx⟩ := c.reduction.surjective (c.deRham.hodge ⟨ω, hωm⟩)
  obtain ⟨d, hd⟩ := (c.hodge_reduction x).1 (hx ▸ LinearMap.mem_range_self _ _)
  obtain ⟨e, rfl⟩ := hF d
  have h0 : x = 0 := by
    rw [← hd, c.ver_frob, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rw [h0, map_zero] at hx
  exact hne (congrArg Subtype.val (c.deRham.hodge_injective (hx.symm.trans (map_zero _).symm)))

open scoped Pointwise in
/-- Mazur: `F` maps the lift of `ω_A ⊆ H^1_DR(A/k) = D(A)/p` into `p D(A)`
(`d ≡ V e` mod `p` gives `F d ≡ FV e = p e`). -/
theorem frob_mem_of_reduction_mem_range_hodge (d : c.D)
    (hd : c.reduction (Submodule.Quotient.mk d) ∈ LinearMap.range c.deRham.hodge) :
    c.frob d ∈ (Ideal.span {(p : WittVector p k)} • ⊤ : Submodule (WittVector p k) c.D) := by
  obtain ⟨e, he⟩ := (c.hodge_reduction _).1 hd
  have hN : c.ver e - d ∈
      (Ideal.span {(p : WittVector p k)} • ⊤ : Submodule (WittVector p k) c.D) :=
    (Submodule.Quotient.eq _).1 he
  rw [Submodule.ideal_span_singleton_smul] at hN ⊢
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hN
  have hd' : d = c.ver e - (p : WittVector p k) • y := by rw [hy, sub_sub_cancel]
  rw [hd', map_sub, c.frob_ver, map_smulₛₗ, map_natCast, ← smul_sub]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

section StructureSheaf

open ComplementaryLemmas ComplementaryLemmas.DeRham ComplementaryLemmas.Crystalline

/-- The map from `D(A)` to the first cohomology `H^1(A, O_A)` of the structure sheaf. -/
noncomputable def toStructureSheaf (d : c.D) : CechCohomologyOne A fun U : A.left.affineOpens => U.1 :=
  toCechCohomologyOne A _ (c.deRham.oneEquiv (c.reduction (Submodule.Quotient.mk d)))

/-- On `H^1(A, O_A)` the Frobenius of `D(A)` acts by `p`-th powers of functions. -/
theorem toStructureSheaf_frob (d : c.D) :
    toStructureSheaf c (c.frob d) = powerOne (p := p) A _ (toStructureSheaf c d) := by
  have h := c.reduction_crystal.toCechCohomologyOne_frobeniusOne (c.crystal d)
  rwa [← c.crystal_frob, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h

/-- The map from `D(A)` to `H^1(A, O_A)` is onto. -/
theorem surjective_toStructureSheaf : Function.Surjective (toStructureSheaf c) :=
  c.deRham.surjective_toCechCohomologyOne.comp (c.deRham.oneEquiv.surjective.comp
    (c.reduction.surjective.comp (Submodule.mkQ_surjective _)))

/-- The kernel of the map from `D(A)` to `H^1(A, O_A)` is `V D(A)`. -/
theorem toStructureSheaf_eq_zero_iff (d : c.D) :
    toStructureSheaf c d = 0 ↔ ∃ e, c.ver e = d := by
  have h : toStructureSheaf c d = 0 ↔
      c.reduction (Submodule.Quotient.mk d) ∈ LinearMap.range c.deRham.hodge := by
    constructor
    · intro h
      obtain ⟨w, a, ha, hw⟩ := exists_globalOneForms_of_toCechCohomologyOne_eq_zero h
      obtain ⟨b, hb, hw'⟩ := c.deRham.oneEquiv_hodge w
      refine ⟨w, c.deRham.oneEquiv.injective (hw'.trans (.trans ?_ hw))⟩
      rw [Subtype.ext (hb.trans ha.symm)]
    · rintro ⟨w, hw⟩
      obtain ⟨b, hb, hw'⟩ := c.deRham.oneEquiv_hodge w
      rw [toStructureSheaf, ← hw, hw', toCechCohomologyOne_mk, CechCohomologyOne.mk_eq_zero]
      exact ⟨0, (map_zero _).trans (congrArg Prod.snd hb).symm⟩
  rw [h, c.hodge_reduction]
  refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨e, congrArg _ he⟩⟩
  have h' := (Submodule.Quotient.eq _).1 he.symm
  rw [Submodule.ideal_span_singleton_smul] at h'
  obtain ⟨e', -, he'⟩ := h'
  have he' : (p : WittVector p k) • e' = d - c.ver e := he'
  exact ⟨e + c.frob e', by rw [map_add, c.ver_frob, he', add_sub_cancel]⟩

/-- `F` is injective on `D(A)`. -/
theorem injective_frob : Function.Injective c.frob := by
  refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
  have := c.free
  have h := c.ver_frob d
  rw [hd, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (WittVector.p_nonzero p k)

/-- `F² D(A) ⊆ p D(A)` if and only if the `p`-th powers of functions vanish in `H^1(A, O_A)`. -/
theorem frob_frob_iff : (∀ d, ∃ e, c.frob (c.frob d) = (p : WittVector p k) • e) ↔
    ∀ x, powerOne (p := p) A (fun U : A.left.affineOpens => U.1) x = 0 := by
  constructor
  · intro h x
    obtain ⟨d, rfl⟩ := surjective_toStructureSheaf c x
    obtain ⟨e, he⟩ := h d
    rw [← toStructureSheaf_frob, toStructureSheaf_eq_zero_iff]
    exact ⟨e, injective_frob c ((c.frob_ver e).trans he.symm)⟩
  · intro h d
    obtain ⟨e, he⟩ := (toStructureSheaf_eq_zero_iff c _).1 ((toStructureSheaf_frob c d).trans (h _))
    exact ⟨e, he ▸ c.frob_ver e⟩

open FurtherNotions.WeierstrassScheme in
/-- Supersingular elliptic curves in characteristic two: for a Weierstrass curve `E` over a perfect
field, `F² D(E) ⊆ 2 D(E)` if and only if `a₁ = 0`. -/
theorem frob_frob_iff_a₁_eq_zero {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
    (W : WeierstrassCurve.Projective k) [GrpObj (curve W)] [IsAbelianScheme (curve W)]
    (c : CrystallineCohomology 2 (curve W)) :
    (∀ d, ∃ e, c.frob (c.frob d) = (2 : WittVector 2 k) • e) ↔ W.a₁ = 0 := by
  obtain ⟨b, hb, h⟩ := EllipticDeRham.exists_powerOne_eq W
  refine (frob_frob_iff c).trans ⟨fun h0 => hb.1 ?_, fun h0 x => ?_⟩
  · change W.a₁ • b = (0 : k) • b
    rw [← h, h0, zero_smul]
  · obtain ⟨r, rfl⟩ := hb.2 x
    change powerOne (p := 2) (curve W) _ (r • b) = 0
    rw [map_smulₛₗ, h, h0, zero_smul, smul_zero]

end StructureSheaf

end AlgebraicGeometry.AbelianScheme.CrystallineCohomology

namespace AlgebraicGeometry.AbelianScheme

attribute [local instance] sectionsAlgebra

/-- The trivial group scheme `S ⟶ S`, the unit object of `Over S`, is an abelian scheme
(of relative dimension `0`). -/
theorem isAbelianScheme_tensorUnit (S : Scheme.{u}) : IsAbelianScheme (𝟙_ (Over S)) := by
  have hc : GeometricallyConnected (𝟙 S) := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have : IsIso snd := h.isIso_snd_of_isIso
    exact (Homeomorph.connectedSpace_iff (Scheme.homeoOfIso (asIso snd))).2 inferInstance
  have hs : Smooth (𝟙 S) := inferInstance
  have hp : IsProper (𝟙 S) := inferInstance
  exact { toSmooth := hs, toIsProper := hp, toGeometricallyConnected := hc }

attribute [local instance] isAbelianScheme_tensorUnit

/-- The de Rham cohomology of the trivial abelian scheme `Spec R ⟶ Spec R`: `R` in degree `0`,
`0` in positive degrees. -/
def trivialDeRhamH (R : Type u) : ℕ → Type u
  | 0 => R
  | _ + 1 => PUnit

instance trivialDeRhamH.addCommGroup (R : Type u) [CommRing R] :
    (i : ℕ) → AddCommGroup (trivialDeRhamH R i)
  | 0 => inferInstanceAs (AddCommGroup R)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

instance trivialDeRhamH.module (R : Type u) [CommRing R] :
    (i : ℕ) → Module R (trivialDeRhamH R i)
  | 0 => inferInstanceAs (Module R R)
  | _ + 1 => inferInstanceAs (Module R PUnit)

instance trivialDeRhamH.subsingleton (R : Type u) (n : ℕ) :
    Subsingleton (trivialDeRhamH R (n + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

private lemma exteriorPower_eq_bot_of_subsingleton {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Subsingleton M] {i : ℕ} (hi : i ≠ 0) : ⋀[R]^i M = ⊥ := by
  change LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M) ^ i = ⊥
  rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]), Submodule.bot_pow hi]

/-- The affine opens of the trivial abelian scheme have a largest member, without one-forms: their
first Čech–de Rham cohomology vanishes. -/
theorem subsingleton_cohomologyOne_tensorUnit (R : Type u) [CommRing R] :
    Subsingleton (ComplementaryLemmas.DeRham.CohomologyOne (𝟙_ (Over (Spec (.of R))))
      fun U : (𝟙_ (Over (Spec (.of R)))).left.affineOpens => U.1) :=
  haveI := subsingleton_kaehler_tensorUnit R
  ComplementaryLemmas.DeRham.subsingleton_cohomologyOne
    (⟨⊤, isAffineOpen_top (Spec (.of R))⟩ : (𝟙_ (Over (Spec (.of R)))).left.affineOpens)
    fun _ => le_top

/-- `H^•_DR` of the trivial abelian scheme `Spec R ⟶ Spec R`, any commutative ring `R`:
`H^0 = R`, `H^i = 0` for `i ≥ 1`, and the edge map from `ω_A = 0` is injective. -/
noncomputable def deRhamCohomologyTensorUnit (R : Type u) [CommRing R] :
    DeRhamCohomology (𝟙_ (Over (Spec (.of R)))) where
  H := trivialDeRhamH R
  addCommGroup := trivialDeRhamH.addCommGroup R
  module := trivialDeRhamH.module R
  zeroEquiv := LinearEquiv.refl R R
  oneEquiv :=
    haveI := subsingleton_cohomologyOne_tensorUnit R
    LinearEquiv.ofSubsingleton (trivialDeRhamH R 1) _
  hodge := 0
  oneEquiv_hodge ω := by
    have hω := (globalOneForms_tensorUnit_eq_bot R).le ω.2
    rw [Submodule.mem_bot] at hω
    have := subsingleton_cohomologyOne_tensorUnit R
    exact ⟨0, by rw [hω]; rfl, Subsingleton.elim _ _⟩
  surjective_toCechCohomologyOne :=
    haveI : Subsingleton (ComplementaryLemmas.DeRham.CechCohomologyOne (𝟙_ (Over (Spec (.of R))))
        fun U : (𝟙_ (Over (Spec (.of R)))).left.affineOpens => U.1) :=
      ComplementaryLemmas.DeRham.subsingleton_cechCohomologyOne
        (⟨⊤, isAffineOpen_top (Spec (.of R))⟩ : (𝟙_ (Over (Spec (.of R)))).left.affineOpens)
        fun _ => le_top
    Function.surjective_to_subsingleton _
  hodge_injective x y _ := by
    have hx := (globalOneForms_tensorUnit_eq_bot R).le x.2
    have hy := (globalOneForms_tensorUnit_eq_bot R).le y.2
    rw [Submodule.mem_bot] at hx hy
    exact Subtype.ext (hx.trans hy.symm)
  finite := inferInstanceAs (Module.Finite R PUnit)
  projective := inferInstanceAs (Module.Projective R PUnit)
  projective_cokernel := by
    have : Subsingleton (trivialDeRhamH R 1 ⧸ LinearMap.range
        (0 : globalOneForms (𝟙_ (Over (Spec (.of R)))) →ₗ[R] trivialDeRhamH R 1)) :=
      (Submodule.mkQ_surjective _).subsingleton
    exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (trivialDeRhamH R 1) _)
  rankAtStalk_H_one := by
    have : Subsingleton (globalOneForms (𝟙_ (Over (Spec (.of R))))) :=
      (Submodule.subsingleton_iff_eq_bot).2 (globalOneForms_tensorUnit_eq_bot R)
    rw [Module.rankAtStalk_eq_zero_of_subsingleton, Module.rankAtStalk_eq_zero_of_subsingleton,
      smul_zero]
  exteriorPowerEquiv
    | 0, hi => absurd hi (by norm_num)
    | n + 1, _ =>
      haveI : Subsingleton (⋀[R]^(n + 1) (trivialDeRhamH R 1)) :=
        (Submodule.subsingleton_iff_eq_bot).2 (exteriorPower_eq_bot_of_subsingleton n.succ_ne_zero)
      LinearEquiv.ofSubsingleton _ _

/-- Degenerate: every `H^•_DR` of the trivial abelian scheme `Spec R ⟶ Spec R` (relative
dimension `0`) has `H^i_DR = 0` for all `i ≥ 1`, by the rank law at `i = 1` and
`H^i_DR = ⋀^i H^1_DR` at `i ≥ 2`. -/
theorem DeRhamCohomology.subsingleton_H_tensorUnit (R : Type u) [CommRing R]
    (D : DeRhamCohomology (𝟙_ (Over (Spec (.of R))))) (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (D.H i) := by
  have : Subsingleton (globalOneForms (𝟙_ (Over (Spec (.of R))))) :=
    (Submodule.subsingleton_iff_eq_bot).2 (globalOneForms_tensorUnit_eq_bot R)
  have h1 : Subsingleton (D.H 1) := by
    have h := D.rankAtStalk_H_one
    rw [Module.rankAtStalk_eq_zero_of_subsingleton (M := globalOneForms _), smul_zero] at h
    exact Module.rankAtStalk_eq_zero_iff_subsingleton.1 h
  rcases Nat.lt_or_ge i 2 with h | h
  · obtain rfl : i = 1 := by omega
    exact h1
  · have : Subsingleton (⋀[R]^i (D.H 1)) := (Submodule.subsingleton_iff_eq_bot).2
      (exteriorPower_eq_bot_of_subsingleton (by omega))
    exact (D.exteriorPowerEquiv i h).toEquiv.subsingleton

/-- Degenerate witness: `H^•_DR` of the trivial abelian scheme `Spec ℚ ⟶ Spec ℚ`. -/
noncomputable def deRhamCohomologyTensorUnitRat : DeRhamCohomology (𝟙_ (Over (Spec (.of ℚ)))) :=
  deRhamCohomologyTensorUnit ℚ

/-- The first crystalline cohomology of the trivial abelian scheme `Spec k ⟶ Spec k` vanishes. -/
theorem subsingleton_crystal_tensorUnit (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] :
    Subsingleton (ComplementaryLemmas.Crystalline.CohomologyOne p (𝟙_ (Over (Spec (.of k))))) :=
  ComplementaryLemmas.Crystalline.subsingleton_cohomologyOne_point p k

open ComplementaryLemmas ComplementaryLemmas.Crystalline in
/-- On the trivial abelian scheme every crystalline cocycle has a de Rham value. -/
theorem exists_isDeRhamValue_tensorUnit (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] (f : cocycles p (𝟙_ (Over (Spec (.of k))))) :
    ∃ c : LinearMap.ker (DeRham.differentialOne (𝟙_ (Over (Spec (.of k))))
      fun U : (𝟙_ (Over (Spec (.of k)))).left.affineOpens => U.1), IsDeRhamValue p f c.1 := by
  have := subsingleton_crystal_tensorUnit p k
  have h0 : CohomologyOne.mk p _ f = 0 := Subsingleton.elim _ _
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨f, hf⟩ := f
  obtain rfl : coboundary p _ g = f := hg
  exact ⟨⟨_, DeRham.differentialOne_differentialZero _ _ _⟩, isDeRhamValue_coboundary p g hf⟩

/-- `D(A) = 0` for the trivial abelian scheme over a perfect field `k` of characteristic `p`,
with `F = V = 0`, `D/pD = 0 = H^1_DR` and `ω_A = 0 = V D/pD`. -/
noncomputable def crystallineCohomologyTensorUnit (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : CrystallineCohomology p (𝟙_ (Over (Spec (.of k)))) where
  deRham := deRhamCohomologyTensorUnit k
  D := PUnit
  crystal :=
    haveI := subsingleton_crystal_tensorUnit p k
    LinearEquiv.ofSubsingleton PUnit (ComplementaryLemmas.Crystalline.CohomologyOne p _)
  frob := 0
  crystal_frob _ := (subsingleton_crystal_tensorUnit p k).elim _ _
  ver := 0
  frob_ver _ := Subsingleton.elim _ _
  ver_frob _ := Subsingleton.elim _ _
  reduction :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 0
      left_inv := fun x => by
        induction x using Submodule.Quotient.induction_on with
        | H x => exact congrArg (Submodule.Quotient.mk (p := _)) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  reduction_smul _ _ := rfl
  reduction_crystal f := (exists_isDeRhamValue_tensorUnit p k f).imp fun _ hc =>
    ⟨hc, (subsingleton_cohomologyOne_tensorUnit k).elim _ _⟩
  hodge_reduction _ := iff_of_true ⟨0, (trivialDeRhamH.subsingleton k 0).elim _ _⟩
    ⟨0, Subsingleton.elim _ _⟩

/-- Degenerate witness: `D(A) = 0` for the trivial abelian scheme `Spec 𝔽₂ ⟶ Spec 𝔽₂`. -/
noncomputable def crystallineCohomologyTensorUnitZModTwo :
    CrystallineCohomology 2 (𝟙_ (Over (Spec (.of (ZMod 2))))) :=
  crystallineCohomologyTensorUnit 2 (ZMod 2)

end AlgebraicGeometry.AbelianScheme

