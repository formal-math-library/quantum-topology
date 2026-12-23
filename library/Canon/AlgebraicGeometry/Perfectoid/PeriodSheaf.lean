import Canon.Lemmas.ComplementaryLemmas.PeriodRing.AdicDerivation
import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Perfectoid.BDeRham
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.ValuationSubring


universe u v w

open TensorProduct

namespace ValuationSubring

variable {K : Type u} [Field K] [TopologicalSpace K]

def IsOpenBounded (A : ValuationSubring K) : Prop :=
  IsOpen (A : Set K) ∧ TopologicalRing.IsBounded (A : Set K)

end ValuationSubring

namespace PeriodSheaf

section Completed

variable (R : Type u) [CommRing R] (p : ℕ)

abbrev CompletedPlus : Type u :=
  AdicCompletion (Ideal.span {(p : R)}) R


instance isAdicComplete_adicCompletion_span_natCast :
    IsAdicComplete (Ideal.span {(p : AdicCompletion (Ideal.span {(p : R)}) R)})
      (AdicCompletion (Ideal.span {(p : R)}) R) := by
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {(p : R)})
    (Submodule.fg_span_singleton _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h


abbrev Completed : Type u :=
  Localization.Away (p : CompletedPlus R p)

abbrev CompletedTilt [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]
    (ϖ : PreTilt (CompletedPlus R p) p) : Type u :=
  Localization.Away ϖ

end Completed

section DeRham

variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]

abbrev BdRPlus (θ : A →+* B) : Type v :=
  AdicCompletion (RingHom.ker θ) A

abbrev BdR (θ : A →+* B) (ξ : A) : Type v :=
  Localization.Away (algebraMap A (BdRPlus θ) ξ)

noncomputable def BdR.fil (θ : A →+* B) (ξ : A) (i : ℤ) : Submodule (BdRPlus θ) (BdR θ ξ) :=
  (Submodule.span (BdRPlus θ)
      {algebraMap (BdRPlus θ) (BdR θ ξ) (algebraMap A (BdRPlus θ) ξ) ^ i.toNat}).comap
    (LinearMap.mulLeft (BdRPlus θ)
      (algebraMap (BdRPlus θ) (BdR θ ξ) (algebraMap A (BdRPlus θ) ξ) ^ (-i).toNat))

end DeRham

section Inf

variable {W A Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [AddCommGroup Ω] [Module A Ω]
  [Module W Ω] [IsScalarTower W A Ω]

/-- The `B`-linear extension of a derivation `d : A → Ω` to the algebraic tensor product `A ⊗_W B`,
with values in `(A ⊗_W B) ⊗_A Ω ≅ Ω ⊗_W B`: `∇(a ⊗ b) = (1 ⊗ b) ⊗ d a`. -/
noncomputable def connectionInfOB (d : Derivation W A Ω) (Binf : Type u) [CommRing Binf]
    [Algebra W Binf] : A ⊗[W] Binf →ₗ[W] (A ⊗[W] Binf) ⊗[A] Ω :=
  (((AlgebraTensorModule.cancelBaseChange W A A Ω Binf).symm ≪≫ₗ
    TensorProduct.comm A Ω (A ⊗[W] Binf)).restrictScalars W).toLinearMap ∘ₗ
      LinearMap.rTensor Binf d.toLinearMap

end Inf

end PeriodSheaf

namespace ComplementaryLemmas

open PeriodSheaf

section Inf

variable (p : ℕ) {W A Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [AddCommGroup Ω]
  [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]

theorem connectionInfOB_tmul (d : Derivation W A Ω) {Binf : Type u} [CommRing Binf]
    [Algebra W Binf] (a : A) (b : Binf) :
    connectionInfOB d Binf (a ⊗ₜ b) = ((1 : A) ⊗ₜ b) ⊗ₜ d a := by
  simp only [connectionInfOB, LinearEquiv.restrictScalars_toLinearMap, LinearMap.coe_comp,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, Derivation.coeFn_coe, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, comm_tmul]

/-- `connectionInfOB` as a derivation of the ring `A ⊗_W B`. -/
noncomputable def derivationInf (d : Derivation W A Ω) (Binf : Type u) [CommRing Binf]
    [Algebra W Binf] : Derivation W (A ⊗[W] Binf) ((A ⊗[W] Binf) ⊗[A] Ω) :=
  Derivation.mk' (connectionInfOB d Binf) fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, zero_smul, smul_zero, add_zero]
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, smul_zero, zero_smul, add_zero]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', smul_add, add_smul]; abel
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, connectionInfOB_tmul, Derivation.leibniz,
          tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul]
        rw [mul_comm b' b]

/-- The ideal `(p)` of `R_i⁺ ⊗_{W(κ)} 𝔸_inf`, for which the tensor product is completed. -/
abbrev tensorIdeal (p : ℕ) (W A Ainf : Type u) [CommRing W] [CommRing A] [Algebra W A]
    [CommRing Ainf] [Algebra W Ainf] : Ideal (A ⊗[W] Ainf) :=
  Ideal.span {(p : A ⊗[W] Ainf)}

theorem tensorIdeal_le_comap {Ainf O : Type u} [CommRing Ainf] [Algebra W Ainf] [CommRing O]
    (f : A ⊗[W] Ainf →+* O) : tensorIdeal p W A Ainf ≤ (Ideal.span {(p : O)}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).mpr (by
    rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)

/-- The ring `(R_i⁺ ⊗̂_{W(κ)} 𝔸_inf)[1/p]`, for `W = W(κ)`, `A = R_i⁺` and `Ainf = 𝔸_inf`: the
tensor product is completed `p`-adically, and then `p` is inverted. The latter is written as the
localisation at the powers of `p ∈ A`, so that the ring is an algebra over
`R_i = R_i⁺[1/p] = Localization.Away (p : A)`. -/
abbrev CompletedOBinf (p : ℕ) (W A Ainf : Type u) [CommRing W] [CommRing A] [Algebra W A]
    [CommRing Ainf] [Algebra W Ainf] : Type u :=
  Localization (Algebra.algebraMapSubmonoid
    (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)) (Submonoid.powers (p : A)))

/-- The differentials with coefficients in `CompletedOBinf`: `(R_i⁺ ⊗ 𝔸_inf) ⊗_{R_i⁺} Ω`, completed
`p`-adically, with `p` inverted. -/
abbrev CompletedOBinfOmega (p : ℕ) (W A Ainf : Type u) [CommRing W] [CommRing A] [Algebra W A]
    [CommRing Ainf] [Algebra W Ainf] (Ω : Type u) [AddCommGroup Ω] [Module A Ω] : Type u :=
  CompletedOBinf p W A Ainf ⊗[AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)]
    AdicCompletion (tensorIdeal p W A Ainf) ((A ⊗[W] Ainf) ⊗[A] Ω)

variable (d : Derivation W A Ω)

/-- The derivation `d : R_i → Ω¹(U_i) = R_i ⊗ Ω` that extends `d : R_i⁺ → Ω`. -/
noncomputable def derivationInvertP :
    Derivation W (Localization.Away (p : A)) (Localization.Away (p : A) ⊗[A] Ω) :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away (p : A))
    (Submonoid.powers (p : A))
  etaleDerivation (Localization.Away (p : A)) d

/-- The connection of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]`, for a derivation `d : R_i⁺ → Ω`: the derivation
`∇(a ⊗ b) = (1 ⊗ b) ⊗ d a` of `R_i⁺ ⊗ 𝔸_inf`, extended to the `p`-adic completion and then to the
localisation at `p`. -/
noncomputable def connectionCompleted (Ainf : Type u) [CommRing Ainf] [Algebra W Ainf] :
    Derivation W (CompletedOBinf p W A Ainf) (CompletedOBinfOmega p W A Ainf Ω) :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := CompletedOBinf p W A Ainf)
    (Algebra.algebraMapSubmonoid (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf))
      (Submonoid.powers (p : A)))
  haveI := isScalarTower_adicCompletion (k := W) (M := (A ⊗[W] Ainf) ⊗[A] Ω)
    (tensorIdeal p W A Ainf)
  etaleDerivation (CompletedOBinf p W A Ainf)
    (adicDerivation (tensorIdeal p W A Ainf) (derivationInf d Ainf))

theorem connectionCompleted_algebraMap {Ainf : Type u} [CommRing Ainf] [Algebra W Ainf]
    (x : A ⊗[W] Ainf) :
    connectionCompleted p d Ainf (algebraMap _ _ x) =
      1 ⊗ₜ AdicCompletion.of _ _ (connectionInfOB d Ainf x) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := CompletedOBinf p W A Ainf)
    (Algebra.algebraMapSubmonoid (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf))
      (Submonoid.powers (p : A)))
  have := isScalarTower_adicCompletion (k := W) (M := (A ⊗[W] Ainf) ⊗[A] Ω)
    (tensorIdeal p W A Ainf)
  rw [connectionCompleted, IsScalarTower.algebraMap_apply (A ⊗[W] Ainf)
    (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)) (CompletedOBinf p W A Ainf),
    etaleDerivation_algebraMap]
  exact congrArg _ (adicDerivation_of _ _ x)

end Inf

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O]

/-- `θ : 𝔹_inf → O[1/p]`, the extension of `θ : 𝔸_inf → O` to `𝔹_inf = 𝔸_inf[1/p]`. -/
noncomputable def thetaInvertP (θ : Ainf →ₐ[W] O) :
    Localization.Away (p : Ainf) →+* Localization.Away (p : O) :=
  Localization.awayLift ((algebraMap O _).comp θ.toRingHom) (p : Ainf)
    (by simpa using IsLocalization.Away.algebraMap_isUnit (p : O))

/-- The map `𝔹_inf = 𝔸_inf[1/p] → (R_i⁺ ⊗̂ 𝔸_inf)[1/p]`, `b ↦ 1 ⊗ b`. -/
noncomputable def binfToCompleted :
    Localization.Away (p : Ainf) →+* CompletedOBinf p W A Ainf :=
  Localization.awayLift ((algebraMap (A ⊗[W] Ainf) (CompletedOBinf p W A Ainf)).comp
    (Algebra.TensorProduct.includeRight (R := W) (A := A)).toRingHom) (p : Ainf) (by
      simpa using IsLocalization.map_units (CompletedOBinf p W A Ainf)
        (⟨_, (p : A), Submonoid.mem_powers _, rfl⟩ : Algebra.algebraMapSubmonoid
          (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)) (Submonoid.powers (p : A))))

theorem binfToCompleted_algebraMap (b : Ainf) :
    binfToCompleted (W := W) (A := A) p (algebraMap Ainf (Localization.Away (p : Ainf)) b) =
      algebraMap (A ⊗[W] Ainf) (CompletedOBinf p W A Ainf) (1 ⊗ₜ b) := by
  rw [binfToCompleted, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  rfl

variable [IsAdicComplete (Ideal.span {(p : O)}) O] (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- `θ_O : (R_i⁺ ⊗̂ 𝔸_inf)[1/p] → Ô_X(U) = O[1/p]`, the continuous extension of
`a ⊗ b ↦ ι(a) θ(b)`, for `ι : R_i⁺ → O` and Fontaine's `θ : 𝔸_inf → O`, where `O = Ô_X⁺(U)` is
`p`-adically complete. -/
noncomputable def thetaO :
    CompletedOBinf p W A Ainf →+* Localization.Away (p : O) :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid
      (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)) (Submonoid.powers (p : A)))
    (g := (algebraMap O (Localization.Away (p : O))).comp
      (adicExtend (tensorIdeal p W A Ainf) (Ideal.span {(p : O)})
        (Algebra.TensorProduct.productMap ι θ).toRingHom (tensorIdeal_le_comap p _))) (by
    rintro ⟨_, _, ⟨n, rfl⟩, rfl⟩
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : O))
      (p : O)).pow n)

theorem thetaO_algebraMap (x : A ⊗[W] Ainf) :
    thetaO p ι θ (algebraMap _ _ x) =
      algebraMap O _ (Algebra.TensorProduct.productMap ι θ x) := by
  rw [thetaO, IsScalarTower.algebraMap_apply (A ⊗[W] Ainf)
    (AdicCompletion (tensorIdeal p W A Ainf) (A ⊗[W] Ainf)) (CompletedOBinf p W A Ainf),
    IsLocalization.lift_eq, RingHom.comp_apply]
  exact congrArg _ (adicExtend_of _ _ _ _ x)

theorem thetaO_comp_binfToCompleted :
    (thetaO p ι θ).comp (binfToCompleted p) = thetaInvertP p θ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf)) (RingHom.ext fun b => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, binfToCompleted_algebraMap,
    thetaO_algebraMap, thetaInvertP, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  rfl

theorem ker_thetaInvertP_le :
    RingHom.ker (thetaInvertP p θ) ≤ (RingHom.ker (thetaO p ι θ)).comap (binfToCompleted p) :=
  fun b hb => by
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, thetaO_comp_binfToCompleted]
    exact hb

end ComplementaryLemmas

namespace PeriodSheaf

open ComplementaryLemmas

section Structural

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The kernel of `θ_O : (R_i⁺ ⊗̂ 𝔸_inf)[1/p] → Ô_X(U)`. -/
noncomputable abbrev kerThetaO (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) :
    Ideal (CompletedOBinf p W A Ainf) :=
  RingHom.ker (thetaO p ι θ)

/-- The ring `OB_dR⁺(U)` of the positive structural de Rham sheaf on an affinoid perfectoid
`U = lim U_i`, `U_i = Spa(R_i, R_i⁺)`: the completion of `(R_i⁺ ⊗̂_{W(κ)} 𝔸_inf(U))[1/p]` along the
kernel of `θ_O`. The sheaf is associated to the colimit of these rings over `i`; only the ring of
one `U_i` is defined here. (When `U_i` has étale coordinates, it is a power series ring over
`𝔹_dR⁺(U)` in as many variables, hence the same for all later `i`.)
See more: caraiani-scholze-generic-part p.14
Convention: the tensor product is completed `p`-adically before `p` is inverted, as in the corrigendum to Scholze's `p`-adic Hodge theory for rigid-analytic varieties (Forum of Mathematics, Pi 4 (2016), e6); the page completes the algebraic tensor product, in which more than `𝔹_dR⁺` is horizontal. -/
def OBdRPlus (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) : Type u :=
  AdicCompletion (kerThetaO p ι θ) (CompletedOBinf p W A Ainf)

/-- `OB_dR⁺ ⊗ Ω¹`, completed along `ker θ_O`, where `Ω` is a module over `R_i⁺` with
`Ω[1/p] = Ω¹(U_i)` (the completion changes nothing when `Ω[1/p]` is finite projective). -/
def OBdRPlusOmega (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (Ω : Type u) [AddCommGroup Ω]
    [Module A Ω] : Type u :=
  AdicCompletion (kerThetaO p ι θ) (CompletedOBinfOmega p W A Ainf Ω)

section Instances

variable (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) {Ω : Type u} [AddCommGroup Ω] [Module A Ω]

noncomputable instance : CommRing (OBdRPlus p ι θ) :=
  inferInstanceAs (CommRing (AdicCompletion _ _))

noncomputable instance {R : Type*} [CommRing R] [Algebra R (CompletedOBinf p W A Ainf)] :
    Algebra R (OBdRPlus p ι θ) :=
  inferInstanceAs (Algebra R (AdicCompletion _ _))

noncomputable instance : AddCommGroup (OBdRPlusOmega p ι θ Ω) :=
  inferInstanceAs (AddCommGroup (AdicCompletion _ _))

noncomputable instance : Module (OBdRPlus p ι θ) (OBdRPlusOmega p ι θ Ω) :=
  inferInstanceAs (Module (AdicCompletion _ _) (AdicCompletion _ _))

noncomputable instance {R : Type*} [CommRing R] [Algebra R (CompletedOBinf p W A Ainf)] :
    Module R (OBdRPlusOmega p ι θ Ω) :=
  inferInstanceAs (Module R (AdicCompletion _ (CompletedOBinfOmega p W A Ainf Ω)))

instance {R : Type*} [CommRing R] [Algebra R (CompletedOBinf p W A Ainf)] :
    IsScalarTower R (OBdRPlus p ι θ) (OBdRPlusOmega p ι θ Ω) :=
  isScalarTower_adicCompletion _

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R (CompletedOBinf p W A Ainf)]
  [Algebra R' (CompletedOBinf p W A Ainf)] [Algebra R R']
  [IsScalarTower R R' (CompletedOBinf p W A Ainf)]

instance : IsScalarTower R R' (OBdRPlus p ι θ) :=
  inferInstanceAs (IsScalarTower R R' (AdicCompletion _ _))

instance : IsScalarTower R R' (OBdRPlusOmega p ι θ Ω) :=
  inferInstanceAs (IsScalarTower R R' (AdicCompletion _ (CompletedOBinfOmega p W A Ainf Ω)))

end Instances

/-- The ring `OB_dR(U) = OB_dR⁺(U)[1/ξ]` of the structural de Rham sheaf, for a generator `ξ` of
`ker θ`.
See more: caraiani-scholze-generic-part p.14 -/
abbrev OBdR (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (ξ : Ainf) : Type u :=
  Localization.Away (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ))

variable (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- The structure map `𝔹_dR⁺ → OB_dR⁺`, `b ↦ 1 ⊗ b`. -/
noncomputable def BdRPlus.toOBdRPlus : BdRPlus (thetaInvertP p θ) →+* OBdRPlus p ι θ :=
  adicMap (RingHom.ker (thetaInvertP p θ)) (kerThetaO p ι θ) (binfToCompleted p)
    (ker_thetaInvertP_le p ι θ)

/-- The filtration `Fil^i OB_dR⁺` by the powers of `ker θ_O`: the kernel of the map to
`(R_i⁺ ⊗̂ 𝔸_inf)[1/p] / (ker θ_O)^i`. -/
noncomputable def OBdRPlus.fil (i : ℕ) : Ideal (OBdRPlus p ι θ) :=
  show Ideal (AdicCompletion (kerThetaO p ι θ) (CompletedOBinf p W A Ainf)) from
    RingHom.ker (AdicCompletion.evalₐ (kerThetaO p ι θ) i)

/-- The filtration `Fil^i OB_dR = Σ_j ξ⁻ʲ Fil^{i+j} OB_dR⁺`. -/
noncomputable def OBdR.fil (ξ : Ainf) (i : ℤ) : Submodule (OBdRPlus p ι θ) (OBdR p ι θ ξ) :=
  Submodule.span (OBdRPlus p ι θ) {z | ∃ j : ℕ, ∃ x ∈ OBdRPlus.fil p ι θ (i + j).toNat,
    z = IsLocalization.mk' _ x
      (⟨_, j, rfl⟩ : Submonoid.powers (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ)))}

variable {Ω : Type u} [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]
  (d : Derivation W A Ω)

/-- The connection `∇ : OB_dR⁺ → OB_dR⁺ ⊗ Ω¹`, for a derivation `d : R_i⁺ → Ω`: the extension of
the connection of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]` to the completion along `ker θ_O`. -/
noncomputable def connection : Derivation W (OBdRPlus p ι θ) (OBdRPlusOmega p ι θ Ω) :=
  adicDerivation (kerThetaO p ι θ) (connectionCompleted p d Ainf)

/-- The connection of `OB_dR = OB_dR⁺[1/ξ]`: the extension of the connection of `OB_dR⁺`. -/
noncomputable def connectionOBdR (ξ : Ainf) :
    Derivation W (OBdR p ι θ ξ) (OBdR p ι θ ξ ⊗[OBdRPlus p ι θ] OBdRPlusOmega p ι θ Ω) :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := OBdR p ι θ ξ)
    (Submonoid.powers (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ)))
  etaleDerivation (OBdR p ι θ ξ) (connection p ι θ d)

end Structural

end PeriodSheaf

namespace ComplementaryLemmas

open PeriodSheaf

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

theorem toOBdRPlus_algebraMap (b : Ainf) :
    BdRPlus.toOBdRPlus p ι θ (algebraMap _ _ (algebraMap Ainf (Localization.Away (p : Ainf)) b)) =
      algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ b) :=
  (adicMap_of (RingHom.ker (thetaInvertP p θ)) (kerThetaO p ι θ) (binfToCompleted p)
    (ker_thetaInvertP_le p ι θ) _).trans
      (congrArg (AdicCompletion.of _ _) (binfToCompleted_algebraMap p b))

/-- The map `(R_i⁺ ⊗ 𝔸_inf) ⊗ Ω → OB_dR⁺ ⊗ Ω¹` into the completion. -/
noncomputable def infOmegaToOBdRPlus (Ω : Type u) [AddCommGroup Ω] [Module A Ω] :
    (A ⊗[W] Ainf) ⊗[A] Ω →ₗ[A ⊗[W] Ainf] OBdRPlusOmega p ι θ Ω where
  toFun x := AdicCompletion.of (kerThetaO p ι θ) (CompletedOBinfOmega p W A Ainf Ω)
    ((1 : CompletedOBinf p W A Ainf) ⊗ₜ AdicCompletion.of _ _ x)
  map_add' x y := by rw [map_add, tmul_add, map_add]; rfl
  map_smul' a x := by
    have := isScalarTower_adicCompletion (k := A ⊗[W] Ainf) (M := (A ⊗[W] Ainf) ⊗[A] Ω)
      (tensorIdeal p W A Ainf)
    rw [map_smul, tmul_smul, LinearMap.map_smul_of_tower]
    rfl

/-- The map `Ω¹(U_i) = R_i ⊗ Ω → OB_dR⁺ ⊗ Ω¹`, `ω ↦ 1 ⊗ ω`. -/
noncomputable def omegaToOBdRPlus (Ω : Type u) [AddCommGroup Ω] [Module A Ω] :
    Localization.Away (p : A) ⊗[A] Ω →ₗ[Localization.Away (p : A)] OBdRPlusOmega p ι θ Ω :=
  LinearMap.liftBaseChange (Localization.Away (p : A))
    ((infOmegaToOBdRPlus p ι θ Ω).restrictScalars A ∘ₗ TensorProduct.mk A (A ⊗[W] Ainf) Ω 1)

variable {Ω : Type u} [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]
  (d : Derivation W A Ω)

theorem connection_algebraMap (x : A ⊗[W] Ainf) :
    connection p ι θ d (algebraMap _ (OBdRPlus p ι θ) x) =
      infOmegaToOBdRPlus p ι θ Ω (connectionInfOB d Ainf x) :=
  (adicDerivation_of (kerThetaO p ι θ) _ (algebraMap (A ⊗[W] Ainf) _ x)).trans
    (congrArg _ (connectionCompleted_algebraMap p d x))

theorem connection_algebraMap_away (r : Localization.Away (p : A)) :
    connection p ι θ d (algebraMap _ (OBdRPlus p ι θ) r) =
      omegaToOBdRPlus p ι θ Ω (derivationInvertP p d r) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away (p : A))
    (Submonoid.powers (p : A))
  refine eq_of_leibniz_of_isLocalization (Submonoid.powers (p : A))
    (f := fun r => connection p ι θ d (algebraMap _ (OBdRPlus p ι θ) r))
    (g := fun r => omegaToOBdRPlus p ι θ Ω (derivationInvertP p d r)) (fun x y => ?_)
    (fun x y => ?_) (fun a => ?_) r
  · rw [map_mul, Derivation.leibniz, algebraMap_smul, algebraMap_smul]
  · rw [Derivation.leibniz, map_add, map_smul, map_smul]
  · rw [derivationInvertP, etaleDerivation_algebraMap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (A ⊗[W] Ainf) (OBdRPlus p ι θ), connection_algebraMap,
      Algebra.TensorProduct.algebraMap_apply, connectionInfOB_tmul, omegaToOBdRPlus,
      LinearMap.liftBaseChange_tmul, one_smul]
    rfl

end ComplementaryLemmas

namespace PeriodSheaf

open ComplementaryLemmas

section Structural

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- The structure map `𝔹_dR → OB_dR`. -/
noncomputable def BdR.toOBdR (ξ : Ainf) :
    BdR (thetaInvertP p θ) (algebraMap Ainf _ ξ) →+* OBdR p ι θ ξ :=
  Localization.awayLift
    ((algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)).comp (BdRPlus.toOBdRPlus p ι θ))
    (algebraMap _ (BdRPlus (thetaInvertP p θ)) (algebraMap Ainf _ ξ)) (by
      rw [RingHom.comp_apply, toOBdRPlus_algebraMap]
      exact IsLocalization.Away.algebraMap_isUnit _)

variable {Ω : Type u} [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]
  (d : Derivation W A Ω)

/-- The connection `∇ ⊗ 1 + 1 ⊗ ∇_E` on `OB_dR⁺ ⊗_{R_i} E`, for an `R_i`-module `E` with a
connection `∇_E` over `d : R_i → Ω¹(U_i)`. -/
noncomputable def connectionTensor {E : Type u} [AddCommGroup E]
    [Module (Localization.Away (p : A)) E]
    (nablaE : E →+ (Localization.Away (p : A) ⊗[A] Ω) ⊗[Localization.Away (p : A)] E)
    (hE : ∀ (a : Localization.Away (p : A)) (e : E),
      nablaE (a • e) = a • nablaE e + derivationInvertP p d a ⊗ₜ e) :
    OBdRPlus p ι θ ⊗[Localization.Away (p : A)] E →+
      OBdRPlusOmega p ι θ Ω ⊗[Localization.Away (p : A)] E :=
  pullbackConnection (connection p ι θ d) (derivationInvertP p d) (omegaToOBdRPlus p ι θ Ω)
    (connection_algebraMap_away p ι θ d) nablaE hE

end Structural

section Lattices

abbrev EtaleLattice (Zp Bp L : Type u) [CommRing Zp] [CommRing Bp] [Algebra Zp Bp]
    [AddCommGroup L] [Module Zp L] : Type u :=
  Bp ⊗[Zp] L

/-- The de Rham lattice `M₀ = (OB_dR⁺ ⊗_{R_i} E)^{∇ = 0}` of an `R_i`-module `E` with a connection
`∇_E`: the horizontal elements for `∇ ⊗ 1 + 1 ⊗ ∇_E`.
See more: caraiani-scholze-generic-part p.14 -/
noncomputable def deRhamLattice (p : ℕ) {W A Ainf O Ω E : Type u} [CommRing W] [CommRing A]
    [Algebra W A] [CommRing Ainf] [Algebra W Ainf] [CommRing O] [Algebra W O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [AddCommGroup Ω] [Module A Ω] [Module W Ω]
    [IsScalarTower W A Ω] [AddCommGroup E] [Module (Localization.Away (p : A)) E]
    (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (d : Derivation W A Ω)
    (nablaE : E →+ (Localization.Away (p : A) ⊗[A] Ω) ⊗[Localization.Away (p : A)] E)
    (hE : ∀ (a : Localization.Away (p : A)) (e : E),
      nablaE (a • e) = a • nablaE e + derivationInvertP p d a ⊗ₜ e) :
    AddSubgroup (OBdRPlus p ι θ ⊗[Localization.Away (p : A)] E) :=
  (connectionTensor p ι θ d nablaE hE).ker

def hodgeTateFil {Bp V : Type u} [CommRing Bp] [AddCommGroup V] [Module Bp V] (ξ : Bp)
    (M : Submodule Bp V) (F : ℤ → Submodule Bp V) (i : ℤ) :
    Submodule Bp (M ⧸ Ideal.span {ξ} • (⊤ : Submodule Bp M)) :=
  ((F (-i)).comap M.subtype).map (Ideal.span {ξ} • (⊤ : Submodule Bp M)).mkQ

end Lattices

end PeriodSheaf
