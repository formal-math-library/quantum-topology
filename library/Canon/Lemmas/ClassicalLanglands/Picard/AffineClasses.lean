import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackTilde
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.InvertibleCriterion
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundle
import Mathlib.RingTheory.PicardGroup

/-!
# Classes of line bundles on an affine scheme

The classes of line bundles on `Spec R` form the Picard group of `R`: a line bundle corresponds to
its module of global sections, and an invertible module to the associated sheaf.

## Main results

* `AlgebraicGeometry.Scheme.LineClass.picEquiv`.
-/

universe u

open CategoryTheory Opposite TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {R S : CommRingCat.{u}}

namespace Modules

/-- Numbers act on global sections as global functions. -/
theorem smul_Spec_top (L : (Spec R).Modules) (r : R) (x : Γ(L, ⊤)) :
    r • x = (ΓSpecIso R).inv r • x := by
  rw [smul_Spec_def]
  exact congr($((Spec R).presheaf.map_id (op ⊤)) _ • x)

/-- The global sections of a line bundle on `Spec R` form an invertible `R`-module. -/
theorem IsInvertible.invertible_sections_Spec {L : (Spec R).Modules} (hL : L.IsInvertible) :
    Module.Invertible R Γ(L, ⊤) :=
  have := hL.invertible_sections (isAffineOpen_top (Spec R))
  .of_ringEquiv (ΓSpecIso R).symm.commRingCatIsoToRingEquiv (smul_Spec_top L)

/-- The sheaf of an invertible module is a line bundle. -/
theorem isInvertible_tilde (M : ModuleCat.{u} R) [Module.Invertible R M] :
    (tilde M).IsInvertible :=
  isInvertible_of_invertible_sections fun _ ↦ ⟨⊤, isAffineOpen_top _, trivial,
    have : Module.Invertible R Γ(tilde M, ⊤) := .congr (tilde.isoTop M).toLinearEquiv
    .of_ringEquiv (ΓSpecIso R).commRingCatIsoToRingEquiv fun b m ↦ by
      rw [smul_Spec_top]
      exact congr($((ΓSpecIso R).hom_inv_id) b • m).symm⟩

/-- The global sections of a tensor product of quasi-coherent modules on `Spec R`. -/
theorem nonempty_tensorObj_sections_equiv (L N : (Spec R).Modules) [L.IsQuasicoherent]
    [N.IsQuasicoherent] : Nonempty (Γ(tensorObj L N, ⊤) ≃ₗ[R] Γ(L, ⊤) ⊗[R] Γ(N, ⊤)) := by
  have : CompatibleSMul R Γ(Spec R, ⊤) Γ(L, ⊤) Γ(N, ⊤) := ⟨fun a x y ↦ by
    obtain ⟨r, rfl⟩ := (ΓSpecIso R).symm.commRingCatIsoToRingEquiv.surjective a
    exact (congrArg (· ⊗ₜ[R] y) (smul_Spec_top L r x)).symm.trans
      ((smul_tmul r x y).trans (congrArg (x ⊗ₜ[R] ·) (smul_Spec_top N r y)))⟩
  have : CompatibleSMul Γ(Spec R, ⊤) R Γ(L, ⊤) Γ(N, ⊤) := ⟨fun r x y ↦ by
    rw [smul_Spec_top, smul_Spec_top, smul_tmul]⟩
  let e : Γ(L, ⊤) ⊗[Γ(Spec R, ⊤)] Γ(N, ⊤) →ₗ[R] Γ(tensorObj L N, ⊤) :=
    { tensorProductSection L N ⊤ with
      map_smul' := fun r z ↦ by
        have h : r • z = (ΓSpecIso R).inv r • z := by
          induction z with
          | zero => rw [smul_zero, smul_zero]
          | tmul x y => rw [smul_tmul', smul_tmul', smul_Spec_top]
          | add x y hx hy => rw [smul_add, smul_add, hx, hy]
        exact (congrArg _ h).trans ((tensorProductSection_smul L N ⊤ _ z).trans
          (smul_Spec_top _ r _).symm) }
  exact ⟨(LinearEquiv.ofBijective e (bijective_tensorProductSection L N (isAffineOpen_top _))).symm
    ≪≫ₗ TensorProduct.equivOfCompatibleSMul R Γ(Spec R, ⊤) R Γ(L, ⊤) Γ(N, ⊤)⟩

end Modules

namespace LineClass

open Modules

/-- The class of the module of global sections of a line bundle on `Spec R`. -/
def toPic : (Spec R).LineClass →* CommRing.Pic R where
  toFun := Quotient.lift (fun L : (Spec R).LineBundle ↦
    have := L.2.invertible_sections_Spec
    CommRing.Pic.mk R Γ(L.1, ⊤)) fun L N ⟨e⟩ ↦
      have := L.2.invertible_sections_Spec
      have := N.2.invertible_sections_Spec
      CommRing.Pic.mk_eq_mk_iff.2 ⟨(moduleSpecΓFunctor.mapIso e).toLinearEquiv⟩
  map_one' :=
    have := (isInvertible_unit (Spec R)).invertible_sections_Spec
    CommRing.Pic.mk_eq_one_iff.2 ⟨(tilde.isoTop (ModuleCat.of R R)).symm.toLinearEquiv⟩
  map_mul' a b := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨N, hN, rfl⟩ := mk_surjective b
    have := hL.invertible_sections_Spec
    have := hN.invertible_sections_Spec
    have := (hL.tensorObj hN).invertible_sections_Spec
    have := hL.isQuasicoherent
    have := hN.isQuasicoherent
    exact (CommRing.Pic.mk_eq_mk_iff.2 (nonempty_tensorObj_sections_equiv L N)).trans
      CommRing.Pic.mk_tensor

theorem toPic_tilde (M : ModuleCat.{u} R) [Module.Invertible R M] :
    toPic (mk (tilde M) (isInvertible_tilde M)) = CommRing.Pic.mk R M :=
  have := (isInvertible_tilde M).invertible_sections_Spec
  CommRing.Pic.mk_eq_mk_iff.2 ⟨(tilde.isoTop M).symm.toLinearEquiv⟩

/-- **Line bundles on an affine scheme**: their classes form the Picard group of the ring, by
global sections. -/
def picEquiv : (Spec R).LineClass ≃* CommRing.Pic R :=
  .ofBijective toPic ⟨fun a b h ↦ by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨N, hN, rfl⟩ := mk_surjective b
    have := hL.invertible_sections_Spec
    have := hN.invertible_sections_Spec
    have := hL.isQuasicoherent
    have := hN.isQuasicoherent
    obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.1 h
    let i := asIso N.fromTildeΓ
    exact mk_eq_mk_iff.2 ⟨(asIso L.fromTildeΓ).symm ≪≫
      (tilde.functor R).mapIso (LinearEquiv.toModuleIso e) ≪≫ i⟩,
    fun M ↦ ⟨_, (toPic_tilde (ModuleCat.of R M)).trans CommRing.Pic.mk_eq_self⟩⟩

/-- A line bundle corresponds to its module of global sections. -/
theorem picEquiv_mk {L : (Spec R).Modules} (hL : L.IsInvertible) :
    have := hL.invertible_sections_Spec
    picEquiv (mk L hL) = CommRing.Pic.mk R Γ(L, ⊤) :=
  rfl

/-- The sheaf of an invertible module corresponds to the module. -/
theorem picEquiv_tilde (M : ModuleCat.{u} R) [Module.Invertible R M] :
    picEquiv (mk (tilde M) (isInvertible_tilde M)) = CommRing.Pic.mk R M :=
  toPic_tilde M

/-- Inverse images of line bundles along a map of affine schemes are base changes of modules. -/
theorem picEquiv_pullback (φ : R ⟶ S) (c : (Spec R).LineClass) :
    picEquiv (pullback (Spec.map φ) c) = CommRing.Pic.mapRingHom φ.hom (picEquiv c) := by
  obtain ⟨M, rfl⟩ := picEquiv.symm.surjective c
  have hM := (picEquiv_tilde (ModuleCat.of R M)).trans CommRing.Pic.mk_eq_self
  rw [picEquiv.apply_symm_apply, ← picEquiv.eq_symm_apply.2 hM]
  let := φ.hom.toAlgebra
  let N := (Modules.pullback (Spec.map φ)).obj (tilde (ModuleCat.of R M))
  have := ((isInvertible_tilde (ModuleCat.of R M)).pullback (Spec.map φ)).invertible_sections_Spec
  let : Module R Γ(N, ⊤) := Module.compHom _ φ.hom
  have : IsScalarTower R S Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have h := isBaseChangeMap_pullbackTildeUnit φ (ModuleCat.of R M)
  let f : M →ₗ[R] Γ(N, ⊤) := { pullbackTildeUnit φ (ModuleCat.of R M) with map_smul' := h.map_smul }
  exact CommRing.Pic.mk_eq_mk_iff.2 ⟨(h.isBaseChange rfl f fun _ ↦ rfl).equiv.symm⟩

end LineClass

end AlgebraicGeometry.Scheme
