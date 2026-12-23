import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Sections of vector bundles on affine opens

A vector bundle is quasi-coherent and its sections over an affine open form a finite projective
module over the functions.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.isQuasicoherent`.
* `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.moduleFinite`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.projective`.
* `AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands.CurveBridge

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- A vector bundle is quasi-coherent. -/
theorem IsVectorBundle.isQuasicoherent (hM : M.IsVectorBundle) : M.IsQuasicoherent := by
  obtain ⟨q, hq, -⟩ := hM
  exact q.quasiCoherentData.isQuasicoherent

/-- A locally free module of finite rank is a vector bundle. -/
theorem IsLocallyFreeOfRank.isVectorBundle {n : ℕ} (h : M.IsLocallyFreeOfRank n) :
    M.IsVectorBundle := by
  obtain ⟨q, hq, hn⟩ := h
  exact ⟨q, hq, { isFiniteType := fun i => { finite := Finite.of_equiv _ (hn i).some.symm } }⟩

/-- The free module of finite rank is a vector bundle. -/
theorem isVectorBundle_freeModule (X : Scheme.{u}) (n : ℕ) :
    IsVectorBundle (X := X) (SheafOfModules.free (ULift.{u} (Fin n))) :=
  (show IsLocallyFreeOfRank n _ from
    ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
      inferInstance, fun _ => ⟨Equiv.ulift⟩⟩).isVectorBundle

/-- The linear bijection given by a frame. -/
def frameEquiv {ι : Type*} [Fintype ι] {U : X.Opens} {e : ι → Γ(M, U)} (he : IsFrame M e)
    {V : X.Opens} (h : V ≤ U) : (ι → Γ(X, V)) ≃ₗ[Γ(X, V)] Γ(M, V) :=
  LinearEquiv.ofBijective
    { toFun := frameMap M e h
      map_add' := fun a b => by simp [frameMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [frameMap, Finset.smul_sum, smul_smul] }
    (he V h)

/-- On an affine open the sections of a vector bundle are finitely presented and flat. -/
theorem IsVectorBundle.finitePresentation_and_flat (hM : M.IsVectorBundle) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Module.FinitePresentation Γ(X, U) Γ(M, U) ∧ Module.Flat Γ(X, U) Γ(M, U) := by
  have := hM.isQuasicoherent
  have hloc := isLocalizingOn_of_isAffineOpen (M := M) hU
  let s : Set Γ(X, U) :=
    {g | ∃ (V : X.Opens) (_ : X.basicOpen g ≤ V) (n : ℕ) (e : Fin n → Γ(M, V)), IsFrame M e}
  have hs : Ideal.span s = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro z hz
    obtain ⟨V, hzV, n, e, he⟩ := exists_frame_of_isVectorBundle hM z
    obtain ⟨g, hgV, hzg⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
    exact Opens.mem_iSup.mpr ⟨⟨g, V, hgV, n, e, he⟩, hzg⟩
  let : ∀ g : s, Module Γ(X, U) Γ(M, X.basicOpen g.1) := fun g =>
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen g.1))
  have : ∀ g : s, IsScalarTower Γ(X, U) Γ(X, X.basicOpen g.1) Γ(M, X.basicOpen g.1) :=
    fun g => .of_algebraMap_smul fun _ _ => rfl
  have : ∀ g : s, IsLocalization.Away g.1 Γ(X, X.basicOpen g.1) :=
    fun g => hU.isLocalization_basicOpen g.1
  let ρ : ∀ g : s, Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen g.1) := fun g =>
    { (M.presheaf.map (homOfLE (X.basicOpen_le g.1)).op).hom with
      map_smul' := fun r x => M.map_smul (homOfLE (X.basicOpen_le g.1)) r x }
  have : ∀ g : s, IsLocalizedModule.Away g.1 (ρ g) := fun g => by
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun y => ?_)
      (fun x hx => hloc.exists_torsion g.1 x hx)
    · exact (IsLocalization.Away.algebraMap_isUnit g.1).map
        (Algebra.lsmul Γ(X, U) Γ(X, U) Γ(M, X.basicOpen g.1) : Γ(X, X.basicOpen g.1) →ₐ[_] _)
    · obtain ⟨n, x, hx⟩ := hloc.exists_lift g.1 y
      exact ⟨n, x, (hx.trans (congrArg (· • y) (map_pow _ g.1 n).symm)).symm⟩
  have hfree : ∀ g : s, Module.Free Γ(X, X.basicOpen g.1) Γ(M, X.basicOpen g.1) ∧
      Module.FinitePresentation Γ(X, X.basicOpen g.1) Γ(M, X.basicOpen g.1) := fun g => by
    obtain ⟨V, h, n, e, he⟩ := g.2
    exact ⟨Module.Free.of_equiv (frameEquiv he h),
      Module.FinitePresentation.of_equiv (frameEquiv he h)⟩
  refine ⟨Module.FinitePresentation.of_localizationSpan' s hs
      (Rₚ := fun g => Γ(X, X.basicOpen g.1)) ρ fun g => ?_,
    Module.flat_of_isLocalized_span _ _ s hs (fun g => Γ(M, X.basicOpen g.1)) ρ fun g => ?_⟩
  · exact (hfree g).2
  · have := (hfree g).1
    have : Module.Flat Γ(X, U) Γ(X, X.basicOpen g.1) :=
      IsLocalization.flat _ (Submonoid.powers g.1)
    exact Module.Flat.trans Γ(X, U) Γ(X, X.basicOpen g.1) Γ(M, X.basicOpen g.1)

/-- On an affine open the sections of a vector bundle form a finite module. -/
theorem IsVectorBundle.moduleFinite (hM : M.IsVectorBundle) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) Γ(M, U) :=
  have := (hM.finitePresentation_and_flat hU).1
  inferInstance

/-- On an affine open the sections of a vector bundle form a projective module. -/
theorem IsVectorBundle.projective (hM : M.IsVectorBundle) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Projective Γ(X, U) Γ(M, U) :=
  have := (hM.finitePresentation_and_flat hU).1
  have := (hM.finitePresentation_and_flat hU).2
  Module.Flat.projective_of_finitePresentation

end AlgebraicGeometry.Scheme.Modules
