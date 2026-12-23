import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Free

/-!
# Vector bundles from finite projective sections

A quasi-coherent module whose sections on some affine open around each point form a finite
projective module over the functions is a vector bundle.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isFrame_of_projective`.
* `AlgebraicGeometry.Scheme.Modules.isVectorBundle_of_projective`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry ClassicalLanglands.CurveBridge

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]

/-- Sections which form a basis on an affine open form a frame there. -/
theorem isFrame_of_bijective {U : X.Opens} (hU : IsAffineOpen U) {ι : Type} [Fintype ι]
    {e : ι → Γ(M, U)} (he : Function.Bijective (frameMap M e le_rfl)) : IsFrame M e := by
  refine isFrame_of_isBasis fun x hx W hxW => ?_
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  refine ⟨X.basicOpen f, X.basicOpen_le f, hxf, hf, ?_⟩
  have he' : Function.Bijective fun a : ι → Γ(X, U) => ∑ i, a i • e i := by
    convert he using 1
    funext a
    exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (res_self (e i)).symm
  exact (isBaseChangeMap_res_basicOpen M hU f).bijective_sum_smul he'

/-- A finite projective module of sections has a basis on a basic open around each point. -/
theorem exists_isFrame_of_projective {U : X.Opens} (hU : IsAffineOpen U)
    [Module.Finite Γ(X, U) Γ(M, U)] [Module.Projective Γ(X, U) Γ(M, U)] {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (n : ℕ) (e : Fin n → Γ(M, V)), IsFrame M e := by
  have : Module.FinitePresentation Γ(X, U) Γ(M, U) :=
    Module.finitePresentation_of_projective _ _
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let A := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl Γ(M, U)
  have : Module.Flat A N := Module.Flat.localizedModule p.primeCompl
  have : Module.Finite A N := Module.Finite.of_isLocalizedModule p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl Γ(M, U))
  have : Module.Free A N := Module.free_of_flat_of_isLocalRing
  obtain ⟨g, hg, b, -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl Γ(M, U)) A (Module.finBasis A N)
  have hxg : x ∈ X.basicOpen g := by
    have hpre : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen g]
      exact hg
    have hmem : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen g := hpre
    rwa [hU.fromSpec_primeIdealOf] at hmem
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  let ε := Localization.algEquiv (Submonoid.powers g) Γ(X, X.basicOpen g)
  let : Module Γ(X, U) Γ(M, X.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) Γ(M, X.basicOpen g) :=
    .of_algebraMap_smul fun _ _ => rfl
  let ρ : Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen g) :=
    { (M.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom with
      map_smul' := fun r x => M.map_smul (homOfLE (X.basicOpen_le g)) r x }
  have : IsLocalizedModule (Submonoid.powers g) ρ :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) Γ(X, X.basicOpen g) ρ).2
      ((isBaseChangeMap_res_basicOpen M hU g).isBaseChange rfl ρ fun _ => rfl)
  let e' := IsLocalizedModule.iso (Submonoid.powers g) ρ
  let : Module (Localization.Away g) Γ(M, X.basicOpen g) :=
    Module.compHom _ ε.toRingEquiv.toRingHom
  have : IsScalarTower Γ(X, U) (Localization.Away g) Γ(M, X.basicOpen g) :=
    .of_algebraMap_smul fun a z => by
      change ε (algebraMap _ _ a) • z = _
      rw [ε.commutes]
      rfl
  let E := e'.extendScalarsOfIsLocalization (Submonoid.powers g) (Localization.Away g)
  refine ⟨_, hxg, _, fun i => E (b i), isFrame_of_bijective (hU.basicOpen g) ?_⟩
  have h : frameMap M (fun i => E (b i)) le_rfl =
      E ∘ b.equivFun.symm ∘ fun a i => ε.symm (a i) := by
    funext a
    simp only [frameMap, Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (E.map_smul (ε.symm (a i)) (b i)).symm
    change a i • _ = ε (ε.symm (a i)) • E (b i)
    rw [ε.apply_symm_apply]
    exact congrArg (a i • ·) (res_self (E (b i)))
  rw [h]
  exact E.bijective.comp (b.equivFun.symm.bijective.comp
    (Function.Bijective.piMap fun _ => ε.symm.bijective))

/-- A quasi-coherent module with finite projective sections on an affine open around each point
is a vector bundle. -/
theorem isVectorBundle_of_projective (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
    Module.Finite Γ(X, U) Γ(M, U) ∧ Module.Projective Γ(X, U) Γ(M, U)) : M.IsVectorBundle :=
  isVectorBundle_of_frames fun x => by
    obtain ⟨U, hx, hU, _, _⟩ := h x
    exact exists_isFrame_of_projective hU hx

end AlgebraicGeometry.Scheme.Modules
