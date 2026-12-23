import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.LocalFrames

/-!
# Scaled frames of bundles on affine opens

The sections of a module locally free of rank `r` on an affine open have near every prime a
frame with cleared denominators.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.exists_scaledFrame`.
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_scaledFrame`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite Module ClassicalLanglands.CurveBridge DetCohomology.Weil

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens}

/-- A frame near the point of a prime gives a scaled frame at the prime. -/
theorem exists_scaledFrame_of_isFrame (hM : M.IsVectorBundle) (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(Y, U)) {r : ℕ} {W : Y.Opens} (hW : hU.fromSpec p ∈ W)
    {e : Fin r → Γ(M, W)} (he : IsFrame M e) :
    ∃ f ∉ p.asIdeal, ∃ (e' : Fin r → Γ(M, U)) (φ : Fin r → Γ(M, U) →ₗ[Γ(Y, U)] Γ(Y, U)),
      IsScaledFrame f e' φ := by
  have := hM.isQuasicoherent
  have hmem : hU.fromSpec p ∈ U := by
    have : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨_, hW⟩ hmem
  have := (hM.finitePresentation_and_flat hU).1
  have := hU.isLocalization_basicOpen g
  have hloc := isLocalizingOn_of_isAffineOpen (M := M) hU
  let : Module Γ(Y, U) Γ(M, Y.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen g))
  have : IsScalarTower Γ(Y, U) Γ(Y, Y.basicOpen g) Γ(M, Y.basicOpen g) :=
    .of_algebraMap_smul fun _ _ => rfl
  let ρ : Γ(M, U) →ₗ[Γ(Y, U)] Γ(M, Y.basicOpen g) :=
    { (M.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom with
      map_smul' := fun r x => M.map_smul (homOfLE (Y.basicOpen_le g)) r x }
  have : IsLocalizedModule.Away g ρ := by
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun y => ?_)
      (fun x hx => hloc.exists_torsion g x hx)
    · exact (IsLocalization.Away.algebraMap_isUnit g).map
        (Algebra.lsmul Γ(Y, U) Γ(Y, U) Γ(M, Y.basicOpen g) : Γ(Y, Y.basicOpen g) →ₐ[_] _)
    · obtain ⟨n, x, hx⟩ := hloc.exists_lift g y
      exact ⟨n, x, (hx.trans (congrArg (· • y) (map_pow _ g n).symm)).symm⟩
  obtain ⟨n, e', φ, h⟩ := exists_frame_powers g ρ (he.basis hgW)
  refine ⟨g ^ n, fun hn => ?_, e', φ, h⟩
  have hp : p ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen g := hxg
  rw [hU.fromSpec_preimage_basicOpen] at hp
  exact hp (p.isPrime.mem_of_pow_mem n hn)

/-- Scaled frames of a bundle of rank `r` near every prime of an affine open. -/
theorem IsLocallyFreeOfRank.exists_scaledFrame {r : ℕ} (hM : M.IsLocallyFreeOfRank r)
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(Y, U)) :
    ∃ f ∉ p.asIdeal, ∃ (e : Fin r → Γ(M, U)) (φ : Fin r → Γ(M, U) →ₗ[Γ(Y, U)] Γ(Y, U)),
      IsScaledFrame f e φ := by
  obtain ⟨W, hW, e, he⟩ := exists_frame_fin hM (hU.fromSpec p)
  exact exists_scaledFrame_of_isFrame hM.isVectorBundle hU p hW he

/-- Scaled generators of a line bundle near every prime of an affine open. -/
theorem IsInvertible.exists_scaledFrame (hM : M.IsInvertible) (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(Y, U)) :
    ∃ f ∉ p.asIdeal, ∃ (e : Fin 1 → Γ(M, U)) (φ : Fin 1 → Γ(M, U) →ₗ[Γ(Y, U)] Γ(Y, U)),
      IsScaledFrame f e φ := by
  obtain ⟨W, hW, e, he⟩ := hM.exists_isGenerator (hU.fromSpec p)
  exact exists_scaledFrame_of_isFrame hM.isVectorBundle hU p hW (isGenerator_iff_isFrame.1 he)

end AlgebraicGeometry.Scheme.Modules
