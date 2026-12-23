/-
Diffeomorphisms of smooth domains of signed submanifolds given by signed maps.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.SignedFrames
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Maps of domains of signed submanifolds

Mutually inverse maps of the ambient space which are smooth on two submanifolds and exchange a
smooth domain of the one with a smooth domain of the other give a diffeomorphism of the domains.
For signs in `ℤˣ` it preserves the orientations by the signs if the maps are signed maps.

## Main definitions

* `Bridge.Bord2.domainDiffeomorph`: the diffeomorphism.

## Main results

* `Bridge.Bord2.preserves_comap_domainMap`: it preserves orientations.
* `Canon.SignedSubmanifold.IsSignedMap.conj`: signed maps conjugated by a diffeomorphism.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ} {M N : SignedSubmanifold ε d V}

/-- A signed map conjugated by a diffeomorphism is a signed map of the transported
submanifolds. -/
theorem IsSignedMap.conj {f : V → V} (hf : IsSignedMap f M N) (e : V ≃ₜ V')
    (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm) :
    IsSignedMap (e ∘ f ∘ e.symm) (M.transport e h h') (N.transport e h h') :=
  (isSignedMap_map (Retractable.ofHomeomorph e h h') (subset_univ N.carrier)).comp
    (hf.comp (isSignedMap_map_inv (Retractable.ofHomeomorph e h h') (subset_univ M.carrier)))

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type} [TopologicalSpace K] [ChartedSpace H K]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {K' : Type} [TopologicalSpace K'] [ChartedSpace H' K']
  {ιK : K → V} {ιK' : K' → V} {A A' : Set V} {f g : V → V}

/-- The map of smooth domains given by a map of the ambient space. -/
def domainMap (h : ∀ k, f (ιK k) ∈ range ιK') (k : K) : K' :=
  (h k).choose

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K] [TopologicalSpace K'] in
/-- The map of smooth domains covers the map of the ambient space. -/
theorem domainMap_spec (h : ∀ k, f (ιK k) ∈ range ιK') (k : K) :
    ιK' (domainMap h k) = f (ιK k) :=
  (h k).choose_spec

/-- A map smooth on a submanifold containing a smooth domain gives a smooth map of domains. -/
theorem contMDiff_domainMap (hK : IsSmoothDomain I ιK) (hA : ∀ k, ιK k ∈ A)
    (hK' : IsSmoothDomain I' ιK') (hf : ContDiffOn ℝ ∞ f A) (h : ∀ k, f (ιK k) ∈ range ιK') :
    ContMDiff I I' ∞ (domainMap h) :=
  hK'.contMDiff_of_comp ((hf.contMDiffOn.comp_contMDiff hK.contMDiff hA).congr (domainMap_spec h))

/-- Mutually inverse maps of the ambient space, smooth on two sets containing two smooth domains
and exchanging them, give a diffeomorphism of the domains. -/
def domainDiffeomorph (hK : IsSmoothDomain I ιK) (hA : ∀ k, ιK k ∈ A)
    (hK' : IsSmoothDomain I' ιK') (hA' : ∀ k, ιK' k ∈ A') (hf : ContDiffOn ℝ ∞ f A)
    (hg : ContDiffOn ℝ ∞ g A') (h : ∀ k, f (ιK k) ∈ range ιK') (h' : ∀ k, g (ιK' k) ∈ range ιK)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g A') : K ≃ₘ^∞⟮I, I'⟯ K' where
  toFun := domainMap h
  invFun := domainMap h'
  left_inv k := hK.injective
    ((domainMap_spec h' _).trans ((congrArg g (domainMap_spec h k)).trans (hgf (hA k))))
  right_inv k := hK'.injective
    ((domainMap_spec h _).trans ((congrArg f (domainMap_spec h' k)).trans (hfg (hA' k))))
  contMDiff_toFun := contMDiff_domainMap hK hA hK' hf h
  contMDiff_invFun := contMDiff_domainMap hK' hA' hK hg h'

/-- The diffeomorphism of the domains covers the map of the ambient space. -/
theorem domainDiffeomorph_apply (hK : IsSmoothDomain I ιK) (hA : ∀ k, ιK k ∈ A)
    (hK' : IsSmoothDomain I' ιK') (hA' : ∀ k, ιK' k ∈ A') (hf : ContDiffOn ℝ ∞ f A)
    (hg : ContDiffOn ℝ ∞ g A') (h : ∀ k, f (ιK k) ∈ range ιK') (h' : ∀ k, g (ιK' k) ∈ range ιK)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g A') (k : K) :
    ιK' (domainDiffeomorph hK hA hK' hA' hf hg h h' hgf hfg k) = f (ιK k) :=
  domainMap_spec h k

/-- A signed map gives an orientation-preserving map of domains oriented by the signs. -/
theorem preserves_comap_domainMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I 1 K] [IsManifold I' 1 K'] {d : ℕ} {P P' : SignedSubmanifold ℤˣ d V}
    {pK : K → P.Space} {pK' : K' → P'.Space} (hp : ContMDiff I (𝓡 d) ∞ pK)
    (hpd : ∀ k, Function.Bijective (mfderiv I (𝓡 d) pK k)) (hp' : ContMDiff I' (𝓡 d) ∞ pK')
    (hpd' : ∀ k, Function.Bijective (mfderiv I' (𝓡 d) pK' k)) {ψ : K → K'}
    (hψ : ContMDiff I I' ∞ ψ) (hf : SignedSubmanifold.IsSignedMap f P P')
    (hcomm : ∀ k, P'.incl (pK' (ψ k)) = f (P.incl (pK k))) :
    ((Manifold.Orientation.ofOther P.orientation).comap pK (hp.of_le (by simp)) hpd).Preserves
      ((Manifold.Orientation.ofOther P'.orientation).comap pK' (hp'.of_le (by simp)) hpd') ψ := by
  intro k
  set F : P.Space → P'.Space := fun p => P'.point (f (P.incl p)) (hf.1 (P.incl_mem p))
  have hF : ContMDiff (𝓡 d) (𝓡 d) ∞ F :=
    P'.contMDiff_of_incl (P.contMDiff_comp_incl hf.2.1)
  have hFo := (Manifold.Orientation.preserves_ofOther_iff _ _ F).2
    (hf.isOrientationPreserving (g := F) fun _ => rfl)
  have he : F ∘ pK = pK' ∘ ψ := funext fun j => P'.incl_injective (hcomm j).symm
  have hcomp := Manifold.Orientation.PreservesAt.comp (hFo (pK k))
    (Manifold.Orientation.preserves_comap _ _ (hp.of_le (by simp)) hpd k)
    ((hF _).mdifferentiableAt (by simp)) ((hp k).mdifferentiableAt (by simp))
  rw [he] at hcomp
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ (hp'.of_le (by simp)) hpd' (ψ k)) hcomp
    ((hp' _).mdifferentiableAt (by simp)) ((hψ k).mdifferentiableAt (by simp))

end Bridge.Bord2
