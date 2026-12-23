/-
A prime period rotation type map of the 3-sphere fixes no knotted circle.
-/
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.NoPeriodicExterior
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.PieceData
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.Separating
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.SurfaceTorus
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.PeriodicExterior
import Canon.Bridge.Proofs.SmithConjecture.Reduction

/-!
# The Smith conjecture from the hyperbolisation of atoroidal manifolds

A knot fixed by an orientation-preserving map of prime period of the 3-sphere would give a
periodic exterior in which inner tori separate, injective closed surfaces with non-trivial group
are tori and the sides of smooth inner tori are periodic exteriors again, which is impossible.
With the reduction to prime periods this proves both forms of the Smith conjecture, given the
hyperbolisation of atoroidal manifolds with toral boundary.

## Main results

* `SmithConjecture.isUnknotInSphere_of_hyperbolisation`
* `SmithConjecture.fixedPoints_isUnknotted_of_hyperbolisation`
* `SmithConjecture.isUnknotted_of_forall_fixed_of_hyperbolisation`
-/

open Set Metric Function Topology NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SmithConjecture

variable
  (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M],
    Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
    Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
    Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
    (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
    Nonempty (M ≃ₜ (Circle × Circle) × I) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)

include hyp

/-- **The prime case**: the fixed circle of an orientation-preserving map of prime period of the
3-sphere is unknotted, given hyperbolisation. -/
theorem isUnknotInSphere_of_hyperbolisation (K : Knot.Link (𝓡 3) S3 1)
    (g : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (p : ℕ) (hp : p.Prime) (hper : (⇑g)^[p] = id) (hne : ⇑g ≠ id)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hfix : fixedPoints g = K.carrier) : Canon.IsUnknotInSphere K.carrier := by
  by_contra hK
  obtain ⟨T, M, _, _, _, _, _, _, π, hM, hgX, ⟨ζ, hζ, hrot⟩, hcov, hsurj, hfib, -, hvs, hvb,
    hπd⟩ := Knot.exists_isPeriodicExterior g.contMDiff hor hp hper hne hfix hK
  refine false_of_torus_surfaces hyp hM (fun F hF ↦ hM.not_isPreconnected_compl hF)
    (fun S hS hSc hb hi ⟨y, hy⟩ ↦ (exists_torus_preimage T hp g.contMDiff hper hfix
      hζ.pow_eq_one hrot hgX hvs hvb hcov hsurj hfib hπd hM.isToralPiece hS hSc hb hi y).1)
    fun F C hFs hF hC hCc hfr hCb hbd hCX ↦ ?_
  obtain ⟨⟨c, hc, hint, hr⟩, hi⟩ := id hF
  have hFc : IsConnected F :=
    hr ▸ isConnected_range (hc.continuous.comp (continuous_id.prodMk continuous_const))
  have hFb : F ∩ Canon.manifoldBoundary 3 M = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxb⟩ ↦ ?_
    obtain ⟨q, rfl⟩ := hr.superset hx
    exact hxb (hint ⟨_, rfl⟩)
  -- the torus has non-trivial group
  have he : IsEmbedding fun q : Circle × Circle ↦ c (q, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : Circle × Circle ≃ₜ F := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  have : Nontrivial (FundamentalGroup (Circle × Circle) (1, 1)) :=
    (FundamentalGroup.torusEquiv 1 1).toEquiv.nontrivial
  have hy : Nontrivial (FundamentalGroup F (e (1, 1))) :=
    (FundamentalGroup.map_homeomorph_bijective e (1, 1)).1.nontrivial
  obtain ⟨-, m, K', L, Φ, P, S', hS, hΦ, hΦS, hSc, hinj, a, q, hq⟩ :=
    exists_torus_preimage T hp g.contMDiff hper hfix hζ.pow_eq_one hrot hgX hvs hvb hcov hsurj
      hfib hπd hM.isToralPiece hFs hFc hFb hi (e (1, 1))
  exact isPeriodicExterior_side T hp g.continuous hper hfix hgX hcov hsurj hfib hF hC hfr hCb hCX
    hbd Φ hΦ hΦS hS hSc hinj hq

/-- **The Smith conjecture**, given hyperbolisation: the fixed circle is a trivial knot. -/
theorem fixedPoints_isUnknotted_of_hyperbolisation (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (fixedPoints h).Nonempty) :
    (∃ K : Knot.Link (𝓡 3) S3 1, K.carrier = fixedPoints h) ∧
      (∃ g : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, g '' fixedPoints h = Knot.sphereUnknot) ∧
      ∃ D : Set S3, Manifold3.IsSmoothDisc D (fixedPoints h) :=
  fixedPoints_isUnknotted_of_primePeriod (isUnknotInSphere_of_hyperbolisation hyp) h hor n hn
    hper hne hfix

/-- **The Smith conjecture**, given hyperbolisation: a knot fixed by a periodic map is trivial. -/
theorem isUnknotted_of_forall_fixed_of_hyperbolisation (K : Knot.Link (𝓡 3) S3 1)
    (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hne : ⇑h ≠ id) (n : ℕ) (hn : 2 ≤ n) (hper : (⇑h)^[n] = id)
    (hK : ∀ x ∈ K.carrier, h x = x) :
    (∃ D : Set S3, Manifold3.IsSmoothDisc D K.carrier) ∧
      ∃ γ : ℝ → S3,
        Knot.SmoothAmbientIsotopic (𝓡 3) (K 0) γ ∧ Set.range γ = Knot.sphereUnknot :=
  isUnknotted_of_forall_fixed_of_primePeriod (isUnknotInSphere_of_hyperbolisation hyp) K h hor
    hne n hn hper hK

end SmithConjecture
