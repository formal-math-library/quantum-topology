/-
The genus of a Seifert surface from its type.
-/
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents

/-!
# The genus of a Seifert surface from its type

A Seifert surface of a knot is a compact connected orientable surface whose boundary is one circle,
so it is of type `(g, 1)` and has genus `g`.  Among the surfaces in the three-sphere that the knot
bounds are the components of regular levels with the knot as edge: such a level misses a point, and
a diffeomorphism that fixes the knot moves this point to the pole.

## Main results

* `Canon.SeifertSurface.exists_genus`: every Seifert surface of a knot has a genus.
* `Canon.Knot.exists_surface_of_level`: the component of a level is a copy of a Seifert surface.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The boundary of a Seifert surface of a knot is connected. -/
theorem SeifertSurface.connectedSpace_manifoldBoundary {K : Knot} (F : SeifertSurface K.1) :
    ConnectedSpace (manifoldBoundary 2 F.carrier) := by
  have hK : range K.curve = K.1.image := (Knot.image_eq_range K).symm
  have hm (t : ℝ) : K.curve t ∈ K.1.image := hK ▸ mem_range_self t
  let c : ℝ → manifoldBoundary 2 F.carrier := fun t =>
    ⟨⟨K.curve t, F.image_subset (hm t)⟩, F.mem_manifoldBoundary_carrier_iff.2 (hm t)⟩
  have hc : Surjective c := fun x => by
    obtain ⟨t, ht⟩ := hK.superset (F.mem_manifoldBoundary_carrier_iff.1 x.2)
    exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
  exact hc.connectedSpace (((K.1.smooth _).continuous.subtype_mk _).subtype_mk _)

/-- Every Seifert surface of a knot has a genus. -/
theorem SeifertSurface.exists_genus {K : Knot} (F : SeifertSurface K.1) : ∃ g, F.HasGenus g := by
  have := isCompact_iff_compactSpace.1 F.isCompact
  have := isConnected_iff_connectedSpace.1 F.isConnected
  have := F.connectedSpace_manifoldBoundary
  obtain ⟨x⟩ : Nonempty F.carrier := inferInstance
  obtain ⟨g, b, hg, -⟩ := F.isOrientableManifold_carrier.exists_isSurfaceOfType x
  obtain ⟨e⟩ := hg.boundaryComponents
  obtain rfl : b = 1 := by simpa using (Nat.card_congr e).symm
  refine ⟨g, fun y => ?_⟩
  rw [show K.1.numComponents = 1 from K.2]
  exact hg.firstHomology y

/-- The component at a knot of a regular level in the sphere, with the knot as transverse edge and
with a point outside, is a copy of a Seifert surface of the knot. -/
theorem Knot.exists_surface_of_level {J : Knot} {h g : SphereThree → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, 0 ≤ h x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (htr : ∀ x, h x = 0 → g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x))
    (hJ : J.1.sphereImage = {x | h x = 0 ∧ g x = 0}) {p : SphereThree} (hp : h p < 0)
    {x : SphereThree} (hx : x ∈ J.1.sphereImage) :
    ∃ F : SeifertSurface J.1,
      Nonempty (F.carrier ≃ₜ connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := J.1.pathConnectedSpace_compl_sphereImage
  -- a diffeomorphism fixes the knot and takes the pole to the point outside
  obtain ⟨D, hD, hDp⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    J.1.isClosed_sphereImage.isOpen_compl
    (isPathConnected_iff_pathConnectedSpace.2 this).isConnected.isPreconnected
    J.1.northPole_notMem_sphereImage
    (show p ∈ J.1.sphereImageᶜ from fun hm => hp.ne (hJ.le hm).1)
  obtain ⟨Φ, rfl⟩ := hD.exists_diffeomorph
  have hfix (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ J.1.image) :
      Φ (toSphereThree v) = toSphereThree v :=
    hD.apply_of_notMem fun hc => hc (mem_image_of_mem _ hv)
  let ψ : EuclideanSpace ℝ (Fin 3) → SphereThree := Φ ∘ toSphereThree
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := Φ.contMDiff.comp contMDiff_toSphereThree
  have hψe : IsEmbedding ψ :=
    Φ.toHomeomorph.isEmbedding.comp isOpenEmbedding_toSphereThree.isEmbedding
  have hT : {y | 0 ≤ h y ∧ g y = 0} ⊆ range ψ := fun y hy => by
    have hy' : Φ.symm y ≠ SphereThree.northPole := fun e => by
      rw [← hDp, ← e, Φ.apply_symm_apply] at hp
      exact hp.not_ge hy.1
    exact ⟨ofSphereThree (Φ.symm y),
      (congrArg Φ (toSphereThree_ofSphereThree hy')).trans (Φ.apply_symm_apply y)⟩
  have hψJ (v : EuclideanSpace ℝ (Fin 3)) : ψ v ∈ J.1.sphereImage ↔ v ∈ J.1.image := by
    refine ⟨fun ⟨w, hw, hw'⟩ => ?_, fun hv => ⟨v, hv, (hfix v hv).symm⟩⟩
    rwa [show v = w from toSphereThree_injective (Φ.injective ((hfix w hw).trans hw').symm)]
  -- derivatives in the chart
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : SphereThree → V}
      (hq : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ q) (v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (q ∘ ψ) v = (mfderiv (𝓡 3) 𝓘(ℝ, V) q (ψ v)).comp (mfderiv (𝓡 3) (𝓡 3) ψ v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp v (hq.mdifferentiableAt (by simp)) (hψs.mdifferentiableAt (by simp))
  have hsurj (v : EuclideanSpace ℝ (Fin 3)) : Surjective (mfderiv (𝓡 3) (𝓡 3) ψ v) := by
    rw [mfderiv_comp v (Φ.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))]
    refine ((Φ.mfderivToContinuousLinearEquiv (by simp) _).surjective).comp ?_
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := EuclideanSpace ℝ (Fin 3)) (V₂ := EuclideanSpace ℝ (Fin 3))
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) (𝓡 3) toSphereThree v).toLinearMap) rfl |>.1
      (mfderiv_toSphereThree_injective v)
  have hG : ContDiff ℝ ∞ (g ∘ ψ) := contMDiff_iff_contDiff.1 (hg.comp hψs)
  have hH : ContDiff ℝ ∞ (h ∘ ψ) := contMDiff_iff_contDiff.1 (hh.comp hψs)
  have hS : IsCompact {v | 0 ≤ h (ψ v) ∧ g (ψ v) = 0} :=
    hψe.isCompact_iff.2 (by
      rw [show {v | 0 ≤ h (ψ v) ∧ g (ψ v) = 0} = ψ ⁻¹' {y | 0 ≤ h y ∧ g y = 0} from rfl,
        image_preimage_eq_of_subset hT]
      exact ((isClosed_le continuous_const hh.continuous).inter
        (isClosed_eq hg.continuous continuous_const)).isCompact)
  obtain ⟨t₀, rfl⟩ : ∃ t, ψ (J.curve t) = x := by
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := Knot.image_eq_range J ▸ hw
    exact ⟨t, hfix _ hw⟩
  obtain ⟨F, hF⟩ := SeifertSurface.exists_of_level hG hH hS
    (Set.ext fun v => (hψJ v).symm.trans (Set.ext_iff.1 hJ (ψ v)))
    (fun v hv hv' e => hreg _ hv hv' (ContinuousLinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := hsurj v w
      exact congr($(hd hg v) u).symm.trans congr($e u)))
    (fun v hv hv' q => by
      obtain ⟨w, hw⟩ := htr _ hv hv' q
      obtain ⟨u, rfl⟩ := hsurj v w
      refine ⟨u, ?_⟩
      have e' : fderiv ℝ ((fun y => (h y, g y)) ∘ ψ) v =
          (fderiv ℝ (h ∘ ψ) v).prod (fderiv ℝ (g ∘ ψ) v) :=
        (hH.differentiable (by simp) v).fderiv_prodMk (hG.differentiable (by simp) v)
      exact (congr($(e'.symm.trans (hd (hh.prodMk_space hg) v)) u)).trans hw) t₀
  obtain ⟨h1, h2⟩ := hJ.le hx
  refine ⟨F, ⟨(hψe.homeomorphImage _).trans (Homeomorph.setCongr ?_)⟩⟩
  rw [hF]
  exact (hψe.image_connectedComponentIn
    (show J.curve t₀ ∈ ψ ⁻¹' {y | 0 ≤ h y ∧ g y = 0} from ⟨h1.ge, h2⟩)).trans
    (congrArg (connectedComponentIn · _) (image_preimage_eq_of_subset hT))

end Canon

end
