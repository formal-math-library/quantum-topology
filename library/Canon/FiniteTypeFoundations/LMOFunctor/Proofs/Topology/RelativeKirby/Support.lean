/-
Configurations moved by diffeomorphisms of compact support off the surgery link.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Configuration
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant

/-!
# Moving a configuration off the link

A diffeomorphism of space with compact support off a surgery link extends to the sphere, and the
exterior map of a surgery onto any manifold follows it by a diffeomorphism of the manifold.  So it moves configurations, and a
configuration moved this way has the same normal forms.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.exists_moved`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree ofSphereThree IsOrientationPreserving
  ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m : ℕ} {P : FramedTangleB a m} {L : SpatialFramedLink}
  {ψ : SphereThree → SphereThree} {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
  {u : ℝ × ℝ × ℝ → E}

/-- A point of space is off the link exactly when its point of the sphere is. -/
theorem toSphereThree_mem_sphereImage {x : E} :
    toSphereThree x ∈ L.toLink.sphereImage ↔ x ∈ L.toLink.image :=
  Canon.toSphereThree_injective.mem_set_image

/-- The point at infinity is off every link. -/
theorem northPole_notMem_sphereImage : SphereThree.northPole ∉ L.toLink.sphereImage :=
  fun ⟨x, _, e⟩ => Canon.toSphereThree_ne_northPole x e

/-- The exterior map follows a diffeomorphism of compact support off the link. -/
theorem exists_followed {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M} (g : L.IsGluedBy o ψ)
    (h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) {C : Set E} (hC : IsCompact C) (hCL : Disjoint C L.toLink.image)
    (hfix : ∀ x ∉ C, h x = x) :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ ∧
      (∀ x, Φ (toSphereThree x) = toSphereThree (h x)) ∧
      Φ SphereThree.northPole = SphereThree.northPole ∧
      ∀ q ∉ L.toLink.sphereImage, Φ q ∉ L.toLink.sphereImage ∧ ψ (Φ q) = H (ψ q) := by
  obtain ⟨Φ, hΦo, hΦ, hΦN⟩ := exists_sphereDiffeomorph_of_support h hC hfix
  obtain ⟨_, _, -, gl⟩ := g
  set U : Set E := L.toLink.imageᶜ with hUdef
  have hU : IsOpen U := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hoff : ∀ x ∈ U, toSphereThree x ∉ L.toLink.sphereImage := fun x hx hm =>
    hx (toSphereThree_mem_sphereImage.1 hm)
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x := fun x hx =>
    (Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
      (hg := gl.exterior_localDiffeomorph _ (hoff x hx))
  have hi : InjOn (ψ ∘ toSphereThree) U := fun x hx y hy e =>
    Canon.toSphereThree_injective (gl.exterior_injective (hoff x hx) (hoff y hy) e)
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) U := fun x hx =>
    (hloc x hx).contMDiffAt.contMDiffWithinAt
  have hinv : ∀ x ∈ U, map (ψ ∘ toSphereThree) (𝓝 x) = 𝓝 (ψ (toSphereThree x)) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn (ψ ∘ toSphereThree) U) (ψ (toSphereThree x)) :=
    fun x hx => by
      have hb := Canon.bijective_differential (hloc x hx) (by simp)
      exact Canon.map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hU hsm hi hx hb
  let e : OpenPartialHomeomorph E M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv (ψ ∘ toSphereThree) U)
      hsm.continuousOn
      (isOpenMap_iff_nhds_le.2 fun x => by
        show 𝓝 (ψ (toSphereThree x)) ≤ map ((ψ ∘ toSphereThree) ∘ Subtype.val) (𝓝 x)
        rw [← Filter.map_map, map_nhds_subtype_val]
        erw [hU.nhdsWithin_eq x.2, (hinv x x.2).1]) hU
  obtain ⟨H, hH, hH'⟩ := Canon.exists_diffeomorph_transplant (e := e) hsm
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hinv x hx).2.contMDiffWithinAt)
    h hC (fun x hx hm => disjoint_left.1 hCL hx hm) hfix
  have hN := northPole_notMem_sphereImage (L := L)
  refine ⟨Φ, H, hΦo, hΦ, hΦN.self_of_nhds, fun q hq => ?_⟩
  by_cases hqN : q = SphereThree.northPole
  · subst hqN
    rw [hΦN.self_of_nhds]
    refine ⟨hN, (hH' _ ?_).symm⟩
    rintro ⟨x, hx, e1⟩
    exact Canon.toSphereThree_ne_northPole x
      (gl.exterior_injective (hoff x fun hm => disjoint_left.1 hCL hx hm) hN e1)
  · obtain ⟨x, rfl⟩ : ∃ x, toSphereThree x = q := ⟨_, Canon.toSphereThree_ofSphereThree hqN⟩
    have hx : x ∈ U := fun hm => hq (toSphereThree_mem_sphereImage.2 hm)
    rw [hΦ]
    refine ⟨fun hm => hx ?_, (hH x hx).symm⟩
    have hm' := toSphereThree_mem_sphereImage.1 hm
    have e1 : h (h x) = h x := hfix _ fun hc => disjoint_left.1 hCL hc hm'
    rwa [h.injective e1] at hm'

/-- **A configuration moved by a diffeomorphism of compact support off the link** is one with the
same normal forms. -/
theorem IsConfiguration.exists_moved (hc : IsConfiguration P L ψ G A u)
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    (h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) {C : Set E} (hC : IsCompact C) (hCL : Disjoint C L.toLink.image)
    (hfix : ∀ x ∉ C, h x = x) :
    ∃ G' A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsConfiguration P L ψ G' A' (h ∘ u) ∧
      (∀ q x, A q = toSphereThree x → A' q = toSphereThree (h x)) ∧
      ∀ S, IsNormalForm P L A u S → IsNormalForm P L A' (h ∘ u) S := by
  obtain ⟨Φ, H, hΦo, hΦ, hΦN, hΦψ⟩ := exists_followed g h hC hCL hfix
  have hread : ∀ x, readBox (A.trans Φ) (h x) = readBox A x := fun x => by
    show spaceEquiv.symm (ofSphereThree (A.symm (Φ.symm (toSphereThree (h x))))) = _
    rw [← hΦ, Φ.symm_apply_apply]
    rfl
  refine ⟨G.trans H, A.trans Φ, ⟨hΦo.comp hc.orientation (Φ.contMDiff.mdifferentiable (by simp))
    (A.contMDiff.mdifferentiable (by simp)), fun q hq e => ?_, ?_, ?_⟩,
    fun q x e => (congrArg Φ e).trans (hΦ x), fun S hS => ?_⟩
  · exact hc.exterior_finite q hq (Φ.injective ((e.trans hΦN.symm)))
  · filter_upwards [hc.exterior] with q hq
    exact ⟨(hΦψ _ hq.1).1, (hΦψ _ hq.1).2.trans (congrArg H hq.2)⟩
  · filter_upwards [hc.passive] with p hp
    have hp' : toSphereThree (u p) ∉ L.toLink.sphereImage := fun hm =>
      hp.2.1 (toSphereThree_mem_sphereImage.1 hm)
    obtain ⟨h1, h2⟩ := hΦψ _ hp'
    rw [hΦ] at h1 h2
    exact ⟨h.contDiff.contDiffAt.comp p hp.1, fun hm => h1 (toSphereThree_mem_sphereImage.2 hm),
      h2.trans (congrArg H hp.2.2)⟩
  · obtain ⟨hw, hh, harc, hcirc, hlink⟩ := hS
    have hu : readBox (A.trans Φ) ∘ (h ∘ u) = readBox A ∘ u := funext fun p => hread (u p)
    refine ⟨hw, hh, fun i t ht => ?_, fun j t => ?_, fun j t => ?_⟩
    · rw [hu]; exact ⟨(harc i t ht).1.trans (hread _).symm, (harc i t ht).2⟩
    · rw [hu]; exact ⟨(hcirc j t).1.trans (hread _).symm, (hcirc j t).2⟩
    · have hev : readBox (A.trans Φ) =ᶠ[𝓝 (L.curve j t)] readBox A := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hm =>
          disjoint_left.1 hCL hm (mem_iUnion.2 ⟨j, t, rfl⟩)] with x hx
        rw [← hread x, hfix x hx]
      rw [hev.self_of_nhds, hev.fderiv_eq]
      exact hlink j t

end FiniteTypeFoundations.RelativeKirby

end
