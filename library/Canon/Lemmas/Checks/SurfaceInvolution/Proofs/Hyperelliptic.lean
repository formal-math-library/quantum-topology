/-
Hyperelliptic involutions and their action on first homology.
-/
import Canon.Bridge.Proofs.Manifold3.NotCyclic
import Canon.Bridge.Proofs.Surface.BirmanHilden.OrbitSurface
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Export.Skein.HyperellipticHomologyNegation.Proofs
import Canon.Lemmas.Checks.SurfaceInvolution.Finite
import Canon.Lemmas.Checks.SurfaceInvolution.FreeQuotient
import Canon.Lemmas.Checks.SurfaceInvolution.Proofs.DoubleCount
import Canon.Lemmas.Checks.SurfaceInvolution.Proofs.SphereFixedPoint
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# Hyperelliptic involutions and first homology

Margalit and Winarski (p. 5) call a homeomorphism of a closed surface of genus `g` a hyperelliptic
involution when it has order two and acts on first homology as minus the identity;
`Surface.IsHyperellipticHomeomorph` asks for `2 g + 2` fixed points. Among orientation-preserving
homeomorphisms these are the same in every genus, the sphere included, whose first homology is zero.

## Main results

* `Checks.SurfaceInvolution.ncard_fixedPoints_eq`: an involution that inverts the winding numbers of
  all maps to the circle has `2 g + 2` fixed points.
* `Checks.SurfaceInvolution.isHyperellipticHomeomorph_iff`
-/

open Set Function Topology Metric Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.SurfaceInvolution

/-- **The number of fixed points.** An involution of a closed surface of genus `g` with finitely
many fixed points, and at least one, that inverts the winding numbers of all maps to the circle has
`2 g + 2` of them: its orbit surface is a sphere. -/
theorem ncard_fixedPoints_eq {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (σ : S ≃ₜ S) (hinv : Involutive σ)
    (hfin : (fixedPoints σ).Finite) (hne : (fixedPoints σ).Nonempty)
    (hσ : ∀ w : C(S, Circle), IsNull (w * w.comp (σ : C(S, S)))) :
    (fixedPoints σ).ncard = 2 * g + 2 := by
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  have hSc : TopManifold.IsClosedManifold 2 S :=
    TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hS.isTopologicalManifold,
      inferInstance, hS.topManifold_boundary_eq_empty_iff.2 rfl⟩
  obtain ⟨Q, _, π, hQ, hint, hπ, hfib, hcov, -⟩ := Canon.PlaneInvolution.exists_orbit_surface
    hS.isOrientableManifold_other (eq_univ_of_forall hSc.exists_chart) σ hinv hfin hne
  have : CompactSpace Q := hπ.surjective.compactSpace hπ.continuous
  have : ConnectedSpace Q := hπ.surjective.connectedSpace hπ.continuous
  have := hQ.1.t2Space
  have hQc : TopManifold.IsClosedManifold 2 Q :=
    TopManifold.isClosedManifold_of_compactSpace (eq_univ_iff_forall.1 hint)
  have hnull : ∀ w : C(Q, Circle), IsNull w :=
    isNull_of_orbit_map (f := (σ : C(S, S))) (π := ⟨π, hπ.continuous⟩) hinv hσ hπ.isQuotientMap hfib
  have hsph : Nonempty (Q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    by_contra h
    obtain ⟨y⟩ : Nonempty Q := inferInstance
    refine hQ.not_isCyclic_fundamentalGroup hint (not_nonempty_iff.1 h) y ?_
    rcases card_fundamentalGroup_of_isNull hQc hnull y with h | h
    · have := (Nat.card_eq_one_iff_unique.1 h).1
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (p := 2) h
  obtain ⟨e⟩ := hsph
  have hpre : π ⁻¹' (π '' fixedPoints σ) = fixedPoints σ := by
    refine (subset_preimage_image _ _).antisymm' ?_
    rintro x ⟨a, ha, hax⟩
    rcases (hfib a x).1 hax with rfl | rfl
    exacts [ha, by rwa [show σ a = a from ha]]
  refine ncard_eq_of_double_cover hS (Surface.isOfType_of_homeomorph_standard
    (e.trans (.setCongr Surface.standard_zero_eq_sphere.symm))) hfin hne
    (fun a ha b _ hab => ?_) hpre hcov fun x hx => ?_
  · rcases (hfib a b).1 hab with h | h
    exacts [h.symm, (h.trans ha).symm]
  · have h : π ⁻¹' {π x} = {x, σ x} := by
      ext y
      exact eq_comm.trans (hfib x y)
    rw [h, ncard_pair fun h => hx h.symm]

/-- **Hyperelliptic involutions by their action on homology.** An orientation-preserving
homeomorphism of a closed surface of any genus is a hyperelliptic involution exactly when it has
order two and acts on first homology as minus the identity. -/
theorem isHyperellipticHomeomorph_iff {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (τ : Surface.homeoGroup Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticHomeomorph Sg.orientation g τ ↔ orderOf τ = 2 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((τ : S ≃ₜ S) : C(S, S)))).hom = -LinearMap.id := by
  have hS := Sg.isOfType
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  refine ⟨fun h => ⟨orderOf_eq_prime (Subtype.ext (Homeomorph.ext h.1)) ?_,
    (Export.hyperelliptic_abelianization_eq_inv_proved Sg τ h).2⟩, fun ⟨h2, hH⟩ => ?_⟩
  · rintro rfl
    have hcard : (univ : Set S).ncard = 2 * g + 2 := fixedPoints_id ▸ h.2.1
    have : Finite S := finite_univ_iff.1 (finite_of_ncard_ne_zero (by omega))
    have : Subsingleton S := PreconnectedSpace.trivial_of_discrete
    have := ncard_le_one_of_subsingleton (univ : Set S)
    omega
  · have hinv : Involutive (τ : S ≃ₜ S) := fun x => by
      have h := pow_orderOf_eq_one τ
      rw [h2] at h
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    have hne : ∃ x, (τ : S ≃ₜ S) x ≠ x := by
      by_contra! h
      rw [show τ = 1 from Subtype.ext (Homeomorph.ext h), orderOf_one] at h2
      omega
    have := hS.pathConnectedSpace
    have := hS.locallyPathConnectedSpace
    have h₀ := Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g))
    obtain ⟨e⟩ := (Surface.isOfType_iff_nonempty_homeomorph h₀).1 hS
    have hfix : fixedPoints (e.symm.trans ((τ : S ≃ₜ S).trans e)) =
        e '' fixedPoints (τ : S ≃ₜ S) := by
      ext y
      rw [e.image_eq_preimage_symm]
      exact e.toEquiv.eq_symm_apply.symm
    have hnull : ∀ w : C(S, Circle), IsNull (w * w.comp ((τ : S ≃ₜ S) : C(S, S))) :=
      isNull_mul_comp hH
    have hfix₁ : (fixedPoints (τ : S ≃ₜ S)).Nonempty := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact nonempty_fixedPoints_of_genus_zero hS τ.2.1
      · exact nonempty_fixedPoints hS hg (σ := ((τ : S ≃ₜ S) : C(S, S))) hinv hnull
    refine ⟨hinv, ?_, hS⟩
    rw [← ncard_image_of_injective _ e.injective, ← hfix]
    refine ncard_fixedPoints_eq h₀ _ (fun y => ?_)
      (hfix ▸ (finite_fixedPoints τ.2.1 hinv hne).image e) (hfix ▸ hfix₁.image e) fun w => ?_
    · simp [hinv (e.symm y)]
    · obtain ⟨L, hL⟩ := hnull (w.comp (e : C(S, Surface.standard g)))
      refine ⟨L.comp (e.symm : C(Surface.standard g, S)), fun y => ?_⟩
      rw [ContinuousMap.comp_apply, ← hL]
      simp

end Checks.SurfaceInvolution
