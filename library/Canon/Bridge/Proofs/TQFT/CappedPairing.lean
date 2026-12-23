/-
Values of tubes capped by coloured cores.
-/
import Canon.Bridge.Proofs.TQFT.CapCopies
import Canon.Bridge.Proofs.TQFT.CopiesPairing
import Canon.Bridge.Proofs.TQFT.TubesLift
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Reverse

/-!
# The exterior of tubes paired with coloured cores

The far cores of the copies of the product of the circle and the sphere, coloured by polynomials,
give vectors of the tori. Paired with the exterior of tubes of a manifold such a vector gives the
value of the manifold on the cores of its tubes, coloured alike.

## Main results

* `Canon.TubeExterior.thetaValue_capCopies`
* `Canon.TubeExterior.exists_capVector`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Polynomial
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {M : ClosedOrientedManifold 3} {k : ℕ} {t : Fin k → Circle × ℂ → M.carrier}
  [Nonempty (Fin k)] (h : IsFramedLinkTubes M.orientation t)
  (l : Submodule ℝ (RealFirstCohomology (tori k).carrier)) (hl : IsLagrangian (tori k).cupForm l)
  {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The exterior of tubes as a weighted bordism of weight zero out of their tori. -/
def tubesWeighted : WeightedBordism ⟨tori k, l, hl⟩ ExtendedSurface.empty :=
  ⟨closedTubesExterior h, 0⟩

/-- The exterior of the near tubes of the copies, turned round. -/
def capWeighted (k : ℕ) [Nonempty (Fin k)]
    (l : Submodule ℝ (RealFirstCohomology (tori k).carrier))
    (hl : IsLagrangian (tori k).cupForm l) :
    WeightedBordism ⟨tori k, l, hl⟩ ExtendedSurface.empty :=
  tubesWeighted (M := (capUnion k).reverse) (isFramedLinkTubes_nearTubes k).reverse_tubes l hl

/-- Links in the exteriors of the near tubes of the copies and of tubes of a manifold glue to the
images of the links, and have the value of the functional of the manifold on them. -/
theorem thetaValue_capCopies {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ)
    (L : FramedLink (collarModel 2) (capWeighted k l hl).bordism.carrier) (hL)
    (L' : FramedLink (collarModel 2) (tubesWeighted h l hl).bordism.carrier) (hL')
    (K : FramedLink (𝓡 3) M.carrier)
    (hK : K.support = tangentMap (collarModel 2) (𝓡 3) (capMap t ∘ tubesStretching
        (M := (capUnion k).reverse) (isFramedLinkTubes_nearTubes k).reverse_tubes) '' L.support ∪
      tangentMap (collarModel 2) (𝓡 3) (tubesStretching h) '' L'.support) :
    θ (((capWeighted k l hl).withLink L hL).reverse.comp
        ((tubesWeighted h l hl).withLink L' hL')) =
      LinkDiagram.bhmvKappa p a ^ ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight *
        Φ (SkeinModule.mk M.orientation ℂ a K) := by
  obtain ⟨Ψ, hΨ, h₁, h₂⟩ := exists_diffeomorph_capCopies h
  exact hΦ (((capWeighted k l hl).withLink L hL).reverse.comp
    ((tubesWeighted h l hl).withLink L' hL')) Ψ hΨ K
    ((tangentMap_image_support_comp (((capWeighted k l hl).withLink L hL).reverse)
      ((tubesWeighted h l hl).withLink L' hL') Ψ h₁ h₂).trans hK.symm)

/-- Two exteriors of the same tubes, one of them turned round, glue to weight zero. -/
theorem weight_reverse_comp_self :
    ((tubesWeighted h l hl).reverse.comp (tubesWeighted h l hl)).weight = 0 := by
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology (tori k)
  show -(0 : ℤ) + 0 - maslovIndex (tori k).cupForm
    ((closedTubesExterior h).pullLagrangian ExtendedSurface.empty.lagrangian) l
    ((closedTubesExterior h).pullLagrangian ExtendedSurface.empty.lagrangian) = 0
  rw [← maslovIndex_rotate (tori k).cupForm_isAlt, ← maslovIndex_rotate (tori k).cupForm_isAlt,
    maslovIndex_self (tori k).cupForm_isAlt]
  simp

/-- The far open unit tubes of the copies. -/
def farOpen (k : ℕ) : Opens (capUnion k).reverse.carrier :=
  ⟨⋃ i, farTubes k i '' {q | ‖q.2‖ < 1}, isOpen_iUnion fun i =>
    ((isFramedLinkTubes_farTubes k).tube i).isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)⟩

omit [Nonempty (Fin k)] in
theorem farOpen_notMem (z : (capUnion k).reverse.carrier) (hz : z ∈ farOpen k) (i : Fin k) :
    z ∉ (nearTubes k i ∘ discConj) '' {q | ‖q.2‖ ≤ 1} := by
  obtain ⟨j, ⟨x, w⟩, hw, rfl⟩ := mem_iUnion.1 hz
  rintro ⟨q, hq, e⟩
  obtain ⟨-, e'⟩ := (CircleSurgery.circleTimesSphereManifold.copiesIncl_inj).1 e.symm
  obtain ⟨h0, e''⟩ := CircleSurgery.farTube_eq_nearTube_iff.1 e'
  have h1 : ‖w⁻¹‖ ≤ 1 := by
    have := congrArg (fun q : Circle × ℂ => ‖q.2‖) e''
    simp only [discConj_eq, Complex.norm_conj] at this
    exact this ▸ hq
  rw [norm_inv] at h1
  have := one_le_inv_iff₀.2 ⟨norm_pos_iff.2 h0, le_of_lt (show ‖w‖ < 1 from hw)⟩
  exact absurd (le_antisymm h1 this) (by
    intro h
    rw [inv_eq_one] at h
    exact absurd h (ne_of_lt (show ‖w‖ < 1 from hw)))

/-- A link of the far open tubes carried into the exterior of the near ones. -/
def capLift (k : ℕ) [Nonempty (Fin k)] :
    farOpen k → (closedTubesExterior (M := (capUnion k).reverse)
      (isFramedLinkTubes_nearTubes k).reverse_tubes).carrier :=
  tubesLift (M := (capUnion k).reverse) (isFramedLinkTubes_nearTubes k).reverse_tubes
    farOpen_notMem

theorem isLocalDiffeomorph_capLift :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (capLift k) :=
  isLocalDiffeomorph_tubesLift _ _

theorem capLift_injective : Injective (capLift k) := tubesLift_injective _ _

theorem isOrientationPreserving_capLift :
    IsOrientationPreserving ((capUnion k).orientation.restrict (farOpen k))
      (capWeighted k l hl).reverse.bordism.orientation (capLift k) := fun z => by
  have h := preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_tubesLift
    (M := (capUnion k).reverse) (isFramedLinkTubes_nearTubes k).reverse_tubes farOpen_notMem z)
  rwa [show -((capUnion k).reverse.orientation.restrict (farOpen k)) =
    (capUnion k).orientation.restrict (farOpen k) by
      show -((-(capUnion k).orientation).restrict (farOpen k)) = _
      rw [ManifoldOrientation.neg_restrict, neg_neg]] at h

theorem capLift_mem_interior (z : farOpen k) :
    capLift k z ∈ (collarModel 2).interior (capWeighted k l hl).bordism.carrier :=
  tubesLift_mem_interior _ _ z

omit [Nonempty (Fin k)] in
/-- The far open tubes carried to a manifold with tubes. -/
theorem isLocalDiffeomorph_capMap_val (h : IsFramedLinkTubes M.orientation t) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (capMap t ∘ Subtype.val : farOpen k → M.carrier) := fun z => by
  refine ((farOpen k).isLocalDiffeomorph_val (n := ∞) z).comp _ _ ?_
  obtain ⟨i, q, -, e⟩ := mem_iUnion.1 z.2
  exact e ▸ isLocalDiffeomorphAt_capMap h i q

omit [Nonempty (Fin k)] in
/-- The map of the far open tubes to a manifold with tubes is injective. -/
theorem capMap_val_injective (h : IsFramedLinkTubes M.orientation t) :
    Injective (capMap t ∘ Subtype.val : farOpen k → M.carrier) := fun z z' e => by
  obtain ⟨i, q, -, ei⟩ := mem_iUnion.1 z.2
  obtain ⟨j, q', -, ej⟩ := mem_iUnion.1 z'.2
  have e' : t i q = t j q' := by
    rw [← capMap_farTubes t i q, ← capMap_farTubes t j q']
    show capMap t _ = capMap t _
    rw [ei, ej]
    exact e
  rcases eq_or_ne i j with rfl | hij
  · obtain rfl := (h.tube i).isOpenEmbedding.injective e'
    exact Subtype.ext (ei.symm.trans ej)
  · exact absurd ⟨q', e'.symm⟩ (disjoint_left.1 (h.disjoint hij) ⟨q, rfl⟩)

omit [Nonempty (Fin k)] in
theorem isOrientationPreserving_capMap_val (h : IsFramedLinkTubes M.orientation t) :
    IsOrientationPreserving ((capUnion k).orientation.restrict (farOpen k)) M.orientation
      (capMap t ∘ Subtype.val : farOpen k → M.carrier) := fun z => by
  obtain ⟨i, q, -, e⟩ := mem_iUnion.1 z.2
  refine PreservesOrientationAt.comp (g := capMap t) (f := Subtype.val)
    (e ▸ preservesOrientationAt_capMap h i q)
    ((capUnion k).orientation.isOrientationPreserving_restrict (farOpen k) z)
    ((e ▸ isLocalDiffeomorphAt_capMap h i q :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capMap t) z.1).mdifferentiableAt (by simp))
    (((farOpen k).isLocalDiffeomorph_val (n := ∞) z).mdifferentiableAt (by simp))

/-- Skeins of the far open tubes give vectors of the tori, whose pairing with the exterior of
tubes of a manifold holding a link is read by the functional of the manifold. -/
theorem exists_capVector (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) :
    ∃ E : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a →ₗ[ℂ]
        bhmvSpace θ ⟨tori k, l, hl⟩,
      ∀ (L : FramedLink (𝓡 3) (farOpen k)) (hL : ∀ i u,
        ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier),
        E (SkeinModule.mk _ ℂ a L) = bhmvSpace.vector θ ((capWeighted k l hl).withLink
          (L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv) hL).reverse := by
  obtain ⟨q, hq⟩ := (capWeighted k l hl).reverse.exists_skeinVector (p := p) (a := a) hθ
    (fun W W' h => LinkedBordism.thetaValue_congr hp ha hθ h) fun A hA => by
      obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact ⟨Φ, hΦ⟩
  refine ⟨q ∘ₗ SkeinModule.map (o' := (capWeighted k l hl).reverse.bordism.orientation) ℂ a
    isLocalDiffeomorph_capLift.contMDiff capLift_injective
    (isOrientationPreserving_capLift l hl), fun L hL => ?_⟩
  exact (congrArg q (SkeinModule.map_mk ..)).trans (hq _ hL)

end Canon.TubeExterior

end
