/-
The norm of the vector of the exterior of tubes of a manifold.
-/
import Canon.Bridge.Proofs.TuraevViro.SphereCircleOdd
import Canon.Bridge.Proofs.TQFT.CappedPairing
import Canon.Bridge.Proofs.TQFT.CapFlip
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereEulerStructures
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairMirror
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ReverseValue
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# The norm of the vector of the exterior of tubes

At an odd level `p = 2 m + 1` the cores of the solid tori coloured by `0, …, m - 1` are orthonormal
for the invariant form of the tori, so where there are no more dimensions the square of the vector
of the exterior of tubes of a manifold is the sum of the squared norms of the values of the
manifold on the coloured cores of the tubes: this is the value of the double of the exterior.

## Main results

* `Canon.TubeExterior.thetaValue_double_eq_sum`
-/

noncomputable section

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.TubeExterior

open CircleSurgery (circleTimesSphereManifold nearFramedCore farFramedCore disjoint_image_framedCores
  band_nearFramedCore band_farFramedCore)

variable {k : ℕ} [Nonempty (Fin k)] {M : ClosedOrientedManifold 3}
  {t : Fin k → Circle × ℂ → M.carrier}
  (l : Submodule ℝ (RealFirstCohomology (tori k).carrier)) (hl : IsLagrangian (tori k).cupForm l)
  {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- Two copies of an index set as its product with two points. -/
private def pairEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin k × Fin 2 where
  toFun := Sum.elim (fun j => (j, 0)) fun j => (j, 1)
  invFun q := if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1
  left_inv := by rintro (j | j) <;> simp
  right_inv := by
    rintro ⟨j, i⟩
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- A tube read in angles is differentiable. -/
private theorem mdifferentiableAt_comp_tubeCover {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {g : Circle × ℂ → N}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g) (x : ℝ × ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ Link.tubeCover) x :=
  ((hg _).mdifferentiableAt (by simp)).comp x
    ((CircleSurgery.isLocalDiffeomorph_tubeCover x).mdifferentiableAt (by simp))

/-- Chebyshev polynomials have coefficients fixed by conjugation. -/
theorem conj_coeff_chebyshevS (n : ℤ) (i : ℕ) :
    conj ((Chebyshev.S ℂ n).coeff i) = (Chebyshev.S ℂ n).coeff i := by
  rw [← Chebyshev.map_S (Int.castRingHom ℂ) n, coeff_map]
  simp

omit [Nonempty (Fin k)] in
/-- The unit far tubes and the inverted unit near tubes are apart. -/
theorem disjoint_range_capMap_val (k : ℕ) :
    Disjoint
      (range (capMap (M := (capUnion k).reverse) (fun i => nearTubes k i ∘ discConj) ∘
        Subtype.val : farOpen k → (capUnion k).reverse.carrier))
      (range (Subtype.val : farOpen k → (capUnion k).reverse.carrier)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨_, hz⟩, rfl⟩ ⟨⟨_, hz'⟩, e⟩
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨j, q', hq', rfl⟩ := mem_iUnion.1 hz'
  change farTubes k j q' = capMap _ (farTubes k i q) at e
  rw [capMap_farTubes] at e
  refine farOpen_notMem _ (mem_iUnion.2 ⟨j, q', hq', rfl⟩) i ⟨q, ?_, e.symm⟩
  exact le_of_lt (show ‖q.2‖ < 1 from hq)

include hl in
/-- A capped vector pairs with the exterior of tubes as the functional of the manifold on the
skein carried to it. -/
theorem apply_capVector_exterior (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (h : IsFramedLinkTubes M.orientation t)
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ p Φ)
    {B : bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ[ℂ] bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    {E : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a →ₗ[ℂ]
      bhmvSpace θ ⟨tori k, l, hl⟩}
    (hE : ∀ (L : FramedLink (𝓡 3) (farOpen k)) (hL : ∀ i u,
        ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier),
        E (SkeinModule.mk _ ℂ a L) = bhmvSpace.vector θ ((capWeighted k l hl).withLink
          (L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv) hL).reverse)
    (hy) (s : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a) :
    B (E s) (bhmvSpace.vector θ
        ((tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy).reverse) =
      LinkDiagram.bhmvKappa p a ^
          ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight *
        Φ (SkeinModule.map ℂ a (isLocalDiffeomorph_capMap_val h).contMDiff
          (capMap_val_injective h) (isOrientationPreserving_capMap_val h) s) := by
  set v := bhmvSpace.vector θ
    ((tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy).reverse
  suffices h' : (B.flip v).comp E = LinkDiagram.bhmvKappa p a ^
      ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight •
        Φ.comp (SkeinModule.map ℂ a (isLocalDiffeomorph_capMap_val h).contMDiff
          (capMap_val_injective h) (isOrientationPreserving_capMap_val h)) from
    LinearMap.congr_fun h' s
  refine SkeinModule.hom_ext fun L => ?_
  have hL : ∀ i u, ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
      (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
      (collarModel 2).interior (capWeighted k l hl).bordism.carrier :=
    fun i u => capLift_mem_interior l hl _
  refine ((congrArg (fun w => B w v) (hE L hL)).trans (hB _ _)).trans ?_
  refine (LinkedBordism.thetaValue_congr hp ha hθ
    (LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _))).trans ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, SkeinModule.map_mk, smul_eq_mul]
  refine thetaValue_capCopies h l hl hΦ _ _ _ _ _ ?_
  rw [FramedLink.support_map]
  refine (Eq.trans ?_ (union_empty _).symm).trans (congrArg₂ (· ∪ ·) rfl
    (image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i)).symm)
  exact (image_support_map_tubesLift (M := (capUnion k).reverse)
    (isFramedLinkTubes_nearTubes k).reverse_tubes farOpen_notMem (f := capMap t)
    (fun z hz => by
      obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hz
      exact (isLocalDiffeomorphAt_capMap h i q).mdifferentiableAt (by simp)) L).symm

include hl in
/-- Two capped vectors pair as the functional of the reversed copies on the two skeins, one of
them carried to the near tubes. -/
theorem apply_capVector_capVector (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {Φ : SkeinModule (capUnion k).reverse.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ)
    {B : bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ[ℂ] bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    {E : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a →ₗ[ℂ]
      bhmvSpace θ ⟨tori k, l, hl⟩}
    (hE : ∀ (L : FramedLink (𝓡 3) (farOpen k)) (hL : ∀ i u,
        ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier),
        E (SkeinModule.mk _ ℂ a L) = bhmvSpace.vector θ ((capWeighted k l hl).withLink
          (L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv) hL).reverse)
    (s : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a)
    (L' : FramedLink (𝓡 3) (farOpen k)) :
    B (E s) (E (SkeinModule.mk _ ℂ a L')) =
      Φ (SkeinModule.union₂ (o₂ := (capUnion k).reverse.orientation.restrict (farOpen k)) ℂ a
        (isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse)
          (isFramedLinkTubes_nearTubes k).reverse_tubes).contMDiff
        (capMap_val_injective (M := (capUnion k).reverse)
          (isFramedLinkTubes_nearTubes k).reverse_tubes)
        (isOrientationPreserving_capMap_val (M := (capUnion k).reverse)
          (isFramedLinkTubes_nearTubes k).reverse_tubes)
        contMDiff_subtype_val Subtype.val_injective
        ((capUnion k).reverse.orientation.isOrientationPreserving_restrict (farOpen k))
        (disjoint_range_capMap_val k) s (SkeinModule.mk _ ℂ a L')) := by
  set hQ := (isFramedLinkTubes_nearTubes k).reverse_tubes
  have hL' : ∀ i u, ((L'.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
      (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
      (collarModel 2).interior (capWeighted k l hl).bordism.carrier :=
    fun i u => capLift_mem_interior l hl _
  set v := E (SkeinModule.mk ((capUnion k).orientation.restrict (farOpen k)) ℂ a L') with hv
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_ :
    (B.flip v) ∘ₗ E = Φ ∘ₗ LinearMap.flip _ _) s
  have hL : ∀ i u, ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
      (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
      (collarModel 2).interior (capWeighted k l hl).bordism.carrier :=
    fun i u => capLift_mem_interior l hl _
  refine ((congrArg₂ (fun w w' => B w w') (hE L hL) (hv.trans (hE L' hL'))).trans (hB _ _)).trans ?_
  refine (LinkedBordism.thetaValue_congr hp ha hθ
    (LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _))).trans ?_
  rw [LinearMap.comp_apply, LinearMap.flip_apply, SkeinModule.union₂_mk]
  have hw : LinkDiagram.bhmvKappa p a ^
      ((capWeighted k l hl).reverse.comp (capWeighted k l hl)).weight = 1 := by
    rw [show ((capWeighted k l hl).reverse.comp (capWeighted k l hl)).weight = 0 from
      weight_reverse_comp_self _ l hl, zpow_zero]
  refine Eq.trans ?_ (one_mul _)
  rw [← hw]
  refine thetaValue_capCopies (M := (capUnion k).reverse) hQ l hl hΦ _ hL _ hL' _ ?_
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
  refine congrArg₂ (· ∪ ·) (Eq.symm ?_) (Eq.symm ?_)
  · exact image_support_map_tubesLift (M := (capUnion k).reverse) hQ farOpen_notMem
        (f := capMap (M := (capUnion k).reverse) fun i => nearTubes k i ∘ discConj)
        (fun z hz => by
          obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hz
          exact (isLocalDiffeomorphAt_capMap (M := (capUnion k).reverse) hQ i q).mdifferentiableAt
            (by simp)) L
  · exact image_support_map_tubesLift (M := (capUnion k).reverse) hQ farOpen_notMem
      (f := id) (fun z _ => mdifferentiableAt_id) L'

/-- The straight cores of the far tubes, as a link of their open unit tubes. -/
theorem exists_farCores (k : ℕ) :
    ∃ (C : FramedLink (𝓡 3) (farOpen k)) (e : Fin k ≃ Fin C.numComponents),
      ∀ j u, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : farOpen k → (capUnion k).carrier)
          (C.band (e j) u) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTubes k j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), 1)⟩ := by
  obtain ⟨C, e, hC, hCi⟩ := (isFramedLinkTubes_farTubes k).exists_straightCores
  have hs : C.image ⊆ range (Subtype.val : farOpen k → (capUnion k).carrier) := by
    rw [hCi]
    rintro z hz
    obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hz
    exact ⟨⟨_, mem_iUnion.2 ⟨j, (x, 0), by simp, rfl⟩⟩, rfl⟩
  obtain ⟨C', hC'⟩ := FramedLink.exists_map_eq (I := 𝓡 3) (J := 𝓡 3)
    (f := (Subtype.val : farOpen k → (capUnion k).carrier)) contMDiff_subtype_val
    Subtype.val_injective
    (fun x => (((farOpen k).isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv
      (by simp)).bijective)
    C hs
  subst hC'
  exact ⟨C', e, hC⟩

include hl in
/-- The colours `0, …, m - 1` on the far cores are orthonormal. -/
theorem apply_capVector_colours {m : ℕ} (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {B : bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ[ℂ] bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    {E : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a →ₗ[ℂ]
      bhmvSpace θ ⟨tori k, l, hl⟩}
    (hE : ∀ (L : FramedLink (𝓡 3) (farOpen k)) (hL : ∀ i u,
        ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier),
        E (SkeinModule.mk _ ℂ a L) = bhmvSpace.vector θ ((capWeighted k l hl).withLink
          (L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv) hL).reverse)
    (C : FramedLink (𝓡 3) (farOpen k)) (e : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : farOpen k → (capUnion k).carrier)
          (C.band (e j) u) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTubes k j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), 1)⟩)
    (c d : Fin k → Fin m) :
    B (E (SkeinModule.threadEach _ a C fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)))
        (E (SkeinModule.threadEach _ a C fun i => Chebyshev.S ℂ ((d (e.symm i) : ℕ) : ℤ))) =
      if c = d then 1 else 0 := by
  have hp : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨ΦQ, hΦQ⟩ := exists_closedFunctional hp ha hθ (capUnion k)
  obtain ⟨ψ, hψ, hψn, hψf⟩ := exists_capFlip k
  set P : (Fin k → Fin m) → Fin C.numComponents → ℂ[X] :=
    fun c i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)
  have hexp : SkeinModule.threadEach ((capUnion k).orientation.restrict (farOpen k)) a C (P d) =
      ∑ i ∈ Fintype.piFinset fun x => (P d x).support,
        (∏ x, (P d x).coeff (i x)) • SkeinModule.mk _ ℂ a (C.parallel i) := rfl
  have hreal : ∀ i : Fin C.numComponents → ℕ,
      conj (∏ x, (P d x).coeff (i x)) = ∏ x, (P d x).coeff (i x) := fun i => by
    rw [map_prod]
    exact Finset.prod_congr rfl fun x _ => conj_coeff_chebyshevS _ _
  show B (E (SkeinModule.threadEach _ a C (P c))) (E (SkeinModule.threadEach _ a C (P d))) = _
  rw [hexp, map_sum, map_sum]
  simp only [map_smul, LinearMap.map_smulₛₗ, hreal,
    apply_capVector_capVector l hl hp ha hθ (hΦQ.comp_map ψ hψ) hB hE]
  set hQ := (isFramedLinkTubes_nearTubes k).reverse_tubes
  trans (ΦQ ∘ₗ SkeinModule.map ℂ a ψ.contMDiff ψ.injective hψ)
    (SkeinModule.union₂ (o₂ := (capUnion k).reverse.orientation.restrict (farOpen k)) ℂ a
      (isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse) hQ).contMDiff
      (capMap_val_injective (M := (capUnion k).reverse) hQ)
      (isOrientationPreserving_capMap_val (M := (capUnion k).reverse) hQ)
      contMDiff_subtype_val Subtype.val_injective
      ((capUnion k).reverse.orientation.isOrientationPreserving_restrict (farOpen k))
      (disjoint_range_capMap_val k) (SkeinModule.threadEach _ a C (P c))
      (SkeinModule.threadEach _ a C (P d)))
  · conv_rhs => arg 2; arg 2; rw [SkeinModule.threadEach]
    simp only [map_sum, map_smul]
  set f : farOpen k → (capUnion k).reverse.carrier :=
    capMap (M := (capUnion k).reverse) (fun i => nearTubes k i ∘ discConj) ∘ Subtype.val
  have hd : Disjoint (C.map (isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse) hQ).contMDiff
      (capMap_val_injective (M := (capUnion k).reverse) hQ)
      (isOrientationPreserving_capMap_val (M := (capUnion k).reverse) hQ).injective_mfderiv).image
      (C.map (N := (capUnion k).reverse.carrier) contMDiff_subtype_val Subtype.val_injective
        ((capUnion k).reverse.orientation.isOrientationPreserving_restrict
          (farOpen k)).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_range_capMap_val k).mono (image_subset_range _ _) (image_subset_range _ _)
  have hcc : Disjoint nearFramedCore.image farFramedCore.image := disjoint_image_framedCores
  have : ConnectedSpace circleTimesSphereManifold.carrier :=
    CircleSurgery.connectedSpace_circleTimesSphere
  obtain ⟨ΦA, hΦA, -⟩ := circleTimesSphereManifold.exists_pairFunctional (a := a) hp ha
  set K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier := nearFramedCore.union farFramedCore hcc
  set U := (C.map (isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse) hQ).contMDiff
      (capMap_val_injective (M := (capUnion k).reverse) hQ)
      (isOrientationPreserving_capMap_val (M := (capUnion k).reverse) hQ).injective_mfderiv).union
    (C.map (N := (capUnion k).reverse.carrier) contMDiff_subtype_val Subtype.val_injective
      ((capUnion k).reverse.orientation.isOrientationPreserving_restrict
        (farOpen k)).injective_mfderiv) hd
  set U' := U.map ψ.contMDiff ψ.injective hψ.injective_mfderiv
  have key : ΦQ (SkeinModule.threadEach (capUnion k).orientation a U'
      (Fin.append (P c) (P d))) = if c = d then 1 else 0 := by
    let idx : Fin U'.numComponents ≃ Fin k × Fin K.numComponents :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr e.symm e.symm).trans (pairEquiv k))
    have hidx₁ : ∀ i : Fin C.numComponents,
        idx (Fin.castAdd C.numComponents i) = (e.symm i, (0 : Fin 2)) := fun i =>
      congrArg (fun q => ((Equiv.sumCongr e.symm e.symm).trans (pairEquiv k)) q)
        (finSumFinEquiv_symm_apply_castAdd i)
    have hidx₂ : ∀ i : Fin C.numComponents,
        idx (Fin.natAdd C.numComponents i) = (e.symm i, (1 : Fin 2)) := fun i =>
      congrArg (fun q => ((Equiv.sumCongr e.symm e.symm).trans (pairEquiv k)) q)
        (finSumFinEquiv_symm_apply_natAdd i)
    have hbands : ∀ j u, U'.band j u = tangentMap (𝓡 3) (𝓡 3)
        (circleTimesSphereManifold.copiesIncl (idx j).1) (K.band (idx j).2 u) := fun j u => by
      revert j
      refine fun j => Fin.addCases (m := C.numComponents) (n := C.numComponents)
        (fun i => ?_) (fun i => ?_) j
      · refine Eq.trans ?_ (congrArg (fun q : Fin k × Fin K.numComponents => tangentMap (𝓡 3) (𝓡 3)
          (circleTimesSphereManifold.copiesIncl q.1) (K.band q.2 u)) (hidx₁ i)).symm
        show tangentMap (𝓡 3) (𝓡 3) ψ (U.band (Fin.castAdd _ i) u) = _
        refine (congrArg (tangentMap (𝓡 3) (𝓡 3) ψ)
          (congrFun (Fin.append_left (m := C.numComponents) (n := C.numComponents) _ _ i) u)).trans ?_
        have hK : K.band (0 : Fin 2) u = nearFramedCore.band (0 : Fin 1) u :=
          congrFun (Fin.append_left (m := 1) (n := 1) nearFramedCore.band farFramedCore.band (0 : Fin 1)) u
        rw [hK]
        refine Eq.trans ?_ (congrArg _ (band_nearFramedCore u (0 : Fin 1))).symm
        show tangentMap (𝓡 3) (𝓡 3) ψ (tangentMap (𝓡 3) (𝓡 3) f (C.band i u)) = _
        obtain ⟨j, rfl⟩ := e.surjective i
        rw [e.symm_apply_apply]
        show _ = tangentMap (𝓡 3) (𝓡 3) (circleTimesSphereManifold.copiesIncl j) _
        have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
          isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse) hQ
        rw [← tangentMap_comp_at (g := ψ) (C.band (e j) u) (ψ.mdifferentiable (by simp) _)
          ((hf _).mdifferentiableAt (by simp))]
        have hg : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3)
            (ψ ∘ capMap (M := (capUnion k).reverse) fun i => nearTubes k i ∘ discConj)
            (farTubes k j x) := fun x =>
          (ψ.mdifferentiable (by simp) _).comp _
            ((isLocalDiffeomorphAt_capMap (M := (capUnion k).reverse) hQ j x).mdifferentiableAt
              (by simp))
        have hproj : (C.band (e j) u).proj.1 = farTubes k j (Link.tubeCover (u, 0)) :=
          congrArg Bundle.TotalSpace.proj (hC j u)
        show tangentMap (𝓡 3) (𝓡 3)
          ((ψ ∘ capMap (M := (capUnion k).reverse) fun i => nearTubes k i ∘ discConj) ∘
            Subtype.val) (C.band (e j) u) = _
        rw [tangentMap_comp_at (C.band (e j) u) (hproj ▸ hg _)
          (((farOpen k).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp)), hC j u,
          ← tangentMap_comp_at (f := farTubes k j ∘ Link.tubeCover) _ (hg _) (mdifferentiableAt_comp_tubeCover ((isFramedLinkTubes_farTubes k).tube j).isLocalDiffeomorph _)]
        refine Eq.trans ?_ (tangentMap_comp_at _
          ((circleTimesSphereManifold.isLocalDiffeomorph_copiesIncl j _).mdifferentiableAt (by simp))
          (mdifferentiableAt_comp_tubeCover CircleSurgery.isLocalDiffeomorph_nearTube _))
        refine congrArg (fun g => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g _) (funext fun x => ?_)
        show ψ (capMap _ (farTubes k j (Link.tubeCover x))) = nearTubes k j (Link.tubeCover x)
        rw [capMap_farTubes]
        show ψ (nearTubes k j (discConj (Link.tubeCover x))) = _
        rw [hψn]
        simp [discConj_eq]
      · refine Eq.trans ?_ (congrArg (fun q : Fin k × Fin K.numComponents => tangentMap (𝓡 3) (𝓡 3)
          (circleTimesSphereManifold.copiesIncl q.1) (K.band q.2 u)) (hidx₂ i)).symm
        show tangentMap (𝓡 3) (𝓡 3) ψ (U.band (Fin.natAdd _ i) u) = _
        refine (congrArg (tangentMap (𝓡 3) (𝓡 3) ψ)
          (congrFun (Fin.append_right (m := C.numComponents) (n := C.numComponents) _ _ i) u)).trans
            ?_
        have hK : K.band (1 : Fin 2) u = farFramedCore.band (0 : Fin 1) u :=
          congrFun (Fin.append_right (m := 1) (n := 1) nearFramedCore.band farFramedCore.band (0 : Fin 1)) u
        rw [hK]
        refine Eq.trans ?_ (congrArg _ (band_farFramedCore u (0 : Fin 1))).symm
        obtain ⟨j, rfl⟩ := e.surjective i
        rw [e.symm_apply_apply]
        show tangentMap (𝓡 3) (𝓡 3) ψ
          (tangentMap (𝓡 3) (𝓡 3) Subtype.val (C.band (e j) u)) =
            tangentMap (𝓡 3) (𝓡 3) (circleTimesSphereManifold.copiesIncl j) _
        rw [hC j u, ← tangentMap_comp_at (g := ψ) _ (ψ.mdifferentiable (by simp) _)
          (mdifferentiableAt_comp_tubeCover ((isFramedLinkTubes_farTubes k).tube j).isLocalDiffeomorph _)]
        refine Eq.trans ?_ (tangentMap_comp_at _
          ((circleTimesSphereManifold.isLocalDiffeomorph_copiesIncl j _).mdifferentiableAt (by simp))
          (mdifferentiableAt_comp_tubeCover CircleSurgery.isLocalDiffeomorph_farTube _))
        let σ : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
          (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
        rw [show ψ ∘ farTubes k j ∘ Link.tubeCover =
          (circleTimesSphereManifold.copiesIncl j ∘ CircleSurgery.farTube ∘ Link.tubeCover) ∘ σ
          from funext fun x => (hψf j _).trans (congrArg (farTubes k j) (by
            simp [σ, discConj_eq, Link.tubeCover]))]
        refine (tangentMap_comp_at _ ((circleTimesSphereManifold.isLocalDiffeomorph_copiesIncl j
              _).mdifferentiableAt (by simp) |>.comp _
            (mdifferentiableAt_comp_tubeCover CircleSurgery.isLocalDiffeomorph_farTube _))
            σ.differentiableAt.mdifferentiableAt).trans ?_
        refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
        · simp [σ]
        · show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) σ (u, 0) ((0 : ℝ), (1 : ℂ)) = _
          rw [mfderiv_eq_fderiv, σ.fderiv]
          exact Prod.ext rfl (map_one (starRingEnd ℂ))
    have hfun : (Fin.append (P c) (P d) : Fin U'.numComponents → ℂ[X]) = fun j =>
        (Fin.append (fun _ : Fin 1 => Chebyshev.S ℂ ((c (idx j).1 : ℕ) : ℤ))
          fun _ : Fin 1 => Chebyshev.S ℂ ((d (idx j).1 : ℕ) : ℤ)) (idx j).2 := by
      refine funext fun j => Fin.addCases (m := C.numComponents) (n := C.numComponents)
        (fun i => ?_) (fun i => ?_) j
      · exact (Fin.append_left ..).trans (congrArg (fun q : Fin k × Fin 2 =>
          (Fin.append (fun _ : Fin 1 => Chebyshev.S ℂ ((c q.1 : ℕ) : ℤ))
            fun _ : Fin 1 => Chebyshev.S ℂ ((d q.1 : ℕ) : ℤ)) q.2) (hidx₁ i)).symm
      · exact (Fin.append_right ..).trans (congrArg (fun q : Fin k × Fin 2 =>
          (Fin.append (fun _ : Fin 1 => Chebyshev.S ℂ ((c q.1 : ℕ) : ℤ))
            fun _ : Fin 1 => Chebyshev.S ℂ ((d q.1 : ℕ) : ℤ)) q.2) (hidx₂ i)).symm
    rw [hfun]
    refine (apply_threadEach_copies hp ha hθ (isClosedFunctional_of_isPairValue hθ hΦA) K k hΦQ U'
      idx hbands fun j => Fin.append (fun _ : Fin 1 => Chebyshev.S ℂ ((c j : ℕ) : ℤ))
          fun _ : Fin 1 => Chebyshev.S ℂ ((d j : ℕ) : ℤ)).trans ?_
    refine (Finset.prod_congr rfl fun j _ =>
      CircleSurgery.apply_threadEach_cores_chebyshev_of_odd ha ΦA hΦA (c j).2 (d j).2).trans ?_
    by_cases hcd : c = d
    · simp [hcd]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hcd
      rw [if_neg hcd]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun e => hj (Fin.ext e))
  refine Eq.trans ?_ key
  refine congrArg ΦQ (Eq.trans (congrArg (SkeinModule.map ℂ a ψ.contMDiff ψ.injective hψ) ?_)
    (SkeinModule.threadEach_map U (Fin.append (P c) (P d)) ψ.contMDiff ψ.injective hψ).symm)
  exact (SkeinModule.threadEach_union_map C C (P c) (P d)
    (isLocalDiffeomorph_capMap_val (M := (capUnion k).reverse) hQ).contMDiff
    (capMap_val_injective (M := (capUnion k).reverse) hQ)
    (isOrientationPreserving_capMap_val (M := (capUnion k).reverse) hQ)
    contMDiff_subtype_val Subtype.val_injective
    ((capUnion k).reverse.orientation.isOrientationPreserving_restrict (farOpen k))
    (disjoint_range_capMap_val k) hd).symm

/-- The value of the double of an exterior of tubes is the sum of the squared norms of the values
of the manifold on the cores coloured `0, …, m - 1`. -/
theorem thetaValue_double_eq_sum {m : ℕ} (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    (hdim : Module.finrank ℂ (bhmvSpace θ ⟨tori k, l, hl⟩) ≤ m ^ k)
    (h : IsFramedLinkTubes M.orientation t)
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ (2 * m + 1) Φ)
    (C : FramedLink (𝓡 3) M.carrier) (e : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (e j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hy) :
    θ (((tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy).reverse.comp
        ((tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy)) =
      ((∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach M.orientation a C
        fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hp : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨-, htqft⟩ := exists_bhmv_tqft_proved (2 * m + 1) hp a ha
  obtain ⟨hfin, -, -, hform⟩ := htqft θ hθ
  have := hfin ⟨tori k, l, hl⟩
  obtain ⟨B, hB⟩ := hform ⟨tori k, l, hl⟩
  obtain ⟨E, hE⟩ := exists_capVector l hl hp ha hθ
  obtain ⟨C₁, e₁, hC₁⟩ := exists_farCores k
  set P : (Fin k → Fin m) → Fin C₁.numComponents → ℂ[X] :=
    fun c i => Chebyshev.S ℂ ((c (e₁.symm i) : ℕ) : ℤ)
  set ε : (Fin k → Fin m) → bhmvSpace θ ⟨tori k, l, hl⟩ := fun c =>
    E (SkeinModule.threadEach _ a C₁ (P c))
  have hδ : ∀ c d, B (ε c) (ε d) = if c = d then 1 else 0 :=
    apply_capVector_colours l hl hm ha hθ hB hE C₁ e₁ hC₁
  have hind : LinearIndependent ℂ ε := by
    refine Fintype.linearIndependent_iff.2 fun g hg d => ?_
    have := congrArg (fun u => B u (ε d)) hg
    simpa [map_sum, LinearMap.sum_apply, hδ, Finset.sum_ite_eq'] using this
  have hcard : Fintype.card (Fin k → Fin m) = Module.finrank ℂ (bhmvSpace θ ⟨tori k, l, hl⟩) := by
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at this ⊢
    omega
  set X := bhmvSpace.vector θ
    ((tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy).reverse with hX
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hind.span_eq_top_of_card_eq_finrank' hcard).ge (Submodule.mem_top : X ∈ ⊤))
  set β : (Fin k → Fin m) → ℂ := fun c => Φ (SkeinModule.threadEach M.orientation a C
    fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))
  set w := LinkDiagram.bhmvKappa (2 * m + 1) a ^
    ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight with hwdef
  have hβ : ∀ c, B (ε c) X = w * β c := fun c => by
    rw [hX, apply_capVector_exterior l hl hp ha hθ h hΦ hB hE hy]
    refine congrArg (fun x => w * Φ x) ?_
    rw [← SkeinModule.threadEach_map C₁ (P c)]
    refine (SkeinModule.threadEach_of_band_eq (e.symm.trans e₁) (fun _ => false) (fun i u => ?_)
      _).symm.trans (congrArg _ (funext fun i => ?_)) |>.symm
    · obtain ⟨j, rfl⟩ := e.surjective i
      show tangentMap (𝓡 3) (𝓡 3) (capMap t ∘ Subtype.val) (C₁.band (e₁ (e.symm (e j))) u) = _
      rw [e.symm_apply_apply, hC]
      have hproj : (C₁.band (e₁ j) u).proj.1 = farTubes k j (Link.tubeCover (u, 0)) :=
        congrArg Bundle.TotalSpace.proj (hC₁ j u)
      rw [tangentMap_comp_at (C₁.band (e₁ j) u)
        (hproj ▸ (isLocalDiffeomorphAt_capMap h j _).mdifferentiableAt (by simp))
        (((farOpen k).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp)), hC₁ j u,
        ← tangentMap_comp_at (f := farTubes k j ∘ Link.tubeCover) _
          ((isLocalDiffeomorphAt_capMap h j _).mdifferentiableAt (by simp))
          (mdifferentiableAt_comp_tubeCover ((isFramedLinkTubes_farTubes k).tube j).isLocalDiffeomorph _)]
      exact congrArg (fun g => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g _)
        (funext fun x => capMap_farTubes t j (Link.tubeCover x))
    · exact congrArg (fun j => Chebyshev.S ℂ ((c j : ℕ) : ℤ)) (e.symm_apply_apply _)
  -- the form is hermitian on these vectors, as reversal conjugates the values
  have hherm : ∀ c, B X (ε c) = conj (B (ε c) X) := fun c => by
    have hexp : SkeinModule.threadEach ((capUnion k).orientation.restrict (farOpen k)) a C₁ (P c) =
        ∑ i ∈ Fintype.piFinset fun x => (P c x).support,
          (∏ x, (P c x).coeff (i x)) • SkeinModule.mk _ ℂ a (C₁.parallel i) := rfl
    simp only [ε, hexp, map_sum, map_smul, LinearMap.map_smulₛₗ, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hE _ fun j u => capLift_mem_interior l hl _, hX, hB, hB,
      ← LinkedBordism.thetaValue_reverse ha hp hθ (fun W x y => LinkedBordism.IsThetaValue.unique
        fun A hA L s t hs ht => by
          obtain ⟨Φ', hΦ', -⟩ := A.exists_pairFunctional hp ha
          exact (hΦ' L s hs).trans (hΦ' L t ht).symm),
      LinkedBordism.thetaValue_congr hp ha hθ ((LinkedBordism.reverse_comp _ _).trans
        (LinkedBordism.IsEquivalent.comp (LinkedBordism.reverse_reverse _) (.refl _)))]
  have hκ : conj w * w = 1 := by
    rw [hwdef, map_zpow₀, conj_bhmvKappa ha hp, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))]
  have hγd : ∀ d, γ d = conj (B (ε d) X) := fun d => by
    rw [← hherm, ← hγ]
    simp [map_sum, LinearMap.sum_apply, hδ, Finset.sum_ite_eq']
  have hXX : B X X = ∑ c, γ c * B (ε c) X := by
    conv_lhs => arg 1; rw [← hγ]
    simp [map_sum, LinearMap.sum_apply]
  rw [← LinkedBordism.thetaValue_congr hp ha hθ
    (LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _)), ← hB, ← hX, hXX,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hγd, hβ, map_mul, show conj w * conj (β c) * (w * β c) =
    (conj w * w) * (conj (β c) * β c) by ring, hκ, one_mul, Complex.conj_mul']
  push_cast
  rfl

end Canon.TubeExterior

end
