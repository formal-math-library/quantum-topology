/-
The surfaces of hierarchies in the words of their source.
-/
import Canon.Bridge.Proofs.Checks.Manifold3.HakenForms
import Canon.Lemmas.Checks.Manifold3.Proofs.OrientableTwoSided
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.Hierarchy
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces

/-!
# Hierarchies in the words of Lackenby

Lackenby admits orientable surfaces no component of which is a 2-sphere or a disc whose boundary
curve bounds a disc in the boundary of the manifold.  The surfaces of `Manifold3.IsHierarchy` and
`Manifold3.IsTopologicalHaken` are two-sided, and a disc is excluded when it moves into the
boundary through embeddings.  In an irreducible manifold the two agree, and the manifolds of a
hierarchy of an irreducible manifold are irreducible.

## Main results

* `Checks.HierarchySurfaces.isIsotopicIntoBoundary_iff`: the two ways to exclude discs agree.
* `Checks.HierarchySurfaces.isIsotopicIntoBoundary_iff_of_isHierarchy`: they agree in all manifolds
  of a hierarchy.
* `Checks.HierarchySurfaces.isWitness_iff`: the surfaces are the same.
* `Checks.HierarchySurfaces.isTopologicalHaken_iff`: so are the Haken manifolds.
* `Checks.HierarchySurfaces.isHierarchy_iff`: so are the hierarchies of irreducible manifolds.
-/

open Set Metric Topology TopManifold Manifold3

namespace Checks.HierarchySurfaces

variable {M : Type} [TopologicalSpace M]

/-- **In an irreducible 3-manifold a properly embedded disc is isotopic into the boundary exactly
when its boundary curve bounds a disc in the boundary of the manifold.** -/
theorem isIsotopicIntoBoundary_iff (hM : IsTopologicalManifold 3 M) (hirr : IsIrreducible M)
    {D : Set M} (hD : IsProperSubmanifold 3 2 D) (φ : D ≃ₜ closedBall (0 : ℂ) 1) :
    IsIsotopicIntoBoundary D ↔ Surface.BoundsDisk {y : boundary 3 M | (y : M) ∈ D} := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have hD' := Published3.Links.isProperlyEmbeddedSurface_iff.2 hD
  have hB : boundary 3 M = Canon.manifoldBoundary 3 M := hM.boundary_eq_other
  let e := Complex.closedBallHomeomorphEuclidean
  have he : ∀ z, ‖(e z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
    Complex.norm_closedBallHomeomorphEuclidean
  constructor
  · intro h
    obtain ⟨g, hg, hgD⟩ :=
      Published3.Links.exists_isBoundaryDisc_of_isIsotopicIntoBoundary hM.toOther hD' φ h
    have hgB : ∀ z, g (e z) ∈ boundary 3 M := fun z => hB ▸ hg.range_subset (mem_range_self _)
    refine ⟨fun z => ⟨g (e z), hgB z⟩, (hg.isEmbedding.comp e.isEmbedding).codRestrict _ hgB, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hgD.subset ⟨e z, (he z).trans hz, rfl⟩).1
    · intro hy
      obtain ⟨p, hp, hpy⟩ := hgD.superset ⟨hy, hB ▸ y.2⟩
      obtain ⟨z, rfl⟩ := e.surjective p
      exact ⟨z, (he z).symm.trans hp, Subtype.ext hpy⟩
  · rintro ⟨f, hf, hfD⟩
    have hmem : ∀ z, (f z : M) ∈ D ↔ ‖(z : ℂ)‖ = 1 := fun z =>
      (Set.ext_iff.1 hfD (f z)).symm.trans hf.injective.mem_set_image
    have he' : ∀ p, ‖(e.symm p : ℂ)‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ := fun p => by
      rw [← he, e.apply_symm_apply]
    refine (Published3.Links.isBoundaryParallel_of_isBoundaryDisc (hirr.toOther hM) hD' φ
      (g := fun p => f (e.symm p)) ⟨IsEmbedding.subtypeVal.comp (hf.comp e.symm.isEmbedding),
        range_subset_iff.2 fun p => hB ▸ (f (e.symm p)).2, ?_⟩ ?_).isIsotopicIntoBoundary hM
        hD'.isSurface
    · ext p
      exact (hmem _).trans (he' p ▸ Iff.rfl)
    · ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hmem _).2 ((he' p).trans hp), hB ▸ (f (e.symm p)).2⟩
      · rintro ⟨hyD, hyB⟩
        obtain ⟨z, hz, hzy⟩ := (Set.ext_iff.1 hfD ⟨y, hB ▸ hyB⟩).2 hyD
        exact ⟨e z, (he z).trans hz, by
          show (f (e.symm (e z)) : M) = y
          rw [e.symm_apply_apply, hzy]⟩

/-- The incompressible surfaces `S` of a 3-manifold `M` as Lackenby words them: nonempty, properly
embedded and orientable; no component is a 2-sphere, or a disc whose boundary curve bounds a disc in
`∂M`; and the boundary circle of a disc of `M` that meets `S` in this circle alone bounds a disc in
`S`. -/
def IsIncompressibleSurface (S : Set M) : Prop :=
  S.Nonempty ∧ IsProperSubmanifold 3 2 S ∧ Nonempty (Orientation 2 S) ∧
    (∀ x ∈ S, ¬ Nonempty
      (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    (∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) →
      ¬ Surface.BoundsDisk {y : boundary 3 M | (y : M) ∈ connectedComponentIn S x}) ∧
    IsLoopIncompressible S

/-- **The surfaces of hierarchies are the incompressible surfaces of Lackenby**, in a compact
orientable irreducible 3-manifold. -/
theorem isWitness_iff [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (o : Nonempty (Orientation 3 M)) (hirr : IsIrreducible M) {S : Set M} :
    IsTopologicalHaken.IsWitness S ↔ IsIncompressibleSurface S := by
  constructor
  · rintro ⟨hp, h2, -, -, -, -, hne, hsph, -, hdisc, hloop⟩
    refine ⟨hne, hp, (OrientableTwoSided.isTwoSided_iff hM o hp).1 h2, hsph, fun x hx ⟨φ⟩ h => ?_,
      hloop⟩
    exact hdisc x hx ⟨⟨φ⟩, (isIsotopicIntoBoundary_iff hM hirr (hp.connectedComponentIn x) φ).2 h⟩
  · rintro ⟨hne, hp, hS, hsph, hdisc, hloop⟩
    have h2 := (OrientableTwoSided.isTwoSided_iff hM o hp).2 hS
    obtain ⟨-, hS2, hbd, hcl⟩ := IsSurfaceIn.of_isProperSubmanifold hM hp
    refine ⟨hp, h2, hM, hS2, hbd, hcl, hne, hsph, fun x hx h => ?_, fun x hx ⟨⟨φ⟩, h⟩ =>
      hdisc x hx ⟨φ⟩ ((isIsotopicIntoBoundary_iff hM hirr (hp.connectedComponentIn x) φ).1 h),
      hloop⟩
    obtain ⟨_, -, _, ⟨_⟩⟩ := ClosedSurfaces.exists_chartedSpace h
    exact (ComparisonTheorems.NormalEfficiency.isTwoSided_iff_of_isClosedManifold hM o .of_chartedSpace
      (hp.connectedComponentIn x)).2 (.inl h) (h2.connectedComponentIn hp x)

/-- **Haken manifolds in the words of Lackenby.** -/
theorem isTopologicalHaken_iff : IsTopologicalHaken M ↔
    CompactSpace M ∧ ConnectedSpace M ∧ IsTopologicalManifold 3 M ∧ Nonempty (Orientation 3 M) ∧
      IsIrreducible M ∧ ∃ S : Set M, IsIncompressibleSurface S :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hM => and_congr_right
    fun o => and_congr_right fun hirr => exists_congr fun _ => isWitness_iff hM o hirr

/-- What each manifold of a hierarchy hands on to the next one. -/
private def IsStage (A : Set M) : Prop :=
  CompactSpace A ∧ IsTopologicalManifold 3 A ∧ Nonempty (Orientation 3 A) ∧
    Manifold3.IsIrreducible A

private theorem IsStage.cut {A B S : Set M} (hA : IsStage A) (hBA : B ⊆ A)
    (hS : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A))
    (hcut : IsCutAlong (Subtype.val ⁻¹' S : Set A) (Subtype.val ⁻¹' B)) : IsStage B := by
  obtain ⟨hc, hM, ⟨o⟩, hirr⟩ := hA
  obtain ⟨hp, h2, hi⟩ := id hS
  have ⟨_, hS2, _, _, _, hsph, _⟩ := hi
  let e : (Subtype.val ⁻¹' B : Set A) ≃ₜ B :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, inter_eq_right.2 hBA]))
  have hcl : IsClosed (Subtype.val ⁻¹' B : Set A) := by
    obtain ⟨c, hc, -, -, h⟩ := hcut
    rw [h]
    exact (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hB : IsTopologicalManifold 3 (Subtype.val ⁻¹' B : Set A) :=
    .ofOther (NormalSurfaces.Haken.Hierarchy.isOrientableManifold_of_isCutAlong
      (Export.isOrientableManifold_of_orientation (by norm_num) hM o) hS2 hcut).1
  have := isCompact_iff_compactSpace.1 hcl.isCompact
  refine ⟨e.compactSpace, hB.of_homeomorph e, ?_, ?_⟩
  · exact FiniteTypeFoundations.nonempty_orientation_of_injective (hB.of_homeomorph e) hM o
      (continuous_inclusion hBA) (inclusion_injective hBA)
  · exact (NormalSurfaces.Haken.Hierarchy.isIrreducible_of_isCutAlong_of_isPi1Injective hM.toOther
      hirr hp (hi.isPi1Injective_of_isTwoSided h2) hsph hcut).of_isOpenEmbedding_of_isClosed_range
      e.symm.isOpenEmbedding e.symm.isClosedEmbedding.isClosed_range

/-- The whole manifold is the first stage. -/
private theorem isStage_univ [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (o : Nonempty (Orientation 3 M)) (hirr : Manifold3.IsIrreducible M) :
    IsStage (univ : Set M) := by
  let e := (Homeomorph.Set.univ M).symm
  exact ⟨e.compactSpace, hM.of_homeomorph e,
    FiniteTypeFoundations.nonempty_orientation_of_injective (hM.of_homeomorph e) hM o.some
      e.symm.continuous e.symm.injective,
    hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
      e.symm.isClosedEmbedding.isClosed_range⟩

variable {n : ℕ} {X : Fin (n + 1) → Set M} {S : Fin n → Set M}

private theorem isStage_of_isHierarchy (h : IsHierarchy X S) (hirr : Manifold3.IsIrreducible M) :
    ∀ i, IsStage (X i) := by
  obtain ⟨⟨_, hM, o⟩, h0, hs, -⟩ := h
  exact Fin.induction (h0 ▸ isStage_univ hM o hirr) fun i ih =>
    have ⟨_, hX, _, hS, hcut⟩ := hs i
    ih.cut hX hS hcut

/-- **In the manifolds of a hierarchy of an irreducible manifold a proper disc is isotopic into the
boundary exactly when its boundary curve bounds a disc in the boundary.** -/
theorem isIsotopicIntoBoundary_iff_of_isHierarchy (h : IsHierarchy X S)
    (hirr : Manifold3.IsIrreducible M) (i : Fin (n + 1)) {D : Set (X i)}
    (hD : IsProperSubmanifold 3 2 D) (φ : D ≃ₜ closedBall (0 : ℂ) 1) :
    IsIsotopicIntoBoundary D ↔ Surface.BoundsDisk {y : boundary 3 (X i) | y.1 ∈ D} :=
  have ⟨_, hX, _, hXirr⟩ := isStage_of_isHierarchy h hirr i
  isIsotopicIntoBoundary_iff hX hXirr hD φ

/-- **The hierarchies of an irreducible manifold are those of Lackenby**: their surfaces are
incompressible in his words. -/
theorem isHierarchy_iff (hirr : Manifold3.IsIrreducible M) : IsHierarchy X S ↔
    (CompactSpace M ∧ IsTopologicalManifold 3 M ∧ Nonempty (Orientation 3 M)) ∧ X 0 = univ ∧
      (∀ i : Fin n, S i ⊆ X i.castSucc ∧ X i.succ ⊆ X i.castSucc ∧
        IsIncompressibleSurface (Subtype.val ⁻¹' S i : Set (X i.castSucc)) ∧
        IsCutAlong (Subtype.val ⁻¹' S i : Set (X i.castSucc)) (Subtype.val ⁻¹' X i.succ)) ∧
      ∀ x ∈ X (Fin.last n), Nonempty (connectedComponentIn (X (Fin.last n)) x ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun i => ?_, h.2.2.2⟩
    obtain ⟨_, hM, o, hirr⟩ := isStage_of_isHierarchy h hirr i.castSucc
    obtain ⟨hS, hX, -, hw, hcut⟩ := h.2.2.1 i
    exact ⟨hS, hX, (isWitness_iff hM o hirr).1 hw, hcut⟩
  · rintro ⟨⟨_, hM, o⟩, h0, hs, hb⟩
    have hX : ∀ i, IsStage (X i) := Fin.induction (h0 ▸ isStage_univ hM o hirr) fun i ih =>
      have ⟨_, hX, hS, hcut⟩ := hs i
      have ⟨_, hM, o, hirr⟩ := ih
      ih.cut hX ((isWitness_iff hM o hirr).2 hS) hcut
    refine ⟨⟨‹_›, hM, o⟩, h0, fun i => ?_, hb⟩
    obtain ⟨hS, hX', hw, hcut⟩ := hs i
    obtain ⟨_, hM, o, hirr⟩ := hX i.castSucc
    refine ⟨hS, hX', ?_, (isWitness_iff hM o hirr).2 hw, hcut⟩
    have h := hw.2.1.2.1.isCompact.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hS] at h

end Checks.HierarchySurfaces
