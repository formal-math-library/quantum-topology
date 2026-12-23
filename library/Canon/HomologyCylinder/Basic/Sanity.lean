/-
Tests for homology cylinders, their product and mapping cylinders.
-/
import Canon.HomologyCylinder.Basic
import Canon.HomologyCylinder.Equivalence.Sanity
import Canon.Lemmas.HomologyCylinder.ClassesMonoid
import Canon.Lemmas.HomologyCylinder.ClosureLocal
import Canon.Lemmas.HomologyCylinder.DiscExample
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.JohnsonTensor
import Canon.Lemmas.HomologyCylinder.OrientationClass
import Canon.Lemmas.HomologyCylinder.TrivialCylinder
import Canon.HomologyCylinder.Surface.Sanity
import Canon.TopManifold.RelativeFundamentalClass.Sanity

/-!
# Tests for homology cylinders

The 3-ball is a cylinder over the disc and a mapping cylinder exists for every mapping class.
Each embedding is compatible with one orientation of the 3-manifold only.  Products stack the
first cylinder on the second, have the trivial cylinder as unit and turn mapping cylinders into
that of the composite.
-/

noncomputable section

namespace HomologyCylinder.Sanity

open CategoryTheory AlgebraicTopology TopManifold Set

variable {g : ℕ} {S : Surface.OneBoundary g}

/-! ### The cylinders -/

/-- The 3-ball is a cylinder over the disc. -/
theorem exists_ball : ∃ (S : Surface.OneBoundary 0) (M : HomologyCylinder S),
    Nonempty (M.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      M.plus ≠ M.minus ∧ Submodule.span ℤ {M.fundamentalClass} = ⊤ := by
  obtain ⟨S, M, e, f, hp, hm, hz⟩ := Disc.exists_cylinder
  refine ⟨S, M, ⟨f.symm⟩, fun h => ?_, hz⟩
  obtain ⟨x, hx⟩ := S.exists_notMem_boundary
  exact hx (eq_and_mem_boundary_of_plus_eq_minus
    (DFunLike.congr_fun h x : M.plus x = M.minus x)).2

/-- A point of the carrier is on the boundary exactly when it is a value of an embedding, and
both embeddings are injective. -/
theorem boundary_spec (M : HomologyCylinder S) :
    (∀ a, a ∈ manifoldBoundary 3 M.carrier ↔ (∃ x, M.plus x = a) ∨ ∃ x, M.minus x = a) ∧
      Function.Injective M.plus ∧ Function.Injective M.minus :=
  ⟨fun a => (Set.ext_iff.1 M.range_union_range a).symm, M.isEmbedding_plus.injective,
    M.isEmbedding_minus.injective⟩

/-- The embeddings agree exactly on the boundary circle. -/
theorem plus_eq_minus_iff (M : HomologyCylinder S) (x y : S.carrier) :
    M.plus x = M.minus y ↔ x = y ∧ x ∈ S.boundary :=
  ⟨fun h => eq_and_mem_boundary_of_plus_eq_minus h,
    fun ⟨h, hx⟩ => h ▸ M.eq_on_boundary x hx⟩

/-- The carrier is a compact connected manifold of dimension three with second homology zero. -/
theorem carrier_spec (M : HomologyCylinder S) :
    IsTopologicalManifold 3 M.carrier ∧ CompactSpace M.carrier ∧ PathConnectedSpace M.carrier ∧
      Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of M.carrier)) :=
  ⟨M.isTopologicalManifold, M.compactSpace, M.pathConnectedSpace_carrier,
    (subsingleton_homology_of_isIso S M.plus M.isIso_plus).1⟩

/-- The class of a cylinder is not equal to its negative. -/
theorem fundamentalClass_ne_neg (M : HomologyCylinder S) :
    M.fundamentalClass ≠ -M.fundamentalClass := by
  intro h
  obtain ⟨μ, hμ⟩ := M.exists_orientation
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary M.isTopologicalManifold
  have hx : G (M.plus S.basepoint, 1) ∉ manifoldBoundary 3 M.carrier := hG _
  obtain ⟨Φ, hΦ⟩ := M.isTopologicalManifold.exists_halfSpace_chart (G (M.plus S.basepoint, 1))
  exact not_isRelativeFundamentalClass_neg M.isClosed_manifoldBoundary ⟨_, hx⟩ Φ hΦ hμ (h ▸ hμ)

/-- With the orientation reversed neither embedding has the required behaviour. -/
theorem orientation_not_reversed (M : HomologyCylinder S) :
    boundaryPartClass M.fundamentalClass (range M.minus)
        (subset_right_of_union_eq M.range_union_range) ≠
      -embeddedClass S M.plus (range M.minus) (subset_right_of_union_eq M.range_union_range)
        (mapsTo_univ_of_range_subset S (subset_left_of_union_eq M.range_union_range))
        (mapsTo_range_of_eqOn S M.eq_on_boundary) ∧
    boundaryPartClass M.fundamentalClass (range M.plus)
        (subset_left_of_union_eq M.range_union_range) ≠
      embeddedClass S M.minus (range M.plus) (subset_left_of_union_eq M.range_union_range)
        (mapsTo_univ_of_range_subset S (subset_right_of_union_eq M.range_union_range))
        (mapsTo_range_of_eqOn S fun x hx => (M.eq_on_boundary x hx).symm) := by
  obtain ⟨-, h3⟩ := subsingleton_homology_of_isIso S M.plus M.isIso_plus
  have hneg : ∀ (B : Set M.carrier) (hB : B ⊆ manifoldBoundary 3 M.carrier),
      boundaryPartClass (-M.fundamentalClass) B hB = -boundaryPartClass M.fundamentalClass B hB :=
    fun B hB => by simp only [boundaryPartClass, map_neg]
  refine ⟨fun e => fundamentalClass_ne_neg M ?_, fun e => fundamentalClass_ne_neg M ?_⟩
  · refine orientationClass_unique S M.minus M.isEmbedding_minus h3
      (subset_right_of_union_eq M.range_union_range) ?_
    rw [hneg, e, neg_neg]
    exact e.symm.trans M.orientation_plus
  · refine orientationClass_unique S M.plus M.isEmbedding_plus h3
      (subset_left_of_union_eq M.range_union_range) ?_
    rw [hneg, e]
    exact e.symm.trans M.orientation_minus

/-- On the ball over the disc the orientations are the given ones and not the opposite ones, and
some value of the top embedding is no value of the bottom one. -/
theorem exists_ball_orientation : ∃ (S : Surface.OneBoundary 0) (M : HomologyCylinder S),
    boundaryPartClass M.fundamentalClass (range M.minus)
        (subset_right_of_union_eq M.range_union_range) ≠
      -embeddedClass S M.plus (range M.minus) (subset_right_of_union_eq M.range_union_range)
        (mapsTo_univ_of_range_subset S (subset_left_of_union_eq M.range_union_range))
        (mapsTo_range_of_eqOn S M.eq_on_boundary) ∧
    boundaryPartClass M.fundamentalClass (range M.plus)
        (subset_left_of_union_eq M.range_union_range) ≠
      embeddedClass S M.minus (range M.plus) (subset_left_of_union_eq M.range_union_range)
        (mapsTo_univ_of_range_subset S (subset_right_of_union_eq M.range_union_range))
        (mapsTo_range_of_eqOn S fun x hx => (M.eq_on_boundary x hx).symm) ∧
    ∃ x, M.plus x ∉ range M.minus := by
  obtain ⟨S, M, -⟩ := exists_ball
  obtain ⟨x, hx⟩ := S.exists_notMem_boundary
  refine ⟨S, M, (orientation_not_reversed M).1, (orientation_not_reversed M).2, x, ?_⟩
  rintro ⟨y, hy⟩
  exact hx (eq_and_mem_boundary_of_plus_eq_minus hy.symm).2

/-- Both embeddings induce isomorphisms on homology, so genus `0` gives an acyclic cylinder and
genus `1` does not. -/
theorem exists_genus_one : ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S),
    ¬Subsingleton ((singularHomologyB ℤ 1).obj (TopCat.of M.carrier)) := by
  obtain ⟨S, φ, h, hφh⟩ := HoledTorus.exists_linearMap_eq_one
  obtain ⟨M, hM⟩ := exists_isMappingCylinder (S := S) 1
  refine ⟨S, M, fun hsub => ?_⟩
  have := M.isIso_plus 1
  have hi : Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom M.plus)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h0 : h = 0 := hi (hsub.elim _ _)
  rw [h0, map_zero] at hφh
  exact zero_ne_one hφh

/-- The first homology of a cylinder over `Σ_{g,1}` is free abelian of rank `2g`, carried by
either embedding. -/
theorem homology_one_equiv (M : HomologyCylinder S) :
    Nonempty ((singularHomologyB ℤ 1).obj (TopCat.of M.carrier) ≃ₗ[ℤ] (Fin (2 * g) →₀ ℤ)) := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  let f : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ]
      (singularHomologyB ℤ 1).obj (TopCat.of M.carrier) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom M.plus)).hom
  have hf : Function.Bijective f := by
    have := M.isIso_plus 1
    exact ConcreteCategory.bijective_of_isIso _
  exact ⟨(LinearEquiv.ofBijective f hf).symm.trans (LinearEquiv.ofBijective (S.basisClass b)
    (Surface.OneBoundary.basisClass_bijective b)).symm⟩

/-! ### The mapping cylinder -/

/-- Every homeomorphism has a mapping cylinder, unique up to equivalence. -/
theorem exists_isMappingCylinder_unique (φ : S.homeoGroup) :
    ∃ M, IsMappingCylinder φ M ∧ ∀ M', IsMappingCylinder φ M' → Equivalent M M' := by
  obtain ⟨M, hM⟩ := exists_isMappingCylinder φ
  exact ⟨M, hM, fun M' h' => hM.equivalent h' (Homeomorph.IsotopicThrough.refl φ.2)⟩

/-- The identity of the disc has a mapping cylinder. -/
theorem exists_isMappingCylinder_example :
    ∃ (S : Surface.OneBoundary 0) (φ : S.homeoGroup) (M : HomologyCylinder S),
      IsMappingCylinder φ M := by
  obtain ⟨S, -⟩ := exists_ball
  obtain ⟨M, hM⟩ := exists_isMappingCylinder (S := S) 1
  exact ⟨S, 1, M, hM⟩

/-- In a mapping cylinder the top is the image of the top end moved by `φ`: the map from the top
is that from the bottom after `φ_*`. -/
theorem piPlus_of_isMappingCylinder {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) : M.piPlus = M.piMinus.comp (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom :=
  piPlus_eq_piMinus_comp_piMap h

/-- A point below the top and above the bottom is in the interior, away from the circle. -/
theorem exists_interior_of_isMappingCylinder {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) : ∃ q : C(S.carrier × unitInterval, M.carrier),
      (∀ x, M.minus x = q (x, 0)) ∧
      ∀ x t, x ∉ S.boundary → t ≠ 0 → t ≠ 1 → q (x, t) ∉ manifoldBoundary 3 M.carrier := by
  obtain ⟨q, -, hq, hp, hm⟩ := h
  refine ⟨q, hm, fun x t hx h0 h1 hb => ?_⟩
  rcases ((boundary_spec M).1 _).1 hb with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [hp, eq_comm] at hy
    exact ((hq _ _ _ _).1 hy).2.elim h1 hx
  · rw [hm, eq_comm] at hy
    exact ((hq _ _ _ _).1 hy).2.elim h0 hx

/-- Some cylinder is not the mapping cylinder of the identity. -/
theorem exists_not_isMappingCylinder_one :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S), ¬IsMappingCylinder 1 M := by
  obtain ⟨S, M, N, -, hne, -⟩ := exists_classes_ne
  by_contra! h
  exact hne ((h S M).equivalent (h S N) (Homeomorph.IsotopicThrough.refl (one_mem _)))

/-! ### The product -/

/-- Products exist and are unique up to equivalence of the factors and of the product. -/
theorem exists_isProduct_unique (M N : HomologyCylinder S) :
    ∃ P, IsProduct M N P ∧ ∀ M' N' P', IsProduct M' N' P' → Equivalent M M' → Equivalent N N' →
      Equivalent P P' := by
  obtain ⟨P, hP⟩ := exists_isProduct N M
  exact ⟨P, hP, fun M' N' P' h hM hN => hP.equivalent h hN hM⟩

/-- The product of two balls exists. -/
theorem exists_isProduct_example :
    ∃ (S : Surface.OneBoundary 0) (M N P : HomologyCylinder S), IsProduct M N P := by
  obtain ⟨S, M, -⟩ := exists_ball
  obtain ⟨P, hP⟩ := exists_isProduct M M
  exact ⟨S, M, M, P, hP⟩

/-- The first factor is on top: the top of the product comes from the first, the bottom from the
second. -/
theorem exists_embeddings_of_isProduct {M N P : HomologyCylinder S} (h : IsProduct M N P) :
    ∃ (jM : C(M.carrier, P.carrier)) (jN : C(N.carrier, P.carrier)),
      (∀ x, jM (M.plus x) = P.plus x) ∧ (∀ x, jN (N.minus x) = P.minus x) ∧
      ∀ x, jM (M.minus x) = jN (N.plus x) := by
  obtain ⟨jN, jM, -, -, -, hg, -, hm, hp⟩ := h
  exact ⟨jM, jN, fun x => (hp x).symm, fun x => (hm x).symm, fun x => (hg x).symm⟩

/-- The trivial cylinder is a unit on both sides. -/
theorem isProduct_trivial {E : HomologyCylinder S} (hE : IsMappingCylinder 1 E)
    (M : HomologyCylinder S) : IsProduct E M M ∧ IsProduct M E M :=
  ⟨hE.isProduct_top M, hE.isProduct_bottom M⟩

/-- The product is associative up to equivalence. -/
theorem isProduct_assoc {M N Q A B C D : HomologyCylinder S} (hA : IsProduct M N A)
    (hB : IsProduct A Q B) (hC : IsProduct N Q C) (hD : IsProduct M C D) : Equivalent B D :=
  (hC.assoc hD hA hB).symm

/-- The product of the mapping cylinders of `φ`, on top, and `ψ` is that of `ψ φ`. -/
theorem isProduct_mappingCylinder {φ ψ : S.homeoGroup} {M N P : HomologyCylinder S}
    (h : IsProduct M N P) (hM : IsMappingCylinder φ M) (hN : IsMappingCylinder ψ N) :
    IsMappingCylinder (ψ * φ) P :=
  h.isMappingCylinder hN hM

/-- The product of a twist cylinder and the trivial one is not the trivial one. -/
theorem exists_not_isProduct : ∃ (S : Surface.OneBoundary 1) (M N P : HomologyCylinder S),
    IsMappingCylinder 1 N ∧ IsMappingCylinder 1 P ∧ ¬IsProduct M N P := by
  obtain ⟨S, M, E, hE, hne, -⟩ := exists_classes_ne
  exact ⟨S, M, E, E, hE, hE, fun h => hne
    ((hE.isProduct_bottom M).equivalent h (Equivalent.refl _) (Equivalent.refl _))⟩

end HomologyCylinder.Sanity

end
