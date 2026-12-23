import Canon.Geometry.Manifold.Bordism.Haloed.Sanity
import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.PuncturedPlane
import Canon.Lemmas.Manifold.InclusionSite

/-!
# Surfaces around haloed manifolds

The halations of the examples lie in the surfaces `ℝ²` and `S¹ × ℝ`. A `HaloSurface` reads such a
surface, its open subsets and its diffeomorphisms in the site of surfaces and their inclusions.
-/

open Set Topology Manifold CategoryTheory TopologicalSpace SmoothManifoldCat CodimOneHaloedSanity
open HaloedBordism.PointInterval AdditionalLemmas.HaloedAnnulus
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

/-- A surface `Y` without boundary, as an object of the site of surfaces. -/
structure HaloSurface (Y : SmoothManifoldCat) where
  M : ManifoldWithInclusions.{0} 2
  toDiffeo : Diffeomorph Y.I (𝓡 2) Y.M M ∞
  emb : InteriorEmbedding (Y.ofOpens ⊤)
    ⟨EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2), 𝓡 2, M⟩
  emb_apply : ∀ p, emb.toFun p = toDiffeo p.1
  mem_interior : ∀ y, y ∈ Y.I.interior Y.M

namespace HaloSurface

variable {Y : SmoothManifoldCat} (S : HaloSurface Y)

/-- A diffeomorphism of the surface as a map of the site. -/
def move (D : Diffeomorph Y.I Y.I Y.M Y.M ∞) : S.M ⟶ S.M :=
  let D' : Diffeomorph (𝓡 2) (𝓡 2) S.M S.M ∞ := (S.toDiffeo.symm.trans D).trans S.toDiffeo
  (⟨D', D'.toHomeomorph.isOpenEmbedding, D'.isLocalDiffeomorph⟩ : ManifoldWithInclusions.Hom _ _)

/-- An open subset of the surface as an object of the site. -/
def region (O : Opens Y.M) : ManifoldWithInclusions.{0} 2 :=
  .ofOpens S.M ⟨S.toDiffeo.symm ⁻¹' O, O.2.preimage S.toDiffeo.symm.continuous⟩

/-- The inclusion of an open subset. -/
def regionHom (O : Opens Y.M) : S.region O ⟶ S.M :=
  ManifoldWithInclusions.ofOpensHom S.M _

/-- Composites of diffeomorphisms that agree on an open subset have the same restriction to it. -/
theorem regionHom_comp_eq {O : Opens Y.M} {C₁ C₂ D₁ D₂ : Diffeomorph Y.I Y.I Y.M Y.M ∞}
    (h : ∀ y ∈ O, D₁ (C₁ y) = D₂ (C₂ y)) :
    (S.regionHom O ≫ S.move C₁) ≫ S.move D₁ = (S.regionHom O ≫ S.move C₂) ≫ S.move D₂ := by
  apply ManifoldWithInclusions.Hom.ext
  funext x
  change S.toDiffeo (D₁ (S.toDiffeo.symm (S.toDiffeo (C₁ (S.toDiffeo.symm x.1))))) =
    S.toDiffeo (D₂ (S.toDiffeo.symm (S.toDiffeo (C₂ (S.toDiffeo.symm x.1)))))
  rw [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply, h _ x.2]

/-- A composite of diffeomorphisms that is a third one on an open subset has the same restriction to
it. -/
theorem regionHom_comp_eq_move {O : Opens Y.M} {C D E : Diffeomorph Y.I Y.I Y.M Y.M ∞}
    (h : ∀ y ∈ O, D (C y) = E y) :
    (S.regionHom O ≫ S.move C) ≫ S.move D = S.regionHom O ≫ S.move E := by
  apply ManifoldWithInclusions.Hom.ext
  funext x
  change S.toDiffeo (D (S.toDiffeo.symm (S.toDiffeo (C (S.toDiffeo.symm x.1))))) =
    S.toDiffeo (E (S.toDiffeo.symm x.1))
  rw [Diffeomorph.symm_apply_apply, h _ x.2]

/-- What lies in an open subset of the surface lies in it also as an object of the site. -/
theorem mem_range_regionHom {O : Opens Y.M} {y : Y.M} (h : y ∈ O) :
    S.toDiffeo y ∈ range (ManifoldWithInclusions.Hom.toFun (S.regionHom O)) := by
  refine ⟨⟨S.toDiffeo y, ?_⟩, rfl⟩
  change S.toDiffeo.symm (S.toDiffeo y) ∈ O
  rwa [Diffeomorph.symm_apply_apply]

end HaloSurface

/-- The coordinates of the plane. -/
def planeCoord : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The plane. -/
def plane : HaloSurface (vecCat (ℝ × ℝ)) where
  M := ⟨EuclideanSpace ℝ (Fin 2)⟩
  toDiffeo := planeCoord.toDiffeomorph
  emb := affineGerm ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
    (EuclideanSpace ℝ (Fin 0))).trans planeCoord) 0
  emb_apply p := add_zero (planeCoord (p : ℝ × ℝ))
  mem_interior y := ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) ▸ mem_univ y

/-- The cylinder `S¹ × ℝ`. -/
def ringSurface : HaloSurface cylCat where
  M := puncturedPlane
  toDiffeo := unroll
  emb := ⟨fun p => unroll p.1, Manifold.isSmoothEmbedding_prod_of_contMDiffOn_leftInverse (by simp)
    (g := fun w => (⟨unroll.symm w, mem_univ _⟩ : (⊤ : Opens cylCat.M)))
    isOpen_univ (fun _ => mem_univ _) (unroll.contMDiff.comp contMDiff_subtype_val)
    ((ContMDiff.subtypeVal_comp_iff _ _).1 unroll.symm.contMDiff).contMDiffOn
    fun p => Subtype.ext (unroll.symm_apply_apply _),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩
  emb_apply _ := rfl
  mem_interior y := ModelWithCorners.interior_eq_univ (I := (𝓡 1).prod 𝓘(ℝ, ℝ))
    (M := Circle × ℝ) ▸ mem_univ y

end AdditionalLemmas
