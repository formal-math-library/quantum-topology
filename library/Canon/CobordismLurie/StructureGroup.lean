import Canon.Bordism.Higher.FixedPointTheory
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.FreeEquivariantLift

/-!
# The comparison map for field theories with a structure group

Let a topological group `G` act on framed field theories through a continuous homomorphism
`χ : G → O(n)`, and let a principal `G`-bundle `P → X` with weakly contractible total space map
to the orthonormal frames of a rank `n` bundle over `X`, equivariantly along `χ`. This file names
the map from field theories on manifolds over `X` with that bundle to the homotopy fixed points
of `G`, formed with the simplicial universal space of the singular complex of `G`.

## Main definitions

* `CobordismLurie.fixedPointsComparison χ E hφ`: the composite map, through the comparison of
  the universal space with the singular complex of `P`, an equivariant map unique up to homotopy;
  `CobordismLurie.fixedPointsComparison χ E hφ u` is the same through a given one `u`.

## Main results

* `CobordismLurie.exists_equivariantMap_unique_up_to_homotopy`: the equivariant map exists and is
  unique up to homotopy.
-/

namespace CobordismLurie

open CategoryTheory Simplicial HigherCat HigherBord

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {X : Type} [TopologicalSpace X]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] {pr : P → X}
  {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- The two models of a weakly contractible space with a free action are compared by an equivariant
map, unique up to homotopy: for a classifying pair there is an equivariant map from the universal
space of the singular complex of `G` to that of `P`, joined by an edge to every other one. -/
theorem exists_equivariantMap_unique_up_to_homotopy
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    ∃ u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌, ∀ u', Nonempty (SSet.Edge u u') := by
  have hfill := extSing.exists_boundary_filler (X := P) hφ.2.1.1 hφ.2.1.2
  obtain ⟨u⟩ := nonempty_equivariantHom_of_free
    (G := ContinuousMap.yonedaPresheaf extSimplexTop G)
    (fun _ p => smulApp_universalSpace_injective _ p) hfill
  exact ⟨u, fun u' => nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    hfill u u'⟩

/-- The map `Z ↦ Z (pt₊)` from the space of field theories on bordisms with an `(X, E)`-structure
to the homotopy fixed points `Map_G(EG, F)` of `G` on the space `F` of framed field theories, `EG`
being the universal space of the singular complex of `G`. A theory is restricted to the framed
bordisms along each orthonormal frame of `E` and this family is pulled back along `φ` to the
singular complex of `P` (`HigherBord.PBordStrGamma.toHomotopyFixedPoints`); the two models `P`
and `EG` of the universal space are then compared by an equivariant map `u`. Such a map exists
and is unique up to homotopy (`exists_equivariantMap_unique_up_to_homotopy`), and one is chosen
unless another is given. So at the point the image of `Z` takes at a vertex `e` the value of `Z`
at the point with the frame `φ (u e)`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: freed-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: the map F ↦ F(pt₊) of Remark 2.4.19 and (6.12) alone, so C is any Γ-object; EG, given up to G-equivalence (2.4.21), is P for G-structures, the simplicial model for (C∼)^hG, compared by u, by default a chosen one, all homotopic; C∼ is the space of framed theories (6.9); uncompleted. -/
noncomputable def fixedPointsComparison
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌ :=
      (exists_equivariantMap_unique_up_to_homotopy χ E hφ).choose) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) C).core :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u

end CobordismLurie
