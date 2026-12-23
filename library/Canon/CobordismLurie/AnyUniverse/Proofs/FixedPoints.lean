import Canon.Bordism.Higher.StructureGroup.Proofs.FixedPoints
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Semilinear
import Canon.CobordismLurie.FixedPointsPullback
import Canon.Lemmas.CobordismLurie.AnyUniverse.EquivariantMaps

/-!
# Homotopy fixed points of a structure group in a larger universe

For a classifying reduction `φ : P → X̃` of the frames, the lifted singular simplices of `P` form
a free contractible space with an action of the lifted group.  So pullback along `φ` is an
isomorphism on equivariant maps into any simplicial set of the larger universe, and precomposition
with an equivariant map from the universal space is a weak equivalence.  The passage from theories
to fixed points is therefore a weak equivalence as soon as restriction along the frames is one.

## Main results

* `CobordismLurie.isWeakEquivalence_restrictAlong_precomp_liftSSet`
* `CobordismLurie.isWeakEquivalence_liftedTheoriesToFixedPoints`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismGeneral

namespace CobordismLurie

section Bundle

variable {G H P F X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
  [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
  [TopologicalSpace X] {pr : P → X} {π : F → X}

omit [ContinuousSMul G P] [IsTopologicalGroup H] [ContinuousSMul H F] in
/-- Two ways of writing a singular simplex of `F` as a translate of the image of one of `P` differ
by a singular simplex of `G`. -/
theorem exists_eq_smulApp_of_smulApp_map_eq (χ : G →ₜ* H) (φ : C(P, F))
    (hφ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) (hpr : IsPrincipalBundle G pr)
    (hπ : IsPrincipalBundle H π) (hproj : ∀ p, π (φ p) = pr p) {n : ℕ}
    (k k' : C(ExtSimplex n, H)) (r r' : C(ExtSimplex n, P))
    (e : ∀ s, k s • φ (r s) = k' s • φ (r' s)) :
    ∃ g : C(ExtSimplex n, G), (∀ s, g s • r s = r' s) ∧ ∀ s, k s = k' s * χ (g s) := by
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq hpr r r' fun s => by
    rw [← hproj, ← hproj, ← hπ.map_smul (k s), e, hπ.map_smul]
  refine ⟨g, hg, fun s => ?_⟩
  have e' : k s • φ (r s) = (k' s * χ (g s)) • φ (r s) := by
    rw [e, ← hg, hφ, mul_smul]
  exact (inv_mul_eq_one.1 (hπ.eq_one_of_smul_eq
    (show ((k' s * χ (g s))⁻¹ * k s) • φ (r s) = φ (r s) by
      rw [mul_smul, e', inv_smul_smul]))).symm

/-- The lifted singular simplices of a principal bundle are free at every level. -/
theorem smulApp_liftSSet_injective (hpr : IsPrincipalBundle G pr) (c : SimplexCategoryᵒᵖ)
    (p : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)).obj c) :
    Function.Injective
      fun g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c =>
      smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)) g p :=
  fun _ _ e => ULift.ext _ _
    (CobordismLow.smulApp_extSing_injective hpr c (ULift.down p) (congrArg ULift.down e))

/-- Pullback along a map of principal bundles over a homomorphism, followed by precomposition
with an equivariant map from the universal space, is a weak equivalence in any universe, for
every space of coefficients. -/
theorem isWeakEquivalence_restrictAlong_precomp_liftSSet (χ : G →ₜ* H) (φ : C(P, F))
    (hφ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) (hpr : IsPrincipalBundle G pr)
    (hπ : IsPrincipalBundle H π) (hproj : ∀ p, π (φ p) = pr p) (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x))
    {Y : SSet.{w}} [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) Y]
    [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop H)) Y]
    (hq : IsSemilinear (liftSSet.map.{w} (extSing.map (χ : C(G, H))))
      (liftSSet.map.{w} (extSing.map φ)))
    (hY : IsSemilinear (liftSSet.map.{w} (extSing.map (χ : C(G, H)))) (𝟙 Y))
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    IsWeakEquivalence
      (restrictAlong (liftSSet.map.{w} (extSing.map φ)) hq hY ≫
        homotopyFixedPoints.precomp u) := by
  refine IsWeakEquivalence.comp ?_ (homotopyFixedPoints.isWeakEquivalence_precomp
    (smulApp_liftSSet_injective hpr) (exists_boundary_filler_liftSSet hne hP) u)
  refine @isWeakEquivalence_of_isIso _ _ _ (isIso_restrictAlong_of_translates _ _ _
    (fun c β => ?_) fun c g g' p p' e => ?_)
  · obtain ⟨h, p, hp⟩ :=
      StructureGroup.exists_smulApp_map_eq φ hpr hπ hproj (ULift.down β)
    exact ⟨ULift.up h, ULift.up p, congrArg ULift.up hp⟩
  · obtain ⟨h, hh, hk⟩ :=
      exists_eq_smulApp_of_smulApp_map_eq χ φ hφ hpr hπ hproj
      (ULift.down g) (ULift.down g') (ULift.down p) (ULift.down p')
      (fun s => congrArg (fun f : C(ExtSimplex c.unop.len, _) => f s) (congrArg ULift.down e))
    exact ⟨ULift.up h, congrArg ULift.up (ContinuousMap.ext fun s => (hh s).symm),
      congrArg ULift.up (ContinuousMap.ext hk)⟩

end Bundle

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **From the frames to homotopy fixed points, in any universe**: for a classifying reduction,
the passage from the theories on lifted bordisms to the homotopy fixed points of the structure
group is a weak equivalence if restriction along the frames is one. -/
theorem isWeakEquivalence_liftedTheoriesToFixedPoints
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hev : IsWeakEquivalence (liftedEvalFrames n E C))
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] {pr : P → X}
    {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    letI := liftedCompHom C χ
    IsWeakEquivalence (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _) := by
  let := liftedCompHom C χ
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := hφ
  simp only [liftedTheoriesToFixedPoints, Category.assoc]
  exact hev.comp (isWeakEquivalence_restrictAlong_precomp_liftSSet χ ⟨φ, hcont⟩ heq hpr
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle hproj hne hP _ _ u)

end CobordismLurie
