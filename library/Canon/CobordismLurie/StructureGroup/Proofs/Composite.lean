import Canon.Bordism.Higher.StructureGroup.Proofs.FixedPoints

/-!
# Equivariant maps from the frames and homotopy fixed points

For a classifying reduction `φ : P → F` of the frames along `χ : G → O(n)`, restriction along
`φ` followed by restriction along any equivariant map `u` from the universal space of `Sing G`
to the singular complex of `P` is a weak equivalence; such maps exist, and any two give
homotopic restrictions.

## Main results

* `CobordismLurie.isWeakEquivalence_restrictAlong_precomp`: the weak equivalence.
* `CobordismLurie.nonempty_homotopy_precomp`: independence of `u` up to homotopy.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open CobordismGeneral CobordismGeneral.StructureGroup

namespace CobordismLurie

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {pr : P → X}

/-- Two equivariant maps from the universal space to the singular complex of a weakly
contractible space with an action restrict equivariant maps by homotopic maps. -/
theorem nonempty_homotopy_precomp (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x))
    (Y : SSet.{0}) [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G) Y]
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    Nonempty (SSet.Homotopy (homotopyFixedPoints.precomp (Y := Y) u)
      (homotopyFixedPoints.precomp u')) := by
  obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (extSing.exists_boundary_filler hne hP) u u'
  obtain ⟨H, h₀, h₁⟩ := equivariantHom.exists_homotopy_precomp (Y := Y) e
  exact ⟨{ h := H
           h₀ := h₀
           h₁ := h₁
           rel := by
             ext _ ⟨⟨_, hx⟩, _⟩
             simp at hx }⟩

variable {n : ℕ} (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  (φ : C(P, (Bundle.orthonormalFrameBundle n E).TotalSpace))
  (hφ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) (Y : SSet.{0})
  [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) Y]

include hφ in
/-- Restriction of equivariant maps along a reduction of the frames with weakly contractible
total space, then along an equivariant map from the universal space, is a weak equivalence onto
the homotopy fixed points. -/
theorem isWeakEquivalence_restrictAlong_precomp (hpr : IsPrincipalBundle G pr)
    (hproj : ∀ p, (Bundle.orthonormalFrameBundle n E).proj (φ p) = pr p) (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x))
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := extSing.compHom χ Y
    IsWeakEquivalence (restrictAlong (extSing.map φ) (isSemilinear_extSing_map χ φ hφ)
      (isSemilinear_id_compHom χ Y) ≫ homotopyFixedPoints.precomp u) := by
  let := extSing.compHom χ Y
  have := isIso_restrictAlong χ φ hφ Y hpr
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle hproj
  exact (isWeakEquivalence_of_isIso _).comp (homotopyFixedPoints.isWeakEquivalence_precomp
    (CobordismLow.smulApp_extSing_injective hpr) (extSing.exists_boundary_filler hne hP) u)

end CobordismLurie
