/-
The loops of the theory of a fixed point along paths of frames.
-/
import Canon.Bordism.Higher.FixedPointTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FixedPointLoops
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FixedPointMap

/-!
# Loops of the theory of a fixed point

Let a field theory on bordisms with a structure group be a theory of a homotopy fixed point.  Its
restriction along a path of frames from one point of the total space to its translate by an
element acting trivially is a loop of framed theories, and up to one conjugation it is the loop
of the fixed point.  So a cylinder coloured by a loop acts as the fixed point does.

## Main results

* `FusionFieldTheory.exists_iso_loops_of_isTheoryOfFixedPoint`: **the loops of the theory.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
open HigherCat.homotopyFixedPoints (universalSpace familyValue loopValue)

noncomputable section

namespace FusionFieldTheory

variable {m : ℕ} {X' : NUpleSimplicialSpace.{0} (m + 1)} {n : ℕ} {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- An element of the kernel acts trivially on the framed theories. -/
theorem smulApp_eq_self_of_map_eq_one {g : G} (hg : χ g = 1) (c : SimplexCategoryᵒᵖ)
    (y : (symmMonoidalFun (PBordFrGamma n n) A).core.obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G) _
      ((ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0}).map (c.unop.const ⦋0⦌ 0).op
        (ContinuousMap.const (ExtSimplex 0) g)) y = y :=
  (congrArg (fun a => smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) (symmMonoidalFun (PBordFrGamma n n) A).core a y)
    (ContinuousMap.ext fun _ => hg)).trans (oneApp_smulApp _ _ y)

/-- The values of the fixed point of a theory, compared along `u`, are the restrictions of the
theory along the frames of the values of `u`. -/
theorem familyValue_precomp_toHomotopyFixedPoints
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    familyValue (SSet.const ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) :
          Δ[0] ⟶ homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
            (symmMonoidalFun (PBordFrGamma n n) A).core) =
      familyValue (SSet.const u : Δ[0] ⟶ homotopyFixedPoints
          (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (ContinuousMap.yonedaPresheaf extSimplexTop Q)) ≫
        extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFrames Z := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  ext c k
  rfl

/-- **The loops of the theory of a fixed point.** One isomorphism carries the loop of framed
theories along any path of the total space from a point to its translate by an element acting
trivially to the loop of the fixed point at that element. -/
theorem exists_iso_loops_of_isTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h)
    (F : (symmMonoidalFun (PBordFrGamma n n) A).core ⟶ X'.obj (op (zeroIndex (m + 1))))
    (v : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    let R : ContinuousMap.yonedaPresheaf extSimplexTop Q ⟶ _ :=
      extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFrames Z
    ∃ (w : (ContinuousMap.yonedaPresheaf extSimplexTop Q : SSet.{0}) _⦋0⦌)
      (ψ : hoCat.mk ((R ≫ F).app (op ⦋0⦌) w) ≅ hoCat.mk (fixedPointValue F v h)),
      ∀ (g : G) (hg : χ g = 1)
        (p : Δ[1] ⟶ universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0}))
        (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
        (hp₁ : intervalVertex 1 ≫ p = SSet.const
          (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})
            (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))
            (ContinuousMap.const (ExtSimplex 0) g) v))
        (π : Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Q)
        (_ : intervalVertex 0 ≫ π = SSet.const w)
        (_ : intervalVertex 1 ≫ π = SSet.const
          (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})
            (ContinuousMap.yonedaPresheaf extSimplexTop Q)
            (ContinuousMap.const (ExtSimplex 0) g) w))
        (hl₀ : intervalVertex 0 ≫ π ≫ R ≫ F = SSet.const ((R ≫ F).app (op ⦋0⦌) w))
        (hl₁ : intervalVertex 1 ≫ π ≫ R ≫ F = SSet.const ((R ≫ F).app (op ⦋0⦌) w)),
        pathHom (π ≫ R ≫ F) hl₀ hl₁ ≫ ψ.hom =
          ψ.hom ≫ pathHom (loopValue h p ≫ F)
            (intervalVertex_comp_loopValue F v h p 0 (g := ContinuousMap.const (ExtSimplex 0) g)
              (smulApp_eq_self_of_map_eq_one χ hg) hp₀ hp₁)
            (intervalVertex_comp_loopValue F v h p 1 (g := ContinuousMap.const (ExtSimplex 0) g)
              (smulApp_eq_self_of_map_eq_one χ hg) hp₀ hp₁) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  intro R
  obtain ⟨u, e⟩ := hZ
  obtain ⟨ψ, hψ⟩ := exists_iso_loops_of_comp F v
    (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2 2) R u
    (familyValue_precomp_toHomotopyFixedPoints χ hφ Z u) e
  exact ⟨_, ψ, fun g hg p hp₀ hp₁ π hπ₀ hπ₁ hl₀ hl₁ =>
    hψ (ContinuousMap.const (ExtSimplex 0) g) (smulApp_eq_self_of_map_eq_one χ hg) p hp₀ hp₁
      π hπ₀ hπ₁ hl₀ hl₁⟩

end FusionFieldTheory
