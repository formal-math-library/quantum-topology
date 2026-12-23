import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# Values of the homotopy fixed point of a field theory

* `HigherBord.PBordStrGamma.evalPoint_toHomotopyFixedPoints`: the cobordism hypothesis for manifolds
  with a structure group sends a field theory to its values at the points with this structure.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherBord

/-- **The map `F ↦ F(pt₊)`.** A field theory `Z` on manifolds with the structure group `G` is sent
to the homotopy fixed point of `G` whose framed field theory at `q ∈ EG` has at the point the value
of `Z` at the point with the `G`-structure `q`. -/
theorem PBordStrGamma.evalPoint_toHomotopyFixedPoints {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {X : Type}
    [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {Q : Type} [TopologicalSpace Q]
    [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
    {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    (PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
        (((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
          (ContinuousMap.const _ q)) =
      (PBordStrGamma.evalPoint (φ q).proj (φ q).snd A).app (op ⦋0⦌) Z := by
  refine .trans (congrArg _ ?_) (PBordStrGamma.evalObj_restrictFrames Z (φ q))
  have h : (𝟙 (op ⦋0⦌) : op ⦋0⦌ ⟶ op ⦋0⦌) = (⦋0⦌.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact congrArg (fun f => (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
    ((symmMonoidalFun _ A).core.map f Z, ContinuousMap.const _ (φ q))) h

end HigherBord
