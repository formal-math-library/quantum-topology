import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.StructureGroup
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for manifolds with a structure group, with the map named

For a classifying pair of a homomorphism to the orthogonal group, the field theories with that
structure are the homotopy fixed points of the group on the framed field theories, by an explicit
map that depends on one choice only up to homotopy.
-/

namespace CobordismLurie

open CategoryTheory Simplicial HigherCat HigherBord

/-- **The cobordism hypothesis for a structure group, with its map.** Let `n ≥ 1`, let `C` be a
symmetric monoidal `(∞, n)`-category with duals, `χ : G → O(n)` a continuous homomorphism and
`pr : P → X` a principal `G`-bundle over a CW complex with weakly contractible total space, with
a map `φ` over `X` to the frames of a rank `n` bundle `E` with inner product that is equivariant
along `χ`. The field theories on bordisms with an `(X, E)`-structure form an `∞`-groupoid;
equivariant maps `u` from the universal space of `Sing G` to the singular complex of `P` exist;
for every such `u` the composite of restriction along the frames, pullback along `φ` and
precomposition with `u` is a weak homotopy equivalence to the homotopy fixed points of `G` on
framed field theories; and any two choices of `u` give homotopic maps.

Catalogue: qt-thm-w-lurie-form-structure-group

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C is a small symmetric monoidal complete n-fold Segal space; C∼ with its O(n)-action is the space of framed theories; a principal bundle's action is continuous; homotopic means joined by one simplicial homotopy. -/
theorem structureGroup_cobordism_hypothesis (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) ∧
      (∀ u, IsWeakEquivalence (fixedPointsComparison (C := C) χ E hφ u)) ∧
      ∀ u u', Nonempty (SSet.Homotopy (fixedPointsComparison (C := C) χ E hφ u)
        (fixedPointsComparison (C := C) χ E hφ u')) :=
  sorry

end CobordismLurie
