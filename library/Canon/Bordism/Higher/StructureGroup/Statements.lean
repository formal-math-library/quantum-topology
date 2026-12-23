/-
The cobordism hypothesis for bordisms with a tangential structure: statements.
-/
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.FixedPointsPullback
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularCompHom
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for bordisms with a tangential structure

Let `C` be a symmetric monoidal `(∞, n)`-category with duals. The orthogonal group acts on the
framed bordisms by changing the framings, hence on the space of framed field theories with
values in `C`; evaluation at the point identifies this space with the underlying `∞`-groupoid of
`C`, which thereby carries an action of the orthogonal group. For a space `X` with a vector
bundle `ζ` of rank `n` with inner product, the field theories on bordisms with an
`(X, ζ)`-structure are the equivariant maps from the orthonormal frames of `ζ` to that space;
for a structure group `χ : G → O(n)` they are the homotopy fixed points of `G`.
-/

open CategoryTheory Simplicial

namespace HigherBord

open HigherCat

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds** (Lurie, Theorem 2.4.18). Let `C` be a
symmetric monoidal `(∞, n)`-category with duals, let `X` be a CW complex and let `ζ` be a real
vector bundle of rank `n` on `X` with an inner product, with bundle of orthonormal frames `X̃`,
on which the orthogonal group acts. Then the `(∞, n)`-category of symmetric monoidal functors
from the bordisms with an `(X, ζ)`-structure to `C` is an `∞`-groupoid; evaluation at the point
is an equivalence from the space of framed field theories with values in `C`, on which the
orthogonal group acts through the framings, to the underlying `∞`-groupoid of `C`; and restriction
to the points with a frame of `ζ` is an equivalence from the `∞`-groupoid of field theories on
bordisms with an `(X, ζ)`-structure to the space of maps from `X̃` to the space of framed field
theories that are equivariant for the orthogonal group. The source defines the action of the
orthogonal group on the underlying `∞`-groupoid of `C` by transport along the equivalence of the
second clause (Corollary 2.4.10).

Catalogue: qt-thm-cobordism-hypothesis-for-x-manifolds

First proved or stated (we believe): Lurie (2009), On the classification of topological field theories (detailed sketch); Grady, Pavlov (2021), The geometric cobordism hypothesis.
See more: lurie-classification-tft-cobordism-hypothesis p.46

Convention: C is a symmetric monoidal complete n-fold Segal space; the ∞-groupoid of C with its O(n)-action is the space of framed field theories (Corollary 2.4.10), clause two being their equivalence; spaces enter by singular complexes, equivalences are weak equivalences. -/
theorem exists_isWeakEquivalence_symmMonoidalFun_equivariantHom (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) := sorry

/-- **The cobordism hypothesis** for bordisms with a structure group (Lurie, Theorems 2.4.6 and
2.4.26; Freed, Theorem 6.11). Let `C` be a symmetric monoidal `(∞, n)`-category with duals and
let `χ : G → O(n)` be a continuous homomorphism of topological groups. Evaluation at the point
with its standard framing is an equivalence from the `∞`-groupoid of framed field theories with
values in `C` to the underlying `∞`-groupoid of `C`, on which the orthogonal group therefore
acts, as it acts on the framed field theories through the framings. The homomorphism `χ` has a
classifying pair: a CW complex `X` with a vector bundle `ζ` of rank `n` with inner product that
is a classifying space of `G` with the bundle determined by `χ`. For every such pair, the
bordisms with an `(X, ζ)`-structure being the bordisms with a `G`-structure, the
`(∞, n)`-category of field theories on them with values in `C` is an `∞`-groupoid, and the map
`Z ↦ Z (pt₊)` is an equivalence from it to the homotopy fixed points of `G`, acting through `χ`, on
the space of framed field theories: the total space `P` of the pair is a universal space of `G`
whose points are sent to frames of `ζ`, and `Z` goes to the equivariant map that takes a point of
`P` to the values of `Z` on framed bordisms with that frame. An equivariant map `u` to `P` from the
simplicial universal space of `G` brings this into the homotopy fixed points; one exists, and every
one gives an equivalence.

Catalogue: qt-thm-cobordism-hypothesis-8

First proved or stated (we believe): Lurie (2009), On the classification of topological field theories [statement and proof sketch].
See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: freed-cobordism-hypothesis p.28

Convention: C is a symmetric monoidal complete n-fold Segal space; a G-structure is an (X, ζ)-structure for a classifying pair of χ (Notation 2.4.21), which exists, any pair being allowed; the ∞-groupoid of C with its O(n)-action is the space of framed field theories. -/
theorem exists_isWeakEquivalence_symmMonoidalFun_homotopyFixedPoints (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      (∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P)
          (_ : ContinuousSMul G P) (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
          (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
          (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
          Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) ∧
      ∀ {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
        (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
        (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
        (h : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ),
        letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
        IsEssentiallyConstant
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
            (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) ∧
          ∀ u, IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := C) χ E h ≫
            CobordismLurie.pullbackToUniversalSpace u _) := sorry

end HigherBord
