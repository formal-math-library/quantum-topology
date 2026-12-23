import Canon.AlgebraicGeometry.Spectral.Picard
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.OppositeEdge
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.HomotopyType
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Mathlib.CategoryTheory.Monoidal.Hopf_

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral

open AlgebraicGeometry.Spectral

/-- Two edges `P → X` and `P → Y` exhibit `P` as the product of `X` and `Y`.
See more: Lurie, Elliptic Cohomology I, Construction 4.6.1.
Catalogue: ht-con-qcoh-and-its-dual-qcoh-as-symmetric-monoidal-functors-on-alg. -/
def IsProduct {A : SSet.{w}} {P X Y : A _⦋0⦌} (p : Edge P X) (q : Edge P Y) : Prop :=
  IsProductCone (BinaryFan.mk (Truncated.HomotopyCategory.homMk p.toTruncated)
    (Truncated.HomotopyCategory.homMk q.toTruncated))

/-- The value `F X` in the homotopy category, for a functor `F : Aᵒᵖ → L`.
See more: Lurie, Elliptic Cohomology I, Construction 4.6.1.
Catalogue: ht-con-qcoh-and-its-dual-qcoh-as-symmetric-monoidal-functors-on-alg. -/
abbrev contraObj {A L : SSet.{w}} (F : A.op ⟶ L) (X : A _⦋0⦌) : hoFunctor.obj L :=
  hoObj (F.app _ (opObjEquiv.symm X))

/-- The morphism `F Y → F X` of the homotopy category along an edge `X → Y`, for a functor
`F : Aᵒᵖ → L`.
See more: Lurie, Elliptic Cohomology I, Construction 4.6.1.
Catalogue: ht-con-qcoh-and-its-dual-qcoh-as-symmetric-monoidal-functors-on-alg. -/
abbrev contraMap {A L : SSet.{w}} (F : A.op ⟶ L) {X Y : A _⦋0⦌} (f : Edge X Y) :
    contraObj F Y ⟶ contraObj F X :=
  Truncated.HomotopyCategory.homMk ((InfinityCat.opEdge f).map F).toTruncated

/-- The functor `(Z, n) ↦ Map(Z, M n)` of a diagram `M : N → D`, as a left fibration over
`Dᵒᵖ × N`.
See more: Lurie, Elliptic Cohomology I, Remark 1.4.5.
Catalogue: ht-con-functor-of-points. -/
def mapsTo {D N : SSet.{w}} (M : N ⟶ D) :
    pullback D.twistedDiagonal (D.op ◁ M) ⟶ D.op ⊗ N :=
  pullback.snd _ _

/-- The point `w` of the functor `(Z, n) ↦ Map(Z, M n)` is the map `x : Z → M⟨1⟩`.
See more: Lurie, Elliptic Cohomology I, Remark 1.4.5.
Catalogue: ht-con-functor-of-points. -/
def IsPoint {D : SSet.{w}} {M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ D} {Z : D _⦋0⦌}
    (x : Edge Z (segalUnderlying M)) (w : (pullback D.twistedDiagonal (D.op ◁ M)) _⦋0⦌) : Prop :=
  (pullback.fst D.twistedDiagonal _).app _ w = x.edge ∧ (mapsTo M).app _ w =
    (opObjEquiv.symm Z, nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))

end ComplementaryLemmas.Spectral

namespace AlgebraicGeometry.Spectral

open ComplementaryLemmas.Spectral

/-- The pushforward `f_* : QCoh(U) → QCoh(X)` along `f : U → X`: a functor right adjoint to
`f^*` on homotopy categories.
See more: Lurie, Elliptic Cohomology I, §4.6, p. 71, unnumbered opening paragraph.
Catalogue: ht-def-convolution-product. -/
structure QCohStacks.Pushforward (Q : QCohStacks.{w}) {U X : Q.dmStacks _⦋0⦌}
    (f : SSet.Edge U X) where
  functor : Q.qcoh U ⟶ Q.qcoh X
  adj : (SSet.hoFunctor.map (Q.pullback f)).toFunctor ⊣ (SSet.hoFunctor.map functor).toFunctor

/-- Convolution along `p, q, m : P → X`: `(F, G) ↦ m_*(p^*F ⊗ q^*G)`, `QCoh(X) × QCoh(X) → QCoh(X)`.
See more: Lurie, Elliptic Cohomology I, §4.6, p. 71, unnumbered opening paragraph.
See more: Lurie, Elliptic Cohomology I, §4, p. 56, unnumbered (introductory paragraph).
Catalogue: ht-def-convolution-product,
ht-con-convolution-product-on-quasi-coherent-sheaves-of-an-abelian. -/
def QCohStacks.convolutionAlong (Q : QCohStacks.{w}) {P X : Q.dmStacks _⦋0⦌}
    (p q m : SSet.Edge P X) (π : Q.Pushforward m) : Q.qcoh X ⊗ Q.qcoh X ⟶ Q.qcoh X :=
  lift (fst _ _ ≫ Q.pullback p) (snd _ _ ≫ Q.pullback q) ≫ Q.tensor P ≫ π.functor

namespace AlgSpaceContext.LinearCategories

/-- The map `⟨0⟩ → ⟨1⟩` of `Fin_*`; `M` of it is the unit section `e : Spét R → X`.
See more: Lurie, Elliptic Cohomology I, Construction 4.7.1.
Catalogue: ht-con-hopf-algebra-structure-on-qcoh-x-for-an-abelian-variety-x. -/
def _root_.FinBasedSet.unitSection : (show FinBasedSet.Skel from (0 : ℕ)) ⟶
    (show FinBasedSet.Skel from (1 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

/-- The map `⟨1⟩ → ⟨0⟩` of `Fin_*`; `M` of it is the structure map `X → Spét R`.
See more: Lurie, Elliptic Cohomology I, Construction 4.7.1.
Catalogue: ht-con-hopf-algebra-structure-on-qcoh-x-for-an-abelian-variety-x. -/
def _root_.FinBasedSet.toZero : (show FinBasedSet.Skel from (1 : ℕ)) ⟶
    (show FinBasedSet.Skel from (0 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

end AlgSpaceContext.LinearCategories

end AlgebraicGeometry.Spectral
