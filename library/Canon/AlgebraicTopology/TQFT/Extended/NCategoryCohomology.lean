import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology
import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence
import Canon.Lemmas.ComplementaryLemmas.FibrationsOver
import Canon.Topology.Category.DeltaGenerated.ModelCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

universe u

open CategoryTheory Opposite Simplicial

namespace DeltaGenerated

def IsEilenbergMacLaneFibration (m : ℕ) {K C : DeltaGenerated.{u}} (q : K ⟶ C) : Prop :=
  serreFibrations q ∧
    (∀ (x : C) (i : ℕ), 0 < i → i ≠ m → ∀ y : {y : K // q.hom.hom y = x},
      Subsingleton (HomotopyGroup.Pi i _ y)) ∧
    (1 ≤ m → ∀ x : C, PathConnectedSpace {y : K // q.hom.hom y = x}) ∧
    (m = 1 → ∀ (x : C) (y : {y : K // q.hom.hom y = x}) (a b : HomotopyGroup.Pi 1 _ y),
      a * b = b * a)

end DeltaGenerated

namespace CategoryTheory.NFoldSimplicialObject

/-- The projection `q : K → C` of an Eilenberg–MacLane (∞,n)-category of degree `m ≥ n`, by
induction on `n`. For `n = 0` it is a fibration of spaces whose fibres have at most one homotopy
group, in degree `m`. For `n > 0` it is one on the spaces of objects, so that `K` has the objects of
`C`, and on the mapping (∞,n-1)-categories it is the projection of an Eilenberg–MacLane
(∞,n-1)-category of degree `m - 1`. The groups over different morphisms of `C` need not be
isomorphic. -/
def IsEilenbergMacLane {n : ℕ} (m : ℕ) {K C : NFoldSimplicialObject n DeltaGenerated.{u}}
    (q : K ⟶ C) : Prop :=
  match n, K, C, q with
  | 0, _, _, q => DeltaGenerated.IsEilenbergMacLaneFibration m (q.app fun i => i.elim0)
  | _ + 1, _, _, q => DeltaGenerated.IsEilenbergMacLaneFibration m (q.app fun _ => op ⦋0⦌) ∧
      ∀ x y, IsEilenbergMacLane (m - 1) (homObjectMap q x y)

end CategoryTheory.NFoldSimplicialObject

namespace CategoryTheory.InftyNCategory

open NFoldSimplicialObject DeltaGenerated ComplementaryLemmas
open scoped DeltaGenerated.modelCategoryQuillen

variable {n : ℕ}

def IsTruncation (m : ℕ) {C D : InftyNCategory.{u} n} (f : C.obj ⟶ D.obj) : Prop :=
  IsTruncated m D.obj ∧ ∀ E : InftyNCategory.{u} n, IsTruncated m E.obj →
    Function.Bijective fun g : (levelwiseWeakEquivalences n).Q.obj D.obj ⟶
        (levelwiseWeakEquivalences n).Q.obj E.obj =>
      (levelwiseWeakEquivalences n).Q.map f ≫ g

attribute [local instance] Over.cartesianMonoidalCategory

/-- The symmetry of the fibre products over `C`. -/
noncomputable local instance (C : NFoldSimplicialObject n DeltaGenerated.{u}) :
    BraidedCategory (FibrationsOver C) :=
  .ofCartesianMonoidalCategory

/-- An Eilenberg–MacLane (∞,n)-category `K(A, m)` over an (∞,n)-category `C`, for a local system `A`
of abelian groups on `C` and `m ≥ n`. The local system is not a datum of its own: the addition
`A × A → A` makes `K(A, m)` a commutative group over `C`, and `A` consists of the homotopy groups in
degree `m - n` of the fibres of its spaces of `n`-morphisms. The group laws are asked to hold
strictly, not only up to homotopy. -/
structure EilenbergMacLane (C : InftyNCategory.{u} n) (m : ℕ) where
  /-- `K(A, m)` with its projection to `C` and its addition. -/
  group : CommGrp (FibrationsOver C.obj)
  /-- `K(A, m)` is an (∞,n)-category. -/
  isCompleteSegalSpace : IsCompleteSegalSpace group.X.obj.left
  le_degree : n ≤ m
  /-- The projection is that of an Eilenberg–MacLane (∞,n)-category. -/
  isEilenbergMacLane : IsEilenbergMacLane m group.X.obj.hom

noncomputable section

namespace EilenbergMacLane

open MonoidalCategory MonObj

variable {C : InftyNCategory.{u} n} {m : ℕ} (E : C.EilenbergMacLane m)

/-- The (∞,n)-category `K(A, m)`. -/
def total : InftyNCategory.{u} n :=
  ⟨E.group.X.obj.left, E.isCompleteSegalSpace⟩

/-- The projection `q : K(A, m) → C`. -/
def proj : E.total.obj ⟶ C.obj :=
  E.group.X.obj.hom

/-- The zero section `C → K(A, m)`. -/
def zero : C.obj ⟶ E.total.obj :=
  η[E.group.X].hom.left

theorem zero_proj : E.zero ≫ E.proj = 𝟙 C.obj :=
  Over.w η[E.group.X].hom

theorem fibration (k) : serreFibrations (E.proj.app k) :=
  E.group.X.property k

def zeroSection : SectionSpace E.proj :=
  ⟨E.zero, E.zero_proj⟩

/-- The cohomology `H^m(C; A)`: the sections of `q : K(A, m) → C` up to isomorphism, that is, the
maps from `C` to `K(A, m)` in the homotopy category of fibrations over `C`. -/
def Cohomology : Type _ :=
  (FibrationsOver.weakEquivalences C.obj).Q.obj (𝟙_ _) ⟶
    (FibrationsOver.weakEquivalences C.obj).Q.obj E.group.X

open scoped Obj in
/-- The addition of `H^m(C; A)`, from that of `K(A, m)`; fibre products over `C` are products in the
homotopy category. -/
instance : AddCommGroup E.Cohomology :=
  letI : CartesianMonoidalCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofHasFiniteProducts
  letI : BraidedCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofCartesianMonoidalCategory
  letI : (FibrationsOver.weakEquivalences C.obj).Q.Braided := .ofChosenFiniteProducts _
  inferInstanceAs (AddCommGroup (Additive ((FibrationsOver.weakEquivalences C.obj).Q.obj (𝟙_ _) ⟶
    (FibrationsOver.weakEquivalences C.obj).Q.obj E.group.X)))

end EilenbergMacLane

end

end CategoryTheory.InftyNCategory

namespace CategoryTheory.PointedDeloopingSequence

open NFoldSimplicialObject

variable {n : ℕ} (S : PointedDeloopingSequence.{u} n)

def stageMap (i : Fin (n + 1)) (X : (homObject (S.deloop 0) S.base S.base).obj fun _ => op ⦋0⦌) :
    (homObject (S.deloop i) (S.baseAt i) (S.baseAt i)).obj fun _ => op ⦋0⦌ :=
  Fin.induction
    (motive := fun i => (homObject (S.deloop i) (S.baseAt i) (S.baseAt i)).obj fun _ => op ⦋0⦌)
    X (fun i Y => ((homObjectMap (S.map i) _ _).app _).hom.hom Y) i

def unitMapping (i : Fin (n + 1))
    (X : (homObject (S.deloop 0) S.base S.base).obj fun _ => op ⦋0⦌) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  homObject (homObject (S.deloop i) (S.baseAt i) (S.baseAt i)) (idLoop _ _) (S.stageMap i X)

end CategoryTheory.PointedDeloopingSequence
