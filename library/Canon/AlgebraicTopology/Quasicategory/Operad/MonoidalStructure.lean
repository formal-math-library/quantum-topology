import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra

/-!
# Monoidal structures over an ∞-operad

An `O`-monoidal ∞-category is a cocartesian fibration over the ∞-operad `O`.  Its tensor products
and unit objects, monoidal functors, algebras and monoids are defined here.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C D E O O' : SSet.{u}}

/-- `p` is an `O`-monoidal ∞-category: a cocartesian fibration over the ∞-operad `O` whose total
space is an ∞-operad, and which carries inert edges to inert edges. -/
structure IsOMonoidal (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) : Prop where
  operad : IsInfinityOperad pO
  cocartesian : IsCocartesianFibration p
  totalOperad : IsInfinityOperad (p ≫ pO)
  inert : ∀ e, IsInertOver (p ≫ pO) e → IsInertOver pO (p.app _ e)

/-- The functor `F` between two fibres of `p` is given by cocartesian transport along the edge `g`.
-/
def IsFibreTransport (p : C ⟶ O) (g : O _⦋1⦌) {x y : O _⦋0⦌} (F : fiber p x ⟶ fiber p y) :
    Prop :=
  ∃ H : fiber p x ⊗ Δ[1] ⟶ C,
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = pullback.fst _ _ ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = F ≫ pullback.fst _ _ ∧
    H ≫ p = snd _ _ ≫ yonedaEquiv.symm g ∧
    ∀ c, IsCocartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ H))

/-- The functor `F` is a tensor product for the multimorphism `f` of `O`: it is given by cocartesian
transport along `f`. -/
def IsOperadTensorFunctor (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (f : O _⦋1⦌)
    {x y : O _⦋0⦌} (F : fiber p x ⟶ fiber p y) : Prop :=
  IsMultimorphism pO f ∧ IsFibreTransport p f F

/-- `u` is a unit object: the end of a cocartesian edge over the map `⟨0⟩ → ⟨1⟩`. -/
def IsMonoidalUnitObject (p : C ⟶ finPointedNerve.{u}) (u : C _⦋0⦌) : Prop :=
  ∃ e : C _⦋1⦌, IsCocartesianEdge p e ∧ p.app _ e = finStarEdge (FinPointed.fold 0) ∧ C.δ 0 e = u

/-- The map `F` over `O` is an `O`-monoidal functor: it carries inert edges to inert edges and
cocartesian edges to cocartesian edges. -/
def IsOMonoidalFunctor (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (q : D ⟶ O) (F : C ⟶ D) :
    Prop :=
  F ≫ q = p ∧ (∀ e, IsInertOver (p ≫ pO) e → IsInertOver (q ≫ pO) (F.app _ e)) ∧
    ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (F.app _ e)

/-- The ∞-category of the `O`-monoidal functors. -/
def oMonoidalFunctors (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (q : D ⟶ O) :
    (relativeFunctorSpace p q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsOMonoidalFunctor pO p q (relativeFunctorSpace.toHom v)

/-- The ∞-category of the `O'`-algebras in `p`: the maps from `O'` to `C` over `O` that carry inert
edges to inert edges. -/
def operadAlgebrasOver (pO : O ⟶ finPointedNerve.{u}) (α : O' ⟶ O) (p : C ⟶ O) :
    (relativeFunctorSpace α p).Subcomplex :=
  edgePreservingFunctors α p (IsInertOver (α ≫ pO)) (IsInertOver (p ≫ pO))

/-- The ∞-category of the commutative algebras in `p`. -/
def operadCommAlgebras (p : C ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace (𝟙 finPointedNerve.{u}) p).Subcomplex :=
  operadAlgebrasOver (𝟙 _) (𝟙 _) p

/-- The edges `e i` from `x`, as a cone in the homotopy category. -/
def edgeFan {X : SSet.{u}} {n : ℕ} (x : X _⦋0⦌) (e : Fin n → X _⦋1⦌) (h : ∀ i, X.δ 1 (e i) = x) :
    Fan fun i => (Truncated.HomotopyCategory.mk (X.δ 0 (e i)) : hoFunctor.obj X) :=
  Fan.mk (Truncated.HomotopyCategory.mk x) fun i =>
    Truncated.HomotopyCategory.homMk (Edge.mk (e i) (h i) rfl).toTruncated

/-- `M` is an `O`-monoid: for each object `x` over `⟨n⟩` the inert edges to its `n` components make
`M x` the product of their values. -/
def IsOperadMonoid (pO : O ⟶ finPointedNerve.{u}) (M : O ⟶ C) : Prop :=
  ∀ (n : ℕ) (x : O _⦋0⦌) (a : Fin n → O _⦋1⦌) (h : ∀ i, O.δ 1 (a i) = x),
    pO.app _ x = finStarVertex n →
    (∀ i, pO.app _ (a i) = finStarEdge (FinPointed.proj n i) ∧ IsCocartesianEdge pO (a i)) →
    IsProductCone (edgeFan (M.app _ x) (fun i => M.app _ (a i))
      fun i => (δ_naturality_apply M 1 (a i)).symm.trans (congrArg _ (h i)))

/-- The ∞-category of the `O`-monoids in `C`. -/
def operadMonoids (pO : O ⟶ finPointedNerve.{u}) (C : SSet.{u}) : ((ihom O).obj C).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsOperadMonoid pO (homOfVertex v)

/-- `M` is an `E`-monoid for the map `f` from `E` to the ∞-operad `O`.  Let edges of `E` start at
`x` over `⟨n⟩` and lie over the `n` inert maps to `⟨1⟩`, and let them be locally cocartesian once
`f` is replaced by an isofibration; then `M x` is the product of the values at their ends. -/
def IsApproximationMonoid (pO : O ⟶ finPointedNerve.{u}) (f : E ⟶ O) (M : E ⟶ C) : Prop :=
  ∀ (E' : SSet.{u}) (f' : E ⟶ E') (f'' : E' ⟶ O), f' ≫ f'' = f →
    IsWeakCategoricalEquivalence f' → IsIsofibration f'' →
    ∀ (n : ℕ) (x : E _⦋0⦌) (a : Fin n → E _⦋1⦌) (h : ∀ i, E.δ 1 (a i) = x),
    pO.app _ (f.app _ x) = finStarVertex n →
    (∀ i, pO.app _ (f.app _ (a i)) = finStarEdge (FinPointed.proj n i) ∧
      IsLocallyCocartesianEdge (f'' ≫ pO) (f'.app _ (a i))) →
    IsProductCone (edgeFan (M.app _ x) (fun i => M.app _ (a i))
      fun i => (δ_naturality_apply M 1 (a i)).symm.trans (congrArg _ (h i)))

/-- The ∞-category of the `E`-monoids in `C`. -/
def approximationMonoids (pO : O ⟶ finPointedNerve.{u}) (f : E ⟶ O) (C : SSet.{u}) :
    ((ihom E).obj C).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsApproximationMonoid pO f (homOfVertex v)

end SSet
