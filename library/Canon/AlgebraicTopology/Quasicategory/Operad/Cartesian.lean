import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Cartesian structures and tensor products of infinity-categories with colimits

Functors from an ∞-operad that send its objects to products, classes of colimits and the functors
that preserve them, and the operations on families of infinity-categories that preserve colimits in
each variable.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {O D : SSet.{u}}

/-- The map `π` is a lax cartesian structure on the ∞-operad `p`: if an object `x` over `⟨n⟩` has
the inert projections `x ⟶ c i`, then `π x` is the product of the `π (c i)` in the homotopy category
of `D`. -/
def IsLaxCartesianStructure (p : O ⟶ finPointedNerve.{u}) (π : O ⟶ D) : Prop :=
  IsInfinityOperad p ∧ Quasicategory D ∧
    ∀ (n : ℕ) (x : O _⦋0⦌) (c : Fin n → O _⦋0⦌) (e : ∀ i, Edge x (c i)),
      p.app _ x = finStarVertex n → (∀ i, p.app _ (e i).edge = finStarEdge (FinPointed.proj n i) ∧
        IsCocartesianEdge p (e i).edge) →
      IsProductCone (Fan.mk (f := fun i => hoObj (π.app _ (c i))) (hoObj (π.app _ x))
        fun i => Truncated.HomotopyCategory.homMk ((e i).map π).toTruncated)

/-- A lax cartesian structure on a symmetric monoidal infinity-category is a weak cartesian
structure if it sends the coCartesian edges over the active maps `⟨n⟩ ⟶ ⟨1⟩` to equivalences. -/
def IsWeakCartesianStructure (p : O ⟶ finPointedNerve.{u}) (π : O ⟶ D) : Prop :=
  IsLaxCartesianStructure p π ∧ IsSymmetricMonoidalInfinityCategory p ∧
    ∀ (n : ℕ) (α : FinPointed.of n ⟶ FinPointed.of 1), FinPointed.IsActive α →
      ∀ e : O _⦋1⦌, p.app _ e = finStarEdge α → IsCocartesianEdge p e →
        IsEquivalenceEdge (π.app _ e)

/-- A weak cartesian structure is a cartesian structure if it is an equivalence of
infinity-categories on the fibre over `⟨1⟩`. -/
def IsCartesianStructure (p : O ⟶ finPointedNerve.{u}) (π : O ⟶ D) : Prop :=
  IsWeakCartesianStructure p π ∧ IsCategoricalEquivalence (underlyingι p ≫ π)

/-- The infinity-category `K` is sifted: it is not empty, and its diagonal is final. -/
def IsSiftedCategory (K : SSet.{u}) : Prop :=
  Quasicategory K ∧ Nonempty (K _⦋0⦌) ∧ IsFinal (lift (𝟙 K) (𝟙 K))

/-- Every diagram of shape `K` in `X` has a colimit cocone. -/
def AdmitsColimitsOfShape (X K : SSet.{u}) : Prop :=
  ∀ q : K ⟶ X, ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c

/-- The map `F` carries the colimit cocones of diagrams of shape `K` to colimit cocones. -/
def PreservesColimitCoconesOfShape {X Y : SSet.{u}} (F : X ⟶ Y) (K : SSet.{u}) : Prop :=
  ∀ (q : K ⟶ X) (c : (coconeSpace q) _⦋0⦌), IsColimitCocone c → MapsToColimit F c

/-- The tensor product of a symmetric monoidal infinity-category with a fixed object `c` on the left
preserves colimits of shape `K`. -/
def TensorDistributesOver (p : O ⟶ finPointedNerve.{u}) (K : SSet.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧ ∀ (T : TensorFunctor p) (c : Color p),
    PreservesColimitCoconesOfShape (lift (const c) (𝟙 (underlyingCategory p)) ≫ T.tensor) K

/-- The quasi-categories with all colimits whose shapes belong to `𝒦`. -/
def QCat.colimitComplete (𝒦 : Set SSet.{u}) : ObjectProperty QCat.{u} :=
  fun X => ∀ K ∈ 𝒦, AdmitsColimitsOfShape X.obj K

/-- The maps that preserve the colimits whose shapes belong to `𝒦`. -/
def QCat.colimitPreserving (𝒦 : Set SSet.{u}) :
    MorphismProperty (QCat.colimitComplete 𝒦).FullSubcategory :=
  fun _ _ f => ∀ K ∈ 𝒦, PreservesColimitCoconesOfShape f.hom.hom K

instance QCat.isMultiplicative_colimitPreserving (𝒦 : Set SSet.{u}) :
    (QCat.colimitPreserving 𝒦).IsMultiplicative where
  id_mem _ _ _ _ c hc := ⟨c, rfl, by
    simp only [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
    rfl, hc⟩
  comp_mem _ _ hf hg K hK q c hc := by
    obtain ⟨c₁, h₁, h₂, h₃⟩ := hf K hK q c hc
    obtain ⟨c₂, h₄, h₅, h₆⟩ := hg K hK _ c₁ h₃
    refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, NatTrans.comp_app]
    rfl

/-- The category of the quasi-categories with all colimits whose shapes belong to `𝒦` and of the
maps that preserve them. -/
abbrev QCat.ColimitCompleteCat (𝒦 : Set SSet.{u}) : Type (u + 1) :=
  WideSubcategory (QCat.colimitPreserving 𝒦)

/-- The map that a vertex of the simplicial set of maps from `C` to `D` stands for. -/
def mapOfVertex {C D : SSet.{u}} (v : ((ihom C).obj D) _⦋0⦌) : C ⟶ D :=
  lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ uncurry (yonedaEquiv.symm v)

/-- The simplices of the simplicial set of maps from `C` to `D` whose vertices preserve the colimits
with shapes in `𝒦`. -/
def colimitPreservingFun (𝒦 : Set SSet.{u}) (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ K ∈ 𝒦, PreservesColimitCoconesOfShape (mapOfVertex v) K

/-- A finite sequence of quasi-categories. -/
structure QCatTuple : Type (u + 1) where
  /-- The length of the sequence. -/
  n : ℕ
  /-- The quasi-categories. -/
  X : Fin n → QCat.{u}

/-- A morphism of sequences of quasi-categories: a map `α` of pointed sets and, for every `j`, a map
from the product of the quasi-categories with an index in the fibre of `α` over `j` to the `j`-th
quasi-category. -/
structure QCatTuple.Hom (A B : QCatTuple.{u}) where
  /-- The map of pointed sets. -/
  α : FinPointed.of A.n ⟶ FinPointed.of B.n
  /-- The maps from the products over the fibres. -/
  η : ∀ j : Fin B.n, (∏ᶜ fun i : {i : Fin A.n // α.hom.toFun (some i) = some j} =>
    (A.X i.1).obj) ⟶ (B.X j).obj

/-- The map from the factor `i₀` to the product whose other components are constant at the vertices
`x i`. -/
def insertAt {ι : Type} [DecidableEq ι] (X : ι → SSet.{u}) (x : ∀ i, X i _⦋0⦌) (i₀ : ι) :
    X i₀ ⟶ ∏ᶜ X :=
  Pi.lift fun i => if h : i = i₀ then eqToHom (by rw [h]) else const (x i)

/-- Every quasi-category of the sequence has all colimits whose shapes belong to `𝒦`. -/
def QCatTuple.IsColimitComplete (𝒦 : Set SSet.{u}) (A : QCatTuple.{u}) : Prop :=
  ∀ i, QCat.colimitComplete 𝒦 (A.X i)

/-- Each of the maps from products preserves the colimits with shapes in `𝒦` in every variable, for
all fixed vertices in the other ones. -/
def QCatTuple.Hom.PreservesColimitsSeparately (𝒦 : Set SSet.{u}) {A B : QCatTuple.{u}}
    (f : A.Hom B) : Prop :=
  ∀ (j : Fin B.n) (i₀ : {i : Fin A.n // f.α.hom.toFun (some i) = some j})
    (x : ∀ i : {i : Fin A.n // f.α.hom.toFun (some i) = some j}, (A.X i.1).obj _⦋0⦌),
    ∀ K ∈ 𝒦, PreservesColimitCoconesOfShape (insertAt _ x i₀ ≫ f.η j) K

/-- An edge of cocones under `h` from a colimit cocone to the cocone `d`. -/
structure ColimitComparison {P X : SSet.{u}} (h : P ⟶ X) (d : (coconeSpace h) _⦋0⦌) where
  /-- The colimit cocone. -/
  colim : (coconeSpace h) _⦋0⦌
  isColimit : IsColimitCocone colim
  /-- The edge of cocones. -/
  edge : (coconeSpace h) _⦋1⦌
  src : (coconeSpace h).δ 1 edge = colim
  tgt : (coconeSpace h).δ 0 edge = d

/-- The edge of `X` from the colimit to the end point of `d`. -/
def ColimitComparison.map {P X : SSet.{u}} {h : P ⟶ X} {d : (coconeSpace h) _⦋0⦌}
    (φ : ColimitComparison h d) : X _⦋1⦌ :=
  (pullback.snd _ _ : coconeSpace h ⟶ X).app _ φ.edge

end SSet
