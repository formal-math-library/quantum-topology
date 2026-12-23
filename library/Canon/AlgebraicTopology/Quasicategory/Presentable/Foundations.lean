import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.InfinityFoundations.SmallColimits
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Colimit shapes, compact objects and presentability for quasi-categories

Smallness refers to a universe `w`, which need not be the universe of the simplicial sets.

## Main definitions

* `SSet.IsCardinalFiltered κ K`: the quasi-category `K` is `κ`-filtered.
* `SSet.IsCardinalCompact κ x`: mapping out of the object `x` commutes with `κ`-filtered
  colimits.
* `SSet.IsPresentable X`: the quasi-category `X` is cocomplete and accessible.
* `SSet.PreservesSmallColimits F`: `F` carries colimit cocones of small diagrams to colimit
  cocones.
* `SSet.IsFinal F`: each fibre product of the source of `F` with an under-category of its
  target is contractible.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- A quasi-category `K` is `κ`-filtered if every diagram in it with fewer than `κ` nondegenerate
simplices has a cocone. For a regular `κ` this says that every map `A ⟶ K` from such a simplicial
set extends to the cone `A^▷` (`SSet.isCardinalFiltered_iff_exists_extension`). -/
def IsCardinalFiltered.{w, u} (κ : Cardinal.{w}) (K : SSet.{u}) : Prop :=
  K.Quasicategory ∧ ∀ (A : SSet.{u}) (p : A ⟶ K),
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, A.nonDegenerate n)) < Cardinal.lift.{u} κ →
      Nonempty ((coconeSpace p) _⦋0⦌)

/-- The legs of a cocone, read as one homotopy `Δ[1] ⊗ K ⟶ X` from the diagram to the constant
diagram at the apex. -/
noncomputable def coconeHomotopy.{u} {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    Δ[1] ⊗ K ⟶ X :=
  (Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
    uncurry (yonedaEquiv.symm (coconeLegs c)) : K ⟶ (ihom Δ[1]).obj X)) ≫ (ihom.ev Δ[1]).app X

/-- An object `x` is `κ`-compact if, for every colimit cocone on a small `κ`-filtered diagram
`p`, the arrows from `x` to the values of `p` make up a left fibration over the shape whose
total space maps by a weak equivalence to that of the arrows from `x` to the whole cocone.
Equivalently, for a regular `κ`, the functor that `x` corepresents preserves `κ`-filtered colimits
(`InfinityCat.isCardinalCompact_iff_isCardinalContinuous`). -/
def IsCardinalCompact.{w, u} (κ : Cardinal.{w}) {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    IsCardinalFiltered.{w} κ K → IsColimitCocone c →
      IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x)
        (coconeHomotopy c)) (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))

/-- A quasi-category is presentable if every small diagram in it has a colimit, its mapping
spaces are essentially small, and a small set of objects, all `κ`-compact for one regular `κ`,
generates it under small colimits. These are the accessible quasi-categories with all small
colimits: `InfinityFoundations.presentableCategories_and_localisation_proved`.

See more: standard textbooks
Convention: accessibility is taken in the equivalent form of Lurie, HTT 5.5.1.1: local smallness and a small set of compact generators. -/
def IsPresentable.{w, u} (X : SSet.{u}) : Prop :=
  X.Quasicategory ∧
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X),
      ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ∧
    (∀ a b : X _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace X a b),
      IsWeakEquivalence f) ∧
    ∃ (κ : Cardinal.{w}) (S : Set (X _⦋0⦌)), κ.IsRegular ∧ Small.{w} S ∧
      (∀ s ∈ S, IsCardinalCompact.{w} κ s) ∧
      ∀ x : X _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
        (c : (coconeSpace p) _⦋0⦌),
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ IsColimitCocone c ∧ coconeApex c = x

/-- A map `F` preserves small colimits if it carries every colimit cocone on a small diagram to a
colimit cocone. Between presentable ∞-categories these are the maps that have a right adjoint:
`FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction`. -/
def PreservesSmallColimits.{w, u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    IsColimitCocone c → MapsToColimit F c

def PrL.morphisms.{w, u} :
    MorphismProperty (ObjectProperty.FullSubcategory fun X : SSet.{u} => IsPresentable.{w} X) :=
  fun _ _ f => PreservesSmallColimits.{w} f.hom


section Plumbing

instance PrL.instIsMultiplicative.{w, u} : PrL.morphisms.{w, u}.IsMultiplicative where
  id_mem X := by
    intro K hK p c hc
    have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
      rintro G rfl
      rw [MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ (by simp only [ObjectProperty.FullSubcategory.id_hom])
  comp_mem f g hf hg := by
    intro K hK p c hc
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K hK p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hg K hK _ c₁ h₁
    rw [ObjectProperty.FullSubcategory.comp_hom]
    rw [MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

end Plumbing

abbrev PrL.{w, u} : Type (u + 1) := WideSubcategory PrL.morphisms.{w, u}

/-- The source and the target of an arrow, as a map from the arrows of `C` to `C ⊗ C`. -/
noncomputable def yonedaBifibration.{u} (C : SSet.{u}) : (ihom Δ[1]).obj C ⟶ C ⊗ C :=
  lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)

/-- A map `F : D ⟶ C` is final (the source's cofinal) if for every object `c` of `C` the
simplicial set of pairs of an object `d` of `D` and an arrow from `c` to `F d`, the fibre
product of `D` with the under-category of `c`, is weakly contractible.

See more: gaitsgory-rozenblyum-vol1 p.65
See more: gaitsgory-rozenblyum-vol1 p.64
Convention: `C` and `D` are any simplicial sets, the source's ∞-categories being the quasi-categories among them; for others the same fibre product is the default. -/
def IsFinal.{u} {D C : SSet.{u}} (F : D ⟶ C) : Prop :=
  ∀ c : C _⦋0⦌, IsContractible (pullback
    (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C))
    (lift (const c) F))

end SSet

namespace CategoryTheory.SimplicialObject

open MonoidalClosed.FunctorCategory in
noncomputable def funct.{u} (S T : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  (ihom S).obj T

end CategoryTheory.SimplicialObject
