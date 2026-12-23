import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleOperations
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.StageDiagram
import Canon.Lemmas.InfinityCat.SectionKan.Steps
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The stage diagram of a linear map of algebras that keeps the unit

A linear map `g` of commutative algebras with `g 1 = 1` commutes with the products along
semi-inert maps, so it joins the diagram of its source on semi-inert maps and the diagram of its
target to a strict diagram on the stage: along a map from time `0` to time `1` it takes the
products of the images over the fibres.

## Main definitions and results

* `DerivedGeometry.algebraTuples`, `DerivedGeometry.linearTupleHom`
* `DerivedGeometry.linearStage`: the diagram on the stage.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.SectionKan DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The tuples of one algebra, with the products along pointed maps. -/
def algebraTuples (A : CommAlgCat.{u} k) :
    FinPtd.{u + 1} ⥤ SemifreeOperators (groundAlgebra k) :=
  Functor.prod' ((Functor.const _).obj A) (𝟭 _) ⋙ algebraOperators k

variable {A P Q : CommAlgCat.{u} k}

/-- A pointed map, in the universe of the positions of tuples. -/
abbrev indexMap {s t : FinPtd.{u + 1}} (f : s ⟶ t) :
    FinPtd.of.{u} s.card ⟶ FinPtd.of t.card :=
  f

/-- The product of the images over some positions. -/
def linearProduct (g : A →ₗ[k] P) {n : ℕ} (S : Finset (Fin n)) :
    _root_.MultilinearMap k (fun _ : S => A) P :=
  (_root_.MultilinearMap.mkPiAlgebra k S P).compLinearMap fun _ => g

theorem linearProduct_apply (g : A →ₗ[k] P) {n : ℕ} (S : Finset (Fin n)) (v : Fin n → A) :
    linearProduct g S (fun a => v a) = ∏ a ∈ S, g (v a) := by
  exact Finset.prod_coe_sort S fun a => g (v a)

/-- The tuples of an algebra as tuples of modules. -/
abbrev algebraFamily (A : CommAlgCat.{u} k) (n : ℕ) : Fin n → ModuleCat.{u} k :=
  fun _ => (algebraToModule k).obj A

/-- The map of tuples by products of images over the fibres. -/
def linearTupleHom (g : A →ₗ[k] P) {n m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m) :
    moduleTuple n (algebraFamily A n) ⟶ moduleTuple m (algebraFamily P m) :=
  moduleTupleHom α fun j => linearProduct g (fibre α j)

/-- The diagram of an algebra takes products. -/
theorem algebraTuples_map (A : CommAlgCat.{u} k) {s t : FinPtd.{u + 1}} (f : s ⟶ t) :
    (algebraTuples A).map f = linearTupleHom (LinearMap.id : A →ₗ[k] A) (indexMap f) := by
  refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)
  refine congrArg (moduleToCoords ((algebraToModule k).obj A)) ?_
  exact (linearProduct_apply (LinearMap.id : A →ₗ[k] A) (fibre (indexMap f) j)
    fun a => ofCoords A (x a).val).symm

/-- Composites of products of images. -/
theorem linearTupleHom_comp (g : A →ₗ[k] P) (g' : P →ₗ[k] Q) {n m l : ℕ}
    (α : FinPtd.of.{u} n ⟶ FinPtd.of m) (β : FinPtd.of.{u} m ⟶ FinPtd.of l)
    (hmul : ∀ (b : Fin m) (v : Fin n → P),
      g' (∏ a ∈ fibre α b, v a) = ∏ a ∈ fibre α b, g' (v a)) :
    linearTupleHom g α ≫ linearTupleHom g' β = linearTupleHom (g' ∘ₗ g) (α ≫ β) := by
  refine moduleTupleHom_comp _ _ _ fun i v => ?_
  refine (linearProduct_apply g' (fibre β i) fun b => linearProduct g (fibre α b) fun a => v a).trans
    (Eq.trans ?_ (linearProduct_apply (g' ∘ₗ g) (fibre (α ≫ β : FinPtd.of.{u} n ⟶ _) i) v).symm)
  refine (Finset.prod_congr rfl fun b _ => (congrArg g' (linearProduct_apply g _ v)).trans
    (hmul b fun a => g (v a))).trans ?_
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_biUnion, isPreimage_fibre α β i a, mem_fibre]
  · intro b _ b' _ hbb
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    rw [mem_fibre] at ha ha'
    exact hbb (Option.some_injective _ (ha.symm.trans ha'))

/-- A map that keeps the unit commutes with products of at most one factor. -/
theorem map_prod_of_card_le_one {R S : Type*} [CommMonoid R] [CommMonoid S] (g : R → S)
    (hg : g 1 = 1) {ι : Type*} (T : Finset ι) (hT : T.card ≤ 1) (v : ι → R) :
    g (∏ a ∈ T, v a) = ∏ a ∈ T, g (v a) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h | h
  · rw [Finset.card_eq_zero.1 h, Finset.prod_empty, Finset.prod_empty, hg]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.prod_singleton, Finset.prod_singleton]

/-- The fibres of a semi-inert map have at most one point. -/
theorem card_fibre_le_one {s t : FinPtd.{u + 1}} {f : s ⟶ t} (hf : FinPtd.semiInert f)
    (j : Fin t.card) : (fibre (indexMap f) j).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => by
    rw [mem_fibre] at ha hb
    exact hf a b (ha.trans hb.symm) fun h => Option.some_ne_none j (ha.symm.trans h)

variable (g : A →ₗ[k] P) (hg : g 1 = 1)

/-- On semi-inert maps the tuples of images commute with the products. -/
def linearStageHom :
    subIncl FinPtd.semiInert.{u + 1} ⋙ algebraTuples A ⟶
      Stage.bottom (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert.{u + 1} ⋙
        Stage.proj _ _ ⋙ algebraTuples P where
  app b := linearTupleHom g (𝟙 _)
  naturality b b' f := by
    have hf : FinPtd.semiInert f.hom.1 := f.hom.2.2 b'.property
    have hid : ∀ (n : ℕ) (c : Fin n), (fibre (𝟙 (FinPtd.of.{u} n)) c).card ≤ 1 := fun n c => by
      rw [ModuleTuple.fibre_id]; exact le_of_eq (Finset.card_singleton c)
    refine ((congrArg (· ≫ _) (algebraTuples_map A f.hom.1)).trans
      (linearTupleHom_comp LinearMap.id g (indexMap f.hom.1) (𝟙 _) fun c v =>
        map_prod_of_card_le_one g hg _ (card_fibre_le_one hf c) v)).trans ?_
    refine Eq.trans ?_ ((congrArg (linearTupleHom g (𝟙 _) ≫ ·) (algebraTuples_map P f.hom.1)).trans
      (linearTupleHom_comp g LinearMap.id (𝟙 _) (indexMap f.hom.1) fun c v =>
        map_prod_of_card_le_one _ rfl _ (hid _ c) v)).symm
    rw [LinearMap.comp_id, LinearMap.id_comp, Category.id_comp, Category.comp_id]

/-- The diagram on the stage of semi-inert maps of a linear map that keeps the unit. -/
def linearStage :
    Stage (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert.{u + 1} ⥤
      SemifreeOperators (groundAlgebra k) :=
  Stage.ofTransformation (subIncl FinPtd.semiInert.{u + 1} ⋙ algebraTuples A) (algebraTuples P)
    (linearStageHom g hg)

/-- A map from time `0` to time `1` goes to the products of the images over its fibres. -/
theorem linearStage_map_cross {a b : FinPtd.{u + 1}} (f : a ⟶ b) :
    (linearStage g hg).map
        (show (⟨a, 0, fun _ => trivial⟩ : Stage (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert) ⟶
          ⟨b, 1, fun _ => trivial⟩ from ⟨f, Fin.zero_le _, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩) =
      linearTupleHom g (indexMap f) := by
  refine ((congrArg (linearTupleHom g (𝟙 _) ≫ ·) (algebraTuples_map P f)).trans
    (linearTupleHom_comp g LinearMap.id (𝟙 _) (indexMap f) fun c v => ?_)).trans ?_
  · exact map_prod_of_card_le_one _ rfl _
      (by rw [ModuleTuple.fibre_id]; exact le_of_eq (Finset.card_singleton c)) v
  · rw [LinearMap.id_comp, Category.id_comp]

end DerivedGeometry
