import Canon.CategoryTheory.Enriched.Functor
import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Enriched.FunctorCategory

universe v u u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace CategoryTheory.SimplicialCategory

/-- A *simplicial functor* `F : C → D`: a `V`-functor for `V = SSet`, i.e. maps of simplicial
sets `C(x, y) → D(Fx, Fy)` compatible with composition and identities.
Original citation: Riehl, Categorical Homotopy Theory, §3.5.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.5 (V = sSet).
Catalogue: ht-def-simplicial-functor. -/
abbrev _root_.CategoryTheory.SimplicialFunctor (C : Type u₁) [EnrichedCategory SSet.{v} C]
    (D : Type u₂) [EnrichedCategory SSet.{v} D] :=
  EnrichedFunctor SSet.{v} C D

/-- A *simplicial natural transformation* `α : F ⇒ G`: a `V`-natural transformation for `V = SSet`,
i.e. vertices `α_x ∈ D(Fx, Gx)₀` whose degenerate images are natural `F_n ⇒ G_n` for all `n`.
Original citation: Riehl, Categorical Homotopy Theory, p. 37.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.6 (V = sSet).
See more: Dugger, A primer on homotopy colimits, §16.2, unnumbered.
Catalogue: ht-def-natural-transformation-enriched. -/
abbrev _root_.CategoryTheory.SimplicialNatTrans {C : Type u₁} [EnrichedCategory SSet.{v} C]
    {D : Type u₂} [EnrichedCategory SSet.{v} D] (F G : SimplicialFunctor C D) :=
  VNatTrans F G

section

variable (C : Type u) [EnrichedCategory SSet.{v} C]

/-- The category `C_n` of a simplicial category at level `n` (a type synonym for `C`).
Original citation: Riehl, Categorical Homotopy Theory, §3.6.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Exercise 6.1.1; Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.4.
Catalogue: ht-con-simplicial-category-as-a-simplicial-object-in-cat. -/
@[nolint unusedArguments]
def EnrichedLevel (_ : SimplexCategoryᵒᵖ) : Type u := C

/-- `C_n` has the objects of `C` and morphisms `C_n(x, y) = C(x, y)_n`, composed levelwise.
Original citation: Riehl, Categorical Homotopy Theory, §3.6.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Exercise 6.1.1; Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.4.
Catalogue: ht-con-simplicial-category-as-a-simplicial-object-in-cat. -/
instance (n : SimplexCategoryᵒᵖ) : Category.{v} (EnrichedLevel C n) where
  Hom x y := (EnrichedCategory.Hom (V := SSet.{v}) (C := C) x y).obj n
  id x := (eId SSet.{v} (C := C) x).app n PUnit.unit
  comp {x y z} f g := (eComp SSet.{v} (C := C) x y z).app n ⟨f, g⟩
  id_comp {x y} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} (C := C) x y) n) f
  comp_id {x y} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{v} (C := C) x y) n) f
  assoc {w x y z} f g h :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{v} (C := C) w x y z) n)
      ⟨f, g, h⟩

/-- The identity-on-objects functor `θ^* : C_n ⥤ C_m` of `θ : n ⟶ m` in `Δᵒᵖ`, acting on homs.
Original citation: Riehl, Categorical Homotopy Theory, §3.6.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Exercise 6.1.1; Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.4.
Catalogue: ht-con-simplicial-category-as-a-simplicial-object-in-cat. -/
@[simps]
def levelMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : EnrichedLevel C n ⥤ EnrichedLevel C m where
  obj x := x
  map {x y} f := (EnrichedCategory.Hom (V := SSet.{v}) (C := C) x y).map θ f
  map_id x := (NatTrans.naturality_apply (eId SSet.{v} (C := C) x) θ PUnit.unit).symm
  map_comp {x y z} f g :=
    (NatTrans.naturality_apply (eComp SSet.{v} (C := C) x y z) θ ⟨f, g⟩).symm

/-- The simplicial object `C_• : Δᵒᵖ ⥤ Cat` of a simplicial category, `n ↦ C_n`.
Original citation: Riehl, Categorical Homotopy Theory, §3.6.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Exercise 6.1.1; Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.4.
Catalogue: ht-con-simplicial-category-as-a-simplicial-object-in-cat. -/
def simplicialObject : SimplicialObject Cat.{v, u} where
  obj n := Cat.of (EnrichedLevel C n)
  map θ := (levelMap C θ).toCatHom
  map_id n := Cat.ext (show levelMap C (𝟙 n) = 𝟭 (EnrichedLevel C n) from
    Functor.hext (fun _ => rfl) fun x y f => heq_of_eq
      (Functor.map_id_apply (EnrichedCategory.Hom (V := SSet.{v}) (C := C) x y) n f))
  map_comp θ θ' := Cat.ext (show levelMap C (θ ≫ θ') = levelMap C θ ⋙ levelMap C θ' from
    Functor.hext (fun _ => rfl) fun x y f => heq_of_eq
      (Functor.map_comp_apply (EnrichedCategory.Hom (V := SSet.{v}) (C := C) x y) θ θ' f))

variable {C} in
/-- The levelwise functor `F_n : C_n ⥤ D_n` of a simplicial functor (Riehl).
Original citation: Riehl, Categorical Homotopy Theory, §3.5.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 1.3.5.
Catalogue: ht-def-simplicial-functor. -/
@[simps]
def _root_.CategoryTheory.SimplicialFunctor.level {D : Type u₂} [EnrichedCategory SSet.{v} D]
    (F : SimplicialFunctor C D) (n : SimplexCategoryᵒᵖ) : EnrichedLevel C n ⥤ EnrichedLevel D n where
  obj x := F.obj x
  map {x y} f := (F.map x y).app n f
  map_id x := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id x) n) PUnit.unit
  map_comp {x y z} f g :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp x y z) n) ⟨f, g⟩

end

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The identity-on-objects functor `C ⥤ C_n` sending `f` to its degenerate `n`-simplex.
Original citation: Riehl, Categorical Homotopy Theory, §3.6.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Exercise 6.1.1; Frigerio–Moraschini,
Gromov's theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-con-simplicial-category-as-a-simplicial-object-in-cat. -/
@[simps]
def toLevel (n : SimplexCategoryᵒᵖ) : C ⥤ EnrichedLevel C n where
  obj x := x
  map f := (eHomEquiv SSet.{v} f).app n PUnit.unit
  map_id x := by rw [eHomEquiv_id]; rfl
  map_comp f g := by rw [eHomEquiv_comp]; rfl

variable (I : Type v) [SmallCategory I]

/-- Dugger's category `C^I` of `I`-diagrams `I ⥤ C` (a type synonym), as a simplicial category.
See more: Dugger, A primer on homotopy colimits, §16.2, unnumbered.
Catalogue: ht-con-the-category-c-i-of-i-diagrams-in-a-simplicial-category-c. -/
@[nolint unusedArguments]
def DiagramCategory : Type (max u v) := I ⥤ C

/-- The morphisms of `C^I` are the natural transformations of `I`-diagrams.
See more: Dugger, A primer on homotopy colimits, §16.2, unnumbered.
Catalogue: ht-con-the-category-c-i-of-i-diagrams-in-a-simplicial-category-c. -/
instance : Category.{v} (DiagramCategory C I) := inferInstanceAs (Category (I ⥤ C))

/-- `C^I` is simplicial by Mathlib's enriched functor category: `Map(X, Y)` is the end
`∫_i C(Xi, Yi)` (`Enriched.FunctorCategory.enrichedHom`).
See more: Dugger, A primer on homotopy colimits, §16.2, unnumbered.
Catalogue: ht-con-the-category-c-i-of-i-diagrams-in-a-simplicial-category-c. -/
noncomputable instance : SimplicialCategory (DiagramCategory C I) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{v} C I

/-- A *simplicially powered* category: a simplicial category with all tensors `K ⊗ X` and
cotensors `F(K, X)` by simplicial sets, `C(X ⊗ K, Y) ≅ Map(K, C(X, Y)) ≅ C(X, F(K, Y))`.
See more: Dugger, A primer on homotopy colimits, Definition 16.3.
Catalogue: ht-def-simplicially-powered-category. -/
class SimpliciallyPowered : Prop extends EnrichedCategory.Tensored SSet.{v} C,
    EnrichedCategory.Cotensored SSet.{v} C

/-- The objects `0 = false`, `1 = true` of the two-object simplicial category `2[A]`.
Original citation: Riehl, Categorical Homotopy Theory, p. 222.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.3.2, notation [1]_A before Proposition
A.3.2.4.
Catalogue: ht-def-the-simplicial-category-2-a. -/
@[nolint unusedArguments]
def TwoObjects (_ : SSet.{v}) : Type := Bool

/-- `2[A]`: `2[A](0, 0) = 2[A](1, 1) = *`, `2[A](0, 1) = A`, `2[A](1, 0) = ∅`, unitors compose.
Original citation: Riehl, Categorical Homotopy Theory, p. 222.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.3.2, notation [1]_A before Proposition
A.3.2.4.
Catalogue: ht-def-the-simplicial-category-2-a. -/
instance (A : SSet.{v}) : EnrichedCategory SSet.{v} (TwoObjects A) where
  Hom i j := match i, j with
    | false, true => A
    | true, false => (Functor.const _).obj PEmpty
    | _, _ => 𝟙_ SSet
  id i := match i with | false => 𝟙 _ | true => 𝟙 _
  comp i j k := match i, j, k with
    | false, false, true => (λ_ A).hom
    | false, true, true => (ρ_ A).hom
    | true, false, false => fst _ _
    | true, true, false => snd _ _
    | false, _, false => toUnit _
    | true, _, true => toUnit _
  id_comp i j := by cases i <;> cases j <;> ext n x <;> rfl
  comp_id i j := by cases i <;> cases j <;> ext n x <;> rfl
  assoc i j k l := by
    cases i <;> cases j <;> cases k <;> cases l <;> ext n x <;>
      first | rfl | exact PEmpty.elim x.1 | exact PEmpty.elim x.2.1

/-- The simplicial functor `2[f] : 2[A] → 2[B]` of `f : A ⟶ B`: the identity on objects and `f`
on `2[A](0, 1)`.
Original citation: Riehl, Categorical Homotopy Theory, p. 222.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279; Lurie, Higher Topos Theory, arXiv:math/0608040, §A.3.2.
Catalogue: ht-def-the-simplicial-category-2-a. -/
def TwoObjects.map {A B : SSet.{v}} (f : A ⟶ B) :
    SimplicialFunctor (TwoObjects A) (TwoObjects B) where
  obj i := i
  map i j := match i, j with
    | false, true => f
    | true, false => 𝟙 _
    | false, false => 𝟙 _
    | true, true => 𝟙 _
  map_id i := by cases i <;> rfl
  map_comp i j k := by cases i <;> cases j <;> cases k <;> ext n x <;> rfl

end CategoryTheory.SimplicialCategory
