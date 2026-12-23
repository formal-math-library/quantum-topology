import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.KunnethField
import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.ShuffleEquivalence
import Canon.Lemmas.ComplementaryLemmas.HomotopySpaces
import Canon.Lemmas.ComplementaryLemmas.PeriodicHomology.GradedTensor

/-!
# The Künneth isomorphism for spaces

Homology with coefficients in a field is a functor on the homotopy category of the infinity-category
of spaces.  The homology of a product is, naturally, the tensor product of the homologies.

## Main definitions

* `ComplementaryLemmas.PeriodicHomology.homology`: homology with coefficients in a field.
* `ComplementaryLemmas.PeriodicHomology.kunnethIso`: the Künneth isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory InfinityCat HomologicalComplex
open StatementNotions.ChainPairing ComplementaryLemmas.EilenbergZilber

noncomputable section

namespace ComplementaryLemmas.PeriodicHomology

variable (k : Type u) [Field k]

/-- The homology of simplicial sets with coefficients in a field. -/
abbrev simplicialHomology (n : ℕ) : SSet.{u} ⥤ ModuleCat.{u} k :=
  SSet.homologyFunctor (ModuleCat.of k k) n

/-- The product of two homology classes in the tensor product of the chains. -/
def kunnethHom (K L : SSet.{u}) (n : ℕ) :
    (tensorFunctor (simplicialHomology k) (simplicialHomology k) n).obj (K, L) ⟶
      ((tensorChains k).obj (K, L)).homology n :=
  ModuleCat.ofHom (kunnethMap ((chains k).obj K) ((chains k).obj L) n)

/-- The map on homology of the shuffle map. -/
def shuffleHom (K L : SSet.{u}) (n : ℕ) :
    ((tensorChains k).obj (K, L)).homology n ⟶ (simplicialHomology k n).obj (K ⊗ L) :=
  homologyMap ((shuffle k).app (K, L)) n

/-- The cross product of the homology classes of two simplicial sets. -/
def crossIso (K L : SSet.{u}) (n : ℕ) :
    (tensorFunctor (simplicialHomology k) (simplicialHomology k) n).obj (K, L) ≅
      (simplicialHomology k n).obj (K ⊗ L) :=
  have h₁ : IsIso (kunnethHom k K L n) := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_kunnethMap ((chains k).obj K) ((chains k).obj L) n)
  have h₂ : IsIso (shuffleHom k K L n) := by
    obtain ⟨e, he⟩ := exists_homotopyEquiv_shuffleMap k K L
    have h : homologyMap e.hom n = shuffleHom k K L n := congrArg (fun f => homologyMap f n) he
    exact h ▸ (e.toHomologyIso n).isIso_hom
  asIso (kunnethHom k K L n) ≪≫ asIso (shuffleHom k K L n)

/-- The cross product is natural. -/
theorem crossIso_hom_naturality {K K' L L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') (n : ℕ) :
    (tensorFunctor (simplicialHomology k) (simplicialHomology k) n).map (Prod.mkHom f g) ≫
        (crossIso k K' L' n).hom =
      (crossIso k K L n).hom ≫ (simplicialHomology k n).map (f ⊗ₘ g) := by
  let φ : ((K, L) : SSet.{u} × SSet.{u}) ⟶ (K', L') := Prod.mkHom f g
  have h₁ : (tensorFunctor (simplicialHomology k) (simplicialHomology k) n).map φ ≫
      kunnethHom k K' L' n = kunnethHom k K L n ≫ homologyMap ((tensorChains k).map φ) n :=
    ModuleCat.hom_ext (kunnethMap_naturality ((chains k).map f) ((chains k).map g) n)
  have h₂ : homologyMap ((tensorChains k).map φ) n ≫ shuffleHom k K' L' n =
      shuffleHom k K L n ≫ (simplicialHomology k n).map (f ⊗ₘ g) :=
    (homologyMap_comp _ _ n).symm.trans ((congrArg (fun f => homologyMap f n)
      ((shuffle k).naturality φ)).trans (homologyMap_comp _ _ n))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ shuffleHom k K' L' n) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (kunnethHom k K L n ≫ ·) h₂).trans ?_)
  exact (Category.assoc _ _ _).symm

/-! ### The homology of spaces -/

section Invariants

variable {k} {P Q : ℕ → InfinityCat.Kan.{u} ⥤ ModuleCat.{u} k}
  (hP : ∀ (n : ℕ) ⦃X Y : InfinityCat.Kan.{u}⦄ (f g : X ⟶ Y), SSet.Homotopy f.hom g.hom →
    (P n).map f = (P n).map g)
  (hQ : ∀ (n : ℕ) ⦃X Y : InfinityCat.Kan.{u}⦄ (f g : X ⟶ Y), SSet.Homotopy f.hom g.hom →
    (Q n).map f = (Q n).map g)

/-- The tensor product of two families of homotopy invariants on the classes of two maps. -/
theorem tensorFunctor_map_mapClass {X X' Y Y' : InfinityCat.Kan.{u}} (f : X.obj ⟶ X'.obj)
    (g : Y.obj ⟶ Y'.obj) (n : ℕ) :
    (tensorFunctor (fun p => invariantFunctor (hP p)) (fun q => invariantFunctor (hQ q)) n).map
        (Prod.mkHom (mapClass f) (mapClass g)) =
      (tensorFunctor P Q n).map (Prod.mkHom (ObjectProperty.homMk f) (ObjectProperty.homMk g) :
        ((X, Y) : InfinityCat.Kan.{u} × InfinityCat.Kan.{u}) ⟶ (X', Y')) := by
  refine congrArg ModuleCat.ofHom (congrArg DirectSum.lmap (funext fun pq => ?_))
  exact congrArg₂ (fun (a : (P pq.1.1).obj X ⟶ (P pq.1.1).obj X')
    (b : (Q pq.1.2).obj Y ⟶ (Q pq.1.2).obj Y') => TensorProduct.map a.hom b.hom)
      (invariantFunctor_map_mapClass (hP pq.1.1) f) (invariantFunctor_map_mapClass (hQ pq.1.2) g)

end Invariants

/-- The homology of Kan complexes with coefficients in a field. -/
abbrev kanHomology (n : ℕ) : InfinityCat.Kan.{u} ⥤ ModuleCat.{u} k :=
  ObjectProperty.ι _ ⋙ simplicialHomology k n

/-- Homotopic maps are equal on homology. -/
theorem kanHomology_map_eq (n : ℕ) ⦃X Y : InfinityCat.Kan.{u}⦄ (f g : X ⟶ Y)
    (H : SSet.Homotopy f.hom g.hom) : (kanHomology k n).map f = (kanHomology k n).map g :=
  H.congr_homologyMap (ModuleCat.of k k) n

/-- The homology of spaces with coefficients in a field. -/
abbrev homology (n : ℕ) : HomotopySpaces.{u} ⥤ ModuleCat.{u} k :=
  invariantFunctor (kanHomology_map_eq k n)

/-- **The Künneth isomorphism.**  The homology of a product of spaces is the tensor product of the
homologies, naturally on the homotopy category. -/
def kunnethIso (n : ℕ) :
    tensorFunctor (homology k) (homology k) n ≅ productFunctor ⋙ homology k n :=
  NatIso.ofComponents (fun x => crossIso k (kanOf x.1).obj (kanOf x.2).obj n) fun {x y} f => by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain ⟨X₁, rfl⟩ := exists_homotopyObj_eq x₁
    obtain ⟨X₂, rfl⟩ := exists_homotopyObj_eq x₂
    obtain ⟨Y₁, rfl⟩ := exists_homotopyObj_eq y₁
    obtain ⟨Y₂, rfl⟩ := exists_homotopyObj_eq y₂
    obtain ⟨f₁, hf₁⟩ := exists_mapClass_eq f.1
    obtain ⟨f₂, hf₂⟩ := exists_mapClass_eq f.2
    obtain rfl : Prod.mkHom (mapClass f₁) (mapClass f₂) = f := Prod.ext hf₁ hf₂
    have h₁ := tensorFunctor_map_mapClass (kanHomology_map_eq k) (kanHomology_map_eq k) f₁ f₂ n
    have h₂ := invariantFunctor_map_product (kanHomology_map_eq k n) f₁ f₂
    exact (congrArg (· ≫ (crossIso k Y₁.obj Y₂.obj n).hom) h₁).trans
      ((crossIso_hom_naturality k f₁ f₂ n).trans
        (congrArg ((crossIso k X₁.obj X₂.obj n).hom ≫ ·) h₂.symm))

end ComplementaryLemmas.PeriodicHomology
