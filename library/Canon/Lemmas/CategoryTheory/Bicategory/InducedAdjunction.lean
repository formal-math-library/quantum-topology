import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The right adjoint of a map out of a colimit

Let `j : R ⟶ C` and let `L : C ⟶ D` extend `F ≫ p` along `j`, where `F : R ⟶ P` has a right
adjoint `G` and `p : P ⟶ D`.  If `R' : D ⟶ C` comes with `h : G ≫ j ⟶ p ≫ R'` through which
2-cells out of `R'` are detected, and 2-cells out of `L` are detected by `j`, then the unit and
the counit induced by those of `F ⊣ G` make `R'` right adjoint to `L`.  In the application `C` is
a colimit of a family of categories, `P` is the product of `D` with the index category, and `R'`
is the colimit of the images of the right adjoints of the components.

## Main definitions and results

* `CategoryTheory.Bicategory.Adjunction.counitComposite`,
  `CategoryTheory.Bicategory.Adjunction.unitComposite`: the composites that determine the induced
  counit and unit.

* `CategoryTheory.Bicategory.Adjunction.exists_induced`: the induced adjunction.
* `CategoryTheory.Bicategory.Adjunction.isIso_of_universal`: when its counit is invertible.
* `CategoryTheory.Bicategory.Adjunction.leftZigzag_induced`,
  `CategoryTheory.Bicategory.Adjunction.rightZigzag_induced`: the two triangle equalities.
-/

namespace CategoryTheory.Bicategory.Adjunction

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {R C D P : B} {F : R ⟶ P} {G : P ⟶ R}
  (adj : Bicategory.Adjunction F G) {p : P ⟶ D} {j : R ⟶ C} {L : C ⟶ D} {R' : D ⟶ C}

/-- The composite from which the counit of the induced adjunction arises. -/
abbrev counitComposite (θ : j ≫ L ≅ F ≫ p) : (G ≫ j) ≫ L ⟶ p ≫ 𝟙 D :=
  (α_ G j L).hom ≫ G ◁ θ.hom ≫ (α_ G F p).inv ≫ adj.counit ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv

/-- The composite from which the unit of the induced adjunction arises. -/
abbrev unitComposite (θ : j ≫ L ≅ F ≫ p) (h : G ≫ j ⟶ p ≫ R') : j ≫ 𝟙 C ⟶ j ≫ L ≫ R' :=
  (ρ_ j).hom ≫ (λ_ j).inv ≫ adj.unit ▷ j ≫ (α_ F G j).hom ≫ F ◁ h ≫ (α_ F p R').inv ≫
    θ.inv ▷ R' ≫ (α_ j L R').hom

variable
  (θ : j ≫ L ≅ F ≫ p) {h : G ≫ j ⟶ p ≫ R'} {u : 𝟙 C ⟶ L ≫ R'} {c : R' ≫ L ⟶ 𝟙 D}
  (hc : (h ▷ L ≫ (α_ p R' L).hom) ≫ p ◁ c = counitComposite adj θ)
  (hu : j ◁ u = unitComposite adj θ h)

include hc hu

/-- The triangle equality of the induced left adjoint. -/
theorem leftZigzag_induced (hj : ∀ a b : L ⟶ L, j ◁ a = j ◁ b → a = b) :
    leftZigzag u c = (λ_ L).hom ≫ (ρ_ L).inv := by
  have key : j ◁ (𝟙 L ⊗≫ leftZigzag u c ⊗≫ 𝟙 L) = j ◁ 𝟙 L := by
    calc
      _ = 𝟙 _ ⊗≫ (j ◁ u) ▷ L ⊗≫ (j ≫ L) ◁ c ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ j ▷ L ⊗≫ F ◁ h ▷ L ⊗≫
            (θ.inv ▷ (R' ≫ L) ≫ (j ≫ L) ◁ c) ⊗≫ 𝟙 _ := by rw [hu, unitComposite]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ j ▷ L ⊗≫ F ◁ ((h ▷ L ≫ (α_ p R' L).hom) ≫ p ◁ c) ⊗≫ θ.inv ⊗≫
            𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ (j ≫ L) ≫ (F ≫ G) ◁ θ.hom) ⊗≫ F ◁ adj.counit ▷ p ⊗≫ θ.inv ⊗≫
            𝟙 _ := by rw [hc, counitComposite]; bicategory
      _ = 𝟙 _ ⊗≫ θ.hom ⊗≫ leftZigzag adj.unit adj.counit ▷ p ⊗≫ θ.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (θ.hom ≫ θ.inv) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [θ.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 L ⊗≫ leftZigzag u c ⊗≫ 𝟙 L) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hj _ _ key]; bicategory

/-- The triangle equality of the induced right adjoint. -/
theorem rightZigzag_induced (hh : ∀ a b : R' ⟶ R', h ≫ p ◁ a = h ≫ p ◁ b → a = b) :
    rightZigzag u c = (ρ_ R').hom ≫ (λ_ R').inv := by
  have key : h ≫ p ◁ (𝟙 R' ⊗≫ rightZigzag u c ⊗≫ 𝟙 R') = h ≫ p ◁ 𝟙 R' := by
    calc
      _ = 𝟙 _ ⊗≫ (h ▷ 𝟙 C ≫ (p ≫ R') ◁ u) ⊗≫ p ◁ c ▷ R' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (j ◁ u) ⊗≫ ((h ▷ L ≫ (α_ p R' L).hom) ≫ p ◁ c) ▷ R' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ adj.unit ▷ j ⊗≫ (G ≫ F) ◁ h ⊗≫ G ◁ (θ.inv ≫ θ.hom) ▷ R' ⊗≫
            adj.counit ▷ (p ≫ R') ⊗≫ 𝟙 _ := by rw [hc, hu, counitComposite, unitComposite]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ adj.unit ▷ j ⊗≫ ((G ≫ F) ◁ h ≫ adj.counit ▷ (p ≫ R')) ⊗≫ 𝟙 _ := by
        rw [θ.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ j ⊗≫ h ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 R' ⊗≫ rightZigzag u c ⊗≫ 𝟙 R') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hh _ _ key]; bicategory

omit hc hu

/-- The induced adjunction exists when its counit and unit do and are detected: 2-cells out of
`R'`, and out of its composite with `L`, factor uniquely through `h` and its whiskering, and
whiskering with `j` is injective on the endomorphisms of `L` and reaches the unit. -/
theorem exists_induced (θ : j ≫ L ≅ F ≫ p) (h : G ≫ j ⟶ p ≫ R')
    (hh : ∀ a b : R' ⟶ R', h ≫ p ◁ a = h ≫ p ◁ b → a = b)
    (hLh : Function.Surjective fun c : R' ≫ L ⟶ 𝟙 D => (h ▷ L ≫ (α_ p R' L).hom) ≫ p ◁ c)
    (hj : ∀ a b : L ⟶ L, j ◁ a = j ◁ b → a = b)
    (hj' : Function.Surjective fun u : 𝟙 C ⟶ L ≫ R' => j ◁ u) :
    ∃ a : Bicategory.Adjunction L R',
      (h ▷ L ≫ (α_ p R' L).hom) ≫ p ◁ a.counit = adj.counitComposite θ := by
  obtain ⟨c, hc⟩ := hLh (adj.counitComposite θ)
  obtain ⟨u, hu⟩ := hj' (adj.unitComposite θ h)
  exact ⟨{ unit := u
           counit := c
           left_triangle := adj.leftZigzag_induced θ hc hu hj
           right_triangle := adj.rightZigzag_induced θ hc hu hh }, hc⟩

omit adj in
/-- A 2-cell between two maps through which 2-cells factor uniquely is invertible when it carries
one universal 2-cell to the other. -/
theorem isIso_of_universal {Ψ : P ⟶ D} {a b : D ⟶ D} {x : Ψ ⟶ p ≫ a} {y : Ψ ⟶ p ≫ b}
    (hxa : Function.Injective fun c : a ⟶ a => x ≫ p ◁ c)
    (hyb : Function.Injective fun c : b ⟶ b => y ≫ p ◁ c)
    (hy : Function.Surjective fun c : b ⟶ a => y ≫ p ◁ c) {c : a ⟶ b} (hc : x ≫ p ◁ c = y) :
    IsIso c := by
  obtain ⟨c', hc'⟩ := hy x
  refine ⟨c', hxa ?_, hyb ?_⟩
  · dsimp only at hc' ⊢
    rw [whiskerLeft_comp, ← Category.assoc, hc, hc', whiskerLeft_id, Category.comp_id]
  · dsimp only at hc' ⊢
    rw [whiskerLeft_comp, ← Category.assoc, hc', hc, whiskerLeft_id, Category.comp_id]

end CategoryTheory.Bicategory.Adjunction
