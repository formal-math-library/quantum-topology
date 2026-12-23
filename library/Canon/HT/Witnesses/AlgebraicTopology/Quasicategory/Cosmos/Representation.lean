import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Bicategory ComposableArrows

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Representation

section General

variable (A : Type) [Category.{0} A]

/-- The base `A × A` of Example 3.6.13. -/
abbrev sq : Cat.{0, 0} := Cat.of (A × A)

/-- The arrow category `A^𝟚`. -/
abbrev arr : Cat.{0, 0} := Cat.of (Arrow A)

/-- The category `A^𝟚 ×_A A^𝟚` of composable pairs. -/
abbrev arr₂ : Cat.{0, 0} := Cat.of (ComposableArrows A 2)

omit [Category.{0} A] in
/-- Pasting two commutative squares. -/
theorem comp_comp_eq {A : Type} [Category.{0} A] {X₀ X₁ X₂ Y₀ Y₁ Y₂ : A} (p : X₀ ⟶ X₁)
    (q : X₁ ⟶ X₂) (p' : Y₀ ⟶ Y₁) (q' : Y₁ ⟶ Y₂) (u₀ : X₀ ⟶ Y₀) (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂)
    (h₀ : u₀ ≫ p' = p ≫ u₁) (h₁ : u₁ ≫ q' = q ≫ u₂) : u₀ ≫ p' ≫ q' = (p ≫ q) ≫ u₂ := by
  rw [reassoc_of% h₀, h₁, Category.assoc]

omit [Category.{0} A] in
/-- Pasting three commutative squares. -/
theorem comp_comp_comp_eq {A : Type} [Category.{0} A] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : A}
    (p : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (r : X₂ ⟶ X₃) (p' : Y₀ ⟶ Y₁) (q' : Y₁ ⟶ Y₂) (r' : Y₂ ⟶ Y₃)
    (u₀ : X₀ ⟶ Y₀) (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂) (u₃ : X₃ ⟶ Y₃) (h₀ : u₀ ≫ p' = p ≫ u₁)
    (h₁ : u₁ ≫ q' = q ≫ u₂) (h₂ : u₂ ≫ r' = r ≫ u₃) :
    u₀ ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ u₃ := by
  rw [reassoc_of% h₀, reassoc_of% h₁, h₂]
  simp

/-- The domain functor `A^𝟚 → A`. -/
def domF : Arrow A ⥤ A where
  obj f := f.left
  map φ := φ.left

/-- The codomain functor `A^𝟚 → A`. -/
def codF : Arrow A ⥤ A where
  obj f := f.right
  map φ := φ.right

/-- The generic 2-cell `κ : dom ⇒ cod`. -/
def κF : domF A ⟶ codF A where
  app f := f.hom
  naturality _ _ φ := φ.w

/-- `e = (cod, dom) : A^𝟚 → A × A`. -/
def eF : Arrow A ⥤ A × A := (codF A).prod' (domF A)

/-- The second map `g` of a composable pair `(g, f)` (the arrow `1 ⟶ 2`). -/
def π₁F : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 1 2)
  map φ := Arrow.homMk (app' φ 1) (app' φ 2) (φ.naturality _).symm

/-- The first map `f` of a composable pair `(g, f)` (the arrow `0 ⟶ 1`). -/
def π₂F : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 0 1)
  map φ := Arrow.homMk (app' φ 0) (app' φ 1) (φ.naturality _).symm

/-- `e₂ = (cod g, dom f) : A^𝟚 ×_A A^𝟚 → A × A`. -/
def e₂F : ComposableArrows A 2 ⥤ A × A where
  obj F := (F.obj' 2, F.obj' 0)
  map φ := (app' φ 2, app' φ 0)

/-- The identity-arrow functor `id_(−) : A → A^𝟚`. -/
def identF : A ⥤ Arrow A where
  obj x := Arrow.mk (𝟙 x)
  map f := Arrow.homMk f f

/-- The functor `(−, id_dom(−)) : A^𝟚 → A^𝟚 ×_A A^𝟚`, `f ↦ (f, id_{dom f})`. -/
def leftF : Arrow A ⥤ ComposableArrows A 2 where
  obj f := mk₂ (𝟙 f.left) f.hom
  map φ := homMk₂ φ.left φ.left φ.right
    (show 𝟙 _ ≫ φ.left = φ.left ≫ 𝟙 _ by simp) (show _ ≫ φ.right = φ.left ≫ _ from φ.w.symm)
  map_id _ := hom_ext₂ rfl rfl rfl
  map_comp _ _ := hom_ext₂ rfl rfl rfl

/-- The composition functor `∘ : A^𝟚 ×_A A^𝟚 → A^𝟚`, `(g, f) ↦ g ∘ f`. -/
def compF : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 0 2)
  map φ := Arrow.homMk (app' φ 0) (app' φ 2) (φ.naturality _).symm

/-- The functor `(id_cod(−), −) : A^𝟚 → A^𝟚 ×_A A^𝟚`, `f ↦ (id_{cod f}, f)`. -/
def rightF : Arrow A ⥤ ComposableArrows A 2 where
  obj f := mk₂ f.hom (𝟙 f.right)
  map φ := homMk₂ φ.left φ.right φ.right
    (show _ ≫ φ.right = φ.left ≫ _ from φ.w.symm) (show 𝟙 _ ≫ φ.right = φ.right ≫ 𝟙 _ by simp)
  map_id _ := hom_ext₂ rfl rfl rfl
  map_comp _ _ := hom_ext₂ rfl rfl rfl

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘`. -/
def unitL : 𝟭 (Arrow A) ⟶ leftF A ⋙ compF A where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.right)
    (show 𝟙 _ ≫ (𝟙 _ ≫ f.hom) = f.hom ≫ 𝟙 _ by simp)
  naturality _ _ φ := Arrow.hom_ext _ _ (show φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left by simp)
    (show φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right by simp)

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘`. -/
def counitL : compF A ⋙ leftF A ⟶ 𝟭 (ComposableArrows A 2) where
  app F := homMk₂ (𝟙 _) (F.map' 0 1) (𝟙 _) (show 𝟙 _ ≫ F.map' 0 1 = 𝟙 _ ≫ F.map' 0 1 from rfl)
    (show F.map' 0 2 ≫ 𝟙 _ = F.map' 0 1 ≫ F.map' 1 2 by simp [← map'_comp])
  naturality F G φ := hom_ext₂ (show app' φ 0 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 0 by simp)
    (show app' φ 0 ≫ G.map' 0 1 = F.map' 0 1 ≫ app' φ 1 from (φ.naturality _).symm)
    (show app' φ 2 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 2 by simp)

/-- The adjunction `(−, id_dom(−)) ⊣ ∘` of functors. -/
def adjLF : leftF A ⊣ compF A :=
  Adjunction.mkOfUnitCounit
    { unit := unitL A
      counit := counitL A
      left_triangle := by
        refine NatTrans.ext (funext fun f => hom_ext₂ ?_ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp)
      right_triangle := by
        refine NatTrans.ext (funext fun F => Arrow.hom_ext _ _ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp) }

/-- The unit `(g, f) ⟶ (id, g ∘ f)` of `∘ ⊣ (id_cod(−), −)`. -/
def unitR : 𝟭 (ComposableArrows A 2) ⟶ compF A ⋙ rightF A where
  app F := homMk₂ (𝟙 _) (F.map' 1 2) (𝟙 _)
    (show F.map' 0 1 ≫ F.map' 1 2 = 𝟙 _ ≫ F.map' 0 2 by simp [← map'_comp])
    (show F.map' 1 2 ≫ 𝟙 _ = F.map' 1 2 ≫ 𝟙 _ from rfl)
  naturality F G φ := hom_ext₂ (show app' φ 0 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 0 by simp)
    (show app' φ 1 ≫ G.map' 1 2 = F.map' 1 2 ≫ app' φ 2 from (φ.naturality _).symm)
    (show app' φ 2 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 2 by simp)

/-- The counit `id_{cod f} ∘ f ⟶ f` of `∘ ⊣ (id_cod(−), −)`. -/
def counitR : rightF A ⋙ compF A ⟶ 𝟭 (Arrow A) where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.right)
    (show 𝟙 _ ≫ f.hom = (f.hom ≫ 𝟙 _) ≫ 𝟙 _ by simp)
  naturality _ _ φ := Arrow.hom_ext _ _ (show φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left by simp)
    (show φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right by simp)

/-- The adjunction `∘ ⊣ (id_cod(−), −)` of functors. -/
def adjRF : compF A ⊣ rightF A :=
  Adjunction.mkOfUnitCounit
    { unit := unitR A
      counit := counitR A
      left_triangle := by
        refine NatTrans.ext (funext fun F => Arrow.hom_ext _ _ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp)
      right_triangle := by
        refine NatTrans.ext (funext fun f => hom_ext₂ ?_ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp) }

/-- `e = (cod, dom)` as a 1-cell of `Cat`. -/
abbrev eC : arr A ⟶ sq A := (eF A).toCatHom

/-- `e₂ = (cod g, dom f)` as a 1-cell of `Cat`. -/
abbrev e₂C : arr₂ A ⟶ sq A := (e₂F A).toCatHom

/-- `e : A^𝟚 ↠ A × A` is an isofibration of `Cat`: an isomorphism onto the endpoints of a family of
arrows is absorbed by conjugating the arrows. -/
theorem isIsofibration_e : IsIsofibration (eC A) := by
  intro z y x α
  let a := Cat.Hom.toNatIso α
  let y' : z ⥤ Arrow A :=
    { obj w := Arrow.mk ((a.inv.app w).2 ≫ (y.toFunctor.obj w).hom ≫ (a.hom.app w).1)
      map {w w'} g := Arrow.homMk (x.toFunctor.map g).2 (x.toFunctor.map g).1
        (comp_comp_comp_eq _ _ _ _ _ _ _ _ _ _ (congrArg Prod.snd (a.inv.naturality g))
          (Arrow.w (y.toFunctor.map g)) (congrArg Prod.fst (a.hom.naturality g)))
      map_id w := Arrow.hom_ext _ _ (congrArg Prod.snd (x.toFunctor.map_id w))
        (congrArg Prod.fst (x.toFunctor.map_id w))
      map_comp g h := Arrow.hom_ext _ _ (congrArg Prod.snd (x.toFunctor.map_comp g h))
        (congrArg Prod.fst (x.toFunctor.map_comp g h)) }
  let β : y.toFunctor ≅ y' := NatIso.ofComponents
    (fun w => Arrow.isoMk ((CategoryTheory.Prod.snd A A).mapIso (a.app w))
      ((CategoryTheory.Prod.fst A A).mapIso (a.app w))
      (by
        have hi : (a.hom.app w).2 ≫ (a.inv.app w).2 = 𝟙 _ := congrArg Prod.snd (a.hom_inv_id_app w)
        exact (reassoc_of% hi) _))
    (fun g => by
      exact Arrow.hom_ext _ _ (congrArg Prod.snd (a.hom.naturality g))
        (congrArg Prod.fst (a.hom.naturality g)))
  refine ⟨⟨y'⟩, Cat.Hom.isoMk β, rfl, ?_⟩
  exact (Category.comp_id _).trans rfl

/-- `e₂ : A^𝟚 ×_A A^𝟚 ↠ A × A` is an isofibration of `Cat`: an isomorphism onto the outer objects of
a family of composable pairs is absorbed by conjugating the outer arrows. -/
theorem isIsofibration_e₂ : IsIsofibration (e₂C A) := by
  intro z y x α
  let a := Cat.Hom.toNatIso α
  let y' : z ⥤ ComposableArrows A 2 :=
    { obj w := mk₂ ((a.inv.app w).2 ≫ (y.toFunctor.obj w).map' 0 1)
        ((y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1)
      map {w w'} g := homMk₂ (x.toFunctor.map g).2 (app' (y.toFunctor.map g) 1)
        (x.toFunctor.map g).1
        (comp_comp_eq _ _ _ _ _ _ _ (congrArg Prod.snd (a.inv.naturality g))
          ((y.toFunctor.map g).naturality _).symm).symm
        (comp_comp_eq _ _ _ _ _ _ _ ((y.toFunctor.map g).naturality _).symm
          (congrArg Prod.fst (a.hom.naturality g))).symm
      map_id w := hom_ext₂ (congrArg Prod.snd (x.toFunctor.map_id w))
        (congrArg (fun φ => app' φ 1) (y.toFunctor.map_id w))
        (congrArg Prod.fst (x.toFunctor.map_id w))
      map_comp g h := hom_ext₂ (congrArg Prod.snd (x.toFunctor.map_comp g h))
        (congrArg (fun φ => app' φ 1) (y.toFunctor.map_comp g h))
        (congrArg Prod.fst (x.toFunctor.map_comp g h)) }
  let β : y.toFunctor ≅ y' := NatIso.ofComponents
    (fun w => isoMk₂ ((CategoryTheory.Prod.snd A A).mapIso (a.app w)) (Iso.refl _)
      ((CategoryTheory.Prod.fst A A).mapIso (a.app w))
      (by
        have hi : (a.hom.app w).2 ≫ (a.inv.app w).2 = 𝟙 _ := congrArg Prod.snd (a.hom_inv_id_app w)
        exact (Category.comp_id _).trans ((reassoc_of% hi) _).symm)
      (show (y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1 =
        𝟙 _ ≫ (y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1 by rw [Category.id_comp]))
    (fun g => by
      exact hom_ext₂ (congrArg Prod.snd (a.hom.naturality g))
        (show app' (y.toFunctor.map g) 1 ≫ 𝟙 _ = 𝟙 _ ≫ app' (y.toFunctor.map g) 1 by
          rw [Category.comp_id, Category.id_comp])
        (congrArg Prod.fst (a.hom.naturality g)))
  refine ⟨⟨y'⟩, Cat.Hom.isoMk β, rfl, ?_⟩
  exact (Category.comp_id _).trans rfl

/-- The arrow category `e : A^𝟚 ↠ A × A` as an object of the strict slice over `A × A`. -/
def arrowOver : StrictSlice (sq A) := ⟨arr A, eC A⟩

/-- The composable pairs `e₂ : A^𝟚 ×_A A^𝟚 ↠ A × A` as an object of the strict slice. -/
def pairsOver : StrictSlice (sq A) := ⟨arr₂ A, e₂C A⟩

/-- `(−, id_dom(−))` as a 1-cell of the strict slice over `A × A`. -/
def leftHom : arrowOver A ⟶ pairsOver A := StrictSlice.Hom.mk (leftF A).toCatHom rfl

/-- The composition functor `∘` as a 1-cell of the strict slice over `A × A`. -/
def compHom : pairsOver A ⟶ arrowOver A := StrictSlice.Hom.mk (compF A).toCatHom rfl

/-- `(id_cod(−), −)` as a 1-cell of the strict slice over `A × A`. -/
def rightHom : arrowOver A ⟶ pairsOver A := StrictSlice.Hom.mk (rightF A).toCatHom rfl

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘`, a 2-cell of the strict slice: its
components `(id, id)` lie over `A × A`. -/
def unitLeft : StrictSlice.Hom₂ (x := arrowOver A) (y := arrowOver A)
    (𝟙 (arrowOver A) : arrowOver A ⟶ arrowOver A)
    (leftHom A ≫ compHom A : arrowOver A ⟶ arrowOver A) :=
  ⟨(adjLF A).toCat.unit, by
    ext f
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((eF A).obj f) _).symm⟩

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘` in the strict slice. -/
def counitLeft : StrictSlice.Hom₂ (x := pairsOver A) (y := pairsOver A)
    (compHom A ≫ leftHom A : pairsOver A ⟶ pairsOver A)
    (𝟙 (pairsOver A) : pairsOver A ⟶ pairsOver A) :=
  ⟨(adjLF A).toCat.counit, by
    ext F
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((e₂F A).obj F) _).symm⟩

/-- The unit `(g, f) ⟶ (id, g ∘ f)` of `∘ ⊣ (id_cod(−), −)` in the strict slice. -/
def unitRight : StrictSlice.Hom₂ (x := pairsOver A) (y := pairsOver A)
    (𝟙 (pairsOver A) : pairsOver A ⟶ pairsOver A)
    (compHom A ≫ rightHom A : pairsOver A ⟶ pairsOver A) :=
  ⟨(adjRF A).toCat.unit, by
    ext F
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((e₂F A).obj F) _).symm⟩

/-- The counit `id_{cod f} ∘ f ⟶ f` of `∘ ⊣ (id_cod(−), −)` in the strict slice. -/
def counitRight : StrictSlice.Hom₂ (x := arrowOver A) (y := arrowOver A)
    (rightHom A ≫ compHom A : arrowOver A ⟶ arrowOver A)
    (𝟙 (arrowOver A) : arrowOver A ⟶ arrowOver A) :=
  ⟨(adjRF A).toCat.counit, by
    ext f
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((eF A).obj f) _).symm⟩

/-- The fibered adjunction `(−, id_dom(−)) ⊣_{A×A} ∘` (Example 3.6.13). -/
def fiberedAdjLeft : FiberedAdjunction (leftHom A) (compHom A) where
  unit := unitLeft A
  counit := counitLeft A
  left_triangle := StrictSlice.Hom₂.ext (adjLF A).toCat.left_triangle
  right_triangle := StrictSlice.Hom₂.ext (adjLF A).toCat.right_triangle
  isIsofibration_dom := isIsofibration_e A
  isIsofibration_cod := isIsofibration_e₂ A

/-- The fibered adjunction `∘ ⊣_{A×A} (id_cod(−), −)` (Example 3.6.13). -/
def fiberedAdjRight : FiberedAdjunction (compHom A) (rightHom A) where
  unit := unitRight A
  counit := counitRight A
  left_triangle := StrictSlice.Hom₂.ext (adjRF A).toCat.left_triangle
  right_triangle := StrictSlice.Hom₂.ext (adjRF A).toCat.right_triangle
  isIsofibration_dom := isIsofibration_e₂ A
  isIsofibration_cod := isIsofibration_e A

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `A × A` of Example 3.6.13,
in `Cat`. -/
def compositionFiberedAdjoints :
    CompositionFiberedAdjoints (domF A).toCatHom (codF A).toCatHom (κF A).toCatHom₂
      (π₁F A).toCatHom (π₂F A).toCatHom (CategoryTheory.Prod.fst A A).toCatHom
      (CategoryTheory.Prod.snd A A).toCatHom (eC A) (e₂C A) where
  composable := rfl
  e_fst := rfl
  e_snd := rfl
  e₂_fst := rfl
  e₂_snd := rfl
  ident := (identF A).toCatHom
  ident_dom := rfl
  ident_cod := rfl
  ident_cell := by ext x; rw [Cat.eqToHom_app]; exact (eqToHom_refl _ _).symm
  left := leftHom A
  left_fst := rfl
  left_snd := rfl
  comp := compHom A
  comp_dom := rfl
  comp_cod := rfl
  comp_cell := by
    ext F
    change F.map' 0 2 = 𝟙 _ ≫ F.map' 0 1 ≫ 𝟙 _ ≫ F.map' 1 2 ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact map'_comp F 0 1 2
  right := rightHom A
  right_fst := rfl
  right_snd := rfl
  adjLeft := fiberedAdjLeft A
  adjRight := fiberedAdjRight A

end General

/-- The arrow category `ℕ^𝟚 ↠ ℕ × ℕ` of the poset `ω`, an object of the strict slice of `Cat` over
`ℕ × ℕ`.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
def arrowOverNat : StrictSlice (sq ℕ) := arrowOver ℕ

/-- The functor `(−, id_dom(−)) : ℕ^𝟚 → ℕ^𝟚 ×_ℕ ℕ^𝟚`, a 1-cell of the strict slice over `ℕ × ℕ`
(Riehl–Verity, Example 3.6.13, `A = ω`).
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
def leftHomNat : StrictSlice.Hom (arrowOver ℕ) (pairsOver ℕ) := leftHom ℕ

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘` for `A = ω`, a 2-cell of the strict
slice over `ℕ × ℕ` (Riehl–Verity, Example 3.6.13).
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
def unitLeftNat : StrictSlice.Hom₂ (x := arrowOver ℕ) (y := arrowOver ℕ)
    (𝟙 (arrowOver ℕ) : arrowOver ℕ ⟶ arrowOver ℕ)
    (leftHom ℕ ≫ compHom ℕ : arrowOver ℕ ⟶ arrowOver ℕ) :=
  unitLeft ℕ

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘` for `A = ω`, a 2-cell of the strict
slice over `ℕ × ℕ` whose middle component `f = F.map' 0 1` is not an identity (Riehl–Verity,
Example 3.6.13).
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
def counitLeftNat : StrictSlice.Hom₂ (x := pairsOver ℕ) (y := pairsOver ℕ)
    (compHom ℕ ≫ leftHom ℕ : pairsOver ℕ ⟶ pairsOver ℕ)
    (𝟙 (pairsOver ℕ) : pairsOver ℕ ⟶ pairsOver ℕ) :=
  counitLeft ℕ

/-- The fibered adjunction `(−, id_dom(−)) ⊣_{ℕ×ℕ} ∘` between the isofibrations `ℕ^𝟚 ↠ ℕ × ℕ` and
`ℕ^𝟚 ×_ℕ ℕ^𝟚 ↠ ℕ × ℕ` (Riehl–Verity, Example 3.6.13, `A = ω`).
Catalogue: ht-def-fibered-adjunction. -/
def fiberedAdjLeftNat : FiberedAdjunction (leftHom ℕ) (compHom ℕ) := fiberedAdjLeft ℕ

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `ℕ × ℕ` for the poset
`ω` (Riehl–Verity, Example 3.6.13, `A = ω`).
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor.
-/
def compositionFiberedAdjointsNat :
    CompositionFiberedAdjoints (domF ℕ).toCatHom (codF ℕ).toCatHom (κF ℕ).toCatHom₂
      (π₁F ℕ).toCatHom (π₂F ℕ).toCatHom (CategoryTheory.Prod.fst ℕ ℕ).toCatHom
      (CategoryTheory.Prod.snd ℕ ℕ).toCatHom (eC ℕ) (e₂C ℕ) :=
  compositionFiberedAdjoints ℕ

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Representation
