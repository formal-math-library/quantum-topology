import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelMaps
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveArrows
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveHoCat

/-!
# Spans of categories and of their nerves

Maps of simplicial categories restrict to the strings with given vertices, compatibly with the
spaces of arrows. Objects of a category over which three functors take given values give cells of a
space over which three maps do.

## Main definitions

* `FurtherProofs.CatC.stringsLift`: strings with given vertices along a map of simplicial
  categories.
* `FurtherProofs.CatC.stringsSpace`: strings with given vertices in the space of all strings.

## Main results

* `FurtherProofs.CatC.exists_span_chainNerve`, `FurtherProofs.CatC.exists_span_stringsLift`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open BraidedDualizability.BrTensModel.Universe (stringVertex restrictFunctor)

universe w

noncomputable section

namespace FurtherProofs.CatC

section Spans

variable {S E₁ E₂ E₃ : Cat.{w, w}} {Z Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : NUpleSimplicialSpace.{w} 1}

/-- Maps out of nerves that commute with a functor. -/
theorem comp_toHoCat_map {F : S ⟶ E₁} {u : chainNerve.obj S ⟶ Z} {v : chainNerve.obj E₁ ⟶ Z₁}
    {g : Z ⟶ Z₁} (h : u ≫ g = chainNerve.map F ≫ v) :
    F.toFunctor ⋙ toHoCat E₁ ⋙ hoCat.map v = (toHoCat S ⋙ hoCat.map u) ⋙ hoCat.map g := by
  rw [← Functor.assoc, ← toHoCat_comp_map, Functor.assoc, ← hoCat.map_comp, ← h, hoCat.map_comp]
  rfl

variable {f₁ : S ⟶ E₁} {f₂ : S ⟶ E₂} {f₃ : S ⟶ E₃} {g₁ : Z ⟶ Z₁} {g₂ : Z ⟶ Z₂} {g₃ : Z ⟶ Z₃}
  {I : Type*} {J : I → I → Type*} {F₁ : I → E₁} {F₂ : I → E₂} {F₃ : I → E₃}
  {m₁ : ∀ {p q : I}, J p q → (F₁ p ⟶ F₁ q)} {m₂ : ∀ {p q : I}, J p q → (F₂ p ⟶ F₂ q)}
  {m₃ : ∀ {p q : I}, J p q → (F₃ p ⟶ F₃ q)}

/-- Objects of a category over which three functors take given values, naturally, give objects of
a space over which three maps do, if the nerves of the four categories map to the spaces. -/
theorem exists_span_chainNerve (u : chainNerve.obj S ⟶ Z) (v₁ : chainNerve.obj E₁ ⟶ Z₁)
    (v₂ : chainNerve.obj E₂ ⟶ Z₂) (v₃ : chainNerve.obj E₃ ⟶ Z₃)
    (h₁ : u ≫ g₁ = chainNerve.map f₁ ≫ v₁) (h₂ : u ≫ g₂ = chainNerve.map f₂ ≫ v₂)
    (h₃ : u ≫ g₃ = chainNerve.map f₃ ≫ v₃)
    (h : ∃ (T : I → S) (a : ∀ p, f₁.toFunctor.obj (T p) ≅ F₁ p)
      (b : ∀ p, f₂.toFunctor.obj (T p) ≅ F₂ p) (c : ∀ p, f₃.toFunctor.obj (T p) ≅ F₃ p),
      ∀ {p q : I} (s : J p q), ∃ w : T p ⟶ T q,
        f₁.toFunctor.map w ≫ (a q).hom = (a p).hom ≫ m₁ s ∧
          f₂.toFunctor.map w ≫ (b q).hom = (b p).hom ≫ m₂ s ∧
            f₃.toFunctor.map w ≫ (c q).hom = (c p).hom ≫ m₃ s) :
    ∃ (t : I → Z.Obj)
      (a : ∀ p, (hoCat.map g₁).obj (hoCat.mk (t p)) ≅ hoCat.mk (objMap v₁ (chainVertex (F₁ p))))
      (b : ∀ p, (hoCat.map g₂).obj (hoCat.mk (t p)) ≅ hoCat.mk (objMap v₂ (chainVertex (F₂ p))))
      (c : ∀ p, (hoCat.map g₃).obj (hoCat.mk (t p)) ≅ hoCat.mk (objMap v₃ (chainVertex (F₃ p)))),
      ∀ {p q : I} (s : J p q), ∃ w : hoCat.mk (t p) ⟶ hoCat.mk (t q),
        (hoCat.map g₁).map w ≫ (a q).hom =
            (a p).hom ≫ hoCat.homMk (objMap (homSpaceMap v₁ _ _) (chainArrow (m₁ s))) ∧
          (hoCat.map g₂).map w ≫ (b q).hom =
              (b p).hom ≫ hoCat.homMk (objMap (homSpaceMap v₂ _ _) (chainArrow (m₂ s))) ∧
            (hoCat.map g₃).map w ≫ (c q).hom =
              (c p).hom ≫ hoCat.homMk (objMap (homSpaceMap v₃ _ _) (chainArrow (m₃ s))) := by
  obtain ⟨T, h⟩ := h
  obtain ⟨a, b, c, key⟩ := exists_span_map (toHoCat S ⋙ hoCat.map u) (toHoCat E₁ ⋙ hoCat.map v₁)
    (toHoCat E₂ ⋙ hoCat.map v₂) (toHoCat E₃ ⋙ hoCat.map v₃) (comp_toHoCat_map h₁)
    (comp_toHoCat_map h₂) (comp_toHoCat_map h₃) h
  refine ⟨fun p => objMap u (chainVertex (T p)), a, b, c, fun s => ?_⟩
  obtain ⟨w, k₁, k₂, k₃⟩ := key s
  exact ⟨w, k₁.trans (congrArg _ (hoCat.map_map_homMk v₁ _)),
    k₂.trans (congrArg _ (hoCat.map_map_homMk v₂ _)),
    k₃.trans (congrArg _ (hoCat.map_map_homMk v₃ _))⟩

/-- The same when the nerves map to the spaces in two steps. -/
theorem exists_span_chainNerve_comp (u : chainNerve.obj S ⟶ Z) (v₁ : chainNerve.obj E₁ ⟶ Y₁)
    (v₂ : chainNerve.obj E₂ ⟶ Y₂) (v₃ : chainNerve.obj E₃ ⟶ Y₃) (r₁ : Y₁ ⟶ Z₁) (r₂ : Y₂ ⟶ Z₂)
    (r₃ : Y₃ ⟶ Z₃)
    (h₁ : u ≫ g₁ = chainNerve.map f₁ ≫ v₁ ≫ r₁) (h₂ : u ≫ g₂ = chainNerve.map f₂ ≫ v₂ ≫ r₂)
    (h₃ : u ≫ g₃ = chainNerve.map f₃ ≫ v₃ ≫ r₃)
    (h : ∃ (T : I → S) (a : ∀ p, f₁.toFunctor.obj (T p) ≅ F₁ p)
      (b : ∀ p, f₂.toFunctor.obj (T p) ≅ F₂ p) (c : ∀ p, f₃.toFunctor.obj (T p) ≅ F₃ p),
      ∀ {p q : I} (s : J p q), ∃ w : T p ⟶ T q,
        f₁.toFunctor.map w ≫ (a q).hom = (a p).hom ≫ m₁ s ∧
          f₂.toFunctor.map w ≫ (b q).hom = (b p).hom ≫ m₂ s ∧
            f₃.toFunctor.map w ≫ (c q).hom = (c p).hom ≫ m₃ s) :
    ∃ (t : I → Z.Obj)
      (a : ∀ p, (hoCat.map g₁).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap r₁ (objMap v₁ (chainVertex (F₁ p)))))
      (b : ∀ p, (hoCat.map g₂).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap r₂ (objMap v₂ (chainVertex (F₂ p)))))
      (c : ∀ p, (hoCat.map g₃).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap r₃ (objMap v₃ (chainVertex (F₃ p))))),
      ∀ {p q : I} (s : J p q), ∃ w : hoCat.mk (t p) ⟶ hoCat.mk (t q),
        (hoCat.map g₁).map w ≫ (a q).hom = (a p).hom ≫ hoCat.homMk
            (objMap (homSpaceMap r₁ _ _) (objMap (homSpaceMap v₁ _ _) (chainArrow (m₁ s)))) ∧
          (hoCat.map g₂).map w ≫ (b q).hom = (b p).hom ≫ hoCat.homMk
              (objMap (homSpaceMap r₂ _ _) (objMap (homSpaceMap v₂ _ _) (chainArrow (m₂ s)))) ∧
            (hoCat.map g₃).map w ≫ (c q).hom = (c p).hom ≫ hoCat.homMk
              (objMap (homSpaceMap r₃ _ _) (objMap (homSpaceMap v₃ _ _) (chainArrow (m₃ s)))) := by
  obtain ⟨t, a, b, c, key⟩ := exists_span_chainNerve u (v₁ ≫ r₁) (v₂ ≫ r₂) (v₃ ≫ r₃) h₁ h₂ h₃ h
  have e {X Y Z : NUpleSimplicialSpace.{w} 1} (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X.Obj}
      (a : (X.homSpace x y).Obj) : objMap (homSpaceMap (f ≫ g) x y) a =
        objMap (homSpaceMap g _ _) (objMap (homSpaceMap f x y) a) :=
    congrArg (fun t => objMap t a) (homSpaceMap_comp f g x y)
  simp only [e] at key
  exact ⟨t, a, b, c, key⟩

end Spans

section Lift

variable {C C' : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}} (φ : C ⟶ C')

/-- The levels of the space of a simplicial category are natural. -/
theorem levelIso_map (b : SimplexCategoryᵒᵖ) :
    (levelIso C b).hom ≫ (curryMap (columnNerve.map φ)).app b =
      chainNerve.map (φ.app b) ≫ (levelIso C' b).hom := by
  ext K : 2
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  rfl

theorem forall_fin_two_eq {α β : Type*} {f : α → β} {x y : α} {x' y' : β} (h : f x = x')
    (h' : f y = y') : ∀ i, f (![x, y] i) = ![x', y'] i :=
  Fin.forall_fin_two.2 ⟨h, h'⟩

/-- Strings with given vertices along a map of simplicial categories. -/
def stringsLift {n : ℕ} {v : Fin (n + 1) → C.obj (op ⦋0⦌)} {v' : Fin (n + 1) → C'.obj (op ⦋0⦌)}
    (h : ∀ i, (φ.app (op ⦋0⦌)).toFunctor.obj (v i) = v' i) : Strings v ⥤ Strings v' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (φ.app (op ⦋n⦌)).toFunctor) fun s i => by
    refine Eq.trans ?_ ((congrArg (φ.app (op ⦋0⦌)).toFunctor.obj (s.property i)).trans (h i))
    exact congrArg (fun F => F.toFunctor.obj s.obj)
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).symm

/-- The strings with given vertices in the space of all strings of this length. -/
def stringsSpace {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌)) :
    chainNerve.obj (Cat.of (Strings v)) ⟶ (columnNerve.obj C).curry _⦋n⦌ :=
  chainNerve.map (stringsIncl v) ≫ (levelIso C (op ⦋n⦌)).hom

theorem stringsSpace_map (φ : C ⟶ C') {n : ℕ} {v : Fin (n + 1) → C.obj (op ⦋0⦌)}
    {v' : Fin (n + 1) → C'.obj (op ⦋0⦌)}
    (h : ∀ i, (φ.app (op ⦋0⦌)).toFunctor.obj (v i) = v' i) :
    stringsSpace v ≫ (curryMap (columnNerve.map φ)).app (op ⦋n⦌) =
      chainNerve.map (stringsLift φ h).toCatHom ≫ stringsSpace v' := by
  rw [stringsSpace, Category.assoc, levelIso_map, stringsSpace, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

variable {φ₁ φ₂ φ₃ : C ⟶ C'} {n : ℕ} {v : Fin (n + 1) → C.obj (op ⦋0⦌)}
  {v₁ v₂ v₃ : Fin (n + 1) → C'.obj (op ⦋0⦌)} {I : Type*} {J : I → I → Type*}
  {F₁ : I → Strings v₁} {F₂ : I → Strings v₂} {F₃ : I → Strings v₃}
  {m₁ : ∀ {p q : I}, J p q → (F₁ p ⟶ F₁ q)} {m₂ : ∀ {p q : I}, J p q → (F₂ p ⟶ F₂ q)}
  {m₃ : ∀ {p q : I}, J p q → (F₃ p ⟶ F₃ q)}

/-- Strings over which three maps take given values are strings with given vertices. -/
theorem exists_span_stringsLift (h₁ : ∀ i, (φ₁.app (op ⦋0⦌)).toFunctor.obj (v i) = v₁ i)
    (h₂ : ∀ i, (φ₂.app (op ⦋0⦌)).toFunctor.obj (v i) = v₂ i)
    (h₃ : ∀ i, (φ₃.app (op ⦋0⦌)).toFunctor.obj (v i) = v₃ i)
    (h : ∃ (U : I → Strings v)
      (a : ∀ p, (φ₁.app (op ⦋n⦌)).toFunctor.obj (U p).obj ≅ (F₁ p).obj)
      (b : ∀ p, (φ₂.app (op ⦋n⦌)).toFunctor.obj (U p).obj ≅ (F₂ p).obj)
      (c : ∀ p, (φ₃.app (op ⦋n⦌)).toFunctor.obj (U p).obj ≅ (F₃ p).obj),
      ∀ {p q : I} (s : J p q), ∃ u : (U p).obj ⟶ (U q).obj,
        (φ₁.app (op ⦋n⦌)).toFunctor.map u ≫ (a q).hom = (a p).hom ≫ (m₁ s).hom ∧
          (φ₂.app (op ⦋n⦌)).toFunctor.map u ≫ (b q).hom = (b p).hom ≫ (m₂ s).hom ∧
            (φ₃.app (op ⦋n⦌)).toFunctor.map u ≫ (c q).hom = (c p).hom ≫ (m₃ s).hom) :
    ∃ (T : I → Strings v) (a : ∀ p, (stringsLift φ₁ h₁).obj (T p) ≅ F₁ p)
      (b : ∀ p, (stringsLift φ₂ h₂).obj (T p) ≅ F₂ p)
      (c : ∀ p, (stringsLift φ₃ h₃).obj (T p) ≅ F₃ p), ∀ {p q : I} (s : J p q), ∃ w : T p ⟶ T q,
        (stringsLift φ₁ h₁).map w ≫ (a q).hom = (a p).hom ≫ m₁ s ∧
          (stringsLift φ₂ h₂).map w ≫ (b q).hom = (b p).hom ≫ m₂ s ∧
            (stringsLift φ₃ h₃).map w ≫ (c q).hom = (c p).hom ≫ m₃ s := by
  obtain ⟨U, a, b, c, hs⟩ := h
  refine ⟨U, fun p => ObjectProperty.isoMk _ (a p), fun p => ObjectProperty.isoMk _ (b p),
    fun p => ObjectProperty.isoMk _ (c p), fun s => ?_⟩
  obtain ⟨u, k₁, k₂, k₃⟩ := hs s
  exact ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ k₁, ObjectProperty.hom_ext _ k₂,
    ObjectProperty.hom_ext _ k₃⟩

end Lift

end FurtherProofs.CatC
