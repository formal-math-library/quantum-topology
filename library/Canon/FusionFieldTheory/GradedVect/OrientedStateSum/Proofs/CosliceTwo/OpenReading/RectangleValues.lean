/-
The values of a diagram of pairs at the rectangles of a triangle, as a simplicial diagram.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalJoins
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Values at rectangles

A rectangle of a triangle is a simplex of the join of its two sides, the lower side first.  So
restricting a simplicial diagram along the join gives a diagram of pairs, and this restriction has
a right adjoint, the values of a diagram of pairs at the rectangles.  A family of these values is a
natural family of values at the rectangles, the values of a fibrant diagram are fibrant, and
homotopic maps of pairs have homotopic transposes.  Surfaces and lines have values at their
rectangles along any map out of their diagrams of pairs.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.rectangles`: a simplicial diagram as a diagram of pairs.
* `FusionFieldTheory.CosliceTwo.values`: **the values at rectangles**, with
  `FusionFieldTheory.CosliceTwo.rectangleValues`.
* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_values`: **they are fibrant.**
* `FusionFieldTheory.CosliceTwo.sameClass_toValues`: transposition keeps classes.
* `FusionFieldTheory.CosliceTwo.surfaceValues`, `lineValues`: surfaces and lines as values.
* `FusionFieldTheory.CosliceTwo.sameClass_surfaceValues`: **values read in the base.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The join of two indices, the second below the first. -/
abbrev joinIndex (a b : SimplexCategory) : SimplexCategory := ⦋b.len + 1 + a.len⦌

variable {n a b : SimplexCategory}

/-- The simplex of a rectangle. -/
def joinDesc (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) : joinIndex a b ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun z ↦ Fin.addCases (motive := fun _ ↦ Fin (n.len + 1)) g.toOrderHom f.toOrderHom
        (show Fin (b.len + 1 + (a.len + 1)) from z), fun z z' hz ↦ by
      revert hz
      change (show Fin (b.len + 1 + (a.len + 1)) from z) ≤ z' → _
      generalize (show Fin (b.len + 1 + (a.len + 1)) from z) = y
      generalize (show Fin (b.len + 1 + (a.len + 1)) from z') = y'
      intro hy
      induction y using Fin.addCases with
      | left x =>
        induction y' using Fin.addCases with
        | left x' => simpa using g.toOrderHom.monotone (show x ≤ x' from hy)
        | right x' => simpa using h x x'
      | right x =>
        induction y' using Fin.addCases with
        | left x' => exact absurd hy (by simp [Fin.le_def]; omega)
        | right x' =>
          simpa using f.toOrderHom.monotone (show x ≤ x' from
            Nat.le_of_add_le_add_left (show b.len + 1 + x.val ≤ b.len + 1 + x'.val from hy))⟩

/-- The lower side of the join. -/
def lowerSide (a b : SimplexCategory) : b ⟶ joinIndex a b :=
  SimplexCategory.Hom.mk ⟨fun x ↦ (show Fin (b.len + 1 + a.len + 1) from
    Fin.castAdd (a.len + 1) x), fun _ _ h ↦ h⟩

/-- The upper side of the join. -/
def upperSide (a b : SimplexCategory) : a ⟶ joinIndex a b :=
  SimplexCategory.Hom.mk ⟨fun x ↦ (show Fin (b.len + 1 + a.len + 1) from
    Fin.natAdd (b.len + 1) x), fun _ _ h ↦ Nat.add_le_add_left h _⟩

/-- The sides of the join are below. -/
theorem isBelow_sides (a b : SimplexCategory) : IsBelow (upperSide a b) (lowerSide a b) :=
  fun x _ ↦ le_trans x.2.le (Nat.le_add_right _ _)

/-- The lower side of the simplex of a rectangle. -/
theorem lowerSide_joinDesc (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    lowerSide a b ≫ joinDesc f g h = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    show Fin.addCases (motive := fun _ ↦ Fin (n.len + 1)) g.toOrderHom f.toOrderHom
      (Fin.castAdd (a.len + 1) x) = _ from Fin.addCases_left x))

/-- The upper side of the simplex of a rectangle. -/
theorem upperSide_joinDesc (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    upperSide a b ≫ joinDesc f g h = f :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    show Fin.addCases (motive := fun _ ↦ Fin (n.len + 1)) g.toOrderHom f.toOrderHom
      (Fin.natAdd (b.len + 1) x) = _ from Fin.addCases_right x))

/-- Maps out of the join are determined by the sides. -/
theorem joinIndex_hom_ext {u v : joinIndex a b ⟶ n} (hl : lowerSide a b ≫ u = lowerSide a b ≫ v)
    (hu : upperSide a b ≫ u = upperSide a b ≫ v) : u = v :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z ↦ by
    change Fin (b.len + 1 + (a.len + 1)) at z
    induction z using Fin.addCases with
    | left x => exact congrArg (fun t ↦ t.toOrderHom x) hl
    | right x => exact congrArg (fun t ↦ t.toOrderHom x) hu))

/-- The simplex of a rectangle followed by a map. -/
theorem joinDesc_comp {n' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (d : n ⟶ n') : joinDesc f g h ≫ d = joinDesc (f ≫ d) (g ≫ d) (h.postcomp d) :=
  joinIndex_hom_ext (by rw [← Category.assoc, lowerSide_joinDesc, lowerSide_joinDesc])
    (by rw [← Category.assoc, upperSide_joinDesc, upperSide_joinDesc])

/-- The join of maps. -/
def joinMap {a' b' : SimplexCategory} (s : a' ⟶ a) (t : b' ⟶ b) : joinIndex a' b' ⟶ joinIndex a b :=
  joinDesc (s ≫ upperSide a b) (t ≫ lowerSide a b) ((isBelow_sides a b).precomp s t)

/-- The simplex of a smaller rectangle. -/
theorem joinMap_joinDesc {a' b' : SimplexCategory} (s : a' ⟶ a) (t : b' ⟶ b) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    joinMap s t ≫ joinDesc f g h = joinDesc (s ≫ f) (t ≫ g) (h.precomp s t) :=
  joinIndex_hom_ext
    (by rw [joinMap, ← Category.assoc, lowerSide_joinDesc, lowerSide_joinDesc, Category.assoc,
      lowerSide_joinDesc])
    (by rw [joinMap, ← Category.assoc, upperSide_joinDesc, upperSide_joinDesc, Category.assoc,
      upperSide_joinDesc])

/-- **The join**, as a functor on pairs. -/
def joinFunctor : (Fin 2 → SimplexCategory) ⥤ SimplexCategory where
  obj K := joinIndex (K 0) (K 1)
  map {_ _} φ := joinMap (φ 0) (φ 1)
  map_id K := joinIndex_hom_ext
    (by rw [joinMap, lowerSide_joinDesc]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [joinMap, upperSide_joinDesc]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp φ ψ := joinIndex_hom_ext
    (by
      change _ ≫ joinMap (φ 0 ≫ ψ 0) (φ 1 ≫ ψ 1) = _ ≫ joinMap (φ 0) (φ 1) ≫ joinMap (ψ 0) (ψ 1)
      simp only [joinMap, ← Category.assoc, lowerSide_joinDesc]
      simp only [Category.assoc, lowerSide_joinDesc])
    (by
      change _ ≫ joinMap (φ 0 ≫ ψ 0) (φ 1 ≫ ψ 1) = _ ≫ joinMap (φ 0) (φ 1) ≫ joinMap (ψ 0) (ψ 1)
      simp only [joinMap, ← Category.assoc, upperSide_joinDesc]
      simp only [Category.assoc, upperSide_joinDesc])

/-- A simplicial diagram at the rectangles, as a diagram of pairs. -/
abbrev rectangles (A : SimplexCategoryᵒᵖ ⥤ SSet.{0}) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  joinFunctor.op ⋙ A

/-- The maps of diagrams at the rectangles. -/
abbrev rectanglesMap {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (φ : A ⟶ B) :
    rectangles A ⟶ rectangles B :=
  Functor.whiskerLeft joinFunctor.op φ

variable (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- **The values of a diagram of pairs at the rectangles**, as a simplicial diagram. -/
def values : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  joinFunctor.op.ran.obj Y

/-- The values of values. -/
def valuesEval : rectangles (values Y) ⟶ Y :=
  (joinFunctor.op.ranAdjunction SSet.{0}).counit.app Y

variable {Y} {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- The map to values of a map out of the rectangles. -/
def toValues (φ : rectangles A ⟶ Y) : A ⟶ values Y :=
  (joinFunctor.op.ranAdjunction SSet.{0}).homEquiv A Y φ

/-- Its values are the map. -/
theorem rectanglesMap_toValues (φ : rectangles A ⟶ Y) :
    rectanglesMap (toValues φ) ≫ valuesEval Y = φ :=
  ((joinFunctor.op.ranAdjunction SSet.{0}).homEquiv_counit A Y (toValues φ)).symm.trans
    (Equiv.symm_apply_apply _ φ)

/-- Maps to values are determined by their values. -/
theorem values_hom_ext {u v : A ⟶ values Y}
    (h : rectanglesMap u ≫ valuesEval Y = rectanglesMap v ≫ valuesEval Y) : u = v :=
  ((joinFunctor.op.ranAdjunction SSet.{0}).homEquiv A Y).symm.injective
    (((joinFunctor.op.ranAdjunction SSet.{0}).homEquiv_counit A Y u).trans
      (h.trans ((joinFunctor.op.ranAdjunction SSet.{0}).homEquiv_counit A Y v).symm))

/-- Transposition is natural in the source. -/
theorem comp_toValues (u : B ⟶ A) (φ : rectangles A ⟶ Y) :
    u ≫ toValues φ = toValues (rectanglesMap u ≫ φ) :=
  values_hom_ext (by
    rw [rectanglesMap_toValues, rectanglesMap, Functor.whiskerLeft_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (rectanglesMap_toValues φ))

variable {W : SSet.{0}}

/-- **A family of values as values at the rectangles.** -/
def rectangleValues (x : W ⟶ (values Y).obj (op n)) : RectangleMaps Y W n where
  map {a b} f g h :=
    x ≫ (values Y).map (joinDesc f g h).op ≫ (valuesEval Y).app (op (pairIndex a b))
  map_map {a b a' b'} f g h s t := by
    simp only [Category.assoc]
    refine congrArg (x ≫ ·) ((congrArg (_ ≫ ·)
      ((valuesEval Y).naturality (pairHom s t).op).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
    exact ((values Y).map_comp _ _).symm.trans (congrArg (fun u ↦ (values Y).map u)
      (congrArg Quiver.Hom.op (joinMap_joinDesc s t f g h)))

/-- The values of a face are those after the map of simplices. -/
theorem rectangleValues_comap {m : SimplexCategory} (d : m ⟶ n) (x : W ⟶ (values Y).obj (op n))
    (f : a ⟶ m) (g : b ⟶ m) (h : IsBelow f g) :
    (rectangleValues x).map (f ≫ d) (g ≫ d) (h.postcomp d) =
      (rectangleValues (x ≫ (values Y).map d.op)).map f g h := by
  refine congrArg (x ≫ ·) ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)) |>.trans
    (Category.assoc _ _ _).symm
  exact (congrArg (fun u ↦ (values Y).map u.op) (joinDesc_comp f g h d).symm).trans
    ((values Y).map_comp _ _)

/-- The values of a transpose are the values of the map at the restricted member. -/
theorem rectangleValues_toValues (φ : rectangles A ⟶ Y) (x : W ⟶ A.obj (op n)) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    (rectangleValues (x ≫ (toValues φ).app (op n))).map f g h =
      x ≫ A.map (joinDesc f g h).op ≫ φ.app (op (pairIndex a b)) := by
  simp only [rectangleValues, Category.assoc]
  refine congrArg (x ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((toValues φ).naturality (joinDesc f g h).op).symm).trans ((Category.assoc _ _ _).trans ?_)))
  exact congrArg (_ ≫ ·) (NatTrans.congr_app (rectanglesMap_toValues φ) (op (pairIndex a b)))

/-- **The values of a fibrant diagram are fibrant.** -/
theorem isInjectivelyFibrant_values (hY : Canon.IsInjectivelyFibrant Y) :
    Canon.IsInjectivelyFibrant (values Y) := fun P Q i _ hw u ↦ by
  have : ∀ K, Mono ((rectanglesMap i).app K) := fun K ↦ inferInstanceAs (Mono (i.app _))
  obtain ⟨v, hv⟩ := hY (rectanglesMap i) (NatTrans.mono_of_mono_app _) (fun K ↦ hw _)
    (rectanglesMap u ≫ valuesEval Y)
  refine ⟨toValues v, ?_⟩
  rw [comp_toValues, hv]
  exact values_hom_ext (rectanglesMap_toValues _)

/-- **Transposition keeps classes.** -/
theorem sameClass_toValues (hY : Canon.IsInjectivelyFibrant Y) {φ ψ : rectangles A ⟶ Y}
    (h : SameClass φ ψ) : SameClass (toValues φ) (toValues ψ) := by
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hY h
  let i : Fin 2 → (A ⟶ A ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{0})) := fun v ↦
    { app := fun j ↦ CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
      naturality := fun j j' u ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by simp [SSet.comp_const]) }
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy
    (toValues (A := A ⋙ MonoidalCategory.tensorRight Δ[1]) H)
    (fun j ↦ NatTrans.congr_app (?_ : i 0 ≫ _ = toValues φ) j)
    fun j ↦ NatTrans.congr_app (?_ : i 1 ≫ _ = toValues ψ) j
  · rw [comp_toValues]
    exact congrArg toValues (NatTrans.ext (funext fun K ↦ h₀ K))
  · rw [comp_toValues]
    exact congrArg toValues (NatTrans.ext (funext fun K ↦ h₁ K))

/-- The ends of the values of a fibrant simplicial diagram are a Kan fibration. -/
theorem fibration_valueEnds {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (hR : Canon.IsInjectivelyFibrant R) : Fibration (valueEnds R) := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  rw [valueEnds, e₀, e₁]
  exact Canon.SimplicialSpace.fibration_ends hR

section Restrictions

/-- A pair is the pair of its entries. -/
def etaHom (K : Fin 2 → SimplexCategory) : K ⟶ pairIndex (K 0) (K 1)
  := fun i ↦ eqToHom (by fin_cases i <;> rfl)

variable {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (res : ∀ n, RectangleMaps F (A.obj (op n)) n)
  (hres : ∀ {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n')
    (h : IsBelow f g),
    A.map d.op ≫ (res n').map f g h = (res n).map (f ≫ d) (g ≫ d) (h.postcomp d))

/-- Natural restrictions to rectangles, as a map out of the rectangles. -/
def restrictPairs : rectangles A ⟶ F where
  app K := (res (joinIndex (K.unop 0) (K.unop 1))).map (upperSide (K.unop 0) (K.unop 1))
    (lowerSide (K.unop 0) (K.unop 1)) (isBelow_sides _ _) ≫ F.map (etaHom K.unop).op
  naturality K K' u := by
    have he : u.unop ≫ etaHom K.unop = etaHom K'.unop ≫ pairHom (u.unop 0) (u.unop 1) := by
      funext i
      fin_cases i
      · exact (Category.comp_id (u.unop 0)).trans (Category.id_comp (u.unop 0)).symm
      · exact (Category.comp_id (u.unop 1)).trans (Category.id_comp (u.unop 1)).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((hres _ _ _ _).trans
      ((RectangleMaps.map_congr _
        (upperSide_joinDesc _ _ ((isBelow_sides (K.unop 0) (K.unop 1)).precomp _ _))
        (lowerSide_joinDesc _ _ ((isBelow_sides (K.unop 0) (K.unop 1)).precomp _ _)) _ _).trans
        ((res _).map_map _ _ (isBelow_sides _ _) (u.unop 0) (u.unop 1)).symm)))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact congrArg F.map (Quiver.Hom.unop_inj he.symm)

/-- **The values of transposed restrictions are the restrictions.** -/
theorem rectangleValues_restrictPairs (ψ : F ⟶ Y) (x : W ⟶ A.obj (op n)) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (rectangleValues (x ≫ (toValues (restrictPairs res hres ≫ ψ)).app (op n))).map f g h =
      (((res n).precomp x).postcomp ψ).map f g h := by
  refine (rectangleValues_toValues _ x f g h).trans (Eq.trans (congrArg (x ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.app _) ?_)
  have e : etaHom (pairIndex a b) = 𝟙 _ := by
    funext i
    fin_cases i <;> rfl
  refine ((congrArg (fun t ↦ _ ≫ _ ≫ t) ((congrArg (fun t : pairIndex a b ⟶ pairIndex a b ↦
    F.map t.op) e).trans (F.map_id _))).trans (congrArg (_ ≫ ·) (Category.comp_id _))).trans ?_
  exact (hres _ _ _ _).trans
    (RectangleMaps.map_congr _ (upperSide_joinDesc _ _ _) (lowerSide_joinDesc _ _ _) _ _)

/-- Maps carrying natural restrictions to others. -/
theorem restrictPairs_comp {F' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (res' : ∀ n, RectangleMaps F' (B.obj (op n)) n)
    (hres' : ∀ {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n')
      (h : IsBelow f g),
      B.map d.op ≫ (res' n').map f g h = (res' n).map (f ≫ d) (g ≫ d) (h.postcomp d))
    (E : F ⟶ F') (Λ : A ⟶ B)
    (hΛ : ∀ (n : SimplexCategory) {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
      (h : IsBelow f g),
      (res n).map f g h ≫ E.app _ = Λ.app (op n) ≫ (res' n).map f g h) :
    restrictPairs res hres ≫ E = rectanglesMap Λ ≫ restrictPairs res' hres' :=
  NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (E.naturality _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hΛ _ _ _ (isBelow_sides _ _))).trans (Category.assoc _ _ _)))))

end Restrictions

section Surfaces

variable {Z : Canon.GammaSpace.{0} 3}

/-- The rectangles of surfaces are natural in the length. -/
theorem map_surfaceMaps {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n') (h : IsBelow f g) :
    (surfaces Z m z).map d.op ≫ (surfaceMaps (𝟙 _)).map f g h =
      (surfaceMaps (𝟙 ((surfaces Z m z).obj (op n)))).map (f ≫ d) (g ≫ d) (h.postcomp d) :=
  (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((map_surfaceRestrict Z m z d f g h).trans (Category.id_comp _).symm)

/-- The rectangles of lines are natural in the length. -/
theorem map_lineMaps {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n') (h : IsBelow f g) :
    (lineDiagram (familyObjUnit T)).map d.op ≫ (lineMaps (𝟙 _)).map f g h =
      (lineMaps (𝟙 ((lineDiagram (familyObjUnit T)).obj (op n)))).map (f ≫ d) (g ≫ d)
        (h.postcomp d) :=
  (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((map_edgesRestrict (T := T) (lineHom d) f g h).trans (Category.id_comp _).symm)

/-- **Surfaces as values at the rectangles.** -/
def surfaceValues {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (w : endsDomain Z m (totalPoint Z m z) ⟶ Y) : surfaces Z m z ⟶ values Y :=
  toValues (restrictPairs (fun _ ↦ surfaceMaps (𝟙 _)) map_surfaceMaps ≫ w)

/-- Their values are those of the surfaces. -/
theorem rectangleValues_surfaceValues {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (w : endsDomain Z m (totalPoint Z m z) ⟶ Y) (x : W ⟶ (surfaces Z m z).obj (op n))
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (rectangleValues (x ≫ (surfaceValues w).app (op n))).map f g h =
      ((surfaceMaps x).postcomp w).map f g h :=
  (rectangleValues_restrictPairs _ map_surfaceMaps w x f g h).trans
    (congrArg (fun t ↦ (x ≫ t) ≫ w.app _) (Category.id_comp _))

/-- Lines of the base as values at the rectangles. -/
def lineValues {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (r : familyEdges (modelFamily T) ⟶ Y) : lineDiagram (familyObjUnit T) ⟶ values Y :=
  toValues (restrictPairs (fun _ ↦ lineMaps (𝟙 _)) map_lineMaps ≫ r)

/-- Surfaces read in lines have the values of those lines. -/
theorem surfaceValues_comp {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (E : endsDomain Z m (totalPoint Z m z) ⟶ familyEdges (modelFamily T))
    (Λ : surfaces Z m z ⟶ lineDiagram (familyObjUnit T))
    (hΛ : ∀ (n : SimplexCategory) {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
      (h : IsBelow f g),
      surfaceRestrict Z m z f g h ≫ E.app _ =
        linesApp Λ n ≫ edgesRestrict T (K := lineLevel n) f g h)
    (r : familyEdges (modelFamily T) ⟶ Y) : surfaceValues (E ≫ r) = Λ ≫ lineValues r := by
  refine Eq.trans (congrArg toValues ?_) (comp_toValues Λ _).symm
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ r) ?_) (Category.assoc _ _ _))
  refine restrictPairs_comp _ map_surfaceMaps _ map_lineMaps E Λ fun n _ _ f g h ↦ ?_
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((hΛ n f g h).trans ?_)
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).symm

variable (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **Surfaces read in the base** have the values of their lines. -/
theorem surfaceValues_endsBase (r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ Y) :
    surfaceValues (endsBase z₀ ≫ r) = baseLines z₀ ≫ lineValues r :=
  surfaceValues_comp (endsBase z₀) (baseLines z₀) (fun n _ _ f g h ↦
    (surfaceRestrict_endsBase z₀ f g h).trans
      (congrArg (· ≫ _) (baseLines_app z₀ n).symm)) r

/-- **Values read in the base.**  Maps to surfaces in one class among the lines of the base have
values in one class, for values in one class with those read in the base. -/
theorem sameClass_surfaceValues (hY : Canon.IsInjectivelyFibrant Y)
    {w : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ Y}
    {r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ Y}
    (hw : SameClass w (endsBase z₀ ≫ r)) {g g' : A ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    (h : SameClass (g ≫ baseLines z₀) (g' ≫ baseLines z₀)) :
    SameClass (g ≫ surfaceValues w) (g' ≫ surfaceValues w) := by
  have hs : SameClass (surfaceValues w) (surfaceValues (endsBase z₀ ≫ r)) :=
    sameClass_toValues hY (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hw)
  rw [surfaceValues_endsBase] at hs
  have hl := Canon.mapSpace.π₀_mk_ofHom_comp_right h (lineValues r)
  rw [Category.assoc, Category.assoc] at hl
  exact (Canon.mapSpace.π₀_mk_ofHom_comp_left g hs).trans
    (hl.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left g' hs).symm)

end Surfaces

end FusionFieldTheory.CosliceTwo
