import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The small category of generators of a diagram

Small families of objects in the values of a diagram of presentable linear categories give a small
full subcategory of the Grothendieck construction.  Inverting the arrows whose vertical part is
invertible gives the category on which the bicolimit of the diagram is presented.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}

/-- An object of the Grothendieck construction. -/
abbrev point (j : J) (x : (F.obj ⟨j⟩).carrier) : Fibres F :=
  { base := j, fiber := x }

/-- An arrow of the Grothendieck construction. -/
def arrow {i j : J} (f : i ⟶ j) {x : (F.obj ⟨i⟩).carrier} {y : (F.obj ⟨j⟩).carrier}
    (u : (push F f).obj x ⟶ y) : point i x ⟶ point j y :=
  { base := f, fiber := u }

/-- A vertical arrow of the Grothendieck construction. -/
def vert {j : J} {x y : (F.obj ⟨j⟩).carrier} (u : x ⟶ y) : point j x ⟶ point j y :=
  arrow (𝟙 j) ((pushId F j).hom.app x ≫ u)

theorem arrow_pushId (j : J) (x : (F.obj ⟨j⟩).carrier) :
    arrow (𝟙 j) ((pushId F j).hom.app x) = 𝟙 (point j x) :=
  Pseudofunctor.Grothendieck.Hom.ext _ _ rfl
    ((Category.id_comp _).trans (fibres_id_fiber F (point j x)).symm)

theorem vert_id {j : J} (x : (F.obj ⟨j⟩).carrier) : vert (𝟙 x) = 𝟙 (point j x) :=
  (congrArg (arrow (𝟙 j)) (Category.comp_id _)).trans (arrow_pushId j x)

theorem arrow_comp_arrow {i j l : J} (f : i ⟶ j) (g : j ⟶ l) {x : (F.obj ⟨i⟩).carrier}
    {y : (F.obj ⟨j⟩).carrier} {z : (F.obj ⟨l⟩).carrier} (u : (push F f).obj x ⟶ y)
    (v : (push F g).obj y ⟶ z) :
    arrow f u ≫ arrow g v =
      arrow (f ≫ g) ((pushComp F f g).hom.app x ≫ (push F g).map u ≫ v) :=
  Pseudofunctor.Grothendieck.Hom.ext _ _ rfl
    ((Category.id_comp _).trans (fibres_comp_fiber F (arrow f u) (arrow g v)))

theorem arrow_congr {i j : J} {f g : i ⟶ j} (h : f = g) {x : (F.obj ⟨i⟩).carrier}
    {y : (F.obj ⟨j⟩).carrier} (u : (push F f).obj x ⟶ y) :
    arrow f u = arrow g (eqToHom (by rw [h]) ≫ u) := by
  subst h
  simp

theorem arrow_injective {i j : J} {f : i ⟶ j} {x : (F.obj ⟨i⟩).carrier}
    {y : (F.obj ⟨j⟩).carrier} {u v : (push F f).obj x ⟶ y} (h : arrow f u = arrow f v) :
    u = v :=
  (Pseudofunctor.Grothendieck.Hom.congr h).trans (Category.id_comp _)

theorem arrow_comp_vert {i j : J} (f : i ⟶ j) {x : (F.obj ⟨i⟩).carrier}
    {y z : (F.obj ⟨j⟩).carrier} (u : (push F f).obj x ⟶ y) (v : y ⟶ z) :
    arrow f u ≫ vert v = arrow f (u ≫ v) := by
  have h : arrow f u ≫ 𝟙 _ = arrow f u := Category.comp_id _
  rw [← arrow_pushId, arrow_comp_arrow, arrow_congr (Category.comp_id f)] at h
  rw [vert, arrow_comp_arrow, arrow_congr (Category.comp_id f)]
  refine congrArg (arrow f) (Eq.trans ?_ (congrArg (· ≫ v) (arrow_injective h)))
  simp

theorem vert_comp_arrow {i j : J} (f : i ⟶ j) {x x' : (F.obj ⟨i⟩).carrier}
    {y : (F.obj ⟨j⟩).carrier} (u : x ⟶ x') (v : (push F f).obj x' ⟶ y) :
    vert u ≫ arrow f v = arrow f ((push F f).map u ≫ v) := by
  have h : 𝟙 _ ≫ arrow f ((push F f).map u ≫ v) = arrow f ((push F f).map u ≫ v) :=
    Category.id_comp _
  rw [← arrow_pushId, arrow_comp_arrow, arrow_congr (Category.id_comp f)] at h
  rw [vert, arrow_comp_arrow, arrow_congr (Category.id_comp f)]
  refine congrArg (arrow f) (Eq.trans ?_ (arrow_injective h))
  simp

theorem vert_comp {j : J} {x y z : (F.obj ⟨j⟩).carrier} (u : x ⟶ y) (v : y ⟶ z) :
    vert (u ≫ v) = vert u ≫ vert v := by
  rw [vert, vert, arrow_comp_vert, Category.assoc]

/-- The vertical part of the descent of a cocone. -/
theorem descend_map_vert {E : PresentableLinearCategory.{w, w, w + 1} k}
    (τ : F ⟶ constPseudofunctor _ E) {j : J} {x y : (F.obj ⟨j⟩).carrier} (u : x ⟶ y) :
    (descend τ).map (vert u) = (τ.app ⟨j⟩).functor.map u := by
  show (natIso τ (𝟙 j)).inv.app x ≫
    (τ.app ⟨j⟩).functor.map ((pushId F j).hom.app x ≫ u) = _
  rw [Functor.map_comp, ← natIso_id, Iso.inv_hom_id_app_assoc]

section

variable {B : J → Type w} (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier)

/-- The chosen objects in one value of the diagram, as a full subcategory. -/
abbrev Gen (j : J) : Type w :=
  InducedCategory (F.obj ⟨j⟩).carrier (obj j)

/-- The chosen objects of all values, as a full subcategory of the Grothendieck construction. -/
abbrev Total : Type w :=
  InducedCategory (Fibres F) fun p : Σ j, B j => point p.1 (obj p.1 p.2)

/-- A chosen object in the category of all of them. -/
abbrev totalPoint (j : J) (b : B j) : Total obj := Sigma.mk j b

/-- An arrow between chosen objects. -/
def totalArrow {i j : J} (f : i ⟶ j) {b : B i} {c : B j}
    (u : (push F f).obj (obj i b) ⟶ obj j c) : totalPoint obj i b ⟶ totalPoint obj j c :=
  InducedCategory.homMk (arrow f u)

theorem exists_totalArrow {p q : Total obj} (g : p ⟶ q) :
    ∃ (f : p.1 ⟶ q.1) (u : (push F f).obj (obj p.1 p.2) ⟶ obj q.1 q.2),
      g = totalArrow obj f u :=
  ⟨g.hom.base, g.hom.fiber, rfl⟩

/-- The arrows whose vertical part is invertible. -/
def cocartesian : MorphismProperty (Total obj) := fun _ _ g => IsIso g.hom.fiber

/-- The chosen objects of one value in those of all values. -/
def genTotal (j : J) : Gen obj j ⥤ Total obj where
  obj b := totalPoint obj j b
  map u := InducedCategory.homMk (vert u.hom)
  map_id b := InducedCategory.hom_ext (vert_id (obj j b))
  map_comp u v := InducedCategory.hom_ext (vert_comp u.hom v.hom)

theorem totalArrow_comp_genTotal_map {i j : J} (f : i ⟶ j) {b : B i} {c c' : Gen obj j}
    (u : (push F f).obj (obj i b) ⟶ obj j c) (v : c ⟶ c') :
    totalArrow obj f u ≫ (genTotal obj j).map v = totalArrow obj f (u ≫ v.hom) :=
  InducedCategory.hom_ext (arrow_comp_vert f u v.hom)

theorem genTotal_map_comp_totalArrow {i j : J} (f : i ⟶ j) {b b' : Gen obj i} {c : B j}
    (u : b ⟶ b') (v : (push F f).obj (obj i b') ⟶ obj j c) :
    (genTotal obj i).map u ≫ totalArrow obj f v = totalArrow obj f ((push F f).map u.hom ≫ v) :=
  InducedCategory.hom_ext (vert_comp_arrow f u.hom v)

theorem totalArrow_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) {b : B i} {c : B j} {d : B l}
    (u : (push F f).obj (obj i b) ⟶ obj j c) (v : (push F g).obj (obj j c) ⟶ obj l d) :
    totalArrow obj f u ≫ totalArrow obj g v =
      totalArrow obj (f ≫ g)
        ((pushComp F f g).hom.app (obj i b) ≫ (push F g).map u ≫ v) :=
  InducedCategory.hom_ext (arrow_comp_arrow f g u v)

theorem totalArrow_pushId (j : J) (b : B j) :
    totalArrow obj (𝟙 j) ((pushId F j).hom.app (obj j b)) = 𝟙 (totalPoint obj j b) :=
  InducedCategory.hom_ext (arrow_pushId j (obj j b))

theorem isIso_Q_totalArrow {i j : J} (f : i ⟶ j) {b : B i} {c : B j}
    (e : (push F f).obj (obj i b) ≅ obj j c) :
    IsIso ((cocartesian obj).Q.map (totalArrow obj f e.hom)) :=
  (cocartesian obj).Q_inverts _ e.isIso_hom

end

end FactorizationHomology.Bridge

end
