/-
The data of a dicategory object in a concrete 2-category.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory

/-!
# The data of a dicategory object

A dicategory object has objects of cells in degrees zero, one and two, eight structure morphisms
and eighteen invertible 2-morphisms between composites of these. The coherence axioms are in
`Canon.FieldTheoryResults.Dicategory`.

Vertical composition puts its first argument on top: the target of the first is the source of the
second. Horizontal composition puts its first argument on the left. The fibre products are strict;
they exist as the relevant sources are isofibrations.

## Main definitions

* `FieldTheoryResults.Dicategory.Cells`: the objects of cells, their sources and targets.
* `FieldTheoryResults.Dicategory.Operations`: the eight structure morphisms.
* `FieldTheoryResults.Dicategory.VerticalTransformations`, `FieldTheoryResults.Dicategory.CompositionTransformations`,
  `FieldTheoryResults.Dicategory.AssociatorTransformations`: the first twelve structure 2-morphisms.
* `FieldTheoryResults.Dicategory.Transformations`: the eighteen structure 2-morphisms.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory

/-- A morphism is an identity of equal objects.

See more: standard textbooks -/
class IsEqToHom {C : Type*} [Category C] {x y : C} (f : x ⟶ y) : Prop where
  /-- The objects are equal and the morphism is their identity. -/
  exists_eq : ∃ h : x = y, f = eqToHom h

/-- Two morphisms are equal up to equalities of their ends. -/
def IsEqUpTo {C : Type*} [Category C] {x y x' y' : C} (f : x ⟶ y) (g : x' ⟶ y') : Prop :=
  ∃ (h : x = x') (h' : y' = y), f = eqToHom h ≫ g ≫ eqToHom h'

namespace ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {W X Y : K.Obj}

/-- The object value of a composite. -/
@[simp]
theorem comp_obj (f : W ⟶ X) (g : X ⟶ Y) (x : W.carrier) :
    (f ≫ g).toFunctor.obj x = g.toFunctor.obj (f.toFunctor.obj x) := rfl

/-- The value of equal morphisms at an object. -/
theorem Hom.congr_obj {f g : X ⟶ Y} (h : f = g) (x : X.carrier) :
    f.toFunctor.obj x = g.toFunctor.obj x := by rw [h]

end ConcreteTwoCategory

namespace Dicategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- The 0-data of a dicategory object: three objects of cells with sources and targets, the first
two being groupoid objects and the two pairs of source and target being fibrations.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.8
Convention: groupoid objects and fibrations are read on underlying categories, a fibration being a functor along which isomorphisms lift. -/
structure Cells (K : ConcreteTwoCategory.{u, v}) where
  /-- The object of 0-cells. -/
  C₀ : K.Obj
  /-- The object of 1-cells. -/
  C₁ : K.Obj
  /-- The object of 2-cells. -/
  C₂ : K.Obj
  /-- The source of a 1-cell. -/
  s₀ : C₁ ⟶ C₀
  /-- The target of a 1-cell. -/
  t₀ : C₁ ⟶ C₀
  /-- The source of a 2-cell. -/
  s₁ : C₂ ⟶ C₁
  /-- The target of a 2-cell. -/
  t₁ : C₂ ⟶ C₁
  /-- Source and target of a 2-cell have one source. -/
  target_source : t₁ ≫ s₀ = s₁ ≫ s₀
  /-- Source and target of a 2-cell have one target. -/
  target_target : t₁ ≫ t₀ = s₁ ≫ t₀
  /-- The 0-cells form a groupoid. -/
  isIso₀ : ∀ {a b : C₀.carrier} (f : a ⟶ b), IsIso f
  /-- The 1-cells form a groupoid. -/
  isIso₁ : ∀ {a b : C₁.carrier} (f : a ⟶ b), IsIso f
  /-- Source and target of 1-cells form a fibration. -/
  fibration₁ : ∀ (D : C₁.carrier) {a b : C₀.carrier} (φ : Hom.obj s₀ D ≅ a)
    (ψ : Hom.obj t₀ D ≅ b), ∃ (D' : C₁.carrier) (e : D ≅ D') (ha : Hom.obj s₀ D' = a)
      (hb : Hom.obj t₀ D' = b),
      Hom.map s₀ e.hom ≫ eqToHom ha = φ.hom ∧ Hom.map t₀ e.hom ≫ eqToHom hb = ψ.hom
  /-- Source and target of 2-cells form a fibration over the pairs of parallel 1-cells. -/
  fibration₂ : ∀ (h : C₂.carrier) {D E : C₁.carrier} (φ : Hom.obj s₁ h ≅ D)
    (ψ : Hom.obj t₁ h ≅ E), IsEqUpTo (Hom.map s₀ φ.hom) (Hom.map s₀ ψ.hom) →
      IsEqUpTo (Hom.map t₀ φ.hom) (Hom.map t₀ ψ.hom) →
      ∃ (h' : C₂.carrier) (e : h ≅ h') (hs : Hom.obj s₁ h' = D) (ht : Hom.obj t₁ h' = E),
        Hom.map s₁ e.hom ≫ eqToHom hs = φ.hom ∧ Hom.map t₁ e.hom ≫ eqToHom ht = ψ.hom

namespace Cells

variable (C : Cells K)

/-- The source of a 1-cell lifts isomorphisms. -/
instance : IsIsofibration C.s₀.toFunctor where
  exists_lift D a φ := by
    obtain ⟨D', e, ha, -, he, -⟩ := C.fibration₁ D φ (Iso.refl _)
    exact ⟨D', e, ha, he⟩

/-- The source of a 2-cell lifts isomorphisms. -/
instance : IsIsofibration C.s₁.toFunctor where
  exists_lift h D φ := by
    have es := Hom.congr_obj C.target_source h
    have et := Hom.congr_obj C.target_target h
    obtain ⟨E, ψ, ha, hb, hψs, hψt⟩ := C.fibration₁ (Hom.obj C.t₁ h)
      (eqToIso es ≪≫ C.s₀.toFunctor.mapIso φ) (eqToIso et ≪≫ C.t₀.toFunctor.mapIso φ)
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom] at hψs hψt
    obtain ⟨h', e, hs, -, he, -⟩ := C.fibration₂ h φ ψ
      ⟨es.symm, ha, by rw [hψs]; simp⟩ ⟨et.symm, hb, by rw [hψt]; simp⟩
    exact ⟨h', e, hs, he⟩

/-- The composable pairs of 1-cells. -/
abbrev H : K.Obj := pullback C.t₀ C.s₀

/-- The vertically composable pairs of 2-cells. -/
abbrev V : K.Obj := pullback C.t₁ C.s₁

/-- The pairs of a 2-cell and a 1-cell on its right. -/
abbrev R : K.Obj := pullback (C.t₁ ≫ C.t₀) C.s₀

/-- The pairs of a 1-cell and a 2-cell on its right. -/
abbrev L : K.Obj := pullback C.t₀ (C.s₁ ≫ C.s₀)

/-- The source pair of a 2-cell and a 1-cell. -/
def rSource : C.R ⟶ C.H :=
  lift (fst _ _ ≫ C.s₁) (snd _ _) (by
    rw [Category.assoc, ← C.target_target]; exact pullback_square _ _)

/-- The target pair of a 2-cell and a 1-cell. -/
def rTarget : C.R ⟶ C.H :=
  lift (fst _ _ ≫ C.t₁) (snd _ _) (by rw [Category.assoc]; exact pullback_square _ _)

/-- The source pair of a 1-cell and a 2-cell. -/
def lSource : C.L ⟶ C.H :=
  lift (fst _ _) (snd _ _ ≫ C.s₁) (by rw [Category.assoc]; exact pullback_square _ _)

/-- The target pair of a 1-cell and a 2-cell. -/
def lTarget : C.L ⟶ C.H :=
  lift (fst _ _) (snd _ _ ≫ C.t₁) (by
    rw [Category.assoc, C.target_source]; exact pullback_square _ _)

/-- The left 1-cell of a composable pair. -/
abbrev hLeft : C.H ⟶ C.C₁ := fst C.t₀ C.s₀

/-- The right 1-cell of a composable pair. -/
abbrev hRight : C.H ⟶ C.C₁ := snd C.t₀ C.s₀

/-- The upper 2-cell of a composable pair. -/
abbrev vUpper : C.V ⟶ C.C₂ := fst C.t₁ C.s₁

/-- The lower 2-cell of a composable pair. -/
abbrev vLower : C.V ⟶ C.C₂ := snd C.t₁ C.s₁

/-- A 1-cell with the identity of its source on its left. -/
def leftUnitPair (i : C.C₀ ⟶ C.C₁) (hi : i ≫ C.t₀ = 𝟙 C.C₀) : C.C₁ ⟶ C.H :=
  lift (C.s₀ ≫ i) (𝟙 C.C₁) (by simp [hi])

/-- A 1-cell with the identity of its target on its right. -/
def rightUnitPair (i : C.C₀ ⟶ C.C₁) (hi : i ≫ C.s₀ = 𝟙 C.C₀) : C.C₁ ⟶ C.H :=
  lift (𝟙 C.C₁) (C.t₀ ≫ i) (by simp [hi])

end Cells

/-- The 1-data of a dicategory object: identities, compositions, whiskers and the upper left and
right identities, compatible with sources and targets.

See more: bdh-conformal-nets-iv p.40
Convention: fibre products are strict, as they exist along isofibrations; vertical composition takes the upper cell first, horizontal composition the left one; the invertibility asked of the upper identities uses the 2-data and is stated in `Dicategory`. -/
structure Operations (K : ConcreteTwoCategory.{u, v}) extends Cells K where
  /-- The 1-cell identity. -/
  id₁ : C₀ ⟶ C₁
  /-- Its source. -/
  id₁_source : id₁ ≫ s₀ = 𝟙 C₀
  /-- Its target. -/
  id₁_target : id₁ ≫ t₀ = 𝟙 C₀
  /-- The horizontal composition. -/
  hcomp : toCells.H ⟶ C₁
  /-- Its source. -/
  hcomp_source : hcomp ≫ s₀ = toCells.hLeft ≫ s₀
  /-- Its target. -/
  hcomp_target : hcomp ≫ t₀ = toCells.hRight ≫ t₀
  /-- The 2-cell identity. -/
  id₂ : C₁ ⟶ C₂
  /-- Its source. -/
  id₂_source : id₂ ≫ s₁ = 𝟙 C₁
  /-- Its target. -/
  id₂_target : id₂ ≫ t₁ = 𝟙 C₁
  /-- The vertical composition. -/
  vcomp : toCells.V ⟶ C₂
  /-- Its source. -/
  vcomp_source : vcomp ≫ s₁ = toCells.vUpper ≫ s₁
  /-- Its target. -/
  vcomp_target : vcomp ≫ t₁ = toCells.vLower ≫ t₁
  /-- The right whisker of a 2-cell with a 1-cell. -/
  whiskerR : toCells.R ⟶ C₂
  /-- Its source. -/
  whiskerR_source : whiskerR ≫ s₁ = toCells.rSource ≫ hcomp
  /-- Its target. -/
  whiskerR_target : whiskerR ≫ t₁ = toCells.rTarget ≫ hcomp
  /-- The left whisker of a 1-cell with a 2-cell. -/
  whiskerL : toCells.L ⟶ C₂
  /-- Its source. -/
  whiskerL_source : whiskerL ≫ s₁ = toCells.lSource ≫ hcomp
  /-- Its target. -/
  whiskerL_target : whiskerL ≫ t₁ = toCells.lTarget ≫ hcomp
  /-- The upper left 2-cell identity. -/
  leftId : C₁ ⟶ C₂
  /-- Its source is the composite with an identity on the left. -/
  leftId_source : leftId ≫ s₁ =
    toCells.leftUnitPair id₁ id₁_target ≫ hcomp
  /-- Its target. -/
  leftId_target : leftId ≫ t₁ = 𝟙 C₁
  /-- The upper right 2-cell identity. -/
  rightId : C₁ ⟶ C₂
  /-- Its source is the composite with an identity on the right. -/
  rightId_source : rightId ≫ s₁ =
    toCells.rightUnitPair id₁ id₁_source ≫ hcomp
  /-- Its target. -/
  rightId_target : rightId ≫ t₁ = 𝟙 C₁

namespace Operations

variable (C : Operations K)

/-- The source of a 1-cell. -/
abbrev src₀ : C.C₁.carrier → C.C₀.carrier := C.s₀.toFunctor.obj

/-- The target of a 1-cell. -/
abbrev tgt₀ : C.C₁.carrier → C.C₀.carrier := C.t₀.toFunctor.obj

/-- The source of a 2-cell. -/
abbrev src₁ : C.C₂.carrier → C.C₁.carrier := C.s₁.toFunctor.obj

/-- The target of a 2-cell. -/
abbrev tgt₁ : C.C₂.carrier → C.C₁.carrier := C.t₁.toFunctor.obj

/-- The identity 1-cell of a 0-cell. -/
abbrev idCell₁ : C.C₀.carrier → C.C₁.carrier := C.id₁.toFunctor.obj

/-- The identity 2-cell of a 1-cell. -/
abbrev idCell₂ : C.C₁.carrier → C.C₂.carrier := C.id₂.toFunctor.obj

/-- The upper left identity of a 1-cell. -/
abbrev leftIdCell : C.C₁.carrier → C.C₂.carrier := C.leftId.toFunctor.obj

/-- The upper right identity of a 1-cell. -/
abbrev rightIdCell : C.C₁.carrier → C.C₂.carrier := C.rightId.toFunctor.obj

@[simp, grind =]
theorem src₀_tgt₁ (h : C.C₂.carrier) : C.src₀ (C.tgt₁ h) = C.src₀ (C.src₁ h) :=
  Hom.congr_obj C.target_source h

@[simp, grind =]
theorem tgt₀_tgt₁ (h : C.C₂.carrier) : C.tgt₀ (C.tgt₁ h) = C.tgt₀ (C.src₁ h) :=
  Hom.congr_obj C.target_target h

/-- The horizontal composite of two composable 1-cells, the first on the left. -/
abbrev compH (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) : C.C₁.carrier :=
  C.hcomp.toFunctor.obj ⟨D, E, e⟩

/-- The vertical composite of two composable 2-cells, the first on top. -/
abbrev compV (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) : C.C₂.carrier :=
  C.vcomp.toFunctor.obj ⟨h, k, e⟩

/-- The whisker of a 2-cell with a 1-cell on its right. -/
abbrev whR (h : C.C₂.carrier) (E : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) : C.C₂.carrier :=
  C.whiskerR.toFunctor.obj ⟨h, E, (C.tgt₀_tgt₁ h).trans e⟩

/-- The whisker of a 1-cell with a 2-cell on its right. -/
abbrev whL (D : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) : C.C₂.carrier :=
  C.whiskerL.toFunctor.obj ⟨D, k, e⟩

@[simp, grind =]
theorem src₀_idCell₁ (a : C.C₀.carrier) :
    C.src₀ (C.idCell₁ a) = a :=
  Hom.congr_obj C.id₁_source a

@[simp, grind =]
theorem tgt₀_idCell₁ (a : C.C₀.carrier) :
    C.tgt₀ (C.idCell₁ a) = a :=
  Hom.congr_obj C.id₁_target a

@[simp, grind =]
theorem src₁_idCell₂ (D : C.C₁.carrier) :
    C.src₁ (C.idCell₂ D) = D :=
  Hom.congr_obj C.id₂_source D

@[simp, grind =]
theorem tgt₁_idCell₂ (D : C.C₁.carrier) :
    C.tgt₁ (C.idCell₂ D) = D :=
  Hom.congr_obj C.id₂_target D

@[simp, grind =]
theorem src₀_compH (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    C.src₀ (C.compH D E e) = C.src₀ D :=
  Hom.congr_obj C.hcomp_source ⟨D, E, e⟩

@[simp, grind =]
theorem tgt₀_compH (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ (C.compH D E e) = C.tgt₀ E :=
  Hom.congr_obj C.hcomp_target ⟨D, E, e⟩

@[simp, grind =]
theorem src₁_compV (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) :
    C.src₁ (C.compV h k e) = C.src₁ h :=
  Hom.congr_obj C.vcomp_source ⟨h, k, e⟩

@[simp, grind =]
theorem tgt₁_compV (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) :
    C.tgt₁ (C.compV h k e) = C.tgt₁ k :=
  Hom.congr_obj C.vcomp_target ⟨h, k, e⟩

@[simp, grind =]
theorem src₁_whR (h : C.C₂.carrier) (E : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.src₁ (C.whR h E e) = C.compH (C.src₁ h) E e :=
  Hom.congr_obj C.whiskerR_source ⟨h, E, _⟩

@[simp, grind =]
theorem tgt₁_whR (h : C.C₂.carrier) (E : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.tgt₁ (C.whR h E e) = C.compH (C.tgt₁ h) E ((C.tgt₀_tgt₁ h).trans e) :=
  Hom.congr_obj C.whiskerR_target ⟨h, E, _⟩

@[simp, grind =]
theorem src₁_whL (D : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) :
    C.src₁ (C.whL D k e) = C.compH D (C.src₁ k) e :=
  Hom.congr_obj C.whiskerL_source ⟨D, k, _⟩

@[simp, grind =]
theorem tgt₁_whL (D : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) :
    C.tgt₁ (C.whL D k e) = C.compH D (C.tgt₁ k) (e.trans (C.src₀_tgt₁ k).symm) :=
  Hom.congr_obj C.whiskerL_target ⟨D, k, _⟩

@[simp, grind =]
theorem src₁_leftIdCell (D : C.C₁.carrier) :
    C.src₁ (C.leftIdCell D) = C.compH (C.idCell₁ (C.src₀ D)) D (Hom.congr_obj C.id₁_target _) :=
  Hom.congr_obj C.leftId_source D

@[simp, grind =]
theorem tgt₁_leftIdCell (D : C.C₁.carrier) :
    C.tgt₁ (C.leftIdCell D) = D :=
  Hom.congr_obj C.leftId_target D

@[simp, grind =]
theorem src₁_rightIdCell (D : C.C₁.carrier) :
    C.src₁ (C.rightIdCell D) = C.compH D (C.idCell₁ (C.tgt₀ D)) (Hom.congr_obj C.id₁_source _).symm
      :=
  Hom.congr_obj C.rightId_source D

@[simp, grind =]
theorem tgt₁_rightIdCell (D : C.C₁.carrier) :
    C.tgt₁ (C.rightIdCell D) = D :=
  Hom.congr_obj C.rightId_target D

attribute [reassoc] Operations.id₁_source Operations.id₁_target Operations.hcomp_source
  Operations.hcomp_target Operations.id₂_source Operations.id₂_target Operations.vcomp_source
  Operations.vcomp_target Operations.whiskerR_source Operations.whiskerR_target
  Operations.whiskerL_source Operations.whiskerL_target Operations.leftId_source
  Operations.leftId_target Operations.rightId_source Operations.rightId_target
  Cells.target_source Cells.target_target pullback_square

attribute [local simp] Operations.id₂_source_assoc Operations.id₂_target_assoc
  Operations.vcomp_source_assoc Operations.vcomp_target_assoc Operations.whiskerR_source_assoc
  Operations.whiskerR_target_assoc Operations.whiskerL_source_assoc
  Operations.whiskerL_target_assoc Operations.leftId_source_assoc Operations.rightId_source_assoc

attribute [local simp] Operations.id₁_source Operations.id₁_target Operations.hcomp_source
  Operations.hcomp_target Operations.id₂_source Operations.id₂_target Operations.vcomp_source
  Operations.vcomp_target Operations.leftId_target Operations.rightId_target Cells.rSource
  Cells.rTarget Cells.lSource Cells.lTarget Cells.leftUnitPair Cells.rightUnitPair pullback_square

/-- The triples of vertically composable 2-cells. -/
abbrev V₃ : K.Obj := pullback (snd C.t₁ C.s₁ ≫ C.t₁) C.s₁

/-- The vertically composable pairs of 2-cells with a 1-cell on their right. -/
abbrev RV : K.Obj := pullback (snd C.t₁ C.s₁ ≫ C.t₁ ≫ C.t₀) C.s₀

/-- The vertically composable pairs of 2-cells with a 1-cell on their left. -/
abbrev LV : K.Obj := pullback (snd C.t₀ (C.s₁ ≫ C.s₀) ≫ C.t₁) C.s₁

/-- The horizontally composable pairs of 2-cells. -/
abbrev HH : K.Obj := pullback (C.t₁ ≫ C.t₀) (C.s₁ ≫ C.s₀)

/-- A 2-cell with two 1-cells on its right. -/
abbrev RR : K.Obj := pullback (snd (C.t₁ ≫ C.t₀) C.s₀ ≫ C.t₀) C.s₀

/-- A 2-cell with two 1-cells on its left. -/
abbrev LL : K.Obj := pullback (snd C.t₀ C.s₀ ≫ C.t₀) (C.s₁ ≫ C.s₀)

/-- A 2-cell between two 1-cells. -/
abbrev LR : K.Obj := pullback (snd C.t₀ (C.s₁ ≫ C.s₀) ≫ C.t₁ ≫ C.t₀) C.s₀

/-- The triples of composable 1-cells. -/
abbrev H₃ : K.Obj := pullback (snd C.t₀ C.s₀ ≫ C.t₀) C.s₀

/-- The upper 2-cell of a pair matches the 1-cell on its right. -/
theorem rvUpper_w :
    (fst (snd C.t₁ C.s₁ ≫ C.t₁ ≫ C.t₀) C.s₀ ≫ fst C.t₁ C.s₁) ≫ C.t₁ ≫ C.t₀ =
      snd _ _ ≫ C.s₀ := by
  rw [← pullback_square, Category.assoc, ← Category.assoc (fst C.t₁ C.s₁), pullback_square,
    Category.assoc, ← C.target_target]

/-- The lower 2-cell of a pair matches the 1-cell on its left. -/
theorem lvLower_w :
    (fst (snd C.t₀ (C.s₁ ≫ C.s₀) ≫ C.t₁) C.s₁ ≫ fst C.t₀ (C.s₁ ≫ C.s₀)) ≫ C.t₀ =
      snd _ _ ≫ C.s₁ ≫ C.s₀ := by
  have h := congrArg (· ≫ C.s₀)
    (pullback_square (snd C.t₀ (C.s₁ ≫ C.s₀) ≫ C.t₁) C.s₁)
  simp only [Category.assoc, C.target_source] at h
  rw [Category.assoc, pullback_square, h]

/-- The source of the left 2-cell matches the right one. -/
theorem hhLeft_w :
    (fst (C.t₁ ≫ C.t₀) (C.s₁ ≫ C.s₀) ≫ C.s₁) ≫ C.t₀ = snd _ _ ≫ C.s₁ ≫ C.s₀ := by
  rw [Category.assoc, ← C.target_target, pullback_square]

/-- The left 2-cell matches the target of the right one. -/
theorem hhRight_w :
    fst (C.t₁ ≫ C.t₀) (C.s₁ ≫ C.s₀) ≫ C.t₁ ≫ C.t₀ = (snd _ _ ≫ C.t₁) ≫ C.s₀ := by
  rw [Category.assoc, C.target_source, pullback_square]

/-- The source of the upper 2-cell of a pair matches the 1-cell on its right. -/
theorem tgt₀_upper (x : C.RV.carrier) : C.tgt₀ (C.src₁ x.fst.fst) = C.src₀ x.snd := by
  have h : C.tgt₀ (C.tgt₁ x.fst.snd) = C.src₀ x.snd := x.eq
  have h' : C.tgt₁ x.fst.fst = C.src₁ x.fst.snd := x.fst.eq
  grind

/-- A 2-cell with an identity on top. -/
def topIdSrc : C.C₂ ⟶ C.C₂ :=
  lift (C.s₁ ≫ C.id₂) (𝟙 _) (by simp) ≫ C.vcomp

/-- A 2-cell with an identity below. -/
def bottomIdSrc : C.C₂ ⟶ C.C₂ :=
  lift (𝟙 _) (C.t₁ ≫ C.id₂) (by simp) ≫ C.vcomp

/-- The composite of three 2-cells, upper two first. -/
def vassocSrc : C.V₃ ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.vcomp) (snd _ _) (by simp) ≫ C.vcomp

/-- The composite of three 2-cells, lower two first. -/
def vassocTgt : C.V₃ ⟶ C.C₂ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.vcomp) (by simp) ≫ C.vcomp

/-- An identity 2-cell whiskered on the right. -/
def expandRSrc : C.H ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.id₂) (snd _ _) (by simp) ≫ C.whiskerR

/-- An identity 2-cell whiskered on the left. -/
def expandLSrc : C.H ⟶ C.C₂ :=
  lift (fst _ _) (snd _ _ ≫ C.id₂) (by simp) ≫ C.whiskerL

/-- A vertical composite whiskered on the right. -/
def dewhiskerRSrc : C.RV ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.vcomp) (snd _ _) (by simp) ≫ C.whiskerR

/-- The composite of two 2-cells whiskered on the right. -/
def dewhiskerRTgt : C.RV ⟶ C.C₂ :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) C.rvUpper_w ≫ C.whiskerR)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.whiskerR)
    (by simp only [Category.assoc, whiskerR_source, whiskerR_target]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp) (by simp))) ≫ C.vcomp

/-- A vertical composite whiskered on the left. -/
def dewhiskerLSrc : C.LV ⟶ C.C₂ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.vcomp) (by simp) ≫ C.whiskerL

/-- The composite of two 2-cells whiskered on the left. -/
def dewhiskerLTgt : C.LV ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.whiskerL)
    (lift (fst _ _ ≫ fst _ _) (snd _ _) C.lvLower_w ≫ C.whiskerL)
    (by simp only [Category.assoc, whiskerL_source, whiskerL_target]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp) (by simp))) ≫ C.vcomp

/-- Two 2-cells side by side, the left one on top. -/
def switchSrc : C.HH ⟶ C.C₂ :=
  lift (lift (fst _ _) (snd _ _ ≫ C.s₁) (by simp) ≫ C.whiskerR)
    (lift (fst _ _ ≫ C.t₁) (snd _ _) (by simp) ≫ C.whiskerL)
    (by simp only [Category.assoc, whiskerR_target, whiskerL_source]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp) (by simp))) ≫ C.vcomp

/-- Two 2-cells side by side, the right one on top. -/
def switchTgt : C.HH ⟶ C.C₂ :=
  lift (lift (fst _ _ ≫ C.s₁) (snd _ _) C.hhLeft_w ≫ C.whiskerL)
    (lift (fst _ _) (snd _ _ ≫ C.t₁) C.hhRight_w ≫ C.whiskerR)
    (by simp only [Category.assoc, whiskerR_source, whiskerL_target]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp) (by simp))) ≫ C.vcomp

/-- A 2-cell whiskered on the right twice. -/
def whiskerAssocRSrc : C.RR ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.whiskerR) (snd _ _) (by simp) ≫ C.whiskerR

/-- A 2-cell whiskered on the right by a composite. -/
def whiskerAssocRTgt : C.RR ⟶ C.C₂ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.hcomp) (by simp) ≫ C.whiskerR

/-- A 2-cell whiskered on the left by a composite. -/
def whiskerAssocLSrc : C.LL ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.hcomp) (snd _ _) (by simp) ≫ C.whiskerL

/-- A 2-cell whiskered on the left twice. -/
def whiskerAssocLTgt : C.LL ⟶ C.C₂ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.whiskerL) (by simp) ≫ C.whiskerL

/-- A 2-cell whiskered on the left, then on the right. -/
def whiskerAssocMSrc : C.LR ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.whiskerL) (snd _ _) (by simp) ≫ C.whiskerR

/-- A 2-cell whiskered on the right, then on the left. -/
def whiskerAssocMTgt : C.LR ⟶ C.C₂ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.whiskerR) (by simp) ≫ C.whiskerL

/-- The composite of three 1-cells, left two first. -/
def hassocSrc : C.H₃ ⟶ C.C₁ :=
  lift (fst _ _ ≫ C.hcomp) (snd _ _) (by simp) ≫ C.hcomp

/-- The composite of three 1-cells, right two first. -/
def hassocTgt : C.H₃ ⟶ C.C₁ :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) (by simp) ≫ C.hcomp) (by simp) ≫ C.hcomp

/-- A 2-cell beside an identity on its left, above a left identity. -/
def passLSrc : C.C₂ ⟶ C.C₂ :=
  lift (lift (C.s₁ ≫ C.s₀ ≫ C.id₁) (𝟙 _) (by simp) ≫ C.whiskerL) (C.t₁ ≫ C.leftId)
    (by simp only [Category.assoc, whiskerL_target, leftId_source]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp [reassoc_of% C.target_source])
          (by simp))) ≫ C.vcomp

/-- A 2-cell below a left identity. -/
def passLTgt : C.C₂ ⟶ C.C₂ :=
  lift (C.s₁ ≫ C.leftId) (𝟙 _) (by simp) ≫ C.vcomp

/-- A 2-cell beside an identity on its right, above a right identity. -/
def passRSrc : C.C₂ ⟶ C.C₂ :=
  lift (lift (𝟙 _) (C.t₁ ≫ C.t₀ ≫ C.id₁) (by simp) ≫ C.whiskerR) (C.t₁ ≫ C.rightId)
    (by simp only [Category.assoc, whiskerR_target, rightId_source]; simp only [← Category.assoc]
        exact congrArg (· ≫ C.hcomp) (pullback_hom_ext (by simp) (by simp))) ≫ C.vcomp

/-- A 2-cell below a right identity. -/
def passRTgt : C.C₂ ⟶ C.C₂ :=
  lift (C.s₁ ≫ C.rightId) (𝟙 _) (by simp) ≫ C.vcomp

/-- A left identity whiskered on the right. -/
def idExpandLSrc : C.H ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.leftId) (snd _ _) (by simp [reassoc_of% C.leftId_target]) ≫ C.whiskerR

/-- A right identity whiskered on the left. -/
def idExpandRSrc : C.H ⟶ C.C₂ :=
  lift (fst _ _) (snd _ _ ≫ C.rightId) (by simp) ≫ C.whiskerL

/-- A right identity whiskered on the right. -/
def flipSrc : C.H ⟶ C.C₂ :=
  lift (fst _ _ ≫ C.rightId) (snd _ _) (by simp [reassoc_of% C.rightId_target]) ≫ C.whiskerR

/-- A left identity whiskered on the left. -/
def flipTgt : C.H ⟶ C.C₂ :=
  lift (fst _ _) (snd _ _ ≫ C.leftId) (by simp) ≫ C.whiskerL

/-! ### Composability of the cells in the structure 2-morphisms -/

section Composable

variable {C} {D E F : C.C₁.carrier} {h k l : C.C₂.carrier}

theorem compV_above (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ k = C.src₁ l) :
    C.tgt₁ (C.compV h k e) = C.src₁ l := by grind

theorem compV_below (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ k = C.src₁ l) :
    C.tgt₁ h = C.src₁ (C.compV k l e') := by grind

theorem idCell₂_left (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ (C.src₁ (C.idCell₂ D)) = C.src₀ E := by grind

theorem idCell₂_right (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.idCell₂ E)) := by grind

theorem compV_left (e : C.tgt₁ h = C.src₁ k) (eE : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.tgt₀ (C.src₁ (C.compV h k e)) = C.src₀ E := by grind

theorem lower_left (e : C.tgt₁ h = C.src₁ k) (eE : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.tgt₀ (C.src₁ k) = C.src₀ E := by grind

theorem compV_right (e : C.tgt₁ h = C.src₁ k) (eD : C.tgt₀ D = C.src₀ (C.src₁ h)) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.compV h k e)) := by grind

theorem lower_right (e : C.tgt₁ h = C.src₁ k) (eD : C.tgt₀ D = C.src₀ (C.src₁ h)) :
    C.tgt₀ D = C.src₀ (C.src₁ k) := by grind

theorem whR_above (e : C.tgt₁ h = C.src₁ k) (eE : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.tgt₁ (C.whR h E eE) = C.src₁ (C.whR k E (lower_left e eE)) := by grind

theorem whL_above (e : C.tgt₁ h = C.src₁ k) (eD : C.tgt₀ D = C.src₀ (C.src₁ h)) :
    C.tgt₁ (C.whL D h eD) = C.src₁ (C.whL D k (lower_right e eD)) := by grind

theorem tgt_left (e : C.tgt₀ (C.src₁ h) = C.src₀ E) : C.tgt₀ (C.tgt₁ h) = C.src₀ E := by
  grind

theorem tgt_right (e : C.tgt₀ D = C.src₀ (C.src₁ k)) : C.tgt₀ D = C.src₀ (C.tgt₁ k) := by
  grind

theorem switch_left_above (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)) :
    C.tgt₁ (C.whR h (C.src₁ k) e) = C.src₁ (C.whL (C.tgt₁ h) k (tgt_left e)) := by grind

theorem switch_right_above (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)) :
    C.tgt₁ (C.whL (C.src₁ h) k e) = C.src₁ (C.whR h (C.tgt₁ k) (tgt_right e)) := by grind

theorem whR_left (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    C.tgt₀ (C.src₁ (C.whR h E e)) = C.src₀ F := by grind

theorem compH_left (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    C.tgt₀ (C.compH D E e) = C.src₀ F := by grind

theorem compH_right (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    C.tgt₀ D = C.src₀ (C.compH E F e') := by grind

theorem whL_right (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k)) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.whL E k e')) := by grind

theorem whL_left (e : C.tgt₀ D = C.src₀ (C.src₁ h)) (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    C.tgt₀ (C.src₁ (C.whL D h e)) = C.src₀ F := by grind

theorem whR_right (e : C.tgt₀ D = C.src₀ (C.src₁ h)) (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.whR h F e')) := by grind

theorem leftIdCell_left (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ (C.src₁ (C.leftIdCell D)) = C.src₀ E := by grind

theorem leftIdCell_right (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.leftIdCell E)) := by grind

theorem rightIdCell_left (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ (C.src₁ (C.rightIdCell D)) = C.src₀ E := by grind

theorem rightIdCell_right (e : C.tgt₀ D = C.src₀ E) :
    C.tgt₀ D = C.src₀ (C.src₁ (C.rightIdCell E)) := by grind

theorem tgt₀_src₁_eq (h : C.C₂.carrier) :
    C.tgt₀ (C.src₁ h) = C.src₀ (C.idCell₁ (C.tgt₀ (C.tgt₁ h))) := by grind

theorem passL_above (h : C.C₂.carrier) :
    C.tgt₁ (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) h (C.tgt₀_idCell₁ _)) =
      C.src₁ (C.leftIdCell (C.tgt₁ h)) := by grind

theorem passR_above (h : C.C₂.carrier) :
    C.tgt₁ (C.whR h (C.idCell₁ (C.tgt₀ (C.tgt₁ h))) (tgt₀_src₁_eq h)) =
      C.src₁ (C.rightIdCell (C.tgt₁ h)) := by grind

end Composable

end Operations

/-- The 2-data [D2-1] to [D2-5] of a dicategory object, on vertical composition and 2-cell
identities: invertible 2-morphisms between composites of the operations, with sources and targets
identities.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.41
Convention: this is the part [D2-1] to [D2-5] of the eighteen invertible 2-morphisms; the 2-morphisms of the ambient 2-category are natural transformations with a property, and an invertible one is given by its components. -/
structure VerticalTransformations (C : Operations K) where
  /-- The top identity. -/
  topId : ∀ h : C.C₂.carrier, C.compV (C.idCell₂ (C.src₁ h)) h (C.tgt₁_idCell₂ _) ≅ h
  /-- The top identity is a 2-morphism. -/
  topId_isTwoIso : IsTwoIso C.topIdSrc (𝟙 C.C₂) topId
  /-- The bottom identity. -/
  bottomId : ∀ h : C.C₂.carrier, C.compV h (C.idCell₂ (C.tgt₁ h)) (C.src₁_idCell₂ _).symm ≅ h
  /-- The bottom identity is a 2-morphism. -/
  bottomId_isTwoIso : IsTwoIso C.bottomIdSrc (𝟙 C.C₂) bottomId
  /-- The vertical associator. -/
  vassoc : ∀ (h k l : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ k = C.src₁ l), C.compV
    (C.compV h k e) l (Operations.compV_above e e') ≅ C.compV h (C.compV k l e')
    (Operations.compV_below e e')
  /-- The vertical associator is a 2-morphism. -/
  vassoc_isTwoIso : IsTwoIso C.vassocSrc C.vassocTgt fun x => vassoc x.fst.fst x.fst.snd x.snd
    x.fst.eq x.eq
  /-- The right vertical identity expansion. -/
  expandR : ∀ (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E), C.whR (C.idCell₂ D) E
    (Operations.idCell₂_left e) ≅ C.idCell₂ (C.compH D E e)
  /-- The right vertical identity expansion is a 2-morphism. -/
  expandR_isTwoIso : IsTwoIso C.expandRSrc (C.hcomp ≫ C.id₂) fun x => expandR x.fst x.snd x.eq
  /-- The left vertical identity expansion. -/
  expandL : ∀ (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E), C.whL D (C.idCell₂ E)
    (Operations.idCell₂_right e) ≅ C.idCell₂ (C.compH D E e)
  /-- The left vertical identity expansion is a 2-morphism. -/
  expandL_isTwoIso : IsTwoIso C.expandLSrc (C.hcomp ≫ C.id₂) fun x => expandL x.fst x.snd x.eq
  /-- The source of `topId` is an identity. -/
  topId_source : ∀ h, IsEqToHom (Hom.map C.s₁ (topId h).hom)
  /-- The target of `topId` is an identity. -/
  topId_target : ∀ h, IsEqToHom (Hom.map C.t₁ (topId h).hom)
  /-- The source of `bottomId` is an identity. -/
  bottomId_source : ∀ h, IsEqToHom (Hom.map C.s₁ (bottomId h).hom)
  /-- The target of `bottomId` is an identity. -/
  bottomId_target : ∀ h, IsEqToHom (Hom.map C.t₁ (bottomId h).hom)
  /-- The source of `vassoc` is an identity. -/
  vassoc_source : ∀ h k l e e', IsEqToHom (Hom.map C.s₁ (vassoc h k l e e').hom)
  /-- The target of `vassoc` is an identity. -/
  vassoc_target : ∀ h k l e e', IsEqToHom (Hom.map C.t₁ (vassoc h k l e e').hom)
  /-- The source of `expandR` is an identity. -/
  expandR_source : ∀ D E e, IsEqToHom (Hom.map C.s₁ (expandR D E e).hom)
  /-- The target of `expandR` is an identity. -/
  expandR_target : ∀ D E e, IsEqToHom (Hom.map C.t₁ (expandR D E e).hom)
  /-- The source of `expandL` is an identity. -/
  expandL_source : ∀ D E e, IsEqToHom (Hom.map C.s₁ (expandL D E e).hom)
  /-- The target of `expandL` is an identity. -/
  expandL_target : ∀ D E e, IsEqToHom (Hom.map C.t₁ (expandL D E e).hom)

/-- The 2-data [D2-1] to [D2-8] of a dicategory object, on vertical composition, 2-cell identities
and whiskers of vertical composites: invertible 2-morphisms between composites of the operations,
with sources and targets identities. The first five are those of `VerticalTransformations`.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.41
Convention: this is the part [D2-1] to [D2-8] of the eighteen invertible 2-morphisms; the 2-morphisms of the ambient 2-category are natural transformations with a property, and an invertible one is given by its components. -/
structure CompositionTransformations (C : Operations K) extends
    toVertical : VerticalTransformations C where
  /-- The right dewhisker. -/
  dewhiskerR : ∀ (h k : C.C₂.carrier) (E : C.C₁.carrier) (e : C.tgt₁ h = C.src₁ k) (eE : C.tgt₀
    (C.src₁ h) = C.src₀ E), C.whR (C.compV h k e) E (Operations.compV_left e eE) ≅ C.compV (C.whR h
    E eE) (C.whR k E (Operations.lower_left e eE)) (Operations.whR_above e eE)
  /-- The left dewhisker. -/
  dewhiskerL : ∀ (D : C.C₁.carrier) (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) (eD : C.tgt₀ D =
    C.src₀ (C.src₁ h)), C.whL D (C.compV h k e) (Operations.compV_right e eD) ≅ C.compV (C.whL D h
    eD) (C.whL D k (Operations.lower_right e eD)) (Operations.whL_above e eD)
  /-- The switch. -/
  switch : ∀ (h k : C.C₂.carrier) (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)), C.compV (C.whR h
    (C.src₁ k) e) (C.whL (C.tgt₁ h) k (Operations.tgt_left e)) (Operations.switch_left_above e) ≅
    C.compV (C.whL (C.src₁ h) k e) (C.whR h (C.tgt₁ k) (Operations.tgt_right e))
    (Operations.switch_right_above e)
  /-- The source of `dewhiskerR` is an identity. -/
  dewhiskerR_source : ∀ h k E e eE, IsEqToHom (Hom.map C.s₁ (dewhiskerR h k E e eE).hom)
  /-- The target of `dewhiskerR` is an identity. -/
  dewhiskerR_target : ∀ h k E e eE, IsEqToHom (Hom.map C.t₁ (dewhiskerR h k E e eE).hom)
  /-- The source of `dewhiskerL` is an identity. -/
  dewhiskerL_source : ∀ D h k e eD, IsEqToHom (Hom.map C.s₁ (dewhiskerL D h k e eD).hom)
  /-- The target of `dewhiskerL` is an identity. -/
  dewhiskerL_target : ∀ D h k e eD, IsEqToHom (Hom.map C.t₁ (dewhiskerL D h k e eD).hom)
  /-- The source of `switch` is an identity. -/
  switch_source : ∀ h k e, IsEqToHom (Hom.map C.s₁ (switch h k e).hom)
  /-- The target of `switch` is an identity. -/
  switch_target : ∀ h k e, IsEqToHom (Hom.map C.t₁ (switch h k e).hom)
  /-- The right dewhisker is a 2-morphism. -/
  dewhiskerR_isTwoIso : IsTwoIso C.dewhiskerRSrc C.dewhiskerRTgt fun x => dewhiskerR x.fst.fst
    x.fst.snd x.snd x.fst.eq (C.tgt₀_upper x)
  /-- The left dewhisker is a 2-morphism. -/
  dewhiskerL_isTwoIso : IsTwoIso C.dewhiskerLSrc C.dewhiskerLTgt fun x => dewhiskerL x.fst.fst
    x.fst.snd x.snd x.eq x.fst.eq
  /-- The switch is a 2-morphism. -/
  switch_isTwoIso : IsTwoIso C.switchSrc C.switchTgt fun x => switch x.fst x.snd ((C.tgt₀_tgt₁
    x.fst).symm.trans x.eq)

/-- The 2-data [D2-9] to [D2-12] of a dicategory object: the horizontal associator and three
associators of whiskers, with the horizontal associator as sources and targets. They are invertible
2-morphisms between composites of the operations. The horizontal associator keeps the first and the
last 0-cell: the source does not list this, but its pentagon axiom sets the associator of three
1-cells beside a fourth, which has no meaning otherwise.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.41
Convention: the source and target of [D2-12] in `C₀` are identities: else its pentagon [D3-17] has no meaning. This is the part [D2-9] to [D2-12]; 2-morphisms are natural transformations with a property, invertible ones given by components; composites are compared up to equalities of cells given by their ends. -/
structure AssociatorTransformations (C : Operations K) where
  /-- The associator of two right whiskers. -/
  whiskerAssocR : ∀ (h : C.C₂.carrier) (E F : C.C₁.carrier) (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e'
    : C.tgt₀ E = C.src₀ F), C.whR (C.whR h E e) F (Operations.whR_left e e') ≅ C.whR h (C.compH E F
    e') (Operations.compH_right e e')
  /-- The associator of two left whiskers. -/
  whiskerAssocL : ∀ (D E : C.C₁.carrier) (k : C.C₂.carrier) (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀
    E = C.src₀ (C.src₁ k)), C.whL (C.compH D E e) k (Operations.compH_left e e') ≅ C.whL D (C.whL E
    k e') (Operations.whL_right e e')
  /-- The associator of a left and a right whisker. -/
  whiskerAssocM : ∀ (D : C.C₁.carrier) (h : C.C₂.carrier) (F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀
    (C.src₁ h)) (e' : C.tgt₀ (C.src₁ h) = C.src₀ F), C.whR (C.whL D h e) F (Operations.whL_left e
    e') ≅ C.whL D (C.whR h F e') (Operations.whR_right e e')
  /-- The horizontal associator. -/
  hassoc : ∀ (D E F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F), C.compH
    (C.compH D E e) F (Operations.compH_left e e') ≅ C.compH D (C.compH E F e')
    (Operations.compH_right e e')
  /-- The source of the horizontal associator is an identity. -/
  hassoc_source : ∀ D E F e e', IsEqToHom (Hom.map C.s₀ (hassoc D E F e e').hom)
  /-- The target of the horizontal associator is an identity. -/
  hassoc_target : ∀ D E F e e', IsEqToHom (Hom.map C.t₀ (hassoc D E F e e').hom)
  /-- The source of `whiskerAssocR` is the horizontal associator. -/
  whiskerAssocR_source : ∀ h E F e e', IsEqUpTo (Hom.map C.s₁ (whiskerAssocR h E F e e').hom)
    (hassoc (C.src₁ h) E F e e').hom
  /-- The source of `whiskerAssocL` is the horizontal associator. -/
  whiskerAssocL_source : ∀ D E k e e', IsEqUpTo (Hom.map C.s₁ (whiskerAssocL D E k e e').hom)
    (hassoc D E (C.src₁ k) e e').hom
  /-- The source of `whiskerAssocM` is the horizontal associator. -/
  whiskerAssocM_source : ∀ D h F e e', IsEqUpTo (Hom.map C.s₁ (whiskerAssocM D h F e e').hom)
    (hassoc D (C.src₁ h) F e e').hom
  /-- The target of `whiskerAssocR` is the horizontal associator. -/
  whiskerAssocR_target : ∀ h E F e e', IsEqUpTo (Hom.map C.t₁ (whiskerAssocR h E F e e').hom)
    (hassoc (C.tgt₁ h) E F (Operations.tgt_left e) e').hom
  /-- The target of `whiskerAssocL` is the horizontal associator. -/
  whiskerAssocL_target : ∀ D E k e e', IsEqUpTo (Hom.map C.t₁ (whiskerAssocL D E k e e').hom)
    (hassoc D E (C.tgt₁ k) e (Operations.tgt_right e')).hom
  /-- The target of `whiskerAssocM` is the horizontal associator. -/
  whiskerAssocM_target : ∀ D h F e e', IsEqUpTo (Hom.map C.t₁ (whiskerAssocM D h F e e').hom)
    (hassoc D (C.tgt₁ h) F (Operations.tgt_right e) (Operations.tgt_left e')).hom
  /-- The associator of two right whiskers is a 2-morphism. -/
  whiskerAssocR_isTwoIso : IsTwoIso C.whiskerAssocRSrc C.whiskerAssocRTgt fun x => whiskerAssocR
    x.fst.fst x.fst.snd x.snd ((C.tgt₀_tgt₁ x.fst.fst).symm.trans x.fst.eq) x.eq
  /-- The associator of two left whiskers is a 2-morphism. -/
  whiskerAssocL_isTwoIso : IsTwoIso C.whiskerAssocLSrc C.whiskerAssocLTgt fun x => whiskerAssocL
    x.fst.fst x.fst.snd x.snd x.fst.eq x.eq
  /-- The associator of a left and a right whisker is a 2-morphism. -/
  whiskerAssocM_isTwoIso : IsTwoIso C.whiskerAssocMSrc C.whiskerAssocMTgt fun x => whiskerAssocM
    x.fst.fst x.fst.snd x.snd x.fst.eq ((C.tgt₀_tgt₁ x.fst.snd).symm.trans x.eq)
  /-- The horizontal associator is a 2-morphism. -/
  hassoc_isTwoIso : IsTwoIso C.hassocSrc C.hassocTgt fun x => hassoc x.fst.fst x.fst.snd x.snd
    x.fst.eq x.eq

/-- The 2-data of a dicategory object: eighteen invertible 2-morphisms between composites of the
operations, with sources and targets identities, the horizontal associator or its inverse as
prescribed.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.41
Convention: the 2-morphisms of the ambient 2-category are natural transformations with a property, and an invertible one is given by its components; composites are compared up to the equalities of cells given by sources and targets. -/
structure Transformations (K : ConcreteTwoCategory.{u, v}) extends Operations K,
    toComposition : CompositionTransformations toOperations,
    toAssociator : AssociatorTransformations toOperations where
  /-- The left identity pass. -/
  passL : ∀ h : C₂.carrier,
    toOperations.compV
        (toOperations.whL (toOperations.idCell₁ (toOperations.src₀ (toOperations.src₁ h))) h
          (toOperations.tgt₀_idCell₁ _))
        (toOperations.leftIdCell (toOperations.tgt₁ h)) (Operations.passL_above (C := toOperations)
          h) ≅
      toOperations.compV (toOperations.leftIdCell (toOperations.src₁ h)) h
        (toOperations.tgt₁_leftIdCell _)
  /-- The right identity pass. -/
  passR : ∀ h : C₂.carrier,
    toOperations.compV
        (toOperations.whR h (toOperations.idCell₁ (toOperations.tgt₀ (toOperations.tgt₁ h)))
          (Operations.tgt₀_src₁_eq (C := toOperations) h))
        (toOperations.rightIdCell (toOperations.tgt₁ h)) (Operations.passR_above (C :=
          toOperations) h) ≅
      toOperations.compV (toOperations.rightIdCell (toOperations.src₁ h)) h
        (toOperations.tgt₁_rightIdCell _)
  /-- The swap. -/
  swap : ∀ a : C₀.carrier, toOperations.leftIdCell (toOperations.idCell₁ a) ≅
    toOperations.rightIdCell (toOperations.idCell₁ a)
  /-- The left identity expansion. -/
  idExpandL : ∀ (D E : C₁.carrier) (e : toOperations.tgt₀ D = toOperations.src₀ E),
    toOperations.whR (toOperations.leftIdCell D) E (Operations.leftIdCell_left e) ≅
      toOperations.leftIdCell (toOperations.compH D E e)
  /-- The right identity expansion. -/
  idExpandR : ∀ (D E : C₁.carrier) (e : toOperations.tgt₀ D = toOperations.src₀ E),
    toOperations.whL D (toOperations.rightIdCell E) (Operations.rightIdCell_right e) ≅
      toOperations.rightIdCell (toOperations.compH D E e)
  /-- The flip. -/
  flip : ∀ (D E : C₁.carrier) (e : toOperations.tgt₀ D = toOperations.src₀ E),
    toOperations.whR (toOperations.rightIdCell D) E (Operations.rightIdCell_left e) ≅
      toOperations.whL D (toOperations.leftIdCell E) (Operations.leftIdCell_right e)
  /-- The source of `passL` is an identity. -/
  passL_source : ∀ h, IsEqToHom (Hom.map s₁ (passL h).hom)
  /-- The target of `passL` is an identity. -/
  passL_target : ∀ h, IsEqToHom (Hom.map t₁ (passL h).hom)
  /-- The source of `passR` is an identity. -/
  passR_source : ∀ h, IsEqToHom (Hom.map s₁ (passR h).hom)
  /-- The target of `passR` is an identity. -/
  passR_target : ∀ h, IsEqToHom (Hom.map t₁ (passR h).hom)
  /-- The source of `swap` is an identity. -/
  swap_source : ∀ a, IsEqToHom (Hom.map s₁ (swap a).hom)
  /-- The target of `swap` is an identity. -/
  swap_target : ∀ a, IsEqToHom (Hom.map t₁ (swap a).hom)
  /-- The source of the left identity expansion is the horizontal associator. -/
  idExpandL_source : ∀ D E e, IsEqUpTo (Hom.map s₁ (idExpandL D E e).hom)
    (hassoc (toOperations.idCell₁ (toOperations.src₀ D)) D E (toOperations.tgt₀_idCell₁ _) e).hom
  /-- The target of the left identity expansion is an identity. -/
  idExpandL_target : ∀ D E e, IsEqToHom (Hom.map t₁ (idExpandL D E e).hom)
  /-- The source of the right identity expansion is the inverse of the horizontal associator. -/
  idExpandR_source : ∀ D E e, IsEqUpTo (Hom.map s₁ (idExpandR D E e).hom)
    (hassoc D E (toOperations.idCell₁ (toOperations.tgt₀ E)) e
      (toOperations.src₀_idCell₁ _).symm).inv
  /-- The target of the right identity expansion is an identity. -/
  idExpandR_target : ∀ D E e, IsEqToHom (Hom.map t₁ (idExpandR D E e).hom)
  /-- The source of the flip is the horizontal associator. -/
  flip_source : ∀ D E e, IsEqUpTo (Hom.map s₁ (flip D E e).hom)
    (hassoc D (toOperations.idCell₁ (toOperations.tgt₀ D)) E
      (toOperations.src₀_idCell₁ _).symm ((toOperations.tgt₀_idCell₁ _).trans e)).hom
  /-- The target of the flip is an identity. -/
  flip_target : ∀ D E e, IsEqToHom (Hom.map t₁ (flip D E e).hom)
  /-- The left identity pass is a 2-morphism. -/
  passL_isTwoIso : IsTwoIso toOperations.passLSrc toOperations.passLTgt passL
  /-- The right identity pass is a 2-morphism. -/
  passR_isTwoIso : IsTwoIso toOperations.passRSrc toOperations.passRTgt passR
  /-- The swap is a 2-morphism. -/
  swap_isTwoIso : IsTwoIso (id₁ ≫ leftId) (id₁ ≫ rightId) swap
  /-- The left identity expansion is a 2-morphism. -/
  idExpandL_isTwoIso : IsTwoIso toOperations.idExpandLSrc (hcomp ≫ leftId)
    fun x => idExpandL x.fst x.snd x.eq
  /-- The right identity expansion is a 2-morphism. -/
  idExpandR_isTwoIso : IsTwoIso toOperations.idExpandRSrc (hcomp ≫ rightId)
    fun x => idExpandR x.fst x.snd x.eq
  /-- The flip is a 2-morphism. -/
  flip_isTwoIso : IsTwoIso toOperations.flipSrc toOperations.flipTgt
    fun x => flip x.fst x.snd x.eq

end Dicategory

end FieldTheoryResults
