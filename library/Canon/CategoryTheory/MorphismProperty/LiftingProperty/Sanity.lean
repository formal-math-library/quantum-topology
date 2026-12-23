import Canon.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

namespace CategoryTheory

open MorphismProperty Limits

universe v u w

section LiftsAgainst

variable {C : Type u} [Category.{v} C]

/-- `L ⧄ R` holds iff every map of `R` has the right lifting property against `L`
(in Riehl's notation). -/
theorem MorphismProperty.liftsAgainst_iff_le_rlp (L R : MorphismProperty C) :
    L ⧄ R ↔ R ≤ L.rlp :=
  le_llp_iff_le_rlp L R

/-- For single maps, `{i} ⧄ {p}` is exactly `HasLiftingProperty i p`, with `i` on the left. -/
theorem MorphismProperty.single_liftsAgainst_single_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    single i ⧄ single p ↔ HasLiftingProperty i p :=
  ⟨fun h ↦ (llp_ofHoms_iff_hasLiftingProperty Unit i p).1 (h _ (ofHoms.mk ())),
    fun h _ _ _ ⟨_⟩ ↦ (llp_ofHoms_iff_hasLiftingProperty Unit i p).2 h⟩

/-- In the poset `ℕ`, `{1 ≤ 2} ⧄ {0 ≤ 2}` holds but `{0 ≤ 2} ⧄ {1 ≤ 2}` fails: the relation is
directed, with the left lifting class on the left. -/
theorem MorphismProperty.liftsAgainst_nat_example :
    single (homOfLE (by decide) : (1 : ℕ) ⟶ 2) ⧄ single (homOfLE (by decide) : (0 : ℕ) ⟶ 2) ∧
      ¬ single (homOfLE (by decide) : (0 : ℕ) ⟶ 2) ⧄
        single (homOfLE (by decide) : (1 : ℕ) ⟶ 2) := by
  rw [single_liftsAgainst_single_iff, single_liftsAgainst_single_iff]
  refine ⟨⟨fun {f _} _ ↦ absurd (leOfHom f) (by decide)⟩, fun h ↦ ?_⟩
  have sq : CommSq (homOfLE (by decide) : (0 : ℕ) ⟶ 1) (homOfLE (by decide))
      (homOfLE (by decide)) (𝟙 (2 : ℕ)) := ⟨Subsingleton.elim _ _⟩
  have := leOfHom (h.sq_hasLift sq).exists_lift.some.l
  omega

open CategoryTheory MorphismProperty in
/-- Riehl's example in `Type`: the map `∅ → *` has the left lifting property against a map `f`
exactly when `f` is surjective. A square from `∅ → *` to `f` is a point `y` of the codomain,
and a lift is a point of the domain sent to `y`. -/
theorem liftsAgainst_single_pemptyToPUnit_iff_surjective {X Y : Type} (f : X ⟶ Y) :
    (MorphismProperty.ofHoms (fun _ : Unit ↦ (↾(PEmpty.elim) : (PEmpty : Type) ⟶ (PUnit : Type)))) ⧄
      (MorphismProperty.ofHoms (fun _ : Unit ↦ f))
    ↔ Function.Surjective f := by
  constructor
  · intro h y
    have hl : HasLiftingProperty (↾(PEmpty.elim) : (PEmpty : Type) ⟶ (PUnit : Type)) f :=
      h _ (ofHoms.mk ()) _ (ofHoms.mk ())
    have sq : CommSq (↾(PEmpty.elim) : (PEmpty : Type) ⟶ X)
        (↾(PEmpty.elim) : (PEmpty : Type) ⟶ (PUnit : Type)) f (↾fun _ ↦ y) :=
      ⟨ConcreteCategory.hom_ext _ _ fun e ↦ e.elim⟩
    exact ⟨(hl.sq_hasLift sq).exists_lift.some.l PUnit.unit,
      types_congr_hom (hl.sq_hasLift sq).exists_lift.some.fac_right PUnit.unit⟩
  · rintro hf _ _ _ ⟨_⟩ _ _ _ ⟨_⟩
    exact ⟨fun {_ v} _ ↦ CommSq.HasLift.mk' ⟨↾fun t ↦ Function.surjInv hf (v t),
      ConcreteCategory.hom_ext _ _ fun e ↦ e.elim,
      ConcreteCategory.hom_ext _ _ fun t ↦ Function.surjInv_eq hf (v t)⟩⟩

open CategoryTheory MorphismProperty in
/-- The map `∅ → *` does not lift against itself, since it is not surjective: a square whose
bottom side is the identity of `*` asks for a point of `∅`. -/
theorem not_liftsAgainst_single_pemptyToPUnit_pemptyToPUnit :
    ¬ ((MorphismProperty.ofHoms
          (fun _ : Unit ↦ (↾(PEmpty.elim) : (PEmpty : Type) ⟶ (PUnit : Type)))) ⧄
       (MorphismProperty.ofHoms
          (fun _ : Unit ↦ (↾(PEmpty.elim) : (PEmpty : Type) ⟶ (PUnit : Type))))) :=
  fun h ↦ ((liftsAgainst_single_pemptyToPUnit_iff_surjective _).1 h PUnit.unit).elim
    fun e _ ↦ e.elim

end LiftsAgainst

section CoherentRlp

variable {C : Type u} [Category.{v} C]

/-- Every isomorphism lies in the coherent right lifting class of any category of arrows. -/
theorem Functor.coherentRlp_of_isIso {D : Type*} [Category D] (J : D ⥤ Arrow C) {X Y : C}
    (f : X ⟶ Y) [IsIso f] : J.coherentRlp f :=
  ⟨{ lift := fun _ sq ↦ sq.right ≫ CategoryTheory.inv f
     fac_left := fun _ sq ↦ by
       rw [← Category.assoc, ← Arrow.w sq]
       simp only [Category.assoc, Arrow.mk_hom, IsIso.hom_inv_id, Category.comp_id]
     fac_right := fun _ _ ↦ by simp
     naturality := fun _ _ ↦ by simp }⟩

/-- For a discrete category of arrows, the coherent right lifting class is the ordinary right
lifting class of the arrows: naturality is vacuous. -/
theorem Functor.coherentRlp_discrete {ι : Type w} (J : Discrete ι ⥤ Arrow C) :
    J.coherentRlp = (ofHoms fun i ↦ (J.obj ⟨i⟩).hom).rlp := by
  ext X Y f
  constructor
  · rintro ⟨L⟩ _ _ _ ⟨i⟩
    exact ⟨fun {u v} sq ↦ CommSq.HasLift.mk'
      ⟨L.lift ⟨i⟩ (Arrow.homMk u v sq.w), L.fac_left _ _, L.fac_right _ _⟩⟩
  · intro h
    let lift : ∀ (j : Discrete ι) (_ : J.obj j ⟶ Arrow.mk f), (J.obj j).right ⟶ X :=
      fun j sq ↦ ((h _ (ofHoms.mk j.as)).sq_hasLift (CommSq.mk sq.w)).exists_lift.some.l
    refine ⟨{ lift := lift
              fac_left := fun j sq ↦
                ((h _ (ofHoms.mk j.as)).sq_hasLift (CommSq.mk sq.w)).exists_lift.some.fac_left
              fac_right := fun j sq ↦
                ((h _ (ofHoms.mk j.as)).sq_hasLift (CommSq.mk sq.w)).exists_lift.some.fac_right
              naturality := ?_ }⟩
    rintro ⟨a⟩ ⟨b⟩ α sq
    obtain rfl : a = b := Discrete.eq_of_hom α
    obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
    simp only [Functor.map_id, Category.id_comp, Arrow.id_right]

namespace Functor.CoherentRlpSanity

/-- The arrow `∅ → *` in `Type`. -/
abbrev emptyToPoint : Arrow Type := Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ PUnit.{1})

/-- The square from `∅ → *` to `𝟙 Bool` picking the point `b`. -/
def pickPoint (b : Bool) : emptyToPoint ⟶ Arrow.mk (𝟙 Bool) :=
  Arrow.homMk (TypeCat.ofHom PEmpty.elim) (TypeCat.ofHom fun _ ↦ b)
    (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)

/-- The category of arrows `∅ → * ⇉ 𝟙 Bool` given by the two points of `Bool`. -/
abbrev twoPoints : WalkingParallelPair ⥤ Arrow Type :=
  parallelPair (pickPoint true) (pickPoint false)

/-- The collapse map `Bool → *`. -/
abbrev collapse : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ ↦ PUnit.unit

end Functor.CoherentRlpSanity

open Functor.CoherentRlpSanity in
/-- Coherent lifting is strictly stronger than separate lifting: the collapse `Bool → *` has the
right lifting property against each arrow of `twoPoints`, but admits no coherent system of
lifts, since the two points of `Bool` would have to be sent to the same lift. -/
theorem Functor.collapse_not_mem_coherentRlp :
    (ofHoms fun j ↦ (twoPoints.obj j).hom).rlp collapse ∧ ¬ twoPoints.coherentRlp collapse := by
  refine ⟨?_, ?_⟩
  · rintro _ _ _ ⟨(_ | _)⟩
    · exact ⟨fun _ ↦ CommSq.HasLift.mk' ⟨TypeCat.ofHom fun _ ↦ true,
        ConcreteCategory.hom_ext _ _ fun e ↦ e.elim, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩
    · change HasLiftingProperty (𝟙 Bool) collapse
      infer_instance
  · rintro ⟨L⟩
    let sq : twoPoints.obj .one ⟶ Arrow.mk collapse := Arrow.homMk (𝟙 Bool) collapse rfl
    have e : twoPoints.map .left ≫ sq = twoPoints.map .right ≫ sq :=
      Arrow.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)
        (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    have hone : L.lift .one sq = 𝟙 Bool := by
      have := L.fac_left .one sq
      exact (Category.id_comp _).symm.trans this
    have h := (L.naturality .left sq).symm.trans ((congrArg (L.lift .zero) e).trans
      (L.naturality .right sq))
    rw [hone] at h
    have := types_congr_hom h PUnit.unit
    simp [pickPoint] at this

/-- An example for `Functor.coherentRlp`: for the parallel pair `(∅ → *) ⇉ 𝟙 Bool` of arrows of `Type` picking the points
`true` and `false`, the collapse `Bool → *` is not in the coherent right lifting class. The value
differs from the fallback, the ordinary right lifting class of the two arrows, which contains the
collapse (first conjunct of `Functor.collapse_not_mem_coherentRlp`).
Catalogue: ht-not-right-lifting-class-j-l-when-j-is-a-small-category-of-arrows. -/
theorem Functor.not_coherentRlp_parallelPair_collapse :
    ¬ (parallelPair
        (Arrow.homMk (TypeCat.ofHom PEmpty.elim) (TypeCat.ofHom fun _ ↦ true)
          (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim) :
          Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ PUnit.{1}) ⟶ Arrow.mk (𝟙 Bool))
        (Arrow.homMk (TypeCat.ofHom PEmpty.elim) (TypeCat.ofHom fun _ ↦ false)
          (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim))).coherentRlp
      (TypeCat.ofHom fun _ ↦ PUnit.unit : Bool ⟶ PUnit.{1}) :=
  Functor.collapse_not_mem_coherentRlp.2

namespace Functor.CoherentLiftsPrep

/-- The square `(∅ → *) ⟶ (∅ → Bool)` picking the point `b` of `Bool`. -/
def pickPointEmpty (b : Bool) :
    Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ PUnit.{1}) ⟶
      Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ Bool) :=
  Arrow.homMk (𝟙 _) (TypeCat.ofHom fun _ ↦ b) (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)

/-- The category of arrows `(∅ → *) ⇉ (∅ → Bool)` in `Type`, its two morphisms picking the two
points of `Bool`. -/
abbrev emptyArrowPair : WalkingParallelPair ⥤ Arrow Type :=
  parallelPair (pickPointEmpty true) (pickPointEmpty false)

/-- The projection `ℕ × Bool → ℕ`. -/
abbrev fstNatBool : (ℕ × Bool : Type) ⟶ (ℕ : Type) := TypeCat.ofHom _root_.Prod.fst

/-- The section `n ↦ (n, false)` of `fstNatBool`. -/
abbrev sectionNatBool : (ℕ : Type) ⟶ (ℕ × Bool : Type) := TypeCat.ofHom fun n ↦ (n, false)

end Functor.CoherentLiftsPrep

open Functor.CoherentLiftsPrep in
/-- A coherent system of lifts of the projection `Prod.fst : ℕ × Bool → ℕ` (not an isomorphism)
against the non-discrete category of arrows `(∅ → *) ⇉ (∅ → Bool)` picking the two points of
`Bool`: the lift of a square `sq` is `sq.right` followed by the section `n ↦ (n, false)`; the
lower triangle is `fst ∘ section = id`, and naturality along both non-identity morphisms is
associativity of composition.
Catalogue: ht-not-right-lifting-class-j-l-when-j-is-a-small-category-of-arrows. -/
def Functor.coherentLiftsFst_prepWitness : emptyArrowPair.CoherentLifts fstNatBool where
  lift _ sq := sq.right ≫ sectionNatBool
  fac_left j _ := ConcreteCategory.hom_ext _ _ fun e ↦ by
    cases j <;> exact e.elim
  fac_right _ sq := by
    rw [Category.assoc]
    exact Category.comp_id sq.right
  naturality _ _ := by
    rw [Arrow.comp_right, Category.assoc]

end CoherentRlp

end CategoryTheory

