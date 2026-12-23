import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.FoamCategories.Kirby.DottedTemperleyLieb.Sanity
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Evaluated
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Variables
import Canon.Lemmas.FoamCategories.Kirby.SymmetricPowers
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.IndEvaluation
import Mathlib.CategoryTheory.GradedObject

/-!
# Tests for extensions to colours

* A tuple with one colour inserted has that colour at its place and the given ones elsewhere, on
  objects and on morphisms, and inserting is an equivalence.
* The identity of the colours extends the inclusion of the shifted tensor powers, so a colour is
  sent to itself, and by uniqueness it is the only extension up to isomorphism.
* The zero functor is not an extension of this inclusion, and a nonzero constant functor is not
  an extension of a constant one.
* The colimits are taken in one variable at a time: a projection is no extension of anything.
* A functor to bigraded vector spaces that is additive in each variable extends with values in
  bigraded vector spaces: the values of coloured Khovanov homology.
* A functor extended by the colours themselves identifies no morphisms of tensor powers that
  differ among the colours, as the restriction is natural.
-/

noncomputable section

namespace FoamCat.ColouredExtension.Sanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

variable (k : Type) [CommRing k]

/-- A shifted tensor power among the direct summands of formal sums, one variable. -/
abbrev powerInclusion : (Fin 1 → ShiftedDottedTL k) ⥤ Karoubi (AnnularBarNatan k) :=
  Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0 ⋙ Mat_.embedding _ ⋙ toKaroubi _

/-- The empty sum. -/
def emptySum : Karoubi (AnnularBarNatan k) := (toKaroubi _).obj ⟨PEmpty, PEmpty.elim⟩

/-- The empty sum is initial. -/
def isInitialEmptySum : IsInitial (emptySum k) :=
  IsInitial.ofUniqueHom
    (fun _ => { f := fun a => PEmpty.elim a, comm := funext fun a => PEmpty.elim a })
    fun _ _ => Karoubi.hom_ext _ _ (funext fun a => PEmpty.elim a)

/-- The empty configuration is not a zero object among the direct summands of formal sums. -/
theorem id_power_ne_zero [Nontrivial k] :
    𝟙 ((toKaroubi (AnnularBarNatan k)).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0))) ≠
      0 := by
  intro h
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zero (toKaroubi (AnnularBarNatan k))] at h
  have h' := (toKaroubi (AnnularBarNatan k)).map_injective h
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zero (Mat_.embedding (ShiftedDottedTL k))] at h'
  exact DottedTL.Sanity.id_ne_zero k (congrArg Subtype.val ((Mat_.embedding _).map_injective h'))

/-- The inserted colour is at its place and the others at theirs. -/
theorem colourInsert_obj {C : Type*} [Category C] {r : ℕ} (i : Fin r)
    (Y : {j : Fin r // j ≠ i} → C) (X : C) :
    Nonempty ((colourInsert i).obj (Y, X) i ≅ X) ∧
      ∀ (j : Fin r) (h : j ≠ i), Nonempty ((colourInsert i).obj (Y, X) j ≅ Y ⟨j, h⟩) :=
  ⟨⟨(colourInsertEvalSelf i).app (Y, X)⟩, fun j h => ⟨(colourInsertEvalOther i j h).app (Y, X)⟩⟩

/-- The inserted colour varies and the others stay. -/
theorem colourInsert_lines {C : Type*} [Category C] {r : ℕ} (i : Fin r)
    (Y : {j : Fin r // j ≠ i} → C) :
    Nonempty ((Prod.sectR Y C ⋙ colourInsert i) ⋙ Pi.eval (fun _ : Fin r => C) i ≅ 𝟭 C) ∧
      ∀ (j : Fin r) (h : j ≠ i), Nonempty ((Prod.sectR Y C ⋙ colourInsert i) ⋙
        Pi.eval (fun _ : Fin r => C) j ≅ (Functor.const C).obj (Y ⟨j, h⟩)) :=
  ⟨⟨colourInsertSelfIso i Y⟩, fun j h => ⟨colourInsertOtherIso i Y j h⟩⟩

/-- Nothing is lost or repeated: a tuple and a colour for each place are the same as one tuple. -/
theorem colourInsert_equivalence {C : Type*} [Category C] {r : ℕ} (i : Fin r) :
    (colourInsert (C := C) i).IsEquivalence :=
  isEquivalence_colourInsert i

/-- On morphisms the inserted map is at its place and the others at theirs. -/
theorem colourInsert_map {C : Type*} [Category C] {r : ℕ} (i : Fin r)
    {P Q : ({j : Fin r // j ≠ i} → C) × C} (f : P ⟶ Q) :
    ((colourInsert i).map f i ≫ (colourInsertEvalSelf i).hom.app Q =
      (colourInsertEvalSelf i).hom.app P ≫ f.2) ∧
      ∀ (j : Fin r) (h : j ≠ i), (colourInsert i).map f j ≫
        (colourInsertEvalOther i j h).hom.app Q =
          (colourInsertEvalOther i j h).hom.app P ≫ f.1 ⟨j, h⟩ :=
  colourInsert_map_apply i f

/-- The identity of the colours extends the inclusion of the tensor powers. -/
theorem isColourExtension_eval :
    IsColourExtension (powerInclusion k ⋙ Ind.yoneda)
      (Pi.eval (fun _ : Fin 1 => AnnularColour k) 0) where
  preservesFiniteCoproducts i X := by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨fun n => preservesColimitsOfShape_of_natIso (colourInsertSelfIso 0 X).symm⟩
  preservesFilteredColimits i X := by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (colourInsertSelfIso 0 X).symm⟩
  restriction := ⟨Iso.refl _⟩

/-- Every extension of the inclusion is the identity of the colours up to isomorphism. -/
theorem extension_unique (Ψ : (Fin 1 → AnnularColour k) ⥤ AnnularColour k)
    (h : IsColourExtension (powerInclusion k ⋙ Ind.yoneda) Ψ) :
    Nonempty (Ψ ≅ Pi.eval (fun _ : Fin 1 => AnnularColour k) 0) :=
  h.nonempty_iso (isColourExtension_eval k) (Iso.refl _)

/-- The restriction is natural, so a functor extended by the colours themselves identifies no two
morphisms of tensor powers that differ among the colours. -/
theorem extension_reflects_maps (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ Karoubi (AnnularBarNatan k))
    (h : IsColourExtension (Φ ⋙ Ind.yoneda) (Pi.eval (fun _ : Fin 1 => AnnularColour k) 0))
    {X Y : Fin 1 → ShiftedDottedTL k} (f g : X ⟶ Y) (hfg : Φ.map f = Φ.map g) :
    (powerInclusion k).map f = (powerInclusion k).map g := by
  obtain ⟨e⟩ := h.restriction
  refine Ind.yoneda.map_injective ?_
  exact (cancel_mono (e.hom.app Y)).1
    ((e.hom.naturality f).trans
      ((congrArg (fun m => e.hom.app X ≫ Ind.yoneda.map m) hfg).trans (e.hom.naturality g).symm))

/-- The zero functor is not an extension of the inclusion. -/
theorem not_isColourExtension_zero [Nontrivial k] :
    ¬ IsColourExtension (powerInclusion k ⋙ Ind.yoneda)
      ((Functor.const (Fin 1 → AnnularColour k)).obj (Ind.yoneda.obj (emptySum k))) := by
  intro h
  obtain ⟨e⟩ := h.restriction
  let e' : emptySum k ≅ (powerInclusion k).obj fun _ => ShiftedDottedTL.obj k 0 0 :=
    Ind.yoneda.preimageIso (e.app fun _ => ShiftedDottedTL.obj k 0 0)
  have h0 : e'.hom = 0 := (isInitialEmptySum k).hom_ext _ _
  have h1 := e'.inv_hom_id
  rw [h0, comp_zero] at h1
  exact id_power_ne_zero k h1.symm

/-- A constant functor at a nonzero object is not an extension. -/
theorem not_isColourExtension_const [Nontrivial k] :
    ¬ IsColourExtension
      ((Functor.const (Fin 1 → ShiftedDottedTL k)).obj
        ((toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0))) ⋙ Ind.yoneda)
      ((Functor.const (Fin 1 → AnnularColour k)).obj
        (Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0))))) := by
  intro h
  have := h.preservesFiniteCoproducts 0 fun _ => Ind.yoneda.obj (emptySum k)
  have key : ∀ {E : Type 1} [Category.{0} E] (F : AnnularColour k ⥤ E) [PreservesFiniteCoproducts F]
      (Z : AnnularColour k), IsInitial Z → Nonempty (IsInitial (F.obj Z)) := fun F _ Z hZ => by
    have : PreservesColimitsOfShape (Discrete PEmpty.{1}) F :=
      preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.equivPEmpty (Fin 0))) _
    exact ⟨hZ.isInitialObj F Z⟩
  obtain ⟨h1⟩ := key (Prod.sectR (fun _ : {j : Fin 1 // j ≠ 0} => Ind.yoneda.obj (emptySum k))
      (AnnularColour k) ⋙ colourInsert 0 ⋙ (Functor.const (Fin 1 → AnnularColour k)).obj
        (Ind.yoneda.obj ((toKaroubi _).obj
          ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0))))) _ ((isInitialEmptySum k).isInitialObj Ind.yoneda _)
  have h2 := Ind.yoneda.map_injective (h1.hom_ext (Ind.yoneda.map (𝟙 _)) (Ind.yoneda.map 0))
  exact id_power_ne_zero k h2

/-- Sums are preserved in each variable and not only jointly: the projection of pairs of colours
to the first, which preserves all colimits of pairs, is no extension of anything. -/
theorem not_isColourExtension_projection [Nontrivial k]
    (Φ : (Fin 2 → ShiftedDottedTL k) ⥤ Karoubi (AnnularBarNatan k)) :
    ¬ IsColourExtension (Φ ⋙ Ind.yoneda) (Pi.eval (fun _ : Fin 2 => AnnularColour k) 0) := by
  intro h
  let Y : AnnularColour k :=
    Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0)))
  let X : {j : Fin 2 // j ≠ 1} → AnnularColour k := fun _ => Y
  have := h.preservesFiniteCoproducts 1 X
  have : PreservesColimitsOfShape (Discrete PEmpty.{1})
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert 1 ⋙
        Pi.eval (fun _ : Fin 2 => AnnularColour k) 0) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.equivPEmpty (Fin 0))) _
  have hI : IsInitial Y :=
    (((isInitialEmptySum k).isInitialObj Ind.yoneda _).isInitialObj (Prod.sectR X (AnnularColour k) ⋙
      colourInsert 1 ⋙ Pi.eval (fun _ : Fin 2 => AnnularColour k) 0) _).ofIso
      ((colourInsertOtherIso 1 X 0 (by decide)).app _)
  exact id_power_ne_zero k
    (Ind.yoneda.map_injective (hI.hom_ext (Ind.yoneda.map (𝟙 _)) (Ind.yoneda.map 0)))

/-- An extension of a zero functor takes every tuple of colours to an initial object. -/
theorem extension_of_zero {D : Type 1} [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D]
    (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ D) (Ψ : (Fin 1 → AnnularColour k) ⥤ Ind D)
    (hΦ : ∀ X, IsZero (Φ.obj X)) (h : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ)
    (X : Fin 1 → AnnularColour k) :
    Nonempty (IsInitial (Ψ.obj X)) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := D)
  have hI : IsInitial (Ind.yoneda.obj Z) := hZ.isInitial.isInitialObj Ind.yoneda _
  have hc : ∀ {J : Type} [SmallCategory J] (F : AnnularColour k ⥤ Ind D),
      (F ≅ (Functor.const _).obj (Ind.yoneda.obj Z)) → PreservesColimitsOfShape J F :=
    fun {J} _ F e =>
      haveI : PreservesColimitsOfShape J
          ((Functor.const (AnnularColour k)).obj (Ind.yoneda.obj Z)) :=
        ⟨fun {K} => ⟨fun {c} _ => ⟨{ desc := fun s => hI.to _
                                     fac := fun _ _ => hI.hom_ext _ _
                                     uniq := fun _ _ _ => hI.hom_ext _ _ }⟩⟩⟩
      preservesColimitsOfShape_of_natIso e.symm
  have hzero : IsColourExtension (Φ ⋙ Ind.yoneda)
      ((Functor.const (Fin 1 → AnnularColour k)).obj (Ind.yoneda.obj Z)) :=
    ⟨fun i _ => ⟨fun n => hc _ (NatIso.ofComponents fun _ => Iso.refl _)⟩,
      fun i _ => ⟨fun J _ _ => hc _ (NatIso.ofComponents fun _ => Iso.refl _)⟩,
      ⟨NatIso.ofComponents (fun X => Ind.yoneda.mapIso (hZ.iso (hΦ X))) fun _ =>
        hI.hom_ext _ _⟩⟩
  obtain ⟨e⟩ := h.nonempty_iso hzero (Iso.refl Φ)
  exact ⟨hI.ofIso (e.app X).symm⟩

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive in
/-- A functor to bigraded vector spaces that is additive in each variable, as Khovanov homology with
colours is, extends to colours with values in bigraded vector spaces themselves. -/
theorem exists_extension_bigraded {K : Type} [Field K] {r : ℕ}
    (Φ : (Fin r → ShiftedDottedTL K) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} K))
    (hΦ : ∀ i X, (Prod.sectR X (ShiftedDottedTL K) ⋙ colourInsert i ⋙ Φ).Additive) :
    ∃ Ψ : (Fin r → AnnularColour K) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} K),
      IsColourExtension Φ Ψ :=
  have := GradedModuleObject.hasFiniteBiproducts (k := K) (I := ℤ × ℤ)
  exists_isColourExtension_of_hasFilteredColimits Φ hΦ

end FoamCat.ColouredExtension.Sanity

end
