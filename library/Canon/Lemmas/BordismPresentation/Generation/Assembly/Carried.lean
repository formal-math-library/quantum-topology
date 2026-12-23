/-
From the paragraphs of a model to the 2-cells of a carried homomorphism.
-/
import Canon.Lemmas.BordismPresentation.CarriesComposites
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Fullness on 2-cells of a carried homomorphism

A pseudofunctor which is locally full at two objects is locally full at equivalent ones.  So if a
homomorphism carries a generating model `κ` of a presentation to a model `φ` all of whose 2-cells
between values of sentences are values of paragraphs, it is surjective on all 2-cells.

## Main results

* `BordismPresentation.Generation.full_mapFunctor_of_equivalence`: local fullness moves along
  equivalences.
* `BordismPresentation.Generation.exists_map₂_eq_of_carriesTo`: surjectivity on 2-cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

namespace BordismPresentation.Generation

section LocalFullness

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor which is full between the 1-cells of two objects is full between those of
two equivalent objects. -/
theorem full_mapFunctor_of_equivalence (G : B ⥤ᵖ C) {a a' b b' : B} (E : a ≌ a') (E' : b ≌ b')
    [(G.mapFunctor a b).Full] : (G.mapFunctor a' b').Full := by
  let P : (a' ⟶ b') ≌ (a ⟶ b) := (precompEquivalenceOfIso E.unit E.counit b').trans
    (postcompEquivalenceOfIso E'.counit.symm E'.unit.symm a)
  let u : 𝟙 (G.obj a) ≅ G.map E.hom ≫ G.map E.inv :=
    (G.mapId a).symm ≪≫ G.map₂Iso E.unit ≪≫ G.mapComp _ _
  let c : G.map E.inv ≫ G.map E.hom ≅ 𝟙 (G.obj a') :=
    (G.mapComp _ _).symm ≪≫ G.map₂Iso E.counit ≪≫ G.mapId a'
  let u' : 𝟙 (G.obj b) ≅ G.map E'.hom ≫ G.map E'.inv :=
    (G.mapId b).symm ≪≫ G.map₂Iso E'.unit ≪≫ G.mapComp _ _
  let c' : G.map E'.inv ≫ G.map E'.hom ≅ 𝟙 (G.obj b') :=
    (G.mapComp _ _).symm ≪≫ G.map₂Iso E'.counit ≪≫ G.mapId b'
  let Q : (G.obj a' ⟶ G.obj b') ≌ (G.obj a ⟶ G.obj b) :=
    (precompEquivalenceOfIso u c (G.obj b')).trans
      (postcompEquivalenceOfIso c'.symm u'.symm (G.obj a))
  have e : P.functor ⋙ G.mapFunctor a b ≅ G.mapFunctor a' b' ⋙ Q.functor :=
    NatIso.ofComponents
      (fun x => G.mapComp (E.hom ≫ x) E'.inv ≪≫ whiskerRightIso (G.mapComp E.hom x) _)
      (fun {x y} η => by
        change G.map₂ ((E.hom ◁ η) ▷ E'.inv) ≫ (G.mapComp (E.hom ≫ y) E'.inv).hom ≫
            (G.mapComp E.hom y).hom ▷ G.map E'.inv =
          ((G.mapComp (E.hom ≫ x) E'.inv).hom ≫ (G.mapComp E.hom x).hom ▷ G.map E'.inv) ≫
            (G.map E.hom ◁ G.map₂ η) ▷ G.map E'.inv
        rw [G.map₂_whisker_right, G.map₂_whisker_left]
        simp)
  have : (G.mapFunctor a' b' ⋙ Q.functor).Full := Functor.Full.of_iso e
  exact Functor.Full.of_comp_faithful (G.mapFunctor a' b') Q.functor

/-- A 2-cell may be read between 1-cells equal to its source and target. -/
theorem exists_heq_of_heq {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : f ≍ f') (hg : g ≍ g') (z : f ⟶ g) : ∃ z' : f' ⟶ g', z' ≍ z := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨z, HEq.rfl⟩

end LocalFullness

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}} {Z : SymmetricMonoidalHomomorphism F N} {κ : P.Model F}
  {φ : P.Model N}

/-- If `Z` carries the generating model `κ` to the model `φ` and every 2-cell between values of
sentences under `φ` is the value of a paragraph, then `Z` reaches every 2-cell between the images
of two parallel 1-cells. -/
theorem exists_map₂_eq_of_carriesTo (hκ : κ.IsBiequivalence) (hZ : CarriesComposites Z κ φ)
    (hφ : ∀ {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b)
      (x : φ.sentence f ⟶ φ.sentence g), ∃ p : Paragraph P.gen₂ f g, φ.paragraph p = x)
    (x y : F.carrier) (f g : x ⟶ y) (c : Z.map f ⟶ Z.map g) :
    ∃ a : f ⟶ g, Z.map₂ a = c := by
  obtain ⟨a, ⟨E⟩⟩ := hκ.1 x
  obtain ⟨b, ⟨E'⟩⟩ := hκ.1 y
  have : (Z.toPseudofunctor.mapFunctor (κ.word a) (κ.word b)).Full := by
    refine ⟨fun {h h'} (z : Z.map h ⟶ Z.map h') => ?_⟩
    obtain ⟨k, ⟨i⟩⟩ := hκ.2.1 a b h
    obtain ⟨k', ⟨i'⟩⟩ := hκ.2.1 a b h'
    have key : ∀ z : Z.map (κ.sentence k) ⟶ Z.map (κ.sentence k'),
        ∃ η, Z.map₂ η = z := by
      intro z
      obtain ⟨z', hz'⟩ := exists_heq_of_heq (hZ.word a) (hZ.word b) (hZ.sentence k)
        (hZ.sentence k') z
      obtain ⟨p, hp⟩ := hφ k k' z'
      exact ⟨κ.paragraph p, eq_of_heq ((hZ.paragraph p).trans ((heq_of_eq hp).trans hz'))⟩
    obtain ⟨η, hη⟩ := key ((Z.toPseudofunctor.map₂Iso i).hom ≫ z ≫
      (Z.toPseudofunctor.map₂Iso i').inv)
    refine ⟨i.inv ≫ η ≫ i'.hom, ?_⟩
    change Z.map₂ (i.inv ≫ η ≫ i'.hom) = z
    rw [Z.map₂_comp, Z.map₂_comp, hη]
    change (Z.toPseudofunctor.map₂Iso i).inv ≫
      ((Z.toPseudofunctor.map₂Iso i).hom ≫ z ≫ (Z.toPseudofunctor.map₂Iso i').inv) ≫
        (Z.toPseudofunctor.map₂Iso i').hom = z
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have : (Z.toPseudofunctor.mapFunctor x y).Full :=
    full_mapFunctor_of_equivalence Z.toPseudofunctor E E'
  exact Functor.map_surjective (Z.toPseudofunctor.mapFunctor x y) c

end BordismPresentation.Generation
