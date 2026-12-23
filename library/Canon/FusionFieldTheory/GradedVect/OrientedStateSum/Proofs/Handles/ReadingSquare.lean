/-
Readings along a square of pseudofunctors and readings of pairs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlicedComposition

/-!
# Readings along squares and in pairs

A reading of one family in another, carried along a commutative square of pseudofunctors, is a
reading of the images.  Readings through transfers turn a functor of pairs that takes the two
images of a 1-morphism to its third image into one that takes the two readings to the third.

* `FusionFieldTheory.Handles.HomReading.exists_square_reading`: **readings along a square.**
* `FusionFieldTheory.Handles.nonempty_pairSlice_reading`: **readings of pairs.**
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

universe w v u w' v' u'

noncomputable section

namespace FusionFieldTheory.Handles

namespace HomReading

section Conj

variable {T T' : Type*} [Bicategory T] [Bicategory T'] {ι : Type*} {a b c : ι → T}

/-- Conjugates of conjugates are conjugates. -/
theorem exists_conj_conj (e : ∀ i, Equivalence (b i) (a i)) (d : ∀ i, Equivalence (c i) (b i)) :
    ∃ δ : ∀ i, Equivalence (c i) (a i), ∀ i j,
      Nonempty (conjFunctor (e i) (e j) ⋙ conjFunctor (d i) (d j) ≅ conjFunctor (δ i) (δ j)) := by
  have nat : ∀ {p q r s x y : T} (l : p ⟶ q) (l' : q ⟶ r) {f f' : r ⟶ s} (η : f ⟶ f')
      (g : s ⟶ x) (g' : x ⟶ y),
      l ◁ (l' ◁ η ▷ g) ▷ g' ≫ l ◁ ((α_ l' (f' ≫ g) g').hom ≫ l' ◁ (α_ f' g g').hom) ≫
          (α_ l l' (f' ≫ g ≫ g')).inv =
        (l ◁ ((α_ l' (f ≫ g) g').hom ≫ l' ◁ (α_ f g g').hom) ≫ (α_ l l' (f ≫ g ≫ g')).inv) ≫
          (l ≫ l') ◁ η ▷ (g ≫ g') := by
    intros; bicategory
  exact ⟨fun i => Equivalence.mkOfAdjointifyCounit
    (f := (d i).hom ≫ (e i).hom) (g := (e i).inv ≫ (d i).inv)
    ((d i).unit ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (e i).unit _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (d i).counit _ ≪≫ λ_ _) ≪≫
      (e i).counit), fun i j => ⟨NatIso.ofComponents
    (fun f => whiskerLeftIso (d i).hom (α_ _ _ _ ≪≫ whiskerLeftIso (e i).hom (α_ _ _ _)) ≪≫
      (α_ _ _ _).symm) fun η => nat _ _ η _ _⟩⟩

/-- A pseudofunctor carries conjugates to conjugates. -/
theorem exists_map_conj (F : Pseudofunctor T T') (e : ∀ i, Equivalence (b i) (a i)) :
    ∃ δ : ∀ i, Equivalence (F.obj (b i)) (F.obj (a i)), ∀ i j,
      Nonempty (conjFunctor (e i) (e j) ⋙ F.toPrelaxFunctor.mapFunctor (b i) (b j) ≅
        F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (δ i) (δ j)) := by
  have nat : ∀ {w x y z : T} (l : w ⟶ x) {f f' : x ⟶ y} (η : f ⟶ f') (r : y ⟶ z),
      F.map₂ (l ◁ η ▷ r) ≫ (F.mapComp l (f' ≫ r)).hom ≫ F.map l ◁ (F.mapComp f' r).hom =
        ((F.mapComp l (f ≫ r)).hom ≫ F.map l ◁ (F.mapComp f r).hom) ≫
          F.map l ◁ F.map₂ η ▷ F.map r := by
    intro w x y z l f f' η r
    simp [F.map₂_whisker_left, F.map₂_whisker_right, ← Bicategory.whiskerLeft_comp]
  exact ⟨fun i => Equivalence.mkOfAdjointifyCounit (f := F.map (e i).hom) (g := F.map (e i).inv)
    ((F.mapId _).symm ≪≫ F.map₂Iso (e i).unit ≪≫ F.mapComp _ _)
    ((F.mapComp _ _).symm ≪≫ F.map₂Iso (e i).counit ≪≫ F.mapId _), fun i j =>
    ⟨NatIso.ofComponents
      (fun f => F.mapComp (e i).hom (f ≫ (e j).inv) ≪≫ whiskerLeftIso _ (F.mapComp f (e j).inv))
      fun η => nat (e i).hom η (e j).inv⟩⟩

end Conj

/-- A family is read in a second one through pseudofunctors into one bicategory, the second one by
equivalences of categories of morphisms, at equivalent images. -/
theorem exists_reading_of_pseudofunctor {V U W : Type*} [Bicategory V] [Bicategory U]
    [Bicategory W] {ι : Type*} {v : ι → V} {a : ι → U} (G : Pseudofunctor V W)
    (F : Pseudofunctor U W)
    (hG : ∀ i j, (G.toPrelaxFunctor.mapFunctor (v i) (v j)).IsEquivalence)
    (e : ∀ i, Equivalence (G.obj (v i)) (F.obj (a i))) :
    ∃ R : HomReading a v, ∀ i j, Nonempty (R.hom i j ⋙ G.toPrelaxFunctor.mapFunctor (v i) (v j) ≅
      F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (e i) (e j)) := by
  let E := ofPseudofunctor G v
  have : ∀ i j, (E.hom i j).IsEquivalence := hG
  exact ⟨((ofPseudofunctor F a).conj e).trans E.inverse, fun i j =>
    ⟨Functor.associator (F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (e i) (e j))
        (E.hom i j).inv (E.hom i j) ≪≫
      Functor.isoWhiskerLeft _ (E.hom i j).asEquivalence.counitIso ≪≫ Functor.rightUnitor _⟩⟩

section Square

variable {V B U₁ U₂ W₁ W₂ : Type*} [Bicategory V] [Bicategory B] [Bicategory U₁] [Bicategory U₂]
  [Bicategory W₁] [Bicategory W₂] {ι : Type*} {v : ι → V} {p : ι → B} {a₂ : ι → U₂}
  {a₁ : ι → U₁}

/-- **Readings along a square.** A reading over one side of a commutative square gives one over
the other, and the maps of the square commute with the two. -/
theorem exists_square_reading (G₂ : Pseudofunctor V W₂) (G₁ : Pseudofunctor B W₁)
    (F₂ : Pseudofunctor U₂ W₂) (F₁ : Pseudofunctor U₁ W₁) (χ : Pseudofunctor W₂ W₁)
    (g : ∀ i j, (v i ⟶ v j) ⥤ (p i ⟶ p j)) (h : ∀ i j, (a₂ i ⟶ a₂ j) ⥤ (a₁ i ⟶ a₁ j))
    (hG : ∀ i j, (G₁.toPrelaxFunctor.mapFunctor (p i) (p j)).IsEquivalence)
    {ε : ∀ i, Equivalence (G₁.obj (p i)) (χ.obj (G₂.obj (v i)))}
    (hε : ∀ i j, Nonempty (g i j ⋙ G₁.toPrelaxFunctor.mapFunctor (p i) (p j) ≅
      G₂.toPrelaxFunctor.mapFunctor (v i) (v j) ⋙ χ.toPrelaxFunctor.mapFunctor _ _ ⋙
        conjFunctor (ε i) (ε j)))
    {ε' : ∀ i, Equivalence (χ.obj (F₂.obj (a₂ i))) (F₁.obj (a₁ i))}
    (hε' : ∀ i j, Nonempty (F₂.toPrelaxFunctor.mapFunctor (a₂ i) (a₂ j) ⋙
        χ.toPrelaxFunctor.mapFunctor _ _ ≅
      h i j ⋙ F₁.toPrelaxFunctor.mapFunctor (a₁ i) (a₁ j) ⋙ conjFunctor (ε' i) (ε' j)))
    {e : ∀ i, Equivalence (G₂.obj (v i)) (F₂.obj (a₂ i))} (R : HomReading a₂ v)
    (hR : ∀ i j, Nonempty (R.hom i j ⋙ G₂.toPrelaxFunctor.mapFunctor (v i) (v j) ≅
      F₂.toPrelaxFunctor.mapFunctor (a₂ i) (a₂ j) ⋙ conjFunctor (e i) (e j))) :
    ∃ (δ : ∀ i, Equivalence (G₁.obj (p i)) (F₁.obj (a₁ i))) (R' : HomReading a₁ p), ∀ i j,
      Nonempty (R'.hom i j ⋙ G₁.toPrelaxFunctor.mapFunctor (p i) (p j) ≅
        F₁.toPrelaxFunctor.mapFunctor (a₁ i) (a₁ j) ⋙ conjFunctor (δ i) (δ j)) ∧
      Nonempty (h i j ⋙ R'.hom i j ≅ R.hom i j ⋙ g i j) := by
  obtain ⟨d, hd⟩ := exists_map_conj χ e
  obtain ⟨d', hd'⟩ := exists_conj_conj ε' d
  obtain ⟨δ, hδ⟩ := exists_conj_conj d' ε
  obtain ⟨R', hR'⟩ := exists_reading_of_pseudofunctor G₁ F₁ hG δ
  refine ⟨δ, R', fun i j => ?_⟩
  let G := G₁.toPrelaxFunctor.mapFunctor (p i) (p j)
  have := hG i j
  obtain ⟨r'⟩ := hR' i j
  obtain ⟨s⟩ := hε i j
  obtain ⟨s'⟩ := hε' i j
  obtain ⟨r⟩ := hR i j
  obtain ⟨t⟩ := hd i j
  obtain ⟨t'⟩ := hd' i j
  obtain ⟨u⟩ := hδ i j
  refine ⟨⟨r'⟩, ⟨((Functor.FullyFaithful.ofFullyFaithful G).whiskeringRight _).preimageIso ?_⟩⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (h i j) r' ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ u.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ t'.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ s'.symm) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight r.symm _) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (R.hom i j) s.symm ≪≫ (Functor.associator _ _ _).symm

end Square

/-- A transfer as a reading, at a family of its objects. -/
def ofTransfer {T B : Type*} [Bicategory T] [Bicategory B] {κ : Type} {q : κ → T} {p : κ → B}
    (Φ : Dualizable.HomTransfer q p) {ι : Type*} (f : ι → κ) :
    HomReading (fun i => q (f i)) fun i => p (f i) where
  hom i j := (Φ.equiv (f i) (f j)).functor
  comp i j l := transferCompIso Φ (f i) (f j) (f l)
  idIso i := Φ.idIso (f i)

instance {T B : Type*} [Bicategory T] [Bicategory B] {κ : Type} {q : κ → T} {p : κ → B}
    (Φ : Dualizable.HomTransfer q p) {ι : Type*} (f : ι → κ) (i j : ι) :
    ((ofTransfer Φ f).hom i j).IsEquivalence :=
  (Φ.equiv (f i) (f j)).isEquivalence_functor

end HomReading

/-- **Readings of pairs.** If a functor of pairs takes the first two images of a 1-morphism to the
third, read through transfers it takes the first two readings to the third. -/
theorem nonempty_pairSlice_reading {T₁ T₂ T₃ : Type u} [Bicategory.{w, v} T₁]
    [Bicategory.{w, v} T₂] [Bicategory.{w, v} T₃] {B₁ B₂ B₃ : Type u'} [Bicategory.{w', v'} B₁]
    [Bicategory.{w', v'} B₂] [Bicategory.{w', v'} B₃] {κ : Type} {q₁ : κ → T₁}
    {q₂ : κ → T₂} {q₃ : κ → T₃} {p₁ : κ → B₁} {p₂ : κ → B₂} {p₃ : κ → B₃}
    (Φ₁ : Dualizable.HomTransfer q₁ p₁) (Φ₂ : Dualizable.HomTransfer q₂ p₂)
    (Φ₃ : Dualizable.HomTransfer q₃ p₃)
    (H : ∀ i j, (p₁ i ⟶ p₁ j) × (p₂ i ⟶ p₂ j) ⥤ (p₃ i ⟶ p₃ j)) {i j : κ} {D : Type*}
    [Category D] (R₁ : D ⥤ (p₁ i ⟶ p₁ j)) (R₂ : D ⥤ (p₂ i ⟶ p₂ j)) (R₃ : D ⥤ (p₃ i ⟶ p₃ j))
    (η : R₁.prod' R₂ ⋙ H i j ≅ R₃) :
    Nonempty ((R₁ ⋙ (Φ₁.equiv i j).functor.inv).prod' (R₂ ⋙ (Φ₂.equiv i j).functor.inv) ⋙
        pairSlice Φ₁ Φ₂ Φ₃ H i j ≅ R₃ ⋙ (Φ₃.equiv i j).functor.inv) := by
  let L := (R₁ ⋙ (Φ₁.equiv i j).functor.inv).prod' (R₂ ⋙ (Φ₂.equiv i j).functor.inv) ⋙
    (Φ₁.equiv i j).functor.prod (Φ₂.equiv i j).functor
  let θ : L ≅ R₁.prod' R₂ := NatIso.ofComponents
    (fun d => Iso.prod ((Φ₁.equiv i j).functor.asEquivalence.counitIso.app _)
      ((Φ₂.equiv i j).functor.asEquivalence.counitIso.app _))
    fun f => Prod.ext ((Φ₁.equiv i j).functor.asEquivalence.counitIso.hom.naturality _)
      ((Φ₂.equiv i j).functor.asEquivalence.counitIso.hom.naturality _)
  let ρ : (Φ₃.equiv i j).inverse ≅ (Φ₃.equiv i j).functor.inv :=
    ((Φ₃.equiv i j).fullyFaithfulFunctor.whiskeringRight _).preimageIso
      ((Φ₃.equiv i j).counitIso ≪≫ (Φ₃.equiv i j).functor.asEquivalence.counitIso.symm)
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerRight θ (H i j) ≪≫ η)
    (Φ₃.equiv i j).inverse ≪≫ Functor.isoWhiskerLeft R₃ ρ⟩

end FusionFieldTheory.Handles
