/-
2-cells of a bicategory lying over 2-cells of another along a homomorphism.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.TensorSquares

/-!
# Cells over cells along a homomorphism

Let `F : A ⥤ᵖ D` be a homomorphism of bicategories.  A 1-cell `p` of `A` lies over a 1-cell `u`
of `D`, between ends `e : z ⟶ F X` and `e' : w ⟶ F Y`, by a square `u ≫ e' ≅ e ≫ F p`.  Such
squares compose (`idOver`, `compOver`), and a 2-cell `s` of `A` lies over a 2-cell `t` of `D`
when `t` and `F s` commute with the two squares (`OverCell`).  This relation is closed under the
operations of a bicategory.

If `F` is an equivalence on every category of 1-cells and the end `e` is an equivalence, there is
exactly one 2-cell over a given one (`existsUnique_overCell`), so that structure and axioms
of `D` are reflected in `A`.

## Main definitions

* `CategoryTheory.Pseudofunctor.OverCell`: the relation.
* `CategoryTheory.Pseudofunctor.reflect₂`, `reflect₂Iso`: the 2-cell over a given one.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
  {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}

/-- `LegsComm` only depends on the values of its cells. -/
theorem LegsComm.of_eq {n : u ≫ x' ≅ x ≫ v} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {t t' : u ⟶ u₂}
    {s s' : v ⟶ v₂} (h : LegsComm n n₂ t s) (ht : t = t') (hs : s = s') :
    LegsComm n n₂ t' s' := by
  subst ht hs; exact h

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : A ⥤ᵖ D)

/-- The 2-cell `s` lies over the 2-cell `t`: `t` and `F s` commute with the two squares. -/
def OverCell {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u u' : z ⟶ w}
    {p p' : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (t : u ⟶ u')
    (s : p ⟶ p') : Prop :=
  LegsComm n n' t (F.map₂ s)

/-- An identity lies over an identity. -/
def idOver {z : D} {X : A} (e : z ⟶ F.obj X) : 𝟙 z ≫ e ≅ e ≫ F.map (𝟙 X) :=
  λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (F.mapId X).symm

/-- A composite lies over a composite. -/
def compOver {z w x : D} {X Y Z : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}
    {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} (n : u ≫ e' ≅ e ≫ F.map p)
    (m : v ≫ e'' ≅ e' ≫ F.map q) : (u ≫ v) ≫ e'' ≅ e ≫ F.map (p ≫ q) :=
  sqVPaste n m ≪≫ whiskerLeftIso e (F.mapComp p q).symm

namespace OverCell

variable {F}
variable {z w x y : D} {X Y Z W : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}
  {e₃ : y ⟶ F.obj W}

section Vertical

variable {u u' u'' : z ⟶ w} {p p' p'' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p}
  {n' : u' ≫ e' ≅ e ≫ F.map p'} {n'' : u'' ≫ e' ≅ e ≫ F.map p''}

/-- Identities lie over identities. -/
theorem refl (n : u ≫ e' ≅ e ≫ F.map p) : F.OverCell n n (𝟙 u) (𝟙 p) := by
  simpa [OverCell] using LegsComm.refl n

/-- Composites lie over composites. -/
theorem comp {t : u ⟶ u'} {t' : u' ⟶ u''} {s : p ⟶ p'} {s' : p' ⟶ p''}
    (h : F.OverCell n n' t s) (h' : F.OverCell n' n'' t' s') :
    F.OverCell n n'' (t ≫ t') (s ≫ s') := by
  simpa [OverCell] using LegsComm.comp h h'

/-- Inverses lie over inverses. -/
theorem inv {t : u ≅ u'} {s : p ≅ p'} (h : F.OverCell n n' t.hom s.hom) :
    F.OverCell n' n t.inv s.inv :=
  LegsComm.inv t (F.map₂Iso s) h

end Vertical

/-- A composite square is the pasting of its factors. -/
theorem compOver_legsComm {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) :
    LegsComm (sqVPaste n m) (F.compOver n m) (𝟙 (u ≫ v)) (F.mapComp p q).inv := by
  simp [LegsComm, compOver]

/-- A whiskering on the left lies over a whiskering on the left. -/
theorem whiskerLeft {u : z ⟶ w} {v v' : w ⟶ x} {p : X ⟶ Y} {q q' : Y ⟶ Z}
    (n : u ≫ e' ≅ e ≫ F.map p) {m : v ≫ e'' ≅ e' ≫ F.map q} {m' : v' ≫ e'' ≅ e' ≫ F.map q'}
    {t : v ⟶ v'} {s : q ⟶ q'} (h : F.OverCell m m' t s) :
    F.OverCell (F.compOver n m) (F.compOver n m') (u ◁ t) (p ◁ s) := by
  have h' : LegsComm (sqVPaste n m) (sqVPaste n m') (u ◁ t) (F.map p ◁ F.map₂ s) := by
    simpa using (LegsComm.refl n).sqVPaste h
  have := (LegsComm.inv (Iso.refl _) (F.mapComp p q).symm (compOver_legsComm n m)).comp
    (h'.comp (compOver_legsComm n m'))
  simpa [OverCell, Pseudofunctor.map₂_whisker_left] using this

/-- A whiskering on the right lies over a whiskering on the right. -/
theorem whiskerRight {u u' : z ⟶ w} {v : w ⟶ x} {p p' : X ⟶ Y} {q : Y ⟶ Z}
    {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'} {t : u ⟶ u'} {s : p ⟶ p'}
    (h : F.OverCell n n' t s) (m : v ≫ e'' ≅ e' ≫ F.map q) :
    F.OverCell (F.compOver n m) (F.compOver n' m) (t ▷ v) (s ▷ q) := by
  have h' : LegsComm (sqVPaste n m) (sqVPaste n' m) (t ▷ v) (F.map₂ s ▷ F.map q) := by
    simpa using LegsComm.sqVPaste h (LegsComm.refl m)
  have := (LegsComm.inv (Iso.refl _) (F.mapComp p q).symm (compOver_legsComm n m)).comp
    (h'.comp (compOver_legsComm n' m))
  simpa [OverCell, Pseudofunctor.map₂_whisker_right] using this

/-- The associator lies over the associator. -/
theorem associator_hom {u : z ⟶ w} {v : w ⟶ x} {r : x ⟶ y} {p : X ⟶ Y} {q : Y ⟶ Z} {o : Z ⟶ W}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) (l : r ≫ e₃ ≅ e'' ≫ F.map o) :
    F.OverCell (F.compOver (F.compOver n m) l) (F.compOver n (F.compOver m l)) (α_ u v r).hom
      (α_ p q o).hom := by
  simp only [OverCell, LegsComm, compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Pseudofunctor.map₂_associator, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ v ◁ l.hom ⊗≫ u ◁ m.hom ▷ F.map o ⊗≫
          ((u ≫ e') ◁ (F.mapComp q o).inv ≫ n.hom ▷ F.map (q ≫ o)) ⊗≫
          e ◁ (F.mapComp p (q ≫ o)).inv := by bicategory
    _ = 𝟙 _ ⊗≫ u ◁ v ◁ l.hom ⊗≫ u ◁ m.hom ▷ F.map o ⊗≫
          (n.hom ▷ (F.map q ≫ F.map o) ≫ (e ≫ F.map p) ◁ (F.mapComp q o).inv) ⊗≫
          e ◁ (F.mapComp p (q ≫ o)).inv := by
      rw [whisker_exchange]
    _ = _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ l.hom ⊗≫ u ◁ m.hom ▷ F.map o ⊗≫ n.hom ▷ (F.map q ≫ F.map o) ⊗≫
              e ◁ ((F.mapComp p q).inv ▷ F.map o ≫
                ((F.mapComp (p ≫ q) o).inv ≫ (F.mapComp (p ≫ q) o).hom) ≫
                (F.mapComp p q).hom ▷ F.map o) ⊗≫
              e ◁ (F.map p ◁ (F.mapComp q o).inv ≫ (F.mapComp p (q ≫ o)).inv) := by
          bicategory
        _ = _ := by
          rw [Iso.inv_hom_id, Category.id_comp, inv_hom_whiskerRight]
          bicategory

/-- The inverse associator lies over the inverse associator. -/
theorem associator_inv {u : z ⟶ w} {v : w ⟶ x} {r : x ⟶ y} {p : X ⟶ Y} {q : Y ⟶ Z} {o : Z ⟶ W}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) (l : r ≫ e₃ ≅ e'' ≫ F.map o) :
    F.OverCell (F.compOver n (F.compOver m l)) (F.compOver (F.compOver n m) l) (α_ u v r).inv
      (α_ p q o).inv :=
  inv (associator_hom n m l)

/-- The left unitor lies over the left unitor. -/
theorem leftUnitor_hom {u : z ⟶ w} {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    F.OverCell (F.compOver (F.idOver e) n) n (λ_ u).hom (λ_ p).hom := by
  simp only [OverCell, LegsComm, compOver, idOver, Bicategory.sqVPaste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Pseudofunctor.map₂_left_unitor,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ 𝟙 z ◁ n.hom ⊗≫ 𝟙 (e ≫ F.map p) := by bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 z ◁ n.hom ⊗≫ e ◁ ((F.mapId X).inv ▷ F.map p ≫
          ((F.mapComp (𝟙 X) p).inv ≫ (F.mapComp (𝟙 X) p).hom) ≫
          (F.mapId X).hom ▷ F.map p) ⊗≫ 𝟙 _ := by
      simp only [Iso.inv_hom_id, Category.id_comp, inv_hom_whiskerRight, whiskerLeft_id]
      bicategory
    _ = _ := by bicategory

/-- The inverse left unitor lies over the inverse left unitor. -/
theorem leftUnitor_inv {u : z ⟶ w} {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    F.OverCell n (F.compOver (F.idOver e) n) (λ_ u).inv (λ_ p).inv :=
  inv (leftUnitor_hom n)

/-- The right unitor lies over the right unitor. -/
theorem rightUnitor_hom {u : z ⟶ w} {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    F.OverCell (F.compOver n (F.idOver e')) n (ρ_ u).hom (ρ_ p).hom := by
  simp only [OverCell, LegsComm, compOver, idOver, Bicategory.sqVPaste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Pseudofunctor.map₂_right_unitor,
    whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ n.hom ▷ 𝟙 (F.obj Y) ⊗≫ 𝟙 (e ≫ F.map p) := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ 𝟙 (F.obj Y) ⊗≫ e ◁ (F.map p ◁ (F.mapId Y).inv ≫
          ((F.mapComp p (𝟙 Y)).inv ≫ (F.mapComp p (𝟙 Y)).hom) ≫
          F.map p ◁ (F.mapId Y).hom) ⊗≫ 𝟙 _ := by
      simp only [Iso.inv_hom_id, Category.id_comp, whiskerLeft_inv_hom, whiskerLeft_id]
      bicategory
    _ = 𝟙 _ ⊗≫ (n.hom ▷ 𝟙 (F.obj Y) ≫ (e ≫ F.map p) ◁ (F.mapId Y).inv) ⊗≫
          e ◁ (F.mapComp p (𝟙 Y)).inv ⊗≫
          e ◁ ((F.mapComp p (𝟙 Y)).hom ≫ F.map p ◁ (F.mapId Y).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The inverse right unitor lies over the inverse right unitor. -/
theorem rightUnitor_inv {u : z ⟶ w} {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    F.OverCell n (F.compOver n (F.idOver e')) (ρ_ u).inv (ρ_ p).inv :=
  inv (rightUnitor_hom n)

end OverCell

section Image

variable {X Y Z : A}

/-- A 2-cell lies over its image. -/
theorem overCell_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    F.OverCell (idNat (F.map f)) (idNat (F.map g)) (F.map₂ η) η :=
  LegsComm.idNat _

/-- An identity lies over the unit comparison. -/
theorem overCell_mapId (X : A) :
    F.OverCell (idNat (F.map (𝟙 X))) (F.idOver (𝟙 (F.obj X))) (F.mapId X).hom (𝟙 (𝟙 X)) := by
  simp only [OverCell, LegsComm, idOver, Bicategory.idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]
  simp [unitors_equal]

/-- An identity lies over the composition comparison. -/
theorem overCell_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.OverCell (idNat (F.map (f ≫ g))) (F.compOver (idNat (F.map f)) (idNat (F.map g)))
      (F.mapComp f g).hom (𝟙 (f ≫ g)) := by
  simp only [OverCell, LegsComm, compOver, Bicategory.sqVPaste, Bicategory.idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_id, whiskerLeft_id,
    Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapComp f g).hom ≫ (F.mapComp f g).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Image

section Reflect

variable [∀ a b : A, (F.mapFunctor a b).IsEquivalence]
variable {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}

/-- If the first end is an equivalence, exactly one 2-cell lies over a given one. -/
theorem existsUnique_overCell (he : Bicategory.IsEquivalence e) {u u' : z ⟶ w} {p p' : X ⟶ Y}
    (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (t : u ⟶ u') :
    ∃! s : p ⟶ p', F.OverCell n n' t s := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := he
  let G := F.mapFunctor X Y ⋙ precomp (F.obj Y) e
  have : (precomp (F.obj Y) e).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
      (F.obj Y)).isEquivalence_functor
  have : G.IsEquivalence := inferInstanceAs (F.mapFunctor X Y ⋙ _).IsEquivalence
  have key : ∀ s : p ⟶ p', F.OverCell n n' t s ↔ G.map s = n.inv ≫ t ▷ e' ≫ n'.hom := fun s => by
    constructor
    · intro h
      exact (Iso.eq_inv_comp n).2 h.symm
    · intro h
      exact ((Iso.eq_inv_comp n).1 h).symm
  obtain ⟨s, hs⟩ := G.map_surjective (n.inv ≫ t ▷ e' ≫ n'.hom)
  exact ⟨s, (key s).2 hs, fun s' hs' => G.map_injective (((key s').1 hs').trans hs.symm)⟩

/-- The 2-cell over a given one. -/
noncomputable def reflect₂ (he : Bicategory.IsEquivalence e) {u u' : z ⟶ w} {p p' : X ⟶ Y}
    (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (t : u ⟶ u') : p ⟶ p' :=
  (F.existsUnique_overCell he n n' t).choose

/-- The chosen 2-cell lies over the given one. -/
theorem overCell_reflect₂ (he : Bicategory.IsEquivalence e) {u u' : z ⟶ w} {p p' : X ⟶ Y}
    (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (t : u ⟶ u') :
    F.OverCell n n' t (F.reflect₂ he n n' t) :=
  (F.existsUnique_overCell he n n' t).choose_spec.1

variable {F} in
/-- Two 2-cells over the same one are equal. -/
theorem OverCell.unique (he : Bicategory.IsEquivalence e) {u u' : z ⟶ w} {p p' : X ⟶ Y}
    {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'} {t t' : u ⟶ u'} {s s' : p ⟶ p'}
    (h : F.OverCell n n' t s) (h' : F.OverCell n n' t' s') (ht : t = t') : s = s' := by
  subst ht
  exact (F.existsUnique_overCell he n n' t).unique h h'

/-- The invertible 2-cell over a given one. -/
@[simps]
noncomputable def reflect₂Iso (he : Bicategory.IsEquivalence e) {u u' : z ⟶ w} {p p' : X ⟶ Y}
    (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (t : u ≅ u') : p ≅ p' where
  hom := F.reflect₂ he n n' t.hom
  inv := F.reflect₂ he n' n t.inv
  hom_inv_id := OverCell.unique he ((F.overCell_reflect₂ he n n' t.hom).comp
    (F.overCell_reflect₂ he n' n t.inv)) (OverCell.refl n) t.hom_inv_id
  inv_hom_id := OverCell.unique he ((F.overCell_reflect₂ he n' n t.inv).comp
    (F.overCell_reflect₂ he n n' t.hom)) (OverCell.refl n') t.inv_hom_id

/-- Every 1-cell out of an end that is an equivalence has a 1-cell over it. -/
theorem exists_over (he : Bicategory.IsEquivalence e) (u : z ⟶ w) (e' : w ⟶ F.obj Y) :
    ∃ p : X ⟶ Y, Nonempty (u ≫ e' ≅ e ≫ F.map p) := by
  obtain ⟨r, ⟨η⟩, -⟩ := he
  exact ⟨(F.mapFunctor X Y).objPreimage (r ≫ u ≫ e'), ⟨(λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso e ((F.mapFunctor X Y).objObjPreimageIso (r ≫ u ≫ e')).symm⟩⟩

/-- A 1-cell over an equivalence, between ends that are equivalences, is an equivalence. -/
theorem isEquivalence_of_over (he : Bicategory.IsEquivalence e) (he' : Bicategory.IsEquivalence e')
    {u : z ⟶ w} (hu : Bicategory.IsEquivalence u) {p : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) :
    Bicategory.IsEquivalence p := by
  obtain ⟨u', ⟨η⟩, ⟨ε⟩⟩ := hu
  obtain ⟨q, ⟨m⟩⟩ := F.exists_over he' u' e
  exact ⟨q, ⟨F.reflect₂Iso he (F.idOver e) (F.compOver n m) η⟩,
    ⟨F.reflect₂Iso he' (F.compOver m n) (F.idOver e') ε⟩⟩

end Reflect

section Under

variable {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}

/-- If the second end is an equivalence, exactly one 2-cell lies under a given one. -/
theorem existsUnique_underCell (he' : Bicategory.IsEquivalence e') {u u' : z ⟶ w}
    {p p' : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (s : p ⟶ p') :
    ∃! t : u ⟶ u', F.OverCell n n' t s := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := he'
  have : (postcomp z e').IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence z).isEquivalence_functor
  have key : ∀ t : u ⟶ u', F.OverCell n n' t s ↔
      (postcomp z e').map t = n.hom ≫ e ◁ F.map₂ s ≫ n'.inv := fun t => by
    constructor
    · intro h
      exact ((Iso.eq_comp_inv n').2 h).trans (Category.assoc _ _ _)
    · intro h
      exact (Iso.eq_comp_inv n').1 (h.trans (Category.assoc _ _ _).symm)
  obtain ⟨t, ht⟩ := (postcomp z e').map_surjective (n.hom ≫ e ◁ F.map₂ s ≫ n'.inv)
  exact ⟨t, (key t).2 ht, fun t' ht' =>
    (postcomp z e').map_injective (((key t').1 ht').trans ht.symm)⟩

/-- Every 1-cell into an end that is an equivalence has a 1-cell under it. -/
theorem exists_under (he' : Bicategory.IsEquivalence e') (e : z ⟶ F.obj X) (p : X ⟶ Y) :
    ∃ u : z ⟶ w, Nonempty (u ≫ e' ≅ e ≫ F.map p) := by
  obtain ⟨r, -, ⟨ε⟩⟩ := he'
  exact ⟨(e ≫ F.map p) ≫ r, ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ε ≪≫ ρ_ _⟩⟩

end Under

end CategoryTheory.Pseudofunctor
