/-
Values on systems of discs along a braided functor of labels.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Value
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Change of labels

A comparison along a monoidal functor `F` of labels is an isomorphism between values on labels in
the source and the values at their images, under which the three operations correspond up to the
comparisons of tensor products and units of `F`. Isomorphisms built from casts, transports and
operations then correspond along any morphisms of tuples. If transformations between the values
are determined at images of `F`, and `F` is braided and commutes with twists, the laws pass to all
labels of the target.

## Main definitions

* `DiscSystem.TupleHom`: morphisms of tuples along a functor.
* `DiscSystem.LabelComparison`: the comparisons, with `LabelComparison.Related`.

## Main results

* `DiscSystem.LabelComparison.laws_of_dense`: the laws at images give the laws at all labels.
-/

open CategoryTheory MonoidalCategory Canon DiscConfiguration
open Functor.OplaxMonoidal

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uA vA uB vB uE vE

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]

/-- The functor on tuples of a functor of labels. -/
abbrev piMap (F : A ⥤ B) (r : ℕ) : (Fin r → A) ⥤ (Fin r → B) :=
  Functor.pi fun _ : Fin r => F

/-- A morphism of tuples along a functor of labels. -/
abbrev TupleHom (F : A ⥤ B) {r : ℕ} (X : Fin r → A) (X' : Fin r → B) :=
  (piMap F r).obj X ⟶ X'

namespace TupleHom

variable {F : A ⥤ B} {r : ℕ}

/-- The morphism of tuples with one more entry in front. -/
def cons {a : A} {a' : B} {T : Fin r → A} {T' : Fin r → B} (f : F.obj a ⟶ a')
    (g : TupleHom F T T') : TupleHom F (Fin.cons a T) (Fin.cons a' T') :=
  Fin.cases f g

variable [MonoidalCategory A] [MonoidalCategory B] [F.OplaxMonoidal]

/-- The morphism of tuples with the first two entries multiplied. -/
def merge {X : Fin (r + 2) → A} {X' : Fin (r + 2) → B} (i : TupleHom F X X') :
    TupleHom F ((DiscTuple.merge A r).obj X) ((DiscTuple.merge B r).obj X') :=
  cons (δ F _ _ ≫ (i 0 ⊗ₘ i (Fin.succ 0))) fun m => i m.succ.succ

/-- The morphism of tuples with the unit put in front. -/
def addUnit {X : Fin r → A} {X' : Fin r → B} (i : TupleHom F X X') :
    TupleHom F (Fin.cons (𝟙_ A) X) (Fin.cons (𝟙_ B) X') :=
  cons (η F) i

theorem merge_eq {X : Fin (r + 2) → A} {X' : Fin (r + 2) → B} (i : TupleHom F X X') :
    merge i = merge (F := F) (X := X) (𝟙 ((piMap F (r + 2)).obj X)) ≫
      (DiscTuple.merge B r).map i := by
  funext m
  induction m using Fin.cases with
  | zero =>
    change δ F _ _ ≫ _ = (δ F _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (i 0 ⊗ₘ i (Fin.succ 0))
    simp
  | succ m =>
    change i m.succ.succ = 𝟙 _ ≫ i m.succ.succ
    simp

theorem addUnit_eq {X : Fin r → A} {X' : Fin r → B} (i : TupleHom F X X') :
    addUnit i = addUnit (F := F) (X := X) (𝟙 ((piMap F r).obj X)) ≫
      (DiscTuple.addUnit B r).map i := by
  funext m
  induction m using Fin.cases with
  | zero => exact (Category.comp_id _).symm
  | succ m => exact (Category.id_comp _).symm

end TupleHom

variable [MonoidalCategory A] [MonoidalCategory B] {S : DiscSystem.{uY}} {E : Type uE}
  [Category.{vE} E] {V : Value S A E} {V' : Value S B E}

/-- An isomorphism of values along a monoidal functor of labels, compatible with the
operations. -/
structure LabelComparison (O : Ops V) (O' : Ops V') (F : A ⥤ B) [F.OplaxMonoidal] where
  /-- The isomorphisms of values. -/
  app : ∀ r, V r ≅ V' r ⋙ (Functor.whiskeringLeft _ _ E).obj (piMap F r)
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A),
    (O.relabelAt τ e X).hom ≫ ((app r).hom.app ⟨e⟩).app X =
      ((app r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩).app (X ∘ τ) ≫
        (O'.relabelAt τ e ((piMap F r).obj X)).hom
  fuse_comm : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A),
    (O.fuseAt e X).hom ≫ ((app (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) ≫
        ((V' (r + 1)).obj ⟨e⟩).map (TupleHom.merge (F := F) (X := X) (𝟙 ((piMap F _).obj X))) =
      ((app (r + 2)).hom.app ⟨S.pre (pair r) e⟩).app X ≫
        (O'.fuseAt e ((piMap F _).obj X)).hom
  unit_comm : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A),
    (O.unitAt e X).hom ≫ ((app (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) ≫
        ((V' (r + 1)).obj ⟨e⟩).map (TupleHom.addUnit (F := F) (X := X) (𝟙 ((piMap F _).obj X))) =
      ((app r).hom.app ⟨S.pre (drop r) e⟩).app X ≫
        (O'.unitAt e ((piMap F _).obj X)).hom

namespace LabelComparison

omit [MonoidalCategory B] in
theorem comp_id_comm {a b : B} (v : a ⟶ b) : v ≫ 𝟙 b = 𝟙 a ≫ v :=
  (Category.comp_id v).trans (Category.id_comp v).symm

/-- Values compare with themselves along the identity of the labels. -/
def refl (O' : Ops V') : LabelComparison O' O' (𝟭 B) where
  app r := NatIso.ofComponents
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => comp_id_comm _)
    fun _ => NatTrans.ext (funext fun _ => comp_id_comm _)
  relabel_comm τ e X := (Category.comp_id _).trans (Category.id_comp _).symm
  fuse_comm {r} e X := by
    have h : TupleHom.merge (F := 𝟭 B) (X := X) (𝟙 ((piMap (𝟭 B) _).obj X)) = 𝟙 _ := by
      funext m
      induction m using Fin.cases with
      | zero =>
        change 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
        simp
      | succ m => rfl
    change (O'.fuseAt e X).hom ≫ 𝟙 _ ≫ ((V' (r + 1)).obj ⟨e⟩).map _ =
      𝟙 _ ≫ (O'.fuseAt e X).hom
    rw [h]
    exact ((_ ≫= (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _))).trans
      (comp_id_comm _)
  unit_comm {r} e X := by
    have h : TupleHom.addUnit (F := 𝟭 B) (X := X) (𝟙 ((piMap (𝟭 B) _).obj X)) = 𝟙 _ := by
      funext m
      induction m using Fin.cases with
      | zero => rfl
      | succ m => rfl
    change (O'.unitAt e X).hom ≫ 𝟙 _ ≫ ((V' (r + 1)).obj ⟨e⟩).map _ =
      𝟙 _ ≫ (O'.unitAt e X).hom
    rw [h]
    exact ((_ ≫= (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _))).trans
      (comp_id_comm _)

variable {O : Ops V} {O' : Ops V'} {F : A ⥤ B} [F.OplaxMonoidal] (κ : LabelComparison O O' F)

/-- Isomorphisms of values corresponding under a comparison along morphisms of tuples. -/
def Related {p q : ℕ} {x : S.Y p} {y : S.Y q} {X : Fin p → A} {Y : Fin q → A}
    {X' : Fin p → B} {Y' : Fin q → B} (f : V.obj x X ≅ V.obj y Y)
    (f' : V'.obj x X' ≅ V'.obj y Y') (i : TupleHom F X X') (j : TupleHom F Y Y') : Prop :=
  f.hom ≫ ((κ.app q).hom.app ⟨y⟩).app Y ≫ ((V' q).obj ⟨y⟩).map j =
    ((κ.app p).hom.app ⟨x⟩).app X ≫ ((V' p).obj ⟨x⟩).map i ≫ f'.hom

variable {κ}

section Composites

variable {p q t : ℕ} {x : S.Y p} {y : S.Y q} {z : S.Y t} {X : Fin p → A} {Y : Fin q → A}
  {Z : Fin t → A} {X' : Fin p → B} {Y' : Fin q → B} {Z' : Fin t → B} {i : TupleHom F X X'}
  {j : TupleHom F Y Y'} {l : TupleHom F Z Z'}

theorem Related.trans {f : V.obj x X ≅ V.obj y Y} {f' : V'.obj x X' ≅ V'.obj y Y'}
    {g : V.obj y Y ≅ V.obj z Z} {g' : V'.obj y Y' ≅ V'.obj z Z'} (hf : κ.Related f f' i j)
    (hg : κ.Related g g' j l) : κ.Related (f ≪≫ g) (f' ≪≫ g') i l := by
  unfold Related at *
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hg, reassoc_of% hf]

theorem Related.congr {f : V.obj x X ≅ V.obj y Y} {f' : V'.obj x X' ≅ V'.obj y Y'}
    {i' : TupleHom F X X'} (hf : κ.Related f f' i j) (h : ∀ m, i m = i' m) :
    κ.Related f f' i' j :=
  (funext h : i = i') ▸ hf

/-- Isomorphisms corresponding to equal ones along an isomorphism of tuples are equal. -/
theorem Related.eq {f g : V.obj x X ≅ V.obj y Y} {f' g' : V'.obj x X' ≅ V'.obj y Y'}
    (hi : ∀ m, IsIso (i m)) (hf : κ.Related f f' i j) (hg : κ.Related g g' i j) (h : f = g) :
    f' = g' := by
  have : IsIso i := (Pi.isoMk fun m => asIso (i m)).isIso_hom
  subst h
  exact Iso.ext ((cancel_epi _).1 ((cancel_epi _).1 (hf.symm.trans hg)))

end Composites

variable {r : ℕ}

theorem related_cast {e e' : S.Y r} {X Y : Fin r → A} {X' Y' : Fin r → B} (he : e = e')
    (hX : X = Y) (hX' : X' = Y') {i : TupleHom F X X'} {j : TupleHom F Y Y'}
    (h : ∀ m, i m ≫ eqToHom (congrFun hX' m) =
      eqToHom (congrArg F.obj (congrFun hX m)) ≫ j m) :
    κ.Related (V.cast he hX) (V'.cast he hX') i j := by
  subst he hX hX'
  have : i = j := funext fun m => by simpa using (h m).trans (Category.id_comp _)
  subst this
  simp [Related, Value.cast]

theorem related_relabelAt (τ : Equiv.Perm (Fin r)) (e : S.Y r) {X : Fin r → A} {X' : Fin r → B}
    (j : TupleHom F X X') :
    κ.Related (O.relabelAt τ e X) (O'.relabelAt τ e X') (fun m => j (τ m)) j := by
  unfold Related
  rw [reassoc_of% κ.relabel_comm τ e X]
  exact (Category.assoc _ _ _).trans (_ ≫= (((O'.relabel τ).hom.app ⟨e⟩).naturality j).symm)

theorem related_fuseAt (e : S.Y (r + 1)) {X : Fin (r + 2) → A} {X' : Fin (r + 2) → B}
    (i : TupleHom F X X') :
    κ.Related (O.fuseAt e X) (O'.fuseAt e X') i (TupleHom.merge i) := by
  unfold Related
  rw [TupleHom.merge_eq, Functor.map_comp, reassoc_of% κ.fuse_comm e X]
  exact _ ≫= (((O'.fuse r).hom.app ⟨e⟩).naturality i).symm

theorem related_unitAt (e : S.Y (r + 1)) {X : Fin r → A} {X' : Fin r → B}
    (i : TupleHom F X X') :
    κ.Related (O.unitAt e X) (O'.unitAt e X') i (TupleHom.addUnit i) := by
  unfold Related
  refine (_ ≫= _ ≫= (congrArg _ (TupleHom.addUnit_eq i)).trans
    (((V' (r + 1)).obj ⟨e⟩).map_comp _ _)).trans ?_
  refine ((reassoc_of% (κ.unit_comm e X)) _).trans ?_
  exact _ ≫= (((O'.unit r).hom.app ⟨e⟩).naturality i).symm

theorem related_mapIso (e : S.Y r) {X Y : Fin r → A} {X' Y' : Fin r → B} (f : X ≅ Y)
    (f' : X' ≅ Y') {i : TupleHom F X X'} (j : TupleHom F Y Y')
    (h : ∀ m, F.map (f.hom m) ≫ j m = i m ≫ f'.hom m) :
    κ.Related (V.mapIso e f) (V'.mapIso e f') i j := by
  have hn := ((κ.app r).hom.app ⟨e⟩).naturality f.hom
  unfold Related
  refine ((reassoc_of% hn) _).trans (_ ≫= ?_)
  refine Eq.trans ?_ (((V' r).obj ⟨e⟩).map_comp i f'.hom)
  exact ((((V' r).obj ⟨e⟩).map_comp _ _).symm).trans
    (congrArg ((V' r).obj ⟨e⟩).map (funext h))

theorem related_transportMotion {s : ℕ} (m : DiscMotion s r) (e : S.Y r) {x y : S.Y s}
    (hx : S.pre (m.config 0) e = x) (hy : S.pre (m.config 1) e = y) {X : Fin s → A}
    {X' : Fin s → B} (i : TupleHom F X X') :
    κ.Related (V.transportMotion m e hx hy X) (V'.transportMotion m e hx hy X') i i := by
  let p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (S.motionPath m e hx hy)
  have h : (V.transportMotion m e hx hy X).hom ≫ ((κ.app s).hom.app ⟨y⟩).app X =
      ((κ.app s).hom.app ⟨x⟩).app X ≫ ((V' s).map p).app ((piMap F s).obj X) :=
    congr_app ((κ.app s).hom.naturality p) X
  unfold Related
  rw [reassoc_of% h]
  refine (_ ≫= ?_)
  exact (((V' s).map p).naturality i).symm


section Standard

variable {q r : ℕ} {y : S.Y q} {Y : Fin q → A} {Y' : Fin q → B} {l : TupleHom F Y Y'}

theorem related_castFamily {e e' : S.Y r} {X : Fin r → A} {X' : Fin r → B} (he : e = e')
    (i : TupleHom F X X') :
    κ.Related (V.cast (X := X) he rfl) (V'.cast (X := X') he rfl) i i :=
  related_cast he rfl rfl fun _ => comp_id_comm _

theorem related_fuseCons (e : S.Y (r + 1)) {a b : A} {T : Fin r → A} {a' b' : B}
    {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (uT : TupleHom F T T') :
    κ.Related (O.fuseAt e (Fin.cons a (Fin.cons b T))) (O'.fuseAt e (Fin.cons a' (Fin.cons b' T')))
      (TupleHom.cons u₀ (TupleHom.cons u₁ uT)) (TupleHom.cons (δ F a b ≫ (u₀ ⊗ₘ u₁)) uT) :=
  related_fuseAt e _

/-- A cast and the renumbering `swapFirst` carry morphisms of tuples to renumbered ones. -/
theorem related_swapFirst {e : S.Y (r + 2)} {x : S.Y (r + 2)}
    (he : x = S.pre (DiscConfiguration.relabel (swapFirst r)) e) {a b : A} {T : Fin r → A}
    {a' b' : B} {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (uT : TupleHom F T T')
    {g : V.obj e (Fin.cons b (Fin.cons a T)) ≅ V.obj y Y}
    {g' : V'.obj e (Fin.cons b' (Fin.cons a' T')) ≅ V'.obj y Y'}
    (hg : κ.Related g g' (TupleHom.cons u₁ (TupleHom.cons u₀ uT)) l) :
    κ.Related
      (V.cast he (X := Fin.cons a (Fin.cons b T))
        (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) e _ ≪≫ g)
      (V'.cast he (X := Fin.cons a' (Fin.cons b' T'))
        (X' := Fin.cons b' (Fin.cons a' T') ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O'.relabelAt (swapFirst r) e _ ≪≫ g')
      (TupleHom.cons u₀ (TupleHom.cons u₁ uT)) l :=
  ((related_cast he _ _ (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (fun _ => comp_id_comm _)))).trans
    ((related_relabelAt _ e (TupleHom.cons u₁ (TupleHom.cons u₀ uT))).trans hg))

/-- A cast and the renumbering `swapOuter` carry morphisms of tuples to renumbered ones. -/
theorem related_swapOuter {e : S.Y (r + 3)} {x : S.Y (r + 3)}
    (he : x = S.pre (DiscConfiguration.relabel (swapOuter r)) e) {a b c : A} {T : Fin r → A}
    {a' b' c' : B} {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (u₂ : F.obj c ⟶ c')
        (uT : TupleHom F T T')
    {g : V.obj e (Fin.cons c (Fin.cons b (Fin.cons a T))) ≅ V.obj y Y}
    {g' : V'.obj e (Fin.cons c' (Fin.cons b' (Fin.cons a' T'))) ≅ V'.obj y Y'}
    (hg : κ.Related g g' (TupleHom.cons u₂ (TupleHom.cons u₁ (TupleHom.cons u₀ uT))) l) :
    κ.Related
      (V.cast he (X := Fin.cons a (Fin.cons b (Fin.cons c T)))
        (X' := Fin.cons c (Fin.cons b (Fin.cons a T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        O.relabelAt (swapOuter r) e _ ≪≫ g)
      (V'.cast he (X := Fin.cons a' (Fin.cons b' (Fin.cons c' T')))
        (X' := Fin.cons c' (Fin.cons b' (Fin.cons a' T')) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        O'.relabelAt (swapOuter r) e _ ≪≫ g')
      (TupleHom.cons u₀ (TupleHom.cons u₁ (TupleHom.cons u₂ uT))) l :=
  ((related_cast he _ _ (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (fun _ => comp_id_comm _))))).trans
    ((related_relabelAt _ e (TupleHom.cons u₂ (TupleHom.cons u₁ (TupleHom.cons u₀ uT)))).trans hg))

/-- A cast and the renumbering `rotateThree` carry morphisms of tuples to renumbered ones. -/
theorem related_rotateThree {e : S.Y (r + 3)} {x : S.Y (r + 3)}
    (he : x = S.pre (DiscConfiguration.relabel (rotateThree r)) e) {a b c : A} {T : Fin r → A}
    {a' b' c' : B} {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (u₂ : F.obj c ⟶ c')
        (uT : TupleHom F T T')
    {g : V.obj e (Fin.cons b (Fin.cons c (Fin.cons a T))) ≅ V.obj y Y}
    {g' : V'.obj e (Fin.cons b' (Fin.cons c' (Fin.cons a' T'))) ≅ V'.obj y Y'}
    (hg : κ.Related g g' (TupleHom.cons u₁ (TupleHom.cons u₂ (TupleHom.cons u₀ uT))) l) :
    κ.Related
      (V.cast he (X := Fin.cons a (Fin.cons b (Fin.cons c T)))
        (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
        (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        O.relabelAt (rotateThree r) e _ ≪≫ g)
      (V'.cast he (X := Fin.cons a' (Fin.cons b' (Fin.cons c' T')))
        (X' := Fin.cons b' (Fin.cons c' (Fin.cons a' T')) ∘ rotateThree r)
        (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        O'.relabelAt (rotateThree r) e _ ≪≫ g')
      (TupleHom.cons u₀ (TupleHom.cons u₁ (TupleHom.cons u₂ uT))) l :=
  ((related_cast he _ _ (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (fun _ => comp_id_comm _))))).trans
    ((related_relabelAt _ e (TupleHom.cons u₁ (TupleHom.cons u₂ (TupleHom.cons u₀ uT)))).trans hg))

/-- A cast and the renumbering `reverseFour` carry morphisms of tuples to renumbered ones. -/
theorem related_reverseFour {e : S.Y (r + 4)} {x : S.Y (r + 4)}
    (he : x = S.pre (DiscConfiguration.relabel (reverseFour r)) e) {a b c d : A} {T : Fin r → A}
    {a' b' c' d' : B} {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (u₂ : F.obj c ⟶ c')
        (u₃ : F.obj d ⟶ d') (uT : TupleHom F T T')
    {g : V.obj e (Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T)))) ≅ V.obj y Y}
    {g' : V'.obj e (Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T')))) ≅ V'.obj y Y'}
    (hg : κ.Related g g'
      (TupleHom.cons u₃ (TupleHom.cons u₂ (TupleHom.cons u₁ (TupleHom.cons u₀ uT)))) l) :
    κ.Related
      (V.cast he (X := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))))
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
        O.relabelAt (reverseFour r) e _ ≪≫ g)
      (V'.cast he (X := Fin.cons a' (Fin.cons b' (Fin.cons c' (Fin.cons d' T'))))
        (X' := Fin.cons d' (Fin.cons c' (Fin.cons b' (Fin.cons a' T'))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
        O'.relabelAt (reverseFour r) e _ ≪≫ g')
      (TupleHom.cons u₀ (TupleHom.cons u₁ (TupleHom.cons u₂ (TupleHom.cons u₃ uT)))) l :=
  ((related_cast he _ _ (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (Fin.cases (comp_id_comm _)
          (fun _ => comp_id_comm _)))))).trans
    ((related_relabelAt _ e
      (TupleHom.cons u₃ (TupleHom.cons u₂ (TupleHom.cons u₁ (TupleHom.cons u₀ uT))))).trans hg))

/-- A cast followed by a last renumbering `swapFirst`. -/
theorem related_swapFirst_last {e : S.Y (r + 2)} {x : S.Y (r + 2)}
    (he : x = S.pre (DiscConfiguration.relabel (swapFirst r)) e) {a b : A} {T : Fin r → A}
    {a' b' : B} {T' : Fin r → B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b') (uT : TupleHom F T T') :
    κ.Related
      (V.cast he (X := Fin.cons a (Fin.cons b T)) (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫ O.relabelAt (swapFirst r) e _)
      (V'.cast he (X := Fin.cons a' (Fin.cons b' T'))
        (X' := Fin.cons b' (Fin.cons a' T') ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫ O'.relabelAt (swapFirst r) e _)
      (TupleHom.cons u₀ (TupleHom.cons u₁ uT)) (TupleHom.cons u₁ (TupleHom.cons u₀ uT)) :=
  (related_cast he _ _ (Fin.cases (comp_id_comm _)
    (Fin.cases (comp_id_comm _)
      fun _ => comp_id_comm _))).trans
    (related_relabelAt _ e (TupleHom.cons u₁ (TupleHom.cons u₀ uT)))

theorem related_mapIsoCons (e : S.Y (r + 1)) {a b : A} {a' b' : B} {T : Fin r → A}
    {T' : Fin r → B} (f : a ≅ b) (f' : a' ≅ b') {u : F.obj a ⟶ a'} (v : F.obj b ⟶ b')
    (uT : TupleHom F T T') (h : F.map f.hom ≫ v = u ≫ f'.hom) :
    κ.Related (V.mapIso e (DiscTuple.consIso f T)) (V'.mapIso e (DiscTuple.consIso f' T'))
      (TupleHom.cons u uT) (TupleHom.cons v uT) := by
  refine related_mapIso e _ _ _ fun m => ?_
  induction m using Fin.cases with
  | zero => exact h
  | succ m =>
    exact (((CategoryTheory.Functor.map_id F _) =≫ _).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm

omit κ [MonoidalCategory A] [MonoidalCategory B] [F.OplaxMonoidal] in
theorem related_index {n : ℕ} {X : Fin n → A} {X' : Fin n → B} (u : TupleHom F X X')
    {a b : Fin n} (h : a = b) :
    u a ≫ eqToHom (congrArg X' h) = eqToHom (congrArg (fun m => F.obj (X m)) h) ≫ u b := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact (Category.id_comp _).symm

end Standard

section Dense

variable (F) in
/-- Endomorphisms of the values at the tuples renumbered by a permutation are determined at the
images of `F`. -/
def IsDenseAt {n : ℕ} (x : S.Y n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n))
    (φ : DiscTuple.relabel B σ ⋙ (V' n).obj ⟨x⟩ ⟶ DiscTuple.relabel B σ ⋙ (V' n).obj ⟨x⟩),
    (∀ X₀ : Fin n → A, φ.app ((piMap F n).obj X₀) = 𝟙 _) → φ = 𝟙 _

variable {n q : ℕ} {x : S.Y n} {y : S.Y q}

omit [MonoidalCategory A] [F.OplaxMonoidal] in
theorem eq_of_natural_tuple (hd : IsDenseAt (V' := V') F x) (σ : Equiv.Perm (Fin n))
    {Y : (Fin n → B) → Fin q → B} (f g : ∀ X, V'.obj x (X ∘ σ) ≅ V'.obj y (Y X))
    (nat : ∀ X X' (u : TupleHom (𝟭 B) X X'), ∃ j,
      (refl O').Related (f X) (f X') (fun m => u (σ m)) j ∧
        (refl O').Related (g X) (g X') (fun m => u (σ m)) j)
    (rep : ∀ X₀ : Fin n → A, f ((piMap F n).obj X₀) = g ((piMap F n).obj X₀)) (X : Fin n → B) :
    f X = g X := by
  let φ : DiscTuple.relabel B σ ⋙ (V' n).obj ⟨x⟩ ⟶ DiscTuple.relabel B σ ⋙ (V' n).obj ⟨x⟩ :=
    { app := fun X => (f X ≪≫ (g X).symm).hom
      naturality := fun X X' u => by
        obtain ⟨j, h₁, h₂⟩ := nat X X' u
        replace h₁ : (f X).hom ≫ ((V' q).obj ⟨y⟩).map j =
            ((V' n).obj ⟨x⟩).map (fun m => u (σ m)) ≫ (f X').hom :=
          ((_ ≫= (Category.id_comp _).symm).trans h₁).trans (Category.id_comp _)
        replace h₂ : (g X).hom ≫ ((V' q).obj ⟨y⟩).map j =
            ((V' n).obj ⟨x⟩).map (fun m => u (σ m)) ≫ (g X').hom :=
          ((_ ≫= (Category.id_comp _).symm).trans h₂).trans (Category.id_comp _)
        change ((V' n).obj ⟨x⟩).map (fun m => u (σ m)) ≫ (f X').hom ≫ (g X').inv =
          ((f X).hom ≫ (g X).inv) ≫ ((V' n).obj ⟨x⟩).map (fun m => u (σ m))
        rw [← reassoc_of% h₁, Category.assoc]
        congr 1
        rw [Iso.eq_inv_comp, reassoc_of% h₂, Iso.hom_inv_id]
        exact Category.comp_id _ }
  have hφ : φ = 𝟙 _ := hd σ φ fun X₀ => by simp [φ, rep]; rfl
  have h : (f X).hom ≫ (g X).inv = 𝟙 _ := congr_app hφ X
  exact Iso.ext (by simpa using h =≫ (g X).hom)

omit [MonoidalCategory A] [F.OplaxMonoidal] in
/-- Two natural families of isomorphisms agree when they agree at the images. -/
theorem eq_of_natural (hd : IsDenseAt (V' := V') F x) {P : Type*} (σ : Equiv.Perm (Fin n))
    (args : P → Fin n → B) (sec : (Fin n → B) → P) (hsec : ∀ X, args (sec X) = X)
    (hargs : ∀ z, sec (args z) = z) {Y : P → Fin q → B}
    (f g : ∀ z : P, V'.obj x (args z ∘ σ) ≅ V'.obj y (Y z))
    (nat : ∀ z z' (u : TupleHom (𝟭 B) (args z) (args z')), ∃ j,
      (refl O').Related (f z) (f z') (fun m => u (σ m)) j ∧
        (refl O').Related (g z) (g z') (fun m => u (σ m)) j)
    (rep : ∀ X₀ : Fin n → A, f (sec ((piMap F n).obj X₀)) = g (sec ((piMap F n).obj X₀))) (z : P) :
    f z = g z := by
  let c (X : Fin n → B) : V'.obj x (X ∘ σ) ≅ V'.obj x (args (sec X) ∘ σ) :=
    V'.cast rfl (congrArg (· ∘ σ) (hsec X).symm)
  have h := eq_of_natural_tuple (O' := O') hd σ (fun X => c X ≪≫ f (sec X))
    (fun X => c X ≪≫ g (sec X)) (fun X X' u => by
      let u' : TupleHom (𝟭 B) (args (sec X)) (args (sec X')) := fun m =>
        eqToHom (congrFun (hsec X) m) ≫ u m ≫ eqToHom (congrFun (hsec X') m).symm
      obtain ⟨j, h₁, h₂⟩ := nat _ _ u'
      have key : ∀ {a a' b b' : B} (h : a' = a) (h' : b' = b) (v : a ⟶ b),
          v ≫ eqToHom h'.symm = eqToHom h.symm ≫ eqToHom h ≫ v ≫ eqToHom h'.symm := by
        rintro _ _ _ _ rfl rfl v
        simp
      have hc : (refl O').Related (c X) (c X') (fun m => u (σ m)) (fun m => u' (σ m)) :=
        related_cast _ _ _ fun m => key (congrFun (hsec X) (σ m)) (congrFun (hsec X') (σ m)) _
      exact ⟨j, hc.trans h₁, hc.trans h₂⟩)
    (fun X₀ => congrArg (_ ≪≫ ·) (rep X₀)) (args z)
  have h' : f (sec (args z)) = g (sec (args z)) :=
    Iso.ext ((cancel_epi (c (args z)).hom).1 (congrArg Iso.hom h))
  rwa [hargs] at h'

variable (κ) in
/-- Two families of isomorphisms at all tuples agree, as they correspond to equal ones. -/
theorem eq_tuple (hd : IsDenseAt (V' := V') F x) (σ : Equiv.Perm (Fin n))
    {Y₀ : (Fin n → A) → Fin q → A} {Y : (Fin n → B) → Fin q → B}
    {f₀ g₀ : ∀ X, V.obj x (X ∘ σ) ≅ V.obj y (Y₀ X)} {f g : ∀ X, V'.obj x (X ∘ σ) ≅ V'.obj y (Y X)}
    (h₀ : ∀ X, f₀ X = g₀ X)
    (hrefl : ∀ X X' (u : TupleHom (𝟭 B) X X'), ∃ j,
      (refl O').Related (f X) (f X') (fun m => u (σ m)) j ∧
        (refl O').Related (g X) (g X') (fun m => u (σ m)) j)
    (hκ : ∀ X X' (u : TupleHom F X X'), ∃ j,
      κ.Related (f₀ X) (f X') (fun m => u (σ m)) j ∧
        κ.Related (g₀ X) (g X') (fun m => u (σ m)) j) : ∀ X, f X = g X :=
  eq_of_natural_tuple hd σ f g hrefl fun X₀ => by
    obtain ⟨j, h₁, h₂⟩ := hκ X₀ _ (𝟙 _)
    exact h₁.eq (fun m => inferInstanceAs (IsIso (𝟙 (F.obj (X₀ (σ m)))))) h₂ (h₀ X₀)

variable (κ) in
/-- Two families of isomorphisms at tuples with one entry in front agree, as they
correspond to equal ones. -/
theorem eq₁ {r : ℕ} {x : S.Y (r + 1)} (hd : IsDenseAt (V' := V') F x)
    {Y₀ : A → (Fin r → A) → Fin q → A} {Y : B → (Fin r → B) → Fin q → B}
    {f₀ g₀ : ∀ a T, V.obj x (Fin.cons a T) ≅ V.obj y (Y₀ a T)}
    {f g : ∀ a T, V'.obj x (Fin.cons a T) ≅ V'.obj y (Y a T)}
    (h₀ : ∀ a T, f₀ a T = g₀ a T)
    (hrefl : ∀ {a a' : B} {T T' : Fin r → B} (u0 : a ⟶ a')
      (uT : TupleHom (𝟭 B) T T'), ∃ j,
      (refl O').Related (f a T) (f a' T') (TupleHom.cons u0 uT) j ∧
        (refl O').Related (g a T) (g a' T') (TupleHom.cons u0 uT) j)
    (hκ : ∀ {a : A} {a' : B} {T : Fin r → A} {T' : Fin r → B} (u0 : F.obj a ⟶ a')
      (uT : TupleHom F T T'), ∃ j,
      κ.Related (f₀ a T) (f a' T') (TupleHom.cons u0 uT) j ∧
        κ.Related (g₀ a T) (g a' T') (TupleHom.cons u0 uT) j) :
    ∀ a T, f a T = g a T := by
  intro a T
  exact eq_of_natural (O' := O') hd 1 (fun z : B × (Fin r → B) => (Fin.cons z.1 z.2))
    (fun X => (X 0, fun m => X m.succ)) (fun X => funext (Fin.cases rfl (fun _ => rfl)))
    (fun _ => rfl) (fun z => f z.1 z.2) (fun z => g z.1 z.2)
    (fun z z' u => by
      obtain ⟨j, h₁, h₂⟩ := hrefl (a := z.1) (a' := z'.1) (T := z.2) (T' := z'.2) (u 0)
          (fun m => u m.succ)
      exact ⟨j, h₁.congr (Fin.cases rfl (fun _ => rfl)), h₂.congr (Fin.cases rfl (fun _ => rfl))⟩)
    (fun X₀ => by
      obtain ⟨j, h₁, h₂⟩ := hκ (𝟙 (F.obj (X₀ 0)))
        (fun m => 𝟙 (F.obj (X₀ m.succ)))
      exact h₁.eq (Fin.cases (IsIso.id _) (fun _ => IsIso.id _))
        h₂ (h₀ ..))
    (a, T)

variable (κ) in
/-- Two families of isomorphisms at tuples with two entries in front agree, as they
correspond to equal ones. -/
theorem eq₂ {r : ℕ} {x : S.Y (r + 2)} (hd : IsDenseAt (V' := V') F x)
    {Y₀ : A → A → (Fin r → A) → Fin q → A} {Y : B → B → (Fin r → B) → Fin q → B}
    {f₀ g₀ : ∀ a b T, V.obj x (Fin.cons a (Fin.cons b T)) ≅ V.obj y (Y₀ a b T)}
    {f g : ∀ a b T, V'.obj x (Fin.cons a (Fin.cons b T)) ≅ V'.obj y (Y a b T)}
    (h₀ : ∀ a b T, f₀ a b T = g₀ a b T)
    (hrefl : ∀ {a b a' b' : B} {T T' : Fin r → B} (u0 : a ⟶ a') (u1 : b ⟶ b')
      (uT : TupleHom (𝟭 B) T T'), ∃ j,
      (refl O').Related (f a b T) (f a' b' T') (TupleHom.cons u0 (TupleHom.cons u1 uT)) j ∧
        (refl O').Related (g a b T) (g a' b' T') (TupleHom.cons u0 (TupleHom.cons u1 uT)) j)
    (hκ : ∀ {a b : A} {a' b' : B} {T : Fin r → A} {T' : Fin r → B} (u0 : F.obj a ⟶ a')
      (u1 : F.obj b ⟶ b')
      (uT : TupleHom F T T'), ∃ j,
      κ.Related (f₀ a b T) (f a' b' T') (TupleHom.cons u0 (TupleHom.cons u1 uT)) j ∧
        κ.Related (g₀ a b T) (g a' b' T') (TupleHom.cons u0 (TupleHom.cons u1 uT)) j) :
    ∀ a b T, f a b T = g a b T := by
  intro a b T
  exact eq_of_natural (O' := O') hd 1
      (fun z : B × B × (Fin r → B) => (Fin.cons z.1 (Fin.cons z.2.1 z.2.2)))
    (fun X => (X 0, X (Fin.succ 0), fun m => X m.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
    (fun _ => rfl) (fun z => f z.1 z.2.1 z.2.2) (fun z => g z.1 z.2.1 z.2.2)
    (fun z z' u => by
      obtain ⟨j, h₁, h₂⟩ := hrefl (a := z.1) (a' := z'.1) (b := z.2.1) (b' := z'.2.1) (T := z.2.2)
          (T' := z'.2.2) (u 0) (u (Fin.succ 0)) (fun m => u m.succ.succ)
      exact ⟨j, h₁.congr (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), h₂.congr
          (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))⟩)
    (fun X₀ => by
      obtain ⟨j, h₁, h₂⟩ := hκ (𝟙 (F.obj (X₀ 0))) (𝟙 (F.obj (X₀ (Fin.succ 0))))
        (fun m => 𝟙 (F.obj (X₀ m.succ.succ)))
      exact h₁.eq (Fin.cases (IsIso.id _) (Fin.cases (IsIso.id _) (fun _ => IsIso.id _)))
        h₂ (h₀ ..))
    (a, b, T)

variable (κ) in
/-- Two families of isomorphisms at tuples with three entries in front agree, as they
correspond to equal ones. -/
theorem eq₃ {r : ℕ} {x : S.Y (r + 3)} (hd : IsDenseAt (V' := V') F x)
    {Y₀ : A → A → A → (Fin r → A) → Fin q → A} {Y : B → B → B → (Fin r → B) → Fin q → B}
    {f₀ g₀ : ∀ a b c T, V.obj x (Fin.cons a (Fin.cons b (Fin.cons c T))) ≅ V.obj y (Y₀ a b c T)}
    {f g : ∀ a b c T, V'.obj x (Fin.cons a (Fin.cons b (Fin.cons c T))) ≅ V'.obj y (Y a b c T)}
    (h₀ : ∀ a b c T, f₀ a b c T = g₀ a b c T)
    (hrefl : ∀ {a b c a' b' c' : B} {T T' : Fin r → B} (u0 : a ⟶ a') (u1 : b ⟶ b') (u2 : c ⟶ c')
      (uT : TupleHom (𝟭 B) T T'), ∃ j,
      (refl O').Related (f a b c T) (f a' b' c' T')
        (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 uT))) j ∧
        (refl O').Related (g a b c T) (g a' b' c' T')
          (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 uT))) j)
    (hκ : ∀ {a b c : A} {a' b' c' : B} {T : Fin r → A} {T' : Fin r → B} (u0 : F.obj a ⟶ a')
      (u1 : F.obj b ⟶ b') (u2 : F.obj c ⟶ c')
      (uT : TupleHom F T T'), ∃ j,
      κ.Related (f₀ a b c T) (f a' b' c' T')
          (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 uT))) j ∧
        κ.Related (g₀ a b c T) (g a' b' c' T')
            (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 uT))) j) :
    ∀ a b c T, f a b c T = g a b c T := by
  intro a b c T
  exact eq_of_natural (O' := O') hd 1
      (fun z : B × B × B × (Fin r → B) =>
        (Fin.cons z.1 (Fin.cons z.2.1 (Fin.cons z.2.2.1 z.2.2.2))))
    (fun X => (X 0, X (Fin.succ 0), X (Fin.succ (Fin.succ 0)), fun m => X m.succ.succ.succ))
      (fun X => funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
    (fun _ => rfl) (fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z => g z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun z z' u => by
      obtain ⟨j, h₁, h₂⟩ := hrefl (a := z.1) (a' := z'.1) (b := z.2.1) (b' := z'.2.1) (c := z.2.2.1)
          (c' := z'.2.2.1) (T := z.2.2.2) (T' := z'.2.2.2) (u 0) (u (Fin.succ 0))
            (u (Fin.succ (Fin.succ 0))) (fun m => u m.succ.succ.succ)
      exact ⟨j, h₁.congr (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))), h₂.congr
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))⟩)
    (fun X₀ => by
      obtain ⟨j, h₁, h₂⟩ := hκ (𝟙 (F.obj (X₀ 0))) (𝟙 (F.obj (X₀ (Fin.succ 0))))
          (𝟙 (F.obj (X₀ (Fin.succ (Fin.succ 0)))))
        (fun m => 𝟙 (F.obj (X₀ m.succ.succ.succ)))
      exact h₁.eq
          (Fin.cases (IsIso.id _)
            (Fin.cases (IsIso.id _) (Fin.cases (IsIso.id _) (fun _ => IsIso.id _))))
        h₂ (h₀ ..))
    (a, b, c, T)

variable (κ) in
/-- Two families of isomorphisms at tuples with four entries in front agree, as they
correspond to equal ones. -/
theorem eq₄ {r : ℕ} {x : S.Y (r + 4)} (hd : IsDenseAt (V' := V') F x)
    {Y₀ : A → A → A → A → (Fin r → A) → Fin q → A} {Y : B → B → B → B → (Fin r → B) → Fin q → B}
    {f₀ g₀ : ∀ a b c d T, V.obj x (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≅ V.obj y
        (Y₀ a b c d T)}
    {f g : ∀ a b c d T, V'.obj x (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≅ V'.obj y
        (Y a b c d T)}
    (h₀ : ∀ a b c d T, f₀ a b c d T = g₀ a b c d T)
    (hrefl : ∀ {a b c d a' b' c' d' : B} {T T' : Fin r → B} (u0 : a ⟶ a') (u1 : b ⟶ b')
      (u2 : c ⟶ c') (u3 : d ⟶ d')
      (uT : TupleHom (𝟭 B) T T'), ∃ j,
      (refl O').Related (f a b c d T) (f a' b' c' d' T')
        (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 (TupleHom.cons u3 uT)))) j ∧
        (refl O').Related (g a b c d T) (g a' b' c' d' T')
          (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 (TupleHom.cons u3 uT)))) j)
    (hκ : ∀ {a b c d : A} {a' b' c' d' : B} {T : Fin r → A} {T' : Fin r → B} (u0 : F.obj a ⟶ a')
      (u1 : F.obj b ⟶ b') (u2 : F.obj c ⟶ c') (u3 : F.obj d ⟶ d')
      (uT : TupleHom F T T'), ∃ j,
      κ.Related (f₀ a b c d T) (f a' b' c' d' T')
          (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 (TupleHom.cons u3 uT)))) j ∧
        κ.Related (g₀ a b c d T) (g a' b' c' d' T')
            (TupleHom.cons u0 (TupleHom.cons u1 (TupleHom.cons u2 (TupleHom.cons u3 uT)))) j) :
    ∀ a b c d T, f a b c d T = g a b c d T := by
  intro a b c d T
  exact eq_of_natural (O' := O') hd 1
      (fun z : B × B × B × B × (Fin r → B) =>
        (Fin.cons z.1 (Fin.cons z.2.1 (Fin.cons z.2.2.1 (Fin.cons z.2.2.2.1 z.2.2.2.2)))))
    (fun X =>
      (X 0, X (Fin.succ 0), X (Fin.succ (Fin.succ 0)), X (Fin.succ (Fin.succ (Fin.succ 0))),
        fun m => X m.succ.succ.succ.succ))
            (fun X => funext
              (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
    (fun _ => rfl) (fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (fun z => g z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun z z' u => by
      obtain ⟨j, h₁, h₂⟩ := hrefl (a := z.1) (a' := z'.1) (b := z.2.1) (b' := z'.2.1) (c := z.2.2.1)
          (c' := z'.2.2.1) (d := z.2.2.2.1) (d' := z'.2.2.2.1) (T := z.2.2.2.2) (T' := z'.2.2.2.2)
            (u 0) (u (Fin.succ 0)) (u (Fin.succ (Fin.succ 0)))
              (u (Fin.succ (Fin.succ (Fin.succ 0)))) (fun m => u m.succ.succ.succ.succ)
      exact ⟨j, h₁.congr
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))), h₂.congr
            (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))⟩)
    (fun X₀ => by
      obtain ⟨j, h₁, h₂⟩ := hκ (𝟙 (F.obj (X₀ 0))) (𝟙 (F.obj (X₀ (Fin.succ 0))))
          (𝟙 (F.obj (X₀ (Fin.succ (Fin.succ 0)))))
            (𝟙 (F.obj (X₀ (Fin.succ (Fin.succ (Fin.succ 0))))))
        (fun m => 𝟙 (F.obj (X₀ m.succ.succ.succ.succ)))
      exact h₁.eq
          (Fin.cases (IsIso.id _)
            (Fin.cases (IsIso.id _)
              (Fin.cases (IsIso.id _) (Fin.cases (IsIso.id _) (fun _ => IsIso.id _)))))
        h₂ (h₀ ..))
    (a, b, c, d, T)

end Dense


section Laws

omit κ in
theorem map_associator_comp {a b c : A} {a' b' c' : B} (u₀ : F.obj a ⟶ a') (u₁ : F.obj b ⟶ b')
    (u₂ : F.obj c ⟶ c') :
    F.map (α_ a b c).hom ≫ δ F a (b ⊗ c) ≫ (u₀ ⊗ₘ δ F b c ≫ (u₁ ⊗ₘ u₂)) =
      (δ F (a ⊗ b) c ≫ ((δ F a b ≫ (u₀ ⊗ₘ u₁)) ⊗ₘ u₂)) ≫ (α_ a' b' c').hom := by
  have hl : (δ F a b ≫ (u₀ ⊗ₘ u₁)) ⊗ₘ u₂ = δ F a b ▷ F.obj c ≫ ((u₀ ⊗ₘ u₁) ⊗ₘ u₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : u₀ ⊗ₘ δ F b c ≫ (u₁ ⊗ₘ u₂) = F.obj a ◁ δ F b c ≫ (u₀ ⊗ₘ u₁ ⊗ₘ u₂) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hl, hr, Category.assoc, Category.assoc, associator_naturality,
    CategoryTheory.Functor.OplaxMonoidal.associativity_assoc]

omit κ in
theorem map_leftUnitor_comp {a : A} {a' : B} (u : F.obj a ⟶ a') :
    F.map (λ_ a).hom ≫ u = (δ F (𝟙_ A) a ≫ (η F ⊗ₘ u)) ≫ (λ_ a').hom := by
  rw [Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    CategoryTheory.Functor.OplaxMonoidal.left_unitality_hom_assoc]

omit κ in
theorem map_rightUnitor_comp {a : A} {a' : B} (u : F.obj a ⟶ a') :
    F.map (ρ_ a).hom ≫ u = (δ F a (𝟙_ A) ≫ (u ⊗ₘ η F)) ≫ (ρ_ a').hom := by
  rw [Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality,
    CategoryTheory.Functor.OplaxMonoidal.right_unitality_hom_assoc]

end Laws

end LabelComparison

section Balanced

variable [BraidedCategory A] [BalancedBraided A] [BraidedCategory B] [BalancedBraided B]
  {V₀ : Value S A E} {V₁ : Value S B E} {O : Ops V₀} {O' : Ops V₁}

omit [BalancedBraided A] [BalancedBraided B] in
theorem map_braiding_comp {F : A ⥤ B} [F.Braided] {a b : A} {a' b' : B} (u₀ : F.obj a ⟶ a')
    (u₁ : F.obj b ⟶ b') :
    F.map (β_ a b).hom ≫ δ F b a ≫ (u₁ ⊗ₘ u₀) = (δ F a b ≫ (u₀ ⊗ₘ u₁)) ≫ (β_ a' b').hom := by
  simp

theorem map_twist_comp {F : A ⥤ B}
    (htw : ∀ a, (BalancedBraided.twist (F.obj a)).hom = F.map (BalancedBraided.twist a).hom)
    {a : A} {a' : B} (u : F.obj a ⟶ a') :
    F.map (BalancedBraided.twist a).hom ≫ u = u ≫ (BalancedBraided.twist a').hom := by
  rw [BalancedBraided.twist_naturality, htw]

namespace LabelComparison

/-- The laws at the images of a braided functor commuting with twists give the laws at all
labels, where transformations are determined at the images. -/
theorem laws_of_dense {F : A ⥤ B} [F.Braided]
    (htw : ∀ a, (BalancedBraided.twist (F.obj a)).hom = F.map (BalancedBraided.twist a).hom)
    (κ : LabelComparison O O' F) (hd : ∀ {n : ℕ} (x : S.Y n), IsDenseAt (V' := V₁) F x)
    (h : O.Laws) : O'.Laws where
  relabel_one {r} e _ := by
    refine eq_tuple κ (hd _) 1 (h.relabel_one e trivial) ?_ ?_ <;> intro X X' u <;>
      exact ⟨u, related_relabelAt 1 e u, related_castFamily _ u⟩
  relabel_mul {r} τ τ' e _ := by
    refine eq_tuple κ (hd _) (τ * τ') (h.relabel_mul τ τ' e trivial) ?_ ?_ <;> intro X X' u <;>
      exact ⟨u, related_relabelAt (τ * τ') e u, (related_castFamily _ _).trans
        ((related_relabelAt τ' _ fun m => u (τ m)).trans (related_relabelAt τ e u))⟩
  fuse_relabel {r} τ e _ := by
    refine eq_tuple κ (hd _) _ (h.fuse_relabel τ e trivial) ?_ ?_ <;> intro X X' u
    all_goals
      refine ⟨TupleHom.merge u, (related_relabelAt _ _ u).trans (related_fuseAt e _), ?_⟩
      refine (related_castFamily _ _).trans ((related_fuseAt _ _).trans
        ((related_cast rfl _ _ ?_).trans (related_relabelAt _ e (TupleHom.merge u))))
      exact Fin.cases (comp_id_comm _) fun m =>
        related_index u (by simp)
  unit_relabel {r} τ e _ := by
    refine eq_tuple κ (hd _) _ (h.unit_relabel τ e trivial) ?_ ?_ <;> intro X X' u
    all_goals
      refine ⟨TupleHom.addUnit u, (related_relabelAt _ _ u).trans (related_unitAt e _), ?_⟩
      refine (related_castFamily _ _).trans ((related_unitAt _ _).trans
        ((related_cast rfl _ _ ?_).trans (related_relabelAt _ e (TupleHom.addUnit u))))
      exact Fin.cases (comp_id_comm _) fun m =>
        related_index u (by simp)
  fuse_fuse {r} e _ := by
    refine eq₄ κ (hd _) (h.fuse_fuse e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_fuseCons _ _ _ _).trans
          (related_swapOuter rfl _ _ _ _ (related_fuseCons _ _ _ _)),
        related_reverseFour _ _ _ _ _ _ ((related_fuseCons _ _ _ _).trans
          (related_swapOuter rfl _ _ _ _ ((related_fuseCons _ _ _ _).trans
            (related_swapFirst_last rfl _ _ _))))⟩
  unit_unit {r} e _ := by
    refine eq_tuple κ (hd _) 1 (h.unit_unit e trivial) ?_ ?_ <;> intro X X' u
    all_goals
      exact ⟨_, (related_unitAt _ _).trans (related_unitAt _ _), (related_castFamily _ _).trans
        ((related_unitAt _ _).trans ((related_unitAt _ _).trans
          (related_swapFirst_last rfl _ _ _)))⟩
  fuse_unit {r} e _ := by
    refine eq₂ κ (hd _) (h.fuse_unit e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_fuseCons _ _ _ _).trans ((related_unitAt _ _).trans
          (related_swapFirst_last rfl _ _ _)),
        related_swapFirst _ _ _ _ ((related_unitAt _ _).trans
          (related_swapOuter rfl _ _ _ _ (related_fuseCons _ _ _ _)))⟩
  fuse_assoc {r} e _ := by
    refine eq₃ κ (hd _) (h.fuse_assoc e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_fuseCons _ _ _ _).trans ((related_fuseCons _ _ _ _).trans
          (related_mapIsoCons _ _ _ _ _ (map_associator_comp _ _ _))),
        (related_transportMotion _ _ _ _ _).trans (related_rotateThree rfl _ _ _ _
          ((related_fuseCons _ _ _ _).trans (related_swapFirst rfl _ _ _
            (related_fuseCons _ _ _ _))))⟩
  fuse_unit_left {r} e _ := by
    refine eq₁ κ (hd _) (h.fuse_unit_left e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_unitAt _ _).trans ((related_fuseCons _ _ _ _).trans
          (related_mapIsoCons _ _ _ _ _ (map_leftUnitor_comp _))),
        related_transportMotion _ _ _ _ _⟩
  fuse_unit_right {r} e _ := by
    refine eq₁ κ (hd _) (h.fuse_unit_right e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_unitAt _ _).trans (related_swapFirst rfl _ _ _
          ((related_fuseCons _ _ _ _).trans
            (related_mapIsoCons _ _ _ _ _ (map_rightUnitor_comp _)))),
        related_transportMotion _ _ _ _ _⟩
  fuse_braiding {r} e _ := by
    refine eq₂ κ (hd _) (h.fuse_braiding e trivial) ?_ ?_ <;> intros
    all_goals
      exact ⟨_, (related_fuseCons _ _ _ _).trans
          (related_mapIsoCons _ _ _ _ _ (map_braiding_comp _ _)),
        (related_transportMotion _ _ _ _ _).trans (related_swapFirst rfl _ _ _
          (related_fuseCons _ _ _ _))⟩
  turn_twist {r} e _ := by
    refine eq₁ κ (hd _) (h.turn_twist e trivial) ?_ ?_
    · intros
      exact ⟨_, related_transportMotion _ _ _ _ _,
        related_mapIsoCons _ _ _ _ _ (map_twist_comp (fun _ => rfl) _)⟩
    · intros
      exact ⟨_, related_transportMotion _ _ _ _ _,
        related_mapIsoCons _ _ _ _ _ (map_twist_comp htw _)⟩

end LabelComparison

end Balanced

end FactorizationHomology.Bridge.DiscSystem

end
