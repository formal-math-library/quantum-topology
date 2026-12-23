/-
Laws of the multilinear extensions of functors to quotients of linear envelopes.
-/
import Canon.Lemmas.BarNatan.MultiLift
import Canon.Lemmas.BarNatan.PlanarFunctors

/-!
# Laws of the multilinear extensions of functors

A functor on a product of categories extends to the quotients of their `ℤ`-linear envelopes if it
kills the relations (`BarNatan.multiLift`).  Here it is shown that natural isomorphisms and
composites of functors extend as well.  So, if the planar arc diagrams act on categories, up to
natural isomorphism, and if these operations kill relations, then the diagrams act on the quotients.

## Main definitions

* `BarNatan.classFunctor r`: the functor of a category to a quotient of its linear envelope.
* `BarNatan.natIsoOfClasses`: functors on a product of quotients that are additive in every slot are
  isomorphic if they are isomorphic on the classes of morphisms.
* `BarNatan.PlanarFunctors.ofKillsRel`: the action of the planar arc diagrams on the quotients.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v v' u u'

/-- The functor of a category to a quotient of its `ℤ`-linear envelope. -/
def classFunctor {A : Type u} [Category.{v} A] (s : HomRel (Free ℤ A)) : A ⥤ Quotient s :=
  Free.embedding ℤ A ⋙ Quotient.functor s

section Classes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type u} [∀ i, Category.{v} (C i)]
  {r : ∀ i, HomRel (Free ℤ (C i))} {E : Type u'} [Category.{v'} E] [Preadditive E]

variable [∀ i, Preadditive (Quotient (r i))] [∀ i, (Quotient.functor (r i)).Additive]
  {F F' : (∀ i, Quotient (r i)) ⥤ E}

/-- Two functors on a product of quotients of linear envelopes, both additive in every slot, are
isomorphic if they are isomorphic on the classes of the morphisms of the given categories. -/
def natIsoOfClasses (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (α : Functor.pi (fun i => classFunctor (r i)) ⋙ F ≅
      Functor.pi (fun i => classFunctor (r i)) ⋙ F') : F ≅ F' :=
  NatIso.ofComponents (fun X => α.app fun i => (X i).as) fun {X Y} f => by
    let Q := fun i => Quotient.functor (r i)
    let L := fun i => ((Q i).mapAddHom (X := (Free.embedding ℤ (C i)).obj (X i).as)
      (Y := (Free.embedding ℤ (C i)).obj (Y i).as)).toIntLinearMap
    have key := multilinearMap_ext_embedding (C := C) (X := fun i => (X i).as)
      (Y := fun i => (Y i).as) (f := ((Preadditive.rightComp _
        (α.hom.app fun i => (Y i).as)).toIntLinearMap).compMultilinearMap
          ((hF.multilinear X Y).compLinearMap L))
      (g := ((Preadditive.leftComp _
        (α.hom.app fun i => (X i).as)).toIntLinearMap).compMultilinearMap
          ((hF'.multilinear X Y).compLinearMap L)) fun c => α.hom.naturality c
    have hf : f = fun i => (Q i).map ((Q i).preimage (X := (X i).as) (Y := (Y i).as) (f i)) :=
      funext fun i => ((Q i).map_preimage (f i)).symm
    rw [hf]
    exact congrArg (fun m => m fun i => (Q i).preimage (X := (X i).as) (Y := (Y i).as) (f i)) key

variable [∀ i, Congruence (r i)] {G G' : (∀ i, C i) ⥤ E}

/-- On the classes of morphisms the multilinear extension of a functor is the functor. -/
def multiLiftClasses (hG : KillsRel r G) :
    Functor.pi (fun i => classFunctor (r i)) ⋙ multiLift r G hG ≅ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact multiLift_map_embedding r G hG X Y f

/-- Isomorphic functors have isomorphic multilinear extensions. -/
def multiLiftIso (hG : KillsRel r G) (hG' : KillsRel r G') (α : G ≅ G') :
    multiLift r G hG ≅ multiLift r G' hG' :=
  natIsoOfClasses (isSlotAdditive_multiLift r G hG) (isSlotAdditive_multiLift r G' hG')
    (multiLiftClasses hG ≪≫ α ≪≫ (multiLiftClasses hG').symm)

end Classes

section Planar

variable {C : ℕ → Type u} [∀ k, Category.{v} (C k)] {r : ∀ k, HomRel (Free ℤ (C k))}
  [∀ k, Congruence (r k)] [∀ k, Preadditive (Quotient (r k))]
  [∀ k, (Quotient.functor (r k)).Additive]

/-- The multilinear extension of a composite of functors that kill the relations. -/
def multiLiftSigma {ι κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Type} [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (e : (Σ i, J i) ≃ ι) {ls : ι → ℕ} {ks : κ → ℕ} {k : ℕ}
    {F : ∀ i, (∀ j, C (ls (e ⟨i, j⟩))) ⥤ C (ks i)} {G : (∀ i, C (ks i)) ⥤ C k}
    (hF : ∀ i, KillsRel (fun j => r (ls (e ⟨i, j⟩))) (F i ⋙ classFunctor (r (ks i))))
    (hG : KillsRel (fun i => r (ks i)) (G ⋙ classFunctor (r k))) :
    Functor.pi (fun a => classFunctor (r (ls a))) ⋙
        sigmaComp (C := fun a => Quotient (r (ls a))) e (fun i => multiLift _ _ (hF i))
          (multiLift _ _ hG) ≅
      sigmaComp (C := fun a => C (ls a)) e F G ⋙ classFunctor (r k) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (multiLift _ _ hG).map (funext fun i => ?_)).trans
      (multiLift_map_embedding _ _ hG (fun i => (F i).obj fun j => X (e ⟨i, j⟩))
        (fun i => (F i).obj fun j => Y (e ⟨i, j⟩)) fun i => (F i).map fun j => f (e ⟨i, j⟩))
    exact multiLift_map_embedding _ _ (hF i) (fun j => X (e ⟨i, j⟩)) (fun j => Y (e ⟨i, j⟩))
      fun j => f (e ⟨i, j⟩)

/-- The multilinear extension of a functor whose slots are listed in another way. -/
def multiLiftSlot {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] (f : ι' ≃ ι) {ls : ι → ℕ} {k : ℕ}
    {H : (∀ c, C (ls (f c))) ⥤ C k}
    (hH : KillsRel (fun c => r (ls (f c))) (H ⋙ classFunctor (r k))) :
    Functor.pi (fun a => classFunctor (r (ls a))) ⋙
        slotComp (C := fun a => Quotient (r (ls a))) f (multiLift _ _ hH) ≅
      slotComp (C := fun a => C (ls a)) f H ⋙ classFunctor (r k) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact multiLift_map_embedding _ _ hH (fun c => X (f c)) (fun c => Y (f c)) fun c => g (f c)

variable (F : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}, PlanarArcDiagram (Fin d) ks k →
    ((∀ i, C (ks i)) ⥤ C k))
  (hF : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k),
    KillsRel (fun i => r (ks i)) (F D ⋙ classFunctor (r k)))

/-- Functors by which the planar arc diagrams act on categories `C k`, up to natural isomorphism,
extend to quotients of the `ℤ`-linear envelopes of these categories if they kill the relations. -/
def PlanarFunctors.ofKillsRel
    (radial : ∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
      D.toArcDiagram = ArcDiagram.radial k →
        Nonempty (F D ≅ Pi.eval (fun _ : Fin 1 => C k) default))
    (subst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
      (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
      (D' : PlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
      D.IsSubst E finSigmaFinEquiv D' →
        Nonempty (slotComp (C := fun x : Σ i, Fin (e i) => C (ls x.1 x.2)) finSigmaFinEquiv.symm
            (F D') ≅
          sigmaComp (C := fun x : Σ i, Fin (e i) => C (ls x.1 x.2)) (Equiv.refl _)
            (fun i => F (E i)) (F D))) :
    PlanarFunctors fun k => Quotient (r k) where
  functor D := multiLift _ _ (hF D)
  isSlotAdditive D := isSlotAdditive_multiLift _ _ (hF D)
  radial k D h := by
    obtain ⟨α⟩ := radial k D h
    refine ⟨natIsoOfClasses (isSlotAdditive_multiLift _ _ (hF D)) isSlotAdditive_eval
      (multiLiftClasses (hF D) ≪≫ Functor.isoWhiskerRight α _ ≪≫
        NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_)⟩
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  subst {d ks k} D {e ls} E D' h := by
    obtain ⟨α⟩ := subst D E D' h
    let lo : LinearOrder (Σ i, Fin (e i)) := sigmaLexOrder fun i => inferInstance
    exact ⟨natIsoOfClasses
      (isSlotAdditive_slotComp (C := fun x : Σ i, Fin (e i) => Quotient (r (ls x.1 x.2)))
        finSigmaFinEquiv.symm (isSlotAdditive_multiLift _ _ (hF D')))
      (isSlotAdditive_sigmaComp (C := fun x : Σ i, Fin (e i) => Quotient (r (ls x.1 x.2)))
        (D := fun i => Quotient (r (ks i))) (Equiv.refl _)
        (fun i => isSlotAdditive_multiLift _ _ (hF (E i))) (isSlotAdditive_multiLift _ _ (hF D)))
      (multiLiftSlot (ls := fun x : Σ i, Fin (e i) => ls x.1 x.2) finSigmaFinEquiv.symm (hF D') ≪≫
        Functor.isoWhiskerRight α _ ≪≫
        (multiLiftSigma (ls := fun x : Σ i, Fin (e i) => ls x.1 x.2) (Equiv.refl _)
          (fun i => hF (E i)) (hF D)).symm)⟩

end Planar

end BarNatan
