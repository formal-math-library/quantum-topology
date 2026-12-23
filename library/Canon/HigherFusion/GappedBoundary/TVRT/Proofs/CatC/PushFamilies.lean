/-
Displayed categories of diagrams of finitely cocomplete linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.PushDiagrams
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyEquiv

/-!
# Displayed categories of families of linear categories from diagrams

The displayed category of a diagram of categories over the finite pointed sets under `⟨m⟩` comes
from a family of finitely cocomplete linear categories when the diagram has the Segal property and
its functors over maps to `⟨1⟩` are Kelly products.

## Main results

* `FurtherProofs.CatC.PushDiagram.isCocart_iff`
* `FurtherProofs.CatC.PushDiagram.isRexFamily_displayed`
* `FurtherProofs.CatC.PushDiagram.exists_equivalence_fib`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.PushDiagram

variable {m : SegalGamma} (D : PushDiagram m)

theorem pushComp_id_right {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : D.Fam r) :
    (D.pushComp r g (𝟙 l)).hom.app x = (D.pushId (r ≫ g)).inv.app ((D.push g).obj x) :=
  (Iso.comp_hom_eq_id ((D.pushId (r ≫ g)).app ((D.push g).obj x))).1 (D.comp_id g x)

theorem pushComp_id_left {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : D.Fam r) :
    (D.pushComp r (𝟙 k) g).hom.app x = (D.push g).map ((D.pushId r).inv.app x) :=
  (Iso.comp_hom_eq_id ((D.push g).mapIso ((D.pushId r).app x))).1 (D.id_comp g x)

variable [∀ s : m ⟶ (1 : ℕ), Preadditive (D.Fam s)] [∀ s : m ⟶ (1 : ℕ), Linear ℂ (D.Fam s)]

/-- The objects of the displayed category over a map, as objects of the diagram. -/
def ofFib {k : SegalGamma} (r : m ⟶ k) : D.displayed.Fib 0 r ⥤ D.Fam r where
  obj x := x
  map {x _} f := (D.pushId r).inv.app x ≫ (f : (D.push (𝟙 k)).obj _ ⟶ _)
  map_id x := (D.pushId r).inv_hom_id_app x
  map_comp {x y z} f g := by
    have key {C : Type} [Category.{0} C] {T : C ⥤ C} (e : T ≅ 𝟭 C) {x y z : C} (f : T.obj x ⟶ y)
        (g : T.obj y ⟶ z) : e.inv.app x ≫ e.inv.app (T.obj x) ≫ T.map f ≫ g =
          (e.inv.app x ≫ f) ≫ e.inv.app y ≫ g := by
      rw [← reassoc_of% e.inv.naturality f]
      exact (Category.assoc _ _ _).symm
    exact (congrArg (fun c => (D.pushId r).inv.app x ≫ c ≫ (D.push (𝟙 k)).map f ≫ g)
      (D.pushComp_id_right (𝟙 k) x)).trans (key (D.pushId r) f g)

instance {k : SegalGamma} (r : m ⟶ k) : (D.ofFib r).IsEquivalence where
  faithful := ⟨fun {x _ _ _} h => (((D.pushId r).app x).cancel_iso_inv_left _ _).1 h⟩
  full := ⟨fun {x y} f => ⟨((D.pushId r).hom.app x ≫ f : (D.push (𝟙 k)).obj x ⟶ y),
    (D.pushId r).inv_hom_id_app_assoc x f⟩⟩
  essSurj := ⟨fun x => ⟨x, ⟨Iso.refl _⟩⟩⟩

theorem ofFib_scal {s : m ⟶ (1 : ℕ)} (x : D.Fam s) (z : ℂ) :
    (D.ofFib s).map (D.displayed.scal x z) = z • 𝟙 x :=
  (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (z • ·) ((D.pushId s).inv_hom_id_app x))

/-- The categories over maps to `⟨1⟩` are those of the diagram. -/
theorem exists_equivalence_fib (s : m ⟶ (1 : ℕ)) :
    ∃ e : D.Fam s ≌ D.displayed.Fib 0 s, ∀ (x : D.Fam s) (z : ℂ),
      e.functor.map (z • 𝟙 x) = D.displayed.scal (e.functor.obj x) z := by
  refine ⟨(D.ofFib s).asEquivalence.symm, fun x z => (D.ofFib s).map_injective ?_⟩
  have key {y : D.Fam s} (i : y ≅ x) : i.hom ≫ (z • 𝟙 x) ≫ i.inv = z • 𝟙 y := by simp
  exact ((D.ofFib s).fun_inv_map _ _ (z • 𝟙 x)).trans
    ((key ((D.ofFib s).asEquivalence.counitIso.app x)).trans (D.ofFib_scal _ z).symm)

/-- Cocartesian morphisms are the isomorphisms. -/
theorem isCocart_iff {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : D.Fam r} {y : D.Fam (r ≫ g)}
    {a : (D.push g).obj x ⟶ y} :
    D.displayed.IsCocart (h := le_refl 0) (r := r) (g := g) (x := x) (y := y) a ↔ IsIso a := by
  have key {C E : Type} [Category.{0} C] [Category.{0} E] {T : C ⥤ E} {p : E} {x y : C}
      (c : p ≅ T.obj x) {a : x ⟶ y} : IsIso (T.map a) ↔
        ∀ z, Function.Bijective fun b : T.obj y ⟶ z => c.hom ≫ T.map a ≫ b := by
    rw [← isIso_comp_left_iff c.hom, isIso_iff_coyoneda_map_bijective]
    simp only [Category.assoc]
  refine ⟨fun ha => ?_, fun ha {n} _ {_} g' z => ?_⟩
  · exact (NatIso.isIso_map_iff (D.pushId (r ≫ g)) a).1 ((key (T := D.push (r := r ≫ g) (𝟙 l))
      ((D.pushComp r g (𝟙 l)).app x)).2 fun z => ha (n := 0) (le_refl 0) (𝟙 l) z)
  · exact (key (T := D.push (r := r ≫ g) g') ((D.pushComp r g g').app x)).1 inferInstance z

/-- Functors that move objects are those of the diagram. -/
theorem exists_pushFunctor {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) :
    ∃ π : D.displayed.PushFunctor (le_refl 0) r g,
      Nonempty (π.functor ⋙ D.ofFib (r ≫ g) ≅ D.ofFib r ⋙ D.push g) := by
  let E := (D.ofFib (r ≫ g)).asEquivalence
  have key {C : Type} [Category.{0} C] {T : C ⥤ C} (e : T ≅ 𝟭 C) {p p' q q' : C} {κ : p ⟶ p'}
      {κ' : q ⟶ q'} {w : p ⟶ q} {u : T.obj p' ⟶ q'} (h : w ≫ κ' = κ ≫ e.inv.app p' ≫ u) :
      w ≫ κ' = e.inv.app p ≫ T.map κ ≫ u := by
    rw [h, ← reassoc_of% e.inv.naturality κ]
  refine ⟨{ functor := D.ofFib r ⋙ D.push g ⋙ E.inverse
            arrow := fun x => (E.counitIso.inv.app ((D.push g).obj x) : (D.push g).obj x ⟶ _)
            isCocart := fun x => D.isCocart_iff.2 (E.counitIso.app ((D.push g).obj x)).isIso_inv
            naturality := fun {x y} f => ?_ }, ⟨Functor.isoWhiskerLeft (D.ofFib r ⋙ D.push g)
              E.counitIso⟩⟩
  let κ (x : D.Fam r) := E.counitIso.inv.app ((D.push g).obj x)
  have h₁ : (D.pushComp r (𝟙 k) g).hom.app x ≫ (D.push g).map f ≫ κ y =
      (D.push g).map ((D.ofFib r).map f) ≫ κ y :=
    (congrArg (· ≫ (D.push g).map f ≫ κ y) (D.pushComp_id_left g x)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ y) ((D.push g).map_comp _ _).symm))
  have h₂ := key (D.pushId (r ≫ g))
    (E.counitIso.inv.naturality ((D.push g).map ((D.ofFib r).map f)))
  exact h₁.trans (h₂.trans (congrArg (fun c => c ≫ (D.push (r := r ≫ g) (𝟙 l)).map (κ x) ≫ _)
    (D.pushComp_id_right g x)).symm)

/-- The displayed category of a diagram comes from a family of finitely cocomplete linear categories
when families of objects over maps to `⟨1⟩` come from unique objects and move by Kelly products. -/
theorem isRexFamily_displayed [∀ s : m ⟶ (1 : ℕ), HasFiniteColimits (D.Fam s)]
    (h : ∀ {k : ℕ} (r : m ⟶ k), (Functor.pi' fun j : Fin k =>
      D.push (r := r) (SegalGamma.segalMorphism k j)).IsEquivalence)
    (hq : ∀ {k : SegalGamma} (r : m ⟶ k) (g : k ⟶ (1 : ℕ)),
      ∃ q : (∀ j : Fin k, D.Fam (r ≫ SegalGamma.segalMorphism k j)) ⥤ D.Fam (r ≫ g),
        Nonempty (Functor.pi' (fun j : Fin k => D.push (r := r) (SegalGamma.segalMorphism k j)) ⋙
          q ≅ D.push g) ∧ IsKelly {j | g.hom.toFun j.succ ≠ 0} q) :
    D.displayed.IsRexFamily where
  exists_isCocart {k l r} g x := ⟨(D.push g).obj x, 𝟙 ((D.push g).obj x), D.isCocart_iff.2
    inferInstance⟩
  exists_obj {k r} x := by
    have := h r
    let F := Functor.pi' fun j : Fin k => D.push (r := r) (SegalGamma.segalMorphism k j)
    exact ⟨F.objPreimage x, fun j => (F.objObjPreimageIso x).hom j, fun j =>
      D.isCocart_iff.2 ((isIso_pi_iff _).1 (F.objObjPreimageIso x).isIso_hom j)⟩
  bijective {k l r g x y z} a ha := by
    have := h (r ≫ g)
    have hF := (Functor.FullyFaithful.ofFullyFaithful (Functor.pi' fun j : Fin l =>
      D.push (r := r ≫ g) (SegalGamma.segalMorphism l j))).map_bijective ((D.push g).obj x) y
    exact (Function.Bijective.piMap fun j => (((D.pushComp r g (SegalGamma.segalMorphism l j)).app
      x).symm.homCongr (@asIso _ _ _ _ (a j) (D.isCocart_iff.1 (ha j)))).bijective).comp hF
  hasFiniteColimits r := ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence (D.ofFib r)⟩
  exists_isKelly := by
    choose p l hp hl using fun s : m ⟶ (1 : ℕ) => exists_linear (D.ofFib s)
    refine ⟨p, l, fun {r} x z => ?_, fun {k} r g => ?_⟩
    · exact (D.ofFib r).map_injective (((D.ofFib r).map_smul _ _).trans
        ((congrArg (z • ·) ((D.ofFib r).map_id x)).trans (D.ofFib_scal x z).symm))
    · obtain ⟨q, ⟨e⟩, hq⟩ := hq r g
      choose π a using fun j : Fin k => D.exists_pushFunctor r (SegalGamma.segalMorphism k j)
      obtain ⟨γ, ⟨b⟩⟩ := D.exists_pushFunctor r g
      let E := D.ofFib (r ≫ g)
      refine ⟨π, γ, Functor.pi (fun j => D.ofFib (r ≫ SegalGamma.segalMorphism k j)) ⋙ q ⋙ E.inv,
        ⟨?_⟩, hq.of_isEquivalence _ E⟩
      exact Functor.isoWhiskerRight (NatIso.pi' fun j => (a j).some :
          Functor.pi' (fun j => (π j).functor) ⋙ Functor.pi (fun j => D.ofFib _) ≅
            D.ofFib r ⋙ Functor.pi' fun j => D.push (SegalGamma.segalMorphism k j)) (q ⋙ E.inv) ≪≫
        Functor.isoWhiskerLeft (D.ofFib r) (Functor.isoWhiskerRight e E.inv) ≪≫
          Functor.isoWhiskerRight b.symm E.inv ≪≫
            Functor.isoWhiskerLeft γ.functor E.asEquivalence.unitIso.symm

end FurtherProofs.CatC.PushDiagram
