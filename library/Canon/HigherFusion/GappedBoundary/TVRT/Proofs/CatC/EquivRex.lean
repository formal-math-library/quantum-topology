/-
Equivalences of families of finitely cocomplete linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cocart
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEquiv
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyEquiv

/-!
# Equivalences of families of finitely cocomplete linear categories

Equivalences of displayed categories are right exact, and a displayed category that is equivalent to
a family of finitely cocomplete linear categories is such a family.

## Main results

* `FurtherProofs.CatC.Displayed.IsEquiv.isRexMap`
* `FurtherProofs.CatC.Displayed.IsRexFamily.of_isEquiv`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

section General

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- Composition with an isomorphism of objects over one place is bijective. -/
theorem bijective_comp_iso {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : V.Ob i r} {z z' : V.Fib j (r ≫ g)} (e : z ≅ z') :
    Function.Bijective fun b : V.Hom h g x z => (V.comp b e.hom : V.Hom h g x z') := by
  have key {z z' : V.Fib j (r ≫ g)} (e : z ≅ z') (b : V.Hom h g x z) :
      (V.comp (V.comp b e.hom : V.Hom h g x z') e.inv : V.Hom h g x z) = b :=
    (V.assoc b e.hom e.inv).trans ((congrArg (V.comp b) e.hom_inv_id).trans (V.comp_id b))
  exact Function.bijective_iff_has_inverse.2
    ⟨fun c => V.comp c e.inv, key e, fun c => key e.symm c⟩

/-- Isomorphisms of objects over one place are cocartesian. -/
theorem isCocart_iso {i : P} {k : SegalGamma} {r : m ⟶ k} {x y : V.Fib i r} (e : x ≅ y) :
    V.IsCocart (h := le_refl i) (g := 𝟙 k) e.hom :=
  IsPush.isCocart (isPush_of_inverse e.hom_inv_id e.inv_hom_id)

namespace IsEquiv

variable {F : V' ⟶ V} (hF : IsEquiv F)

include hF

/-- Equivalences preserve and reflect cocartesian morphisms. -/
theorem isCocart_map_iff {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : V'.Ob i r} {y : V'.Ob j (r ≫ g)} {a : V'.Hom h g x y} :
    V.IsCocart (F.map a) ↔ V'.IsCocart a := by
  have key {n : P} (h' : j ≤ n) {l' : SegalGamma} (g' : l ⟶ l') (z : V'.Ob n (r ≫ g ≫ g')) :
      Function.Bijective (fun b : V.Hom h' (r := r ≫ g) g' (F.obj y) (F.obj z) =>
        (V.comp (F.map a) b : V.Hom (h.trans h') (g ≫ g') (F.obj x) (F.obj z))) ↔
      Function.Bijective fun b : V'.Hom h' (r := r ≫ g) g' y z =>
        (V'.comp a b : V'.Hom (h.trans h') (g ≫ g') x z) := by
    have h₁ := hF.bijective (h := h') (r := r ≫ g) (g := g') (x := y) (y := z)
    have h₂ := hF.bijective (h := h.trans h') (r := r) (g := g ≫ g') (x := x) (y := z)
    rw [← Function.Bijective.of_comp_iff _ h₁, ← Function.Bijective.of_comp_iff' h₂]
    exact iff_of_eq (congrArg Function.Bijective (funext fun b => (F.map_comp a b).symm))
  refine ⟨fun ha {n} h' {l'} g' z => (key h' g' z).1 (ha h' g' (F.obj z)),
    fun ha {n} h' {l'} g' z => ?_⟩
  obtain ⟨z', ⟨e⟩⟩ := hF.exists_iso (r := r ≫ g ≫ g') z
  have h₁ := bijective_comp_iso (h := h') (r := r ≫ g) (g := g') (x := F.obj y) e
  have h₂ := bijective_comp_iso (h := h.trans h') (r := r) (g := g ≫ g') (x := F.obj x) e
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  exact (congrArg Function.Bijective (funext fun b => V.assoc (F.map a) b e.hom)).mp
    (h₂.comp ((key h' g' z').2 (ha h' g' z')))

/-- Equivalences give equivalences of the categories of objects over one place. -/
theorem isEquivalence_fib (i : P) {k : SegalGamma} (r : m ⟶ k) :
    (Map.fib F i r).IsEquivalence where
  faithful := ⟨fun h => (hF.bijective (r := r) (g := 𝟙 k)).1 h⟩
  full := ⟨fun a => (hF.bijective (r := r) (g := 𝟙 k)).2 a⟩
  essSurj := ⟨fun y => hF.exists_iso y⟩

/-- Equivalences are right exact. -/
theorem isRexMap : IsRexMap F where
  isCocart ha := hF.isCocart_map_iff.2 ha
  preservesFiniteColimits i r := by
    have := hF.isEquivalence_fib i r
    infer_instance
  map_scal x z := hF.map_scal x z

/-- A functor that moves objects passes along an equivalence. -/
theorem exists_pushFunctor {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (π : V.PushFunctor h r g) : ∃ π' : V'.PushFunctor h r g,
      Nonempty (π'.functor ⋙ Map.fib F j (r ≫ g) ≅ Map.fib F i r ⋙ π.functor) := by
  have := hF.isEquivalence_fib j (r ≫ g)
  let E := Map.fib F j (r ≫ g)
  let c (x : V'.Fib i r) : π.functor.obj (F.obj x) ≅ E.obj (E.inv.obj (π.functor.obj (F.obj x))) :=
    E.asEquivalence.counitIso.symm.app _
  have key (x : V'.Fib i r) := (hF.bijective (h := h) (r := r) (g := g) (x := x)
    (y := E.inv.obj (π.functor.obj (F.obj x)))).2 (V.comp (π.arrow (F.obj x)) (c x).hom)
  choose a ha using key
  refine ⟨{ functor := Map.fib F i r ⋙ π.functor ⋙ E.inv
            arrow := a
            isCocart := fun x => hF.isCocart_map_iff.1 (@Eq.mpr _ _ (congrArg V.IsCocart (ha x))
              (IsCocart.comp (π.isCocart (F.obj x)) (isCocart_iso (c x))))
            naturality := fun {x y} f => hF.bijective.1 ?_ },
    ⟨Functor.isoWhiskerLeft (Map.fib F i r ⋙ π.functor) E.asEquivalence.counitIso⟩⟩
  have h₁ : F.map (V'.comp f (a y) : V'.Hom h g x _) =
      V.comp (π.arrow (F.obj x)) (π.functor.map (F.map f) ≫ (c y).hom) :=
    (F.map_comp f (a y)).trans ((congrArg (V.comp (F.map f)) (ha y)).trans
      ((V.assoc (F.map f) (π.arrow (F.obj y)) (c y).hom).symm.trans
        ((congrArg (fun b : V.Hom h g (F.obj x) (π.functor.obj (F.obj y)) => V.comp b (c y).hom)
          (π.naturality (F.map f))).trans
            (V.assoc (π.arrow (F.obj x)) (π.functor.map (F.map f)) (c y).hom))))
  let w : E.inv.obj (π.functor.obj (F.obj x)) ⟶ E.inv.obj (π.functor.obj (F.obj y)) :=
    E.inv.map (π.functor.map (F.map f))
  have h₂ : F.map (V'.comp (a x) w : V'.Hom h g x _) =
      V.comp (π.arrow (F.obj x)) ((c x).hom ≫ E.map w) :=
    (F.map_comp (a x) w).trans ((congrArg (fun b : V.Hom h g (F.obj x)
      (F.obj (E.inv.obj (π.functor.obj (F.obj x)))) => V.comp b (F.map w)) (ha x)).trans
        (V.assoc (π.arrow (F.obj x)) (c x).hom (F.map w)))
  exact h₁.trans ((congrArg (V.comp (π.arrow (F.obj x)))
    (E.asEquivalence.counitIso.inv.naturality _)).trans h₂.symm)

end IsEquiv

end General

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)}

/-- Displayed categories that are equivalent to families of finitely cocomplete linear categories
are such families. -/
theorem IsRexFamily.of_isEquiv {F : V' ⟶ V} (hF : IsEquiv F) (hV : V.IsRexFamily) :
    V'.IsRexFamily where
  exists_isCocart {k l r} g x := by
    obtain ⟨y, a, ha⟩ := hV.exists_isCocart g (F.obj x)
    obtain ⟨y', ⟨e⟩⟩ := hF.exists_iso (r := r ≫ g) y
    obtain ⟨b, hb⟩ := (hF.bijective (h := le_refl 0) (r := r) (g := g) (x := x) (y := y')).2
      (V.comp a e.inv)
    exact ⟨y', b, hF.isCocart_map_iff.1 (@Eq.mpr _ _ (congrArg V.IsCocart hb)
      (IsCocart.comp ha (isCocart_iso e.symm)))⟩
  exists_obj {k r} x := by
    obtain ⟨y, a, ha⟩ := hV.exists_obj fun j => F.obj (x j)
    obtain ⟨y', ⟨e⟩⟩ := hF.exists_iso y
    choose b hb using fun j => (hF.bijective (h := le_refl 0) (r := r)
      (g := SegalGamma.segalMorphism k j) (x := y') (y := x j)).2 (V.comp e.hom (a j))
    exact ⟨y', b, fun j => hF.isCocart_map_iff.1 (@Eq.mpr _ _ (congrArg V.IsCocart (hb j))
      (IsCocart.comp (isCocart_iso e) (ha j)))⟩
  bijective {k l r g x y z} a ha := by
    have h₁ := hF.bijective (h := le_refl 0) (r := r) (g := g) (x := x) (y := y)
    have h₂ := hV.bijective (x := F.obj x) (fun j => F.map (a j)) fun j =>
      hF.isCocart_map_iff.2 (ha j)
    have h₃ := Function.Bijective.piMap fun j => hF.bijective (h := le_refl 0) (r := r)
      (g := g ≫ SegalGamma.segalMorphism l j) (x := x) (y := z j)
    exact (Function.Bijective.of_comp_iff' h₃ _).1 ((congrArg Function.Bijective
      (funext fun b => funext fun j => (F.map_comp b (a j)).symm)).mp (h₂.comp h₁))
  hasFiniteColimits r := by
    have := hF.isEquivalence_fib 0 r
    have := hV.hasFiniteColimits r
    exact ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence (Map.fib F 0 r)⟩
  exists_isKelly := by
    have (r : m ⟶ (1 : ℕ)) := hF.isEquivalence_fib 0 r
    obtain ⟨_, _, hs, h⟩ := hV.exists_isKelly
    choose p l hp hl using fun r : m ⟶ (1 : ℕ) => exists_linear (Map.fib F 0 r)
    refine ⟨p, l, fun {r} x z => ?_, fun {k} r g => ?_⟩
    · exact (Map.fib F 0 r).map_injective (((Map.fib F 0 r).map_smul _ _).trans
        ((congrArg (z • ·) ((Map.fib F 0 r).map_id x)).trans
          ((hs (F.obj x) z).trans (hF.map_scal x z).symm)))
    · obtain ⟨π, γ, q, ⟨e⟩, hq⟩ := h r g
      choose π' a using fun j => hF.exists_pushFunctor (π j)
      obtain ⟨γ', ⟨b⟩⟩ := hF.exists_pushFunctor γ
      let E := Map.fib F 0 (r ≫ g)
      refine ⟨π', γ', Functor.pi (fun j => Map.fib F 0 (r ≫ SegalGamma.segalMorphism k j)) ⋙ q ⋙
        E.inv, ⟨?_⟩, hq.of_isEquivalence _ E⟩
      exact Functor.isoWhiskerRight (NatIso.pi' fun j => (a j).some :
          Functor.pi' (fun j => (π' j).functor) ⋙ Functor.pi (fun j => Map.fib F 0 _) ≅
            Map.fib F 0 r ⋙ Functor.pi' fun j => (π j).functor) (q ⋙ E.inv) ≪≫
        Functor.isoWhiskerLeft (Map.fib F 0 r) (Functor.isoWhiskerRight e E.inv) ≪≫
          Functor.isoWhiskerRight b.symm E.inv ≪≫
            Functor.isoWhiskerLeft γ'.functor E.asEquivalence.unitIso.symm

end FurtherProofs.CatC.Displayed
