import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.IsoNerveSegal

/-!
# Classification diagrams of fibres over pairs of objects

Two functors `P₁`, `P₂` with one source lift pairs of isomorphisms when isomorphisms out of the
two images of an object come from one isomorphism out of that object.  Then the two maps of
classification diagrams form, level by level, a Kan fibration, whose fibre over a pair of objects
is the classification diagram of the category of objects over that pair.

## Main definitions and results

* `CobordismGeneral.Algebras.LiftsIsoPairs`: pairs of isomorphisms lift.
* `CobordismGeneral.Algebras.EndsFibre`: the category of objects over a pair of objects.
* `CobordismGeneral.Algebras.fibration_lift_isoNerveMap`: the pair of maps is a Kan fibration.
* `CobordismGeneral.Algebras.isPullback_isoNerveMap_forget`: its fibres.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismGeneral.Algebras

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- Isomorphisms out of the two images of an object are the images of one isomorphism out of the
object, up to equalities of the targets. -/
def LiftsIsoPairs (P₁ P₂ : E ⥤ B) : Prop :=
  ∀ (e : E) (b₁ b₂ : B) (β₁ : P₁.obj e ≅ b₁) (β₂ : P₂.obj e ≅ b₂),
    ∃ (e' : E) (ε : e ≅ e') (h₁ : P₁.obj e' = b₁) (h₂ : P₂.obj e' = b₂),
      P₁.map ε.hom = β₁.hom ≫ eqToHom h₁.symm ∧ P₂.map ε.hom = β₂.hom ≫ eqToHom h₂.symm

/-- An object with two given images. -/
structure EndsFibre (P₁ P₂ : E ⥤ B) (b₁ b₂ : B) where
  /-- The object. -/
  obj : E
  /-- The first image. -/
  fst : P₁.obj obj = b₁
  /-- The second image. -/
  snd : P₂.obj obj = b₂

variable {P₁ P₂ : E ⥤ B} {b₁ b₂ : B}

instance EndsFibre.category : Category.{v} (EndsFibre P₁ P₂ b₁ b₂) where
  Hom x y := {f : x.obj ⟶ y.obj // P₁.map f = eqToHom (x.fst.trans y.fst.symm) ∧
    P₂.map f = eqToHom (x.snd.trans y.snd.symm)}
  id x := ⟨𝟙 x.obj, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by simp [f.2.1, f.2.2, g.2.1, g.2.2]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Morphisms of a fibre are equal when the underlying morphisms are. -/
@[ext]
theorem EndsFibre.hom_ext {x y : EndsFibre P₁ P₂ b₁ b₂} {f g : x ⟶ y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

variable (P₁ P₂ b₁ b₂) in
/-- The object underlying an object of a fibre. -/
def EndsFibre.forget : EndsFibre P₁ P₂ b₁ b₂ ⥤ E where
  obj x := x.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (EndsFibre.forget P₁ P₂ b₁ b₂).Faithful := ⟨fun h => Subtype.ext h⟩

/-- An object of a fibre is determined by the underlying object. -/
theorem EndsFibre.forget_obj_injective :
    Function.Injective (EndsFibre.forget P₁ P₂ b₁ b₂).obj := by
  rintro ⟨x, _, _⟩ ⟨y, _, _⟩ (rfl : x = y)
  rfl

/-- A functor into a groupoid of diagrams all of whose values and morphisms have identity
components at one object is the constant functor at the constant diagram. -/
theorem eq_const_of_forall_eqToHom {J K : Type*} [Category J] [Category K]
    (G : J ⥤ Core (K ⥤ B)) (c : B) (h : ∀ i j, (G.obj i).of.obj j = c)
    (h₁ : ∀ i {j j' : K} (f : j ⟶ j'),
      (G.obj i).of.map f = eqToHom ((h i j).trans (h i j').symm))
    (h₂ : ∀ {i i' : J} (g : i ⟶ i') (j : K),
      (G.map g).iso.hom.app j = eqToHom ((h i j).trans (h i' j).symm)) :
    G = (Functor.const J).obj (Core.mk ((Functor.const K).obj c)) := by
  refine CategoryTheory.Functor.ext
    (fun i => congrArg Core.mk (CategoryTheory.Functor.ext (h i) fun j j' f => ?_))
    fun i i' g => Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  · simp [h₁ i f]
  · simp [h₂ g j, core_eqToHom_iso_hom_app]

/-! ### The fibration -/

section Level

variable (n : ℕ)

/-- The level of the map of classification diagrams induced by a functor, as a functor between
groupoids of chains. -/
abbrev chainLevelFunctor (P : E ⥤ B) : Core (Fin (n + 1) ⥤ E) ⥤ Core (Fin (n + 1) ⥤ B) :=
  ((Functor.whiskeringRight (Fin (n + 1)) E B).obj P).core

/-- Pairs of isomorphisms lift along the functors of chains. -/
theorem exists_lift_chainLevelFunctor (hP : LiftsIsoPairs P₁ P₂) (e : Core (Fin (n + 1) ⥤ E))
    (c₁ c₂ : Core (Fin (n + 1) ⥤ B)) (β₁ : (chainLevelFunctor n P₁).obj e ⟶ c₁)
    (β₂ : (chainLevelFunctor n P₂).obj e ⟶ c₂) :
    ∃ (e' : Core (Fin (n + 1) ⥤ E)) (ε : e ⟶ e') (h₁ : (chainLevelFunctor n P₁).obj e' = c₁)
      (h₂ : (chainLevelFunctor n P₂).obj e' = c₂),
      (chainLevelFunctor n P₁).map ε = β₁ ≫ eqToHom h₁.symm ∧
        (chainLevelFunctor n P₂).map ε = β₂ ≫ eqToHom h₂.symm := by
  choose obj ε h₁ h₂ hε₁ hε₂ using fun j =>
    hP (e.of.obj j) (c₁.of.obj j) (c₂.of.obj j) (β₁.iso.app j) (β₂.iso.app j)
  let G : Fin (n + 1) ⥤ E := e.of.copyObj obj ε
  have key : ∀ (P : E ⥤ B) (c : Core (Fin (n + 1) ⥤ B)) (β : (chainLevelFunctor n P).obj e ⟶ c)
      (h : ∀ j, P.obj (obj j) = c.of.obj j),
      (∀ j, P.map (ε j).hom = β.iso.hom.app j ≫ eqToHom (h j).symm) →
      ∃ h' : (chainLevelFunctor n P).obj (Core.mk G) = c,
        (chainLevelFunctor n P).map (⟨e.of.isoCopyObj obj ε⟩ : e ⟶ Core.mk G) =
          β ≫ eqToHom h'.symm := by
    intro P c β h hε
    let b : e.of ⋙ P ≅ c.of := β.iso
    have hb : ∀ j, P.map (ε j).hom = b.hom.app j ≫ eqToHom (h j).symm := hε
    have hinv : ∀ j, P.map (ε j).inv = eqToHom (h j) ≫ b.inv.app j := fun j => by
      refine (cancel_mono (P.map (ε j).hom)).1 ?_
      rw [← P.map_comp, Iso.inv_hom_id, P.map_id, hb, Category.assoc, Iso.inv_hom_id_app_assoc,
        eqToHom_trans, eqToHom_refl]
    have h' : (chainLevelFunctor n P).obj (Core.mk G) = c :=
      congrArg Core.mk (CategoryTheory.Functor.ext h fun i j f => by
        change P.map ((ε i).inv ≫ e.of.map f ≫ (ε j).hom) =
          eqToHom (h i) ≫ c.of.map f ≫ eqToHom (h j).symm
        have := b.hom.naturality f
        simp only [Functor.comp_map] at this
        rw [P.map_comp, P.map_comp, hinv, hb, Category.assoc, reassoc_of% this,
          Iso.inv_hom_id_app_assoc])
    refine ⟨h', Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
    rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
      eqToHom_app]
    exact hε j
  obtain ⟨g₁, e₁⟩ := key P₁ c₁ β₁ h₁ hε₁
  obtain ⟨g₂, e₂⟩ := key P₂ c₂ β₂ h₂ hε₂
  exact ⟨_, _, g₁, g₂, e₁, e₂⟩

/-- Functors lifting pairs of isomorphisms induce, at every level, a Kan fibration of
classification diagrams. -/
theorem fibration_lift_isoNerveMap (hP : LiftsIsoPairs P₁ P₂) :
    Fibration (lift ((isoNerveMap P₁).app (op ⦋n⦌)) ((isoNerveMap P₂).app (op ⦋n⦌))) :=
  fibration_lift_nerveMap_of_exists_lift (chainLevelFunctor n P₁) (chainLevelFunctor n P₂)
    (exists_lift_chainLevelFunctor n hP)

/-- The vertex of the level `n` of a classification diagram given by an object: its constant
chain. -/
def constVertex (b : B) : ((isoNerve B).obj (op ⦋n⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (Core.mk ((Functor.const (Fin (n + 1))).obj b))

/-- A functor of chains lifts to the fibre when both of its images are constant. -/
theorem exists_comp_forget_eq {J : Type*} [Category J] (A : J ⥤ Core (Fin (n + 1) ⥤ E))
    (h₁ : A ⋙ chainLevelFunctor n P₁ =
      (Functor.const J).obj (Core.mk ((Functor.const (Fin (n + 1))).obj b₁)))
    (h₂ : A ⋙ chainLevelFunctor n P₂ =
      (Functor.const J).obj (Core.mk ((Functor.const (Fin (n + 1))).obj b₂))) :
    ∃ H : J ⥤ Core (Fin (n + 1) ⥤ EndsFibre P₁ P₂ b₁ b₂),
      H ⋙ chainLevelFunctor n (EndsFibre.forget P₁ P₂ b₁ b₂) = A := by
  have o₁ : ∀ i, (A.obj i).of ⋙ P₁ = (Functor.const (Fin (n + 1))).obj b₁ := fun i =>
    congrArg Core.of (Functor.congr_obj h₁ i)
  have o₂ : ∀ i, (A.obj i).of ⋙ P₂ = (Functor.const (Fin (n + 1))).obj b₂ := fun i =>
    congrArg Core.of (Functor.congr_obj h₂ i)
  let F : ∀ i, Fin (n + 1) ⥤ EndsFibre P₁ P₂ b₁ b₂ := fun i =>
    { obj := fun j => ⟨(A.obj i).of.obj j, Functor.congr_obj (o₁ i) j, Functor.congr_obj (o₂ i) j⟩
      map := fun f => ⟨(A.obj i).of.map f,
        by simpa using Functor.congr_hom (o₁ i) f, by simpa using Functor.congr_hom (o₂ i) f⟩
      map_id := fun _ => EndsFibre.hom_ext ((A.obj i).of.map_id _)
      map_comp := fun f g => EndsFibre.hom_ext ((A.obj i).of.map_comp f g) }
  have m₁ : ∀ {i i' : J} (g : i ⟶ i') (j : Fin (n + 1)), P₁.map ((A.map g).iso.hom.app j) =
      eqToHom (((F i).obj j).fst.trans ((F i').obj j).fst.symm) := fun {i i'} g j => by
    have := congrArg (fun φ => φ.iso.hom.app j) (Functor.congr_hom h₁ g)
    simp [core_eqToHom_iso_hom_app] at this
    exact this
  have m₂ : ∀ {i i' : J} (g : i ⟶ i') (j : Fin (n + 1)), P₂.map ((A.map g).iso.hom.app j) =
      eqToHom (((F i).obj j).snd.trans ((F i').obj j).snd.symm) := fun {i i'} g j => by
    have := congrArg (fun φ => φ.iso.hom.app j) (Functor.congr_hom h₂ g)
    simp [core_eqToHom_iso_hom_app] at this
    exact this
  let φ : ∀ {i i' : J} (g : i ⟶ i'), F i ≅ F i' := fun {i i'} g =>
    NatIso.ofComponents (fun j =>
      { hom := ⟨(A.map g).iso.hom.app j, m₁ g j, m₂ g j⟩
        inv := ⟨(A.map g).iso.inv.app j, by
          rw [← cancel_epi (P₁.map ((A.map g).iso.hom.app j)), ← P₁.map_comp,
            Iso.hom_inv_id_app, P₁.map_id, m₁]
          exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm, by
          rw [← cancel_epi (P₂.map ((A.map g).iso.hom.app j)), ← P₂.map_comp,
            Iso.hom_inv_id_app, P₂.map_id, m₂]
          exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm⟩
        hom_inv_id := EndsFibre.hom_ext (Iso.hom_inv_id_app _ j)
        inv_hom_id := EndsFibre.hom_ext (Iso.inv_hom_id_app _ j) })
      fun f => EndsFibre.hom_ext ((A.map g).iso.hom.naturality f)
  refine ⟨{ obj := fun i => Core.mk (F i)
            map := fun g => ⟨φ g⟩
            map_id := fun i => Core.hom_ext (NatTrans.ext (funext fun j => EndsFibre.hom_ext
              (congrArg (fun ψ => ψ.iso.hom.app j) (A.map_id i))))
            map_comp := fun f g => Core.hom_ext (NatTrans.ext (funext fun j => EndsFibre.hom_ext
              (congrArg (fun ψ => ψ.iso.hom.app j) (A.map_comp f g)))) }, ?_⟩
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i i' g => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Core.hom_ext (NatTrans.ext (funext fun j => rfl))

variable (P₁ P₂ b₁ b₂) in
/-- The classification diagram of the category of objects over a pair of objects is, at every
level, the fibre of the pair of maps of classification diagrams over the constant chains. -/
theorem isPullback_isoNerveMap_forget :
    IsPullback ((isoNerveMap (EndsFibre.forget P₁ P₂ b₁ b₂)).app (op ⦋n⦌)) (SSet.const
        (SSet.stdSimplex.obj₀Equiv.symm 0))
      (lift ((isoNerveMap P₁).app (op ⦋n⦌)) ((isoNerveMap P₂).app (op ⦋n⦌)))
      (lift (SSet.const (constVertex n b₁)) (SSet.const (constVertex n b₂)) :
        Δ[0] ⟶ (isoNerve B).obj (op ⦋n⦌) ⊗ (isoNerve B).obj (op ⦋n⦌)) := by
  have w : (isoNerveMap (EndsFibre.forget P₁ P₂ b₁ b₂)).app (op ⦋n⦌) ≫
      lift ((isoNerveMap P₁).app (op ⦋n⦌)) ((isoNerveMap P₂).app (op ⦋n⦌)) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        (lift (SSet.const (constVertex n b₁)) (SSet.const (constVertex n b₂)) :
          Δ[0] ⟶ (isoNerve B).obj (op ⦋n⦌) ⊗ (isoNerve B).obj (op ⦋n⦌)) := by
    have hc : ∀ (P : E ⥤ B) (c : B) (h : ∀ x : EndsFibre P₁ P₂ b₁ b₂, P.obj x.obj = c),
        (∀ {x y : EndsFibre P₁ P₂ b₁ b₂} (f : x ⟶ y),
          P.map f.1 = eqToHom ((h x).trans (h y).symm)) →
        ∀ {J : Type} [Category J] (A : J ⥤ Core (Fin (n + 1) ⥤ EndsFibre P₁ P₂ b₁ b₂)),
          (A ⋙ chainLevelFunctor n (EndsFibre.forget P₁ P₂ b₁ b₂)) ⋙ chainLevelFunctor n P =
            (Functor.const J).obj (Core.mk ((Functor.const (Fin (n + 1))).obj c)) := by
      intro P c h hm J _ A
      exact eq_const_of_forall_eqToHom _ c (fun i j => h ((A.obj i).of.obj j))
        (fun i {_ _} f => hm ((A.obj i).of.map f)) fun g j => hm ((A.map g).iso.hom.app j)
    ext k A
    · exact hc P₁ b₁ (fun x => x.fst) (fun f => f.2.1) A
    · exact hc P₂ b₂ (fun x => x.snd) (fun f => f.2.2) A
  refine IsPullback.of_forall_isPullback_app fun k => ?_
  induction k using Opposite.rec with | _ k
  rw [Limits.Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app (op k)) w, ?_, ?_⟩
  · rintro A A' ⟨h, -⟩
    have : (chainLevelFunctor n (EndsFibre.forget P₁ P₂ b₁ b₂)).Faithful :=
      ⟨fun {x y} f g h => Core.hom_ext (NatTrans.ext (funext fun j => EndsFibre.hom_ext
        (congrArg (fun ψ => ψ.iso.hom.app j) h)))⟩
    refine functor_eq_of_comp_eq (chainLevelFunctor n (EndsFibre.forget P₁ P₂ b₁ b₂)) ?_ h
    intro x y hxy
    exact congrArg Core.mk (functor_eq_of_comp_eq _ EndsFibre.forget_obj_injective
      (congrArg Core.of hxy))
  · intro A p hA
    obtain ⟨H, hH⟩ := exists_comp_forget_eq n (b₁ := b₁) (b₂ := b₂) (A : Fin (k.len + 1) ⥤ _)
      (congrArg Prod.fst hA) (congrArg Prod.snd hA)
    exact ⟨H, hH, SSet.yonedaEquiv.symm.injective SSet.stdSimplex.ext₀⟩

end Level

end CobordismGeneral.Algebras
