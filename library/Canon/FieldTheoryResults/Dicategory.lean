/-
Dicategory objects in concrete 2-categories.
-/
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Dicategory objects

The coherence axioms of a dicategory object are equations between the components of its
2-morphisms at cells. Composites of components are formed up to equalities of cells, which are
the compatibilities of the operations with sources and targets.

## Main definitions

* `FieldTheoryResults.Dicategory.Diagram`: the axioms [D3-1] to [D3-26] with their variants, one by one,
  gathered in the structures `VerticalCoherence`, `CompositionCoherence`, `AssociatorCoherence`,
  `PentagonCoherence`, `PassCoherence`, `SwitchIdentityCoherence`, `IdentityExpansionCoherence`.
* `FieldTheoryResults.Dicategory`: dicategory objects.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory

/-- The composite of two isomorphisms whose middle objects are equal. -/
abbrev glue {C : Type*} [Category C] {a b c d : C} (e : b = c) (f : a ≅ b) (g : c ≅ d) : a ≅ d :=
  f ≪≫ eqToIso e ≪≫ g

/-- Two isomorphisms between equal objects agree when their morphisms are equal up to the
equalities of their ends. -/
abbrev Agree {C : Type*} [Category C] {a b c d : C} (f : a ≅ b) (g : c ≅ d) (e : a = c)
    (e' : b = d) : Prop :=
  f.hom ≫ eqToHom e' = eqToHom e ≫ g.hom

namespace IsEqToHom

variable {C D E : Type*} [Category C] [Category D] [Category E] {x y : C} {f : x ⟶ y}

theorem eq (h : IsEqToHom f) : x = y := h.exists_eq.elim fun e _ => e

instance map (F : C ⥤ D) [h : IsEqToHom f] : IsEqToHom (F.map f) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, F.map_id x⟩

theorem isoInv {i : x ≅ y} (h : IsEqToHom i.hom) : IsEqToHom i.inv := by
  obtain ⟨rfl, e⟩ := h
  exact ⟨rfl, by simpa [e] using (i.hom_inv_id : i.hom ≫ i.inv = 𝟙 x)⟩

theorem refl (x : C) : IsEqToHom (𝟙 x) := ⟨rfl, rfl⟩

instance mapIsoInv {a b : C} (i : a ≅ b) (F : C ⥤ D) [h : IsEqToHom (F.map i.hom)] :
    IsEqToHom (F.map i.symm.hom) :=
  IsEqToHom.isoInv (i := F.mapIso i) h

instance mapMapIsoInv {a b : C} (i : a ≅ b) (F : C ⥤ D) (G : D ⥤ E)
    [h : IsEqToHom (G.map (F.map i.hom))] : IsEqToHom (G.map (F.map i.symm.hom)) :=
  IsEqToHom.mapIsoInv i (F ⋙ G) (h := h)

theorem isEqUpTo {z : C} (h : IsEqToHom f) (e : x = z) : IsEqUpTo f (𝟙 z) := by
  obtain ⟨rfl, rfl⟩ := h
  subst e
  exact ⟨rfl, rfl, by simp⟩

theorem isEqUpTo' {z : C} (h : IsEqToHom f) (e : z = x) : IsEqUpTo (𝟙 z) f := by
  obtain ⟨rfl, rfl⟩ := h
  subst e
  exact ⟨rfl, rfl, by simp⟩

end IsEqToHom

namespace IsEqUpTo

variable {C D : Type*} [Category C] [Category D] {x y x' y' x'' y'' : C} {f : x ⟶ y}
  {g : x' ⟶ y'} {k : x'' ⟶ y''}

theorem left (h : IsEqUpTo f g) : x = x' := h.elim fun e _ => e

theorem right (h : IsEqUpTo f g) : y = y' := h.elim fun _ h' => h'.elim fun e _ => e.symm

theorem symm (h : IsEqUpTo f g) : IsEqUpTo g f := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

theorem trans (h : IsEqUpTo f g) (h' : IsEqUpTo g k) : IsEqUpTo f k := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact ⟨rfl, rfl, by simp⟩

theorem map (h : IsEqUpTo f g) (F : C ⥤ D) : IsEqUpTo (F.map f) (F.map g) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

theorem isoInv {i : x ≅ y} {j : x' ≅ y'} (h : IsEqUpTo i.hom j.hom) :
    IsEqUpTo i.inv j.inv := by
  obtain ⟨rfl, rfl, e⟩ := h
  obtain rfl : i = j := Iso.ext (by simpa using e)
  exact ⟨rfl, rfl, by simp⟩

theorem app {F G : C ⥤ D} (α : F ⟶ G) {a b : C} (h : a = b) : IsEqUpTo (α.app a) (α.app b) := by
  subst h
  exact ⟨rfl, rfl, by simp⟩

theorem comm (h : IsEqUpTo f g) (e : x = x') (e' : y = y') :
    f ≫ eqToHom e' = eqToHom e ≫ g := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp

theorem pair {F G : D ⥤ C} {α : F ⟶ G} {a b : D} (hf : IsEqUpTo f (α.app a))
    (hg : IsEqUpTo g (α.app b)) (hab : a = b) : IsEqUpTo f g :=
  hf.trans ((IsEqUpTo.app α hab).trans hg.symm)

theorem mapIsoInv {E : Type*} [Category E] {F : E ⥤ C} {G H : D ⥤ C} {a b : E} {i : a ≅ b}
    {α : G ≅ H} {d : D} (h : IsEqUpTo (F.map i.hom) (α.hom.app d)) :
    IsEqUpTo (F.map i.inv) (α.inv.app d) :=
  IsEqUpTo.isoInv (i := F.mapIso i) (j := α.app d) h

theorem isEqToHom (h : IsEqUpTo f g) (hg : IsEqToHom g) : IsEqToHom f := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, by simp⟩

end IsEqUpTo

/-- A morphism of pairs with one image is an identity of equal pairs when both components are. -/
theorem StrictPullback.isEqToHom_of_components {A B C : Type*} [Category A] [Category B]
    [Category C] {F : A ⥤ B} {G : C ⥤ B} {x y : StrictPullback F G} {m : x ⟶ y}
    (h₁ : IsEqToHom m.fst) (h₂ : IsEqToHom m.snd) : IsEqToHom m := by
  obtain ⟨a, c, e⟩ := x
  obtain ⟨a', c', e'⟩ := y
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  obtain rfl : a = a' := e₁
  obtain rfl : c = c' := e₂
  exact ⟨rfl, StrictPullback.hom_ext h₁ h₂⟩

namespace Dicategory

variable {K : ConcreteTwoCategory.{u, v}}

namespace Operations

variable (C : Operations K)

/-- Vertical composition of two isomorphisms of 2-cells. -/
abbrev mapV {h h' k k' : C.C₂.carrier} (f : h ≅ h') (g : k ≅ k')
    (w : IsEqUpTo (C.t₁.toFunctor.map f.hom) (C.s₁.toFunctor.map g.hom) ) :
    C.compV h k w.left ≅ C.compV h' k' w.right :=
  C.vcomp.toFunctor.mapIso (StrictPullback.isoMk f g (w.comm _ _))

/-- Whiskering of an isomorphism of 2-cells and one of 1-cells. -/
abbrev mapR {h h' : C.C₂.carrier} {E E' : C.C₁.carrier} (f : h ≅ h') (g : E ≅ E')
    (w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map f.hom))
      (C.s₀.toFunctor.map g.hom)) :
    C.whR h E ((C.tgt₀_tgt₁ h).symm.trans w.left) ≅
      C.whR h' E' ((C.tgt₀_tgt₁ h').symm.trans w.right) :=
  C.whiskerR.toFunctor.mapIso (StrictPullback.isoMk f g (w.comm _ _))

/-- Whiskering of an isomorphism of 1-cells and one of 2-cells. -/
abbrev mapL {D D' : C.C₁.carrier} {k k' : C.C₂.carrier} (f : D ≅ D') (g : k ≅ k')
    (w : IsEqUpTo (C.t₀.toFunctor.map f.hom)
      (C.s₀.toFunctor.map (C.s₁.toFunctor.map g.hom))) :
    C.whL D k w.left ≅ C.whL D' k' w.right :=
  C.whiskerL.toFunctor.mapIso (StrictPullback.isoMk f g (w.comm _ _))

/-- An isomorphism of 2-cells composed with a 2-cell below. -/
abbrev mapVLeft {h h' : C.C₂.carrier} (f : h ≅ h') (k : C.C₂.carrier)
    [w : IsEqToHom (C.t₁.toFunctor.map f.hom)]
    (e : C.tgt₁ h = C.src₁ k) :
    C.compV h k (by grind) ≅ C.compV h' k (w.eq.symm.trans e) :=
  C.mapV f (Iso.refl k) ((w.isEqUpTo e).trans ⟨rfl, rfl, by simp⟩)

/-- An isomorphism of 2-cells composed with a 2-cell above. -/
abbrev mapVRight (h : C.C₂.carrier) {k k' : C.C₂.carrier} (g : k ≅ k')
    [w : IsEqToHom (C.s₁.toFunctor.map g.hom)]
    (e : C.tgt₁ h = C.src₁ k) :
    C.compV h k (by grind) ≅ C.compV h k' (e.trans w.eq) :=
  C.mapV (Iso.refl h) g ((IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' e)))

/-- An isomorphism of 2-cells whiskered on the right. -/
abbrev mapRLeft {h h' : C.C₂.carrier} (f : h ≅ h') (E : C.C₁.carrier)
    [w : IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map f.hom))]
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.whR h E (by grind) ≅ C.whR h' E
      ((C.tgt₀_tgt₁ h').symm.trans (w.eq.symm.trans ((C.tgt₀_tgt₁ h).trans e))) :=
  C.mapR f (Iso.refl E) ((w.isEqUpTo ((C.tgt₀_tgt₁ h).trans e)).trans ⟨rfl, rfl, by simp⟩)

/-- An isomorphism of 1-cells whiskering a 2-cell on the right. -/
abbrev mapRRight (h : C.C₂.carrier) {E E' : C.C₁.carrier} (g : E ≅ E')
    [w : IsEqToHom (C.s₀.toFunctor.map g.hom)]
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    C.whR h E (by grind) ≅ C.whR h E' (e.trans w.eq) :=
  C.mapR (Iso.refl h) g
    (IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' ((C.tgt₀_tgt₁ h).trans e)))

/-- An isomorphism of 1-cells whiskering a 2-cell on the left. -/
abbrev mapLLeft {D D' : C.C₁.carrier} (f : D ≅ D') (k : C.C₂.carrier)
    [w : IsEqToHom (C.t₀.toFunctor.map f.hom)]
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) :
    C.whL D k (by grind) ≅ C.whL D' k (w.eq.symm.trans e) :=
  C.mapL f (Iso.refl k) ((w.isEqUpTo e).trans ⟨rfl, rfl, by simp⟩)

/-- An isomorphism of 2-cells whiskered on the left. -/
abbrev mapLRight (D : C.C₁.carrier) {k k' : C.C₂.carrier} (g : k ≅ k')
    [w : IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map g.hom))]
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) :
    C.whL D k (by grind) ≅ C.whL D k' (e.trans w.eq) :=
  C.mapL (Iso.refl D) g (IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' e))

/-- The target of a whiskered isomorphism is an identity when the target of the isomorphism is. -/
instance mapRLeft_target {h h' : C.C₂.carrier} (f : h ≅ h') (E : C.C₁.carrier)
    [w : IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map f.hom))]
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) [hf : IsEqToHom (C.t₁.toFunctor.map f.hom)] :
    IsEqToHom (C.t₁.toFunctor.map (C.mapRLeft f E (w := w) e).hom) := by
  refine IsEqUpTo.isEqToHom ⟨Hom.congr_obj C.whiskerR_target _,
    (Hom.congr_obj C.whiskerR_target _).symm,
    Functor.congr_hom (congrArg Hom.toFunctor C.whiskerR_target) _⟩
    ?_
  show IsEqToHom (C.hcomp.toFunctor.map (C.rTarget.toFunctor.map _))
  exact IsEqToHom.map C.hcomp.toFunctor
    (h := StrictPullback.isEqToHom_of_components hf (IsEqToHom.refl E))

/-- The target of a whiskered isomorphism is an identity when the target of the isomorphism is. -/
instance mapLRight_target (D : C.C₁.carrier) {k k' : C.C₂.carrier} (g : k ≅ k')
    [w : IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map g.hom))]
    (e : C.tgt₀ D = C.src₀ (C.src₁ k)) [hg : IsEqToHom (C.t₁.toFunctor.map g.hom)] :
    IsEqToHom (C.t₁.toFunctor.map (C.mapLRight D g (w := w) e).hom) := by
  refine IsEqUpTo.isEqToHom ⟨Hom.congr_obj C.whiskerL_target _,
    (Hom.congr_obj C.whiskerL_target _).symm,
    Functor.congr_hom (congrArg Hom.toFunctor C.whiskerL_target) _⟩
    ?_
  show IsEqToHom (C.hcomp.toFunctor.map (C.lTarget.toFunctor.map _))
  exact IsEqToHom.map C.hcomp.toFunctor
    (h := StrictPullback.isEqToHom_of_components (IsEqToHom.refl D) hg)

/-- An isomorphism of 1-cells composed with a 1-cell on the right. -/
abbrev mapHLeft {D D' : C.C₁.carrier} (f : D ≅ D') (E : C.C₁.carrier)
    [w : IsEqToHom (C.t₀.toFunctor.map f.hom)]
    (e : C.tgt₀ D = C.src₀ E) :
    C.compH D E (by grind) ≅ C.compH D' E (w.eq.symm.trans e) :=
  C.hcomp.toFunctor.mapIso (StrictPullback.isoMk f (Iso.refl E)
    (((w.isEqUpTo e).trans ⟨rfl, rfl, by simp⟩).comm _ _))

/-- An isomorphism of 1-cells composed with a 1-cell on the left. -/
abbrev mapHRight (D : C.C₁.carrier) {E E' : C.C₁.carrier} (g : E ≅ E')
    [w : IsEqToHom (C.s₀.toFunctor.map g.hom)]
    (e : C.tgt₀ D = C.src₀ E) :
    C.compH D E (by grind) ≅ C.compH D E' (e.trans w.eq) :=
  C.hcomp.toFunctor.mapIso (StrictPullback.isoMk (Iso.refl D) g
    ((IsEqUpTo.trans ⟨rfl, rfl, by simp⟩ (w.isEqUpTo' e)).comm _ _))

end Operations

namespace Transformations

variable (C : Transformations K)

open Operations

instance topId_source_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.s₁.toFunctor.map (C.topId h).hom) :=
  C.topId_source ..

instance topId_target_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.t₁.toFunctor.map (C.topId h).hom) :=
  C.topId_target ..

instance bottomId_source_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.s₁.toFunctor.map (C.bottomId h).hom) :=
  C.bottomId_source ..

instance bottomId_target_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.t₁.toFunctor.map (C.bottomId h).hom) :=
  C.bottomId_target ..

instance vassoc_source_isEqToHom (h k l : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ k =
  C.src₁ l) :
    IsEqToHom (C.s₁.toFunctor.map (C.vassoc h k l e e').hom) :=
  C.vassoc_source ..

instance vassoc_target_isEqToHom (h k l : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ k =
  C.src₁ l) :
    IsEqToHom (C.t₁.toFunctor.map (C.vassoc h k l e e').hom) :=
  C.vassoc_target ..

instance expandR_source_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.s₁.toFunctor.map (C.expandR D E e).hom) :=
  C.expandR_source ..

instance expandR_target_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.expandR D E e).hom) :=
  C.expandR_target ..

instance expandL_source_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.s₁.toFunctor.map (C.expandL D E e).hom) :=
  C.expandL_source ..

instance expandL_target_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.expandL D E e).hom) :=
  C.expandL_target ..

instance dewhiskerR_source_isEqToHom (h k : C.C₂.carrier) (E : C.C₁.carrier) (e : C.tgt₁ h = C.src₁
  k)
    (eE : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    IsEqToHom (C.s₁.toFunctor.map (C.dewhiskerR h k E e eE).hom) :=
  C.dewhiskerR_source ..

instance dewhiskerR_target_isEqToHom (h k : C.C₂.carrier) (E : C.C₁.carrier) (e : C.tgt₁ h = C.src₁
  k)
    (eE : C.tgt₀ (C.src₁ h) = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.dewhiskerR h k E e eE).hom) :=
  C.dewhiskerR_target ..

instance dewhiskerL_source_isEqToHom (D : C.C₁.carrier) (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁
  k)
    (eD : C.tgt₀ D = C.src₀ (C.src₁ h)) :
    IsEqToHom (C.s₁.toFunctor.map (C.dewhiskerL D h k e eD).hom) :=
  C.dewhiskerL_source ..

instance dewhiskerL_target_isEqToHom (D : C.C₁.carrier) (h k : C.C₂.carrier) (e : C.tgt₁ h = C.src₁
  k)
    (eD : C.tgt₀ D = C.src₀ (C.src₁ h)) :
    IsEqToHom (C.t₁.toFunctor.map (C.dewhiskerL D h k e eD).hom) :=
  C.dewhiskerL_target ..

instance switch_source_isEqToHom (h k : C.C₂.carrier) (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)) :
    IsEqToHom (C.s₁.toFunctor.map (C.switch h k e).hom) :=
  C.switch_source ..

instance switch_target_isEqToHom (h k : C.C₂.carrier) (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k)) :
    IsEqToHom (C.t₁.toFunctor.map (C.switch h k e).hom) :=
  C.switch_target ..

instance passL_source_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.s₁.toFunctor.map (C.passL h).hom) :=
  C.passL_source ..

instance passL_target_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.t₁.toFunctor.map (C.passL h).hom) :=
  C.passL_target ..

instance passR_source_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.s₁.toFunctor.map (C.passR h).hom) :=
  C.passR_source ..

instance passR_target_isEqToHom (h : C.C₂.carrier) :
    IsEqToHom (C.t₁.toFunctor.map (C.passR h).hom) :=
  C.passR_target ..

instance swap_source_isEqToHom (a : C.C₀.carrier) :
    IsEqToHom (C.s₁.toFunctor.map (C.swap a).hom) :=
  C.swap_source ..

instance swap_target_isEqToHom (a : C.C₀.carrier) :
    IsEqToHom (C.t₁.toFunctor.map (C.swap a).hom) :=
  C.swap_target ..

instance idExpandL_target_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.idExpandL D E e).hom) :=
  C.idExpandL_target ..

instance idExpandR_target_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.idExpandR D E e).hom) :=
  C.idExpandR_target ..

instance flip_target_isEqToHom (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.t₁.toFunctor.map (C.flip D E e).hom) :=
  C.flip_target ..

instance hassoc_source_isEqToHom (D E F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E)
    (e' : C.tgt₀ E = C.src₀ F) :
    IsEqToHom (C.s₀.toFunctor.map (C.hassoc D E F e e').hom) :=
  C.hassoc_source ..

instance hassoc_target_isEqToHom (D E F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E)
    (e' : C.tgt₀ E = C.src₀ F) :
    IsEqToHom (C.t₀.toFunctor.map (C.hassoc D E F e e').hom) :=
  C.hassoc_target ..

/-- Components of the horizontal associator at equal triples agree. -/
theorem hassoc_congr {D E F D' E' F' : C.C₁.carrier} (hD : D = D') (hE : E = E') (hF : F = F')
    (e : C.tgt₀ D = C.src₀ E) (e₁ : C.tgt₀ E = C.src₀ F) (e' : C.tgt₀ D' = C.src₀ E')
    (e₁' : C.tgt₀ E' = C.src₀ F') :
    IsEqUpTo (C.hassoc D E F e e₁).hom (C.hassoc D' E' F' e' e₁').hom := by
  subst hD hE hF
  exact ⟨rfl, rfl, by simp⟩

theorem whiskerAssocR_source_inv (h : C.C₂.carrier) (E F : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    IsEqUpTo (C.s₁.toFunctor.map (C.whiskerAssocR h E F e e').symm.hom)
      (C.hassoc (C.src₁ h) E F (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.whiskerAssocR h E F e e')) (C.whiskerAssocR_source
    h E F e e')

theorem whiskerAssocL_source_inv (D E : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k)) :
    IsEqUpTo (C.s₁.toFunctor.map (C.whiskerAssocL D E k e e').symm.hom)
      (C.hassoc D E (C.src₁ k) (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.whiskerAssocL D E k e e')) (C.whiskerAssocL_source
    D E k e e')

theorem whiskerAssocM_source_inv (D : C.C₁.carrier) (h : C.C₂.carrier)
    (F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ (C.src₁ h))
    (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    IsEqUpTo (C.s₁.toFunctor.map (C.whiskerAssocM D h F e e').symm.hom)
      (C.hassoc D (C.src₁ h) F (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.whiskerAssocM D h F e e')) (C.whiskerAssocM_source
    D h F e e')

theorem whiskerAssocR_target_inv (h : C.C₂.carrier) (E F : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    IsEqUpTo (C.t₁.toFunctor.map (C.whiskerAssocR h E F e e').symm.hom)
      (C.hassoc (C.tgt₁ h) E F (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso (C.whiskerAssocR h E F e e')) (C.whiskerAssocR_target
    h E F e e')

theorem whiskerAssocL_target_inv (D E : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k)) :
    IsEqUpTo (C.t₁.toFunctor.map (C.whiskerAssocL D E k e e').symm.hom)
      (C.hassoc D E (C.tgt₁ k) (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso (C.whiskerAssocL D E k e e')) (C.whiskerAssocL_target
    D E k e e')

theorem whiskerAssocM_target_inv (D : C.C₁.carrier) (h : C.C₂.carrier)
    (F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ (C.src₁ h))
    (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    IsEqUpTo (C.t₁.toFunctor.map (C.whiskerAssocM D h F e e').symm.hom)
      (C.hassoc D (C.tgt₁ h) F (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso (C.whiskerAssocM D h F e e')) (C.whiskerAssocM_target
    D h F e e')

theorem idExpandL_source_inv (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqUpTo (C.s₁.toFunctor.map (C.idExpandL D E e).symm.hom)
      (C.hassoc (C.idCell₁ (C.src₀ D)) D E (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.idExpandL D E e)) (C.idExpandL_source D E e)

theorem idExpandR_source_inv (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqUpTo (C.s₁.toFunctor.map (C.idExpandR D E e).symm.hom)
      (C.hassoc D E (C.idCell₁ (C.tgt₀ E)) (by grind) (by grind)).hom :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.idExpandR D E e))
    (j := (C.hassoc D E (C.idCell₁ (C.tgt₀ E)) (by grind) (by grind)).symm) (C.idExpandR_source D E
      e)

theorem flip_source_inv (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqUpTo (C.s₁.toFunctor.map (C.flip D E e).symm.hom)
      (C.hassoc D (C.idCell₁ (C.tgt₀ D)) E (by grind) (by grind)).inv :=
  IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso (C.flip D E e)) (C.flip_source D E e)

/-- Morphisms equal to components of the associator at equal triples agree. -/
theorem assocPair {x y x' y' D E F D' E' F' : C.C₁.carrier} {f : x ⟶ y} {g : x' ⟶ y'}
    {e : C.tgt₀ D = C.src₀ E} {e₁ : C.tgt₀ E = C.src₀ F} {e' : C.tgt₀ D' = C.src₀ E'}
    {e₁' : C.tgt₀ E' = C.src₀ F'} (hf : IsEqUpTo f (C.hassoc D E F e e₁).hom)
    (hg : IsEqUpTo g (C.hassoc D' E' F' e' e₁').hom) (hD : D = D' := by grind)
    (hE : E = E' := by grind)
    (hF : F = F' := by grind) : IsEqUpTo f g :=
  hf.trans ((C.hassoc_congr hD hE hF e e₁ e' e₁').trans hg.symm)

/-- Morphisms equal to components of the inverse associator at equal triples agree. -/
theorem assocInvPair {x y x' y' D E F D' E' F' : C.C₁.carrier} {f : x ⟶ y} {g : x' ⟶ y'}
    {e : C.tgt₀ D = C.src₀ E} {e₁ : C.tgt₀ E = C.src₀ F} {e' : C.tgt₀ D' = C.src₀ E'}
    {e₁' : C.tgt₀ E' = C.src₀ F'} (hf : IsEqUpTo f (C.hassoc D E F e e₁).inv)
    (hg : IsEqUpTo g (C.hassoc D' E' F' e' e₁').inv) (hD : D = D' := by grind)
    (hE : E = E' := by grind)
    (hF : F = F' := by grind) : IsEqUpTo f g :=
  hf.trans ((C.hassoc_congr hD hE hF e e₁ e' e₁').isoInv.trans hg.symm)

/-- A morphism equal to an associator component has identities as its sources. -/
theorem whiskerBoundary₀ {x y : C.C₁.carrier} {f : x ⟶ y} {D E F : C.C₁.carrier}
    {e : C.tgt₀ D = C.src₀ E} {e₁ : C.tgt₀ E = C.src₀ F}
    (hf : IsEqUpTo f (C.hassoc D E F e e₁).hom ∨ IsEqUpTo f (C.hassoc D E F e e₁).inv) :
    IsEqToHom (C.s₀.toFunctor.map f) ∧ IsEqToHom (C.t₀.toFunctor.map f) := by
  rcases hf with h | h
  · exact ⟨(h.map _).isEqToHom (C.hassoc_source D E F e e₁),
      (h.map _).isEqToHom (C.hassoc_target D E F e e₁)⟩
  · exact ⟨(h.map _).isEqToHom (C.hassoc_source D E F e e₁).mapIsoInv,
      (h.map _).isEqToHom (C.hassoc_target D E F e e₁).mapIsoInv⟩

instance whiskerAssocR_source₀ (h : C.C₂.carrier) (E F : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.whiskerAssocR h E F e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocR_source h E F e e'))).1

instance whiskerAssocL_source₀ (D E : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k)) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.whiskerAssocL D E k e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocL_source D E k e e'))).1

instance whiskerAssocM_source₀ (D : C.C₁.carrier) (h : C.C₂.carrier)
    (F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ (C.src₁ h))
    (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.whiskerAssocM D h F e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocM_source D h F e e'))).1

instance whiskerAssocR_target₀ (h : C.C₂.carrier) (E F : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) :
    IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map (C.whiskerAssocR h E F e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocR_target h E F e e'))).2

instance whiskerAssocL_target₀ (D E : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k)) :
    IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map (C.whiskerAssocL D E k e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocL_target D E k e e'))).2

instance whiskerAssocM_target₀ (D : C.C₁.carrier) (h : C.C₂.carrier)
    (F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ (C.src₁ h))
    (e' : C.tgt₀ (C.src₁ h) = C.src₀ F) :
    IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map (C.whiskerAssocM D h F e e').hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.whiskerAssocM_target D h F e e'))).2

instance idExpandL_source₀ (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.idExpandL D E e).hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.idExpandL_source D E e))).1

instance idExpandR_source₀ (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.idExpandR D E e).hom)) :=
  (C.whiskerBoundary₀ (Or.inr (C.idExpandR_source D E e))).1

instance flip_source₀ (D E : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ E) :
    IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map (C.flip D E e).hom)) :=
  (C.whiskerBoundary₀ (Or.inl (C.flip_source D E e))).1

end Transformations

open Transformations

namespace Diagram

/-- [D3-1]: at an identity 2-cell the top and bottom identities agree. -/
def TopEqBottom (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (C.topId (C.idCell₂ D)) (C.bottomId (C.idCell₂ D)) (by grind) (by grind)

/-- [D3-2]: the vertical associator is compatible with an identity on top. -/
def VassocTop (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  Agree (glue (by grind) (C.vassoc (C.idCell₂ (C.src₁ h)) h k (by grind) (by grind)) <|
      C.topId (C.compV h k (by grind)))
    (C.mapVLeft (C.topId h) k (by grind)) (by grind) (by grind)

/-- The variant of [D3-2]: the vertical associator is compatible with an identity below. -/
def VassocBottom (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  Agree (glue (by grind) (C.vassoc h k (C.idCell₂ (C.tgt₁ k)) (by grind) (by grind)) <|
      C.mapVRight h (C.bottomId k) (by grind))
    (C.bottomId (C.compV h k (by grind))) (by grind) (by grind)

/-- [D3-3]: the vertical associator cancels an identity between two 2-cells. -/
def VassocMiddle (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  Agree (glue (by grind) (C.vassoc h (C.idCell₂ (C.src₁ k)) k (by grind) (by grind)) <|
      C.mapVRight h (C.topId k) (by grind))
    (C.mapVLeft (C.bottomId h) k (by grind)) (by grind) (by grind)

/-- [D3-4]: the pentagon of the vertical associator. -/
def VassocPentagon (C : Transformations K) : Prop :=
  ∀ (h k l m : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  ∀ _ : C.tgt₁ k = C.src₁ l, ∀ _ : C.tgt₁ l = C.src₁ m,
  Agree (glue (by grind) (C.mapVLeft (C.vassoc h k l (by grind) (by grind)) m (by grind)) <|
      glue (by grind) (C.vassoc h (C.compV k l (by grind)) m (by grind) (by grind)) <|
      C.mapVRight h (C.vassoc k l m (by grind) (by grind)) (by grind))
    (glue (by grind) (C.vassoc (C.compV h k (by grind)) l m (by grind) (by grind)) <|
      C.vassoc h k (C.compV l m (by grind)) (by grind) (by grind)) (by grind) (by grind)

/-- [D3-5]: dewhiskering an identity on top on the right agrees with the top identity. -/
def DewhiskerRTop (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.dewhiskerR (C.idCell₂ (C.src₁ h)) h E (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.expandR (C.src₁ h) E (by grind)) (C.whR h E (by grind)) (by grind)) <|
      C.topId (C.whR h E (by grind)))
    (C.mapRLeft (C.topId h) E (by grind)) (by grind) (by grind)

/-- The first variant of [D3-5]: the same for an identity below. -/
def DewhiskerRBottom (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.dewhiskerR h (C.idCell₂ (C.tgt₁ h)) E (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whR h E (by grind)) (C.expandR (C.tgt₁ h) E (by grind)) (by grind)) <|
      C.bottomId (C.whR h E (by grind)))
    (C.mapRLeft (C.bottomId h) E (by grind)) (by grind) (by grind)

/-- The second variant of [D3-5]: the same for a whisker on the left and an identity on top. -/
def DewhiskerLTop (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.dewhiskerL D (C.idCell₂ (C.src₁ k)) k (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.expandL D (C.src₁ k) (by grind)) (C.whL D k (by grind)) (by grind)) <|
      C.topId (C.whL D k (by grind)))
    (C.mapLRight D (C.topId k) (by grind)) (by grind) (by grind)

/-- The third variant of [D3-5]: the same for a whisker on the left and an identity below. -/
def DewhiskerLBottom (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.dewhiskerL D k (C.idCell₂ (C.tgt₁ k)) (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whL D k (by grind)) (C.expandL D (C.tgt₁ k) (by grind)) (by grind)) <|
      C.bottomId (C.whL D k (by grind)))
    (C.mapLRight D (C.bottomId k) (by grind)) (by grind) (by grind)

/-- [D3-6]: the switch with an identity on the right is given by the unit 2-data. -/
def SwitchIdRight (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.switch h (C.idCell₂ E) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.expandL (C.src₁ h) E (by grind)) (C.whR h E (by grind)) (by grind)) <|
      C.topId (C.whR h E (by grind)))
    (glue (by grind)
        (C.mapVRight (C.whR h E (by grind)) (C.expandL (C.tgt₁ h) E (by grind)) (by grind)) <|
      C.bottomId (C.whR h E (by grind))) (by grind) (by grind)

/-- The variant of [D3-6]: the switch with an identity on the left is given by the unit 2-data. -/
def SwitchIdLeft (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.switch (C.idCell₂ D) k (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whL D k (by grind)) (C.expandR D (C.tgt₁ k) (by grind)) (by grind)) <|
      C.bottomId (C.whL D k (by grind)))
    (glue (by grind)
        (C.mapVLeft (C.expandR D (C.src₁ k) (by grind)) (C.whL D k (by grind)) (by grind)) <|
      C.topId (C.whL D k (by grind))) (by grind) (by grind)

/-- [D3-7]: the right dewhisker respects the vertical associator. -/
def DewhiskerRVassoc (C : Transformations K) : Prop :=
  ∀ (h k l : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₁ h = C.src₁ k, ∀ _ : C.tgt₁ k = C.src₁ l,
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.mapRLeft (C.vassoc h k l (by grind) (by grind)) E (by grind)) <|
      glue (by grind) (C.dewhiskerR h (C.compV k l (by grind)) E (by grind) (by grind)) <|
      C.mapVRight (C.whR h E (by grind)) (C.dewhiskerR k l E (by grind) (by grind)) (by grind))
    (glue (by grind) (C.dewhiskerR (C.compV h k (by grind)) l E (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.dewhiskerR h k E (by grind) (by grind)) (C.whR l E (by grind)) (by grind)) <|
      C.vassoc (C.whR h E (by grind)) (C.whR k E (by grind)) (C.whR l E (by grind)) (by grind)
        (by grind)) (by grind) (by grind)

/-- The variant of [D3-7]: the left dewhisker respects the vertical associator. -/
def DewhiskerLVassoc (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (h k l : C.C₂.carrier),
  ∀ _ : C.tgt₁ h = C.src₁ k, ∀ _ : C.tgt₁ k = C.src₁ l,
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ h),
  Agree (glue (by grind) (C.mapLRight D (C.vassoc h k l (by grind) (by grind)) (by grind)) <|
      glue (by grind) (C.dewhiskerL D h (C.compV k l (by grind)) (by grind) (by grind)) <|
      C.mapVRight (C.whL D h (by grind)) (C.dewhiskerL D k l (by grind) (by grind)) (by grind))
    (glue (by grind) (C.dewhiskerL D (C.compV h k (by grind)) l (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.dewhiskerL D h k (by grind) (by grind)) (C.whL D l (by grind)) (by grind)) <|
      C.vassoc (C.whL D h (by grind)) (C.whL D k (by grind)) (C.whL D l (by grind)) (by grind)
        (by grind)) (by grind) (by grind)

/-- [D3-8]: the switch with a vertical composite on the left is made of two switches. -/
def SwitchCompLeft (C : Transformations K) : Prop :=
  ∀ (h h' k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ h',
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.mapVLeft (C.dewhiskerR h h' (C.src₁ k) (by grind) (by grind))
          (C.whL (C.tgt₁ h') k (by grind)) (by grind)) <|
      glue (by grind) (C.vassoc (C.whR h (C.src₁ k) (by grind)) (C.whR h' (C.src₁ k) (by grind))
          (C.whL (C.tgt₁ h') k (by grind)) (by grind) (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whR h (C.src₁ k) (by grind)) (C.switch h' k (by grind)) (by grind)) <|
      glue (by grind) ((C.vassoc (C.whR h (C.src₁ k) (by grind)) (C.whL (C.src₁ h') k (by grind))
            (C.whR h' (C.tgt₁ k) (by grind)) (by grind) (by grind)).symm) <|
      glue (by grind)
        (C.mapVLeft (C.switch h k (by grind)) (C.whR h' (C.tgt₁ k) (by grind)) (by grind)) <|
      C.vassoc (C.whL (C.src₁ h) k (by grind)) (C.whR h (C.tgt₁ k) (by grind))
        (C.whR h' (C.tgt₁ k) (by grind)) (by grind) (by grind))
    (glue (by grind) (C.switch (C.compV h h' (by grind)) k (by grind)) <|
      C.mapVRight (C.whL (C.src₁ h) k (by grind))
        (C.dewhiskerR h h' (C.tgt₁ k) (by grind) (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-8]: the switch with a vertical composite on the right is made of two
switches. -/
def SwitchCompRight (C : Transformations K) : Prop :=
  ∀ (h k k' : C.C₂.carrier), ∀ _ : C.tgt₁ k = C.src₁ k',
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.mapVRight (C.whR h (C.src₁ k) (by grind))
          (C.dewhiskerL (C.tgt₁ h) k k' (by grind) (by grind)) (by grind)) <|
      glue (by grind) ((C.vassoc (C.whR h (C.src₁ k) (by grind)) (C.whL (C.tgt₁ h) k (by grind))
            (C.whL (C.tgt₁ h) k' (by grind)) (by grind) (by grind)).symm) <|
      glue (by grind)
        (C.mapVLeft (C.switch h k (by grind)) (C.whL (C.tgt₁ h) k' (by grind)) (by grind)) <|
      glue (by grind) (C.vassoc (C.whL (C.src₁ h) k (by grind)) (C.whR h (C.tgt₁ k) (by grind))
          (C.whL (C.tgt₁ h) k' (by grind)) (by grind) (by grind)) <|
      C.mapVRight (C.whL (C.src₁ h) k (by grind)) (C.switch h k' (by grind)) (by grind))
    (glue (by grind) (C.switch h (C.compV k k' (by grind)) (by grind)) <|
      glue (by grind) (C.mapVLeft (C.dewhiskerL (C.src₁ h) k k' (by grind) (by grind))
          (C.whR h (C.tgt₁ k') (by grind)) (by grind)) <|
      C.vassoc (C.whL (C.src₁ h) k (by grind)) (C.whL (C.src₁ h) k' (by grind))
        (C.whR h (C.tgt₁ k') (by grind)) (by grind) (by grind)) (by grind) (by grind)

/-- [D3-9]: the right vertical identity expansion respects the associators of right whiskers. -/
def ExpandRAssoc (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.expandR D E (by grind)) F (by grind)) <|
      glue (by grind) (C.expandR (C.compH D E (by grind)) F (by grind)) <|
      C.id₂.toFunctor.mapIso (C.hassoc D E F (by grind) (by grind)))
    (glue (by grind) (C.whiskerAssocR (C.idCell₂ D) E F (by grind) (by grind)) <|
      C.expandR D (C.compH E F (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-9]: the left vertical identity expansion respects the associators of left
whiskers. -/
def ExpandLAssoc (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.expandL (C.compH D E (by grind)) F (by grind)) <|
      C.id₂.toFunctor.mapIso (C.hassoc D E F (by grind) (by grind)))
    (glue (by grind) (C.whiskerAssocL D E (C.idCell₂ F) (by grind) (by grind)) <|
      glue (by grind) (C.mapLRight D (C.expandL E F (by grind)) (by grind)) <|
      C.expandL D (C.compH E F (by grind)) (by grind)) (by grind) (by grind)

/-- [D3-10]: the two vertical identity expansions respect the middle associator. -/
def ExpandMiddleAssoc (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.expandL D E (by grind)) F (by grind)) <|
      glue (by grind) (C.expandR (C.compH D E (by grind)) F (by grind)) <|
      C.id₂.toFunctor.mapIso (C.hassoc D E F (by grind) (by grind)))
    (glue (by grind) (C.whiskerAssocM D (C.idCell₂ E) F (by grind) (by grind)) <|
      glue (by grind) (C.mapLRight D (C.expandR E F (by grind)) (by grind)) <|
      C.expandL D (C.compH E F (by grind)) (by grind)) (by grind) (by grind)

/-- [D3-11]: the right dewhisker respects the associators of right whiskers. -/
def DewhiskerRAssoc (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier) (E F : C.C₁.carrier),
  ∀ _ : C.tgt₁ h = C.src₁ k, ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.dewhiskerR h k E (by grind) (by grind)) F (by grind)) <|
      glue (by grind)
        (C.dewhiskerR (C.whR h E (by grind)) (C.whR k E (by grind)) F (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocR h E F (by grind) (by grind))
        (C.whiskerAssocR k E F (by grind) (by grind))
        (C.assocPair (C.whiskerAssocR_target ..) (C.whiskerAssocR_source ..)))
    (glue (by grind) (C.whiskerAssocR (C.compV h k (by grind)) E F (by grind) (by grind)) <|
      C.dewhiskerR h k (C.compH E F (by grind)) (by grind) (by grind)) (by grind) (by grind)

/-- The variant of [D3-11]: the left dewhisker respects the associators of left whiskers. -/
def DewhiskerLAssoc (C : Transformations K) : Prop :=
  ∀ (D E : C.C₁.carrier) (h k : C.C₂.carrier),
  ∀ _ : C.tgt₁ h = C.src₁ k, ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ (C.src₁ h),
  Agree (glue (by grind) (C.whiskerAssocL D E (C.compV h k (by grind)) (by grind) (by grind)) <|
      glue (by grind) (C.mapLRight D (C.dewhiskerL E h k (by grind) (by grind)) (by grind)) <|
      C.dewhiskerL D (C.whL E h (by grind)) (C.whL E k (by grind)) (by grind) (by grind))
    (glue (by grind) (C.dewhiskerL (C.compH D E (by grind)) h k (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocL D E h (by grind) (by grind))
        (C.whiskerAssocL D E k (by grind) (by grind))
        (C.assocPair (C.whiskerAssocL_target ..) (C.whiskerAssocL_source ..))) (by grind) (by grind)

/-- [D3-12]: the two dewhiskers respect the middle associator. -/
def DewhiskerMiddleAssoc (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (h k : C.C₂.carrier) (F : C.C₁.carrier),
  ∀ _ : C.tgt₁ h = C.src₁ k, ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ h),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.dewhiskerL D h k (by grind) (by grind)) F (by grind)) <|
      glue (by grind)
        (C.dewhiskerR (C.whL D h (by grind)) (C.whL D k (by grind)) F (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocM D h F (by grind) (by grind))
        (C.whiskerAssocM D k F (by grind) (by grind))
        (C.assocPair (C.whiskerAssocM_target ..) (C.whiskerAssocM_source ..)))
    (glue (by grind) (C.whiskerAssocM D (C.compV h k (by grind)) F (by grind) (by grind)) <|
      glue (by grind) (C.mapLRight D (C.dewhiskerR h k F (by grind) (by grind)) (by grind)) <|
      C.dewhiskerL D (C.whR h F (by grind)) (C.whR k F (by grind)) (by grind) (by grind))
    (by grind) (by grind)

/-- [D3-13]: the switch respects a 1-cell whiskered on the right. -/
def SwitchWhiskerR (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier) (F : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k),
  ∀ _ : C.tgt₀ (C.src₁ k) = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.switch h k (by grind)) F (by grind)) <|
      glue (by grind) (C.dewhiskerR (C.whL (C.src₁ h) k (by grind)) (C.whR h (C.tgt₁ k) (by grind))
          F (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocM (C.src₁ h) k F (by grind) (by grind))
        (C.whiskerAssocR h (C.tgt₁ k) F (by grind) (by grind))
        (C.assocPair (C.whiskerAssocM_target ..) (C.whiskerAssocR_source ..)))
    (glue (by grind) (C.dewhiskerR (C.whR h (C.src₁ k) (by grind)) (C.whL (C.tgt₁ h) k (by grind)) F
          (by grind) (by grind)) <|
      glue (by grind) (C.mapV (C.whiskerAssocR h (C.src₁ k) F (by grind) (by grind))
          (C.whiskerAssocM (C.tgt₁ h) k F (by grind) (by grind))
          (C.assocPair (C.whiskerAssocR_target ..) (C.whiskerAssocM_source ..))) <|
      C.switch h (C.whR k F (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-13]: the switch respects a 1-cell whiskered on the left. -/
def SwitchWhiskerL (C : Transformations K) : Prop :=
  ∀ (B : C.C₁.carrier) (h k : C.C₂.carrier),
  ∀ _ : C.tgt₀ B = C.src₀ (C.src₁ h),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.mapLRight B (C.switch h k (by grind)) (by grind)) <|
      glue (by grind) (C.dewhiskerL B (C.whL (C.src₁ h) k (by grind))
          (C.whR h (C.tgt₁ k) (by grind)) (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocL B (C.src₁ h) k (by grind) (by grind)).symm
        (C.whiskerAssocM B h (C.tgt₁ k) (by grind) (by grind)).symm
        (C.assocInvPair (C.whiskerAssocL_target_inv ..) (C.whiskerAssocM_source_inv ..)))
    (glue (by grind) (C.dewhiskerL B (C.whR h (C.src₁ k) (by grind)) (C.whL (C.tgt₁ h) k (by grind))
          (by grind) (by grind)) <|
      glue (by grind) (C.mapV (C.whiskerAssocM B h (C.src₁ k) (by grind) (by grind)).symm
          (C.whiskerAssocL B (C.tgt₁ h) k (by grind) (by grind)).symm
          (C.assocInvPair (C.whiskerAssocM_target_inv ..) (C.whiskerAssocL_source_inv ..))) <|
      C.switch (C.whL B h (by grind)) k (by grind)) (by grind) (by grind)

/-- [D3-14]: the switch respects a 1-cell between two 2-cells. -/
def SwitchMiddle (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E, ∀ _ : C.tgt₀ E = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.switch (C.whR h E (by grind)) k (by grind)) <|
      C.mapV (C.whiskerAssocL (C.src₁ h) E k (by grind) (by grind))
        (C.whiskerAssocR h E (C.tgt₁ k) (by grind) (by grind))
        (C.assocPair (C.whiskerAssocL_target ..) (C.whiskerAssocR_source ..)))
    (glue (by grind) (C.mapV (C.whiskerAssocR h E (C.src₁ k) (by grind) (by grind))
          (C.whiskerAssocL (C.tgt₁ h) E k (by grind) (by grind))
          (C.assocPair (C.whiskerAssocR_target ..) (C.whiskerAssocL_source ..))) <|
      C.switch h (C.whL E k (by grind)) (by grind)) (by grind) (by grind)

/-- [D3-15]: the pentagon of a 2-cell and three 1-cells on its right. -/
def WhiskerAssocRPentagon (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E F G : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E, ∀ _ : C.tgt₀ E = C.src₀ F,
  ∀ _ : C.tgt₀ F = C.src₀ G,
  Agree (glue (by grind) (C.whiskerAssocR (C.whR h E (by grind)) F G (by grind) (by grind)) <|
      C.whiskerAssocR h E (C.compH F G (by grind)) (by grind) (by grind))
    (glue (by grind) (C.mapRLeft (C.whiskerAssocR h E F (by grind) (by grind)) G (by grind)) <|
      glue (by grind) (C.whiskerAssocR h (C.compH E F (by grind)) G (by grind) (by grind)) <|
      C.mapRRight h (C.hassoc E F G (by grind) (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-15]: the pentagon of a 2-cell and three 1-cells on its left. -/
def WhiskerAssocLPentagon (C : Transformations K) : Prop :=
  ∀ (B D E : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ B = C.src₀ D, ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.whiskerAssocL (C.compH B D (by grind)) E k (by grind) (by grind)) <|
      C.whiskerAssocL B D (C.whL E k (by grind)) (by grind) (by grind))
    (glue (by grind) (C.mapLLeft (C.hassoc B D E (by grind) (by grind)) k (by grind)) <|
      glue (by grind) (C.whiskerAssocL B (C.compH D E (by grind)) k (by grind) (by grind)) <|
      C.mapLRight B (C.whiskerAssocL D E k (by grind) (by grind)) (by grind)) (by grind) (by grind)

/-- [D3-16]: the pentagon of a 2-cell with one 1-cell on its left and two on its right. -/
def WhiskerAssocMRight (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (h : C.C₂.carrier) (F G : C.C₁.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ h), ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ F,
  ∀ _ : C.tgt₀ F = C.src₀ G,
  Agree (glue (by grind) (C.whiskerAssocR (C.whL D h (by grind)) F G (by grind) (by grind)) <|
      C.whiskerAssocM D h (C.compH F G (by grind)) (by grind) (by grind))
    (glue (by grind) (C.mapRLeft (C.whiskerAssocM D h F (by grind) (by grind)) G (by grind)) <|
      glue (by grind) (C.whiskerAssocM D (C.whR h F (by grind)) G (by grind) (by grind)) <|
      C.mapLRight D (C.whiskerAssocR h F G (by grind) (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-16]: the pentagon of a 2-cell with two 1-cells on its left and one on its
right. -/
def WhiskerAssocMLeft (C : Transformations K) : Prop :=
  ∀ (B D : C.C₁.carrier) (h : C.C₂.carrier) (F : C.C₁.carrier),
  ∀ _ : C.tgt₀ B = C.src₀ D, ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ h),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.whiskerAssocL B D h (by grind) (by grind)) F (by grind)) <|
      glue (by grind) (C.whiskerAssocM B (C.whL D h (by grind)) F (by grind) (by grind)) <|
      C.mapLRight B (C.whiskerAssocM D h F (by grind) (by grind)) (by grind))
    (glue (by grind) (C.whiskerAssocM (C.compH B D (by grind)) h F (by grind) (by grind)) <|
      C.whiskerAssocL B D (C.whR h F (by grind)) (by grind) (by grind)) (by grind) (by grind)

/-- [D3-17]: the pentagon of the horizontal associator. -/
def HassocPentagon (C : Transformations K) : Prop :=
  ∀ (D E F G : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F, ∀ _ : C.tgt₀ F = C.src₀ G,
  Agree (glue (by grind) (C.hassoc (C.compH D E (by grind)) F G (by grind) (by grind)) <|
      C.hassoc D E (C.compH F G (by grind)) (by grind) (by grind))
    (glue (by grind) (C.mapHLeft (C.hassoc D E F (by grind) (by grind)) G (by grind)) <|
      glue (by grind) (C.hassoc D (C.compH E F (by grind)) G (by grind) (by grind)) <|
      C.mapHRight D (C.hassoc E F G (by grind) (by grind)) (by grind)) (by grind) (by grind)

/-- [D3-18]: the left pass at an identity 2-cell is given by the unit 2-data. -/
def D3_18 (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (glue (by grind) (C.passL (C.idCell₂ D)) <|
      C.bottomId (C.leftIdCell D))
    (glue (by grind)
        (C.mapVLeft (C.expandL (C.idCell₁ (C.src₀ D)) D (by grind)) (C.leftIdCell D) (by grind)) <|
      C.topId (C.leftIdCell D)) (by grind) (by grind)

/-- The variant of [D3-18]: the right pass at an identity 2-cell is given by the unit 2-data. -/
def D3_18_variant (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (glue (by grind) (C.passR (C.idCell₂ D)) <|
      C.bottomId (C.rightIdCell D))
    (glue (by grind)
        (C.mapVLeft (C.expandR D (C.idCell₁ (C.tgt₀ D)) (by grind)) (C.rightIdCell D) (by grind)) <|
      C.topId (C.rightIdCell D)) (by grind) (by grind)

/-- [D3-19]: the left pass at a vertical composite is made of two passes. -/
def D3_19 (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  Agree (glue (by grind) (C.mapVLeft
          (C.dewhiskerL (C.idCell₁ (C.src₀ (C.src₁ h))) h k (by grind) (by grind))
          (C.leftIdCell (C.tgt₁ k)) (by grind)) <|
      glue (by grind) (C.vassoc (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) h (by grind))
          (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) k (by grind)) (C.leftIdCell (C.tgt₁ k)) (by grind)
          (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) h (by grind)) (C.passL k) (by grind)) <|
      glue (by grind) ((C.vassoc (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) h (by grind))
            (C.leftIdCell (C.src₁ k)) k (by grind) (by grind)).symm) <|
      glue (by grind) (C.mapVLeft (C.passL h) k (by grind)) <|
      C.vassoc (C.leftIdCell (C.src₁ h)) h k (by grind) (by grind))
    (C.passL (C.compV h k (by grind))) (by grind) (by grind)

/-- The variant of [D3-19]: the right pass at a vertical composite is made of two passes. -/
def D3_19_variant (C : Transformations K) : Prop :=
  ∀ (h k : C.C₂.carrier), ∀ _ : C.tgt₁ h = C.src₁ k,
  Agree (glue (by grind) (C.mapVLeft
          (C.dewhiskerR h k (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind) (by grind))
          (C.rightIdCell (C.tgt₁ k)) (by grind)) <|
      glue (by grind) (C.vassoc (C.whR h (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind))
          (C.whR k (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind)) (C.rightIdCell (C.tgt₁ k)) (by grind)
          (by grind)) <|
      glue (by grind)
        (C.mapVRight (C.whR h (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind)) (C.passR k) (by grind)) <|
      glue (by grind) ((C.vassoc (C.whR h (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind))
            (C.rightIdCell (C.src₁ k)) k (by grind) (by grind)).symm) <|
      glue (by grind) (C.mapVLeft (C.passR h) k (by grind)) <|
      C.vassoc (C.rightIdCell (C.src₁ h)) h k (by grind) (by grind))
    (C.passR (C.compV h k (by grind))) (by grind) (by grind)

/-- [D3-20]: the switch with an upper left identity is made of the right pass and flips. -/
def D3_20 (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.mapV
          (C.whiskerAssocR h (C.idCell₁ (C.src₀ E)) E (by grind) (by grind)).symm
          (C.flip (C.tgt₁ h) E (by grind)).symm
          (C.assocInvPair (C.whiskerAssocR_target_inv ..) (C.flip_source_inv ..))) <|
      glue (by grind) ((C.dewhiskerR (C.whR h (C.idCell₁ (C.src₀ E)) (by grind))
            (C.rightIdCell (C.tgt₁ h)) E (by grind) (by grind)).symm) <|
      glue (by grind) (C.mapRLeft (C.passR h) E (by grind)) <|
      glue (by grind) (C.dewhiskerR (C.rightIdCell (C.src₁ h)) h E (by grind) (by grind)) <|
      C.mapVLeft (C.flip (C.src₁ h) E (by grind)) (C.whR h E (by grind)) (by grind))
    (C.switch h (C.leftIdCell E) (by grind)) (by grind) (by grind)

/-- The variant of [D3-20]: the switch with an upper right identity is made of the left pass and
flips. -/
def D3_20_variant (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ k),
  Agree (glue (by grind)
        (C.mapVLeft (C.flip D (C.src₁ k) (by grind)) (C.whL D k (by grind)) (by grind)) <|
      glue (by grind) ((C.dewhiskerL D (C.leftIdCell (C.src₁ k)) k (by grind) (by grind)).symm) <|
      glue (by grind) (C.mapLRight D (C.passL k).symm (by grind)) <|
      glue (by grind) (C.dewhiskerL D (C.whL (C.idCell₁ (C.tgt₀ D)) k (by grind))
          (C.leftIdCell (C.tgt₁ k)) (by grind) (by grind)) <|
      C.mapV (C.whiskerAssocL D (C.idCell₁ (C.tgt₀ D)) k (by grind) (by grind)).symm
        (C.flip D (C.tgt₁ k) (by grind)).symm
        (C.assocInvPair (C.whiskerAssocL_target_inv ..) (C.flip_source_inv ..)))
    (C.switch (C.rightIdCell D) k (by grind)) (by grind) (by grind)

/-- [D3-21]: the switch with an upper right identity on the right gives the pass of a whiskered
2-cell. -/
def D3_21 (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (E : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ E,
  Agree (glue (by grind) (C.switch h (C.rightIdCell E) (by grind)) <|
      C.mapVLeft (C.idExpandR (C.src₁ h) E (by grind)) (C.whR h E (by grind)) (by grind))
    (glue (by grind) (C.mapV (C.whiskerAssocR h E (C.idCell₁ (C.tgt₀ E)) (by grind) (by grind)).symm
          (C.idExpandR (C.tgt₁ h) E (by grind))
          (C.assocInvPair (C.whiskerAssocR_target_inv ..) (C.idExpandR_source ..))) <|
      C.passR (C.whR h E (by grind))) (by grind) (by grind)

/-- The variant of [D3-21]: the switch with an upper left identity on the left gives the pass of
a whiskered 2-cell. -/
def D3_21_variant (C : Transformations K) : Prop :=
  ∀ (D : C.C₁.carrier) (k : C.C₂.carrier),
  ∀ _ : C.tgt₀ D = C.src₀ (C.src₁ k),
  Agree (glue (by grind) (C.switch (C.leftIdCell D) k (by grind)) <|
      glue (by grind) (C.mapV (C.whiskerAssocL (C.idCell₁ (C.src₀ D)) D k (by grind) (by grind))
          (C.idExpandL D (C.tgt₁ k) (by grind))
          (C.assocPair (C.whiskerAssocL_target ..) (C.idExpandL_source ..))) <|
      C.passL (C.whL D k (by grind)))
    (C.mapVLeft (C.idExpandL D (C.src₁ k) (by grind)) (C.whL D k (by grind)) (by grind))
    (by grind) (by grind)

/-- [D3-22]: the left pass respects whiskers on the right. -/
def D3_22 (C : Transformations K) : Prop :=
  ∀ (h : C.C₂.carrier) (F : C.C₁.carrier),
  ∀ _ : C.tgt₀ (C.src₁ h) = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.passL h) F (by grind)) <|
      glue (by grind) (C.dewhiskerR (C.leftIdCell (C.src₁ h)) h F (by grind) (by grind)) <|
      C.mapVLeft (C.idExpandL (C.src₁ h) F (by grind)) (C.whR h F (by grind)) (by grind))
    (glue (by grind) (C.dewhiskerR (C.whL (C.idCell₁ (C.src₀ (C.src₁ h))) h (by grind))
          (C.leftIdCell (C.tgt₁ h)) F (by grind) (by grind)) <|
      glue (by grind) (C.mapV
          (C.whiskerAssocM (C.idCell₁ (C.src₀ (C.src₁ h))) h F (by grind) (by grind))
          (C.idExpandL (C.tgt₁ h) F (by grind))
          (C.assocPair (C.whiskerAssocM_target ..) (C.idExpandL_source ..))) <|
      C.passL (C.whR h F (by grind))) (by grind) (by grind)

/-- The variant of [D3-22]: the right pass respects whiskers on the left. -/
def D3_22_variant (C : Transformations K) : Prop :=
  ∀ (B : C.C₁.carrier) (h : C.C₂.carrier),
  ∀ _ : C.tgt₀ B = C.src₀ (C.src₁ h),
  Agree (glue (by grind) (C.mapLRight B (C.passR h) (by grind)) <|
      glue (by grind) (C.dewhiskerL B (C.rightIdCell (C.src₁ h)) h (by grind) (by grind)) <|
      C.mapVLeft (C.idExpandR B (C.src₁ h) (by grind)) (C.whL B h (by grind)) (by grind))
    (glue (by grind) (C.dewhiskerL B (C.whR h (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind))
          (C.rightIdCell (C.tgt₁ h)) (by grind) (by grind)) <|
      glue (by grind) (C.mapV
          (C.whiskerAssocM B h (C.idCell₁ (C.tgt₀ (C.src₁ h))) (by grind) (by grind)).symm
          (C.idExpandR B (C.tgt₁ h) (by grind))
          (C.assocInvPair (C.whiskerAssocM_target_inv ..) (C.idExpandR_source ..))) <|
      C.passR (C.whL B h (by grind))) (by grind) (by grind)

/-- [D3-23]: the left pass at an upper left identity is made of a flip, a swap and an expansion. -/
def D3_23 (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (glue (by grind) (C.mapVLeft (C.flip (C.idCell₁ (C.src₀ D)) D (by grind)).symm
          (C.leftIdCell D) (by grind)) <|
      glue (by grind) (C.mapVLeft (C.mapRLeft (C.swap (C.src₀ D)).symm D (by grind))
          (C.leftIdCell D) (by grind)) <|
      C.mapVLeft (C.idExpandL (C.idCell₁ (C.src₀ D)) D (by grind)) (C.leftIdCell D) (by grind))
    (C.passL (C.leftIdCell D)) (by grind) (by grind)

/-- The variant of [D3-23]: the right pass at an upper right identity is made of a flip, a swap
and an expansion. -/
def D3_23_variant (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (glue (by grind)
        (C.mapVLeft (C.flip D (C.idCell₁ (C.tgt₀ D)) (by grind)) (C.rightIdCell D) (by grind)) <|
      glue (by grind)
        (C.mapVLeft (C.mapLRight D (C.swap (C.tgt₀ D)) (by grind)) (C.rightIdCell D) (by grind)) <|
      C.mapVLeft (C.idExpandR D (C.idCell₁ (C.tgt₀ D)) (by grind)) (C.rightIdCell D) (by grind))
    (C.passR (C.rightIdCell D)) (by grind) (by grind)

/-- [D3-24]: the left and right passes at upper identities are related by the expansions. -/
def D3_24 (C : Transformations K) : Prop :=
  ∀ D : C.C₁.carrier,
  Agree (glue (by grind) (C.passL (C.rightIdCell D)) <|
      glue (by grind) (C.mapVLeft (C.idExpandL D (C.idCell₁ (C.tgt₀ D)) (by grind)).symm
          (C.rightIdCell D) (by grind)) <|
      C.passR (C.leftIdCell D))
    (C.mapVLeft (C.idExpandR (C.idCell₁ (C.src₀ D)) D (by grind)) (C.leftIdCell D) (by grind))
    (by grind) (by grind)

/-- [D3-25]: the left identity expansion respects the associators. -/
def D3_25 (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.idExpandL D E (by grind)) F (by grind)) <|
      glue (by grind) (C.idExpandL (C.compH D E (by grind)) F (by grind)) <|
      C.leftId.toFunctor.mapIso (C.hassoc D E F (by grind) (by grind)))
    (glue (by grind) (C.whiskerAssocR (C.leftIdCell D) E F (by grind) (by grind)) <|
      C.idExpandL D (C.compH E F (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-25]: the right identity expansion respects the associators. -/
def D3_25_variant (C : Transformations K) : Prop :=
  ∀ (B D E : C.C₁.carrier), ∀ _ : C.tgt₀ B = C.src₀ D,
  ∀ _ : C.tgt₀ D = C.src₀ E,
  Agree (glue (by grind) (C.whiskerAssocL B D (C.rightIdCell E) (by grind) (by grind)) <|
      glue (by grind) (C.mapLRight B (C.idExpandR D E (by grind)) (by grind)) <|
      C.idExpandR B (C.compH D E (by grind)) (by grind))
    (glue (by grind) (C.idExpandR (C.compH B D (by grind)) E (by grind)) <|
      C.rightId.toFunctor.mapIso (C.hassoc B D E (by grind) (by grind))) (by grind) (by grind)

/-- [D3-26]: the flip respects the associators with a 1-cell on the right. -/
def D3_26 (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.flip D E (by grind)) F (by grind)) <|
      glue (by grind) (C.whiskerAssocM D (C.leftIdCell E) F (by grind) (by grind)) <|
      C.mapLRight D (C.idExpandL E F (by grind)) (by grind))
    (glue (by grind) (C.whiskerAssocR (C.rightIdCell D) E F (by grind) (by grind)) <|
      C.flip D (C.compH E F (by grind)) (by grind)) (by grind) (by grind)

/-- The variant of [D3-26]: the flip respects the associators with a 1-cell on the left. -/
def D3_26_variant (C : Transformations K) : Prop :=
  ∀ (D E F : C.C₁.carrier), ∀ _ : C.tgt₀ D = C.src₀ E,
  ∀ _ : C.tgt₀ E = C.src₀ F,
  Agree (glue (by grind) (C.mapRLeft (C.idExpandR D E (by grind)) F (by grind)) <|
      glue (by grind) (C.flip (C.compH D E (by grind)) F (by grind)) <|
      C.whiskerAssocL D E (C.leftIdCell F) (by grind) (by grind))
    (glue (by grind) (C.whiskerAssocM D (C.rightIdCell E) F (by grind) (by grind)) <|
      C.mapLRight D (C.flip E F (by grind)) (by grind)) (by grind) (by grind)

end Diagram

/-- The axioms [D3-1] to [D3-6] of a dicategory object with their variants, on vertical units and
the vertical associator.

See more: bdh-conformal-nets-iv p.41
Convention: this is the part [D3-1] to [D3-6] of the twenty-six axioms, with variants; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure VerticalCoherence (C : Transformations K) : Prop where
  /-- [D3-1]. -/
  top_eq_bottom : Diagram.TopEqBottom C
  /-- [D3-2]. -/
  vassoc_top : Diagram.VassocTop C
  /-- The variant of [D3-2]. -/
  vassoc_bottom : Diagram.VassocBottom C
  /-- [D3-3]. -/
  vassoc_middle : Diagram.VassocMiddle C
  /-- [D3-4]. -/
  vassoc_pentagon : Diagram.VassocPentagon C
  /-- [D3-5]. -/
  dewhiskerR_top : Diagram.DewhiskerRTop C
  /-- The first variant of [D3-5]. -/
  dewhiskerR_bottom : Diagram.DewhiskerRBottom C
  /-- The second variant of [D3-5]. -/
  dewhiskerL_top : Diagram.DewhiskerLTop C
  /-- The third variant of [D3-5]. -/
  dewhiskerL_bottom : Diagram.DewhiskerLBottom C
  /-- [D3-6]. -/
  switch_id_right : Diagram.SwitchIdRight C
  /-- The variant of [D3-6]. -/
  switch_id_left : Diagram.SwitchIdLeft C

/-- The axioms [D3-7] and [D3-8] of a dicategory object with their variants, on dewhiskers and
switches of vertical composites.

See more: bdh-conformal-nets-iv p.41
See more: bdh-conformal-nets-iv p.42
Convention: this is the part [D3-7] and [D3-8] of the twenty-six axioms, with variants; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure CompositionCoherence (C : Transformations K) : Prop where
  /-- [D3-7]. -/
  dewhiskerR_vassoc : Diagram.DewhiskerRVassoc C
  /-- The variant of [D3-7]. -/
  dewhiskerL_vassoc : Diagram.DewhiskerLVassoc C
  /-- [D3-8]. -/
  switch_comp_left : Diagram.SwitchCompLeft C
  /-- The variant of [D3-8]. -/
  switch_comp_right : Diagram.SwitchCompRight C

/-- The axioms [D3-9] to [D3-13] of a dicategory object with their variants, on whisker
associators with expansions, dewhiskers and switches.

See more: bdh-conformal-nets-iv p.42
Convention: this is the part [D3-9] to [D3-13] of the twenty-six axioms, with variants; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure AssociatorCoherence (C : Transformations K) : Prop where
  /-- [D3-9]. -/
  expandR_assoc : Diagram.ExpandRAssoc C
  /-- The variant of [D3-9]. -/
  expandL_assoc : Diagram.ExpandLAssoc C
  /-- [D3-10]. -/
  expand_middle_assoc : Diagram.ExpandMiddleAssoc C
  /-- [D3-11]. -/
  dewhiskerR_assoc : Diagram.DewhiskerRAssoc C
  /-- The variant of [D3-11]. -/
  dewhiskerL_assoc : Diagram.DewhiskerLAssoc C
  /-- [D3-12]. -/
  dewhisker_middle_assoc : Diagram.DewhiskerMiddleAssoc C
  /-- [D3-13]. -/
  switch_whiskerR : Diagram.SwitchWhiskerR C
  /-- The variant of [D3-13]. -/
  switch_whiskerL : Diagram.SwitchWhiskerL C

/-- The axioms [D3-14] to [D3-17] of a dicategory object with their variants, on the switch with a
1-cell in the middle and the pentagons of the associators.

See more: bdh-conformal-nets-iv p.42
See more: bdh-conformal-nets-iv p.43
Convention: this is the part [D3-14] to [D3-17] of the twenty-six axioms, with variants; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure PentagonCoherence (C : Transformations K) : Prop where
  /-- [D3-14]. -/
  switch_middle : Diagram.SwitchMiddle C
  /-- [D3-15]. -/
  whiskerAssocR_pentagon : Diagram.WhiskerAssocRPentagon C
  /-- The variant of [D3-15]. -/
  whiskerAssocL_pentagon : Diagram.WhiskerAssocLPentagon C
  /-- [D3-16]. -/
  whiskerAssocM_right : Diagram.WhiskerAssocMRight C
  /-- The variant of [D3-16]. -/
  whiskerAssocM_left : Diagram.WhiskerAssocMLeft C
  /-- [D3-17]. -/
  hassoc_pentagon : Diagram.HassocPentagon C

/-- The axioms [D3-18] and [D3-19] of a dicategory object with their variants, on the identity passes
at identities and at composites.

See more: bdh-conformal-nets-iv p.43
Convention: this is the part [D3-18] and [D3-19] of the twenty-six axioms, with the variants that the source abbreviates in brackets; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure PassCoherence (C : Transformations K) : Prop where
  /-- [D3-18]. -/
  passL_id : Diagram.D3_18 C
  /-- The variant of [D3-18]. -/
  passR_id : Diagram.D3_18_variant C
  /-- [D3-19]. -/
  passL_comp : Diagram.D3_19 C
  /-- The variant of [D3-19]. -/
  passR_comp : Diagram.D3_19_variant C

/-- The axioms [D3-20] to [D3-22] of a dicategory object with their variants, on switches and whiskers
with upper identities.

See more: bdh-conformal-nets-iv p.43
Convention: this is the part [D3-20] to [D3-22] of the twenty-six axioms, with the variants that the source abbreviates in brackets; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure SwitchIdentityCoherence (C : Transformations K) : Prop where
  /-- [D3-20]. -/
  switch_leftId : Diagram.D3_20 C
  /-- The variant of [D3-20]. -/
  switch_rightId : Diagram.D3_20_variant C
  /-- [D3-21]. -/
  switch_passR : Diagram.D3_21 C
  /-- The variant of [D3-21]. -/
  switch_passL : Diagram.D3_21_variant C
  /-- [D3-22]. -/
  passL_whiskerR : Diagram.D3_22 C
  /-- The variant of [D3-22]. -/
  passR_whiskerL : Diagram.D3_22_variant C

/-- The axioms [D3-23] to [D3-26] of a dicategory object with their variants, on swaps, flips and
identity expansions.

See more: bdh-conformal-nets-iv p.43
See more: bdh-conformal-nets-iv p.44
Convention: this is the part [D3-23] to [D3-26] of the twenty-six axioms, with the variants that the source abbreviates in brackets; each diagram is read on components, isomorphisms being composed and compared along the equalities of their ends given by sources and targets. -/
structure IdentityExpansionCoherence (C : Transformations K) : Prop where
  /-- [D3-23]. -/
  passL_swap : Diagram.D3_23 C
  /-- The variant of [D3-23]. -/
  passR_swap : Diagram.D3_23_variant C
  /-- [D3-24]. -/
  passL_passR : Diagram.D3_24 C
  /-- [D3-25]. -/
  idExpandL_assoc : Diagram.D3_25 C
  /-- The variant of [D3-25]. -/
  idExpandR_assoc : Diagram.D3_25_variant C
  /-- [D3-26]. -/
  flip_assoc_left : Diagram.D3_26 C
  /-- The variant of [D3-26]. -/
  flip_assoc_right : Diagram.D3_26_variant C

/-- A family of 2-cells is invertible when a family in the other direction composes with it in both
orders to the 2-cell identities, by invertible 2-morphisms over identities satisfying the two
triangle equations. -/
def IsInvertibleFamily (C : Transformations K) (u : C.C₁ ⟶ C.C₂) : Prop :=
  ∃ (l : C.C₁ ⟶ C.C₂) (hs : l ≫ C.s₁ = u ≫ C.t₁) (ht : l ≫ C.t₁ = u ≫ C.s₁)
    (η : ∀ D, C.compV (u.toFunctor.obj D) (l.toFunctor.obj D) (Hom.congr_obj hs.symm D) ≅
      C.idCell₂ (C.src₁ (u.toFunctor.obj D)))
    (θ : ∀ D, C.compV (l.toFunctor.obj D) (u.toFunctor.obj D) (Hom.congr_obj ht D) ≅
      C.idCell₂ (C.tgt₁ (u.toFunctor.obj D)))
    (_ : IsTwoIso (lift u l hs.symm ≫ C.vcomp) (u ≫ C.s₁ ≫ C.id₂) η)
    (_ : IsTwoIso (lift l u ht ≫ C.vcomp) (u ≫ C.t₁ ≫ C.id₂) θ)
    (hη : ∀ D, IsEqToHom (C.s₁.toFunctor.map (η D).hom))
    (hθ : ∀ D, IsEqToHom (C.s₁.toFunctor.map (θ D).hom))
    (hη' : ∀ D, IsEqToHom (C.t₁.toFunctor.map (η D).hom))
    (hθ' : ∀ D, IsEqToHom (C.t₁.toFunctor.map (θ D).hom)),
    ∀ D : C.C₁.carrier,
      Agree (glue (by grind) (C.vassoc (u.toFunctor.obj D) (l.toFunctor.obj D) (u.toFunctor.obj D)
              (Hom.congr_obj hs.symm D) (Hom.congr_obj ht D)) <|
          glue (by grind) (C.mapVRight (u.toFunctor.obj D) (θ D) (w := hθ D)
              (Hom.congr_obj hs.symm D |>.trans (C.src₁_compV _ _ (Hom.congr_obj ht D)).symm)) <|
          C.bottomId (u.toFunctor.obj D))
        (glue (by grind) (C.mapVLeft (η D) (u.toFunctor.obj D) (w := hη' D)
              ((C.tgt₁_compV _ _ _).trans (Hom.congr_obj ht D))) <|
          C.topId (u.toFunctor.obj D)) (by grind) (by grind) ∧
      Agree (glue (by grind) (C.vassoc (l.toFunctor.obj D) (u.toFunctor.obj D) (l.toFunctor.obj D)
              (Hom.congr_obj ht D) (Hom.congr_obj hs.symm D)) <|
          glue (by grind) (C.mapVRight (l.toFunctor.obj D) (η D) (w := hη D)
              (Hom.congr_obj ht D |>.trans (C.src₁_compV _ _ (Hom.congr_obj hs.symm D)).symm)) <|
          C.bottomId (l.toFunctor.obj D))
        (glue (by grind) (C.mapVLeft (θ D) (l.toFunctor.obj D) (w := hθ' D)
              ((C.tgt₁_compV _ _ _).trans (Hom.congr_obj hs.symm D))) <|
          C.topId (l.toFunctor.obj D)) (by grind) (by grind)

end Dicategory

open Dicategory in
/-- A dicategory object in a 2-category of categories with structure: objects of 0-cells, 1-cells
and 2-cells, eight structure morphisms of which the upper left and right identities are
invertible, and eighteen invertible 2-morphisms, subject to the coherence axioms.

See more: bdh-conformal-nets-iv p.40
See more: bdh-conformal-nets-iv p.5
Convention: dicategory objects are taken in 2-categories of categories with structure, such as those of categories and of symmetric monoidal categories; diagrams are read on components. -/
structure Dicategory (K : ConcreteTwoCategory.{u, v}) extends Transformations K where
  /-- The upper left identity is invertible. -/
  leftId_invertible : IsInvertibleFamily toTransformations leftId
  /-- The upper right identity is invertible. -/
  rightId_invertible : IsInvertibleFamily toTransformations rightId
  /-- The axioms on vertical units and the vertical associator. -/
  vertical : VerticalCoherence toTransformations
  /-- The axioms on dewhiskers and switches of vertical composites. -/
  composition : CompositionCoherence toTransformations
  /-- The axioms on whisker associators. -/
  associator : AssociatorCoherence toTransformations
  /-- The axioms on pentagons. -/
  pentagon : PentagonCoherence toTransformations
  /-- The axioms on identity passes. -/
  pass : PassCoherence toTransformations
  /-- The axioms on switches with upper identities. -/
  switchIdentity : SwitchIdentityCoherence toTransformations
  /-- The axioms on swaps, flips and identity expansions. -/
  identityExpansion : IdentityExpansionCoherence toTransformations

end FieldTheoryResults
