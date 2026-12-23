/-
Models of a linear sketch in linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Presented.Sketch
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Models of a linear sketch

A *model* of a linear sketch in a linear category `E` is a functor that satisfies its
conditions.  Equivalently, the maps from its values to any object of `E` form a presheaf that
satisfies the sketch.  Right exact linear functors carry models to models.

* `ComparisonTheorems.TCPresentation.LinSketch.IsModel`: models.
* `ComparisonTheorems.TCPresentation.homPresheaf`: the presheaves of maps out of a functor.
* `ComparisonTheorems.TCPresentation.LinSketch.isModel_iff`: a functor is a model if and only if its
  presheaves of maps satisfy the sketch.
* `ComparisonTheorems.TCPresentation.LinSketch.IsModel.comp`: right exact functors preserve models.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type u} [CommRing k] {P : Type u} [SmallCategory P]
  {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E]

variable (k) in
/-- The presheaves of maps out of the values of a functor, as a functor of the target. -/
def homPresheaf (T : P ⥤ E) : E ⥤ ModPresheaf k P :=
  linearYoneda k E ⋙ (Functor.whiskeringLeft _ _ _).obj T.op

namespace LinSketch

variable (S : LinSketch k P)

/-- A functor to a linear category is a model of a linear sketch if it satisfies its
conditions. -/
structure IsModel (T : P ⥤ E) : Prop where
  /-- Sums are sums. -/
  add {p q : P} {f g h : p ⟶ q} (w : S.add f g h) : T.map h = T.map f + T.map g
  /-- Multiples are multiples. -/
  smul {p q : P} {r : k} {f g : p ⟶ q} (w : S.smul r f g) : T.map g = r • T.map f
  /-- Cokernel projections are cokernel projections. -/
  coker {p q r : P} {f : p ⟶ q} {g : q ⟶ r} (w : S.coker f g) {e : E} (x : T.obj q ⟶ e) :
    T.map f ≫ x = 0 → ∃! y, T.map g ≫ y = x
  /-- Inverted morphisms are invertible. -/
  inv {p q : P} {f : p ⟶ q} (w : S.inv f) : IsIso (T.map f)

variable {S}

/-- A functor is a model of a linear sketch if and only if its presheaves of maps satisfy the
sketch. -/
theorem isModel_iff (T : P ⥤ E) : S.IsModel T ↔ ∀ e, S.Sat ((homPresheaf k T).obj e) := by
  constructor
  · intro h e
    exact
      { add := fun w x => (congrArg (· ≫ x) (h.add w)).trans (Preadditive.add_comp _ _ _ _ _ _)
        smul := fun w x => (congrArg (· ≫ x) (h.smul w)).trans (Linear.smul_comp _ _ _ _ _ _)
        coker := fun w x => h.coker w x
        inv := fun {p q f} w => by
          have := h.inv w
          exact ⟨fun (x y : T.obj q ⟶ e) (hxy : T.map f ≫ x = T.map f ≫ y) => (cancel_epi _).1 hxy,
            fun (x : T.obj p ⟶ e) => ⟨CategoryTheory.inv (T.map f) ≫ x,
              IsIso.hom_inv_id_assoc (T.map f) x⟩⟩ }
  · intro h
    exact
      { add := fun {_ q f g h'} w => by
          have e : T.map h' ≫ 𝟙 _ = T.map f ≫ 𝟙 _ + T.map g ≫ 𝟙 _ :=
            (h (T.obj q)).add w (𝟙 (T.obj q))
          simpa only [Category.comp_id] using e
        smul := fun {_ q r f g} w => by
          have e : T.map g ≫ 𝟙 _ = r • T.map f ≫ 𝟙 _ := (h (T.obj q)).smul w (𝟙 (T.obj q))
          simpa only [Category.comp_id] using e
        coker := fun w e x => (h e).coker w x
        inv := fun {p q f} w => by
          obtain ⟨y, hy⟩ : ∃ y : T.obj q ⟶ T.obj p, T.map f ≫ y = 𝟙 _ :=
            ((h (T.obj p)).inv w).2 (𝟙 (T.obj p))
          refine ⟨y, hy, ((h (T.obj q)).inv w).1 ?_⟩
          change T.map f ≫ y ≫ T.map f = T.map f ≫ 𝟙 _
          rw [reassoc_of% hy, Category.comp_id] }

/-- The cokernel projections of a model. -/
def IsModel.isColimit {T : P ⥤ E} (h : S.IsModel T) {p q r : P} {f : p ⟶ q} {g : q ⟶ r}
    (w : S.coker f g) :
    IsColimit (CokernelCofork.ofπ (f := T.map f) (T.map g) (by
      rw [← T.map_comp, h.smul (S.smul_zero_of_coker w), zero_smul])) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun x hx => (h.coker w x hx).choose)
    (fun x hx => (h.coker w x hx).choose_spec.1)
    (fun x hx m hm => (h.coker w x hx).choose_spec.2 m hm)

/-- Right exact linear functors carry models to models. -/
theorem IsModel.comp {T : P ⥤ E} (h : S.IsModel T) {E' : Type v} [Category.{u} E']
    [Preadditive E'] [Linear k E'] (G : E ⥤ E') [G.Additive] [G.Linear k]
    [PreservesFiniteColimits G] : S.IsModel (T ⋙ G) where
  add w := (congrArg G.map (h.add w)).trans G.map_add
  smul w := (congrArg G.map (h.smul w)).trans (G.map_smul _ _)
  coker {_ _ _ f g} w e x hx := by
    have hc := CokernelCofork.mapIsColimit _ (h.isColimit w) G
    obtain ⟨y, hy⟩ := CokernelCofork.IsColimit.desc' hc x hx
    exact ⟨y, hy, fun z hz => Cofork.IsColimit.hom_ext hc (hz.trans hy.symm)⟩
  inv {_ _ f} w := by
    have := h.inv w
    exact inferInstanceAs (IsIso (G.map (T.map f)))

/-- Functors isomorphic to models are models. -/
theorem IsModel.of_iso {T T' : P ⥤ E} (h : S.IsModel T) (e : T ≅ T') : S.IsModel T' where
  add {p q f g _} w := by
    rw [← NatIso.naturality_1 e, ← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g, h.add w]
    simp
  smul {p q r f _} w := by
    rw [← NatIso.naturality_1 e, ← NatIso.naturality_1 e f, h.smul w]
    simp
  coker {p q r f g} w c x hx := by
    obtain ⟨y, hy, hu⟩ := h.coker w (e.hom.app q ≫ x) (by
      rw [e.hom.naturality_assoc, hx, comp_zero])
    refine ⟨e.inv.app r ≫ y, ?_, fun z hz => ?_⟩
    · dsimp only at hy ⊢
      rw [e.inv.naturality_assoc, hy, Iso.inv_hom_id_app_assoc]
    · rw [← hu (e.hom.app r ≫ z) (by dsimp only; rw [e.hom.naturality_assoc, hz]),
        Iso.inv_hom_id_app_assoc]
  inv {_ _ f} w := by
    have := h.inv w
    rw [← NatIso.naturality_1 e f]
    infer_instance

end LinSketch

end ComparisonTheorems.TCPresentation

end
