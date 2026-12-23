/-
When the comparison functor of a square of categories into the categorical pullback is
essentially surjective, full, faithful, an equivalence.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# The comparison functor into a categorical pullback

Let `t : A ⥤ B` and `s : C ⥤ B` be functors.  A square over them with corner `W` consists of
functors `r : W ⥤ A` and `r' : W ⥤ C` and an isomorphism `θ` from `r ⋙ t` to `r' ⋙ s`; Mathlib
turns it into a comparison functor from `W` to the categorical pullback of `t` and `s`, which
sends `w` to the triple of `r w`, `r' w` and `θ` at `w`.  This file says in terms of `r`, `r'`
and `θ` when the comparison functor is essentially surjective, full, faithful, and an
equivalence, and that the answer does not change when the corner is replaced by an equivalent
category.  For discrete categories the answers are statements on the underlying maps of sets:
the comparison functor is an equivalence exactly when `W` is the fibre product of sets.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {W : Type u₄} [Category.{v₁} A]
  [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} W] {t : A ⥤ B} {s : C ⥤ B}
  (S : CatCommSqOver t s W)

/-- The comparison functor is essentially surjective when every pair of objects of `A` and `C`
with an isomorphism between their images in `B` comes, up to compatible isomorphisms, from an
object of `W`. -/
theorem essSurj_comparison_iff :
    ((toFunctorToCategoricalPullback t s W).obj S).EssSurj ↔
      ∀ (a : A) (c : C) (φ : t.obj a ≅ s.obj c),
        ∃ (w : W) (α : S.fst.obj w ≅ a) (γ : S.snd.obj w ≅ c),
          t.map α.hom ≫ φ.hom = S.iso.hom.app w ≫ s.map γ.hom := by
  constructor
  · intro h a c φ
    obtain ⟨w, ⟨e⟩⟩ := h.mem_essImage ⟨a, c, φ⟩
    exact ⟨w, (π₁ t s).mapIso e, (π₂ t s).mapIso e, e.hom.w⟩
  · intro h
    refine ⟨fun y => ?_⟩
    obtain ⟨w, α, γ, hw⟩ := h y.fst y.snd y.iso
    exact ⟨w, ⟨CategoricalPullback.mkIso α γ hw⟩⟩

/-- The comparison functor is faithful when a morphism of `W` is determined by its two
images. -/
theorem faithful_comparison_iff :
    ((toFunctorToCategoricalPullback t s W).obj S).Faithful ↔
      ∀ (w w' : W) (f g : w ⟶ w'), S.fst.map f = S.fst.map g → S.snd.map f = S.snd.map g →
        f = g := by
  constructor
  · intro h w w' f g h₁ h₂
    exact h.map_injective (CategoricalPullback.hom_ext h₁ h₂)
  · intro h
    refine ⟨fun {w w'} f g hfg => h w w' f g ?_ ?_⟩
    · exact congrArg CategoricalPullback.Hom.fst hfg
    · exact congrArg CategoricalPullback.Hom.snd hfg

/-- The comparison functor is full when every compatible pair of morphisms between the images
of two objects of `W` comes from a morphism of `W`. -/
theorem full_comparison_iff :
    ((toFunctorToCategoricalPullback t s W).obj S).Full ↔
      ∀ (w w' : W) (f : S.fst.obj w ⟶ S.fst.obj w') (g : S.snd.obj w ⟶ S.snd.obj w'),
        t.map f ≫ S.iso.hom.app w' = S.iso.hom.app w ≫ s.map g →
          ∃ h : w ⟶ w', S.fst.map h = f ∧ S.snd.map h = g := by
  constructor
  · intro h w w' f g hfg
    obtain ⟨k, hk⟩ := h.map_surjective (X := w) (Y := w') ⟨f, g, hfg⟩
    exact ⟨k, congrArg CategoricalPullback.Hom.fst hk, congrArg CategoricalPullback.Hom.snd hk⟩
  · intro h
    refine ⟨fun {w w'} f => ?_⟩
    obtain ⟨k, hk₁, hk₂⟩ := h w w' f.fst f.snd f.w
    exact ⟨k, CategoricalPullback.hom_ext hk₁ hk₂⟩

/-- The comparison functor is an equivalence exactly when the square has the two properties of
a fibre product: every compatible triple comes from an object of `W`, and every compatible pair
of morphisms comes from exactly one morphism of `W`. -/
theorem isEquivalence_comparison_iff :
    ((toFunctorToCategoricalPullback t s W).obj S).IsEquivalence ↔
      (∀ (a : A) (c : C) (φ : t.obj a ≅ s.obj c),
        ∃ (w : W) (α : S.fst.obj w ≅ a) (γ : S.snd.obj w ≅ c),
          t.map α.hom ≫ φ.hom = S.iso.hom.app w ≫ s.map γ.hom) ∧
      ∀ (w w' : W) (f : S.fst.obj w ⟶ S.fst.obj w') (g : S.snd.obj w ⟶ S.snd.obj w'),
        t.map f ≫ S.iso.hom.app w' = S.iso.hom.app w ≫ s.map g →
          ∃! h : w ⟶ w', S.fst.map h = f ∧ S.snd.map h = g := by
  constructor
  · intro h
    refine ⟨(essSurj_comparison_iff S).1 h.essSurj, fun w w' f g hfg => ?_⟩
    obtain ⟨k, hk⟩ := (full_comparison_iff S).1 h.full w w' f g hfg
    exact ⟨k, hk, fun k' hk' =>
      (faithful_comparison_iff S).1 h.faithful w w' k' k (hk'.1.trans hk.1.symm)
        (hk'.2.trans hk.2.symm)⟩
  · rintro ⟨h₁, h₂⟩
    have hfull := (full_comparison_iff S).2 fun w w' f g hfg => (h₂ w w' f g hfg).exists
    have hfaithful := (faithful_comparison_iff S).2 fun w w' f g hf hg =>
      (h₂ w w' (S.fst.map g) (S.snd.map g) (S.iso.hom.naturality g)).unique ⟨hf, hg⟩ ⟨rfl, rfl⟩
    have hess := (essSurj_comparison_iff S).2 h₁
    exact { faithful := hfaithful, full := hfull, essSurj := hess }

/-- Let `E` be an equivalence from `W'` to `W`.  A square with corner `W'` whose two functors
are isomorphic to those of a square with corner `W` precomposed with `E`, compatibly with the
isomorphisms of the two squares, has a comparison functor which is an equivalence exactly when
that of the square with corner `W` is. -/
theorem isEquivalence_comparison_iff_of_equivalence {W' : Type u₅} [Category.{v₅} W']
    (E : W' ⥤ W) [E.IsEquivalence] (S : CatCommSqOver t s W) (S' : CatCommSqOver t s W')
    (e₁ : S'.fst ≅ E ⋙ S.fst) (e₂ : S'.snd ≅ E ⋙ S.snd)
    (w : ∀ x, t.map (e₁.hom.app x) ≫ S.iso.hom.app (E.obj x) =
      S'.iso.hom.app x ≫ s.map (e₂.hom.app x)) :
    ((toFunctorToCategoricalPullback t s W').obj S').IsEquivalence ↔
      ((toFunctorToCategoricalPullback t s W).obj S).IsEquivalence := by
  have e : (toFunctorToCategoricalPullback t s W').obj S' ≅
      E ⋙ (toFunctorToCategoricalPullback t s W).obj S :=
    NatIso.ofComponents (fun x => CategoricalPullback.mkIso (e₁.app x) (e₂.app x) (w x))
      (fun f => CategoricalPullback.hom_ext (e₁.hom.naturality f) (e₂.hom.naturality f))
  rw [Functor.isEquivalence_iff_of_iso e]
  exact ⟨fun _ => Functor.isEquivalence_of_comp_left E _, fun _ => inferInstance⟩

section Discrete

variable {α : Type u₁} {β : Type u₂} {γ : Type u₃} {ω : Type u₄} {T : Discrete α ⥤ Discrete β}
  {U : Discrete γ ⥤ Discrete β} (S : CatCommSqOver T U (Discrete ω))

/-- For discrete categories, the comparison functor is essentially surjective when every pair of
elements with the same image comes from an element of `ω`. -/
theorem essSurj_comparison_discrete_iff :
    ((toFunctorToCategoricalPullback T U (Discrete ω)).obj S).EssSurj ↔
      ∀ (a : α) (c : γ), (T.obj ⟨a⟩).as = (U.obj ⟨c⟩).as →
        ∃ w : ω, (S.fst.obj ⟨w⟩).as = a ∧ (S.snd.obj ⟨w⟩).as = c := by
  rw [essSurj_comparison_iff]
  constructor
  · intro h a c hac
    obtain ⟨w, α', γ', -⟩ := h ⟨a⟩ ⟨c⟩ (eqToIso (Discrete.ext hac))
    exact ⟨w.as, Discrete.eq_of_hom α'.hom, Discrete.eq_of_hom γ'.hom⟩
  · intro h a c φ
    obtain ⟨w, hw₁, hw₂⟩ := h a.as c.as (Discrete.eq_of_hom φ.hom)
    exact ⟨⟨w⟩, eqToIso (Discrete.ext hw₁), eqToIso (Discrete.ext hw₂), Subsingleton.elim _ _⟩

/-- For discrete categories, the comparison functor is full when an element of `ω` is determined
by its two images. -/
theorem full_comparison_discrete_iff :
    ((toFunctorToCategoricalPullback T U (Discrete ω)).obj S).Full ↔
      ∀ w w' : ω, (S.fst.obj ⟨w⟩).as = (S.fst.obj ⟨w'⟩).as →
        (S.snd.obj ⟨w⟩).as = (S.snd.obj ⟨w'⟩).as → w = w' := by
  rw [full_comparison_iff]
  constructor
  · intro h w w' h₁ h₂
    obtain ⟨k, -⟩ := h ⟨w⟩ ⟨w'⟩ (eqToHom (Discrete.ext h₁)) (eqToHom (Discrete.ext h₂))
      (Subsingleton.elim _ _)
    exact Discrete.eq_of_hom k
  · intro h w w' f g _
    have hw : w = w' := Discrete.ext (h w.as w'.as (Discrete.eq_of_hom f) (Discrete.eq_of_hom g))
    exact ⟨eqToHom hw, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- For discrete categories, the comparison functor is always faithful. -/
theorem faithful_comparison_discrete :
    ((toFunctorToCategoricalPullback T U (Discrete ω)).obj S).Faithful :=
  (faithful_comparison_iff S).2 fun _ _ _ _ _ _ => Subsingleton.elim _ _

/-- For discrete categories, the comparison functor is an equivalence exactly when `ω` is the
fibre product of sets: every pair of elements with the same image comes from exactly one element
of `ω`. -/
theorem isEquivalence_comparison_discrete_iff :
    ((toFunctorToCategoricalPullback T U (Discrete ω)).obj S).IsEquivalence ↔
      ∀ (a : α) (c : γ), (T.obj ⟨a⟩).as = (U.obj ⟨c⟩).as →
        ∃! w : ω, (S.fst.obj ⟨w⟩).as = a ∧ (S.snd.obj ⟨w⟩).as = c := by
  constructor
  · intro h a c hac
    obtain ⟨w, hw⟩ := (essSurj_comparison_discrete_iff S).1 h.essSurj a c hac
    exact ⟨w, hw, fun w' hw' => (full_comparison_discrete_iff S).1 h.full w' w
      (hw'.1.trans hw.1.symm) (hw'.2.trans hw.2.symm)⟩
  · intro h
    have hess := (essSurj_comparison_discrete_iff S).2 fun a c hac => (h a c hac).exists
    have hfull := (full_comparison_discrete_iff S).2 fun w w' h₁ h₂ =>
      (h (S.fst.obj ⟨w'⟩).as (S.snd.obj ⟨w'⟩).as
        (Discrete.eq_of_hom (S.iso.hom.app ⟨w'⟩))).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
    exact { faithful := faithful_comparison_discrete S, full := hfull, essSurj := hess }

end Discrete

end CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
