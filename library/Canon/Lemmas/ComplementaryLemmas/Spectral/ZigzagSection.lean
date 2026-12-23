import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedNerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Localisations with a section

Let `r : A ⥤ B` be a functor with a section `s`, and let `s ∘ r` be joined to the identity by
natural maps that `r` inverts. Then `r` is the localisation at all maps that it inverts. Such
functors are stable under base change.

## Main results

* `ComplementaryLemmas.HasZigzagSection.isLocalization`: such functors are localisations.
* `ComplementaryLemmas.HasZigzagSection.of_isPullback`: base change.
-/

universe v u

open CategoryTheory Limits SSet InfinityCat
open scoped CategoricalPullback

namespace ComplementaryLemmas

/-- The functor `r` has a section `s`, and natural maps that `r` inverts join `s ∘ r` to the
identity. -/
def HasZigzagSection {A B : Type*} [Category* A] [Category* B] (r : A ⥤ B) : Prop :=
  ∃ (s : B ⥤ A) (K : A ⥤ A) (α : 𝟭 A ⟶ K) (β : r ⋙ s ⟶ K), Nonempty (s ⋙ r ≅ 𝟭 B) ∧
    ∀ X, IsIso (r.map (α.app X)) ∧ IsIso (r.map (β.app X))

namespace HasZigzagSection

open CobordismGeneral.Localisation in
/-- A functor with a section up to maps that it inverts is a localisation. -/
theorem isLocalization {A B : Type u} [Category.{v} A] [Category.{v} B] {r : A ⥤ B}
    (h : HasZigzagSection r) :
    IsLocalization (nerveMap r) {e | IsIso (r.map (e : ComposableArrows A 1).hom)} := by
  obtain ⟨s, K, α, β, ⟨ε⟩, h⟩ := h
  refine isLocalization_nerveMap_of_natEquiv r s ε fun L _ i hi => ?_
  have h₁ := natEquiv_nerveMap_comp_of_app hi α fun X => (h X).1
  have h₂ := natEquiv_nerveMap_comp_of_app hi β fun X => (h X).2
  exact natEquiv_trans h₁ (natEquiv_symm h₂)

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {r : A ⥤ B}

/-- The isomorphism of `r ∘ s` with the identity can be chosen to agree with the natural maps. -/
private theorem exists_counit {s : B ⥤ A} {K : A ⥤ A} (ε : s ⋙ r ≅ 𝟭 B) (α : 𝟭 A ⟶ K)
    (β : r ⋙ s ⟶ K) (h : ∀ X, IsIso (r.map (α.app X)) ∧ IsIso (r.map (β.app X))) :
    ∃ ε' : s ⋙ r ≅ 𝟭 B, ∀ X, ε'.hom.app (r.obj X) ≫ r.map (α.app X) = r.map (β.app X) := by
  have : IsIso (Functor.whiskerRight α r) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => (h X).1
  have : IsIso (Functor.whiskerRight β r) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => (h X).2
  let w : r ⋙ s ⋙ r ≅ r :=
    asIso (Functor.whiskerRight β r) ≪≫ (asIso (Functor.whiskerRight α r)).symm
  have hw X : w.hom.app X ≫ r.map (α.app X) = r.map (β.app X) :=
    congrArg (fun t => NatTrans.app t X)
      (show w.hom ≫ Functor.whiskerRight α r = Functor.whiskerRight β r by simp [w])
  have hw' X : w.hom.app (s.obj (r.obj X)) = r.map (s.map (w.hom.app X)) := by
    have := (h X).2
    refine (cancel_mono (r.map (β.app X))).1 ((w.hom.naturality (β.app X)).symm.trans ?_)
    change r.map (s.map (r.map (β.app X))) ≫ _ = _
    rw [← hw, s.map_comp, r.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (w.hom.naturality (α.app X))
  have hε Y : r.map (s.map (ε.hom.app Y)) = ε.hom.app (r.obj (s.obj Y)) :=
    (cancel_mono (ε.hom.app Y)).1 (ε.hom.naturality (ε.hom.app Y))
  refine ⟨(Functor.isoWhiskerRight ε (s ⋙ r)).symm ≪≫ Functor.isoWhiskerLeft s w ≪≫ ε,
    fun X => ?_⟩
  rw [← hw]
  refine congrArg (· ≫ _) ((Iso.inv_comp_eq ((Functor.isoWhiskerRight ε (s ⋙ r)).app _)).2 ?_)
  change w.hom.app (s.obj (r.obj X)) ≫ ε.hom.app (r.obj X) =
    r.map (s.map (ε.hom.app (r.obj X))) ≫ w.hom.app X
  rw [hw', hε]
  exact ε.hom.naturality (w.hom.app X)

/-- The projection from a pullback along `r`. -/
private theorem pullback (h : HasZigzagSection r) (U : C ⥤ B) :
    HasZigzagSection (CategoricalPullback.π₂ r U) := by
  obtain ⟨s, K, α, β, ⟨ε₀⟩, h⟩ := h
  obtain ⟨ε, hε⟩ := exists_counit ε₀ α β h
  have hα X : IsIso (r.map (α.app X)) := (h X).1
  let S : C ⥤ r ⊡ U :=
    { obj := fun c => ⟨s.obj (U.obj c), c, ε.app (U.obj c)⟩
      map := fun g => ⟨s.map (U.map g), g, ε.hom.naturality (U.map g)⟩ }
  let K' : r ⊡ U ⥤ r ⊡ U :=
    { obj := fun x => ⟨K.obj x.fst, x.snd, (asIso (r.map (α.app x.fst))).symm ≪≫ x.iso⟩
      map := fun {x y} f => ⟨K.map f.fst, f.snd, by
        have e := congrArg r.map (α.naturality f.fst)
        rw [r.map_comp, r.map_comp] at e
        refine (cancel_epi (r.map (α.app x.fst))).1 ?_
        rw [← reassoc_of% e]
        simp⟩ }
  let α' : 𝟭 (r ⊡ U) ⟶ K' :=
    { app := fun x => ⟨α.app x.fst, 𝟙 x.snd, by simp [K']⟩
      naturality := fun x y f => CategoricalPullback.hom_ext (α.naturality f.fst)
        ((Category.comp_id f.snd).trans (Category.id_comp f.snd).symm) }
  let β' : CategoricalPullback.π₂ r U ⋙ S ⟶ K' :=
    { app := fun x => ⟨s.map x.iso.inv ≫ β.app x.fst, 𝟙 x.snd, by
        change r.map (s.map x.iso.inv ≫ β.app x.fst) ≫ inv (r.map (α.app x.fst)) ≫ x.iso.hom =
          ε.hom.app (U.obj x.snd) ≫ U.map (𝟙 x.snd)
        rw [r.map_comp, ← hε]
        simpa using ε.hom.naturality x.iso.inv =≫ x.iso.hom⟩
      naturality := fun x y f => CategoricalPullback.hom_ext (by
        change s.map (U.map f.snd) ≫ s.map y.iso.inv ≫ β.app y.fst =
          (s.map x.iso.inv ≫ β.app x.fst) ≫ K.map f.fst
        have e := β.naturality f.fst
        rw [Category.assoc, ← e, ← s.map_comp_assoc, f.w', s.map_comp, Category.assoc]
        rfl) ((Category.comp_id f.snd).trans (Category.id_comp f.snd).symm) }
  exact ⟨S, K', α', β', ⟨Iso.refl _⟩, fun x =>
    ⟨inferInstanceAs (IsIso (𝟙 x.snd)), inferInstanceAs (IsIso (𝟙 x.snd))⟩⟩

/-- A functor with a section, after an equivalence. -/
private theorem comp (h : HasZigzagSection r) (E : C ⥤ A) [E.IsEquivalence] :
    HasZigzagSection (E ⋙ r) := by
  obtain ⟨s, K, α, β, ⟨ε⟩, h⟩ := h
  let e := E.asEquivalence
  have hr {X Y : A} (f : X ⟶ Y) (hf : IsIso (r.map f)) :
      IsIso (r.map (E.map (e.inverse.map f))) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight e.counitIso r) f).2 hf
  refine ⟨s ⋙ e.inverse, E ⋙ K ⋙ e.inverse, e.unit ≫ Functor.whiskerLeft E
    (Functor.whiskerRight α e.inverse), Functor.whiskerLeft E (Functor.whiskerRight β e.inverse),
    ⟨Functor.isoWhiskerLeft s (Functor.isoWhiskerRight e.counitIso r) ≪≫ ε⟩,
    fun X => ⟨?_, hr _ (h _).2⟩⟩
  have := hr _ (h (E.obj X)).1
  have h' : IsIso (r.map (E.map (e.unit.app X))) := inferInstance
  exact (congrArg IsIso ((E ⋙ r).map_comp _ _)).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ h' this)

/-- Let `R` lie over `r`, in a square of functors that commutes up to isomorphism and is a pullback
of categories. Then `R` is such a functor if `r` is one. -/
theorem of_isPullback {D : Type*} [Category* D] {R : D ⥤ C} {U : D ⥤ A} {U' : C ⥤ B}
    (ζ : U ⋙ r ≅ R ⋙ U') (h : HasZigzagSection r)
    (hf : ∀ {X Y : D} (f : U.obj X ⟶ U.obj Y) (g : R.obj X ⟶ R.obj Y),
      r.map f ≫ ζ.hom.app Y = ζ.hom.app X ≫ U'.map g → ∃! k : X ⟶ Y, U.map k = f ∧ R.map k = g)
    (hs : ∀ (X : A) (Y : C) (i : r.obj X ≅ U'.obj Y), ∃ (Z : D) (a : U.obj Z ≅ X)
      (b : R.obj Z ≅ Y), r.map a.hom ≫ i.hom = ζ.hom.app Z ≫ U'.map b.hom) :
    HasZigzagSection R := by
  let E : D ⥤ r ⊡ U' :=
    { obj := fun X => ⟨U.obj X, R.obj X, ζ.app X⟩
      map := fun f => ⟨U.map f, R.map f, ζ.hom.naturality f⟩ }
  have : E.Faithful := ⟨fun {X Y f g} e => (hf (U.map f) (R.map f) (ζ.hom.naturality f)).unique
    ⟨rfl, rfl⟩ ⟨(congrArg CategoricalPullback.Hom.fst e).symm,
      (congrArg CategoricalPullback.Hom.snd e).symm⟩⟩
  have : E.Full := ⟨fun f => (hf f.fst f.snd f.w).exists.imp fun k hk =>
    CategoricalPullback.hom_ext hk.1 hk.2⟩
  have : E.EssSurj := ⟨fun x => by
    obtain ⟨Z, a, b, e⟩ := hs x.fst x.snd x.iso
    exact ⟨Z, ⟨CategoricalPullback.mkIso a b e⟩⟩⟩
  have : E.IsEquivalence := {}
  exact (h.pullback U').comp E

end HasZigzagSection

end ComplementaryLemmas
