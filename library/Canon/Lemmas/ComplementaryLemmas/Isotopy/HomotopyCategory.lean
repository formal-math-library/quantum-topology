import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Yoneda

/-!
# Maps in a localised category

Two ways to compute the maps to an object `Z` in the category `W.Localization` in which the
morphisms of `W` are inverted: they are the maps of the given category if `Z` sees the morphisms of
`W` as isomorphisms, and an endofunctor that respects `W` may replace `Z` and the source.
-/

open CategoryTheory Opposite

universe v u

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

/-- If `Z` sees the morphisms of `W` as isomorphisms, then the maps to `Z` in the localised category
have an underlying map. -/
theorem exists_retraction {Z : C} (hZ : W.isLocal Z) :
    ∃ r : ∀ E : C, (W.Q.obj E ⟶ W.Q.obj Z) → (E ⟶ Z), (∀ E (a : E ⟶ Z), r E (W.Q.map a) = a) ∧
      ∀ {E E' : C} (f : E ⟶ E') (g : W.Q.obj E' ⟶ W.Q.obj Z), r E (W.Q.map f ≫ g) = f ≫ r E' g := by
  have hF : W.IsInvertedBy (yoneda.obj Z).rightOp := fun A B f hf => by
    have : IsIso ((yoneda.obj Z).map f.op) := (isIso_iff_bijective _).2 (hZ f hf)
    exact inferInstanceAs (IsIso ((yoneda.obj Z).map f.op).op)
  let G := Localization.Construction.lift (yoneda.obj Z).rightOp hF
  have hG {E E' : C} (f : E ⟶ E') : G.map (W.Q.map f) = (yoneda.obj Z).rightOp.map f :=
    (Functor.congr_hom (Localization.Construction.fac _ hF) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨fun E g => (G.map g).unop (𝟙 Z), fun E a => ?_, fun {E E'} f g => ?_⟩
  · change (G.map (W.Q.map a)).unop (𝟙 Z) = a
    rw [hG]
    exact Category.comp_id a
  · change (G.map (W.Q.map f ≫ g)).unop (𝟙 Z) = f ≫ (G.map g).unop (𝟙 Z)
    rw [G.map_comp, hG]
    rfl

/-- If `Z` sees the morphisms of `W` as isomorphisms, then a morphism that is bijective on the maps
to `Z` in the localised category is bijective on the maps to `Z`. -/
theorem bijective_comp_of_localization {Z : C} (hZ : W.isLocal Z) {E E' : C} {f : E ⟶ E'}
    (hf : Function.Bijective fun g : W.Q.obj E' ⟶ W.Q.obj Z => W.Q.map f ≫ g) :
    Function.Bijective fun g : E' ⟶ Z => f ≫ g := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction hZ
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · have : W.Q.map a = W.Q.map b := hf.1 (by
      change W.Q.map f ≫ W.Q.map a = W.Q.map f ≫ W.Q.map b
      rw [← W.Q.map_comp, ← W.Q.map_comp]
      exact congrArg W.Q.map h)
    rw [← hr _ a, ← hr _ b, this]
  · obtain ⟨g, hg⟩ := hf.2 (W.Q.map a)
    exact ⟨r _ g, (hr' f g).symm.trans ((congrArg (r E) hg).trans (hr _ a))⟩

/-- Let `T` be an endofunctor with a natural map `η` from the identity. A morphism that `T` makes an
isomorphism is bijective on the maps to the objects at which `η` is an isomorphism. -/
theorem bijective_comp_of_isIso_map (T : C ⥤ C) (η : 𝟭 C ⟶ T) {E E' Z : C} (f : E ⟶ E')
    (hf : IsIso (T.map f)) (hZ : IsIso (η.app Z)) :
    Function.Bijective fun g : E' ⟶ Z => f ≫ g := by
  let u (X : C) : X ⟶ T.obj X := η.app X
  have : IsIso (u Z) := hZ
  have nat {A B : C} (g : A ⟶ B) : g ≫ u B = u A ≫ T.map g := η.naturality g
  refine ⟨fun g g' e => ?_, fun g => ⟨u _ ≫ inv (T.map f) ≫ T.map g ≫ inv (u Z), ?_⟩⟩
  · have e' : T.map g = T.map g' := by
      rw [← cancel_epi (T.map f), ← T.map_comp, ← T.map_comp]
      exact congrArg T.map e
    rw [← cancel_mono (u Z), nat, nat, e']
  · change f ≫ _ = g
    rw [← Category.assoc, nat, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← nat,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Let `T` be an endofunctor that respects `W`, with a natural map `η` from the identity. A
morphism that `T` makes an isomorphism is bijective, in the localised category, on the maps to the
objects at which `η` is in `W`. -/
theorem bijective_localization_of_isIso_map (T : C ⥤ C) (η : 𝟭 C ⟶ T)
    (hT : W ≤ W.inverseImage T) {E E' Z : C} (f : E ⟶ E') [IsIso (T.map f)] (hZ : W (η.app Z)) :
    Function.Bijective fun g : W.Q.obj E' ⟶ W.Q.obj Z => W.Q.map f ≫ g := by
  have h : W.IsInvertedBy (T ⋙ W.Q) := fun A B q hq => W.Q_inverts _ (hT _ hq)
  let T' := Localization.lift (T ⋙ W.Q) h W.Q
  refine bijective_comp_of_isIso_map T' (Localization.liftNatTrans W.Q W W.Q (T ⋙ W.Q) (𝟭 _) T'
    (Functor.whiskerRight η W.Q)) _ ?_ ?_
  · exact (NatIso.isIso_map_iff (Localization.Lifting.iso W.Q W (T ⋙ W.Q) T') f).2
      (inferInstanceAs (IsIso (W.Q.map (T.map f))))
  · have : IsIso ((Functor.whiskerRight η W.Q).app Z) := W.Q_inverts _ hZ
    rw [Localization.liftNatTrans_app]
    infer_instance

end ComplementaryLemmas
