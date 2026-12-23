import Canon.HigherFusion.Ribbon.Proofs.TransportHom
import Canon.Lemmas.HigherFusion.Ribbon.SectionPostcomp

/-!
# Morphisms to the values at shifted elements

Let `α` be a map of a diagram of sets to itself and `φ` a pseudosection on it.  A morphism from
the value at an element to the value at the shifted element is pulled back along an arrow to one
at the image of the element.  Families of them that are stable under this are the morphisms from
`φ` to its restriction along `α`.

## Main definitions

* `HigherFusion.PseudoSection.pullShift`: the morphism pulled back.
* `HigherFusion.PseudoSection.ofPullShift`: the morphism of a stable family.

## Main results

* `HigherFusion.PseudoSection.pullShift_comp`, `HigherFusion.PseudoSection.pullShift_naturality`.
* `HigherFusion.PseudoSection.pullShift_precomp`, `HigherFusion.PseudoSection.pullShift_postcomp`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace HigherFusion

namespace Conjugate

/-- Two morphisms after conjugate isomorphisms are conjugate when the composites are. -/
theorem cancel_iso_left {C : Type*} [Category C] {a b c a' b' c' : C} (L : a ≅ b)
    {f : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'} (hL : Conjugate L.hom f)
    (h : Conjugate (L.hom ≫ g) (f ≫ g')) : Conjugate g g' := by
  obtain ⟨rfl, rfl, hL⟩ := hL
  obtain ⟨_, rfl, h⟩ := h
  obtain rfl : f = L.hom := by simpa using hL.symm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact Conjugate.of_eq ((cancel_epi L.hom).1 h)

end Conjugate

namespace PseudoSection

variable {D : Type} [SmallCategory D] {P Q : D ⥤ Type w} {K K' : D ⥤ Cat.{v, u}}
  (φ : PseudoSection P K) (α : P ⟶ P)

/-- A morphism to the value at the shifted element, pulled back along an arrow. -/
def pullShift {d d' : D} (f : d ⟶ d') (x : P.obj d) (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    φ.obj (P.map f x) ⟶ φ.obj (α.app d' (P.map f x)) :=
  (φ.iso f x).inv ≫ (K.map f).toFunctor.map T ≫ (φ.iso f (α.app d x)).hom ≫
    eqToHom (congrArg φ.obj (NatTrans.naturality_apply α f x).symm)

/-- The isomorphism along the arrow carries the morphism to the one pulled back. -/
theorem iso_comp_pullShift {d d' : D} (f : d ⟶ d') (x : P.obj d)
    (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    (φ.iso f x).hom ≫ φ.pullShift α f x T =
      (K.map f).toFunctor.map T ≫ (φ.iso f (α.app d x)).hom ≫
        eqToHom (congrArg φ.obj (NatTrans.naturality_apply α f x).symm) :=
  (φ.iso f x).hom_inv_id_assoc _

/-- A morphism that the isomorphism along the arrow carries to the same is the one pulled back. -/
theorem eq_pullShift {d d' : D} (f : d ⟶ d') (x : P.obj d) {T : φ.obj x ⟶ φ.obj (α.app d x)}
    {S : φ.obj (P.map f x) ⟶ φ.obj (α.app d' (P.map f x))}
    (h : Conjugate ((φ.iso f x).hom ≫ S)
      ((K.map f).toFunctor.map T ≫ (φ.iso f (α.app d x)).hom)) :
    S = φ.pullShift α f x T := by
  refine (cancel_epi (φ.iso f x).hom).1 (Eq.trans ?_ (φ.iso_comp_pullShift α f x T).symm)
  obtain ⟨p, q, h⟩ := h
  rw [h]
  simp

/-- Morphisms with equal images have equal pullbacks, and conversely. -/
theorem pullShift_eq_iff {d d' : D} (f : d ⟶ d') (x : P.obj d)
    {T T' : φ.obj x ⟶ φ.obj (α.app d x)} :
    φ.pullShift α f x T = φ.pullShift α f x T' ↔
      (K.map f).toFunctor.map T = (K.map f).toFunctor.map T' :=
  ⟨fun h => (cancel_mono ((φ.iso f (α.app d x)).hom ≫
      eqToHom (congrArg φ.obj (NatTrans.naturality_apply α f x).symm))).1
    ((cancel_epi (φ.iso f x).inv).1 h), fun h => by rw [pullShift, pullShift, h]⟩

/-- Pulling back at equal elements, along equal arrows, gives conjugates. -/
theorem pullShift_congr {d d' : D} {f f' : d ⟶ d'} (hf : f = f') {x x' : P.obj d} (hx : x = x')
    {T : φ.obj x ⟶ φ.obj (α.app d x)} {T' : φ.obj x' ⟶ φ.obj (α.app d x')}
    (hT : Conjugate T T') : Conjugate (φ.pullShift α f x T) (φ.pullShift α f' x' T') := by
  subst hf hx
  rw [hT.choose_spec.choose_spec]
  simp [Conjugate.refl]

/-- The isomorphisms at equal elements are conjugate. -/
theorem iso_conjugate {d d' : D} (f : d ⟶ d') {x y : P.obj d} (h : x = y) :
    Conjugate (φ.iso f x).hom (φ.iso f y).hom := by
  subst h
  exact Conjugate.refl _

/-- Pulling back along a composite is pulling back twice. -/
theorem pullShift_comp {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') (x : P.obj d)
    (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    Conjugate (φ.pullShift α (f ≫ g) x T)
      (φ.pullShift α g (P.map f x) (φ.pullShift α f x T)) := by
  have hiso : ∀ y, Conjugate (φ.iso (f ≫ g) y).hom
      ((K.map g).toFunctor.map (φ.iso f y).hom ≫ (φ.iso g (P.map f y)).hom) := fun y => by
    rw [φ.iso_comp]
    exact ⟨_, _, by rw [Category.assoc]⟩
  have hmap : Conjugate ((K.map (f ≫ g)).toFunctor.map T)
      ((K.map g).toFunctor.map ((K.map f).toFunctor.map T)) :=
    ⟨_, _, Functor.congr_hom (congrArg Cat.Hom.toFunctor (K.map_comp f g)) T⟩
  refine Conjugate.cancel_iso_left (φ.iso (f ≫ g) x) (hiso x) ?_
  rw [φ.iso_comp_pullShift, Category.assoc, φ.iso_comp_pullShift, ← Functor.map_comp_assoc,
    φ.iso_comp_pullShift]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  exact hmap.comp (((Conjugate.comp_eqToHom _ _).trans (hiso (α.app d x))).trans
    ((Conjugate.refl _).comp ((Conjugate.eqToHom_comp _ _).trans
      ((Conjugate.comp_eqToHom _ _).trans
        (φ.iso_conjugate g (NatTrans.naturality_apply α f x)))).symm))

/-- Pulling back along an identity changes nothing. -/
theorem pullShift_id {d : D} (x : P.obj d) (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    Conjugate (φ.pullShift α (𝟙 d) x T) T := by
  have hiso : ∀ y, Conjugate (φ.iso (𝟙 d) y).hom (𝟙 (φ.obj y)) := fun y => by
    rw [φ.iso_id]
    exact ⟨by simp, by simp, by simp⟩
  refine (Conjugate.cancel_iso_left (φ.iso (𝟙 d) x) (hiso x) (g' := T) ?_)
  rw [φ.iso_comp_pullShift]
  rw [φ.iso_id, eqToHom_trans, Category.id_comp]
  exact (Conjugate.comp_eqToHom _ _).trans
    ⟨_, _, Functor.congr_hom (congrArg Cat.Hom.toFunctor (K.map_id d)) T⟩

/-- Pulling back commutes with morphisms of pseudosections. -/
theorem pullShift_naturality {φ ψ : PseudoSection P K} (a : φ ⟶ ψ) {d d' : D} (f : d ⟶ d')
    (x : P.obj d) {T : φ.obj x ⟶ φ.obj (α.app d x)} {T' : ψ.obj x ⟶ ψ.obj (α.app d x)}
    (h : T ≫ Hom.app a (α.app d x) = Hom.app a x ≫ T') :
    φ.pullShift α f x T ≫ Hom.app a (α.app d' (P.map f x)) =
      Hom.app a (P.map f x) ≫ ψ.pullShift α f x T' := by
  refine (cancel_epi (φ.iso f x).hom).1 ?_
  rw [← Category.assoc, φ.iso_comp_pullShift, reassoc_of% (a.naturality f x),
    ψ.iso_comp_pullShift, ← Functor.map_comp_assoc, ← h, Functor.map_comp]
  simp only [Category.assoc]
  rw [← eqToHom_naturality (fun y => Hom.app a y) (NatTrans.naturality_apply α f x).symm,
    reassoc_of% (a.naturality f (α.app d x))]

/-- Pulling back commutes with restriction along a map that commutes with the shifts. -/
theorem pullShift_precomp (β : Q ⟶ P) (α' : Q ⟶ Q) {d d' : D} (f : d ⟶ d') (x : Q.obj d)
    (hs : β.app d (α'.app d x) = α.app d (β.app d x))
    {T : ((precomp β).obj φ).obj x ⟶ ((precomp β).obj φ).obj (α'.app d x)}
    {T' : φ.obj (β.app d x) ⟶ φ.obj (α.app d (β.app d x))} (hT : Conjugate T T') :
    Conjugate (((precomp β).obj φ).pullShift α' f x T) (φ.pullShift α f (β.app d x) T') := by
  have hiso : ∀ y, Conjugate (((precomp β).obj φ).iso f y).hom (φ.iso f (β.app d y)).hom :=
    fun y => Conjugate.comp_eqToHom (φ.iso f (β.app d y)).hom
      (congrArg φ.obj (NatTrans.naturality_apply β f y).symm)
  refine Conjugate.cancel_iso_left (((precomp β).obj φ).iso f x) (hiso x) ?_
  rw [iso_comp_pullShift, iso_comp_pullShift]
  exact (hT.map _).comp ((Conjugate.comp_eqToHom _ _).trans
    (((hiso _).trans (φ.iso_conjugate f hs)).trans (Conjugate.comp_eqToHom _ _).symm))

/-- Pulling back commutes with maps of the diagrams of values. -/
theorem pullShift_postcomp (η : K ⟶ K') {d d' : D} (f : d ⟶ d') (x : P.obj d)
    (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    ((postcomp η).obj φ).pullShift α f x ((η.app d).toFunctor.map T) =
      (η.app d').toFunctor.map (φ.pullShift α f x T) := by
  have hiso : ∀ y, Conjugate (((postcomp η).obj φ).iso f y).hom
      ((η.app d').toFunctor.map (φ.iso f y).hom) := fun y =>
    Conjugate.eqToHom_comp (map_obj_app_obj η f (φ.obj y))
      ((η.app d').toFunctor.map (φ.iso f y).hom)
  refine (((postcomp η).obj φ).eq_pullShift α f x ?_).symm
  let G := (η.app d').toFunctor
  refine ((hiso x).comp (Conjugate.refl _)).trans ?_
  refine ((Conjugate.of_eq (G.map_comp _ _).symm).trans
    ((Conjugate.of_eq (congrArg G.map (φ.iso_comp_pullShift α f x T))).trans
      (Conjugate.of_eq (G.map_comp _ _)))).trans ?_
  exact Conjugate.comp
    (Conjugate.symm ⟨_, _, map_map_app_map η f T⟩)
    (((Conjugate.comp_eqToHom _ _).map G).trans (hiso _).symm)

/-- A family of morphisms that is stable under pulling back is a morphism to the restriction. -/
def ofPullShift (T : ∀ {d : D} (x : P.obj d), φ.obj x ⟶ φ.obj (α.app d x))
    (h : ∀ {d d' : D} (f : d ⟶ d') (x : P.obj d), φ.pullShift α f x (T x) = T (P.map f x)) :
    φ ⟶ (precomp α).obj φ where
  app x := T x
  naturality f x := by
    change (φ.iso f x).hom ≫ T (P.map f x) =
      (K.map f).toFunctor.map (T x) ≫ (φ.iso f (α.app _ x) ≪≫ _).hom
    rw [← h f x, φ.iso_comp_pullShift]
    rfl

end PseudoSection

end HigherFusion

end
