import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.UnitEndomorphisms

/-!
# The homotopy category of a classification diagram

The classification diagram `HigherCat.isoNerve C` of a category `C` is a complete Segal space
whose homotopy category is `C` itself. This file makes that explicit for the arrows of the
homotopy category (`HigherCat.HoArrow`): every morphism `f` of `C` gives an arrow
`HigherCat.isoNerveArrow f`, every arrow is of this form for exactly one `f` once its ends are
fixed, identities and composites correspond to those of `C`, a functor acts on these arrows by
its action on morphisms, and an arrow is invertible exactly when the morphism is.

## Main statements

* `HigherCat.exists_isoNerveArrow_of_src_tgt`, `HigherCat.isoNerveArrow_injective`: the arrows
  between two objects are the morphisms of `C`.
* `HigherCat.isoNerveArrow_id`, `HigherCat.isComposite_isoNerveArrow_iff`: identities and
  composites.
* `HigherCat.map_isoNerveMap_isoNerveArrow`: the action of a functor.
* `HigherCat.isIso_isoNerveArrow_iff`: invertible arrows are isomorphisms.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Different morphisms between the same two objects give different arrows of the homotopy
category of the classification diagram. -/
theorem isoNerveArrow_injective {a b : C} :
    Function.Injective (isoNerveArrow : (a ⟶ b) → HoArrow (isoNerve C)) := by
  intro f g h
  rw [isoNerveArrow_eq_mk, isoNerveArrow_eq_mk] at h
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  exact (bijective_π₀_mk_ofEdge_nerve C a b).injective
    ((isWeakEquivalence_mapSpace_map_isoNerveIncl C _ _).bijective_mapπ₀.injective h')

/-- Every arrow of the homotopy category of the classification diagram of a category comes
from a morphism of the category. -/
theorem exists_isoNerveArrow_eq (u : HoArrow (isoNerve C)) :
    ∃ (a b : C) (f : a ⟶ b), u = isoNerveArrow f := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨a, rfl⟩ : ∃ a, isoNervePoint a = x := ⟨_, isoNervePoint_isoNerveObj x⟩
  obtain ⟨b, rfl⟩ : ∃ b, isoNervePoint b = y := ⟨_, isoNervePoint_isoNerveObj y⟩
  obtain ⟨c₀, rfl⟩ := (isWeakEquivalence_mapSpace_map_isoNerveIncl C (ComposableArrows.mk₀ a)
    (ComposableArrows.mk₀ b)).bijective_mapπ₀.surjective c
  obtain ⟨f, rfl⟩ := (bijective_π₀_mk_ofEdge_nerve C a b).surjective c₀
  exact ⟨a, b, f, (isoNerveArrow_eq_mk f).symm⟩

/-- An arrow of the homotopy category of the classification diagram from the point of `a` to
the point of `b` comes from a morphism from `a` to `b`. -/
theorem exists_isoNerveArrow_of_src_tgt (u : HoArrow (isoNerve C)) {a b : C}
    (hs : u.src = isoNervePoint a) (ht : u.tgt = isoNervePoint b) :
    ∃ f : a ⟶ b, u = isoNerveArrow f := by
  obtain ⟨a', b', f, rfl⟩ := exists_isoNerveArrow_eq u
  rw [isoNerveArrow_src] at hs
  rw [isoNerveArrow_tgt] at ht
  obtain rfl := isoNervePoint_injective hs
  obtain rfl := isoNervePoint_injective ht
  exact ⟨f, rfl⟩

/-- The identity arrow at the point of an object is the arrow of the identity morphism. -/
theorem isoNerveArrow_id (a : C) : HoArrow.id (isoNervePoint a) = isoNerveArrow (𝟙 a) := by
  have h : HoArrow.id (X := nerve C ⋙ discrete) (ComposableArrows.mk₀ a) =
      HoArrow.ofEdge (X := nerve C ⋙ discrete) (ComposableArrows.mk₁ (𝟙 a)) :=
    congrArg (fun p => (⟨ComposableArrows.mk₀ a, ComposableArrows.mk₀ a, SSet.π₀.mk p⟩ :
      HoArrow (nerve C ⋙ discrete))) (mapSpace_idPoint_nerve C a)
  rw [isoNerveArrow_eq_map, ← h]
  exact (HoArrow.map_id_arrow (isoNerveIncl C) _).symm

/-- The arrow of a composite of two morphisms is a composite of their arrows. -/
theorem isComposite_isoNerveArrow {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    HoArrow.IsComposite (isoNerveArrow f) (isoNerveArrow g) (isoNerveArrow (f ≫ g)) := by
  have h : HoArrow.IsComposite (X := nerve C ⋙ discrete)
      (HoArrow.ofEdge (ComposableArrows.mk₁ f)) (HoArrow.ofEdge (ComposableArrows.mk₁ g))
      (HoArrow.ofEdge (ComposableArrows.mk₁ (f ≫ g))) :=
    ⟨ComposableArrows.mk₀ a, ComposableArrows.mk₀ b, ComposableArrows.mk₀ c, _, _, _,
      (isComposite_nerve_iff C f g (f ≫ g)).2 rfl, rfl, rfl, rfl⟩
  rw [isoNerveArrow_eq_map, isoNerveArrow_eq_map, isoNerveArrow_eq_map]
  exact h.map (isoNerveIncl C)

/-- In a Segal space two arrows of the homotopy category have at most one composite. -/
theorem HoArrow.IsComposite.unique_of_isSegalSpace {X : SimplicialObject SSet.{u}}
    (hX : IsSegalSpace X) {p q w w' : HoArrow X} (h : HoArrow.IsComposite p q w)
    (h' : HoArrow.IsComposite p q w') : w = w' := by
  obtain ⟨x, y, z, p', q', w₁, hc, rfl, rfl, rfl⟩ := h
  obtain ⟨x', y', z', p'', q'', w₂, hc', e1, e2, rfl⟩ := h'
  cases e1
  cases e2
  rw [(existsUnique_isComposite_of_isSegalSpace X hX p' q').unique hc hc']

/-- The composites of the arrows of two composable morphisms are exactly the arrow of the
composite morphism. -/
theorem isComposite_isoNerveArrow_iff {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (w : HoArrow (isoNerve C)) :
    HoArrow.IsComposite (isoNerveArrow f) (isoNerveArrow g) w ↔ w = isoNerveArrow (f ≫ g) :=
  ⟨fun h => h.unique_of_isSegalSpace (isSegalSpace_isoNerve C) (isComposite_isoNerveArrow f g),
    fun h => h ▸ isComposite_isoNerveArrow f g⟩

/-- A functor sends the edge of a morphism `f` to the edge of its image. -/
theorem isoNerveMap_app_isoNerveEdge (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    ((isoNerveMap F).app (op ⦋1⦌)).app (op ⦋0⦌) (isoNerveEdge f) = isoNerveEdge (F.map f) := by
  refine ComposableArrows.ext₀ ?_
  change Core.mk (ComposableArrows.mk₁ f ⋙ F) = Core.mk (ComposableArrows.mk₁ (F.map f))
  have h : ComposableArrows.mk₁ f ⋙ F = ComposableArrows.mk₁ (F.map f) :=
    ComposableArrows.ext₁ rfl rfl (by
      change F.map f = eqToHom (rfl : F.obj a = F.obj a) ≫ F.map f ≫
        eqToHom (rfl : F.obj b = F.obj b)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
  rw [h]

/-- A functor sends the arrow of a morphism `f` to the arrow of its image. -/
theorem map_isoNerveMap_isoNerveArrow (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    HoArrow.map (isoNerveMap F) (isoNerveArrow f) = isoNerveArrow (F.map f) := by
  rw [isoNerveArrow, HoArrow.map_ofEdge, isoNerveMap_app_isoNerveEdge]
  rfl

/-- The arrow of a morphism is invertible in the homotopy category of the classification
diagram exactly when the morphism is an isomorphism. -/
theorem isIso_isoNerveArrow_iff {a b : C} (f : a ⟶ b) : (isoNerveArrow f).IsIso ↔ IsIso f := by
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [isoNerveArrow_src, isoNerveArrow_id] at hp
    rw [isoNerveArrow_tgt, isoNerveArrow_id] at hq
    obtain ⟨g, rfl⟩ := exists_isoNerveArrow_of_src_tgt p
      (hp.endpoints.1.symm.trans (isoNerveArrow_tgt f))
      (hp.endpoints.2.2.symm.trans (isoNerveArrow_tgt _))
    obtain ⟨g', rfl⟩ := exists_isoNerveArrow_of_src_tgt q
      (hq.endpoints.2.1.symm.trans (isoNerveArrow_src _))
      (hq.endpoints.1.trans (isoNerveArrow_src f))
    have h1 : f ≫ g = 𝟙 a :=
      isoNerveArrow_injective ((isComposite_isoNerveArrow_iff f g _).1 hp).symm
    have h2 : g' ≫ f = 𝟙 b :=
      isoNerveArrow_injective ((isComposite_isoNerveArrow_iff g' f _).1 hq).symm
    have h3 : g' = g := by
      have := congrArg (g' ≫ ·) h1
      simp only [Category.comp_id] at this
      rw [← this, ← Category.assoc, h2, Category.id_comp]
    exact ⟨g, h1, h3 ▸ h2⟩
  · intro hf
    refine ⟨⟨isoNerveArrow (inv f), ?_⟩, ⟨isoNerveArrow (inv f), ?_⟩⟩
    · rw [isoNerveArrow_src, isoNerveArrow_id, ← IsIso.hom_inv_id f]
      exact isComposite_isoNerveArrow f (inv f)
    · rw [isoNerveArrow_tgt, isoNerveArrow_id, ← IsIso.inv_hom_id f]
      exact isComposite_isoNerveArrow (inv f) f

end HigherCat
