import Canon.Lemmas.DerivedGeometry.ProperPushforward.ExchangeFactorisation
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Factorisations in full subcategories and the exchange map as a mate

Factorisations through a class of objects that a fully faithful functor hits up to isomorphism
are those of the square restricted to full subcategories.  When the square is the mate of a
transformation between composites with left adjoints, its exchange map is that transformation.
So base change in the whole categories gives that maps between restricted objects have, uniquely
up to steps, a factorisation.

## Main results

* `ProperPushforward.Factorisation.exchange_eq_of_mate`: the exchange map of a mate.
* `ProperPushforward.Factorisation.restrict_unique_value`: restriction to full subcategories.
-/

namespace ProperPushforward.Factorisation

open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : B ⥤ A} {F' : B ⥤ C} {F : A ⥤ D} {G : C ⥤ D} (e : P ⋙ F ≅ F' ⋙ G)

/-- The exchange map of the mate of `γ` is `γ`. -/
theorem exchange_eq_of_mate {L : A ⥤ B} {K : D ⥤ C} (adjP : L ⊣ P) (adjG : K ⊣ G)
    (γ : F ⋙ K ⟶ L ⋙ F')
    (he : ∀ b, e.hom.app b = adjG.unit.app (F.obj (P.obj b)) ≫ G.map (γ.app (P.obj b)) ≫
      G.map (F'.map (adjP.counit.app b))) (a : A) :
    exchange e adjP adjG a = γ.app a := by
  have hn := γ.naturality (adjP.unit.app a)
  have hu := adjG.unit.naturality (F.map (adjP.unit.app a))
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hn hu
  rw [exchange, Equiv.symm_apply_eq, Adjunction.homEquiv_unit, he, reassoc_of% hu,
    ← G.map_comp_assoc, hn, G.map_comp, Category.assoc, ← G.map_comp, ← F'.map_comp,
    adjP.left_triangle_components, F'.map_id, G.map_id, Category.comp_id]

variable {A₀ B₀ C₀ D₀ : Type*} [Category* A₀] [Category* B₀] [Category* C₀] [Category* D₀]
  {P₀ : B₀ ⥤ A₀} {F'₀ : B₀ ⥤ C₀} {F₀ : A₀ ⥤ D₀} {G₀ : C₀ ⥤ D₀} (e₀ : P₀ ⋙ F₀ ≅ F'₀ ⋙ G₀)
  {IA : A₀ ⥤ A} {IB : B₀ ⥤ B} {IC : C₀ ⥤ C} {ID : D₀ ⥤ D}
  (eP : IB ⋙ P ≅ P₀ ⋙ IA) (eF' : IB ⋙ F' ≅ F'₀ ⋙ IC) (eF : IA ⋙ F ≅ F₀ ⋙ ID)
  (eG : IC ⋙ G ≅ G₀ ⋙ ID)
  (he : ∀ b, eF.inv.app (P₀.obj b) ≫ F.map (eP.inv.app b) ≫ e.hom.app (IB.obj b) ≫
    G.map (eF'.hom.app b) ≫ eG.hom.app (F'₀.obj b) = ID.map (e₀.hom.app b))
  {S : ObjectProperty B} (hS₀ : ∀ b₀, S (IB.obj b₀))
  {a : A₀} {c : C₀}

/-- The image of a factorisation in full subcategories. -/
def extend (x : Factorisation ⊤ P₀ F'₀ a c) : Factorisation S P F' (IA.obj a) (IC.obj c) :=
  ⟨IB.obj x.obj, hS₀ _, IA.map x.left ≫ eP.inv.app x.obj, eF'.hom.app x.obj ≫ IC.map x.right⟩

include he in
/-- The map of the image of a factorisation. -/
theorem value_extend (x : Factorisation ⊤ P₀ F'₀ a c) :
    (extend eP eF' hS₀ x).value e =
      eF.hom.app a ≫ ID.map (x.value e₀) ≫ eG.inv.app c := by
  have h₁ := eF.hom.naturality x.left
  have h₂ := eG.inv.naturality x.right
  simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [value, value, ID.map_comp, ID.map_comp, ← he x.obj]
  simp only [extend, Functor.comp_obj, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, Iso.hom_inv_id_app_assoc, h₂, Iso.hom_inv_id_app_assoc]

include he hS₀ in
/-- **Unique factorisation restricts to full subcategories.** -/
theorem restrict_unique_value [IA.Full] [IA.Faithful] [IB.Full] [IC.Full] [IC.Faithful]
    [ID.Faithful] (hS : ∀ b, S b → ∃ b₀, Nonempty (IB.obj b₀ ≅ b))
    (hex : ∀ w : F.obj (IA.obj a) ⟶ G.obj (IC.obj c),
      ∃ x : Factorisation S P F' (IA.obj a) (IC.obj c), x.value e = w)
    (huniq : ∀ x y : Factorisation S P F' (IA.obj a) (IC.obj c),
      x.value e = y.value e → Relation.EqvGen Step x y) :
    (∀ v : F₀.obj a ⟶ G₀.obj c, ∃ x : Factorisation ⊤ P₀ F'₀ a c, x.value e₀ = v) ∧
      ∀ x y : Factorisation ⊤ P₀ F'₀ a c,
        x.value e₀ = y.value e₀ → Relation.EqvGen Step x y := by
  choose o i using fun x : Factorisation S P F' (IA.obj a) (IC.obj c) => hS _ x.prop
  let res : Factorisation S P F' (IA.obj a) (IC.obj c) → Factorisation ⊤ P₀ F'₀ a c := fun x =>
    ⟨o x, trivial, IA.preimage (x.left ≫ P.map (i x).some.inv ≫ eP.hom.app (o x)),
      IC.preimage (eF'.inv.app (o x) ≫ F'.map (i x).some.hom ≫ x.right)⟩
  have hres : ∀ x, Step (extend eP eF' hS₀ (res x)) x := fun x =>
    ⟨(i x).some.hom, by simp [extend, res, ← P.map_comp], by simp [extend, res]⟩
  refine ⟨fun v => ?_, fun x y hxy => ?_⟩
  · obtain ⟨x, hx⟩ := hex (eF.hom.app a ≫ ID.map v ≫ eG.inv.app c)
    refine ⟨res x, ID.map_injective ?_⟩
    have h := value_eq_of_step e (hres x)
    rw [hx, value_extend e e₀ eP eF' eF eG he hS₀] at h
    exact (cancel_mono _).1 ((cancel_epi _).1 h)
  · have step : ∀ u v, Step u v → Step (res u) (res v) := fun u v ⟨h, hl, hr⟩ => by
      refine ⟨IB.preimage ((i u).some.hom ≫ h ≫ (i v).some.inv), IA.map_injective ?_,
        IC.map_injective ?_⟩
      · have hn := eP.hom.naturality (IB.preimage ((i u).some.hom ≫ h ≫ (i v).some.inv))
        simp only [Functor.comp_obj, Functor.comp_map, Functor.map_preimage] at hn
        simp only [res, IA.map_comp, Functor.map_preimage, Category.assoc]
        rw [← hn, ← hl]
        simp only [Category.assoc, ← P.map_comp_assoc, Iso.inv_hom_id_assoc]
      · have hn := eF'.inv.naturality (IB.preimage ((i u).some.hom ≫ h ≫ (i v).some.inv))
        simp only [Functor.comp_obj, Functor.comp_map, Functor.map_preimage] at hn
        simp [res, reassoc_of% hn, hr]
    have back : ∀ z, Step (res (extend eP eF' hS₀ z)) z := fun z => by
      let j : IB.obj (o (extend eP eF' hS₀ z)) ≅ IB.obj z.obj := (i (extend eP eF' hS₀ z)).some
      have hl := eP.hom.naturality (IB.preimage j.hom)
      have hr := eF'.inv.naturality (IB.preimage j.hom)
      simp only [Functor.comp_obj, Functor.comp_map, Functor.map_preimage] at hl hr
      refine ⟨IB.preimage j.hom, IA.map_injective ?_, IC.map_injective ?_⟩
      · simp only [res, IA.map_comp, Functor.map_preimage, Category.assoc]
        rw [← hl]
        change (IA.map z.left ≫ eP.inv.app z.obj) ≫ P.map j.inv ≫ P.map j.hom ≫ _ = _
        simp [← P.map_comp_assoc]
      · simp only [res, IC.map_comp, Functor.map_preimage]
        change _ ≫ F'.map j.hom ≫ eF'.hom.app z.obj ≫ IC.map z.right = _
        simp [← reassoc_of% hr]
    have key : ∀ u v, Relation.EqvGen Step u v → Relation.EqvGen Step (res u) (res v) := by
      intro u v huv
      induction huv with
      | rel _ _ h => exact .rel _ _ (step _ _ h)
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    refine .trans _ _ _ (.symm _ _ (.rel _ _ (back x))) (.trans _ _ _ (key _ _ ?_)
      (.rel _ _ (back y)))
    refine huniq _ _ ?_
    rw [value_extend e e₀ eP eF' eF eG he hS₀, value_extend e e₀ eP eF' eF eG he hS₀, hxy]

end ProperPushforward.Factorisation
