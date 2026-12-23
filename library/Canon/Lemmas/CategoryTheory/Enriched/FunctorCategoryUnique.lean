import Canon.CategoryTheory.Enriched.FunctorCategory

/-!
# The enriched category of enriched functors exists

If all enriched ends of the hom-objects of functors exist, then the functors have exactly one
composition and exactly one choice of identities that are those of the target in each component.

## Main results

* `CategoryTheory.EnrichedFunctorCategory.nonempty_unique`
-/

universe w u u₁

namespace CategoryTheory.EnrichedFunctorCategory

open MonoidalCategory Opposite

section Composition

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {M : Type u₁} [EnrichedCategory V M]

private lemma comp_assoc {a b c d : M} {K L N : V} (k : K ⟶ (a ⟶[V] b)) (l : L ⟶ (b ⟶[V] c))
    (n : N ⟶ (c ⟶[V] d)) : (k ⊗ₘ ((l ⊗ₘ n) ≫ eComp V b c d)) ≫ eComp V a b d =
      (α_ K L N).inv ≫ (((k ⊗ₘ l) ≫ eComp V a b c) ⊗ₘ n) ≫ eComp V a c d := by
  have h₁ : k ⊗ₘ ((l ⊗ₘ n) ≫ eComp V b c d) = (k ⊗ₘ (l ⊗ₘ n)) ≫ _ ◁ eComp V b c d := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : ((k ⊗ₘ l) ≫ eComp V a b c) ⊗ₘ n = ((k ⊗ₘ l) ⊗ₘ n) ≫ eComp V a b c ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂, Category.assoc, Category.assoc, ← e_assoc, associator_inv_naturality_assoc]

private lemma eId_tensorHom_eComp {a b : M} {K : V} (k : K ⟶ (a ⟶[V] b)) :
    (eId V a ⊗ₘ k) ≫ eComp V a a b = (λ_ K).hom ≫ k := by
  rw [tensorHom_def', Category.assoc, ← Iso.inv_comp_eq, ← leftUnitor_inv_naturality_assoc,
    e_id_comp, Category.comp_id]

private lemma tensorHom_eId_eComp {a b : M} {K : V} (k : K ⟶ (a ⟶[V] b)) :
    (k ⊗ₘ eId V b) ≫ eComp V a b b = (ρ_ K).hom ≫ k := by
  rw [tensorHom_def, Category.assoc, ← Iso.inv_comp_eq, ← rightUnitor_inv_naturality_assoc,
    e_comp_id, Category.comp_id]

end Composition

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- Graded transformations that are natural have a natural composite. -/
private lemma natural_comp {F G H : EnrichedFunctor V D M} {A B : V} {X Y : D}
    {s : A ⟶ (F.obj X ⟶[V] G.obj X)} {s' : A ⟶ (F.obj Y ⟶[V] G.obj Y)}
    {t : B ⟶ (G.obj X ⟶[V] H.obj X)} {t' : B ⟶ (G.obj Y ⟶[V] H.obj Y)}
    (hs : (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s') ≫ eComp V _ _ _ =
      (s ⊗ₘ G.map X Y) ≫ eComp V _ _ _)
    (ht : (β_ B (X ⟶[V] Y)).hom ≫ (G.map X Y ⊗ₘ t') ≫ eComp V _ _ _ =
      (t ⊗ₘ H.map X Y) ≫ eComp V _ _ _) :
    (β_ (A ⊗ B) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ ((s' ⊗ₘ t') ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
      (((s ⊗ₘ t) ≫ eComp V _ _ _) ⊗ₘ H.map X Y) ≫ eComp V _ _ _ := by
  have h₁ : (β_ A (X ⟶[V] Y)).hom ▷ B ≫ (((F.map X Y ⊗ₘ s') ≫ eComp V _ _ _) ⊗ₘ t') =
      ((s ⊗ₘ G.map X Y) ≫ eComp V _ _ _) ⊗ₘ t' := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hs]
  have h₂ : A ◁ (β_ B (X ⟶[V] Y)).hom ≫ (s ⊗ₘ ((G.map X Y ⊗ₘ t') ≫ eComp V _ _ _)) =
      s ⊗ₘ ((t ⊗ₘ H.map X Y) ≫ eComp V _ _ _) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ht]
  rw [comp_assoc, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₁, ← comp_assoc, reassoc_of% h₂, comp_assoc, Iso.hom_inv_id_assoc]

variable [∀ F G : EnrichedFunctor V D M, HasEnrichedEnd F G] {F G H : EnrichedFunctor V D M} {A : V}

private lemma exists_lift (s : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d))
    (h : ∀ X Y, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s Y) ≫ eComp V _ _ _ =
      (s X ⊗ₘ G.map X Y) ≫ eComp V _ _ _) :
    ∃ f : A ⟶ enrichedEnd F G, ∀ d, f ≫ enrichedEnd.π F G d = s d := by
  let R := Functor.representableBy (enrichedNatTransYoneda F G)
  let σ : (enrichedNatTransYoneda F G).obj (op A) := ⟨s, h⟩
  refine ⟨R.homEquiv.symm σ, fun d => ?_⟩
  have e := (R.homEquiv_comp (R.homEquiv.symm σ) (𝟙 _)).symm
  rw [Category.comp_id] at e
  exact congrArg (fun t => GradedNatTrans.app t d) (e.trans (R.homEquiv.apply_symm_apply σ))

private lemma end_hom_ext {f g : A ⟶ enrichedEnd F G}
    (h : ∀ d, f ≫ enrichedEnd.π F G d = g ≫ enrichedEnd.π F G d) : f = g := by
  let R := Functor.representableBy (enrichedNatTransYoneda F G)
  refine R.homEquiv.injective ?_
  rw [← Category.comp_id f, ← Category.comp_id g, R.homEquiv_comp f, R.homEquiv_comp g]
  exact GradedNatTrans.ext (funext h)

private lemma natural_π (F G : EnrichedFunctor V D M) (X Y : D) :
    (β_ (enrichedEnd F G) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ enrichedEnd.π F G Y) ≫ eComp V _ _ _ =
      (enrichedEnd.π F G X ⊗ₘ G.map X Y) ≫ eComp V _ _ _ :=
  GradedNatTrans.naturality (Functor.reprx (enrichedNatTransYoneda F G)) X Y

variable (V D M) in
/-- **The enriched functor category.** When the enriched ends of the hom-objects exist, there is
exactly one category enriched in `V` whose objects are the functors from `D` to `M`, whose
hom-objects are those ends, and whose identities and composition are those of `M` in each
component. -/
theorem nonempty_unique : Nonempty (Unique (EnrichedFunctorCategory V D M)) := by
  have hc (F G H : EnrichedFunctor V D M) := exists_lift (F := F) (G := H)
    (fun d => (enrichedEnd.π F G d ⊗ₘ enrichedEnd.π G H d) ≫ eComp V _ _ _)
    fun X Y => natural_comp (natural_π F G X Y) (natural_π G H X Y)
  have hi (F : EnrichedFunctor V D M) := exists_lift (F := F) (G := F) (fun d => eId V (F.obj d))
    fun X Y => by
      rw [tensorHom_eId_eComp, eId_tensorHom_eComp, braiding_tensorUnit_left, Category.assoc,
        Iso.inv_hom_id_assoc]
  choose c hc using hc
  choose i hi using hi
  refine ⟨⟨⟨{
    comp := c
    comp_π := hc
    id := i
    id_π := hi
    id_comp := fun F G => end_hom_ext fun d => ?_
    comp_id := fun F G => end_hom_ext fun d => ?_
    assoc := fun F G H K => end_hom_ext fun d => ?_ }⟩, fun S => ?_⟩⟩
  · rw [Category.id_comp, Category.assoc, Category.assoc, hc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hi, eId_tensorHom_eComp,
      Iso.inv_hom_id_assoc]
  · rw [Category.id_comp, Category.assoc, Category.assoc, hc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hi, tensorHom_eId_eComp,
      Iso.inv_hom_id_assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc, hc, hc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.id_comp, hc, hc, comp_assoc]
  · have h₁ : S.comp = c := by
      funext F G H
      exact end_hom_ext fun d => (S.comp_π F G H d).trans (hc F G H d).symm
    have h₂ : S.id = i := by
      funext F
      exact end_hom_ext fun d => (S.id_π F d).trans (hi F d).symm
    cases S
    subst h₁ h₂
    rfl

end CategoryTheory.EnrichedFunctorCategory
