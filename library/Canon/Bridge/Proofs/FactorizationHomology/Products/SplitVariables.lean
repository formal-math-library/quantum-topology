/-
Splitting the variables of a product of categories by a property.
-/
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Functors that see some of the variables

* `FactorizationHomology.Bridge.joinVars p`: tuples from their parts inside and outside `p`.
* `FactorizationHomology.Bridge.fstIso`: a functor on a product that inverts all morphisms of a
  cofiltered second variable only depends on the first one.
* `FactorizationHomology.Bridge.existsUnique_natTrans_comap`: transformations between functors
  that only see the variables in `p`.
-/

open CategoryTheory
open scoped CategoryTheory.Prod

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u v₁ u₁ v₂ u₂

section Fst

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {E : Type u}
  [Category.{v} E] (T : A × B ⥤ E) [IsCofilteredOrEmpty B]
  (hT : ∀ (a : A) {b b' : B} (g : b ⟶ b'), IsIso (T.map (𝟙 a ×ₘ g)))

include hT in
/-- Parallel morphisms of the second variable act equally. -/
theorem map_snd_eq (a : A) {b b' : B} (g g' : b ⟶ b') : T.map (𝟙 a ×ₘ g) = T.map (𝟙 a ×ₘ g') := by
  have := hT a (IsCofiltered.eqHom g g')
  rw [← cancel_epi (T.map (𝟙 a ×ₘ IsCofiltered.eqHom g g')), ← T.map_comp, ← T.map_comp]
  exact congrArg T.map (Prod.ext rfl (IsCofiltered.eq_condition g g'))

/-- The comparison with the value at a fixed second variable. -/
def fstIsoApp (b₀ : B) (x : A × B) : T.obj x ≅ T.obj (x.1, b₀) :=
  (@asIso _ _ _ _ _ (hT x.1 (IsCofiltered.minToLeft x.2 b₀))).symm ≪≫
    @asIso _ _ _ _ _ (hT x.1 (IsCofiltered.minToRight x.2 b₀))

theorem fstIsoApp_hom (b₀ : B) (x : A × B) {m : B} (l : m ⟶ x.2) (r : m ⟶ b₀) :
    T.map (𝟙 x.1 ×ₘ l) ≫ (fstIsoApp T hT b₀ x).hom = T.map (𝟙 x.1 ×ₘ r) := by
  let n := IsCofiltered.min m (IsCofiltered.min x.2 b₀)
  let p : n ⟶ m := IsCofiltered.minToLeft _ _
  let q : n ⟶ IsCofiltered.min x.2 b₀ := IsCofiltered.minToRight _ _
  have := hT x.1 p
  rw [← cancel_epi (T.map (𝟙 x.1 ×ₘ p)), ← T.map_comp_assoc, ← T.map_comp]
  have h₁ : T.map ((𝟙 x.1 ×ₘ p) ≫ (𝟙 x.1 ×ₘ l)) =
      T.map (𝟙 x.1 ×ₘ q) ≫ T.map (𝟙 x.1 ×ₘ IsCofiltered.minToLeft x.2 b₀) := by
    rw [← T.map_comp]
    refine Eq.trans ?_ ((map_snd_eq T hT x.1 (p ≫ l)
      (q ≫ IsCofiltered.minToLeft x.2 b₀)).trans ?_)
    · exact congrArg T.map (Prod.ext (Category.id_comp _) rfl)
    · exact congrArg T.map (Prod.ext (Category.id_comp _).symm rfl)
  rw [h₁, Category.assoc]
  change _ ≫ T.map (𝟙 x.1 ×ₘ IsCofiltered.minToLeft x.2 b₀) ≫ inv _ ≫ T.map _ = _
  rw [IsIso.hom_inv_id_assoc, ← T.map_comp]
  refine Eq.trans ?_ ((map_snd_eq T hT x.1 (q ≫ IsCofiltered.minToRight x.2 b₀) (p ≫ r)).trans ?_)
  · exact congrArg T.map (Prod.ext (Category.id_comp _) rfl)
  · exact congrArg T.map (Prod.ext (Category.id_comp _).symm rfl)

/-- A functor that inverts the morphisms of a cofiltered second variable only depends on the first
one. -/
def fstIso (b₀ : B) : T ≅ CategoryTheory.Prod.fst A B ⋙ CategoryTheory.Prod.sectL A b₀ ⋙ T :=
  NatIso.ofComponents (fstIsoApp T hT b₀) fun {x y} f => by
    let m := IsCofiltered.min x.2 b₀
    let l : m ⟶ x.2 := IsCofiltered.minToLeft _ _
    let r : m ⟶ b₀ := IsCofiltered.minToRight _ _
    have := hT x.1 l
    change T.map f ≫ (fstIsoApp T hT b₀ y).hom =
      (fstIsoApp T hT b₀ x).hom ≫ T.map (f.1 ×ₘ 𝟙 b₀)
    rw [← cancel_epi (T.map (𝟙 x.1 ×ₘ l)), reassoc_of% (fstIsoApp_hom T hT b₀ x l r),
      ← T.map_comp_assoc]
    have h : ((𝟙 x.1 ×ₘ l) ≫ f : (x.1, m) ⟶ (y.1, y.2)) =
        (f.1 ×ₘ 𝟙 m : (x.1, m) ⟶ (y.1, m)) ≫ (𝟙 y.1 ×ₘ (l ≫ f.2)) :=
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _).symm
    change T.map ((𝟙 x.1 ×ₘ l) ≫ f : (x.1, m) ⟶ (y.1, y.2)) ≫ _ = _
    rw [h, T.map_comp_assoc, fstIsoApp_hom T hT b₀ y (l ≫ f.2) r, ← T.map_comp]
    refine Eq.trans ?_ (T.map_comp _ _)
    exact congrArg T.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))

end Fst

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] (p : I → Prop) [DecidablePred p]

/-- The tuples from their parts inside and outside the property. -/
def joinVars : (∀ i : {i // p i}, C i.1) × (∀ i : {i // ¬ p i}, C i.1) ⥤ ∀ i, C i :=
  Functor.pi' fun i =>
    if h : p i then CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun i : {i // p i} => C i.1) ⟨i, h⟩
    else CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun i : {i // ¬ p i} => C i.1) ⟨i, h⟩

/-- The parts of a tuple inside and outside the property. -/
abbrev splitVars : (∀ i, C i) ⥤ (∀ i : {i // p i}, C i.1) × (∀ i : {i // ¬ p i}, C i.1) :=
  (Pi.comap C Subtype.val).prod' (Pi.comap C Subtype.val)

theorem joinVars_comap :
    joinVars (C := C) p ⋙ Pi.comap C (Subtype.val (p := p)) = CategoryTheory.Prod.fst _ _ :=
  Functor.pi_ext _ _ fun l => dif_pos l.2

theorem splitVars_joinVars : splitVars (C := C) p ⋙ joinVars p = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun i => ?_
  change splitVars (C := C) p ⋙ (if h : p i then _ else _) = _
  by_cases h : p i
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    rfl

/-- A joined morphism has at a variable with the property the component of its first part. -/
theorem joinVars_map_mem {i : I} (h : p i) (W : MorphismProperty (C i))
    {x y : (∀ i : {i // p i}, C i.1) × (∀ i : {i // ¬ p i}, C i.1)} (f : x ⟶ y)
    (hf : W (f.1 ⟨i, h⟩)) : W ((joinVars p).map f i) := by
  have key : ∀ G : (∀ i : {i // p i}, C i.1) × (∀ i : {i // ¬ p i}, C i.1) ⥤ C i,
      G = CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun i : {i // p i} => C i.1) ⟨i, h⟩ → W (G.map f) := by
    rintro _ rfl
    exact hf
  exact key _ (dif_pos h)

/-- Transformations between functors that see the variables in `p` are those of the functors of
these variables. -/
theorem existsUnique_natTrans_comap {E : Type u₁} [Category.{v₁} E]
    (hne : ∀ i, Nonempty (C i))
    (hspan : ∀ (i : I) (a b : C i), ∃ l : C i, Nonempty (l ⟶ a) ∧ Nonempty (l ⟶ b))
    {G G' : (∀ i : {i // p i}, C i.1) ⥤ E}
    (τ : Pi.comap C Subtype.val ⋙ G ⟶ Pi.comap C Subtype.val ⋙ G') :
    ∃! ν : G ⟶ G', ∀ x, ν.app ((Pi.comap C Subtype.val).obj x) = τ.app x := by
  let b₀ : ∀ i : {i // ¬ p i}, C i.1 := fun i => (hne i.1).some
  have hc : ∀ a b, (Pi.comap C Subtype.val).obj ((joinVars p).obj (a, b)) = a := fun a b =>
    Functor.congr_obj (joinVars_comap (C := C) p) (a, b)
  let t (a : ∀ i : {i // p i}, C i.1) (b : ∀ i : {i // ¬ p i}, C i.1) : G.obj a ⟶ G'.obj a :=
    eqToHom (congrArg G.obj (hc a b).symm) ≫ τ.app ((joinVars p).obj (a, b)) ≫
      eqToHom (congrArg G'.obj (hc a b))
  have hnat : ∀ {a a'} (u : a ⟶ a') {b b'} (v : b ⟶ b'),
      G.map u ≫ t a' b' = t a b ≫ G'.map u := fun {a a'} u {b b'} v => by
    have h := τ.naturality ((joinVars p).map (X := (a, b)) (Y := (a', b')) (u ×ₘ v))
    have e := Functor.congr_hom (joinVars_comap (C := C) p)
      (X := (a, b)) (Y := (a', b')) (u ×ₘ v)
    simp only [Functor.comp_map, CategoryTheory.Prod.fst_map] at h e
    rw [e] at h
    simp only [Functor.map_comp, eqToHom_map, Category.assoc] at h
    rw [← cancel_epi (eqToHom (congrArg G.obj (hc a b))),
      ← cancel_mono (eqToHom (congrArg G'.obj (hc a' b').symm))]
    simp only [t, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
    simpa using h
  have hind : ∀ a b, t a b = t a b₀ := fun a b => by
    choose l hl using fun i : {i // ¬ p i} => hspan i.1 (b i) (b₀ i)
    have h₁ := hnat (𝟙 a) (b := l) (b' := b) fun i => (hl i).1.some
    have h₂ := hnat (𝟙 a) (b := l) (b' := b₀) fun i => (hl i).2.some
    rw [G.map_id, G'.map_id, Category.id_comp, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm
  have hτ : ∀ x, t ((Pi.comap C Subtype.val).obj x) ((Pi.comap C Subtype.val).obj x) =
      τ.app x := fun x => by
    have hx : (joinVars p).obj ((splitVars p).obj x) = x :=
      Functor.congr_obj (splitVars_joinVars (C := C) p) x
    have key : ∀ y, (h : y = x) →
        eqToHom (congrArg (fun z => G.obj ((Pi.comap C Subtype.val).obj z)) h.symm) ≫ τ.app y ≫
          eqToHom (congrArg (fun z => G'.obj ((Pi.comap C Subtype.val).obj z)) h) = τ.app x := by
      rintro _ rfl
      simp
    exact key _ hx
  refine ⟨{ app := fun a => t a b₀, naturality := fun a a' u => hnat u (𝟙 b₀) }, fun x => ?_,
    fun ν hν => NatTrans.ext (funext fun a => ?_)⟩
  · exact (hind _ _).symm.trans (hτ x)
  · change ν.app a = t a b₀
    simp only [t]
    rw [← hν ((joinVars p).obj (a, b₀))]
    have key : ∀ a', (h : a' = a) →
        ν.app a = eqToHom (congrArg G.obj h.symm) ≫ ν.app a' ≫ eqToHom (congrArg G'.obj h) := by
      rintro _ rfl
      simp
    exact key _ (hc a b₀)

end FactorizationHomology.Bridge

end
