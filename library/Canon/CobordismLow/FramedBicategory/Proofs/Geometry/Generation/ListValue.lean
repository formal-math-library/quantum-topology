import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Induction
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Mates
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Values between lists of circles

Gluing of framed 1-bordisms cancels on either side when the lengths agree, so a composite of
circles of one length determines their list. A 2-cell between such composites is a value of a
pseudofunctor when, read through the values of the circles, it is an image. Values between lists
are closed under vertical composition and horizontal juxtaposition.

## Main definitions

* `CobordismLow.Generation.listHom`, `CobordismLow.Generation.listIso`: the value of a list.
* `CobordismLow.Generation.IsListValue`: the values between lists.

## Main results

* `CobordismLow.composeList_injective`.
* `CobordismLow.Generation.IsListValue.comp`, `CobordismLow.Generation.IsListValue.hcomp`.
* `CobordismLow.Generation.surjective_map₂_of_isListValue`.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- Gluing cancels: equal composites whose first factors have one length have equal factors. -/
theorem eq_and_eq_of_comp_eq {M M' : FramedBordism X Y} {N N' : FramedBordism Y Z}
    (h : M.comp N = M'.comp N') (hl : M.length = M'.length) : M = M' ∧ N = N' := by
  obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
  obtain ⟨δ', hδ', -, hY'⟩ := M'.exists_collar
  obtain ⟨ε, hε, hN, -⟩ := N.exists_collar
  obtain ⟨ε', hε', hN', -⟩ := N'.exists_collar
  refine ⟨FramedBordism.ext hl (eq_of_agreeOn_univ fun q _ ↦ ?_), FramedBordism.ext ?_
    (eq_of_agreeOn_univ fun q _ ↦ ?_)⟩
  · rcases le_or_gt q.2.1 M.length with ht | ht
    · have h1 := agreeOn_comp_of_le M N q ht
      have h2 := agreeOn_comp_of_le M' N' q (show q.2.1 ≤ M'.length from hl ▸ ht)
      rw [← h] at h2
      exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
    · have h1 := hY q (show M.length - δ < q.2.1 by linarith)
      have h2 := hY' q (show M'.length - δ' < q.2.1 by linarith)
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · have := congrArg FramedBordism.length h
    simp only [length_comp] at this
    linarith
  · rcases le_or_gt q.2.1 0 with ht | ht
    · have h1 := hN q (show q.2.1 < ε by linarith)
      have h2 := hN' q (show q.2.1 < ε' by linarith)
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · set a : SurfaceSpace := (0, (M.length, 0))
      have ha : a = (0, (M'.length, 0)) := by rw [← hl]
      have h1 := agreeOn_comp_of_gt M N (q + a) (show M.length < q.2.1 + M.length by linarith)
      have h2 := agreeOn_comp_of_gt M' N' (q + a)
        (show M'.length < q.2.1 + M.length by linarith)
      rw [← h] at h2
      have hT : ∀ S : FramedSurface, (q + a ∈ (S.translate 0 M.length).carrier ↔ q ∈ S.carrier) ∧
          (S.translate 0 M.length).frame (q + a) = S.frame q := fun S ↦ by
        refine ⟨?_, ?_⟩
        · change q + a - a ∈ S.carrier ↔ q ∈ S.carrier
          rw [add_sub_cancel_right]
        · change S.frame (q + a - a) = S.frame q
          rw [add_sub_cancel_right]
      rw [← hl] at h2
      exact ⟨((hT N.toSurface).1.symm.trans h1.1.symm).trans (h2.1.trans (hT N'.toSurface).1),
        ((hT N.toSurface).2.symm.trans h1.2.symm).trans (h2.2.trans (hT N'.toSurface).2)⟩

end FramedBordism

/-- Composites of distinct circles of one positive length determine their lists. -/
theorem composeList_injective {X : FramedPoints} {ι : Type*} {c : ι → FramedBordism X X}
    (hinj : Function.Injective c) {L : ℝ} (hL : 0 < L) (hlen : ∀ x, (c x).length = L) :
    Function.Injective (composeList c) := by
  have hpos : ∀ x l, composeList c (x :: l) ≠ FramedBordism.id X := fun x l h ↦ by
    have := congrArg FramedBordism.length h
    rw [composeList, FramedBordism.length_comp, hlen, FramedBordism.length_id] at this
    linarith [(composeList c l).length_nonneg]
  intro l
  induction l with
  | nil =>
    rintro (_ | ⟨y, l'⟩) h
    · rfl
    · exact absurd h.symm (hpos y l')
  | cons x l ih =>
    rintro (_ | ⟨y, l'⟩) h
    · exact absurd h (hpos x l)
    · obtain ⟨h1, h2⟩ := FramedBordism.eq_and_eq_of_comp_eq h ((hlen x).trans (hlen y).symm)
      rw [hinj h1, ih h2]

namespace Generation

universe w₁ w₂ v₁ v₂ u₁ u₂

section Hom

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {b : B} {ι : Type*}

/-- The composite of the members of a list. -/
def listHom (σ : ι → (b ⟶ b)) : List ι → (b ⟶ b)
  | [] => 𝟙 b
  | x :: l => σ x ≫ listHom σ l

/-- The composite of an appended list, where composition is strict. -/
theorem listHom_append [Bicategory.Strict B] (c : ι → (b ⟶ b)) (l l' : List ι) :
    listHom c (l ++ l') = listHom c l ≫ listHom c l' := by
  induction l with
  | nil => exact (Bicategory.Strict.id_comp _).symm
  | cons x l ih =>
    change c x ≫ listHom c (l ++ l') = _
    rw [ih, listHom, Bicategory.Strict.assoc]

end Hom

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict C] (F : Pseudofunctor B C) {u : B} {ι : Type*}
  (σ : ι → (u ⟶ u)) {c : ι → (F.obj u ⟶ F.obj u)} (e : ∀ x, F.map (σ x) ≅ c x)

/-- The image of the composite of a list is the composite of the images. -/
def listIso : ∀ l : List ι, F.map (listHom σ l) ≅ listHom c l
  | [] => F.mapId u
  | x :: l => F.mapComp (σ x) (listHom σ l) ≪≫ whiskerRightIso (e x) _ ≪≫
      whiskerLeftIso (c x) (listIso l)

/-- A cell between composites of lists which is an image, read through the values of the
members. -/
def IsListValue {P Q : F.obj u ⟶ F.obj u} (θ : P ⟶ Q) : Prop :=
  ∃ (l l' : List ι) (hP : P = listHom c l) (hQ : Q = listHom c l'),
    IsValue F ((listIso F σ e l).hom ≫ eqToHom hP.symm ≫ θ ≫ eqToHom hQ ≫
      (listIso F σ e l').inv)

variable {F σ e}

omit [Bicategory.Strict C] in
/-- A cell which is an image, read through the values of two lists, is a value between lists. -/
theorem isListValue_of_isValue {l l' : List ι} {θ : listHom c l ⟶ listHom c l'}
    (h : IsValue F ((listIso F σ e l).hom ≫ θ ≫ (listIso F σ e l').inv)) :
    IsListValue F σ e θ :=
  ⟨l, l', rfl, rfl, by simpa using h⟩

omit [Bicategory.Strict C] in
/-- Where composites determine their lists, a value between two lists is an image. -/
theorem IsListValue.isValue (hinj : Function.Injective (listHom c)) {l l' : List ι}
    {θ : listHom c l ⟶ listHom c l'} (h : IsListValue F σ e θ) :
    IsValue F ((listIso F σ e l).hom ≫ θ ≫ (listIso F σ e l').inv) := by
  obtain ⟨m, m', hP, hQ, hv⟩ := h
  obtain rfl := hinj hP
  obtain rfl := hinj hQ
  simpa using hv

omit [Bicategory.Strict C] in
/-- Values between lists compose vertically, where composites determine their lists. -/
theorem IsListValue.comp (hinj : Function.Injective (listHom c)) {P Q R : F.obj u ⟶ F.obj u}
    {θ : P ⟶ Q} {θ' : Q ⟶ R} (h : IsListValue F σ e θ) (h' : IsListValue F σ e θ') :
    IsListValue F σ e (θ ≫ θ') := by
  obtain ⟨l, m, rfl, hQ, hv⟩ := h
  obtain ⟨m', l', hQ', rfl, hv'⟩ := h'
  obtain rfl := hinj (hQ.symm.trans hQ')
  subst hQ
  refine ⟨l, l', rfl, rfl, ?_⟩
  convert hv.comp hv' using 1
  simp

/-- The value of an appended list is the composite of the values, up to a coherence. -/
theorem exists_listIso_append : ∀ l l' : List ι,
    ∃ φ : listHom σ (l ++ l') ≅ listHom σ l ≫ listHom σ l',
      F.map₂ φ.hom ≫ (F.mapComp _ _).hom ≫ (listIso F σ e l).hom ▷ F.map (listHom σ l') ≫
          listHom c l ◁ (listIso F σ e l').hom =
        (listIso F σ e (l ++ l')).hom ≫ eqToHom (listHom_append c l l')
  | [], l' => by
    refine ⟨(λ_ _).symm, ?_⟩
    simp [listIso, listHom, F.map₂_iso_inv, F.map₂_left_unitor, Strict.leftUnitor_eqToIso]
  | x :: l, l' => by
    obtain ⟨φ, hφ⟩ := exists_listIso_append l l'
    refine ⟨whiskerLeftIso (σ x) φ ≪≫ (α_ _ _ _).symm, ?_⟩
    have key := congrArg (fun t ↦ c x ◁ t) hφ
    simp only [Bicategory.whiskerLeft_comp] at key
    simp [F.map₂_whisker_left, F.map₂_associator, F.map₂_iso_inv, listIso, listHom]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, reassoc_of% key]
    simp [Strict.associator_eqToIso]

/-- Values between lists compose horizontally. -/
theorem IsListValue.hcomp {P P' Q Q' : F.obj u ⟶ F.obj u} {θ : P ⟶ P'} {θ' : Q ⟶ Q'}
    (h : IsListValue F σ e θ) (h' : IsListValue F σ e θ') :
    IsListValue F σ e (θ ▷ Q ≫ P' ◁ θ') := by
  obtain ⟨l, l', rfl, rfl, y, hy⟩ := h
  obtain ⟨m, m', rfl, rfl, z, hz⟩ := h'
  obtain ⟨φ, hφ⟩ := exists_listIso_append (F := F) (σ := σ) (e := e) l m
  obtain ⟨φ', hφ'⟩ := exists_listIso_append (F := F) (σ := σ) (e := e) l' m'
  refine ⟨l ++ m, l' ++ m', (listHom_append c l m).symm, (listHom_append c l' m').symm,
    φ.hom ≫ y ▷ _ ≫ _ ◁ z ≫ φ'.inv, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at hy hz
  have hinv : eqToHom (listHom_append c l' m').symm ≫ (listIso F σ e (l' ++ m')).inv =
      listHom c l' ◁ (listIso F σ e m').inv ≫ (listIso F σ e l').inv ▷ _ ≫
        (F.mapComp _ _).inv ≫ F.map₂ φ'.inv := by
    rw [← cancel_mono (listIso F σ e (l' ++ m')).hom,
      ← cancel_mono (eqToHom (listHom_append c l' m'))]
    simp [← hφ', ← F.map₂_comp_assoc]
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, hy, hz, hinv]
  rw [← reassoc_of% hφ]
  simp [whisker_exchange_assoc]

omit [Bicategory.Strict C] in
/-- Where every cell out of the identity into a composite of a list is a value between lists,
evaluation reaches every cell out of the identity into a 1-morphism isomorphic to such a
composite. -/
theorem surjective_map₂_of_isListValue (hinj : Function.Injective (listHom c))
    (hgen : ∀ (l : List ι) (θ : 𝟙 (F.obj u) ⟶ listHom c l), IsListValue F σ e θ) {x : u ⟶ u}
    {l : List ι} (i : x ≅ listHom σ l) :
    Function.Surjective (F.map₂ : (𝟙 u ⟶ x) → _) := fun θ ↦ by
  obtain ⟨y, hy⟩ := IsListValue.isValue hinj (l := [])
    (hgen l ((F.mapId u).inv ≫ θ ≫ F.map₂ i.hom ≫ (listIso F σ e l).hom))
  refine ⟨y ≫ i.inv, (F.map₂_comp y i.inv).trans ?_⟩
  rw [hy]
  simp [listIso, listHom]

/-- The list composite of framed circles is their composite. -/
theorem listHom_eq_composeList {X : FramedPoints} (c : ι → FramedBordism X X) (l : List ι) :
    listHom (B := FramedPoints) (b := X) c l = composeList c l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg ((c x).comp ·) ih

/-- Composites of distinct framed circles of one positive length determine their lists. -/
theorem listHom_injective {X : FramedPoints} {c : ι → FramedBordism X X}
    (hinj : Function.Injective c) {L : ℝ} (hL : 0 < L) (hlen : ∀ x, (c x).length = L) :
    Function.Injective (listHom (B := FramedPoints) (b := X) c) := fun l l' h ↦
  composeList_injective hinj hL hlen (by simpa only [listHom_eq_composeList] using h)

end Generation

end CobordismLow
