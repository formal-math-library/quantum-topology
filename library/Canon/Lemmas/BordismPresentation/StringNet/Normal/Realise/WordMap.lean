import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.BordismPresentation.StringNet.Words.Post
import Canon.Lemmas.StringNet.ListMap

/-!
# Tensor products of morphisms as morphisms inside a word

A tensor product of morphisms over a list, all of them identities of letters but one, is that one
applied inside the word of the letters.

## Main results

* `BordismPresentation.StringNets.listMap_map_heq`: the product over the images of the members.
* `BordismPresentation.StringNets.listMap_heq_id`: identities everywhere.
* `BordismPresentation.StringNets.listMap_eq_inWord`: one morphism inside.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w w' v u

variable {ι : Type w} {κ : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {oS oT : κ → C} {μ : ∀ a, oS a ⟶ oT a}

/-- A morphism inside a longer word on the left. -/
theorem inWord_cons (a : ι) {X Y : List ι} (U W : List ι) (f : listObj o X ⟶ listObj o Y) :
    inWord (L := (a :: U) ++ (X ++ W)) (L' := (a :: U) ++ (Y ++ W)) (a :: U) W rfl rfl f =
      o a ◁ inWord (L := U ++ (X ++ W)) (L' := U ++ (Y ++ W)) U W rfl rfl f := by
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    appIso_cons_hom, List.cons_append, appIso_cons_inv]
  monoidal

/-- A morphism on the first letter of a word. -/
theorem inWord_nil_letter {x y : ι} (W : List ι) (g : o x ⟶ o y) :
    inWord (X := [x]) (Y := [y]) (L := [] ++ ([x] ++ W)) (L' := [] ++ ([y] ++ W)) [] W rfl rfl
        ((ρ_ (o x)).hom ≫ g ≫ (ρ_ (o y)).inv) = g ▷ listObj o W := by
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    onLeft, appIso_nil_hom, appIso_nil_inv, List.nil_append, List.cons_append, appIso_cons_hom,
    appIso_cons_inv]
  monoidal

/-- The product over a list of letters is the product over their word. -/
theorem listObj_map_eq {s : κ → ι} {l : List κ} (h : ∀ a ∈ l, oS a = o (s a)) :
    listObj oS l = listObj o (l.map s) :=
  listObj_eq_of_map_eq (by rw [List.map_map]; exact List.map_congr_left h)

/-- Tensor products over a list and over the list of the images of its members. -/
theorem listMap_map_heq {oS' oT' : ι → C} {μ' : ∀ a, oS' a ⟶ oT' a} {s : κ → ι} :
    ∀ {l : List κ} (_ : ∀ a ∈ l, oS a = oS' (s a) ∧ oT a = oT' (s a) ∧ HEq (μ a) (μ' (s a))),
      HEq (listMap μ l) (listMap μ' (l.map s))
  | [], _ => HEq.rfl
  | a :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h a List.mem_cons_self
    have hl := fun b hb => h b (List.mem_cons_of_mem a hb)
    exact MonoidalCategory.tensorHom_heq h1 h2 (listObj_map_eq fun b hb => (hl b hb).1)
      (listObj_map_eq fun b hb => (hl b hb).2.1) h3 (listMap_map_heq hl)

/-- Tensor products over a list and over the list of the images of its members after one
morphism. -/
theorem comp_listMap_map {oS' oT' : ι → C} {μ' : ∀ a, oS' a ⟶ oT' a} {s : κ → ι} {l : List κ}
    (h : ∀ a ∈ l, oS a = oS' (s a) ∧ oT a = oT' (s a) ∧ HEq (μ a) (μ' (s a))) {A B : C}
    (x : A ⟶ listObj oS l) (p : listObj oS l = listObj oS' (l.map s))
    (q : listObj oT' (l.map s) = B) (r : listObj oT l = B) :
    (x ≫ eqToHom p) ≫ listMap μ' (l.map s) ≫ eqToHom q = (x ≫ listMap μ l) ≫ eqToHom r := by
  rw [(conj_eqToHom_iff_heq' _ _ p (listObj_map_eq fun a ha => (h a ha).2.1).symm).2
    (listMap_map_heq h)]
  simp

/-- **A tensor product of identities of letters is the identity of their word.** -/
theorem listMap_heq_id {s : κ → ι} {l : List κ}
    (h : ∀ a ∈ l, oS a = o (s a) ∧ oT a = o (s a) ∧ HEq (μ a) (𝟙 (o (s a)))) :
    HEq (listMap μ l) (𝟙 (listObj o (l.map s))) :=
  (listMap_map_heq (μ' := fun a => 𝟙 (o a)) h).trans (heq_of_eq (listMap_id _))

/-- A tensor product of morphisms with one of them inside a word. -/
theorem listMap_heq_inWord {s : κ → ι} {d : κ} {x y : ι} (g : o x ⟶ o y) (hx : oS d = o x)
    (hy : oT d = o y) (hd : HEq (μ d) g) {l₂ : List κ} : ∀ {l₁ : List κ}
    (_ : ∀ a ∈ l₁ ++ l₂, oS a = o (s a) ∧ oT a = o (s a) ∧ HEq (μ a) (𝟙 (o (s a)))),
    listObj oS (l₁ ++ d :: l₂) = listObj o (l₁.map s ++ ([x] ++ l₂.map s)) ∧
      listObj oT (l₁ ++ d :: l₂) = listObj o (l₁.map s ++ ([y] ++ l₂.map s)) ∧
      HEq (listMap μ (l₁ ++ d :: l₂))
        (inWord (L := l₁.map s ++ ([x] ++ l₂.map s)) (L' := l₁.map s ++ ([y] ++ l₂.map s))
          (l₁.map s) (l₂.map s) rfl rfl ((ρ_ (o x)).hom ≫ g ≫ (ρ_ (o y)).inv))
  | [], h => by
    have eS := listObj_map_eq (o := o) (s := s) (l := l₂) fun b hb => (h b hb).1
    have eT := listObj_map_eq (o := o) (s := s) (l := l₂) fun b hb => (h b hb).2.1
    refine ⟨congrArg₂ (· ⊗ ·) hx eS, congrArg₂ (· ⊗ ·) hy eT, ?_⟩
    exact (MonoidalCategory.tensorHom_heq hx hy eS eT hd (listMap_heq_id h)).trans
      (heq_of_eq ((tensorHom_id _ _).trans (inWord_nil_letter _ g).symm))
  | a :: l₁, h => by
    obtain ⟨h1, h2, h3⟩ := h a List.mem_cons_self
    obtain ⟨eS, eT, e⟩ := listMap_heq_inWord g hx hy hd (l₁ := l₁) fun b hb =>
      h b (List.mem_cons_of_mem a hb)
    refine ⟨congrArg₂ (· ⊗ ·) h1 eS, congrArg₂ (· ⊗ ·) h2 eT, ?_⟩
    exact (MonoidalCategory.tensorHom_heq h1 h2 eS eT h3 e).trans
      (heq_of_eq ((id_tensorHom _ _).trans (inWord_cons _ _ _ _).symm))

/-- **One morphism of a tensor product applied inside the word.** -/
theorem listMap_eq_inWord {s : κ → ι} {d : κ} {x y : ι} (g : o x ⟶ o y) (hx : oS d = o x)
    (hy : oT d = o y) (hd : HEq (μ d) g) {l l₁ l₂ : List κ} (hl : l = l₁ ++ d :: l₂)
    (h : ∀ a ∈ l₁ ++ l₂, oS a = o (s a) ∧ oT a = o (s a) ∧ HEq (μ a) (𝟙 (o (s a))))
    {L L' U W : List ι} (hU : U = l₁.map s) (hW : W = l₂.map s) (k : L = U ++ ([x] ++ W))
    (k' : L' = U ++ ([y] ++ W)) (hA : listObj o L = listObj oS l)
    (hB : listObj oT l = listObj o L') :
    eqToHom hA ≫ listMap μ l ≫ eqToHom hB =
      inWord U W k k' ((ρ_ (o x)).hom ≫ g ≫ (ρ_ (o y)).inv) := by
  subst hU hW k k' hl
  exact ((conj_eqToHom_iff_heq' _ _ _ _).2 (listMap_heq_inWord g hx hy hd h).2.2.symm).symm

end BordismPresentation.StringNets
