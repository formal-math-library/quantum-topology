/-
Characters of 2-categories given by generators and relations.
-/
import Canon.Bicategory.Presented
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Characters of presented 2-categories

A rank-one model of a presented 2-category `PresentedBicategory k act reg dom cod R` is given by
a set `S` of objects (the support) and a scalar `val g` for every generating 2-morphism. A word
is supported at the base object `a` when all the objects it passes through lie in `S`. A layer
between supported words is sent to the scalar of its generator and every other layer to zero;
this extends to an algebra map `charHom` from the free algebra on the layers to `k`.

* `PresentedBicategory.charHom_eq_zero_of_mem_ideal`: if the scalars satisfy every given
  relation between supported words, then `charHom` vanishes on all relations between supported
  words. The interchange law holds automatically.
* `PresentedBicategory.character`: the resulting linear forms on the 2-morphisms, which are
  multiplicative for vertical composition and unchanged by whiskering inside the support.
* `PresentedBicategory.monomialCoeff`: the coefficient of a list of layers in an element of the
  free algebra; it vanishes on the spans of diagrams between two words unless the list is a
  diagram between them, so a single layer that is not a diagram is not a span of diagrams
  (`PresentedBicategory.isDiag_of_ι_mem_cells`).
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

section Supported

variable (act : L → X → X) (S : Set X)

/-- A word is supported in `S` at the base object `a` when `a` and all the objects obtained by
letting the letters of the word act one after the other lie in `S`. -/
def Supported (a : X) : List L → Prop
  | [] => a ∈ S
  | l :: w => wordAct act (l :: w) a ∈ S ∧ Supported a w

variable {act S}

/-- The empty word is supported at `a` exactly when `a` lies in the support. -/
@[simp]
theorem supported_nil {a : X} : Supported act S a [] ↔ a ∈ S := Iff.rfl

/-- A word with a first letter is supported when its target lies in the support and the rest
of the word is supported. -/
@[simp]
theorem supported_cons {a : X} {l : L} {w : List L} :
    Supported act S a (l :: w) ↔ wordAct act (l :: w) a ∈ S ∧ Supported act S a w := Iff.rfl

/-- The target of a supported word lies in the support. -/
theorem Supported.wordAct_mem {a : X} {w : List L} (h : Supported act S a w) :
    wordAct act w a ∈ S := by
  cases w with
  | nil => exact h
  | cons l w => exact h.1

/-- The base object of a supported word lies in the support. -/
theorem Supported.base_mem {a : X} {w : List L} (h : Supported act S a w) : a ∈ S := by
  induction w with
  | nil => exact h
  | cons l w ih => exact ih h.2

/-- A concatenation `u ++ w` is supported at `a` exactly when `w` is supported at `a` and `u`
is supported at the target of `w`. -/
theorem supported_append {a : X} {u w : List L} :
    Supported act S a (u ++ w) ↔
      Supported act S a w ∧ Supported act S (wordAct act w a) u := by
  induction u with
  | nil => exact ⟨fun h => ⟨h, h.wordAct_mem⟩, fun h => h.1⟩
  | cons l u ih =>
    rw [List.cons_append, supported_cons, ih, supported_cons, ← List.cons_append, wordAct_append]
    tauto

/-- For two words with the same target, standing between the same words `u` and `v`, if the
first is supported in its context then the second is supported in its context exactly when it
is supported on its own. -/
theorem supported_context_iff {a : X} {u v w w' : List L}
    (hw : wordAct act w (wordAct act v a) = wordAct act w' (wordAct act v a))
    (h : Supported act S a (u ++ w ++ v)) :
    Supported act S a (u ++ w' ++ v) ↔ Supported act S (wordAct act v a) w' := by
  rw [List.append_assoc, supported_append, supported_append, wordAct_append] at h ⊢
  rw [← hw]
  tauto

/-- A word supported in a context is supported on its own. -/
theorem Supported.of_context {a : X} {u v w : List L} (h : Supported act S a (u ++ w ++ v)) :
    Supported act S (wordAct act v a) w := by
  rw [List.append_assoc, supported_append, supported_append] at h
  exact h.1.2

/-- Every word is supported in the set of all objects. -/
theorem supported_univ (a : X) (w : List L) : Supported act Set.univ a w := by
  induction w with
  | nil => exact Set.mem_univ _
  | cons l w ih => exact ⟨Set.mem_univ _, ih⟩

end Supported

section CharHom

variable {k : Type u₄} [CommRing k] (act : L → X → X) (dom cod : G → List L) (S : Set X)
  (val : G → k)

open Classical in
/-- The scalar of a layer seen from the base object `a`: the scalar of its generator if the
words at which the layer starts and ends are both supported, and zero otherwise. -/
noncomputable def layerVal (a : X) (l : Layer L G) : k :=
  if Supported act S a (l.1 ++ dom l.2.1 ++ l.2.2) ∧ Supported act S a (l.1 ++ cod l.2.1 ++ l.2.2)
  then val l.2.1 else 0

/-- The algebra map from the free algebra on the layers to `k` that sends a layer to its
scalar `layerVal`. -/
noncomputable def charHom (a : X) : PreCell k L G →ₐ[k] k :=
  FreeAlgebra.lift k (layerVal act dom cod S val a)

variable {act dom cod S val}

/-- The value of `charHom` on a layer. -/
@[simp]
theorem charHom_ι (a : X) (l : Layer L G) :
    charHom act dom cod S val a (FreeAlgebra.ι k l) = layerVal act dom cod S val a l := by
  simp [charHom]

variable {reg : G → X}

/-- A diagram that starts at an unsupported word and ends at a supported word has value
zero. -/
theorem charHom_prod_eq_zero_of_not_supported_left {a : X} {x y : List L}
    {d : List (Layer L G)} (hd : IsDiag act reg dom cod a x y d) (hx : ¬ Supported act S a x)
    (hy : Supported act S a y) :
    charHom act dom cod S val a (d.map (FreeAlgebra.ι k)).prod = 0 := by
  cases d with
  | nil => exact absurd (isDiag_nil_iff.1 hd ▸ hy) hx
  | cons l d =>
    obtain ⟨-, -, rfl, -⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, map_mul, charHom_ι, layerVal, if_neg (fun h => hx h.1),
      zero_mul]

/-- A diagram that starts at a supported word and ends at an unsupported word has value
zero. -/
theorem charHom_prod_eq_zero_of_not_supported_right {a : X} {x y : List L}
    {d : List (Layer L G)} (hd : IsDiag act reg dom cod a x y d) (hx : Supported act S a x)
    (hy : ¬ Supported act S a y) :
    charHom act dom cod S val a (d.map (FreeAlgebra.ι k)).prod = 0 := by
  induction d generalizing x with
  | nil => exact absurd (isDiag_nil_iff.1 hd ▸ hx) hy
  | cons l d ih =>
    obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, map_mul, charHom_ι]
    by_cases hz : Supported act S a (l.1 ++ cod l.2.1 ++ l.2.2)
    · rw [ih hd' hz, mul_zero]
    · rw [layerVal, if_neg (fun h => hz h.2), zero_mul]

/-- A span of diagrams from an unsupported word to a supported word has value zero. -/
theorem charHom_eq_zero_of_not_supported_left {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (hx : ¬ Supported act S a x)
    (hy : Supported act S a y) : charHom act dom cod S val a m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact charHom_prod_eq_zero_of_not_supported_left hd hx hy
  | zero => exact map_zero _
  | add m n _ _ ihm ihn => rw [map_add, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, ihm, smul_zero]

/-- A span of diagrams from a supported word to an unsupported word has value zero. -/
theorem charHom_eq_zero_of_not_supported_right {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (hx : Supported act S a x)
    (hy : ¬ Supported act S a y) : charHom act dom cod S val a m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact charHom_prod_eq_zero_of_not_supported_right hd hx hy
  | zero => exact map_zero _
  | add m n _ _ ihm ihn => rw [map_add, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, ihm, smul_zero]

/-- The two words of a layer of a diagram have the same target. -/
theorem wordAct_layer_eq {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    (h2 : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1)) :
    wordAct act (l.1 ++ dom l.2.1 ++ l.2.2) a = wordAct act (l.1 ++ cod l.2.1 ++ l.2.2) a := by
  rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, ← h1, h2]

/-- Writing words around a diagram that is supported in this context does not change its
value. -/
theorem charHom_whisk_prod {a : X} (u v : List L) {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod (wordAct act v a) x y d)
    (hx : Supported act S a (u ++ x ++ v)) :
    charHom act dom cod S val a (whisk k u v (d.map (FreeAlgebra.ι k)).prod) =
      charHom act dom cod S val (wordAct act v a) (d.map (FreeAlgebra.ι k)).prod := by
  induction d generalizing x with
  | nil => simp
  | cons l d ih =>
    obtain ⟨h1, h2, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    have hw := wordAct_layer_eq h1 h2
    have hiff := supported_context_iff (S := S) (u := u) hw hx
    have e1 : (u ++ l.1) ++ dom l.2.1 ++ (l.2.2 ++ v) = u ++ (l.1 ++ dom l.2.1 ++ l.2.2) ++ v := by
      simp
    have e2 : (u ++ l.1) ++ cod l.2.1 ++ (l.2.2 ++ v) = u ++ (l.1 ++ cod l.2.1 ++ l.2.2) ++ v := by
      simp
    rw [List.map_cons, List.prod_cons, map_mul, map_mul, map_mul, whisk_ι, charHom_ι, charHom_ι]
    simp only [layerVal]
    rw [e1, e2]
    by_cases hz : Supported act S (wordAct act v a) (l.1 ++ cod l.2.1 ++ l.2.2)
    · rw [if_pos ⟨hx, hiff.2 hz⟩, if_pos ⟨hx.of_context, hz⟩, ih hd' (hiff.2 hz)]
    · rw [if_neg (fun h => hz (hiff.1 h.2)), if_neg (fun h => hz h.2), zero_mul, zero_mul]

/-- Writing words around a span of diagrams that is supported in this context does not change
its value. -/
theorem charHom_whisk {a : X} (u v : List L) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod (wordAct act v a) x y)
    (hx : Supported act S a (u ++ x ++ v)) :
    charHom act dom cod S val a (whisk k u v m) =
      charHom act dom cod S val (wordAct act v a) m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact charHom_whisk_prod u v hd hx
  | zero => simp
  | add m n _ _ ihm ihn => rw [map_add, map_add, map_add, ihm, ihn]
  | smul c m _ ihm => rw [map_smul, map_smul, map_smul, ihm]

/-- The interchange elements between supported words have value zero. -/
theorem charHom_exch {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) (hx : Supported act S a x)
    (hy : Supported act S a y) : charHom act dom cod S val a ρ = 0 := by
  obtain ⟨p, g, q, g', r, h1, -, rfl⟩ := hρ
  simp only [isDiag_cons_iff, isDiag_nil_iff] at h1
  obtain ⟨-, -, rfl, hr, hg', -, rfl⟩ := h1
  have ht : wordAct act (dom g' ++ r) a = wordAct act (cod g' ++ r) a := by
    rw [wordAct_append, wordAct_append, ← hr, hg']
  have ex : p ++ dom g ++ (q ++ dom g' ++ r) = (p ++ dom g ++ q) ++ (dom g' ++ r) := by simp
  have ey : p ++ cod g ++ q ++ cod g' ++ r = (p ++ cod g ++ q) ++ (cod g' ++ r) := by simp
  rw [ex, supported_append] at hx
  rw [ey, supported_append, ← ht] at hy
  have m1 : Supported act S a (p ++ cod g ++ q ++ dom g' ++ r) := by
    have e : p ++ cod g ++ q ++ dom g' ++ r = (p ++ cod g ++ q) ++ (dom g' ++ r) := by simp
    rw [e, supported_append]
    exact ⟨hx.1, hy.2⟩
  have m2 : Supported act S a (p ++ dom g ++ q ++ cod g' ++ r) := by
    have e : p ++ dom g ++ q ++ cod g' ++ r = (p ++ dom g ++ q) ++ (cod g' ++ r) := by simp
    rw [e, supported_append, ← ht]
    exact ⟨hy.1, hx.2⟩
  have x1 : Supported act S a (p ++ dom g ++ q ++ dom g' ++ r) := by
    have e : p ++ dom g ++ q ++ dom g' ++ r = (p ++ dom g ++ q) ++ (dom g' ++ r) := by simp
    rw [e, supported_append]
    exact hx
  have y1 : Supported act S a (p ++ cod g ++ q ++ cod g' ++ r) := by
    rw [ey, supported_append, ← ht]
    exact hy
  simp only [map_sub, map_mul, charHom_ι, layerVal, ← List.append_assoc, x1, y1, m1, m2,
    and_self, if_true]
  ring

variable {R : X → List L → List L → Set (PreCell k L G)}

/-- If the scalars of a rank-one model satisfy every given relation between supported words,
then `charHom` vanishes on all relations between supported words. -/
theorem charHom_eq_zero_of_mem_ideal
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
      Supported act S b y → charHom act dom cod S val b ρ = 0)
    {a : X} {x y : List L} (hx : Supported act S a x) (hy : Supported act S a y)
    {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y) :
    charHom act dom cod S val a m = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul]
    by_cases hx' : Supported act S a (u ++ x' ++ v)
    · by_cases hy' : Supported act S a (u ++ y' ++ v)
      · rw [charHom_whisk u v hρc hx']
        have h0 : charHom act dom cod S val (wordAct act v a) ρ = 0 := by
          rcases hρ with hρ | hρ
          · exact hR _ _ _ _ hρ hρc hx'.of_context hy'.of_context
          · exact charHom_exch hρ hx'.of_context hy'.of_context
        rw [h0, mul_zero, zero_mul]
      · rw [charHom_eq_zero_of_not_supported_left hβ hy' hy, mul_zero]
    · rw [charHom_eq_zero_of_not_supported_right hα hx hx', zero_mul, zero_mul]
  | zero => exact map_zero _
  | add m n _ _ ihm ihn => rw [map_add, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, ihm, smul_zero]

end CharHom

section Character

open Bicategory

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {S : Set X} {val : G → k}

/-- The linear form on the 2-morphisms between two words induced by a linear form on the spans
of diagrams that vanishes on the relations. -/
def Hom₂.lift {a : X} {x y : List L} (φ : PreCell k L G →ₗ[k] k)
    (hφ : ∀ m ∈ ideal k act reg dom cod R a x y, φ m = 0) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] k :=
  Submodule.liftQ _ (φ.comp (cells k act reg dom cod a x y).subtype) (fun m hm => hφ m hm)

/-- The induced linear form sends the class of a span of diagrams to its value. -/
theorem Hom₂.lift_mk {a : X} {x y : List L} (φ : PreCell k L G →ₗ[k] k)
    (hφ : ∀ m ∈ ideal k act reg dom cod R a x y, φ m = 0) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    Hom₂.lift φ hφ (Hom₂.mk R m hm) = φ m :=
  rfl

open Classical in
/-- The linear form on the 2-morphisms between two 1-morphisms given by a rank-one model whose
scalars satisfy the relations: the class of a span of diagrams between supported words is sent
to its value `charHom`, and the form is zero when one of the two words is not supported. -/
noncomputable def character
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
      Supported act S b y → charHom act dom cod S val b ρ = 0)
    {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] k :=
  if h : Supported act S a.as f.1 ∧ Supported act S a.as g.1 then
    Hom₂.lift (charHom act dom cod S val a.as).toLinearMap
      (fun _ hm => charHom_eq_zero_of_mem_ideal hR h.1 h.2 hm)
  else 0

variable (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
  Supported act S b y → charHom act dom cod S val b ρ = 0)
  {a b c : PresentedBicategory k act reg dom cod R}

/-- The value of the character on the class of a span of diagrams between supported words. -/
theorem character_cell {f g : a ⟶ b} (hf : Supported act S a.as f.1)
    (hg : Supported act S a.as g.1) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    character hR f g (cell f g m hm) = charHom act dom cod S val a.as m := by
  rw [character, dif_pos ⟨hf, hg⟩]
  rfl

/-- The value of the character on the class of a single layer between supported words is the
scalar of its generator. -/
theorem character_cell_ι {f g : a ⟶ b} (hf : Supported act S a.as f.1)
    (hg : Supported act S a.as g.1) {l : Layer L G}
    (hl : IsDiag act reg dom cod a.as f.1 g.1 [l]) :
    character hR f g (cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl)) = val l.2.1 := by
  obtain ⟨-, -, h1, h2⟩ := hl
  rw [character_cell hR hf hg, charHom_ι, layerVal, if_pos]
  exact ⟨h1 ▸ hf, (isDiag_nil_iff.1 h2) ▸ hg⟩

/-- The character is zero between 1-morphisms that are not both supported. -/
theorem character_eq_zero {f g : a ⟶ b}
    (h : ¬ (Supported act S a.as f.1 ∧ Supported act S a.as g.1)) (η : f ⟶ g) :
    character hR f g η = 0 := by
  rw [character, dif_neg h]
  rfl

/-- The character of the identity of a supported 1-morphism is one. -/
theorem character_id {f : a ⟶ b} (hf : Supported act S a.as f.1) :
    character hR f f (𝟙 f) = 1 := by
  rw [id_eq_cell, character_cell hR hf hf, map_one]

/-- The character is multiplicative for vertical composition. -/
theorem character_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    character hR f h (η ≫ θ) = character hR f g η * character hR g h θ := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  rw [cell_comp_cell]
  by_cases hf : Supported act S a.as f.1
  · by_cases hh : Supported act S a.as h.1
    · rw [character_cell hR hf hh, map_mul]
      by_cases hg : Supported act S a.as g.1
      · rw [character_cell hR hf hg, character_cell hR hg hh]
      · rw [charHom_eq_zero_of_not_supported_right hm hf hg, zero_mul,
          character_eq_zero hR (fun h => hg h.2), zero_mul]
    · rw [character_eq_zero hR (fun h => hh h.2),
        character_eq_zero hR (fun h => hh h.2) (cell g h n hn), mul_zero]
  · rw [character_eq_zero hR (fun h => hf h.1),
      character_eq_zero hR (fun h => hf h.1) (cell f g m hm), zero_mul]

/-- Whiskering on the left by a 1-morphism does not change the character, as long as the
composites are supported. -/
theorem character_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h)
    (hg : Supported act S a.as (f ≫ g).1) (hh : Supported act S a.as (f ≫ h).1) :
    character hR (f ≫ g) (f ≫ h) (f ◁ η) = character hR g h η := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  have hb : wordAct act f.1 a.as = b.as := f.2
  have hg' : Supported act S b.as g.1 := by
    have h1 := hg
    rw [comp_val, supported_append, hb] at h1
    exact h1.2
  have hh' : Supported act S b.as h.1 := by
    have h1 := hh
    rw [comp_val, supported_append, hb] at h1
    exact h1.2
  rw [whiskerLeft_cell, character_cell hR hg hh, character_cell hR hg' hh']
  have key := charHom_whisk (S := S) (val := val) (a := a.as) [] f.1 (x := g.1) (y := h.1)
    (m := m) (by rw [hb]; exact hm) (by simpa using hg)
  rw [hb] at key
  exact key

end Character

section Monomial

variable (k : Type u₄) [CommRing k]

/-- The coefficient of the monomial `w`, a list of layers, in an element of the free algebra on
the layers. -/
noncomputable def monomialCoeff (w : List (Layer L G)) : PreCell k L G →ₗ[k] k :=
  (Finsupp.lapply (FreeMonoid.ofList w)).comp
    ((MonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)).toLinearMap)

variable {k}

open Classical in
/-- The coefficient of the monomial `w` in the monomial `d` is one if `d = w` and zero
otherwise. -/
theorem monomialCoeff_prod (w d : List (Layer L G)) :
    monomialCoeff k w (d.map (FreeAlgebra.ι k)).prod = if d = w then 1 else 0 := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)
      (d.map (FreeAlgebra.ι k)).prod = MonoidAlgebra.single (FreeMonoid.ofList d) 1 := by
    induction d with
    | nil => simp [MonoidAlgebra.one_def]
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp only [monomialCoeff, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h,
    LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lapply_apply, Finsupp.single_apply]
  congr 1

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}

/-- The coefficient of a list of layers that is not a diagram from `x` to `y` vanishes on the
spans of diagrams from `x` to `y`. -/
theorem monomialCoeff_eq_zero_of_mem_cells {a : X} {x y : List L} {w : List (Layer L G)}
    (hw : ¬ IsDiag act reg dom cod a x y w) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) : monomialCoeff k w m = 0 := by
  classical
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [monomialCoeff_prod, if_neg]
    rintro rfl
    exact hw hd
  | zero => exact map_zero _
  | add m n _ _ ihm ihn => rw [map_add, ihm, ihn, add_zero]
  | smul c m _ ihm => rw [map_smul, ihm, smul_zero]

/-- Over a non-trivial ring, a single layer is a span of diagrams from `x` to `y` only if it is
a diagram from `x` to `y`. -/
theorem isDiag_of_ι_mem_cells [Nontrivial k] {a : X} {x y : List L} {l : Layer L G}
    (h : FreeAlgebra.ι k l ∈ cells k act reg dom cod a x y) :
    IsDiag act reg dom cod a x y [l] := by
  classical
  by_contra hl
  have h0 := monomialCoeff_eq_zero_of_mem_cells hl h
  have h1 := monomialCoeff_prod (k := k) [l] [l]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true] at h1
  rw [h1] at h0
  exact one_ne_zero h0

end Monomial

end PresentedBicategory
