import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Presentation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# 2-morphisms made of a counit

Let `Φ : B → S` be a pseudofunctor, and `l ⊣ r` an adjunction between values of `Φ` whose unit is a
value of `Φ`; its counit `c` need not be one. We study the 2-morphisms of `S` that are composed of
`x ◁ c ▷ y` and of values of `Φ` (`IsCell`). Such a counit can be moved across a 1-morphism, and the
composite of two of them is the counit of the composite adjunction. As long as the 1-morphisms have
no automorphisms, a 2-morphism of this kind is determined by `x`, `c` and `y`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace ComplementaryLemmas.TriDiagram

/-- If two squares correspond to each other under the units of two adjunctions, they do so under the
counits. -/
theorem mate_counit {S : Type u₂} [Bicategory.{w₂, v₂} S] {a b c d : S} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) {g : a ⟶ c} {h : b ⟶ d}
    {σ : g ≫ l₂ ⟶ l₁ ≫ h} {β : r₁ ≫ g ⟶ h ≫ r₂}
    (e : adj₁.homEquiv₁.symm β = adj₂.homEquiv₂ σ ≫ (α_ _ _ _).hom) :
    β ▷ l₂ ≫ (α_ _ _ _).hom ≫ h ◁ adj₂.counit ≫ (ρ_ _).hom =
      (α_ _ _ _).hom ≫ r₁ ◁ σ ≫ (α_ _ _ _).inv ≫ adj₁.counit ▷ h ≫ (λ_ _).hom := by
  rw [← Adjunction.homEquiv₂_symm_apply, Equiv.symm_apply_eq, ← (mateEquiv_eq_iff _ _ _ _).2 e,
    mateEquiv_apply', Adjunction.homEquiv₂_apply]
  bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {S : Type u₂} [Bicategory.{w₂, v₂} S] (Φ : B ⥤ᵖ S)

open Presentation

/-- `θ : u ⟶ v` is, up to values of `Φ`, the 2-morphism `x ◁ c ▷ y`. -/
def IsCell {a b p : B} {z : Φ.obj p ⟶ Φ.obj p} [Presentation Φ z] (c : z ⟶ 𝟙 (Φ.obj p))
    (x : Φ.obj a ⟶ Φ.obj p) (y : Φ.obj p ⟶ Φ.obj b) [Presentation Φ x] [Presentation Φ y]
    {u v : Φ.obj a ⟶ Φ.obj b} [Presentation Φ u] [Presentation Φ v] (θ : u ⟶ v) : Prop :=
  ∃ (i : u ⟶ x ≫ z ≫ y) (j : x ≫ 𝟙 _ ≫ y ⟶ v), IsImage Φ i ∧ IsImage Φ j ∧
    i ≫ x ◁ c ▷ y ≫ j = θ

namespace IsCell

variable {Φ} {a b p : B} {z : Φ.obj p ⟶ Φ.obj p} [Presentation Φ z] {c : z ⟶ 𝟙 (Φ.obj p)}
  {x : Φ.obj a ⟶ Φ.obj p} {y : Φ.obj p ⟶ Φ.obj b} [Presentation Φ x] [Presentation Φ y]
  {u v : Φ.obj a ⟶ Φ.obj b} [Presentation Φ u] [Presentation Φ v] {θ : u ⟶ v}

/-- Constructor. -/
theorem mk' {i : u ⟶ x ≫ z ≫ y} [IsImage Φ i] {j : x ≫ 𝟙 _ ≫ y ⟶ v} [IsImage Φ j]
    (h : i ≫ x ◁ c ▷ y ≫ j = θ) : IsCell Φ c x y θ := ⟨i, j, ‹_›, ‹_›, h⟩

/-- If the counit is itself a value of `Φ`, everything made of it is one. -/
theorem isImage [IsImage Φ c] (h : IsCell Φ c x y θ) : IsImage Φ θ := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  infer_instance

variable [∀ a b : B, IsGroupoid (a ⟶ b)]

/-- Left whiskering. -/
theorem whiskerLeft (h : IsCell Φ c x y θ) {q : B} (t : Φ.obj q ⟶ Φ.obj a) [Presentation Φ t] :
    IsCell Φ c (t ≫ x) y (t ◁ θ) := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  exact mk' (i := t ◁ i ≫ (α_ _ _ _).inv) (j := (α_ _ _ _).hom ≫ t ◁ j) (by bicategory)

/-- Right whiskering. -/
theorem whiskerRight (h : IsCell Φ c x y θ) {q : B} (t : Φ.obj b ⟶ Φ.obj q) [Presentation Φ t] :
    IsCell Φ c x (y ≫ t) (θ ▷ t) := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  exact mk' (i := i ▷ t ≫ (α_ _ _ _).hom ≫ x ◁ (α_ _ _ _).hom)
    (j := x ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ j ▷ t) (by bicategory)

omit [∀ a b : B, IsGroupoid (a ⟶ b)] in
/-- Precomposition with a value of `Φ`. -/
theorem comp_left (h : IsCell Φ c x y θ) {u' : Φ.obj a ⟶ Φ.obj b} [Presentation Φ u'] (i : u' ⟶ u)
    [IsImage Φ i] : IsCell Φ c x y (i ≫ θ) := by
  obtain ⟨i', j, _, _, rfl⟩ := h
  exact mk' (i := i ≫ i') (j := j) (Category.assoc _ _ _)

omit [∀ a b : B, IsGroupoid (a ⟶ b)] in
/-- Postcomposition with a value of `Φ`. -/
theorem comp_right (h : IsCell Φ c x y θ) {v' : Φ.obj a ⟶ Φ.obj b} [Presentation Φ v'] (j : v ⟶ v')
    [IsImage Φ j] : IsCell Φ c x y (θ ≫ j) := by
  obtain ⟨i, j', _, _, rfl⟩ := h
  exact mk' (i := i) (j := j' ≫ j) (by simp only [Category.assoc])

/-- Replacing `x` by an isomorphic 1-morphism. -/
theorem congr_left (h : IsCell Φ c x y θ) {x' : Φ.obj a ⟶ Φ.obj p} [Presentation Φ x']
    (s : hom Φ x ⟶ hom Φ x') : IsCell Φ c x' y θ := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  obtain ⟨s, _, _⟩ := IsImage.exists_iso_of_hom Φ s
  refine mk' (i := i ≫ s.hom ▷ _) (j := s.inv ▷ _ ≫ j) ?_
  rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

/-- Replacing `y` by an isomorphic 1-morphism. -/
theorem congr_right (h : IsCell Φ c x y θ) {y' : Φ.obj p ⟶ Φ.obj b} [Presentation Φ y']
    (t : hom Φ y ⟶ hom Φ y') : IsCell Φ c x y' θ := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  obtain ⟨t, _, _⟩ := IsImage.exists_iso_of_hom Φ t
  refine mk' (i := i ≫ x ◁ z ◁ t.hom) (j := x ◁ _ ◁ t.inv ≫ j) ?_
  rw [Category.assoc, ← whiskerLeft_comp_assoc, whisker_exchange, ← whiskerLeft_comp_assoc,
    Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- 2-morphisms of the same kind between the same rigid 1-morphisms agree. -/
theorem eq_of_isRigid {θ' : u ⟶ v} (h : IsCell Φ c x y θ) (h' : IsCell Φ c x y θ')
    (hu : IsRigid (hom Φ u)) (hv : IsRigid (hom Φ v)) : θ = θ' := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  obtain ⟨i', j', _, _, rfl⟩ := h'
  rw [IsImage.eq_left Φ hu i i', IsImage.eq_right Φ hv j j']

variable (θ) in
/-- If the counit is a value of `Φ`, every value of `Φ` is made of it. -/
theorem of_isImage [IsImage Φ θ] [IsImage Φ c] (j : hom Φ x ≫ hom Φ y ⟶ hom Φ v) :
    IsCell Φ c x y θ := by
  obtain ⟨j, _, _⟩ := IsImage.exists_iso_of_hom Φ (x := x ≫ y) (y := v) j
  obtain ⟨k, hk, _⟩ := IsImage.exists_iso Φ (x ◁ c ▷ y ≫ x ◁ (λ_ _).hom ≫ j.hom)
  exact mk' (i := θ ≫ k.inv) (j := x ◁ (λ_ _).hom ≫ j.hom)
    (by rw [Category.assoc, ← hk, Iso.inv_hom_id, Category.comp_id])

variable {q : B} {t : Φ.obj p ⟶ Φ.obj q} [Presentation Φ t] {z' : Φ.obj q ⟶ Φ.obj q}
  [Presentation Φ z'] {c' : z' ⟶ 𝟙 (Φ.obj q)} {y' : Φ.obj q ⟶ Φ.obj b} [Presentation Φ y']

/-- If `t ◁ c'` is `c ▷ t`, then `c'` on the right of `t` can be replaced by `c` on the left. -/
theorem of_right (h : IsCell Φ c' (x ≫ t) y' θ) (k : t ≫ z' ⟶ z ≫ t) [IsImage Φ k]
    (e : t ◁ c' ≫ (ρ_ t).hom = k ≫ c ▷ t ≫ (λ_ t).hom) : IsCell Φ c x (t ≫ y') θ := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  have e' : t ◁ c' = k ≫ c ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv := by
    rw [← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  refine mk' (i := i ≫ (α_ _ _ _).hom ≫ x ◁ ((α_ _ _ _).inv ≫ k ▷ y' ≫ (α_ _ _ _).hom))
    (j := x ◁ ((α_ _ _ _).inv ≫ ((λ_ t).hom ≫ (ρ_ t).inv) ▷ y' ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ j) ?_
  calc
    _ = i ≫ (α_ _ _ _).hom ≫ x ◁ ((α_ _ _ _).inv ≫ (k ≫ c ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv) ▷ y' ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ j := by bicategory
    _ = _ := by
      rw [← e']
      bicategory

/-- If `c ▷ t` is `t ◁ c'`, then `c` on the left of `t` can be replaced by `c'` on the right. -/
theorem of_left (h : IsCell Φ c x (t ≫ y') θ) (k : z ≫ t ⟶ t ≫ z') [IsImage Φ k]
    (e : c ▷ t ≫ (λ_ t).hom = k ≫ t ◁ c' ≫ (ρ_ t).hom) : IsCell Φ c' (x ≫ t) y' θ := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  have e' : c ▷ t = k ≫ t ◁ c' ≫ (ρ_ t).hom ≫ (λ_ t).inv := by
    rw [← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  refine mk' (i := i ≫ x ◁ ((α_ _ _ _).inv ≫ k ▷ y' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)
    (j := (α_ _ _ _).hom ≫ x ◁ ((α_ _ _ _).inv ≫ ((ρ_ t).hom ≫ (λ_ t).inv) ▷ y' ≫
      (α_ _ _ _).hom) ≫ j) ?_
  calc
    _ = i ≫ x ◁ ((α_ _ _ _).inv ≫ (k ≫ t ◁ c' ≫ (ρ_ t).hom ≫ (λ_ t).inv) ▷ y' ≫
          (α_ _ _ _).hom) ≫ j := by bicategory
    _ = _ := by
      rw [← e']
      bicategory

end IsCell

variable [∀ a b : B, IsGroupoid (a ⟶ b)]

section Counit

variable {a b c d : B} {l₁ : Φ.obj a ⟶ Φ.obj b} {r₁ : Φ.obj b ⟶ Φ.obj a} {l₂ : Φ.obj c ⟶ Φ.obj d}
  {r₂ : Φ.obj d ⟶ Φ.obj c} [Presentation Φ l₁] [Presentation Φ r₁] [Presentation Φ l₂]
  [Presentation Φ r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) [IsImage Φ adj₁.unit]
  [IsImage Φ adj₂.unit] {g : Φ.obj a ⟶ Φ.obj c} {h : Φ.obj b ⟶ Φ.obj d} [Presentation Φ g]
  [Presentation Φ h] (hg : IsRigid (hom Φ g))

include hg

/-- Squares that are values of `Φ` correspond to each other under the counits, if the units are
values of `Φ` and `g` is rigid. -/
theorem counit_eq (σ : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) [IsImage Φ σ] [IsImage Φ β] :
    β ▷ l₂ ≫ (α_ _ _ _).hom ≫ h ◁ adj₂.counit ≫ (ρ_ _).hom =
      (α_ _ _ _).hom ≫ r₁ ◁ σ ≫ (α_ _ _ _).inv ≫ adj₁.counit ▷ h ≫ (λ_ _).hom := by
  refine mate_counit adj₁ adj₂ ?_
  rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  exact IsImage.eq_left Φ hg _ _

variable (σ : hom Φ g ≫ hom Φ l₂ ⟶ hom Φ l₁ ≫ hom Φ h)
  (β : hom Φ r₁ ≫ hom Φ g ⟶ hom Φ h ≫ hom Φ r₂) {e p : B} {x : Φ.obj e ⟶ Φ.obj b}
  {y : Φ.obj d ⟶ Φ.obj p} [Presentation Φ x] [Presentation Φ y] {u v : Φ.obj e ⟶ Φ.obj p}
  [Presentation Φ u] [Presentation Φ v] {θ : u ⟶ v}

include σ β

/-- 2-morphisms made of the counit of `adj₂` are made of that of `adj₁`, moved across `h`. -/
theorem IsCell.counit_right (H : IsCell Φ adj₂.counit (x ≫ h) y θ) :
    IsCell Φ adj₁.counit x (h ≫ y) θ := by
  obtain ⟨β, _, _⟩ := IsImage.exists_iso_of_hom Φ (x := r₁ ≫ g) (y := h ≫ r₂) β
  obtain ⟨σ, _, _⟩ := IsImage.exists_iso_of_hom Φ (x := g ≫ l₂) (y := l₁ ≫ h) σ
  refine H.of_right
    ((α_ _ _ _).inv ≫ β.inv ▷ _ ≫ (α_ _ _ _).hom ≫ r₁ ◁ σ.hom ≫ (α_ _ _ _).inv) ?_
  simp only [Category.assoc]
  rw [← counit_eq Φ adj₁ adj₂ hg σ.hom β.hom, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- 2-morphisms made of the counit of `adj₁` are made of that of `adj₂`, moved across `h`. -/
theorem IsCell.counit_left (H : IsCell Φ adj₁.counit x (h ≫ y) θ) :
    IsCell Φ adj₂.counit (x ≫ h) y θ := by
  obtain ⟨β, _, _⟩ := IsImage.exists_iso_of_hom Φ (x := r₁ ≫ g) (y := h ≫ r₂) β
  obtain ⟨σ, _, _⟩ := IsImage.exists_iso_of_hom Φ (x := g ≫ l₂) (y := l₁ ≫ h) σ
  refine H.of_left
    ((α_ _ _ _).hom ≫ r₁ ◁ σ.inv ≫ (α_ _ _ _).inv ≫ β.hom ▷ _ ≫ (α_ _ _ _).hom) ?_
  simp only [Category.assoc]
  rw [counit_eq Φ adj₁ adj₂ hg σ.hom β.hom, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc]

end Counit

section Comp

variable {a b c : B} {l₁ : Φ.obj a ⟶ Φ.obj b} {r₁ : Φ.obj b ⟶ Φ.obj a} {l₂ : Φ.obj b ⟶ Φ.obj c}
  {r₂ : Φ.obj c ⟶ Φ.obj b} [Presentation Φ l₁] [Presentation Φ r₁] [Presentation Φ l₂]
  [Presentation Φ r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The unit of a composite adjunction is a value of `Φ` if both units are. -/
instance isImage_comp_unit [IsImage Φ adj₁.unit] [IsImage Φ adj₂.unit] :
    IsImage Φ (adj₁.comp adj₂).unit := by
  have : (adj₁.comp adj₂).unit = adj₁.unit ≫ l₁ ◁ ((λ_ r₁).inv ≫ adj₂.unit ▷ r₁ ≫
      (α_ l₂ r₂ r₁).hom) ≫ (α_ l₁ l₂ (r₂ ≫ r₁)).inv := by
    rw [Adjunction.comp_unit, Adjunction.compUnit]
    bicategory
  rw [this]
  infer_instance

variable {e p : B} {x : Φ.obj e ⟶ Φ.obj c} {y : Φ.obj c ⟶ Φ.obj p} [Presentation Φ x]
  [Presentation Φ y] {u v w : Φ.obj e ⟶ Φ.obj p} [Presentation Φ u] [Presentation Φ v]
  [Presentation Φ w] {θ : u ⟶ v} {θ' : v ⟶ w}

/-- The composite of 2-morphisms made of the counits of two adjunctions is made of the counit of the
composite adjunction. -/
theorem IsCell.trans (H : IsCell Φ adj₁.counit (x ≫ r₂) (l₂ ≫ y) θ)
    (H' : IsCell Φ adj₂.counit x y θ') (hv : IsRigid (hom Φ v)) :
    IsCell Φ (adj₁.comp adj₂).counit x y (θ ≫ θ') := by
  obtain ⟨i, j, _, _, rfl⟩ := H
  obtain ⟨i', j', _, _, rfl⟩ := H'
  obtain ⟨i', rfl, _⟩ := IsImage.exists_iso Φ i'
  have hj : j = ((α_ _ _ _).hom ≫ x ◁ (r₂ ◁ (λ_ _).hom ≫ (α_ _ _ _).inv)) ≫ i'.inv :=
    IsImage.eq_right Φ hv _ _
  refine mk' (i := i ≫ (α_ _ _ _).hom ≫ x ◁ (r₂ ◁ ((α_ r₁ l₁ (l₂ ≫ y)).hom ≫
    r₁ ◁ (α_ l₁ l₂ y).inv) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv)) (j := j') ?_
  rw [hj, Adjunction.comp_counit, Adjunction.compCounit]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  bicategory

end Comp

section Change

variable {a b : B} {l₁ l₂ : Φ.obj a ⟶ Φ.obj b} {r₁ r₂ : Φ.obj b ⟶ Φ.obj a} [Presentation Φ l₁]
  [Presentation Φ r₁] [Presentation Φ l₂] [Presentation Φ r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
  [IsImage Φ adj₁.unit] [IsImage Φ adj₂.unit] {e p : B} {x : Φ.obj e ⟶ Φ.obj b}
  {y : Φ.obj b ⟶ Φ.obj p} [Presentation Φ x] [Presentation Φ y] {u v : Φ.obj e ⟶ Φ.obj p}
  [Presentation Φ u] [Presentation Φ v] {θ : u ⟶ v}

/-- Two adjunctions between isomorphic 1-morphisms, whose units are values of `Φ`, have the same
counit up to values of `Φ`. -/
theorem IsCell.change (ha : IsRigid (𝟙 a)) (s : hom Φ l₂ ⟶ hom Φ l₁) (t : hom Φ r₁ ⟶ hom Φ r₂)
    (H : IsCell Φ adj₂.counit x y θ) : IsCell Φ adj₁.counit x y θ :=
  ((H.congr_left (ρ_ _).inv).counit_right Φ adj₁ adj₂ (g := 𝟙 _) (h := 𝟙 _) ha
    ((λ_ _).hom ≫ s ≫ (ρ_ _).inv) ((ρ_ _).hom ≫ t ≫ (λ_ _).inv)).congr_right (λ_ _).hom

end Change

/-- If `l` is rigid and the unit of `l ⊣ r` is a value of `Φ`, the counit agrees with every value
`r ≫ l ⟶ 𝟙` of `Φ`. -/
theorem counit_eq_of_isImage {a b : B} {l : Φ.obj a ⟶ Φ.obj b} {r : Φ.obj b ⟶ Φ.obj a}
    [Presentation Φ l] [Presentation Φ r] (adj : l ⊣ r) [IsImage Φ adj.unit]
    (hl : IsRigid (hom Φ l)) (c : r ≫ l ⟶ 𝟙 _) [IsImage Φ c] : adj.counit = c := by
  have h : adj.homEquiv₁.symm adj.counit = (ρ_ l).inv := by
    have := adj.left_triangle
    rw [Adjunction.homEquiv₁_symm_apply, ← cancel_epi (λ_ l).hom, ← this, leftZigzag]
    bicategory
  rw [← adj.homEquiv₁.symm.injective.eq_iff, h, Adjunction.homEquiv₁_symm_apply]
  exact IsImage.eq_left Φ hl _ _

end ComplementaryLemmas.TriDiagram
