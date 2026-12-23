import Canon.CategoryTheory.Localization.Deformation
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

universe w w' v v' u u'

open CategoryTheory Bicategory

namespace CategoryTheory

namespace PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C)

attribute [local simp] left_vid right_vid left_vcomp right_vcomp left_hIdSq right_hIdSq
  left_hCompSq right_hCompSq left_hLeftUnitor right_hLeftUnitor left_hLeftUnitorInv
  right_hLeftUnitorInv left_hRightUnitor right_hRightUnitor left_hRightUnitorInv
  right_hRightUnitorInv

/-- Pasting a square `θ : U_b ⇒ U_d` between horizontal units to the right of `φ : M ⇒ N`,
`λ⁻¹ ∘ (θ ⊙ φ) ∘ λ`; it has sides `S(φ)`, `T(θ)`. On squares between units it is the composition
of 2-cells of `D_v`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4;
Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, Example 9.3.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
def pasteRight {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N)
    (θ : D.Sq (D.hId b) (D.hId d)) (h : D.left θ = D.right φ) : D.Sq M N :=
  D.vcomp (D.hLeftUnitorInv M) (D.vcomp (D.hCompSq θ φ h) (D.hLeftUnitor N))

/-- Pasting a square `θ : U_a ⇒ U_c` between horizontal units to the left of `φ : M ⇒ N`,
`ρ⁻¹ ∘ (φ ⊙ θ) ∘ ρ`; it has sides `S(θ)`, `T(φ)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4;
Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, Example 9.3.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
def pasteLeft {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (θ : D.Sq (D.hId a) (D.hId c))
    (φ : D.Sq M N) (h : D.left φ = D.right θ) : D.Sq M N :=
  D.vcomp (D.hRightUnitorInv M) (D.vcomp (D.hCompSq φ θ h) (D.hRightUnitor N))

/-- A square between horizontal units over `x'`, `y'` moved to `x = x'`, `y = y'` by the unit
squares of `eqToHom`: `U_{eqToHom} ∘ θ ∘ U_{eqToHom}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4;
Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, Example 9.3.
Catalogue: ht-def-double-pseudo-functor. -/
def unitConj {x x' y y' : C} (e : x = x') (e' : y = y') (θ : D.Sq (D.hId x') (D.hId y')) :
    D.Sq (D.hId x) (D.hId y) :=
  D.vcomp (D.hIdSq (eqToHom e)) (D.vcomp θ (D.hIdSq (eqToHom e'.symm)))

variable {D}

/-- The left side of `pasteRight φ θ` is the left side of `φ`. -/
@[simp] private lemma left_pasteRight {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (φ : D.Sq M N) (θ : D.Sq (D.hId b) (D.hId d)) (h : D.left θ = D.right φ) :
    D.left (D.pasteRight φ θ h) = D.left φ := by
  simp only [pasteRight, left_vcomp, left_hLeftUnitorInv, left_hCompSq, left_hLeftUnitor,
    Category.comp_id, Category.id_comp]

/-- The right side of `pasteRight φ θ` is the right side of `θ`. -/
@[simp] private lemma right_pasteRight {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (φ : D.Sq M N) (θ : D.Sq (D.hId b) (D.hId d)) (h : D.left θ = D.right φ) :
    D.right (D.pasteRight φ θ h) = D.right θ := by
  simp only [pasteRight, right_vcomp, right_hLeftUnitorInv, right_hCompSq, right_hLeftUnitor,
    Category.comp_id, Category.id_comp]

/-- The left side of `pasteLeft θ φ` is the left side of `θ`. -/
@[simp] private lemma left_pasteLeft {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (θ : D.Sq (D.hId a) (D.hId c)) (φ : D.Sq M N) (h : D.left φ = D.right θ) :
    D.left (D.pasteLeft θ φ h) = D.left θ := by
  simp only [pasteLeft, left_vcomp, left_hRightUnitorInv, left_hCompSq, left_hRightUnitor,
    Category.comp_id, Category.id_comp]

/-- The right side of `pasteLeft θ φ` is the right side of `φ`. -/
@[simp] private lemma right_pasteLeft {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (θ : D.Sq (D.hId a) (D.hId c)) (φ : D.Sq M N) (h : D.left φ = D.right θ) :
    D.right (D.pasteLeft θ φ h) = D.right φ := by
  simp only [pasteLeft, right_vcomp, right_hRightUnitorInv, right_hCompSq, right_hRightUnitor,
    Category.comp_id, Category.id_comp]

/-- Pasting a unit square on the right is the identity (right unit law of `D_v`). -/
private lemma pasteRight_hIdSq {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N)
    (k : b ⟶ d) (h : D.left (D.hIdSq k) = D.right φ) : D.pasteRight φ (D.hIdSq k) h = φ := by
  obtain rfl : k = D.right φ := (D.left_hIdSq k).symm.trans h
  rw [pasteRight, D.hLeftUnitor_naturality, ← D.vcomp_assoc, D.hLeftUnitorInv_hLeftUnitor,
    D.vid_vcomp]

/-- Pasting a unit square on the left with `pasteLeft` is the identity. -/
private lemma pasteLeft_hIdSq {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N)
    (k : a ⟶ c) (h : D.left φ = D.right (D.hIdSq k)) : D.pasteLeft (D.hIdSq k) φ h = φ := by
  obtain rfl : k = D.left φ := (h.trans (D.right_hIdSq k)).symm
  rw [pasteLeft, D.hRightUnitor_naturality, ← D.vcomp_assoc, D.hRightUnitorInv_hRightUnitor,
    D.vid_vcomp]

/-- On a horizontal unit the left and right unitors of `D` agree. -/
private lemma hLeftUnitor_hId (x : C) : D.hLeftUnitor (D.hId x) = D.hRightUnitor (D.hId x) :=
  (congrArg Subtype.val (unitors_equal (B := D.HorizontalBicategory) (a := ⟨x⟩))).symm

/-- On a horizontal unit the inverse left and right unitors of `D` agree. -/
private lemma hLeftUnitorInv_hId (x : C) :
    D.hLeftUnitorInv (D.hId x) = D.hRightUnitorInv (D.hId x) :=
  (congrArg Subtype.val (unitors_inv_equal (B := D.HorizontalBicategory) (a := ⟨x⟩))).symm

/-- Pasting a square between units onto a unit square is that square (left unit law). -/
private lemma pasteRight_hIdSq_left {a b : C} (θ : D.Sq (D.hId a) (D.hId b)) (k : a ⟶ b)
    (h : D.left θ = D.right (D.hIdSq k)) : D.pasteRight (D.hIdSq k) θ h = θ := by
  have e : D.pasteRight (D.hIdSq k) θ h = D.pasteLeft (D.hIdSq k) θ h := by
    rw [pasteRight, pasteLeft, hLeftUnitor_hId, hLeftUnitorInv_hId]
  rw [e, pasteLeft_hIdSq]

/-- Naturality of the inverse left unitor `λ⁻¹` of `D` with respect to squares. -/
private lemma hLeftUnitorInv_naturality {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (φ : D.Sq M N) : D.vcomp (D.hLeftUnitorInv M)
      (D.hCompSq (D.hIdSq (D.right φ)) φ (D.left_hIdSq _)) = D.vcomp φ (D.hLeftUnitorInv N) := by
  rw [← D.vcomp_vid (D.vcomp (D.hLeftUnitorInv M) _), ← D.hLeftUnitor_hLeftUnitorInv N,
    ← D.vcomp_assoc, D.vcomp_assoc (D.hLeftUnitorInv M), D.hLeftUnitor_naturality,
    ← D.vcomp_assoc, D.hLeftUnitorInv_hLeftUnitor, D.vid_vcomp]

/-- Naturality of the inverse right unitor `ρ⁻¹` of `D` with respect to squares. -/
private lemma hRightUnitorInv_naturality {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}
    (φ : D.Sq M N) : D.vcomp (D.hRightUnitorInv M)
      (D.hCompSq φ (D.hIdSq (D.left φ)) (D.right_hIdSq _).symm) =
        D.vcomp φ (D.hRightUnitorInv N) := by
  rw [← D.vcomp_vid (D.vcomp (D.hRightUnitorInv M) _), ← D.hRightUnitor_hRightUnitorInv N,
    ← D.vcomp_assoc, D.vcomp_assoc (D.hRightUnitorInv M), D.hRightUnitor_naturality,
    ← D.vcomp_assoc, D.hRightUnitorInv_hRightUnitor, D.vid_vcomp]

/-- Left whiskering distributes over `pasteRight` (`whiskerLeft_comp` of `D_v`). -/
private lemma hIdSq_vcomp_pasteRight {a' a b : C} (f : a' ⟶ a) (η θ : D.Sq (D.hId a) (D.hId b))
    (h : D.left θ = D.right η)
    (h' : D.left (D.vcomp (D.hIdSq f) θ) = D.right (D.vcomp (D.hIdSq f) η)) :
    D.vcomp (D.hIdSq f) (D.pasteRight η θ h) =
      D.pasteRight (D.vcomp (D.hIdSq f) η) (D.vcomp (D.hIdSq f) θ) h' := by
  have n := hLeftUnitorInv_naturality (D.hIdSq f)
  simp only [D.right_hIdSq] at n
  rw [pasteRight, pasteRight, ← D.vcomp_assoc (D.hIdSq f), ← n,
    D.vcomp_assoc (D.hLeftUnitorInv _), ← D.vcomp_assoc (D.hCompSq (D.hIdSq f) _ _),
    D.hCompSq_vcomp]

/-- Right whiskering distributes over `pasteRight` (`comp_whiskerRight` of `D_v`). -/
private lemma pasteRight_vcomp_hIdSq {a b b' : C} (η θ : D.Sq (D.hId a) (D.hId b)) (g : b ⟶ b')
    (h : D.left θ = D.right η)
    (h' : D.left (D.vcomp θ (D.hIdSq g)) = D.right (D.vcomp η (D.hIdSq g))) :
    D.vcomp (D.pasteRight η θ h) (D.hIdSq g) =
      D.pasteRight (D.vcomp η (D.hIdSq g)) (D.vcomp θ (D.hIdSq g)) h' := by
  have n := D.hLeftUnitor_naturality (D.hIdSq g)
  simp only [D.right_hIdSq] at n
  rw [pasteRight, pasteRight, D.vcomp_assoc, D.vcomp_assoc, ← n,
    ← D.vcomp_assoc (D.hCompSq θ η h), D.hCompSq_vcomp]

/-- Vertical composition `η θ` as pasting of `η` whiskered right by `θ`'s left side. -/
private lemma pasteRight_exchange {a b c : C} (η : D.Sq (D.hId a) (D.hId b))
    (θ : D.Sq (D.hId b) (D.hId c))
    (H : D.left (D.vcomp (D.hIdSq (D.right η)) θ) = D.right (D.vcomp η (D.hIdSq (D.left θ)))) :
    D.pasteRight (D.vcomp η (D.hIdSq (D.left θ))) (D.vcomp (D.hIdSq (D.right η)) θ) H =
      D.vcomp η θ := by
  have e := D.hCompSq_vcomp (D.hIdSq (D.right η)) θ η (D.hIdSq (D.left θ)) (D.left_hIdSq _)
    (D.right_hIdSq _).symm
  rw [pasteRight, ← e, D.vcomp_assoc (D.hCompSq _ η _), ← D.vcomp_assoc (D.hLeftUnitorInv _),
    hLeftUnitorInv_naturality, hLeftUnitor_hId, D.hRightUnitor_naturality, hLeftUnitorInv_hId,
    D.vcomp_assoc, ← D.vcomp_assoc (D.hRightUnitorInv _), D.hRightUnitorInv_hRightUnitor,
    D.vid_vcomp]

/-- Vertical composition `η θ` as pasting of `θ` whiskered left by `η`'s left side. -/
private lemma pasteRight_exchange' {a b c : C} (η : D.Sq (D.hId a) (D.hId b))
    (θ : D.Sq (D.hId b) (D.hId c))
    (H : D.left (D.vcomp η (D.hIdSq (D.right θ))) = D.right (D.vcomp (D.hIdSq (D.left η)) θ)) :
    D.pasteRight (D.vcomp (D.hIdSq (D.left η)) θ) (D.vcomp η (D.hIdSq (D.right θ))) H =
      D.vcomp η θ := by
  have e := D.hCompSq_vcomp η (D.hIdSq (D.right θ)) (D.hIdSq (D.left η)) θ
    (D.right_hIdSq _).symm (D.left_hIdSq _)
  rw [pasteRight, ← e, D.vcomp_assoc (D.hCompSq η _ _), D.hLeftUnitor_naturality,
    ← D.vcomp_assoc (D.hLeftUnitorInv _), hLeftUnitorInv_hId, hRightUnitorInv_naturality,
    hLeftUnitor_hId, D.vcomp_assoc, ← D.vcomp_assoc (D.hRightUnitorInv _),
    D.hRightUnitorInv_hRightUnitor, D.vid_vcomp]

/-- Associativity of `pasteRight` on squares between horizontal units. -/
private lemma pasteRight_assoc {a b : C} (α β γ : D.Sq (D.hId a) (D.hId b))
    (h₁ : D.left β = D.right α) (h₂ : D.left γ = D.right β)
    (h₃ : D.left γ = D.right (D.pasteRight α β h₁))
    (h₄ : D.left (D.pasteRight β γ h₂) = D.right α) :
    D.pasteRight (D.pasteRight α β h₁) γ h₃ = D.pasteRight α (D.pasteRight β γ h₂) h₄ := by
  have E₁ : D.vcomp (D.hLeftUnitorInv (D.hId a)) (D.vcomp (D.hCompSq (D.hLeftUnitorInv (D.hId a))
      (D.vid (D.hId a)) (by simp only [left_hLeftUnitorInv, right_vid])) (D.hAssoc _ _ _)) =
      D.vcomp (D.hLeftUnitorInv (D.hId a)) (D.hCompSq (D.vid (D.hId a))
        (D.hLeftUnitorInv (D.hId a)) (by simp only [left_vid, right_hLeftUnitorInv])) :=
    congrArg Subtype.val (show (ρ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv ≫
      𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁ (ρ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv ≫
        (α_ (𝟙 (⟨a⟩ : D.HorizontalBicategory)) (𝟙 _) (𝟙 _)).inv =
      (ρ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv ≫
        (ρ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv ▷ 𝟙 (⟨a⟩ : D.HorizontalBicategory) by
      simp only [whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        whiskerRight_id, Iso.hom_inv_id_assoc])
  have E₂ : D.vcomp (D.hAssocInv _ _ _) (D.vcomp (D.hCompSq (D.hLeftUnitor (D.hId b))
      (D.vid (D.hId b)) (by simp only [left_hLeftUnitor, right_vid])) (D.hLeftUnitor (D.hId b))) =
      D.vcomp (D.hCompSq (D.vid (D.hId b)) (D.hLeftUnitor (D.hId b))
        (by simp only [left_vid, right_hLeftUnitor])) (D.hLeftUnitor (D.hId b)) :=
    congrArg Subtype.val (show (α_ (𝟙 (⟨b⟩ : D.HorizontalBicategory)) (𝟙 _) (𝟙 _)).hom ≫
      𝟙 (⟨b⟩ : D.HorizontalBicategory) ◁ (ρ_ (𝟙 (⟨b⟩ : D.HorizontalBicategory))).hom ≫
        (ρ_ (𝟙 (⟨b⟩ : D.HorizontalBicategory))).hom =
      (ρ_ (𝟙 (⟨b⟩ : D.HorizontalBicategory))).hom ▷ 𝟙 (⟨b⟩ : D.HorizontalBicategory) ≫
        (ρ_ (𝟙 (⟨b⟩ : D.HorizontalBicategory))).hom by
      simp only [whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc, whiskerRight_id,
        Iso.hom_inv_id, Category.comp_id])
  have E₁' : ∀ {X : D.Hor b b} (Z : D.Sq (D.hComp (D.hId a) (D.hComp (D.hId a) (D.hId a))) X),
      D.vcomp (D.hLeftUnitorInv (D.hId a)) (D.vcomp (D.hCompSq (D.hLeftUnitorInv (D.hId a))
        (D.vid (D.hId a)) (by simp only [left_hLeftUnitorInv, right_vid]))
          (D.vcomp (D.hAssoc _ _ _) Z)) =
      D.vcomp (D.hLeftUnitorInv (D.hId a)) (D.vcomp (D.hCompSq (D.vid (D.hId a))
        (D.hLeftUnitorInv (D.hId a)) (by simp only [left_vid, right_hLeftUnitorInv])) Z) := by
    intro X Z
    rw [← D.vcomp_assoc _ _ Z, ← D.vcomp_assoc, E₁, D.vcomp_assoc]
  have e₁ : D.hCompSq γ (D.pasteRight α β h₁) h₃ = D.vcomp (D.hCompSq (D.vid (D.hId a))
      (D.hLeftUnitorInv (D.hId a)) (by simp only [left_vid, right_hLeftUnitorInv]))
      (D.vcomp (D.hCompSq γ (D.hCompSq β α h₁) (by simpa only [right_hCompSq] using h₂))
        (D.hCompSq (D.vid (D.hId b)) (D.hLeftUnitor (D.hId b))
          (by simp only [left_vid, right_hLeftUnitor]))) := by
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]; simp only [pasteRight, D.vid_vcomp, D.vcomp_vid]
  have e₂ : D.hCompSq (D.pasteRight β γ h₂) α h₄ = D.vcomp (D.hCompSq
      (D.hLeftUnitorInv (D.hId a)) (D.vid (D.hId a))
        (by simp only [left_hLeftUnitorInv, right_vid]))
      (D.vcomp (D.hCompSq (D.hCompSq γ β h₂) α (by simpa only [left_hCompSq] using h₁))
        (D.hCompSq (D.hLeftUnitor (D.hId b)) (D.vid (D.hId b))
          (by simp only [left_hLeftUnitor, right_vid]))) := by
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]; simp only [pasteRight, D.vid_vcomp, D.vcomp_vid]
  have hZ : D.hCompSq (D.hCompSq γ β h₂) α (by simpa only [left_hCompSq] using h₁) =
      D.vcomp (D.hAssoc _ _ _) (D.vcomp (D.hCompSq γ (D.hCompSq β α h₁)
        (by simpa only [right_hCompSq] using h₂)) (D.hAssocInv _ _ _)) := by
    rw [← D.vcomp_assoc, ← D.hAssoc_naturality γ β α h₂ h₁, D.vcomp_assoc, D.hAssoc_hAssocInv,
      D.vcomp_vid]
  show D.vcomp _ (D.vcomp (D.hCompSq γ (D.pasteRight α β h₁) h₃) _) =
    D.vcomp _ (D.vcomp (D.hCompSq (D.pasteRight β γ h₂) α h₄) _)
  rw [e₁, e₂, hZ]
  simp only [D.vcomp_assoc]
  rw [E₂, E₁']

/-- The vertical 2-category `D_v` of a double category `D`: the objects of `D`, the vertical
arrows as 1-cells (composed in `C`), and as 2-cells `f ⟶ g` the squares between horizontal units
with vertical sides `f`, `g` (the vertical 2-cells); its associator and unitors are unit squares.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
structure VerticalBicategory (_D : PseudoDoubleCategory.{w} C) where
  /-- The underlying object of `D`. -/
  as : C

/-- The 1-cells of `D_v` are the vertical arrows of `D`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
instance : CategoryStruct.{v} D.VerticalBicategory where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp f g := f ≫ g

/-- The 2-cells of `D_v`: squares `U_a ⇒ U_b` with sides `f`, `g`, composed by `pasteRight`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
instance VerticalBicategory.homCategory (a b : D.VerticalBicategory) : Category.{w} (a ⟶ b) where
  Hom f g := {φ : D.Sq (D.hId a.as) (D.hId b.as) // D.left φ = f ∧ D.right φ = g}
  id f := ⟨D.hIdSq f, D.left_hIdSq f, D.right_hIdSq f⟩
  comp α β := ⟨D.pasteRight α.1 β.1 (β.2.1.trans α.2.2.symm),
    (left_pasteRight _ _ _).trans α.2.1, (right_pasteRight _ _ _).trans β.2.2⟩
  id_comp α := Subtype.ext (pasteRight_hIdSq_left α.1 _ _)
  comp_id α := Subtype.ext (pasteRight_hIdSq α.1 _ _)
  assoc α β γ := Subtype.ext (pasteRight_assoc α.1 β.1 γ.1 _ _ _ _)

/-- The invertible 2-cell of `D_v` given by a unit square, for an equality of vertical arrows.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
def VerticalBicategory.unitIso {a b : D.VerticalBicategory} {f g : a ⟶ b} (e : f = g) : f ≅ g where
  hom := ⟨D.hIdSq f, D.left_hIdSq f, (D.right_hIdSq f).trans e⟩
  inv := ⟨D.hIdSq g, D.left_hIdSq g, (D.right_hIdSq g).trans e.symm⟩
  hom_inv_id := Subtype.ext (pasteRight_hIdSq _ _ _)
  inv_hom_id := Subtype.ext (pasteRight_hIdSq _ _ _)

/-- The bicategory `D_v`: whiskering is vertical composition with unit squares.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
instance : Bicategory.{w, v} D.VerticalBicategory where
  homCategory := VerticalBicategory.homCategory
  whiskerLeft f _ _ η := ⟨D.vcomp (D.hIdSq f) η.1,
    by simp only [left_vcomp, left_hIdSq, η.2.1]; rfl,
    by simp only [right_vcomp, right_hIdSq, η.2.2]; rfl⟩
  whiskerRight η h := ⟨D.vcomp η.1 (D.hIdSq h),
    by simp only [left_vcomp, η.2.1, left_hIdSq]; rfl,
    by simp only [right_vcomp, η.2.2, right_hIdSq]; rfl⟩
  associator f g h := VerticalBicategory.unitIso (Category.assoc (obj := C) f g h)
  leftUnitor f := VerticalBicategory.unitIso (Category.id_comp (obj := C) f)
  rightUnitor f := VerticalBicategory.unitIso (Category.comp_id (obj := C) f)
  whiskerLeft_id f g := Subtype.ext (D.hIdSq_comp f g).symm
  whiskerLeft_comp f _ _ _ η θ := Subtype.ext (hIdSq_vcomp_pasteRight f η.1 θ.1 _ _)
  id_whiskerLeft η := Subtype.ext (by
    show D.vcomp (D.hIdSq (𝟙 _)) η.1 = D.pasteRight (D.hIdSq _) (D.pasteRight η.1 (D.hIdSq _) _) _
    refine Eq.trans ?_ ((pasteRight_hIdSq_left _ _ _).trans (pasteRight_hIdSq _ _ _)).symm
    rw [D.hIdSq_id, D.vid_vcomp])
  comp_whiskerLeft f g _ _ η := Subtype.ext (by
    show D.vcomp (D.hIdSq (f ≫ g)) η.1 = D.pasteRight (D.hIdSq _)
      (D.pasteRight (D.vcomp (D.hIdSq f) (D.vcomp (D.hIdSq g) η.1)) (D.hIdSq _) _) _
    refine Eq.trans ?_ ((pasteRight_hIdSq_left _ _ _).trans (pasteRight_hIdSq _ _ _)).symm
    rw [D.hIdSq_comp, D.vcomp_assoc])
  id_whiskerRight f g := Subtype.ext (D.hIdSq_comp f g).symm
  comp_whiskerRight η θ i := Subtype.ext (pasteRight_vcomp_hIdSq η.1 θ.1 i _ _)
  whiskerRight_id η := Subtype.ext (by
    show D.vcomp η.1 (D.hIdSq (𝟙 _)) = D.pasteRight (D.hIdSq _) (D.pasteRight η.1 (D.hIdSq _) _) _
    refine Eq.trans ?_ ((pasteRight_hIdSq_left _ _ _).trans (pasteRight_hIdSq _ _ _)).symm
    rw [D.hIdSq_id, D.vcomp_vid])
  whiskerRight_comp η g h := Subtype.ext (by
    show D.vcomp η.1 (D.hIdSq (g ≫ h)) = D.pasteRight (D.hIdSq _)
      (D.pasteRight (D.vcomp (D.vcomp η.1 (D.hIdSq g)) (D.hIdSq h)) (D.hIdSq _) _) _
    refine Eq.trans ?_ ((pasteRight_hIdSq_left _ _ _).trans (pasteRight_hIdSq _ _ _)).symm
    rw [D.hIdSq_comp, D.vcomp_assoc])
  whisker_assoc f _ _ η h := Subtype.ext (by
    show D.vcomp (D.vcomp (D.hIdSq f) η.1) (D.hIdSq h) = D.pasteRight (D.hIdSq _)
      (D.pasteRight (D.vcomp (D.hIdSq f) (D.vcomp η.1 (D.hIdSq h))) (D.hIdSq _) _) _
    refine Eq.trans ?_ ((pasteRight_hIdSq_left _ _ _).trans (pasteRight_hIdSq _ _ _)).symm
    rw [D.vcomp_assoc])
  whisker_exchange η θ := by
    obtain ⟨η, rfl, rfl⟩ := η
    obtain ⟨θ, rfl, rfl⟩ := θ
    exact Subtype.ext ((pasteRight_exchange' η θ _).trans (pasteRight_exchange η θ _).symm)
  pentagon f g h i := Subtype.ext (by
    show D.pasteRight (D.vcomp (D.hIdSq _) (D.hIdSq _))
      (D.pasteRight (D.hIdSq _) (D.vcomp (D.hIdSq _) (D.hIdSq _)) _) _ =
        D.pasteRight (D.hIdSq _) (D.hIdSq _) _
    simp only [← D.hIdSq_comp, pasteRight_hIdSq]
    exact (pasteRight_hIdSq _ _ _).symm)
  triangle f g := Subtype.ext (by
    show D.pasteRight (D.hIdSq _) (D.vcomp (D.hIdSq _) (D.hIdSq _)) _ =
      D.vcomp (D.hIdSq _) (D.hIdSq _)
    simp only [← D.hIdSq_comp, pasteRight_hIdSq]
    rfl)

/-- Composition of 1-cells of `D_v` is composition of vertical arrows in `C`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
@[simp] lemma VerticalBicategory.comp_as {a b c : D.VerticalBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = (show a.as ⟶ b.as from f) ≫ (show b.as ⟶ c.as from g) := rfl

/-- The identity 1-cell of `D_v` at `a` is the identity vertical arrow of `a.as`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4,
before Example 4.7; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
@[simp] lemma VerticalBicategory.id_as (a : D.VerticalBicategory) : 𝟙 a = 𝟙 a.as := rfl

variable (D) in
/-- A conjunction `(f, g)` in a double category (Shulman's adjunction internal to a double
category): a vertical arrow `f : a ⟶ b` and a horizontal arrow `g : b ⇸ a` with unit and counit
squares satisfying the two triangle identities, i.e. a conjoint of `f` with horizontal arrow `g`.
In the quintets of `Cat` it is an adjunction `f ⊣ g`.
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4;
Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, Example 9.3.
Catalogue: ht-def-conjunction-adjunction-internal-to-a-double-category. -/
def Conjunction {a b : C} (f : a ⟶ b) (g : D.Hor b a) : Type w :=
  {c : D.Conjoint f // c.hom = g}

end PseudoDoubleCategory

open PseudoDoubleCategory

attribute [local simp] left_vcomp right_vcomp left_hIdSq right_hIdSq left_hCompSq right_hCompSq

/-- A double pseudo-functor `F : D → E`: pseudofunctors `F_v : D_v → E_v` and `F_h : D_h → E_h`
agreeing on objects, and an action on squares over the actions on horizontal and vertical
arrows, such that `F` on vertical 2-cells is `F_v` and on globular squares is `F_h` (up to the
unit constraints of the other direction), and the composition constraints of `F_v` and `F_h` are
natural with respect to vertical and horizontal composition of squares (doubly natural).
Original citation: May, Ponto, More Concise Algebraic Topology, §16.5.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868, §4;
Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, Example 9.3.
Catalogue: ht-def-double-pseudo-functor. -/
structure DoublePseudofunctor {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (D : PseudoDoubleCategory.{w} C) (E : PseudoDoubleCategory.{w'} C') where
  /-- The vertical pseudofunctor `F_v : D_v → E_v`. -/
  vertical : Pseudofunctor D.VerticalBicategory E.VerticalBicategory
  /-- The horizontal pseudofunctor `F_h : D_h → E_h`. -/
  horizontal : Pseudofunctor D.HorizontalBicategory E.HorizontalBicategory
  /-- `F_v` and `F_h` agree on objects. -/
  obj_eq : ∀ a : C, (horizontal.obj ⟨a⟩).as = (vertical.obj ⟨a⟩).as
  /-- The action on squares. -/
  mapSq : ∀ {a b c d : C} {M : D.Hor a b} {N : D.Hor c d}, D.Sq M N →
    E.Sq (horizontal.map (X := ⟨a⟩) (Y := ⟨b⟩) M) (horizontal.map (X := ⟨c⟩) (Y := ⟨d⟩) N)
  /-- The left side of `F φ` is `F_v` of the left side of `φ`. -/
  left_mapSq : ∀ {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N),
    E.left (mapSq φ) = eqToHom (obj_eq a) ≫ vertical.map (X := ⟨a⟩) (Y := ⟨c⟩) (D.left φ) ≫
      eqToHom (obj_eq c).symm
  /-- The right side of `F φ` is `F_v` of the right side of `φ`. -/
  right_mapSq : ∀ {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N),
    E.right (mapSq φ) = eqToHom (obj_eq b) ≫ vertical.map (X := ⟨b⟩) (Y := ⟨d⟩) (D.right φ) ≫
      eqToHom (obj_eq d).symm
  /-- On vertical 2-cells `F` is `F_v.map₂`, up to the unit constraints of `F_h`. -/
  map₂_vertical : ∀ {a b : C} {f g : (⟨a⟩ : D.VerticalBicategory) ⟶ ⟨b⟩} (α : f ⟶ g),
    E.vcomp (horizontal.mapId ⟨a⟩).hom.1 (E.unitConj (obj_eq a) (obj_eq b) (vertical.map₂ α).1) =
      E.vcomp (mapSq α.1) (horizontal.mapId ⟨b⟩).hom.1
  /-- On globular squares `F` is `F_h.map₂`, up to the unit constraints of `F_v`. -/
  map₂_horizontal : ∀ {a b : C} {M N : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩} (φ : M ⟶ N),
    E.pasteRight (E.pasteLeft (E.unitConj (obj_eq a) (obj_eq a) (vertical.mapId ⟨a⟩).inv.1)
      (mapSq φ.1) (by
        simp only [left_mapSq, φ.2.1, unitConj, VerticalBicategory.id_as, right_vcomp,
          right_hIdSq, (vertical.mapId ⟨a⟩).inv.2.2]))
      (E.unitConj (obj_eq b) (obj_eq b) (vertical.mapId ⟨b⟩).hom.1)
      (by simp only [unitConj, VerticalBicategory.id_as, left_vcomp, left_hIdSq,
        (vertical.mapId ⟨b⟩).hom.2.1, right_pasteLeft, right_mapSq, φ.2.2]) =
      (horizontal.map₂ φ).1
  /-- The composition constraints of `F_v` are natural for vertical composition of squares. -/
  mapSq_vcomp : ∀ {a b c d e f : C} {M : D.Hor a b} {N : D.Hor c d} {P : D.Hor e f}
    (φ : D.Sq M N) (ψ : D.Sq N P),
    E.pasteRight (E.vcomp (mapSq φ) (mapSq ψ)) (E.unitConj (obj_eq b) (obj_eq f)
      (vertical.mapComp (a := ⟨b⟩) (b := ⟨d⟩) (c := ⟨f⟩) (D.right φ) (D.right ψ)).inv.1)
      (by simp only [unitConj, VerticalBicategory.comp_as, left_vcomp, left_hIdSq,
        (vertical.mapComp (a := ⟨b⟩) (b := ⟨d⟩) (c := ⟨f⟩) (D.right φ) (D.right ψ)).inv.2.1,
        Category.assoc, right_vcomp, right_mapSq, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]) =
    E.pasteLeft (E.unitConj (obj_eq a) (obj_eq e)
      (vertical.mapComp (a := ⟨a⟩) (b := ⟨c⟩) (c := ⟨e⟩) (D.left φ) (D.left ψ)).inv.1)
      (mapSq (D.vcomp φ ψ)) (by simp only [left_mapSq, left_vcomp, unitConj,
        VerticalBicategory.comp_as, right_vcomp, right_hIdSq,
        (vertical.mapComp (a := ⟨a⟩) (b := ⟨c⟩) (c := ⟨e⟩) (D.left φ) (D.left ψ)).inv.2.2])
  /-- The composition constraints of `F_h` are natural for horizontal composition of squares. -/
  mapSq_hCompSq : ∀ {a b c a' b' c' : C} {M : D.Hor b c} {M' : D.Hor b' c'} {N : D.Hor a b}
    {N' : D.Hor a' b'} (φ : D.Sq M M') (ψ : D.Sq N N') (h : D.left φ = D.right ψ),
    E.vcomp (mapSq (D.hCompSq φ ψ h))
      (horizontal.mapComp (a := ⟨a'⟩) (b := ⟨b'⟩) (c := ⟨c'⟩) N' M').hom.1 =
    E.vcomp (horizontal.mapComp (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) N M).hom.1
      (E.hCompSq (mapSq φ) (mapSq ψ) (by simp only [left_mapSq, h, right_mapSq]))

end CategoryTheory
