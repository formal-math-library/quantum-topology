import Canon.CategoryTheory.DoubleCategory.Pseudo
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Order.Fin.Basic
import Canon.Models.SpanSets

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.PseudoDoubleCategory

/-- Componentwise check of an equation of commutative squares. -/
local macro "sq_tac" : tactic =>
  `(tactic| (intros; first | rfl | (apply Subtype.ext; apply Prod.ext <;> simp)))

/-- The double category of commutative squares of `C`: `Hor a b = (a ⟶ b)`, a square with top
`M`, bottom `N` and sides `f`, `g` is the condition `M ≫ g = f ≫ N`, `M ⊙ N = N ≫ M`. -/
abbrev commSquares (C : Type u) [Category.{v} C] : PseudoDoubleCategory.{v} C where
  Hor a b := a ⟶ b
  Sq M N := {p : (_ ⟶ _) × (_ ⟶ _) // M ≫ p.2 = p.1 ≫ N}
  left φ := φ.1.1
  right φ := φ.1.2
  vid M := ⟨(𝟙 _, 𝟙 _), by simp⟩
  vcomp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, φ.1.2 ≫ ψ.1.2), by
    rw [← Category.assoc, φ.2, Category.assoc, ψ.2, Category.assoc]⟩
  hId a := 𝟙 a
  hIdSq f := ⟨(f, f), by simp⟩
  hComp M N := N ≫ M
  hCompSq φ ψ h := ⟨(ψ.1.1, φ.1.2), by
    have h' : φ.1.1 = ψ.1.2 := h
    rw [Category.assoc, φ.2, h', ← Category.assoc, ψ.2, Category.assoc]⟩
  hAssoc _ _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hAssocInv _ _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hLeftUnitor _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hLeftUnitorInv _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hRightUnitor _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hRightUnitorInv _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  left_vid := by sq_tac
  right_vid := by sq_tac
  left_vcomp := by sq_tac
  right_vcomp := by sq_tac
  vid_vcomp := by sq_tac
  vcomp_vid := by sq_tac
  vcomp_assoc := by sq_tac
  left_hIdSq := by sq_tac
  right_hIdSq := by sq_tac
  hIdSq_id := by sq_tac
  hIdSq_comp := by sq_tac
  left_hCompSq := by sq_tac
  right_hCompSq := by sq_tac
  hCompSq_vid := by sq_tac
  hCompSq_vcomp := by sq_tac
  left_hAssoc := by sq_tac
  right_hAssoc := by sq_tac
  left_hAssocInv := by sq_tac
  right_hAssocInv := by sq_tac
  hAssoc_hAssocInv := by sq_tac
  hAssocInv_hAssoc := by sq_tac
  hAssoc_naturality := by sq_tac
  left_hLeftUnitor := by sq_tac
  right_hLeftUnitor := by sq_tac
  left_hLeftUnitorInv := by sq_tac
  right_hLeftUnitorInv := by sq_tac
  hLeftUnitor_hLeftUnitorInv := by sq_tac
  hLeftUnitorInv_hLeftUnitor := by sq_tac
  hLeftUnitor_naturality := by sq_tac
  left_hRightUnitor := by sq_tac
  right_hRightUnitor := by sq_tac
  left_hRightUnitorInv := by sq_tac
  right_hRightUnitorInv := by sq_tac
  hRightUnitor_hRightUnitorInv := by sq_tac
  hRightUnitorInv_hRightUnitor := by sq_tac
  hRightUnitor_naturality := by sq_tac
  pentagon := by sq_tac
  triangle := by sq_tac

/-- The arrow `0 ⟶ 1` of `Fin 2`, which has no inverse. -/
abbrev f01 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- In `commSquares C`, a square with top `M`, bottom `N`, sides `f`, `g` exists exactly when
`M ≫ g = f ≫ N`. -/
theorem commSquares_sq_iff {C : Type u} [Category.{v} C] {a b c d : C} (M : a ⟶ b) (N : c ⟶ d)
    (f : a ⟶ c) (g : b ⟶ d) :
    (∃ φ : (commSquares C).Sq M N, (commSquares C).left φ = f ∧ (commSquares C).right φ = g) ↔
      M ≫ g = f ≫ N := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact φ.2
  · intro h
    exact ⟨⟨(f, g), h⟩, rfl, rfl⟩

/-- The unit functor `U` preserves isomorphisms: `U_e ; U_{e⁻¹} = 𝟙_{U_a}` for `e : a ≅ b`. -/
theorem hIdSq_hom_inv {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{v} C) {a b : C}
    (e : a ≅ b) : D.vcomp (D.hIdSq e.hom) (D.hIdSq e.inv) = D.vid (D.hId a) := by
  rw [← D.hIdSq_comp, e.hom_inv_id, D.hIdSq_id]

/-- In `commSquares C`, a globular square `M ⇒ N` exists exactly when `M = N`. -/
theorem commSquares_globular_iff {C : Type u} [Category.{v} C] {a b : C} (M N : a ⟶ b) :
    (∃ φ : (commSquares C).Sq M N, (commSquares C).IsGlobular φ) ↔ M = N := by
  constructor
  · rintro ⟨φ, h⟩
    have h1 : φ.1.1 = 𝟙 a := h.1
    have h2 : φ.1.2 = 𝟙 b := h.2
    have := φ.2
    rw [h1, h2] at this
    simpa using this
  · rintro rfl
    exact ⟨(commSquares C).vid M, (commSquares C).left_vid M, (commSquares C).right_vid M⟩

/-- In any `D`, the unit square `U_f` of an endomorphism `f` is globular exactly when `f = 𝟙`. -/
theorem isGlobular_hIdSq_iff {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{v} C)
    {a : C} (f : a ⟶ a) : D.IsGlobular (D.hIdSq f) ↔ f = 𝟙 a :=
  ⟨fun h => (D.left_hIdSq f).symm.trans h.left_eq,
    fun h => ⟨by rw [D.left_hIdSq, h], by rw [D.right_hIdSq, h]⟩⟩

/-- In any `D`, two globular squares over composable horizontal morphisms are horizontally
composable (the left side of one and the right side of the other are the same identity), and
their horizontal composite is globular. -/
theorem isGlobular_hCompSq {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{v} C)
    {a b c : C} {M M' : D.Hor b c} {N N' : D.Hor a b} {φ : D.Sq M M'} {ψ : D.Sq N N'}
    (hφ : D.IsGlobular φ) (hψ : D.IsGlobular ψ) :
    ∃ h : D.left φ = D.right ψ, D.IsGlobular (D.hCompSq φ ψ h) :=
  ⟨hφ.left_eq.trans hψ.right_eq.symm,
    ⟨(D.left_hCompSq φ ψ _).trans hψ.left_eq, (D.right_hCompSq φ ψ _).trans hφ.right_eq⟩⟩

/-- In any `D`, the globular squares `M ⇒ N` are exactly the squares that underlie the
2-morphisms `M ⟶ N` of the horizontal bicategory `H(D)`. -/
theorem isGlobular_iff_exists_twoCell {C : Type u} [Category.{v} C]
    (D : PseudoDoubleCategory.{v} C) {a b : C} {M N : D.Hor a b} (φ : D.Sq M N) :
    D.IsGlobular φ ↔ ∃ η : (show (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩ from M) ⟶
      (show (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩ from N), η.1 = φ :=
  ⟨fun h => ⟨⟨φ, h⟩, rfl⟩, fun ⟨η, h⟩ => h ▸ η.2⟩

/-- Composition of 1-morphisms in `H(commSquares C)` is composition in `C`, in diagrammatic
order. -/
theorem commSquares_horizontal_comp {C : Type u} [Category.{v} C] {a b c : C} (f : a ⟶ b)
    (g : b ⟶ c) :
    ((show (⟨a⟩ : (commSquares C).HorizontalBicategory) ⟶ ⟨b⟩ from f) ≫
      (show (⟨b⟩ : (commSquares C).HorizontalBicategory) ⟶ ⟨c⟩ from g)) = f ≫ g := rfl

/-- 2-morphisms `f ⟶ g` of `H(commSquares C)` exist exactly when `f = g`. -/
theorem commSquares_horizontal_twoCell_iff {C : Type u} [Category.{v} C] {a b : C}
    (f g : a ⟶ b) :
    Nonempty ((show (⟨a⟩ : (commSquares C).HorizontalBicategory) ⟶ ⟨b⟩ from f) ⟶
      (show (⟨a⟩ : (commSquares C).HorizontalBicategory) ⟶ ⟨b⟩ from g)) ↔ f = g := by
  constructor
  · rintro ⟨η⟩
    exact (commSquares_globular_iff f g).1 ⟨Subtype.val η, Subtype.property η⟩
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The horizontal opposite reverses horizontal morphisms: `commSquares (Fin 2)^{h-op}` has a
horizontal morphism `1 ⇸ 0` (while `commSquares (Fin 2)` has none). -/
theorem commSquares_hOp_hor_nonempty : Nonempty ((commSquares (Fin 2)).hOp.Hor 1 0) := ⟨f01⟩

theorem commSquares_companion_nonempty {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b) :
    Nonempty ((commSquares C).Companion f) :=
  ⟨{ hom := f
     unit := ⟨(𝟙 a, f), by simp⟩
     counit := ⟨(f, 𝟙 b), by simp⟩
     left_unit := rfl
     right_unit := rfl
     left_counit := rfl
     right_counit := rfl
     unit_counit := by apply Subtype.ext; apply Prod.ext <;> simp
     counit_unit := by apply Subtype.ext; apply Prod.ext <;> simp }⟩

theorem commSquares_companion_hom {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b)
    (c : (commSquares C).Companion f) : c.hom = f := by
  have h1 : c.unit.1.1 = 𝟙 a := c.left_unit
  have h2 : c.unit.1.2 = f := c.right_unit
  have := c.unit.2
  rw [h1, h2] at this
  simpa using this.symm

/-- In `commSquares C` the horizontal morphism `fˇ : b ⟶ a` of a conjoint of `f` is a right
inverse of `f`. -/
theorem commSquares_conjoint_comp {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b)
    (c : (commSquares C).Conjoint f) :
    f ≫ (show b ⟶ a from c.hom) = 𝟙 a := by
  have h1 : c.unit.1.2 = 𝟙 a := c.left_unit
  have h2 : c.unit.1.1 = f := c.right_unit
  have := c.unit.2
  rw [h1, h2] at this
  change 𝟙 a ≫ 𝟙 a = f ≫ c.hom at this
  simpa using this.symm

/-- In `commSquares C` every isomorphism `f` has a conjoint, with horizontal morphism `f⁻¹`. -/
theorem commSquares_conjoint_nonempty_of_isIso {C : Type u} [Category.{v} C] {a b : C}
    (f : a ⟶ b) [IsIso f] : Nonempty ((commSquares C).Conjoint f) :=
  ⟨{ hom := show b ⟶ a from inv f
     unit := ⟨(f, 𝟙 a), by simp [hOp]⟩
     counit := ⟨(𝟙 b, f), by simp [hOp]⟩
     left_unit := rfl
     right_unit := rfl
     left_counit := rfl
     right_counit := rfl
     unit_counit := by apply Subtype.ext; apply Prod.ext <;> simp [hOp]
     counit_unit := by apply Subtype.ext; apply Prod.ext <;> simp [hOp] }⟩

/-- The non-invertible arrow `0 ⟶ 1` of `Fin 2` has no conjoint in `commSquares (Fin 2)`. -/
theorem commSquares_fin2_no_conjoint : ¬ Nonempty ((commSquares (Fin 2)).Conjoint f01) := by
  rintro ⟨c⟩
  exact absurd (leOfHom (show (1 : Fin 2) ⟶ 0 from c.hom)) (by decide)

/-- `commSquares (Fin 2)` is not fibrant. -/
theorem commSquares_fin2_not_fibrant : ¬ (commSquares (Fin 2)).IsFibrant :=
  fun h => commSquares_fin2_no_conjoint (h f01).2

/-- `commSquares G` of a groupoid `G` is fibrant. -/
theorem commSquares_groupoid_isFibrant (G : Type u) [Groupoid.{v} G] :
    (commSquares G).IsFibrant := fun f =>
  ⟨commSquares_companion_nonempty f, commSquares_conjoint_nonempty_of_isIso f⟩

/-- If `commSquares C` is fibrant, every morphism of `C` has a right inverse. -/
theorem commSquares_fibrant_rightInverse {C : Type u} [Category.{v} C]
    (h : (commSquares C).IsFibrant) {a b : C} (f : a ⟶ b) : ∃ g : b ⟶ a, f ≫ g = 𝟙 a := by
  obtain ⟨c⟩ := (h f).2
  exact ⟨_, commSquares_conjoint_comp f c⟩

end CategoryTheory.PseudoDoubleCategory

namespace CategoryTheory.SymmetricMonoidalPseudoDoubleCategory

open PseudoDoubleCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Componentwise check of an equation of commutative squares over a symmetric monoidal `C`. -/
local macro "sq_tac" : tactic =>
  `(tactic| (intros; first | rfl | (apply Subtype.ext; apply Prod.ext <;>
    simp [BraidedCategory.hexagon_forward])))

/-- The symmetric monoidal double category of commutative squares of a symmetric monoidal `C`:
`commSquares C` with `M ⊗ N = M ⊗ₘ N`, squares tensored componentwise, and the structure squares
of `D₁` with sides `(α, α)`, `(λ, λ)`, `(ρ, ρ)`, `(β, β)`, and `(𝟙, 𝟙)` for those of `U`, `⊙`. -/
abbrev commSquaresSymm (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricMonoidalPseudoDoubleCategory.{v} C where
  toPseudoDoubleCategory := commSquares C
  tensorHor M N := M ⊗ₘ N
  tensorSq φ ψ := ⟨(φ.1.1 ⊗ₘ ψ.1.1, φ.1.2 ⊗ₘ ψ.1.2), by
    rw [tensorHom_comp_tensorHom, φ.2, ψ.2, tensorHom_comp_tensorHom]⟩
  tensorAssoc _ _ _ := ⟨((α_ _ _ _).hom, (α_ _ _ _).hom), by simp⟩
  tensorAssocInv _ _ _ := ⟨((α_ _ _ _).inv, (α_ _ _ _).inv), by simp⟩
  tensorLeftUnitor _ := ⟨((λ_ _).hom, (λ_ _).hom), by simp⟩
  tensorLeftUnitorInv _ := ⟨((λ_ _).inv, (λ_ _).inv), by simp⟩
  tensorRightUnitor _ := ⟨((ρ_ _).hom, (ρ_ _).hom), by simp⟩
  tensorRightUnitorInv _ := ⟨((ρ_ _).inv, (ρ_ _).inv), by simp⟩
  braid _ _ := ⟨((β_ _ _).hom, (β_ _ _).hom), by simp⟩
  hIdTensor _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hIdTensorInv _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hCompTensor _ _ _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hCompTensorInv _ _ _ _ := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hCompUnit := ⟨(𝟙 _, 𝟙 _), by simp⟩
  hCompUnitInv := ⟨(𝟙 _, 𝟙 _), by simp⟩
  left_tensorSq := by sq_tac
  right_tensorSq := by sq_tac
  tensorSq_vid := by sq_tac
  tensorSq_vcomp := by sq_tac
  left_tensorAssoc := by sq_tac
  right_tensorAssoc := by sq_tac
  tensorAssoc_tensorAssocInv := by sq_tac
  tensorAssocInv_tensorAssoc := by sq_tac
  tensorAssoc_naturality := by sq_tac
  tensor_pentagon := by sq_tac
  left_tensorLeftUnitor := by sq_tac
  right_tensorLeftUnitor := by sq_tac
  tensorLeftUnitor_inv := by sq_tac
  tensorLeftUnitorInv_hom := by sq_tac
  tensorLeftUnitor_naturality := by sq_tac
  left_tensorRightUnitor := by sq_tac
  right_tensorRightUnitor := by sq_tac
  tensorRightUnitor_inv := by sq_tac
  tensorRightUnitorInv_hom := by sq_tac
  tensorRightUnitor_naturality := by sq_tac
  tensor_triangle := by sq_tac
  left_braid := by sq_tac
  right_braid := by sq_tac
  braid_naturality := by sq_tac
  braid_hexagon := by sq_tac
  braid_braid := by sq_tac
  left_hIdTensor := by sq_tac
  right_hIdTensor := by sq_tac
  hIdTensor_inv := by sq_tac
  hIdTensorInv_hom := by sq_tac
  hIdTensor_naturality := by sq_tac
  hIdTensor_assoc := by sq_tac
  hIdTensor_leftUnitor := by sq_tac
  hIdTensor_rightUnitor := by sq_tac
  hIdTensor_braid := by sq_tac
  left_hCompTensor := by sq_tac
  right_hCompTensor := by sq_tac
  hCompTensor_inv := by sq_tac
  hCompTensorInv_hom := by sq_tac
  hCompTensor_naturality := by sq_tac
  hCompTensor_assoc := by sq_tac
  left_hCompUnit := by sq_tac
  right_hCompUnit := by sq_tac
  hCompUnit_inv := by sq_tac
  hCompUnitInv_hom := by sq_tac
  hCompTensor_leftUnitor := by sq_tac
  hCompTensor_rightUnitor := by sq_tac
  hCompTensor_braid := by sq_tac
  hAssoc_tensor := by sq_tac
  hAssoc_unit := by sq_tac
  hLeftUnitor_tensor := by sq_tac
  hLeftUnitor_unit := by sq_tac
  hRightUnitor_tensor := by sq_tac
  hRightUnitor_unit := by sq_tac

/-- In `commSquaresSymm C` the tensor of the squares with sides `(f, g)` and `(f', g')` has sides
`(f ⊗ₘ f', g ⊗ₘ g')`. -/
theorem commSquaresSymm_tensorSq_sides {a b c d a' b' c' d' : C} {M : a ⟶ b} {N : c ⟶ d}
    {M' : a' ⟶ b'} {N' : c' ⟶ d'} (f : a ⟶ c) (g : b ⟶ d) (f' : a' ⟶ c') (g' : b' ⟶ d')
    (h : M ≫ g = f ≫ N) (h' : M' ≫ g' = f' ≫ N') :
    (commSquaresSymm C).left ((commSquaresSymm C).tensorSq
        (show (commSquaresSymm C).Sq M N from ⟨(f, g), h⟩)
        (show (commSquaresSymm C).Sq M' N' from ⟨(f', g'), h'⟩)) = f ⊗ₘ f' ∧
      (commSquaresSymm C).right ((commSquaresSymm C).tensorSq
        (show (commSquaresSymm C).Sq M N from ⟨(f, g), h⟩)
        (show (commSquaresSymm C).Sq M' N' from ⟨(f', g'), h'⟩)) = g ⊗ₘ g' :=
  ⟨rfl, rfl⟩

/-- The horizontal bicategory of `commSquaresSymm C` is locally discrete: 2-morphisms `M ⟶ N`
exist exactly when `M = N`. -/
theorem commSquaresSymm_horizontal_twoCell_iff {a b : C} (M N : a ⟶ b) :
    Nonempty ((show (⟨a⟩ : (commSquaresSymm C).HorizontalBicategory) ⟶ ⟨b⟩ from M) ⟶
      (show (⟨a⟩ : (commSquaresSymm C).HorizontalBicategory) ⟶ ⟨b⟩ from N)) ↔ M = N := by
  constructor
  · rintro ⟨η⟩
    have h1 : η.1.1.1 = 𝟙 a := η.2.1
    have h2 : η.1.1.2 = 𝟙 b := η.2.2
    have := η.1.2
    rw [h1, h2] at this
    simpa using this
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The symmetry of `D₁` lies over the symmetry of `C`: its left sides compose to the identity. -/
theorem left_braid_comp (D : SymmetricMonoidalPseudoDoubleCategory.{v} C) {a b c d : C}
    (M : D.Hor a b) (N : D.Hor c d) :
    D.left (D.braid M N) ≫ D.left (D.braid N M) = 𝟙 (a ⊗ c) := by
  rw [D.left_braid, D.left_braid, SymmetricCategory.symmetry]

/-- In any `D`, the tensor product of squares is symmetric up to the symmetry squares of `D₁`:
conjugating `ψ ⊗ φ` by the symmetries gives `φ ⊗ ψ`. -/
theorem braid_vcomp_tensorSq_vcomp_braid (D : SymmetricMonoidalPseudoDoubleCategory.{v} C)
    {a b c d a' b' c' d' : C} {M : D.Hor a b} {M' : D.Hor a' b'} {N : D.Hor c d}
    {N' : D.Hor c' d'} (φ : D.Sq M M') (ψ : D.Sq N N') :
    D.vcomp (D.braid M N) (D.vcomp (D.tensorSq ψ φ) (D.braid N' M')) = D.tensorSq φ ψ := by
  rw [← D.vcomp_assoc, ← D.braid_naturality, D.vcomp_assoc, D.braid_braid, D.vcomp_vid]

/-- In any `D`, a symmetry square of `D₁` can be cancelled on the left: it is a monomorphism of
the category `D₁` of squares. -/
theorem braid_vcomp_cancel (D : SymmetricMonoidalPseudoDoubleCategory.{v} C) {a b c d e f : C}
    (M : D.Hor a b) (N : D.Hor c d) {P : D.Hor e f} (φ ψ : D.Sq (D.tensorHor N M) P)
    (h : D.vcomp (D.braid M N) φ = D.vcomp (D.braid M N) ψ) : φ = ψ := by
  have key : ∀ χ : D.Sq (D.tensorHor N M) P,
      D.vcomp (D.braid N M) (D.vcomp (D.braid M N) χ) = χ := fun χ => by
    rw [← D.vcomp_assoc, D.braid_braid, D.vid_vcomp]
  rw [← key φ, h, key ψ]

/-- The category `D₁` of a symmetric monoidal pseudo double category: horizontal 1-morphisms, with
the squares between them. -/
structure Arrows (D : SymmetricMonoidalPseudoDoubleCategory.{v} C) where
  /-- The left and right ends, in `D₀`. -/
  {src tgt : C}
  /-- The horizontal 1-morphism. -/
  hor : D.Hor src tgt

namespace Arrows

variable (D : SymmetricMonoidalPseudoDoubleCategory.{v} C)

instance : Category (Arrows D) where
  Hom M N := D.Sq M.hor N.hor
  id M := D.vid M.hor
  comp φ ψ := D.vcomp φ ψ
  id_comp φ := D.vid_vcomp φ
  comp_id φ := D.vcomp_vid φ
  assoc φ ψ χ := D.vcomp_assoc φ ψ χ

instance : MonoidalCategoryStruct (Arrows D) where
  tensorObj M N := ⟨D.tensorHor M.hor N.hor⟩
  tensorUnit := ⟨D.hId (𝟙_ C)⟩
  whiskerLeft M _ _ φ := D.tensorSq (D.vid M.hor) φ
  whiskerRight φ N := D.tensorSq φ (D.vid N.hor)
  tensorHom φ ψ := D.tensorSq φ ψ
  associator M N P := ⟨D.tensorAssoc M.hor N.hor P.hor, D.tensorAssocInv M.hor N.hor P.hor,
    D.tensorAssoc_tensorAssocInv _ _ _, D.tensorAssocInv_tensorAssoc _ _ _⟩
  leftUnitor M := ⟨D.tensorLeftUnitor M.hor, D.tensorLeftUnitorInv M.hor,
    D.tensorLeftUnitor_inv _, D.tensorLeftUnitorInv_hom _⟩
  rightUnitor M := ⟨D.tensorRightUnitor M.hor, D.tensorRightUnitorInv M.hor,
    D.tensorRightUnitor_inv _, D.tensorRightUnitorInv_hom _⟩

instance : MonoidalCategory (Arrows D) :=
  .ofTensorHom
    (fun M N ↦ D.tensorSq_vid M.hor N.hor)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun φ ψ φ' ψ' ↦ (D.tensorSq_vcomp φ φ' ψ ψ').symm)
    (fun φ ψ χ ↦ D.tensorAssoc_naturality φ ψ χ)
    (fun φ ↦ D.tensorLeftUnitor_naturality φ)
    (fun φ ↦ D.tensorRightUnitor_naturality φ)
    (fun M N P Q ↦ D.tensor_pentagon M.hor N.hor P.hor Q.hor)
    (fun M N ↦ D.tensor_triangle M.hor N.hor)

/-- `D₁` is a symmetric monoidal category in Mathlib's sense. -/
instance : SymmetricCategory (Arrows D) where
  braiding M N :=
    ⟨D.braid M.hor N.hor, D.braid N.hor M.hor, D.braid_braid _ _, D.braid_braid _ _⟩
  braiding_naturality_right M _ _ φ := D.braid_naturality (D.vid M.hor) φ
  braiding_naturality_left φ N := D.braid_naturality φ (D.vid N.hor)
  hexagon_forward M N P := D.braid_hexagon M.hor N.hor P.hor
  hexagon_reverse M N P := by
    let b (X Y : Arrows D) : X ⊗ Y ≅ Y ⊗ X :=
      ⟨D.braid X.hor Y.hor, D.braid Y.hor X.hor, D.braid_braid _ _, D.braid_braid _ _⟩
    have h : α_ P M N ≪≫ b P (M ⊗ N) ≪≫ α_ M N P =
        whiskerRightIso (b P M) N ≪≫ α_ M P N ≪≫ whiskerLeftIso M (b P N) :=
      Iso.ext (D.braid_hexagon P.hor M.hor N.hor)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, Category.assoc] at h'
    exact h'
  symmetry M N := D.braid_braid M.hor N.hor

end Arrows

variable (D : SymmetricMonoidalPseudoDoubleCategory.{v} C)

/-- The argument of Eckmann and Hilton: the tensor product of two horizontal endomorphisms of the
unit object, read as their composite by
`M ⊗ N ≅ (M ⊙ U) ⊗ (U ⊙ N) ≅ (M ⊗ U) ⊙ (U ⊗ N) ≅ M ⊙ N`. -/
def merge (M N : D.Hor (𝟙_ C) (𝟙_ C)) : D.Sq (D.tensorHor M N) (D.hComp M N) :=
  D.vcomp (D.tensorSq (D.hRightUnitorInv M) (D.hLeftUnitorInv N))
    (D.vcomp (D.hCompTensor M (D.hId _) (D.hId _) N)
      (D.hCompSq (D.tensorRightUnitor M) (D.tensorLeftUnitor N)
        (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])))

/-- The same in the other order, by
`M ⊗ N ≅ (U ⊙ M) ⊗ (N ⊙ U) ≅ (U ⊗ N) ⊙ (M ⊗ U) ≅ N ⊙ M`. -/
def mergeSwap (M N : D.Hor (𝟙_ C) (𝟙_ C)) : D.Sq (D.tensorHor M N) (D.hComp N M) :=
  D.vcomp (D.tensorSq (D.hLeftUnitorInv M) (D.hRightUnitorInv N))
    (D.vcomp (D.hCompTensor (D.hId _) M N (D.hId _))
      (D.hCompSq (D.tensorLeftUnitor N) (D.tensorRightUnitor M)
        (by rw [D.left_tensorLeftUnitor, D.right_tensorRightUnitor, unitors_equal])))

/-- The two readings of `M ⊗ N` as a composite differ by the symmetry of `D₁`. -/
theorem braid_vcomp_merge (M N : D.Hor (𝟙_ C) (𝟙_ C)) :
    D.vcomp (D.braid M N) (merge D N M) = mergeSwap D M N := by
  have h₁ : D.vcomp (D.braid (D.hId (𝟙_ C)) N) (D.tensorRightUnitor N) = D.tensorLeftUnitor N :=
    braiding_rightUnitor (C := Arrows D) ⟨N⟩
  have h₂ : D.vcomp (D.braid M (D.hId (𝟙_ C))) (D.tensorLeftUnitor M) = D.tensorRightUnitor M :=
    braiding_leftUnitor (C := Arrows D) ⟨M⟩
  unfold merge mergeSwap
  rw [← D.vcomp_assoc, ← D.braid_naturality, D.vcomp_assoc, ← D.vcomp_assoc (D.braid _ _),
    ← D.hCompTensor_braid, D.vcomp_assoc, D.hCompSq_vcomp]
  simp only [h₁, h₂]

/-- The unit square of `⊙` is a horizontal unitor. -/
theorem hCompUnit_eq : D.hCompUnit = D.hRightUnitorInv (D.hId (𝟙_ C)) := by
  rw [← D.vcomp_vid D.hCompUnit, ← D.hRightUnitor_hRightUnitorInv, ← D.vcomp_assoc,
    D.hRightUnitor_unit, D.vid_vcomp]

/-- The right unitor of a composite is that of its second factor. -/
theorem hRightUnitorInv_hComp {a b c : C} (M : D.Hor b c) (N : D.Hor a b) :
    D.vcomp (D.hRightUnitorInv (D.hComp M N)) (D.hAssoc M N (D.hId a)) =
      D.hCompSq (D.vid M) (D.hRightUnitorInv N) (by rw [D.left_vid, D.right_hRightUnitorInv]) := by
  have h := congrArg Subtype.val (Bicategory.leftUnitor_comp_inv
    (B := D.toPseudoDoubleCategory.HorizontalBicategory) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) N M)
  change D.hRightUnitorInv (D.hComp M N) =
    D.vcomp (D.hCompSq (D.vid M) (D.hRightUnitorInv N) _) (D.hAssocInv M N (D.hId a)) at h
  rw [h, D.vcomp_assoc, D.hAssocInv_hAssoc, D.vcomp_vid]

/-- The triangle of the horizontal unitors, read with their inverses. -/
theorem hCompSq_hRightUnitorInv_hAssoc {a b c : C} (M : D.Hor b c) (N : D.Hor a b) :
    D.vcomp (D.hCompSq (D.hRightUnitorInv M) (D.vid N)
        (by rw [D.left_hRightUnitorInv, D.right_vid])) (D.hAssoc M (D.hId b) N) =
      D.hCompSq (D.vid M) (D.hLeftUnitorInv N) (by rw [D.left_vid, D.right_hLeftUnitorInv]) :=
  congrArg Subtype.val (Bicategory.triangle_assoc_comp_left_inv
    (B := D.toPseudoDoubleCategory.HorizontalBicategory) (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) N M)

/-- The right side of `merge` is the unitor of the unit object. -/
theorem right_merge (M N : D.Hor (𝟙_ C) (𝟙_ C)) : D.right (merge D M N) = (ρ_ (𝟙_ C)).hom := by
  simp only [merge, D.right_vcomp, D.right_tensorSq, D.right_hRightUnitorInv,
    D.right_hLeftUnitorInv, D.right_hCompTensor, D.right_hCompSq, D.right_tensorRightUnitor,
    id_tensorHom_id, Category.id_comp]

/-- Replacing a composite of two squares inside a longer one. -/
theorem vcomp_reassoc {a b c d e f g h : C} {M : D.Hor a b} {N : D.Hor c d} {P : D.Hor e f}
    {Q : D.Hor g h} {φ : D.Sq M N} {ψ : D.Sq N P} {χ : D.Sq M P} (e : D.vcomp φ ψ = χ)
    (ω : D.Sq P Q) : D.vcomp φ (D.vcomp ψ ω) = D.vcomp χ ω := by
  rw [← D.vcomp_assoc, e]

/-- Reading `(M ⊙ N) ⊗ P` as a composite and rebracketing it takes `N` and `P` together. -/
theorem merge_hComp_vcomp_hAssoc (M N P : D.Hor (𝟙_ C) (𝟙_ C)) :
    D.vcomp (merge D (D.hComp M N) P) (D.hAssoc M N P) =
      D.vcomp (D.tensorSq (D.vid (D.hComp M N)) (D.hLeftUnitorInv P))
        (D.vcomp (D.hCompTensor M N (D.hId _) P)
          (D.hCompSq (D.tensorRightUnitor M) (merge D N P)
            (by rw [D.left_tensorRightUnitor, right_merge]))) := by
  have e₁ : D.hCompSq (D.tensorRightUnitor (D.hComp M N)) (D.tensorLeftUnitor P)
      (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal]) =
      D.vcomp (D.hCompSq (D.tensorSq (D.vid (D.hComp M N)) D.hCompUnit)
          (D.tensorSq (D.vid (D.hId _)) (D.vid P))
          (by simp [D.left_tensorSq, D.left_hCompUnit, D.right_tensorSq, D.left_vid, D.right_vid]))
        (D.vcomp (D.hCompSq (D.hCompTensor M N (D.hId _) (D.hId _))
            (D.vid (D.tensorHor (D.hId _) P)) (by rw [D.left_hCompTensor, D.right_vid]))
          (D.hCompSq (D.hCompSq (D.tensorRightUnitor M) (D.tensorRightUnitor N)
              (by rw [D.left_tensorRightUnitor, D.right_tensorRightUnitor]))
            (D.tensorLeftUnitor P)
            (by rw [D.left_hCompSq, D.left_tensorRightUnitor, D.right_tensorLeftUnitor,
              unitors_equal]))) := by
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]
    simp only [D.tensorSq_vid, D.vid_vcomp, D.hCompTensor_rightUnitor]
  have e₂ := D.hCompTensor_naturality (D.vid (D.hComp M N)) (D.vid (D.hId (𝟙_ C))) D.hCompUnit
    (D.vid P) (by rw [D.left_vid, D.right_vid]) (by rw [D.left_hCompUnit, D.right_vid])
  have e₃ := D.hAssoc_naturality (D.tensorRightUnitor M) (D.tensorRightUnitor N)
    (D.tensorLeftUnitor P) (by rw [D.left_tensorRightUnitor, D.right_tensorRightUnitor])
    (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])
  have e₄ := D.hAssoc_tensor M N (D.hId _) (D.hId _) (D.hId _) P
  have e₅ := D.hCompTensor_naturality (D.vid M) (D.hRightUnitorInv N) (D.vid (D.hId (𝟙_ C)))
    (D.hLeftUnitorInv P) (by rw [D.left_vid, D.right_hRightUnitorInv])
    (by rw [D.left_vid, D.right_hLeftUnitorInv])
  have e₆ : D.vcomp (D.hCompSq D.hCompUnit (D.vid P) (by rw [D.left_hCompUnit, D.right_vid]))
      (D.hAssoc (D.hId (𝟙_ C)) (D.hId (𝟙_ C)) P) =
        D.hCompSq (D.vid (D.hId (𝟙_ C))) (D.hLeftUnitorInv P)
          (by rw [D.left_vid, D.right_hLeftUnitorInv]) := by
    simp only [hCompUnit_eq]
    exact hCompSq_hRightUnitorInv_hAssoc D (D.hId (𝟙_ C)) P
  have e₇ : D.hCompSq (D.tensorRightUnitor M) (merge D N P)
      (by rw [D.left_tensorRightUnitor, right_merge]) =
      D.vcomp (D.hCompSq (D.tensorSq (D.vid M) (D.vid (D.hId (𝟙_ C))))
          (D.tensorSq (D.hRightUnitorInv N) (D.hLeftUnitorInv P))
          (by simp [D.left_tensorSq, D.right_tensorSq, D.left_vid, D.right_hRightUnitorInv,
            D.right_hLeftUnitorInv]))
        (D.vcomp (D.hCompSq (D.vid (D.tensorHor M (D.hId (𝟙_ C))))
            (D.hCompTensor N (D.hId (𝟙_ C)) (D.hId (𝟙_ C)) P)
            (by rw [D.left_vid, D.right_hCompTensor]))
          (D.hCompSq (D.tensorRightUnitor M) (D.hCompSq (D.tensorRightUnitor N)
              (D.tensorLeftUnitor P)
              (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal]))
            (by rw [D.left_tensorRightUnitor, D.right_hCompSq, D.right_tensorRightUnitor]))) := by
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]
    simp only [D.tensorSq_vid, D.vid_vcomp, merge]
  have e₈ : D.vcomp (D.tensorSq (D.hRightUnitorInv (D.hComp M N)) (D.hLeftUnitorInv P))
      (D.vcomp (D.tensorSq (D.hCompSq (D.vid (D.hComp M N)) (D.vid (D.hId (𝟙_ C)))
            (by rw [D.left_vid, D.right_vid]))
          (D.hCompSq D.hCompUnit (D.vid P) (by rw [D.left_hCompUnit, D.right_vid])))
        (D.tensorSq (D.hAssoc M N (D.hId (𝟙_ C))) (D.hAssoc (D.hId (𝟙_ C)) (D.hId (𝟙_ C)) P))) =
      D.vcomp (D.tensorSq (D.vid (D.hComp M N)) (D.hLeftUnitorInv P))
        (D.tensorSq (D.hCompSq (D.vid M) (D.hRightUnitorInv N)
            (by rw [D.left_vid, D.right_hRightUnitorInv]))
          (D.hCompSq (D.vid (D.hId (𝟙_ C))) (D.hLeftUnitorInv P)
            (by rw [D.left_vid, D.right_hLeftUnitorInv]))) := by
    simp only [← D.tensorSq_vcomp, D.hCompSq_vid, D.vid_vcomp, e₆, hRightUnitorInv_hComp]
  rw [e₇]
  conv_lhs => rw [merge, e₁]
  simp only [D.vcomp_assoc]
  rw [e₃, vcomp_reassoc D e₂.symm, D.vcomp_assoc,
    ← D.vcomp_assoc (D.hCompSq (D.hCompTensor _ _ _ _) _ _), vcomp_reassoc D e₄,
    vcomp_reassoc D e₅.symm]
  simp only [← D.vcomp_assoc] at e₈ ⊢
  rw [e₈]

/-- Reading `N ⊗ P` as a composite commutes with the horizontal left unitors. -/
theorem hLeftUnitorInv_merge (N P : D.Hor (𝟙_ C) (𝟙_ C)) :
    D.vcomp (D.tensorSq (D.hLeftUnitorInv N) (D.hLeftUnitorInv P))
      (D.vcomp (D.hCompTensor (D.hId _) N (D.hId _) P)
        (D.hCompSq (D.tensorLeftUnitor (D.hId (𝟙_ C))) (merge D N P)
          (by rw [D.left_tensorLeftUnitor, right_merge, unitors_equal]))) =
      D.vcomp (merge D N P) (D.hLeftUnitorInv (D.hComp N P)) := by
  have g₁ := D.hLeftUnitor_tensor N P
  have g₂ : D.hCompSq (D.tensorLeftUnitor (D.hId (𝟙_ C))) (merge D N P)
      (by rw [D.left_tensorLeftUnitor, right_merge, unitors_equal]) =
      D.vcomp (D.hCompSq (D.hIdTensor (𝟙_ C) (𝟙_ C)) (D.vid (D.tensorHor N P))
          (by rw [D.left_hIdTensor, D.right_vid]))
        (D.hCompSq (D.hIdSq (D.right (merge D N P))) (merge D N P) (D.left_hIdSq _)) := by
    rw [D.hCompSq_vcomp]
    simp only [right_merge, ← unitors_equal, D.hIdTensor_leftUnitor, D.vid_vcomp]
  have g₃ : D.vcomp (D.vcomp (D.tensorSq (D.hLeftUnitorInv N) (D.hLeftUnitorInv P))
      (D.vcomp (D.hCompTensor (D.hId _) N (D.hId _) P)
        (D.hCompSq (D.tensorLeftUnitor (D.hId (𝟙_ C))) (merge D N P)
          (by rw [D.left_tensorLeftUnitor, right_merge, unitors_equal]))))
        (D.hLeftUnitor (D.hComp N P)) = merge D N P := by
    rw [g₂]
    simp only [D.vcomp_assoc]
    rw [D.hLeftUnitor_naturality, ← D.vcomp_assoc (D.hCompSq _ _ _), vcomp_reassoc D g₁,
      ← D.vcomp_assoc, ← D.tensorSq_vcomp]
    simp only [D.hLeftUnitorInv_hLeftUnitor, D.tensorSq_vid, D.vid_vcomp]
  rw [← D.vcomp_vid (D.vcomp (D.tensorSq _ _) _), ← D.hLeftUnitor_hLeftUnitorInv,
    ← D.vcomp_assoc, g₃]

/-- Rebracketing `M ⊗ N ⊗ P` and reading it as a composite. -/
theorem tensorAssoc_merge (M N P : D.Hor (𝟙_ C) (𝟙_ C)) :
    D.vcomp (D.tensorAssoc M N P) (D.vcomp (D.tensorSq (D.vid M) (merge D N P))
      (merge D M (D.hComp N P))) =
      D.vcomp (D.tensorSq (merge D M N) (D.hLeftUnitorInv P))
        (D.vcomp (D.hCompTensor M N (D.hId _) P)
          (D.hCompSq (D.tensorRightUnitor M) (merge D N P)
            (by rw [D.left_tensorRightUnitor, right_merge]))) := by
  have u : 𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom := by monoidal
  have f₁ := D.hCompTensor_naturality (D.tensorRightUnitor M) (D.tensorLeftUnitor N)
    (D.vid (D.hId (𝟙_ C))) (D.vid P)
    (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])
    (by rw [D.left_vid, D.right_vid])
  have f₂ := D.hCompTensor_assoc M (D.hId _) (D.hId _) N (D.hId _) P
  have f₃ : D.vcomp (D.tensorAssoc (D.hId (𝟙_ C)) N P) (D.tensorLeftUnitor (D.tensorHor N P)) =
      D.tensorSq (D.tensorLeftUnitor N) (D.vid P) :=
    (leftUnitor_whiskerRight (C := Arrows D) ⟨N⟩ ⟨P⟩).symm
  have f₄ := D.tensor_triangle M (D.hId (𝟙_ C))
  have f₅ := D.hCompTensor_naturality (D.vid M) (D.vid (D.hId (𝟙_ C)))
    (D.tensorLeftUnitor (D.hId (𝟙_ C))) (merge D N P)
    (by rw [D.left_vid, D.right_vid]) (by rw [D.left_tensorLeftUnitor, right_merge, unitors_equal])
  have f₆ := D.tensorLeftUnitor_naturality (merge D N P)
  have f₇ := D.tensorAssoc_naturality (D.hRightUnitorInv M) (D.hLeftUnitorInv N)
    (D.hLeftUnitorInv P)
  have k₁ : D.hCompSq (D.tensorSq (D.tensorRightUnitor M) (D.vid (D.hId (𝟙_ C))))
      (D.tensorSq (D.tensorLeftUnitor N) (D.vid P))
      (by rw [D.left_tensorSq, D.right_tensorSq, D.left_tensorRightUnitor,
        D.right_tensorLeftUnitor, unitors_equal, D.left_vid, D.right_vid]) =
      D.vcomp (D.hCompSq (D.tensorAssoc M (D.hId (𝟙_ C)) (D.hId (𝟙_ C)))
          (D.tensorAssoc (D.hId (𝟙_ C)) N P) (by rw [D.left_tensorAssoc, D.right_tensorAssoc]))
        (D.hCompSq (D.tensorSq (D.vid M) (D.tensorLeftUnitor (D.hId (𝟙_ C))))
          (D.tensorLeftUnitor (D.tensorHor N P))
          (by rw [D.left_tensorSq, D.left_vid, D.left_tensorLeftUnitor,
            D.right_tensorLeftUnitor, u])) := by
    rw [D.hCompSq_vcomp]
    simp only [f₃, f₄]
  have k₂ : D.vcomp (D.hCompSq (D.tensorSq (D.vid M) (D.tensorLeftUnitor (D.hId (𝟙_ C))))
          (D.tensorLeftUnitor (D.tensorHor N P))
          (by rw [D.left_tensorSq, D.left_vid, D.left_tensorLeftUnitor,
            D.right_tensorLeftUnitor, u]))
        (D.hCompSq (D.tensorRightUnitor M) (merge D N P)
            (by rw [D.left_tensorRightUnitor, right_merge])) =
      D.vcomp (D.hCompSq (D.tensorSq (D.vid M) (D.tensorLeftUnitor (D.hId (𝟙_ C))))
          (D.tensorSq (D.vid (D.hId (𝟙_ C))) (merge D N P))
          (by rw [D.left_tensorSq, D.right_tensorSq, D.left_tensorLeftUnitor, right_merge,
            unitors_equal, D.left_vid, D.right_vid]))
        (D.hCompSq (D.tensorRightUnitor M) (D.tensorLeftUnitor (D.hComp N P))
          (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])) := by
    rw [D.hCompSq_vcomp, D.hCompSq_vcomp]
    simp only [f₆]
  have k₃ : D.tensorSq (merge D M N) (D.hLeftUnitorInv P) =
      D.vcomp (D.tensorSq (D.tensorSq (D.hRightUnitorInv M) (D.hLeftUnitorInv N))
          (D.hLeftUnitorInv P))
        (D.vcomp (D.tensorSq (D.hCompTensor M (D.hId _) (D.hId _) N) (D.vid (D.hComp (D.hId _) P)))
          (D.tensorSq (D.hCompSq (D.tensorRightUnitor M) (D.tensorLeftUnitor N)
              (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal]))
            (D.hCompSq (D.vid (D.hId (𝟙_ C))) (D.vid P) (by rw [D.left_vid, D.right_vid])))) := by
    rw [← D.tensorSq_vcomp, ← D.tensorSq_vcomp, D.hCompSq_vid, D.vcomp_vid, D.vcomp_vid, merge]
  have k₄ : D.vcomp (D.tensorSq (D.hRightUnitorInv M) (D.tensorSq (D.hLeftUnitorInv N)
        (D.hLeftUnitorInv P)))
      (D.vcomp (D.tensorSq (D.vid (D.hComp M (D.hId _))) (D.hCompTensor (D.hId _) N (D.hId _) P))
        (D.tensorSq (D.hCompSq (D.vid M) (D.vid (D.hId (𝟙_ C))) (by rw [D.left_vid, D.right_vid]))
          (D.hCompSq (D.tensorLeftUnitor (D.hId (𝟙_ C))) (merge D N P)
            (by rw [D.left_tensorLeftUnitor, right_merge, unitors_equal])))) =
      D.vcomp (D.tensorSq (D.vid M) (merge D N P))
        (D.tensorSq (D.hRightUnitorInv M) (D.hLeftUnitorInv (D.hComp N P))) := by
    rw [← D.tensorSq_vcomp, ← D.tensorSq_vcomp, ← D.tensorSq_vcomp, hLeftUnitorInv_merge,
      D.hCompSq_vid, D.vcomp_vid, D.vcomp_vid, D.vid_vcomp]
  have f₂' := congrArg (fun φ ↦ D.vcomp φ (D.vcomp
    (D.hCompSq (D.tensorSq (D.vid M) (D.tensorLeftUnitor (D.hId (𝟙_ C))))
      (D.tensorSq (D.vid (D.hId (𝟙_ C))) (merge D N P))
      (by rw [D.left_tensorSq, D.right_tensorSq, D.left_tensorLeftUnitor, right_merge,
        unitors_equal, D.left_vid, D.right_vid]))
    (D.hCompSq (D.tensorRightUnitor M) (D.tensorLeftUnitor (D.hComp N P))
      (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])))) f₂
  have k₄' := congrArg (fun φ ↦ D.vcomp φ (D.vcomp
    (D.hCompTensor M (D.hId _) (D.hId _) (D.hComp N P))
    (D.hCompSq (D.tensorRightUnitor M) (D.tensorLeftUnitor (D.hComp N P))
      (by rw [D.left_tensorRightUnitor, D.right_tensorLeftUnitor, unitors_equal])))) k₄
  simp only [D.vcomp_assoc] at f₂' k₄'
  rw [k₃]
  simp only [D.vcomp_assoc]
  rw [vcomp_reassoc D f₁, k₁]
  simp only [D.vcomp_assoc]
  rw [k₂, f₂', vcomp_reassoc D f₇, D.vcomp_assoc, vcomp_reassoc D f₅.symm, D.vcomp_assoc, k₄']
  rfl

/-- Reading tensor products as composites takes the associator of `⊗` to that of `⊙`. -/
theorem merge_assoc (M N P : D.Hor (𝟙_ C) (𝟙_ C)) :
    D.vcomp (D.tensorSq (merge D M N) (D.vid P))
      (D.vcomp (merge D (D.hComp M N) P) (D.hAssoc M N P)) =
      D.vcomp (D.tensorAssoc M N P)
        (D.vcomp (D.tensorSq (D.vid M) (merge D N P)) (merge D M (D.hComp N P))) := by
  rw [tensorAssoc_merge, merge_hComp_vcomp_hAssoc, ← D.vcomp_assoc, ← D.tensorSq_vcomp,
    D.vcomp_vid, D.vid_vcomp]

end CategoryTheory.SymmetricMonoidalPseudoDoubleCategory

namespace CategoryTheory.PseudoDoubleCategory

/-- Ehresmann's double category of commutative squares of sets: objects sets, vertical and
horizontal 1-morphisms functions, squares commutative squares of functions, `M ⊙ N = N ≫ M`. -/
abbrev commSquaresType : PseudoDoubleCategory Type := commSquares Type

/-- Horizontal 1-morphisms `ℕ ⇸ ℕ` of `commSquaresType` are the morphisms `ℕ ⟶ ℕ` of `Type`. -/
theorem commSquaresType_hor : commSquaresType.Hor ℕ ℕ = (ℕ ⟶ ℕ) := rfl

/-- The successor function as a morphism `ℕ ⟶ ℕ` of `Type`. -/
def succHom : (ℕ : Type) ⟶ ℕ := TypeCat.ofHom Nat.succ

/-- The vertical identity square on `succ : ℕ ⇸ ℕ` in `commSquaresType` is globular: both of its
sides are `𝟙 ℕ`. -/
theorem isGlobular_vid_succ : commSquaresType.IsGlobular (commSquaresType.vid succHom) :=
  ⟨commSquaresType.left_vid succHom, commSquaresType.right_vid succHom⟩

/-- `ℕ` as an object of the horizontal bicategory `H(commSquaresType)`. -/
def natObj : commSquaresType.HorizontalBicategory := ⟨ℕ⟩

/-- The 1-morphisms `natObj ⟶ natObj` of `H(commSquaresType)` are the morphisms `ℕ ⟶ ℕ` of
`Type`. -/
theorem natObj_hom : (natObj ⟶ natObj) = (ℕ ⟶ ℕ) := rfl

def commSquaresCompanion {C : Type u} [Category.{v} C] {a b : C} (f : a ⟶ b) :
    (commSquares C).Companion f where
  hom := f
  unit := ⟨(𝟙 a, f), by simp⟩
  counit := ⟨(f, 𝟙 b), by simp⟩
  left_unit := rfl
  right_unit := rfl
  left_counit := rfl
  right_counit := rfl
  unit_counit := by apply Subtype.ext; apply Prod.ext <;> simp
  counit_unit := by apply Subtype.ext; apply Prod.ext <;> simp

def companionSucc : commSquaresType.Companion succHom := commSquaresCompanion succHom

end CategoryTheory.PseudoDoubleCategory

namespace CategoryTheory.PseudoDoubleCategory

/-- The pseudo double category of spans of sets: objects sets, vertical 1-morphisms functions,
a horizontal `a ⇸ b` a span `a ← X → b`, a square a map of apexes over its two sides, `M ⊙ N`
the pullback of spans, the associator `(z, (y, x)) ↦ ((z, y), x)` for `x : M.X`, `y : N.X`,
`z : P.X`. -/
def spanSets : PseudoDoubleCategory.{1} Type where
  Hor := CanonModels.SpanSets.Span
  Sq := CanonModels.SpanSets.Sq
  left := CanonModels.SpanSets.left
  right := CanonModels.SpanSets.right
  vid := CanonModels.SpanSets.vid
  vcomp := CanonModels.SpanSets.vcomp
  left_vid := CanonModels.SpanSets.left_vid
  right_vid := CanonModels.SpanSets.right_vid
  left_vcomp := CanonModels.SpanSets.left_vcomp
  right_vcomp := CanonModels.SpanSets.right_vcomp
  vid_vcomp := CanonModels.SpanSets.vid_vcomp
  vcomp_vid := CanonModels.SpanSets.vcomp_vid
  vcomp_assoc := CanonModels.SpanSets.vcomp_assoc
  hId := CanonModels.SpanSets.hId
  hIdSq := CanonModels.SpanSets.hIdSq
  left_hIdSq := CanonModels.SpanSets.left_hIdSq
  right_hIdSq := CanonModels.SpanSets.right_hIdSq
  hIdSq_id := CanonModels.SpanSets.hIdSq_id
  hIdSq_comp := CanonModels.SpanSets.hIdSq_comp
  hComp := CanonModels.SpanSets.hComp
  hCompSq := CanonModels.SpanSets.hCompSq
  left_hCompSq := CanonModels.SpanSets.left_hCompSq
  right_hCompSq := CanonModels.SpanSets.right_hCompSq
  hCompSq_vid M N := CanonModels.SpanSets.hCompSq_vid M N _
  hCompSq_vcomp φ φ' ψ ψ' h h' := CanonModels.SpanSets.hCompSq_vcomp φ φ' ψ ψ' h h' _
  hAssoc := CanonModels.SpanSets.hAssoc
  hAssocInv := CanonModels.SpanSets.hAssocInv
  left_hAssoc := CanonModels.SpanSets.left_hAssoc
  right_hAssoc := CanonModels.SpanSets.right_hAssoc
  left_hAssocInv := CanonModels.SpanSets.left_hAssocInv
  right_hAssocInv := CanonModels.SpanSets.right_hAssocInv
  hAssoc_hAssocInv := CanonModels.SpanSets.hAssoc_hAssocInv
  hAssocInv_hAssoc := CanonModels.SpanSets.hAssocInv_hAssoc
  hAssoc_naturality φ ψ χ h₁ h₂ := CanonModels.SpanSets.hAssoc_naturality φ ψ χ h₁ h₂ _ _
  hLeftUnitor := CanonModels.SpanSets.hLeftUnitor
  hLeftUnitorInv := CanonModels.SpanSets.hLeftUnitorInv
  left_hLeftUnitor := CanonModels.SpanSets.left_hLeftUnitor
  right_hLeftUnitor := CanonModels.SpanSets.right_hLeftUnitor
  left_hLeftUnitorInv := CanonModels.SpanSets.left_hLeftUnitorInv
  right_hLeftUnitorInv := CanonModels.SpanSets.right_hLeftUnitorInv
  hLeftUnitor_hLeftUnitorInv := CanonModels.SpanSets.hLeftUnitor_hLeftUnitorInv
  hLeftUnitorInv_hLeftUnitor := CanonModels.SpanSets.hLeftUnitorInv_hLeftUnitor
  hLeftUnitor_naturality φ := CanonModels.SpanSets.hLeftUnitor_naturality φ _
  hRightUnitor := CanonModels.SpanSets.hRightUnitor
  hRightUnitorInv := CanonModels.SpanSets.hRightUnitorInv
  left_hRightUnitor := CanonModels.SpanSets.left_hRightUnitor
  right_hRightUnitor := CanonModels.SpanSets.right_hRightUnitor
  left_hRightUnitorInv := CanonModels.SpanSets.left_hRightUnitorInv
  right_hRightUnitorInv := CanonModels.SpanSets.right_hRightUnitorInv
  hRightUnitor_hRightUnitorInv := CanonModels.SpanSets.hRightUnitor_hRightUnitorInv
  hRightUnitorInv_hRightUnitor := CanonModels.SpanSets.hRightUnitorInv_hRightUnitor
  hRightUnitor_naturality φ := CanonModels.SpanSets.hRightUnitor_naturality φ _
  pentagon M N P Q := CanonModels.SpanSets.pentagon M N P Q _ _
  triangle M N := CanonModels.SpanSets.triangle M N _ _

/-- The two-sheeted span `ℕ ← ℕ × Bool → ℕ`, both legs the first projection: two parallel
copies of the identity span on `ℕ`. -/
def twoSheet : spanSets.Hor ℕ ℕ := ⟨ℕ × Bool, fun p => p.1, fun p => p.1⟩

/-- The square `twoSheet ⇒ twoSheet` that exchanges the two sheets, `(n, b) ↦ (n, !b)`, with
both vertical sides the identity of `ℕ`. -/
def flipSq : spanSets.Sq twoSheet twoSheet :=
  ⟨id, id, fun p => (p.1, !p.2), fun _ => rfl, fun _ => rfl⟩

/-- In the pseudo double category of spans of sets, the sheet exchange of `ℕ ← ℕ × Bool → ℕ`
is globular: both of its sides are `𝟙 ℕ`. By `flipSq_ne_vid` it is not a vertical identity
square. -/
theorem isGlobular_flipSq : spanSets.IsGlobular flipSq := ⟨rfl, rfl⟩

/-- The sheet exchange sends `(3, true)` to `(3, false)`. -/
theorem flipSq_apply : CanonModels.SpanSets.Sq.k flipSq (3, true) = (3, false) := rfl

/-- The first clause holds of any two globular squares in any `D` (`homCategory`). The check at
the model is the second: the sheet exchange composed with itself is the vertical identity of
`twoSheet`. -/
theorem isGlobular_vcomp_flipSq : spanSets.IsGlobular (spanSets.vcomp flipSq flipSq) ∧
    spanSets.vcomp flipSq flipSq = spanSets.vid twoSheet :=
  ⟨⟨rfl, rfl⟩,
    CanonModels.SpanSets.Sq.ext' rfl rfl (funext fun p => Prod.ext rfl (Bool.not_not p.2))⟩

/-- The fields `left_hAssoc`, `right_hAssoc` read at the model (true in every `D`; that the two
ends differ is not proved): the associator of spans at `twoSheet`, from
`(twoSheet ⊙ twoSheet) ⊙ twoSheet` to `twoSheet ⊙ (twoSheet ⊙ twoSheet)`. -/
theorem isGlobular_hAssoc_twoSheet :
    spanSets.IsGlobular (spanSets.hAssoc twoSheet twoSheet twoSheet) := ⟨rfl, rfl⟩

/-- Separation from the square on record: the sheet exchange is not the vertical identity
square, while `isGlobular_vid_succ` is one. -/
theorem flipSq_ne_vid : flipSq ≠ spanSets.vid twoSheet := fun h => by
  have := congrArg (fun φ : spanSets.Sq twoSheet twoSheet =>
    (CanonModels.SpanSets.Sq.k φ (0, true)).2) h
  exact Bool.false_ne_true this

/-- Non-example in `commSquaresType`: the unit square of `succ` is not globular, since
`succ ≠ 𝟙 ℕ`. -/
theorem not_isGlobular_hIdSq_succ : ¬ commSquaresType.IsGlobular (commSquaresType.hIdSq succHom) :=
  fun h => Nat.succ_ne_zero 0
    (congrArg (fun f : (ℕ : Type) ⟶ ℕ => f 0) ((isGlobular_hIdSq_iff _ succHom).1 h))

/-- In `commSquaresType` any two globular squares `succ ⇒ succ` are equal (both are the vertical
identity), whereas in `spanSets` the sheet exchange and the identity are distinct. -/
theorem commSquaresType_globular_eq (φ ψ : commSquaresType.Sq succHom succHom)
    (hφ : commSquaresType.IsGlobular φ) (hψ : commSquaresType.IsGlobular ψ) : φ = ψ :=
  Subtype.ext (Prod.ext (hφ.1.trans hψ.1.symm) (hφ.2.trans hψ.2.symm))

/-- `ℕ` as an object of the horizontal bicategory `H(spanSets)` of spans of sets: its
1-morphisms are spans of sets, its 2-morphisms globular maps of spans. The checks below are on
the `Bicategory` instance of `H(spanSets)` (`flipH_ne_id`, `whisker_flipH_apply`,
`associator_twoSheetH_apply`, `comp_order_succGraph_doubleGraph`). -/
def spanNat : spanSets.HorizontalBicategory := ⟨ℕ⟩

/-- The graph of `succ` as a span `ℕ ← ℕ → ℕ`, a 1-morphism `spanNat ⟶ spanNat` of `H(D)`. -/
def succGraph : spanNat ⟶ spanNat := ⟨ℕ, id, Nat.succ⟩

/-- The two-sheeted span as a 1-morphism `spanNat ⟶ spanNat` of `H(spanSets)`. -/
def twoSheetH : spanNat ⟶ spanNat := twoSheet

/-- The span `ℕ ← ∅ → ℕ` with empty apex, a 1-morphism `spanNat ⟶ spanNat`. -/
def emptyGraph : spanNat ⟶ spanNat := ⟨Empty, Empty.elim, Empty.elim⟩

/-- Composition in `H(spanSets)` is the pullback (`f ≫ g = g ⊙ f` is the definition in any `D`;
`f = g` here does not test the order): the apex of
`succGraph ≫ succGraph` is `{(m, n) | succ m = n}`, and its target leg sends `(0, 1)` to `2`. -/
theorem succGraph_comp_succGraph :
    (succGraph ≫ succGraph) = spanSets.hComp succGraph succGraph ∧
    CanonModels.SpanSets.Span.X (succGraph ≫ succGraph) = {p : ℕ × ℕ // Nat.succ p.1 = p.2} ∧
    (CanonModels.SpanSets.Span.t (succGraph ≫ succGraph) :
      {p : ℕ × ℕ // Nat.succ p.1 = p.2} → ℕ) ⟨((0 : ℕ), (1 : ℕ)), rfl⟩ = (2 : ℕ) :=
  ⟨rfl, rfl, rfl⟩

/-- The sheet exchange as a 2-morphism `twoSheetH ⟶ twoSheetH` of `H(spanSets)`. -/
def flipH : twoSheetH ⟶ twoSheetH := ⟨flipSq, isGlobular_flipSq⟩

/-- A check on the `Bicategory` instance of `H(spanSets)`: the 2-morphism `flipH` composed
vertically with itself is `𝟙 twoSheetH`. -/
theorem spanNat_bicategory : flipH ≫ flipH = 𝟙 twoSheetH := Subtype.ext isGlobular_vcomp_flipSq.2

/-- The sheet exchange `flipH` composed with itself is `𝟙 twoSheetH`: the same statement as
`spanNat_bicategory`, named for what it states rather than for the bicategory. -/
theorem flipH_comp_flipH : flipH ≫ flipH = 𝟙 twoSheetH := Subtype.ext isGlobular_vcomp_flipSq.2

/-- `H(spanSets)` is not locally thin: `flipH` and `𝟙 twoSheetH` are distinct parallel
2-morphisms. -/
theorem flipH_ne_id : flipH ≠ 𝟙 twoSheetH := fun h => flipSq_ne_vid (congrArg Subtype.val h)

/-- Two 1-morphisms `spanNat ⟶ spanNat` with no 2-morphism between them: there is no globular
square from the identity span `ℕ ← ℕ → ℕ` to the empty span, since `ℕ` is inhabited. -/
theorem isEmpty_id_to_emptyGraph : IsEmpty (𝟙 spanNat ⟶ emptyGraph) :=
  ⟨fun η => (CanonModels.SpanSets.Sq.k η.1 (0 : ℕ)).elim⟩

/-- Separation from `natObj`: in `H(commSquaresType)` any two 2-morphisms `succ ⟶ succ` are equal,
while `H(spanSets)` has the distinct pair `flipH`, `𝟙 twoSheetH`. -/
theorem natObj_twoCell_eq (η θ : (show natObj ⟶ natObj from succHom) ⟶ succHom) : η = θ :=
  Subtype.ext (commSquaresType_globular_eq _ _ η.2 θ.2)

/-- The shift `(n, b) ↦ (n + 1, b)` of the two-sheeted span, a square `twoSheet ⇒ twoSheet`
with both vertical sides `succ`. -/
def shiftSq : spanSets.Sq twoSheet twoSheet :=
  ⟨Nat.succ, Nat.succ, fun p => (p.1 + 1, p.2), fun _ => rfl, fun _ => rfl⟩

/-- Non-example in `spanSets` itself: the shift square of `twoSheet` is not globular, since its
left side `succ` is not `𝟙 ℕ`. -/
theorem not_isGlobular_shiftSq : ¬ spanSets.IsGlobular shiftSq := fun h =>
  Nat.succ_ne_zero 0 (congrArg (fun f : (ℕ : Type) ⟶ ℕ => f 0) h.left_eq)

/-- The fold `twoSheet ⇒ U_ℕ`, `(n, b) ↦ n`, which merges the two sheets, with both vertical
sides `𝟙 ℕ`. -/
def foldSq : spanSets.Sq twoSheet (spanSets.hId ℕ) :=
  ⟨id, id, fun p => p.1, fun _ => rfl, fun _ => rfl⟩

/-- The fold is globular. -/
theorem isGlobular_foldSq : spanSets.IsGlobular foldSq := ⟨rfl, rfl⟩

/-- The two ends of the fold are distinct spans: the source leg of `U_ℕ` is injective, that of
`twoSheet` is not. -/
theorem twoSheet_ne_hId : twoSheet ≠ spanSets.hId ℕ := fun h => by
  have hi : Function.Injective (CanonModels.SpanSets.Span.s (spanSets.hId ℕ)) := fun _ _ e => e
  rw [← h] at hi
  have e : ((0 : ℕ), true) = ((0 : ℕ), false) := hi rfl
  exact absurd (congrArg (fun p : ℕ × Bool => p.2) e) (by decide)

/-- The fold as a 2-morphism `twoSheetH ⟶ 𝟙 spanNat` of `H(spanSets)`, between distinct
1-morphisms (`twoSheet_ne_hId`). -/
def foldH : twoSheetH ⟶ 𝟙 spanNat := ⟨foldSq, isGlobular_foldSq⟩

/-- `spanSets` is not thin: `flipSq` and the vertical identity of `twoSheet` are two distinct
globular squares with the same boundary (top and bottom `twoSheet`, sides `𝟙 ℕ`). -/
theorem spanSets_not_thin : ∃ φ ψ : spanSets.Sq twoSheet twoSheet,
    spanSets.IsGlobular φ ∧ spanSets.IsGlobular ψ ∧ φ ≠ ψ :=
  ⟨flipSq, spanSets.vid twoSheet, isGlobular_flipSq, ⟨rfl, rfl⟩, flipSq_ne_vid⟩

/-- The point `((0, true), (0, true))` of the apex of `twoSheetH ≫ twoSheetH`. -/
def ttPoint : CanonModels.SpanSets.Span.X (twoSheetH ≫ twoSheetH) :=
  (⟨((0, true), (0, true)), rfl⟩ : {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1})

/-- Whiskering in `H(spanSets)` at `ttPoint`: `twoSheetH ◁ flipH` exchanges the sheet of the
second factor, `flipH ▷ twoSheetH` that of the first. -/
theorem whisker_flipH_apply :
    Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.whiskerLeft twoSheetH flipH).1 ttPoint) = ((0, true), (0, false)) ∧
    Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.whiskerRight flipH twoSheetH).1 ttPoint) = ((0, false), (0, true)) :=
  ⟨rfl, rfl⟩

/-- The left whiskering `twoSheetH ◁ flipH` is not the identity 2-morphism. -/
theorem whiskerLeft_flipH_ne_id :
    Bicategory.whiskerLeft twoSheetH flipH ≠ 𝟙 (twoSheetH ≫ twoSheetH) := fun h => by
  have := congrArg (fun η : (twoSheetH ≫ twoSheetH) ⟶ (twoSheetH ≫ twoSheetH) =>
    (Subtype.val (CanonModels.SpanSets.Sq.k η.1 ttPoint)).2.2) h
  exact Bool.false_ne_true this

/-- The two whiskerings of `flipH` by `twoSheetH` are distinct 2-morphisms. -/
theorem whiskerRight_flipH_ne_whiskerLeft :
    Bicategory.whiskerRight flipH twoSheetH ≠ Bicategory.whiskerLeft twoSheetH flipH :=
  fun h => by
  have := congrArg (fun η : (twoSheetH ≫ twoSheetH) ⟶ (twoSheetH ≫ twoSheetH) =>
    (Subtype.val (CanonModels.SpanSets.Sq.k η.1 ttPoint)).1.2) h
  exact Bool.false_ne_true this

/-- The interchange law of `H(spanSets)` at `flipH` (true in any bicategory); the content at
the model is the second clause, a composite that exchanges both sheets at `ttPoint`. -/
theorem spanSets_interchange_flipH :
    Bicategory.whiskerRight flipH twoSheetH ≫ Bicategory.whiskerLeft twoSheetH flipH =
      Bicategory.whiskerLeft twoSheetH flipH ≫ Bicategory.whiskerRight flipH twoSheetH ∧
    Subtype.val (CanonModels.SpanSets.Sq.k (Bicategory.whiskerRight flipH twoSheetH ≫
      Bicategory.whiskerLeft twoSheetH flipH).1 ttPoint) = ((0, false), (0, false)) :=
  ⟨(Bicategory.whisker_exchange _ _).symm, rfl⟩

/-- The point `(((0, true), (0, false)), (0, true))` of the apex of
`(twoSheetH ≫ twoSheetH) ≫ twoSheetH`, one of its eight sheets over `0`. -/
def tftPoint : CanonModels.SpanSets.Span.X ((twoSheetH ≫ twoSheetH) ≫ twoSheetH) :=
  (⟨(⟨((0, true), (0, false)), rfl⟩, (0, true)), rfl⟩ :
    {q : {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} × (ℕ × Bool) // q.1.1.2.1 = q.2.1})

/-- The point `(((0, true), (0, true)), (0, false))` of the apex of
`(twoSheetH ≫ twoSheetH) ≫ twoSheetH`, one of its eight sheets over `0`. -/
def ttfPoint : CanonModels.SpanSets.Span.X ((twoSheetH ≫ twoSheetH) ≫ twoSheetH) :=
  (⟨(⟨((0, true), (0, true)), rfl⟩, (0, false)), rfl⟩ :
    {q : {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} × (ℕ × Bool) // q.1.1.2.1 = q.2.1})

/-- One value of the associator of `H(spanSets)` at `twoSheetH`: it rebrackets
`((x, y), z) ↦ (x, (y, z))` (in the order `f ≫ g`), here at `tftPoint`. -/
theorem associator_twoSheetH_apply :
    (Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.associator twoSheetH twoSheetH twoSheetH).hom.1 tftPoint)).1 = (0, true) ∧
    Subtype.val (Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.associator twoSheetH twoSheetH twoSheetH).hom.1 tftPoint)).2 =
        ((0, false), (0, true)) :=
  ⟨rfl, rfl⟩

/-- The associator of `H(spanSets)` at `twoSheetH` rebrackets `((x, y), z) ↦ (x, (y, z))`, read
at `ttfPoint` instead of `tftPoint`: its sheets `true, true, false` do not read the same
backwards, so unlike `associator_twoSheetH_apply` the value also fixes the order of factors. -/
theorem associator_twoSheetH_apply_ttf :
    (Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.associator twoSheetH twoSheetH twoSheetH).hom.1 ttfPoint)).1 = (0, true) ∧
    Subtype.val (Subtype.val (CanonModels.SpanSets.Sq.k
      (Bicategory.associator twoSheetH twoSheetH twoSheetH).hom.1 ttfPoint)).2 =
        ((0, true), (0, false)) :=
  ⟨rfl, rfl⟩

/-- The associator square of `spanSets` at `twoSheet` rebrackets: the point
`((0, true), ((0, false), (0, true)))` of `(twoSheet ⊙ twoSheet) ⊙ twoSheet` goes to
`(((0, true), (0, false)), (0, true))` of `twoSheet ⊙ (twoSheet ⊙ twoSheet)`. -/
theorem hAssoc_twoSheet_apply :
    Subtype.val (Subtype.val (CanonModels.SpanSets.Sq.k
      (spanSets.hAssoc twoSheet twoSheet twoSheet)
      (⟨((0, true), ⟨((0, false), (0, true)), rfl⟩), rfl⟩ :
        {q : (ℕ × Bool) × {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} //
          q.1.1 = q.2.1.1.1}))).1 = ((0, true), (0, false)) :=
  rfl

/-- The associator square of `spanSets` at `twoSheet`, read at the point
`((0, true), ((0, true), (0, false)))` rather than `((0, true), ((0, false), (0, true)))`: it goes
to a point of `twoSheet ⊙ (twoSheet ⊙ twoSheet)` whose first component is
`((0, true), (0, true))`; the last component is not checked here. -/
theorem hAssoc_twoSheet_apply_ttf :
    Subtype.val (Subtype.val (CanonModels.SpanSets.Sq.k
      (spanSets.hAssoc twoSheet twoSheet twoSheet)
      (⟨((0, true), ⟨((0, true), (0, false)), rfl⟩), rfl⟩ :
        {q : (ℕ × Bool) × {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} //
          q.1.1 = q.2.1.1.1}))).1 = ((0, true), (0, true)) :=
  rfl

/-- The graph of doubling as a span `ℕ ← ℕ → ℕ`, a 1-morphism `spanNat ⟶ spanNat`. -/
def doubleGraph : spanNat ⟶ spanNat := ⟨ℕ, id, fun n => 2 * n⟩

/-- Composition in `H(spanSets)` is in diagrammatic order: over the source `1`, the composite
`succGraph ≫ doubleGraph` reaches `4`, while `doubleGraph ≫ succGraph` reaches `3`. -/
theorem comp_order_succGraph_doubleGraph :
    CanonModels.SpanSets.Span.t (succGraph ≫ doubleGraph)
      (⟨((1 : ℕ), (2 : ℕ)), rfl⟩ : {p : ℕ × ℕ // Nat.succ p.1 = p.2}) = (4 : ℕ) ∧
    CanonModels.SpanSets.Span.t (doubleGraph ≫ succGraph)
      (⟨((1 : ℕ), (2 : ℕ)), rfl⟩ : {p : ℕ × ℕ // 2 * p.1 = p.2}) = (3 : ℕ) :=
  ⟨rfl, rfl⟩

def graphCompanion {a b : Type} (f : a ⟶ b) : spanSets.Companion f where
  hom := ⟨a, id, fun x => f x⟩
  unit := ⟨id, fun x => f x, id, fun _ => rfl, fun _ => rfl⟩
  counit := ⟨fun x => f x, id, fun x => f x, fun _ => rfl, fun _ => rfl⟩
  left_unit := rfl
  right_unit := rfl
  left_counit := rfl
  right_counit := rfl
  unit_counit := rfl
  counit_unit := rfl

/-- Halving `n ↦ n / 2` on `ℕ`, a function that is neither the identity nor injective. -/
def halfHom : (ℕ : Type) ⟶ ℕ := TypeCat.ofHom (fun n => n / 2)

/-- Halving is not the identity and not injective (`2` and `3` both go to `1`). -/
theorem halfHom_ne_id_not_injective : halfHom ≠ 𝟙 ℕ ∧ ¬ Function.Injective halfHom :=
  ⟨fun h => absurd (congrArg (fun f : (ℕ : Type) ⟶ ℕ => f 2) h) (by decide),
    fun h => absurd (h (a₁ := 2) (a₂ := 3) rfl) (by decide)⟩

/-- In this model `counit_unit` bites (it excludes `twoSheet`,
`twoSheet_not_companion`); `unit_counit` is forced by the sides, since a square into `U_b` is
fixed by its left side. -/
def companionHalf : spanSets.Companion halfHom := graphCompanion halfHom

theorem companionHalf_apply :
    CanonModels.SpanSets.Sq.k (spanSets.vcomp companionHalf.unit companionHalf.counit)
      (5 : ℕ) = (2 : ℕ) ∧
    CanonModels.SpanSets.Sq.k (spanSets.hIdSq halfHom) (5 : ℕ) = (2 : ℕ) ∧
    Subtype.val (CanonModels.SpanSets.Sq.k (spanSets.hCompSq companionHalf.counit
      companionHalf.unit (companionHalf.left_counit.trans companionHalf.right_unit.symm))
      (⟨((5 : ℕ), (5 : ℕ)), rfl⟩ : {p : ℕ × ℕ // p.1 = p.2})) = ((5 : ℕ), (2 : ℕ)) ∧
    CanonModels.SpanSets.Sq.k (spanSets.vcomp (spanSets.hRightUnitorInv companionHalf.hom)
      (spanSets.vcomp (spanSets.hCompSq companionHalf.counit companionHalf.unit
        (companionHalf.left_counit.trans companionHalf.right_unit.symm))
        (spanSets.hLeftUnitor companionHalf.hom))) (5 : ℕ) = (5 : ℕ) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem companion_hom_s_injective {a b : Type} {f : a ⟶ b} (c : spanSets.Companion f) :
    Function.Injective (CanonModels.SpanSets.Span.s c.hom) := by
  intro x y h
  have e := congrArg (fun φ : spanSets.Sq c.hom c.hom => CanonModels.SpanSets.Sq.k φ)
    c.counit_unit
  have ex : CanonModels.SpanSets.Sq.k c.unit (CanonModels.SpanSets.Span.s c.hom x) = x :=
    congrFun e x
  have ey : CanonModels.SpanSets.Sq.k c.unit (CanonModels.SpanSets.Span.s c.hom y) = y :=
    congrFun e y
  rw [← ex, ← ey, h]

theorem twoSheet_not_companion (f : (ℕ : Type) ⟶ ℕ) (c : spanSets.Companion f) :
    c.hom ≠ twoSheet := fun h => by
  have hi := companion_hom_s_injective c
  rw [h] at hi
  have e : ((0 : ℕ), true) = ((0 : ℕ), false) := hi rfl
  exact absurd (congrArg (fun p : ℕ × Bool => p.2) e) (by decide)

theorem companion_hom_isGraph {a b : Type} {f : a ⟶ b} (c : spanSets.Companion f) :
    Function.Bijective (CanonModels.SpanSets.Span.s c.hom) ∧
    (∀ x, CanonModels.SpanSets.Sq.k c.unit (CanonModels.SpanSets.Span.s c.hom x) = x) ∧
    (∀ z : a, CanonModels.SpanSets.Span.s c.hom (CanonModels.SpanSets.Sq.k c.unit z) = z) ∧
    ∀ x, CanonModels.SpanSets.Span.t c.hom x = f (CanonModels.SpanSets.Span.s c.hom x) := by
  have e := congrArg (fun φ : spanSets.Sq c.hom c.hom => CanonModels.SpanSets.Sq.k φ)
    c.counit_unit
  have ks : ∀ x, CanonModels.SpanSets.Sq.k c.unit (CanonModels.SpanSets.Span.s c.hom x) = x :=
    fun x => congrFun e x
  have hf : ∀ z : a, CanonModels.SpanSets.Sq.f c.unit z = z := fun z =>
    congrFun (congrArg (fun m => (ConcreteCategory.hom m : a → a)) c.left_unit) z
  have hg : ∀ z : a, CanonModels.SpanSets.Sq.g c.unit z = f z := fun z =>
    congrFun (congrArg (fun m => (ConcreteCategory.hom m : a → b)) c.right_unit) z
  have sk : ∀ z : a, CanonModels.SpanSets.Span.s c.hom (CanonModels.SpanSets.Sq.k c.unit z) = z :=
    fun z => (CanonModels.SpanSets.Sq.hs c.unit z).trans (hf z)
  refine ⟨⟨companion_hom_s_injective c, fun z => ⟨_, sk z⟩⟩, ks, sk, fun x => ?_⟩
  rw [← ks x, CanonModels.SpanSets.Sq.ht c.unit, sk]
  exact hg _

/-- In `spanSets` the reversed graph span `b ← a → a` of `f : a ⟶ b` (legs `f` and `id`) is a
conjoint of `f`: in `D` its unit `U_a ⇒ fˇ` is `x ↦ x` with sides `f`, `𝟙`, and its counit
`fˇ ⇒ U_b` is `x ↦ f x` with sides `𝟙`, `f`. -/
def graphConjoint {a b : Type} (f : a ⟶ b) : spanSets.Conjoint f where
  hom := (⟨a, fun x => f x, id⟩ : spanSets.Hor b a)
  unit := (⟨fun x => f x, id, id, fun _ => rfl, fun _ => rfl⟩ :
    CanonModels.SpanSets.Sq (spanSets.hId a) (⟨a, fun x => f x, id⟩ : spanSets.Hor b a))
  counit := (⟨id, fun x => f x, fun x => f x, fun _ => rfl, fun _ => rfl⟩ :
    CanonModels.SpanSets.Sq (⟨a, fun x => f x, id⟩ : spanSets.Hor b a) (spanSets.hId b))
  left_unit := rfl
  right_unit := rfl
  left_counit := rfl
  right_counit := rfl
  unit_counit := rfl
  counit_unit := rfl

/-- The pseudo double category of spans of sets is fibrant: every function has its graph as a
companion and its reversed graph as a conjoint. -/
theorem spanSets_isFibrant : spanSets.IsFibrant := fun f =>
  ⟨⟨graphCompanion f⟩, ⟨graphConjoint f⟩⟩

/-- The halving function `n ↦ n / 2` has no inverse, yet it has a conjoint in `spanSets`, while
in `commSquaresType` a conjoint of it would be a right inverse (`commSquares_conjoint_comp`). -/
theorem halfHom_conjoint_nonempty : Nonempty (spanSets.Conjoint halfHom) ∧
    ¬ ∃ g : (ℕ : Type) ⟶ ℕ, halfHom ≫ g = 𝟙 ℕ :=
  ⟨⟨graphConjoint halfHom⟩, fun ⟨g, h⟩ => halfHom_ne_id_not_injective.2 fun x y e => by
    have hx := congrFun (congrArg (fun m => (ConcreteCategory.hom m : ℕ → ℕ)) h) x
    have hy := congrFun (congrArg (fun m => (ConcreteCategory.hom m : ℕ → ℕ)) h) y
    exact hx.symm.trans ((congrArg g e).trans hy)⟩

/-- The point `((0, true), ((0, true), (0, false)))` of the apex of
`(twoSheet ⊙ twoSheet) ⊙ twoSheet`. -/
def assocPoint : CanonModels.SpanSets.Span.X
    (spanSets.hComp (spanSets.hComp twoSheet twoSheet) twoSheet) :=
  (⟨((0, true), ⟨((0, true), (0, false)), rfl⟩), rfl⟩ :
    {q : (ℕ × Bool) × {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} // q.1.1 = q.2.1.1.1})

/-- A globular square parallel to the associator of `spanSets` at `twoSheet` and distinct from
it: the associator followed by the sheet exchange of the middle factor. So `α` is one choice
among several globular squares with its boundary. -/
theorem hAssoc_flip_ne :
    spanSets.IsGlobular (spanSets.vcomp (spanSets.hAssoc twoSheet twoSheet twoSheet)
      (spanSets.hCompSq (spanSets.vid twoSheet) (spanSets.hCompSq flipSq (spanSets.vid twoSheet)
        rfl) rfl)) ∧
    spanSets.vcomp (spanSets.hAssoc twoSheet twoSheet twoSheet)
      (spanSets.hCompSq (spanSets.vid twoSheet) (spanSets.hCompSq flipSq (spanSets.vid twoSheet)
        rfl) rfl) ≠ spanSets.hAssoc twoSheet twoSheet twoSheet :=
  ⟨⟨rfl, rfl⟩, fun h => by
    have := congrArg (fun φ : spanSets.Sq (spanSets.hComp (spanSets.hComp twoSheet twoSheet)
        twoSheet) (spanSets.hComp twoSheet (spanSets.hComp twoSheet twoSheet)) =>
      ((Subtype.val (Subtype.val (CanonModels.SpanSets.Sq.k φ assocPoint)).1 :
        (ℕ × Bool) × (ℕ × Bool))).2.2) h
    exact Bool.false_ne_true this⟩

/-- One value of the left unitor of `H(spanSets)` at `twoSheetH`: it drops the identity factor,
sending the point `(0, (0, false))` of `𝟙 spanNat ≫ twoSheetH` to `(0, false)`. -/
theorem leftUnitor_twoSheetH_apply :
    CanonModels.SpanSets.Sq.k (Bicategory.leftUnitor twoSheetH).hom.1
      (⟨((0 : ℕ), ((0 : ℕ), false)), rfl⟩ : {p : ℕ × (ℕ × Bool) // p.1 = p.2.1}) =
      ((0 : ℕ), false) :=
  rfl

end CategoryTheory.PseudoDoubleCategory

namespace CategoryTheory.SymmetricMonoidalPseudoDoubleCategory

/-- The symmetric monoidal double category of commutative squares of sets, with the cartesian
product of sets as tensor on both `D₀` and `D₁`: `commSquaresSymm Type`. -/
abbrev commSquaresSymmType : SymmetricMonoidalPseudoDoubleCategory Type := commSquaresSymm Type

/-- The tensor of horizontal 1-morphisms in `commSquaresSymmType` is the tensor `⊗ₘ` of `Type`. -/
theorem commSquaresSymmType_tensorHor :
    commSquaresSymmType.tensorHor PseudoDoubleCategory.succHom PseudoDoubleCategory.succHom =
      (PseudoDoubleCategory.succHom ⊗ₘ PseudoDoubleCategory.succHom) := rfl

/-- True in every symmetric monoidal pseudo double category (the proof uses only `vcomp_assoc`,
`braid_braid`, `vid_vcomp`), read here at the degenerate model: for any square `φ` out of
`succ ⊗ succ`, the symmetry followed by the symmetry followed by `φ` is `φ` (by `braid_braid`). -/
theorem commSquaresSymmType_braid_braid_vcomp {e f : Type}
    {P : commSquaresSymmType.Hor e f}
    (φ : commSquaresSymmType.Sq (commSquaresSymmType.tensorHor PseudoDoubleCategory.succHom
      PseudoDoubleCategory.succHom) P) :
    commSquaresSymmType.vcomp (commSquaresSymmType.braid PseudoDoubleCategory.succHom
      PseudoDoubleCategory.succHom) (commSquaresSymmType.vcomp (commSquaresSymmType.braid
        PseudoDoubleCategory.succHom PseudoDoubleCategory.succHom) φ) = φ := by
  rw [← commSquaresSymmType.vcomp_assoc, commSquaresSymmType.braid_braid,
    commSquaresSymmType.vid_vcomp]

/-- Each law of `spanSetsSymm` holds by unfolding: both sides are the same maps of spans. -/
local macro "span_tac" : tactic => `(tactic| (intros; rfl))

/-- The symmetric monoidal pseudo double category of spans of sets under the cartesian product:
`M ⊗ N` is the span `a × c ← M.X × N.X → b × d`, squares are tensored
componentwise; the structure squares of `D₁` (`α`, `λ`, `ρ`, `β`) rearrange the factors of the
apex as their sides do; the comparison cell of `⊙` is globular and shuffles
`((y, x), (y', x')) ↦ ((y, y'), (x, x'))`; that of `U` is the identity map; `hCompUnit` is the
diagonal of the one-point set. -/
def spanSetsSymm : SymmetricMonoidalPseudoDoubleCategory.{1} Type where
  toPseudoDoubleCategory := PseudoDoubleCategory.spanSets
  tensorHor M N := ⟨M.X × N.X, fun p => (M.s p.1, N.s p.2), fun p => (M.t p.1, N.t p.2)⟩
  tensorSq φ ψ := ⟨fun p => (φ.f p.1, ψ.f p.2), fun p => (φ.g p.1, ψ.g p.2),
    fun p => (φ.k p.1, ψ.k p.2), fun p => _root_.Prod.ext (φ.hs p.1) (ψ.hs p.2),
    fun p => _root_.Prod.ext (φ.ht p.1) (ψ.ht p.2)⟩
  tensorAssoc _ _ _ := ⟨fun p => (p.1.1, (p.1.2, p.2)), fun p => (p.1.1, (p.1.2, p.2)),
    fun p => (p.1.1, (p.1.2, p.2)), fun _ => rfl, fun _ => rfl⟩
  tensorAssocInv _ _ _ := ⟨fun p => ((p.1, p.2.1), p.2.2), fun p => ((p.1, p.2.1), p.2.2),
    fun p => ((p.1, p.2.1), p.2.2), fun _ => rfl, fun _ => rfl⟩
  tensorLeftUnitor _ := ⟨fun p => p.2, fun p => p.2, fun p => p.2, fun _ => rfl, fun _ => rfl⟩
  tensorLeftUnitorInv _ := ⟨fun x => (PUnit.unit, x), fun x => (PUnit.unit, x),
    fun x => (PUnit.unit, x), fun _ => rfl, fun _ => rfl⟩
  tensorRightUnitor _ := ⟨fun p => p.1, fun p => p.1, fun p => p.1, fun _ => rfl, fun _ => rfl⟩
  tensorRightUnitorInv _ := ⟨fun x => (x, PUnit.unit), fun x => (x, PUnit.unit),
    fun x => (x, PUnit.unit), fun _ => rfl, fun _ => rfl⟩
  braid _ _ := ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun p => (p.2, p.1), fun _ => rfl,
    fun _ => rfl⟩
  hIdTensor _ _ := ⟨id, id, id, fun _ => rfl, fun _ => rfl⟩
  hIdTensorInv _ _ := ⟨id, id, id, fun _ => rfl, fun _ => rfl⟩
  hCompTensor _ _ _ _ := ⟨id, id, fun p => ⟨((p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)),
    _root_.Prod.ext p.1.2 p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  hCompTensorInv _ _ _ _ := ⟨id, id, fun p =>
    (⟨(p.1.1.1, p.1.2.1), congrArg (fun x => x.1) p.2⟩,
      ⟨(p.1.1.2, p.1.2.2), congrArg (fun x => x.2) p.2⟩), fun _ => rfl, fun _ => rfl⟩
  hCompUnit := ⟨id, id, fun x => ⟨(x, x), rfl⟩, fun _ => rfl, fun _ => rfl⟩
  hCompUnitInv := ⟨id, id, fun p => p.1.1, fun _ => rfl, fun _ => rfl⟩
  left_tensorSq := by intros; rfl
  right_tensorSq := by intros; rfl
  tensorSq_vid := by intros; rfl
  tensorSq_vcomp := by intros; rfl
  left_tensorAssoc := by intros; rfl
  right_tensorAssoc := by intros; rfl
  tensorAssoc_tensorAssocInv := by intros; rfl
  tensorAssocInv_tensorAssoc := by intros; rfl
  tensorAssoc_naturality := by intros; rfl
  tensor_pentagon := by intros; rfl
  left_tensorLeftUnitor := by intros; rfl
  right_tensorLeftUnitor := by intros; rfl
  tensorLeftUnitor_inv := by intros; rfl
  tensorLeftUnitorInv_hom := by intros; rfl
  tensorLeftUnitor_naturality := by intros; rfl
  left_tensorRightUnitor := by intros; rfl
  right_tensorRightUnitor := by intros; rfl
  tensorRightUnitor_inv := by intros; rfl
  tensorRightUnitorInv_hom := by intros; rfl
  tensorRightUnitor_naturality := by intros; rfl
  tensor_triangle := by intros; rfl
  left_braid := by intros; rfl
  right_braid := by intros; rfl
  braid_naturality := by intros; rfl
  braid_hexagon := by intros; rfl
  braid_braid := by intros; rfl
  left_hIdTensor := by intros; rfl
  right_hIdTensor := by intros; rfl
  hIdTensor_inv := by intros; rfl
  hIdTensorInv_hom := by intros; rfl
  hIdTensor_naturality := by intros; rfl
  hIdTensor_assoc := by intros; rfl
  hIdTensor_leftUnitor := by intros; rfl
  hIdTensor_rightUnitor := by intros; rfl
  hIdTensor_braid := by intros; rfl
  left_hCompTensor := by intros; rfl
  right_hCompTensor := by intros; rfl
  hCompTensor_inv := by intros; rfl
  hCompTensorInv_hom := by intros; rfl
  hCompTensor_naturality := by intros; rfl
  hCompTensor_assoc := by intros; rfl
  left_hCompUnit := rfl
  right_hCompUnit := rfl
  hCompUnit_inv := rfl
  hCompUnitInv_hom := rfl
  hCompTensor_leftUnitor := by intros; rfl
  hCompTensor_rightUnitor := by intros; rfl
  hCompTensor_braid := by intros; rfl
  hAssoc_tensor := by intros; rfl
  hAssoc_unit := rfl
  hLeftUnitor_tensor := by intros; rfl
  hLeftUnitor_unit := rfl
  hRightUnitor_tensor := by intros; rfl
  hRightUnitor_unit := rfl

/-- In `spanSetsSymm` the symmetry square of `twoSheet ⊗ twoSheet` exchanges the factors of the
apex (`((0, true), (0, false)) ↦ ((0, false), (0, true))`). This first clause is the check at
the model. The second (not the vertical identity) already follows from `left_braid` in any `D`
over `Type`, the symmetry of `ℕ × ℕ` not being `𝟙`, and the thin `commSquaresSymmType` passes
it, so this is no separation from the thin model; the third is the field `braid_braid`. -/
theorem spanSetsSymm_braid_twoSheet :
    CanonModels.SpanSets.Sq.k
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
        (((0 : ℕ), true), ((0 : ℕ), false)) = (((0 : ℕ), false), ((0 : ℕ), true)) ∧
    spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet ≠
      spanSetsSymm.vid (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet
        PseudoDoubleCategory.twoSheet) ∧
    spanSetsSymm.vcomp
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) =
      spanSetsSymm.vid (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet
        PseudoDoubleCategory.twoSheet) :=
  ⟨rfl, fun h => Bool.false_ne_true (congrArg (fun φ : spanSetsSymm.Sq
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) =>
      ((CanonModels.SpanSets.Sq.k φ (((0 : ℕ), true), ((0 : ℕ), false)) :
        (ℕ × Bool) × (ℕ × Bool))).1.2) h),
    spanSetsSymm.braid_braid _ _⟩

/-- In `commSquaresSymmType` a square is fixed by its two sides; so there any two squares with
the same sides are equal, which the next two theorems refute in `spanSetsSymm`. -/
theorem commSquaresSymmType_sq_eq {a b c d : Type} {M : commSquaresSymmType.Hor a b}
    {N : commSquaresSymmType.Hor c d} (φ ψ : commSquaresSymmType.Sq M N)
    (hl : commSquaresSymmType.left φ = commSquaresSymmType.left ψ)
    (hr : commSquaresSymmType.right φ = commSquaresSymmType.right ψ) : φ = ψ :=
  Subtype.ext (Prod.ext hl hr)

/-- The sheet exchange of the first factor of `twoSheet ⊗ twoSheet` and that of the second are
distinct squares with the same sides (`𝟙`); the symmetry of `spanSetsSymm` carries one to the
other (`braid_naturality`). At `((0, true), (0, true))` the first gives
`((0, false), (0, true))` and the second `((0, true), (0, false))`. -/
theorem spanSetsSymm_tensorSq_flipSq_ne :
    spanSetsSymm.left (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
        (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)) =
      spanSetsSymm.left (spanSetsSymm.tensorSq (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)
        PseudoDoubleCategory.flipSq) ∧
    spanSetsSymm.right (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
        (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)) =
      spanSetsSymm.right (spanSetsSymm.tensorSq (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)
        PseudoDoubleCategory.flipSq) ∧
    CanonModels.SpanSets.Sq.k (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
        (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)) (((0 : ℕ), true), ((0 : ℕ), true)) =
      (((0 : ℕ), false), ((0 : ℕ), true)) ∧
    CanonModels.SpanSets.Sq.k (spanSetsSymm.tensorSq
        (spanSetsSymm.vid PseudoDoubleCategory.twoSheet) PseudoDoubleCategory.flipSq)
        (((0 : ℕ), true), ((0 : ℕ), true)) = (((0 : ℕ), true), ((0 : ℕ), false)) ∧
    spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
        (spanSetsSymm.vid PseudoDoubleCategory.twoSheet) ≠
      spanSetsSymm.tensorSq (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)
        PseudoDoubleCategory.flipSq :=
  ⟨rfl, rfl, rfl, rfl, fun h => Bool.false_ne_true (congrArg (fun φ : spanSetsSymm.Sq
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) =>
      ((CanonModels.SpanSets.Sq.k φ (((0 : ℕ), true), ((0 : ℕ), true)) :
        (ℕ × Bool) × (ℕ × Bool))).1.2) h)⟩

/-- The symmetry of `twoSheet ⊗ twoSheet` followed by the sheet exchange of the first factor has
the sides of the symmetry and is not the symmetry: it sends `((0, true), (0, true))` to
`((0, false), (0, true))`, the symmetry fixes that point (values read in the proof, not
clauses). In `commSquaresSymmType` the two would be equal (`commSquaresSymmType_sq_eq`). -/
theorem spanSetsSymm_braid_flipSq_ne :
    spanSetsSymm.left (spanSetsSymm.vcomp
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
        (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
          (spanSetsSymm.vid PseudoDoubleCategory.twoSheet))) =
      spanSetsSymm.left
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) ∧
    spanSetsSymm.right (spanSetsSymm.vcomp
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
        (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
          (spanSetsSymm.vid PseudoDoubleCategory.twoSheet))) =
      spanSetsSymm.right
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) ∧
    spanSetsSymm.vcomp
        (spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
        (spanSetsSymm.tensorSq PseudoDoubleCategory.flipSq
          (spanSetsSymm.vid PseudoDoubleCategory.twoSheet)) ≠
      spanSetsSymm.braid PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet :=
  ⟨rfl, rfl, fun h => Bool.false_ne_true (congrArg (fun φ : spanSetsSymm.Sq
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
      (spanSetsSymm.tensorHor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet) =>
      ((CanonModels.SpanSets.Sq.k φ (((0 : ℕ), true), ((0 : ℕ), true)) :
        (ℕ × Bool) × (ℕ × Bool))).1.2) h)⟩

/-- One value of the comparison cell of `⊙` and `⊗` in `spanSetsSymm` at `twoSheet` four times:
it shuffles `((y, x), (y', x')) ↦ ((y, y'), (x, x'))`, here with `y = (0, true)`,
`x = (0, false)`, `y' = (1, true)`, `x' = (1, false)`. -/
theorem spanSetsSymm_hCompTensor_apply :
    Subtype.val (CanonModels.SpanSets.Sq.k
      (spanSetsSymm.hCompTensor PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet
        PseudoDoubleCategory.twoSheet PseudoDoubleCategory.twoSheet)
      ((⟨(((0 : ℕ), true), ((0 : ℕ), false)), rfl⟩, ⟨(((1 : ℕ), true), ((1 : ℕ), false)), rfl⟩) :
        {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1} ×
          {p : (ℕ × Bool) × (ℕ × Bool) // p.1.1 = p.2.1})) =
      ((((0 : ℕ), true), ((1 : ℕ), true)), (((0 : ℕ), false), ((1 : ℕ), false))) :=
  rfl

end CategoryTheory.SymmetricMonoidalPseudoDoubleCategory

namespace CategoryTheory

/-- Ehresmann's double category of commutative squares of sets (`commSquaresType`): objects
sets, vertical and horizontal 1-morphisms functions, squares commutative squares of functions. -/
abbrev commSqSets : PseudoDoubleCategory Type := PseudoDoubleCategory.commSquaresType

/-- The symmetric monoidal double category of commutative squares of sets under the cartesian
product (`commSquaresSymmType`). -/
abbrev commSqSymmSets : SymmetricMonoidalPseudoDoubleCategory Type :=
  SymmetricMonoidalPseudoDoubleCategory.commSquaresSymmType

end CategoryTheory
