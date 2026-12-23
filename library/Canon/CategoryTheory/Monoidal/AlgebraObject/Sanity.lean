import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws.Sanity
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Data
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for composites of edges and for symmetric structures

An edge `h` of a simplicial set is a composite of the edges `f` and `g`, in this order, when
some `2`-simplex has `f`, `g` and `h` as its faces `d₂`, `d₀` and `d₁`. The two edges are then
composable and `h` goes from the source of `f` to the target of `g`. A composite is the same as
a composition structure on the three edges, identity edges are units, and maps of simplicial
sets preserve composites.

In the nerve of a category the arrow of `h` is a composite of the arrows of `f` and `g` exactly
when `f ≫ g = h`.

Examples. In the one-object category of the multiplicative monoid `ℤ` the loop `6` is a
composite of the loops `2` and `3`, the loop `5` is not, and the loop `2` is not a composite of
`6` and `3`. In the one-object category of the monoid of maps `ℕ → ℕ` the identity is a
composite of the successor map and the predecessor map, and not of the predecessor map and the
successor map: the order matters.
-/

namespace SSet.AlgebraObjectSanity

universe v u

open CategoryTheory Simplicial

/-! ### Composites in any simplicial set -/

section General

variable {C D : SSet.{u}}

/-- An edge is a composite of two edges exactly when the three edges, with their vertices,
carry a composition structure. -/
theorem isComposite_iff_nonempty_compStruct {x₀ x₁ x₂ : C _⦋0⦌} (e₀₁ : Edge x₀ x₁)
    (e₁₂ : Edge x₁ x₂) (e₀₂ : Edge x₀ x₂) :
    IsComposite e₀₁.edge e₁₂.edge e₀₂.edge ↔ Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) :=
  ⟨fun ⟨s, h₂, h₀, h₁⟩ => ⟨Edge.CompStruct.mk s h₂ h₀ h₁⟩,
    fun ⟨c⟩ => ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩⟩

/-- An edge is a composite of the identity edge of its source and itself. -/
theorem isComposite_id_left {x₀ x₁ : C _⦋0⦌} (e : Edge x₀ x₁) :
    IsComposite (Edge.id x₀).edge e.edge e.edge :=
  (isComposite_iff_nonempty_compStruct _ _ _).2 ⟨Edge.CompStruct.idComp e⟩

/-- An edge is a composite of itself and the identity edge of its target. -/
theorem isComposite_id_right {x₀ x₁ : C _⦋0⦌} (e : Edge x₀ x₁) :
    IsComposite e.edge (Edge.id x₁).edge e.edge :=
  (isComposite_iff_nonempty_compStruct _ _ _).2 ⟨Edge.CompStruct.compId e⟩

/-- If `h` is a composite of `f` and `g`, the target of `f` is the source of `g`, and `h` goes
from the source of `f` to the target of `g`. -/
theorem δ_eq_of_isComposite {f g h : C _⦋1⦌} (H : IsComposite f g h) :
    C.δ 0 f = C.δ 1 g ∧ C.δ 1 h = C.δ 1 f ∧ C.δ 0 h = C.δ 0 g := by
  obtain ⟨s, rfl, rfl, rfl⟩ := H
  exact ⟨ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) s,
    (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) s).symm,
    ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) s⟩

/-- A map of simplicial sets sends a composite to a composite. -/
theorem isComposite_map (φ : C ⟶ D) {f g h : C _⦋1⦌} (H : IsComposite f g h) :
    IsComposite (φ.app _ f) (φ.app _ g) (φ.app _ h) := by
  obtain ⟨s, rfl, rfl, rfl⟩ := H
  exact ⟨φ.app _ s, (SSet.δ_naturality_apply φ 2 s).symm, (SSet.δ_naturality_apply φ 0 s).symm,
    (SSet.δ_naturality_apply φ 1 s).symm⟩

end General

/-! ### Composites in the nerve of a category -/

section Nerve

variable {A : Type u} [Category.{v} A]

/-- In the nerve of a category the arrow of `h` is a composite of the arrows of `f` and `g`
exactly when `f ≫ g = h`. -/
theorem isComposite_mk₁_iff {x y z : A} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    IsComposite (C := nerve A) (ComposableArrows.mk₁ f) (ComposableArrows.mk₁ g)
      (ComposableArrows.mk₁ h) ↔ f ≫ g = h :=
  (isComposite_iff_nonempty_compStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h)).trans
    (nerve.nonempty_compStruct_iff f g h)

/-- In the nerve of a category the arrow of `f ≫ g` is a composite of the arrows of `f` and
`g`. -/
theorem isComposite_mk₁_comp {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    IsComposite (C := nerve A) (ComposableArrows.mk₁ f) (ComposableArrows.mk₁ g)
      (ComposableArrows.mk₁ (f ≫ g)) :=
  (isComposite_mk₁_iff f g (f ≫ g)).2 rfl

end Nerve

/-! ### Examples -/

section Examples

/-- The loop of the integer `k` in the nerve of the one-object category of the multiplicative
monoid `ℤ`. Loops compose by multiplication. -/
def intLoop (k : ℤ) : (nerve (SingleObj ℤ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star ℤ) (X₁ := SingleObj.star ℤ) k

/-- The loop of the map `φ : ℕ → ℕ` in the nerve of the one-object category of the monoid of
maps `ℕ → ℕ`. The composite of the loops of `φ` and `ψ`, in this order, is the loop of
`ψ ∘ φ`. -/
def mapLoop (φ : ℕ → ℕ) : (nerve (SingleObj (Function.End ℕ))) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star (Function.End ℕ))
    (X₁ := SingleObj.star (Function.End ℕ)) φ

/-- The loop of `l` is a composite of the loops of `j` and `k` exactly when `l = j * k`. -/
theorem isComposite_intLoop_iff (j k l : ℤ) :
    IsComposite (intLoop j) (intLoop k) (intLoop l) ↔ j * k = l :=
  (isComposite_mk₁_iff (A := SingleObj ℤ) (x := SingleObj.star ℤ) (y := SingleObj.star ℤ)
    (z := SingleObj.star ℤ) j k l).trans (by rw [SingleObj.comp_as_mul, mul_comm])

/-- The loop of `χ` is a composite of the loops of `φ` and `ψ` exactly when `χ = ψ ∘ φ`. -/
theorem isComposite_mapLoop_iff (φ ψ χ : ℕ → ℕ) :
    IsComposite (mapLoop φ) (mapLoop ψ) (mapLoop χ) ↔ ψ ∘ φ = χ :=
  isComposite_mk₁_iff (A := SingleObj (Function.End ℕ)) (x := SingleObj.star _)
    (y := SingleObj.star _) (z := SingleObj.star _) φ ψ χ

/-- The loop `6` is a composite of the loops `2` and `3`. -/
theorem isComposite_two_three_six : IsComposite (intLoop 2) (intLoop 3) (intLoop 6) :=
  (isComposite_intLoop_iff 2 3 6).2 (by decide)

/-- The loop `5` is not a composite of the loops `2` and `3`: an edge between the right
vertices need not be a composite. -/
theorem not_isComposite_two_three_five : ¬ IsComposite (intLoop 2) (intLoop 3) (intLoop 5) :=
  fun h => absurd ((isComposite_intLoop_iff 2 3 5).1 h) (by decide)

/-- The loop `2` is not a composite of the loops `6` and `3`: the composite is the third edge,
not the first. -/
theorem not_isComposite_six_three_two : ¬ IsComposite (intLoop 6) (intLoop 3) (intLoop 2) :=
  fun h => absurd ((isComposite_intLoop_iff 6 3 2).1 h) (by decide)

/-- The identity loop is a composite of the loop of the successor map and the loop of the
predecessor map. -/
theorem isComposite_succ_pred : IsComposite (mapLoop Nat.succ) (mapLoop Nat.pred) (mapLoop id) :=
  (isComposite_mapLoop_iff Nat.succ Nat.pred id).2 rfl

/-- The identity loop is not a composite of the loop of the predecessor map and the loop of
the successor map: the first edge is applied first. -/
theorem not_isComposite_pred_succ :
    ¬ IsComposite (mapLoop Nat.pred) (mapLoop Nat.succ) (mapLoop id) :=
  fun h => absurd (congrFun ((isComposite_mapLoop_iff Nat.pred Nat.succ id).1 h) 0) (by decide)

end Examples

/-! ### Symmetric structures -/

section Symmetric

open MonoidalCategory ComplementaryLemmas ComplementaryLemmas.NerveMonoidal

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The symmetric structure on the nerve of a symmetric monoidal category. -/
noncomputable def nerveSymmetricData (A : Type u) [Category.{v} A] [MonoidalCategory A]
    [SymmetricCategory A] : (nerveMonoidalData A).SymmetricData where
  braiding := nerveBraiding (braidTrans A)
  invertible := nerveBraiding_componentwiseInvertible fun a b => (β_ b a).isIso_hom
  laws := BraidingLawsSanity.of_symmetricCategory

/-- **On the nerve of a monoidal category** a natural transformation `b ⊗ a ⟶ a ⊗ b` is the braiding
of a symmetric structure if and only if it satisfies the hexagon and is its own inverse. -/
theorem exists_braiding_eq_iff (β : CategoryTheory.Prod.swap A A ⋙ tensor A ⟶ tensor A) :
    (∃ σ : (nerveMonoidalData A).SymmetricData, σ.braiding = nerveBraiding β) ↔
      (∀ a b c : A, (α_ a b c).hom ≫ braidAt β (b ⊗ c) a ≫ (α_ b c a).hom =
        braidAt β b a ▷ c ≫ (α_ b a c).hom ≫ b ◁ braidAt β c a) ∧
      ∀ a b : A, braidAt β b a ≫ braidAt β a b = 𝟙 (a ⊗ b) := by
  rw [← BraidingLawsSanity.braidingLaws_iff]
  constructor
  · rintro ⟨σ, h⟩
    exact h ▸ σ.laws
  · intro h
    have hs := (BraidingLawsSanity.braidingLaws_iff.1 h).2
    exact ⟨⟨nerveBraiding β, nerveBraiding_componentwiseInvertible
      fun a b => ⟨braidAt β b a, hs b a, hs a b⟩, h⟩, rfl⟩

/-- Twice the exchange of the factors of a tensor product of vector spaces is not the braiding of a
symmetric structure. -/
theorem not_exists_braiding_eq_two : ¬ ∃ σ : (nerveMonoidalData (ModuleCat.{0} ℚ)).SymmetricData,
    σ.braiding = nerveBraiding ((2 : ℚ) • braidTrans (ModuleCat.{0} ℚ)) := by
  rintro ⟨σ, h⟩
  exact BraidingLawsSanity.not_braidingLaws_two (h ▸ σ.laws)

end Symmetric

end SSet.AlgebraObjectSanity
