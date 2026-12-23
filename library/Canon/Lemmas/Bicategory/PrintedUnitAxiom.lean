/-
The right unit axiom (MBTA3) of a monoidal transformation with the right unitor of the figures,
`a → a ⊗ 1`, and its equivalence with the form stated for the right unitor `A ⊗ I → A`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The axiom (MBTA3) as the figures draw it

`MonoidalTransformationData.MBTA3` is stated for the right unitor `r : A ⊗ I → A` of a monoidal
bicategory. Figures 2.12 and 2.13 of the source draw the axiom for a right unitor `a → a ⊗ 1`.
Here the unitor of the figures is the adjoint inverse `r•` of `r` (`TensorUnit.rInvApp`), the
cell `δ` of the figures is `MonoidalHomomorphismData.δFig`, and:

* `MonoidalTransformationData.mbta3aPrinted` and `mbta3bPrinted` are the two pastings of the
  figures, from `θ_A ≫ r′• ≫ (1 ⊗ ι) ≫ (1 ⊗ θ_I) ≫ χ̄` to `θ_A ≫ H̄(r•)`;
* `MonoidalTransformationData.mbta3_iff_printed`: the two sides of `MBTA3` agree at an object
  exactly when the two pastings of the figures agree there.

The proof transposes one equation into the other (`PrintedUnitAxiom.pasted_iff_printed`) with
the calculus of mates. Three facts enter: the inverse of `δFig` is the transpose of the
structure cell `δ` under the adjunctions `r′ ⊣ r′•` and `H(r) ⊣ H(r•)`
(`MonoidalHomomorphismData.δFig_inv`); the naturality cell of a strong transformation at a
right adjoint is the mate of the inverse of its naturality cell at the left adjoint
(`PrintedUnitAxiom.mateEquiv_naturality_inv`); and the naturality cell of the inverse of an
adjoint equivalence of homomorphisms is the inverse of the mate of the naturality cell of the
equivalence (`PrintedUnitAxiom.mateEquiv_naturality_hom`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace PrintedUnitAxiom

variable {C : Type*} [Bicategory C]

section Naturality

variable {c d e f : C} {g g' : c ⟶ e} {h h' : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate of a square is natural in the leg between the sources of the adjunctions. -/
theorem mateEquiv_whiskerRight_comp (τ : g' ⟶ g) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (τ ▷ l₂ ≫ α) = r₁ ◁ τ ≫ mateEquiv adj₁ adj₂ α := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ (g' ◁ adj₂.unit ≫ τ ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- The mate of a square is natural in the leg between the targets of the adjunctions. -/
theorem mateEquiv_comp_whiskerLeft (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ⟶ h') :
    mateEquiv adj₁ adj₂ (α ≫ l₁ ◁ β) = mateEquiv adj₁ adj₂ α ≫ β ▷ r₂ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ β ≫ adj₁.counit ▷ h') ▷ r₂ ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end Naturality

section Triangle

variable {P Y X : C} {l : P ⟶ Y} {l' : Y ⟶ P} {h : X ⟶ Y} {h' : Y ⟶ X} (al : l ⊣ l')
  (ah : h ⊣ h')

/-- The transpose `l′ ≫ c ⟶ h′` of a 2-cell `c ≫ h ⟶ l` under adjunctions `l ⊣ l′` and
`h ⊣ h′`: insert the unit of `h ⊣ h′`, apply the cell, remove `l′ ≫ l` by the counit of
`l ⊣ l′`. -/
def transpose {c : P ⟶ X} (γ : c ≫ h ⟶ l) : l' ≫ c ⟶ h' :=
  al.homEquiv₁ (ah.homEquiv₂ γ)

/-- The transpose of a triangle is the mate of the square it becomes with an identity leg. -/
theorem mateEquiv_comp_rightUnitor_inv {c : P ⟶ X} (γ : c ≫ h ⟶ l) :
    mateEquiv al ah (γ ≫ (ρ_ l).inv) = transpose al ah γ ≫ (λ_ h').inv := by
  rw [mateEquiv_apply', transpose, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply]
  bicategory

/-- The transpose of a triangle `δ : a ≫ χ ≫ h ≅ l`, as the inverse of an isomorphism pasted
from the inverse of `δ`, an isomorphism `ε : l′ ≫ l ≅ 𝟙` whose 2-cell is the counit of `l ⊣ l′`
and an isomorphism `u : h ≫ h′ ≅ 𝟙` whose inverse is the unit of `h ⊣ h′`. -/
theorem transpose_eq_inv {Z : C} {a : P ⟶ Z} {χ : Z ⟶ X} (δ : a ≫ χ ≫ h ≅ l)
    (ε : l' ≫ l ≅ 𝟙 Y) (hε : ε.hom = al.counit) (u : h ≫ h' ≅ 𝟙 X) (hu : u.inv = ah.unit) :
    ((λ_ h').symm ≪≫ whiskerRightIso ε.symm h' ≪≫ α_ l' l h' ≪≫
        whiskerLeftIso l' (whiskerRightIso δ.symm h' ≪≫ α_ a (χ ≫ h) h' ≪≫
          whiskerLeftIso a (α_ χ h h' ≪≫ whiskerLeftIso χ u ≪≫ ρ_ χ))).inv =
      transpose al ah ((α_ a χ h).hom ≫ δ.hom) := by
  rw [transpose, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply, ← hε, ← hu]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Triangle

section Core

variable {P₀ Q₀ X₁ X₂ Y₁ Y₂ : C} {t : P₀ ⟶ Q₀} {x : Q₀ ⟶ X₂} {c : P₀ ⟶ X₁} {d : Q₀ ⟶ X₂}
  {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂}
  {h₁' : Y₁ ⟶ X₁} {h₂' : Y₂ ⟶ X₂} {l₁' : Y₁ ⟶ P₀} {l₂' : Y₂ ⟶ Q₀}
  (ah₁ : h₁ ⊣ h₁') (ah₂ : h₂ ⊣ h₂') (al₁ : l₁ ⊣ l₁') (al₂ : l₂ ⊣ l₂')

/-- The mate of a triangle `γ : c ≫ h₁ ⟶ l₁` pasted on a square `ν : n ≫ h₂ ⟶ h₁ ≫ k` is the
transpose of the triangle pasted on the mate of the square. -/
theorem mateEquiv_triangle_square (γ : c ≫ h₁ ⟶ l₁) (ν : n ≫ h₂ ⟶ h₁ ≫ k) :
    mateEquiv al₁ ah₂ ((α_ c n h₂).hom ≫ c ◁ ν ≫ (α_ c h₁ k).inv ≫ γ ▷ k) =
      (α_ l₁' c n).inv ≫ transpose al₁ ah₁ γ ▷ n ≫ mateEquiv ah₁ ah₂ ν := by
  have e : (α_ c n h₂).hom ≫ c ◁ ν ≫ (α_ c h₁ k).inv ≫ γ ▷ k =
      leftAdjointSquare.vcomp (γ ≫ (ρ_ l₁).inv) ν ≫ l₁ ◁ (λ_ k).hom := by
    rw [leftAdjointSquare.vcomp]
    bicategory
  rw [e, mateEquiv_comp_whiskerLeft, mateEquiv_vcomp al₁ ah₁ ah₂, mateEquiv_comp_rightUnitor_inv,
    rightAdjointSquare.vcomp]
  bicategory

/-- The mate of a square `σ : t ≫ l₂ ⟶ l₁ ≫ k` pasted on a triangle `γ : d ≫ h₂ ⟶ l₂` is the
mate of the square pasted on the transpose of the triangle. -/
theorem mateEquiv_square_triangle (σ : t ≫ l₂ ⟶ l₁ ≫ k) (γ : d ≫ h₂ ⟶ l₂) :
    mateEquiv al₁ ah₂ ((α_ t d h₂).hom ≫ t ◁ γ ≫ σ) =
      (α_ l₁' t d).inv ≫ mateEquiv al₁ al₂ σ ▷ d ≫ (α_ k l₂' d).hom ≫
        k ◁ transpose al₂ ah₂ γ := by
  have e : (α_ t d h₂).hom ≫ t ◁ γ ≫ σ =
      leftAdjointSquare.vcomp σ (γ ≫ (ρ_ l₂).inv) ≫ l₁ ◁ (ρ_ k).hom := by
    rw [leftAdjointSquare.vcomp]
    bicategory
  rw [e, mateEquiv_comp_whiskerLeft, mateEquiv_vcomp al₁ al₂ ah₂, mateEquiv_comp_rightUnitor_inv,
    rightAdjointSquare.vcomp]
  bicategory

/-- The transposition of a 2-cell `t ≫ x ≫ h₂ ⟶ t ≫ l₂` to a 2-cell `k ≫ l₂′ ≫ x ⟶ k ≫ h₂′`:
paste the square `L : t ≫ l₂ ≅ l₁ ≫ k`, take the mate under `l₁ ⊣ l₁′` and `h₂ ⊣ h₂′`, and
paste the square `L′ : k ≫ l₂′ ≅ l₁′ ≫ t`. -/
def transposeSide (L : t ≫ l₂ ≅ l₁ ≫ k) (L' : k ≫ l₂' ≅ l₁' ≫ t) (σ : t ≫ x ≫ h₂ ⟶ t ≫ l₂) :
    k ≫ l₂' ≫ x ⟶ k ≫ h₂' :=
  (α_ k l₂' x).inv ≫ L'.hom ▷ x ≫ (α_ l₁' t x).hom ≫
    mateEquiv al₁ ah₂ ((α_ t x h₂).hom ≫ σ ≫ L.hom)

/-- The transposition of 2-cells is injective: every step is invertible. -/
theorem transposeSide_injective (L : t ≫ l₂ ≅ l₁ ≫ k) (L' : k ≫ l₂' ≅ l₁' ≫ t) :
    Function.Injective (transposeSide ah₂ al₁ L L' (x := x)) := by
  intro σ σ' h
  have h₁ : mateEquiv al₁ ah₂ ((α_ t x h₂).hom ≫ σ ≫ L.hom) =
      mateEquiv al₁ ah₂ ((α_ t x h₂).hom ≫ σ' ≫ L.hom) := by
    have h' := congrArg (fun τ => (α_ l₁' t x).inv ≫ L'.inv ▷ x ≫ (α_ k l₂' x).hom ≫ τ) h
    simpa [transposeSide] using h'
  have h₂ := (mateEquiv al₁ ah₂).injective h₁
  rwa [cancel_epi, cancel_mono] at h₂

/-- The transposition of the side of the axiom that is pasted from a cell `Ψ`, a square `ν` and
a triangle `γ`: the same cell `Ψ`, the transpose of `γ` and the mate of `ν`. -/
theorem transposeSide_left (L : t ≫ l₂ ≅ l₁ ≫ k) (L' : k ≫ l₂' ≅ l₁' ≫ t) (Ψ : t ≫ x ⟶ c ≫ n)
    (ν : n ≫ h₂ ⟶ h₁ ≫ k) (γ : c ≫ h₁ ⟶ l₁) :
    transposeSide ah₂ al₁ L L' ((α_ t x h₂).inv ≫ Ψ ▷ h₂ ≫ (α_ c n h₂).hom ≫ c ◁ ν ≫
        (α_ c h₁ k).inv ≫ γ ▷ k ≫ L.inv) =
      (α_ k l₂' x).inv ≫ L'.hom ▷ x ≫ (α_ l₁' t x).hom ≫ l₁' ◁ Ψ ≫ (α_ l₁' c n).inv ≫
        transpose al₁ ah₁ γ ▷ n ≫ mateEquiv ah₁ ah₂ ν := by
  have e : (α_ t x h₂).hom ≫ ((α_ t x h₂).inv ≫ Ψ ▷ h₂ ≫ (α_ c n h₂).hom ≫ c ◁ ν ≫
        (α_ c h₁ k).inv ≫ γ ▷ k ≫ L.inv) ≫ L.hom =
      Ψ ▷ h₂ ≫ (α_ c n h₂).hom ≫ c ◁ ν ≫ (α_ c h₁ k).inv ≫ γ ▷ k := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [transposeSide, e, mateEquiv_whiskerRight_comp, mateEquiv_triangle_square ah₁ ah₂ al₁]

/-- The transposition of the side of the axiom that is pasted from a cell `Ω` and a triangle
`γ`, when `L′` is the inverse of the mate of `L`: the same cell `Ω` and the transpose of `γ`. -/
theorem transposeSide_right (L : t ≫ l₂ ≅ l₁ ≫ k) (L' : k ≫ l₂' ≅ l₁' ≫ t)
    (hL : mateEquiv al₁ al₂ L.hom = L'.inv) (Ω : x ⟶ d) (γ : d ≫ h₂ ⟶ l₂) :
    transposeSide ah₂ al₁ L L' (t ◁ (Ω ▷ h₂ ≫ γ)) = k ◁ (l₂' ◁ Ω ≫ transpose al₂ ah₂ γ) := by
  have e : (α_ t x h₂).hom ≫ t ◁ (Ω ▷ h₂ ≫ γ) ≫ L.hom =
      (t ◁ Ω) ▷ h₂ ≫ (α_ t d h₂).hom ≫ t ◁ γ ≫ L.hom := by
    bicategory
  rw [transposeSide, e, mateEquiv_whiskerRight_comp, mateEquiv_square_triangle ah₂ al₁ al₂, hL]
  calc _ = 𝟙 _ ⊗≫ (L'.hom ▷ x ≫ (l₁' ≫ t) ◁ Ω) ⊗≫ L'.inv ▷ d ⊗≫
          k ◁ transpose al₂ ah₂ γ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (k ≫ l₂') ◁ Ω ⊗≫ (L'.hom ≫ L'.inv) ▷ d ⊗≫ k ◁ transpose al₂ ah₂ γ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- A unit axiom stated with left adjoints `h₁`, `h₂`, `l₁`, `l₂` is equivalent to its
transposed form, stated with their right adjoints: the triangles `γ₁`, `γ₂` are replaced by
their transposes, the square `ν` by its mate `ν′` and the square `L` by the inverse `L′` of its
mate. -/
theorem transposed_iff_printed (L : t ≫ l₂ ≅ l₁ ≫ k) (L' : k ≫ l₂' ≅ l₁' ≫ t)
    (hL : mateEquiv al₁ al₂ L.hom = L'.inv) (Ψ : t ≫ x ⟶ c ≫ n) (ν : n ≫ h₂ ⟶ h₁ ≫ k)
    (ν' : h₁' ≫ n ⟶ k ≫ h₂') (hν : mateEquiv ah₁ ah₂ ν = ν') (γ₁ : c ≫ h₁ ⟶ l₁) (Ω : x ⟶ d)
    (γ₂ : d ≫ h₂ ⟶ l₂) :
    (α_ t x h₂).inv ≫ Ψ ▷ h₂ ≫ (α_ c n h₂).hom ≫ c ◁ ν ≫ (α_ c h₁ k).inv ≫ γ₁ ▷ k ≫ L.inv =
        t ◁ (Ω ▷ h₂ ≫ γ₂) ↔
      (α_ k l₂' x).inv ≫ L'.hom ▷ x ≫ (α_ l₁' t x).hom ≫ l₁' ◁ Ψ ≫ (α_ l₁' c n).inv ≫
          transpose al₁ ah₁ γ₁ ▷ n ≫ ν' =
        k ◁ (l₂' ◁ Ω ≫ transpose al₂ ah₂ γ₂) := by
  rw [← hν, ← transposeSide_left ah₁ ah₂ al₁ L L' Ψ ν γ₁,
    ← transposeSide_right ah₂ al₁ al₂ L L' hL Ω γ₂]
  exact (transposeSide_injective ah₂ al₁ L L').eq_iff.symm

/-- `transposed_iff_printed` for the pastings of (MBTA3): the two sides stated with left
adjoints are pasted from an interchange `W`, a cell `P`, squares `N`, `R` and triangles `δ₁`,
`δ₂`, `Z`; the transposed sides are pasted from the same `W`, `P`, `Z`, the transposes of the
triangles `δ₁`, `δ₂`, the mate `N′` of the inverse of `N` and the inverse `R′` of the mate of
`R`. -/
theorem pasted_iff_printed {P₁ P₂ Q₁ : C} {a₁ : P₀ ⟶ P₁} {p : P₁ ⟶ Q₁} {q : Q₁ ⟶ P₂}
    {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {b : Q₀ ⟶ Q₁} {a₂ : Q₀ ⟶ P₂} (W : t ≫ b ≅ a₁ ≫ p)
    (P : p ≫ q ≫ χ₂ ≅ χ₁ ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂) (δ₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁)
    (δ₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂) (R : t ≫ l₂ ≅ l₁ ≫ k) (Z : b ≫ q ≅ a₂) (R' : k ≫ l₂' ≅ l₁' ≫ t)
    (hR : mateEquiv al₁ al₂ R.hom = R'.inv) (N' : h₁' ≫ n ⟶ k ≫ h₂')
    (hN : mateEquiv ah₁ ah₂ N.inv = N') :
    ((α_ t b (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso W (q ≫ χ₂ ≫ h₂) ≪≫
        α_ a₁ p (q ≫ χ₂ ≫ h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a₁ (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso P h₂) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ h₁ k).symm ≪≫ (α_ a₁ (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso δ₁ k ≪≫ R.symm).hom =
      (whiskerLeftIso t (α_ b q (χ₂ ≫ h₂)).symm ≪≫ whiskerLeftIso t (whiskerRightIso Z (χ₂ ≫ h₂)) ≪≫
        whiskerLeftIso t δ₂).hom ↔
    (α_ k l₂' (b ≫ q ≫ χ₂)).inv ≫ R'.hom ▷ (b ≫ q ≫ χ₂) ≫ (α_ l₁' t (b ≫ q ≫ χ₂)).hom ≫
        l₁' ◁ ((α_ t b (q ≫ χ₂)).inv ≫ W.hom ▷ (q ≫ χ₂) ≫ (α_ a₁ p (q ≫ χ₂)).hom ≫
          a₁ ◁ P.hom ≫ (α_ a₁ χ₁ n).inv) ≫
        (α_ l₁' (a₁ ≫ χ₁) n).inv ≫ transpose al₁ ah₁ ((α_ a₁ χ₁ h₁).hom ≫ δ₁.hom) ▷ n ≫ N' =
      k ◁ (l₂' ◁ ((α_ b q χ₂).inv ≫ Z.hom ▷ χ₂) ≫
        transpose al₂ ah₂ ((α_ a₂ χ₂ h₂).hom ≫ δ₂.hom)) := by
  refine Iff.trans ?_ (transposed_iff_printed ah₁ ah₂ al₁ al₂ R R' hR
    ((α_ t b (q ≫ χ₂)).inv ≫ W.hom ▷ (q ≫ χ₂) ≫ (α_ a₁ p (q ≫ χ₂)).hom ≫ a₁ ◁ P.hom ≫
      (α_ a₁ χ₁ n).inv) N.inv N' hN ((α_ a₁ χ₁ h₁).hom ≫ δ₁.hom)
    ((α_ b q χ₂).inv ≫ Z.hom ▷ χ₂) ((α_ a₂ χ₂ h₂).hom ≫ δ₂.hom))
  have eA : t ◁ ((α_ b (q ≫ χ₂) h₂).hom ≫ b ◁ (α_ q χ₂ h₂).hom) ≫
      ((α_ t b (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso W (q ≫ χ₂ ≫ h₂) ≪≫
        α_ a₁ p (q ≫ χ₂ ≫ h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a₁ (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso P h₂) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ h₁ k).symm ≪≫ (α_ a₁ (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso δ₁ k ≪≫ R.symm).hom =
      (α_ t (b ≫ q ≫ χ₂) h₂).inv ≫ ((α_ t b (q ≫ χ₂)).inv ≫ W.hom ▷ (q ≫ χ₂) ≫
        (α_ a₁ p (q ≫ χ₂)).hom ≫ a₁ ◁ P.hom ≫ (α_ a₁ χ₁ n).inv) ▷ h₂ ≫
        (α_ (a₁ ≫ χ₁) n h₂).hom ≫ (a₁ ≫ χ₁) ◁ N.inv ≫ (α_ (a₁ ≫ χ₁) h₁ k).inv ≫
        ((α_ a₁ χ₁ h₁).hom ≫ δ₁.hom) ▷ k ≫ R.inv := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  have eB : t ◁ ((α_ b (q ≫ χ₂) h₂).hom ≫ b ◁ (α_ q χ₂ h₂).hom) ≫
      (whiskerLeftIso t (α_ b q (χ₂ ≫ h₂)).symm ≪≫ whiskerLeftIso t (whiskerRightIso Z (χ₂ ≫ h₂)) ≪≫
        whiskerLeftIso t δ₂).hom =
      t ◁ (((α_ b q χ₂).inv ≫ Z.hom ▷ χ₂) ▷ h₂ ≫ (α_ a₂ χ₂ h₂).hom ≫ δ₂.hom) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  rw [← eA, ← eB, cancel_epi]

end Core

section StrongTrans

variable {B D : Type*} [Bicategory B] [Bicategory D] {F G : B ⥤ᵖ D}

/-- The naturality cell of a strong transformation at a right adjoint `g` is the mate of the
inverse of its naturality cell at the left adjoint `f`, under the images of the adjunction
`f ⊣ g`. -/
theorem mateEquiv_naturality_inv (θ : F ⟶ G) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    mateEquiv (F.mapAdjunction adj) (G.mapAdjunction adj) (θ.naturality f).inv =
      (θ.naturality g).hom := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  simp only [Pseudofunctor.mapAdjunction_unit, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  have h1 : (ρ_ (θ.app a)).inv ≫ θ.app a ◁ (G.mapId a).inv =
      (λ_ (θ.app a)).inv ≫ (F.mapId a).inv ▷ θ.app a ≫ (θ.naturality (𝟙 a)).hom := by
    rw [Pseudofunctor.StrongTrans.naturality_id_hom]
    simp
  have h2 := θ.naturality_naturality adj.unit
  have h3 := θ.naturality_comp f g
  rw [reassoc_of% h1, ← reassoc_of% h2, reassoc_of% h3]
  simp

/-- The naturality cell of the inverse of an adjoint equivalence `e` of homomorphisms is the
inverse of the mate of the naturality cell of `e`, under the adjunctions of the components. -/
theorem mateEquiv_naturality_hom (e : F ≌ G) {a b : B} (f : a ⟶ b) :
    mateEquiv (Equivalence.appAdjunction e a) (Equivalence.appAdjunction e b)
        (e.hom.naturality f).hom = (e.inv.naturality f).inv := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  have h : F.map f ◁ e.unit.hom.as.app b ≫ (α_ (F.map f) (e.hom.app b) (e.inv.app b)).inv ≫
      (e.hom.naturality f).hom ▷ e.inv.app b ≫ (α_ (e.hom.app a) (G.map f) (e.inv.app b)).hom ≫
      e.hom.app a ◁ (e.inv.naturality f).hom ≫ (α_ (e.hom.app a) (e.inv.app a) (F.map f)).inv =
      (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv ≫ e.unit.hom.as.app a ▷ F.map f := by
    have h := e.unit.hom.as.naturality f
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom] at h
    exact h.trans (Category.assoc _ _ _)
  rw [← cancel_epi (ρ_ (F.map f)).hom, ← cancel_mono (e.hom.app a ◁ (e.inv.naturality f).hom),
    ← cancel_mono (α_ (e.hom.app a) (e.inv.app a) (F.map f)).inv]
  simp only [Equivalence.appAdjunction, Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, Iso.hom_inv_id, Category.comp_id]
  exact h.symm

end StrongTrans

end PrintedUnitAxiom

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}

namespace TensorUnit

/-- The adjunction `r_X ⊣ r•_X` between the right unitor and its adjoint inverse. -/
def _root_.CategoryTheory.TensorUnit.rAdjunction (U : TensorUnit S) (X : M) :
    U.rApp X ⊣ U.rInvApp X :=
  Equivalence.appAdjunction U.rightUnitor X

/-- The pseudonaturality 2-cell `x ≫ r• ≅ r• ≫ (x ⊗ 1)` of the adjoint inverse of the right
unitor. -/
def _root_.CategoryTheory.TensorUnit.rInvNat (U : TensorUnit S) {X X' : M} (x : X ⟶ X') :
    x ≫ U.rInvApp X' ≅ U.rInvApp X ≫ S.tensorHom x (𝟙 U.unit) :=
  U.rightUnitor.inv.naturality x

/-- The naturality cell of `r•` is the inverse of the mate of the naturality cell of `r`. -/
theorem _root_.CategoryTheory.TensorUnit.mateEquiv_rNat (U : TensorUnit S) {X X' : M} (x : X ⟶ X') :
    mateEquiv (U.rAdjunction X) (U.rAdjunction X') (U.rNat x).hom = (U.rInvNat x).inv :=
  PrintedUnitAxiom.mateEquiv_naturality_hom U.rightUnitor x

end TensorUnit

namespace MonoidalHomomorphismData

/-- The inverse of the cell `δ` of Fig. 2.5, the cell that Figs. 2.12 and 2.13 label `δ⁻¹`, is
the transpose of the structure cell `δ : (1 ⊗ ι) ≫ χ ≫ H(r) ≅ r′` under the adjunctions
`r′ ⊣ r′•` and `H(r) ⊣ H(r•)`. -/
theorem δFig_inv (H : MonoidalHomomorphismData U U') (A : M) :
    (H.δFig A).inv =
      PrintedUnitAxiom.transpose (U'.rAdjunction (H.obj A)) (H.mapAdjunction (U.rAdjunction A))
        ((α_ _ _ _).hom ≫ (H.δ A).hom) :=
  PrintedUnitAxiom.transpose_eq_inv _ _ (H.δ A) (U'.rCounitIso (H.obj A)) rfl
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso (U.rUnitIso A) ≪≫ H.mapId _) (Category.assoc _ _ _)

end MonoidalHomomorphismData

namespace MonoidalTransformationData

variable {H₁ H₂ : MonoidalHomomorphismData U U'}

/-- The 2-cell (MBTA3.a) as Fig. 2.12 draws it, for the right unitor `r• : a → a ⊗ 1`: from
`θ_A ≫ r′• ≫ (1 ⊗ ι) ≫ (1 ⊗ θ_I) ≫ χ̄` to `θ_A ≫ H̄(r•)`. Pasted, in this order: `r′_θ`, the
naturality cell of `r′•` at `θ_A`; `φ^⊗`, the interchange of `θ_A ⊗ 1` and `1 ⊗ ι`; `Π_{A,I}`
(`splitTensorMod`); `δ⁻¹`, the inverse of `δFig` of `H`; `θ_r`, the naturality cell of `θ` at
`r•_A`. -/
def mbta3aPrinted (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    θ.app A ≫ U'.rInvApp (H₂.obj A) ≫ S'.tensorHom (𝟙 (H₂.obj A)) H₁.ι.hom ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (θ.app U.unit) ≫ H₂.χ.hom.app (A, U.unit) ⟶
      θ.app A ≫ H₂.map (U.rInvApp A) :=
  (α_ _ _ _).inv ≫ (U'.rInvNat (θ.app A)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    U'.rInvApp (H₁.obj A) ◁ ((α_ _ _ _).inv ≫
      (S'.tensorNat (idNat (θ.app A)) (idNat H₁.ι.hom).symm).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      S'.tensorHom (𝟙 (H₁.obj A)) H₁.ι.hom ◁ (θ.splitTensorMod A U.unit).hom ≫
      (α_ _ _ _).inv) ≫
    (α_ _ _ _).inv ≫ (H₁.δFig A).inv ▷ θ.app (S.tensorObj A U.unit) ≫
    (θ.naturality (U.rInvApp A)).hom

/-- The 2-cell (MBTA3.b) as Fig. 2.13 draws it, with the boundary of `mbta3aPrinted`. Pasted, in
this order: `1 ⊗ M` (the tensorator, then the identity of `H̄(A)` tensored with `unitMod`);
`δ̄⁻¹`, the inverse of `δFig` of `H̄`. -/
def mbta3bPrinted (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    θ.app A ≫ U'.rInvApp (H₂.obj A) ≫ S'.tensorHom (𝟙 (H₂.obj A)) H₁.ι.hom ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (θ.app U.unit) ≫ H₂.χ.hom.app (A, U.unit) ⟶
      θ.app A ≫ H₂.map (U.rInvApp A) :=
  θ.app A ◁ (U'.rInvApp (H₂.obj A) ◁ ((α_ _ _ _).inv ≫
      (tensorator S'.tensor (𝟙 (H₂.obj A)) (𝟙 (H₂.obj A)) H₁.ι.hom (θ.app U.unit) ≪≫
        S'.tensorHomIso (λ_ (𝟙 (H₂.obj A))) θ.unitMod).hom ▷ H₂.χ.hom.app (A, U.unit)) ≫
    (H₂.δFig A).inv)

/-- At every object, the two sides of (MBTA3), stated for the right unitor `r : A ⊗ I → A`,
agree exactly when the two pastings of Figs. 2.12 and 2.13, drawn for `r• : a → a ⊗ 1`,
agree. -/
theorem mbta3_iff_printed (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (θ.mbta3a A).hom = (θ.mbta3b A).hom ↔ θ.mbta3aPrinted A = θ.mbta3bPrinted A := by
  rw [mbta3aPrinted, mbta3bPrinted, MonoidalHomomorphismData.δFig_inv,
    MonoidalHomomorphismData.δFig_inv]
  exact PrintedUnitAxiom.pasted_iff_printed
    (H₁.mapAdjunction (U.rAdjunction A)) (H₂.mapAdjunction (U.rAdjunction A))
    (U'.rAdjunction (H₁.obj A)) (U'.rAdjunction (H₂.obj A))
    (S'.tensorNat (idNat (θ.app A)) (idNat H₁.ι.hom).symm) (θ.splitTensorMod A U.unit)
    (θ.naturality (U.rApp A)) (H₁.δ A) (H₂.δ A) (U'.rNat (θ.app A))
    (tensorator S'.tensor (𝟙 (H₂.obj A)) (𝟙 (H₂.obj A)) H₁.ι.hom (θ.app U.unit) ≪≫
      S'.tensorHomIso (λ_ (𝟙 (H₂.obj A))) θ.unitMod)
    (U'.rInvNat (θ.app A)) (U'.mateEquiv_rNat (θ.app A)) (θ.naturality (U.rInvApp A)).hom
    (PrintedUnitAxiom.mateEquiv_naturality_inv θ.toStrongTrans (U.rAdjunction A))

end MonoidalTransformationData

end CategoryTheory.Bicategory

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
