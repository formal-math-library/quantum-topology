import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.StronglyInitial

/-!
# Colimit cocones in simplicial sets

A cocone under a diagram `p : K ⟶ C` with vertex `x` is a map `h : K ⊗ Δ[1] ⟶ C` which is
`p` over the vertex `0` of `Δ[1]` and constant at `x` over the vertex `1`.  It is a colimit
cocone when the vertex of the alternative slice `C^{p/}` that it defines is strongly initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K C D : SSet.{u}}

/-- The vertex of the alternative slice under `ι₀ ≫ h` given by a map `h : K ⊗ Δ[1] ⟶ C`
that is constant at the vertex `x` over the vertex `1` of `Δ[1]`. -/
noncomputable def altSlice.coconeVertex (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = const x) : (altSlice (ι₀ ≫ h)) _⦋0⦌ :=
  ⟨⟨(fst K Δ[0] ▷ Δ[1]) ≫ h, const x⟩, by
    constructor
    · rw [ι₀_comp_assoc]
    · rw [ι₁_comp_assoc, hx]; rfl⟩

/-- A map `h : K ⊗ Δ[1] ⟶ C` *is a colimit cocone with vertex `x`* if it is constant at `x`
over the vertex `1` of `Δ[1]` and the vertex of the alternative slice `C^{p/}` that it
defines, for `p` its restriction over the vertex `0`, is strongly initial.

See more: lurie-htt p.65 ; lurie-htt p.259 -/
def IsColimitCocone (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) : Prop :=
  ∃ hx : ι₁ ≫ h = const x, IsStronglyInitial (altSlice.coconeVertex h x hx)

/-- The simplicial set `C` *admits `K`-indexed colimits* if every diagram `K ⟶ C` is the
restriction of a colimit cocone.

See more: lurie-htt p.65 -/
def HasColimitsOfShape (K C : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, ∃ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x

/-- A map `F : C ⟶ D` *preserves `K`-indexed colimits* if it carries colimit cocones on
`K`-indexed diagrams to colimit cocones.

See more: lurie-htt p.65 -/
def PreservesColimitsOfShape (K : SSet.{u}) (F : C ⟶ D) : Prop :=
  ∀ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x → IsColimitCocone (h ≫ F) (F.app _ x)

end InfinityCat
