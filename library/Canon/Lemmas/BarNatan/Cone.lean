import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Cones of chain maps and homotopy equivalences

Soft homological algebra behind the invariance of Bar-Natan's formal Khovanov bracket under the
third Reidemeister move (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3).

The cone `Γ(Ψ)` of a morphism of complexes `Ψ : Ω₀ ⟶ Ω₁` used there has chain objects
`Ω₀^(r+1) ⊕ Ω₁^r` and differential `(-d₀, 0; Ψ, d₁)`: this is Mathlib's
`CochainComplex.mappingCone`, with the same signs.

The main result is `CochainComplex.mappingCone.homotopyEquivalences_mapOfHomotopy`: a square of
complexes that commutes up to homotopy and whose two horizontal maps are homotopy equivalences
induces a homotopy equivalence between the cones of its vertical maps. Lemma 4.5 of that paper
(the cone is unchanged, up to homotopy equivalence, when a map is composed with the inclusion of a
strong deformation retract) is the special case where one horizontal map is an identity:
`homotopyEquivalences_map_comp_left` and `homotopyEquivalences_map_comp_right`.  The pattern of
the proof of invariance under the third Reidemeister move is
`CochainComplex.mappingCone.nonempty_homotopyEquiv_of_zigzag`.
-/

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.mappingCone

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}

/-- A square of cochain complexes commuting up to a homotopy `H`, whose horizontal maps `a` and
`b` are homotopy equivalences, induces a homotopy equivalence `mapOfHomotopy H` between the
mapping cones of its vertical maps. -/
theorem homotopyEquivalences_mapOfHomotopy (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))
    (ha : homotopyEquivalences C (ComplexShape.up ℤ) a)
    (hb : homotopyEquivalences C (ComplexShape.up ℤ) b) :
    homotopyEquivalences C (ComplexShape.up ℤ) (mapOfHomotopy H) := by
  rw [← isIso_quotient_map_iff_homotopyEquivalences] at ha hb ⊢
  exact Pretriangulated.isIso₃_of_isIso₁₂ (trianglehMapOfHomotopy H)
    (HomotopyCategory.mappingCone_triangleh_distinguished φ₁)
    (HomotopyCategory.mappingCone_triangleh_distinguished φ₂) ha hb

/-- A commutative square of cochain complexes whose horizontal maps `a` and `b` are homotopy
equivalences induces a homotopy equivalence `map φ₁ φ₂ a b comm` between the mapping cones of its
vertical maps. -/
theorem homotopyEquivalences_map (comm : φ₁ ≫ b = a ≫ φ₂)
    (ha : homotopyEquivalences C (ComplexShape.up ℤ) a)
    (hb : homotopyEquivalences C (ComplexShape.up ℤ) b) :
    homotopyEquivalences C (ComplexShape.up ℤ) (map φ₁ φ₂ a b comm) := by
  rw [map_eq_mapOfHomotopy]
  exact homotopyEquivalences_mapOfHomotopy _ ha hb

/-- First half of Bar-Natan's Lemma 4.5, in the generality of an arbitrary homotopy equivalence
`F : K' ⟶ K`: the cone of `F ≫ Ψ` is homotopy equivalent to the cone of `Ψ`, through the map
which is `F` on the source summand and the identity on the target summand. -/
theorem homotopyEquivalences_map_comp_left {K K' L : CochainComplex C ℤ} (F : K' ⟶ K) (Ψ : K ⟶ L)
    (hF : homotopyEquivalences C (ComplexShape.up ℤ) F) :
    homotopyEquivalences C (ComplexShape.up ℤ)
      (map (F ≫ Ψ) Ψ F (𝟙 L) (Category.comp_id _)) :=
  homotopyEquivalences_map _ hF ⟨HomotopyEquiv.refl L, rfl⟩

/-- Second half of Bar-Natan's Lemma 4.5, in the generality of an arbitrary homotopy equivalence
`F : L ⟶ L'`: the cone of `Ψ` is homotopy equivalent to the cone of `Ψ ≫ F`, through the map
which is the identity on the source summand and `F` on the target summand. -/
theorem homotopyEquivalences_map_comp_right {K L L' : CochainComplex C ℤ} (Ψ : K ⟶ L) (F : L ⟶ L')
    (hF : homotopyEquivalences C (ComplexShape.up ℤ) F) :
    homotopyEquivalences C (ComplexShape.up ℤ)
      (map Ψ (Ψ ≫ F) (𝟙 K) F (Category.id_comp _).symm) :=
  homotopyEquivalences_map _ ⟨HomotopyEquiv.refl K, rfl⟩ hF

/-- Two chain maps `Ψ_L`, `Ψ_R` have homotopy equivalent cones as soon as their sources receive
homotopy equivalences `f_L`, `f_R` from a common complex and their targets are related by a
homotopy equivalence `b`, in such a way that `f_L ≫ Ψ_L ≫ b` is homotopic to `f_R ≫ Ψ_R`.
This is the pattern of Bar-Natan's proof of invariance under the third Reidemeister move. -/
theorem nonempty_homotopyEquiv_of_zigzag {Ω K_L L_L K_R L_R : CochainComplex C ℤ}
    (Ψ_L : K_L ⟶ L_L) (Ψ_R : K_R ⟶ L_R) (f_L : Ω ⟶ K_L) (f_R : Ω ⟶ K_R) (b : L_L ⟶ L_R)
    (hf_L : homotopyEquivalences C (ComplexShape.up ℤ) f_L)
    (hf_R : homotopyEquivalences C (ComplexShape.up ℤ) f_R)
    (hb : homotopyEquivalences C (ComplexShape.up ℤ) b)
    (H : Homotopy (f_L ≫ Ψ_L ≫ b) (f_R ≫ Ψ_R)) :
    Nonempty (HomotopyEquiv (mappingCone Ψ_L) (mappingCone Ψ_R)) := by
  obtain ⟨e₁, -⟩ := homotopyEquivalences_map_comp_left f_L Ψ_L hf_L
  obtain ⟨e₃, -⟩ := homotopyEquivalences_map_comp_left f_R Ψ_R hf_R
  have H' : Homotopy ((f_L ≫ Ψ_L) ≫ b) (𝟙 Ω ≫ f_R ≫ Ψ_R) :=
    (Homotopy.ofEq (Category.assoc _ _ _)).trans
      (H.trans (Homotopy.ofEq (Category.id_comp _).symm))
  obtain ⟨e₂, -⟩ := homotopyEquivalences_mapOfHomotopy H' ⟨HomotopyEquiv.refl Ω, rfl⟩ hb
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

/-- Two chain maps `Ψ_L`, `Ψ_R` have homotopy equivalent cones as soon as their targets map by
homotopy equivalences `g_L`, `g_R` to a common complex and their sources are related by a
homotopy equivalence `a`, in such a way that `Ψ_L ≫ g_L` is homotopic to `a ≫ Ψ_R ≫ g_R`.
This is the pattern of the proof of invariance under the second variant of the third
Reidemeister move. -/
theorem nonempty_homotopyEquiv_of_zigzag' {Ω K_L L_L K_R L_R : CochainComplex C ℤ}
    (Ψ_L : K_L ⟶ L_L) (Ψ_R : K_R ⟶ L_R) (g_L : L_L ⟶ Ω) (g_R : L_R ⟶ Ω) (a : K_L ⟶ K_R)
    (hg_L : homotopyEquivalences C (ComplexShape.up ℤ) g_L)
    (hg_R : homotopyEquivalences C (ComplexShape.up ℤ) g_R)
    (ha : homotopyEquivalences C (ComplexShape.up ℤ) a)
    (H : Homotopy (Ψ_L ≫ g_L) (a ≫ Ψ_R ≫ g_R)) :
    Nonempty (HomotopyEquiv (mappingCone Ψ_L) (mappingCone Ψ_R)) := by
  obtain ⟨e₁, -⟩ := homotopyEquivalences_map_comp_right Ψ_L g_L hg_L
  obtain ⟨e₃, -⟩ := homotopyEquivalences_map_comp_right Ψ_R g_R hg_R
  have H' : Homotopy ((Ψ_L ≫ g_L) ≫ 𝟙 Ω) (a ≫ Ψ_R ≫ g_R) :=
    (Homotopy.ofEq (Category.comp_id _)).trans H
  obtain ⟨e₂, -⟩ := homotopyEquivalences_mapOfHomotopy H' ha ⟨HomotopyEquiv.refl Ω, rfl⟩
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

omit [HasZeroObject C] in
/-- The mapping cones of two chain maps that are isomorphic as arrows are isomorphic. -/
noncomputable def isoOfIso {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ≅ K₂) (b : L₁ ≅ L₂) (comm : φ₁ ≫ b.hom = a.hom ≫ φ₂) :
    mappingCone φ₁ ≅ mappingCone φ₂ where
  hom := map φ₁ φ₂ a.hom b.hom comm
  inv := map φ₂ φ₁ a.inv b.inv (by rw [← cancel_epi a.hom, ← reassoc_of% comm]; simp)
  hom_inv_id := by
    rw [← map_comp]
    simp only [Iso.hom_inv_id]
    exact map_id φ₁
  inv_hom_id := by
    rw [← map_comp]
    simp only [Iso.inv_hom_id]
    exact map_id φ₂

end CochainComplex.mappingCone

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- The shift of a homotopy equivalence of cochain complexes is a homotopy equivalence. -/
theorem homotopyEquivalences_shift {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : homotopyEquivalences C (ComplexShape.up ℤ) f) (n : ℤ) :
    homotopyEquivalences C (ComplexShape.up ℤ)
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).map f) := by
  rw [← isIso_quotient_map_iff_homotopyEquivalences] at hf ⊢
  exact (NatIso.isIso_map_iff ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).commShiftIso n)
    f).2 (by dsimp; infer_instance)

/-- Homotopy equivalent cochain complexes have homotopy equivalent shifts. -/
theorem nonempty_homotopyEquiv_shift {K L : CochainComplex C ℤ}
    (h : Nonempty (HomotopyEquiv K L)) (n : ℤ) : Nonempty (HomotopyEquiv (K⟦n⟧) (L⟦n⟧)) := by
  obtain ⟨e⟩ := h
  obtain ⟨e', -⟩ := homotopyEquivalences_shift e.hom ⟨e, rfl⟩ n
  exact ⟨e'⟩

end CochainComplex
