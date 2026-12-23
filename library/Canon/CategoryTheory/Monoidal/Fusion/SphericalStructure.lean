import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A natural isomorphism `ψ_X : X ≅ X**` (not necessarily a tensor one) from the identity to the
double (right) dual: DGNO's choice `ψ` on which `Tr±` and `d±` depend. See
`CategoryTheory.SphericalStructureSanity.doubleDualIsoEquivIso` for the comparison with the
library's double-dual functor `CategoryTheory.rightDoubleDual`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered,
Eq. (2)-(3).
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
structure DoubleDualIso where
  /-- The isomorphism `ψ_X : X ≅ X**`. -/
  iso (X : C) : X ≅ (Xᘁ)ᘁ
  /-- Naturality of `ψ`. -/
  naturality {X Y : C} (f : X ⟶ Y) : f ≫ (iso Y).hom = (iso X).hom ≫ (fᘁ)ᘁ

variable {C}

/-- An auxiliary coercion: a pivotal structure, forgetting that it is a tensor
isomorphism, is a choice of `ψ`, so that `Tr±` and `d±` can be formed using it.
See more: none (a helper of this library, not printed); it serves Drinfeld–Gelaki–Nikshych–Ostrik, On
braided fusion categories I, §2.4.2, unnumbered, Eq. (2)-(3).
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
def PivotalStructure.toDoubleDualIso (φ : PivotalStructure C) : DoubleDualIso C :=
  ⟨φ.iso, φ.naturality⟩

namespace DoubleDualIso

variable (ψ : DoubleDualIso C)

/-- The trace `Tr₊(f) : 𝟙 → X ⊗ X* → X** ⊗ X* → 𝟙` of `f : X → X`, through `coev_X`,
`(ψ_X f) ⊗ id` and `ev_{X*}`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered,
Eq. (2)-(3).
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
def tracePlus {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ (f ≫ (ψ.iso X).hom) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

/-- The trace `Tr₋(f) : 𝟙 → X* ⊗ X** → X* ⊗ X → 𝟙` of `f : X → X`, through `coev_{X*}`,
`id ⊗ (f ψ_X⁻¹)` and `ev_X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered,
Eq. (2)-(3).
Catalogue: qt-def-non-spherical-traces-tr-tr-and-dimensions-d. -/
def traceMinus {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ ((ψ.iso X).inv ≫ f) ≫ ε_ X Xᘁ

/-- The dimension `d₊(X) = Tr₊(id_X)`; it depends on the choice of `ψ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered.
Catalogue: qt-def-dimensions-d-x-d-x. -/
def dimPlus (X : C) : 𝟙_ C ⟶ 𝟙_ C := ψ.tracePlus (𝟙 X)

/-- The dimension `d₋(X) = Tr₋(id_X)`; it depends on the choice of `ψ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered.
Catalogue: qt-def-dimensions-d-x-d-x. -/
def dimMinus (X : C) : 𝟙_ C ⟶ 𝟙_ C := ψ.traceMinus (𝟙 X)

/-- The partial trace `id_X ⊗ Tr₊(f) : X → X ⊗ Y ⊗ Y* → X ⊗ Y** ⊗ Y* → X` of
`f : X ⊗ Y → X ⊗ Y`, through `coev_Y`, `(id_X ⊗ ψ_Y)(f ⊗ id_{Y*})` and `ev_{Y*}`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered.
Catalogue: qt-def-partial-traces-id-x-tr-f-and-tr-id-y-f. -/
def partialTracePlus {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ (f ≫ X ◁ (ψ.iso Y).hom) ▷ Yᘁ ≫
    (α_ X (Yᘁ)ᘁ Yᘁ).hom ≫ X ◁ ε_ Yᘁ (Yᘁ)ᘁ ≫ (ρ_ X).hom

/-- The partial trace `Tr₋ ⊗ id_Y(f) : Y → X* ⊗ X** ⊗ Y → X* ⊗ X ⊗ Y → Y` of
`f : X ⊗ Y → X ⊗ Y`, through `coev_{X*}`, `(id_{X*} ⊗ f)(ψ_X⁻¹ ⊗ id_Y)` and `ev_X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered.
Catalogue: qt-def-partial-traces-id-x-tr-f-and-tr-id-y-f. -/
def partialTraceMinus {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  (λ_ Y).inv ≫ η_ Xᘁ (Xᘁ)ᘁ ▷ Y ≫ (α_ Xᘁ (Xᘁ)ᘁ Y).hom ≫ Xᘁ ◁ ((ψ.iso X).inv ▷ Y ≫ f) ≫
    (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom

/-- The twisted evaluation `ev'_X = ev_{X*} ∘ (ψ_X ⊗ id_{X*}) : X ⊗ X* → 𝟙`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Appendix C, prose.
Catalogue: qt-def-twisted-evaluation-and-coevaluation-maps. -/
def twistedEv (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C := (ψ.iso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

/-- The twisted coevaluation `coev'_X = (id_{X*} ⊗ ψ_X⁻¹) ∘ coev_{X*} : 𝟙 → X* ⊗ X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Appendix C, prose.
Catalogue: qt-def-twisted-evaluation-and-coevaluation-maps. -/
def twistedCoev (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X := η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ (ψ.iso X).inv

end DoubleDualIso

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- A spherical structure `φ : PivotalStructure C` (`d₊(X) = d₋(X)` for all `X`) is
`ϕ`-positive, for a field embedding `ϕ : K → ℝ` of a subfield `K ⊆ k` (DGNO's `kRcyc`), if
`d(X) = d₊(X) = c • 𝟙` with `c ∈ K` and `ϕ(c) > 0` for every simple object `X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 2.15.
Catalogue: qt-def-positive-spherical-structure. -/
structure PivotalStructure.IsPositiveSpherical {K : Subfield k} (ϕ : K →+* ℝ)
    (φ : PivotalStructure C) : Prop where
  /-- `φ` is spherical: `d₊(X) = d₋(X)` for every `X`. -/
  dimPlus_eq_dimMinus (X : C) : φ.toDoubleDualIso.dimPlus X = φ.toDoubleDualIso.dimMinus X
  /-- `d(X) ∈ K` and `ϕ(d(X)) > 0` for every simple `X`. -/
  pos (X : C) : Simple X → ∃ c : K, φ.toDoubleDualIso.dimPlus X = (c : k) • 𝟙 (𝟙_ C) ∧ 0 < ϕ c

end MonoidalCategory

end CategoryTheory
