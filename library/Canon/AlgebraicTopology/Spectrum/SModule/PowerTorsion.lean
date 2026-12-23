import Canon.AlgebraicTopology.Spectrum.SModule.Localization

universe v u
open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]

/-- The homotopy cofibre sequence `M → M[1/x] → M/x^∞ → ΣM` of an `R`-module `M` and
`x ∈ π_d(R)`: the chosen distinguished triangle on the localization map `λ : M → M[1/x]`, where
`M[1/x]` is the telescope localization at the sequence constant at `x`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Definition 10.1
(p. 380).
Catalogue: ht-def-x-power-torsion-cofiber-of-a-module-spectrum. -/
def powerTorsionCofiberTriangle {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (M : C) : Triangle C :=
  Triangle.mk (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M)
    (cofiberπ (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M))
    (distinguished_cocone_triangle
      (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M)).choose_spec.choose_spec.choose

/-- The `x`-power-torsion cofibre `M/x^∞` of an `R`-module `M` at `x ∈ π_d(R)`: the homotopy
cofibre of the localization map `M → M[1/x]`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Definition 10.1
(p. 380).
Catalogue: ht-def-x-power-torsion-cofiber-of-a-module-spectrum. -/
abbrev powerTorsionCofiber {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (M : C) : C :=
  (powerTorsionCofiberTriangle x M).obj₃

/-- The iterated power-torsion cofibre `R/(x^∞, y^∞) = R/x^∞ ∧_R R/y^∞` of `R` at
`x ∈ π_d(R)`, `y ∈ π_e(R)`, the corner of the square of cofibre sequences obtained by inverting
`x` and `y`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §10.2,
unnumbered (p. 380).
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on. -/
def powerTorsionCofiberPair {d e : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (y : unitSphere C e ⟶ 𝟙_ C) :
    C :=
  powerTorsionCofiber x (𝟙_ C) ⊗ powerTorsionCofiber y (𝟙_ C)

/-- The iterated power-torsion cofibre `R/(x^∞, y^∞, z^∞) = R/x^∞ ∧_R R/y^∞ ∧_R R/z^∞` of `R` at
`x ∈ π_d(R)`, `y ∈ π_e(R)`, `z ∈ π_f(R)`, the corner of the cube of cofibre sequences obtained by
inverting `x`, `y` and `z`; bracketed as `R/(x^∞, y^∞) ∧_R R/z^∞`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §10.2,
unnumbered (p. 380).
Catalogue: ht-con-iterated-power-torsion-cofiber-of-a-commutative-s-algebra-on-2. -/
def powerTorsionCofiberTriple {d e f : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    (y : unitSphere C e ⟶ 𝟙_ C) (z : unitSphere C f ⟶ 𝟙_ C) : C :=
  powerTorsionCofiberPair x y ⊗ powerTorsionCofiber z (𝟙_ C)

/-- The homotopy fibre sequence `Γ_x M → M → M[1/x] → ΣΓ_x M` of an `R`-module `M` and
`x ∈ π_d(R)`: the chosen distinguished triangle ending in the localization map `M → M[1/x]`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Remark 10.2
(p. 381).
Catalogue: ht-con-local-cohomology-spectrum. -/
def homotopyLocalCohomologyTriangle {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (M : C) : Triangle C :=
  Triangle.mk
    (distinguished_cocone_triangle₁
      (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M)).choose_spec.choose
    (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M)
    (distinguished_cocone_triangle₁
      (homotopyLocalizationMap (fun _ => ⟨d, x⟩) M)).choose_spec.choose_spec.choose

/-- The local cohomology (homotopy `x`-power torsion) spectrum `Γ_x M` of an `R`-module `M` at
`x ∈ π_d(R)` (Greenlees–May): the homotopy fibre of the localization map `M → M[1/x]`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Remark 10.2
(p. 381).
Catalogue: ht-con-local-cohomology-spectrum. -/
abbrev homotopyLocalCohomology {d : ℤ} (x : unitSphere C d ⟶ 𝟙_ C) (M : C) : C :=
  (homotopyLocalCohomologyTriangle x M).obj₁

/-- The iterated local cohomology spectrum `Γ_(x,y) M = Γ_x(Γ_y M)` at `x ∈ π_d(R)`, `y ∈ π_e(R)`;
for `M = R` the double homotopy fibre of the square defining `R/(x^∞, y^∞)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Remark 10.2
(p. 381).
Catalogue: ht-con-local-cohomology-spectrum. -/
def homotopyLocalCohomologyPair {d e : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    (y : unitSphere C e ⟶ 𝟙_ C) (M : C) : C :=
  homotopyLocalCohomology x (homotopyLocalCohomology y M)

/-- The iterated local cohomology spectrum `Γ_(x,y,z) M = Γ_x(Γ_y(Γ_z M))` at `x ∈ π_d(R)`,
`y ∈ π_e(R)`, `z ∈ π_f(R)`; for `M = R` the triple homotopy fibre of the cube defining
`R/(x^∞, y^∞, z^∞)`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Remark 10.2
(p. 381).
Catalogue: ht-con-local-cohomology-spectrum. -/
def homotopyLocalCohomologyTriple {d e f : ℤ} (x : unitSphere C d ⟶ 𝟙_ C)
    (y : unitSphere C e ⟶ 𝟙_ C) (z : unitSphere C f ⟶ 𝟙_ C) (M : C) : C :=
  homotopyLocalCohomology x (homotopyLocalCohomologyPair y z M)

end CategoryTheory.Pretriangulated
