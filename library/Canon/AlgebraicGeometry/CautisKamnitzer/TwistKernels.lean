/-
Cones of adjunction morphisms between kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.KernelTransform
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Cones of adjunction morphisms between kernels

Convolution with a kernel `P` on `X × Y` has a right adjoint, the convolution with a kernel `P_R` on
`Y × X`.  At the diagonals the counit and the unit are morphisms `P * P_R ⟶ 𝒪_Δ` on `Y × Y` and
`𝒪_Δ ⟶ P_R * P` on `X × X`.  Up to shifts and twists, their cones are the kernels of crossings when
`P` or `P_R` is the kernel of a cap.

## Main definitions

* `CautisKamnitzer.IsCounitCone P C`: `C` is a cone of `P * P_R ⟶ 𝒪_Δ`.
* `CautisKamnitzer.IsUnitCone R C`: `C` is a cone of `𝒪_Δ ⟶ P_R * P` for the kernel `P` with
  `P_R = R`.
-/

open CategoryTheory AlgebraicGeometry Pretriangulated

open FurtherTheory.EquivariantSheaf

noncomputable section

namespace CautisKamnitzer

variable {d : ℤ} {w : Fin 2 → ℤ} {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}

/-- **The cone of the counit**: `C` is the cone `𝒯_P` of the morphism `β_P : P * P_R ⟶ 𝒪_Δ` on
`Y_b × Y_b`, for the kernel `P` on `Y_a × Y_b` and the kernel `P_R` on `Y_b × Y_a` whose convolution
is right adjoint to that with `P`.  The morphism `β_P` is the counit at the diagonal `𝒪_Δ`.

See more: cautis-kamnitzer-knot-homology-derived p.11
See more: cautis-kamnitzer-knot-homology-derived p.10
Convention: `P_R` is the kernel whose convolution is right adjoint to that with `P`, which determines it. -/
def IsCounitCone (P : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w)))
    (C : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hb d w))) : Prop :=
  let Δ := ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0
  ∃ (R : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram ha d w)))
    (γ : convolve (X := chartDiagram hb d w) P ⊣ convolve R) (g : Δ ⟶ C)
    (h : C ⟶ ((convolve P).obj ((convolve R).obj Δ))⟦(1 : ℤ)⟧),
      Triangle.mk (γ.counit.app Δ) g h ∈ distTriang _

/-- **The cone of the unit**: `C` is a cone of the morphism `σ_P : 𝒪_Δ ⟶ P_R * P` on `Y_b × Y_b`,
for the kernel `P` on `Y_b × Y_a` whose `P_R` is the kernel `R` on `Y_a × Y_b`.  The morphism `σ_P`
is the unit, at the diagonal `𝒪_Δ`, of the adjunction between the convolutions with `P` and with
`R`.  In terms of `R` it is the morphism `𝒪_Δ ⟶ R * R_L`.

See more: cautis-kamnitzer-knot-homology-derived p.11
See more: cautis-kamnitzer-knot-homology-derived p.9
Convention: stated for `R = P_R`, so that `P = R_L` and `C = (𝒯_R)_L[1]` in the triangle `(𝒯_R)_L ⟶ 𝒪_Δ ⟶ R * R_L` of p.11; the shifts and twists that turn a cone into the kernel of a crossing are not included. -/
def IsUnitCone (R : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w)))
    (C : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hb d w))) : Prop :=
  let Δ := ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0
  ∃ (P : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram ha d w)))
    (τ : convolve (X := chartDiagram hb d w) P ⊣ convolve R)
    (g : (convolve R).obj ((convolve P).obj Δ) ⟶ C) (h : C ⟶ Δ⟦(1 : ℤ)⟧),
      Triangle.mk (τ.unit.app Δ) g h ∈ distTriang _

end CautisKamnitzer

end
