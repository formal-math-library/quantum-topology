import Canon.Algebra.Vertex.Rational.AntiChiral
import Canon.Models.CommutativeChiralAlgebra

noncomputable section

namespace ChiralSymmetryTests

open VertexOperator CommutativeChiralModel

section General

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Chiral algebras with different central charges are not isomorphic.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem isEmpty_iso_of_centralCharge_ne {A : ChiralAlgebra V} {B : ChiralAlgebra W}
    (h : A.centralCharge ≠ B.centralCharge) : IsEmpty (ChiralAlgebra.Iso A B) :=
  ⟨fun e => h e.centralCharge_eq⟩

/-- The anti-chiral algebra carries the central charge of the chiral one: in `Ā`,
`ω̄_(3) ω̄ = (c/2)|0⟩` with the central charge `c` of `A`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem antiChiral_ncoeff_three (S : CFT.ChiralSymmetry V W) :
    ncoeff (S.antiChiral.field S.antiChiral.conformalVector) 3 S.antiChiral.conformalVector =
      (S.chiral.centralCharge / 2) • S.antiChiral.vacuum := by
  rw [S.antiChiral.ncoeff_three_conformalVector, S.centralCharge_eq]

/-- If `A ≅ Ā`, the two algebras have the same `L₀`-weights: `μ` is the weight of a nonzero state
of `A` iff it is the weight of a nonzero state of `Ā`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem IsLeftRightIsomorphic.exists_weight_iff {S : CFT.ChiralSymmetry V W}
    (hS : S.IsLeftRightIsomorphic) (μ : ℂ) :
    (∃ a ≠ 0, a ∈ Module.End.eigenspace (ncoeff (S.chiral.field S.chiral.conformalVector) 1) μ) ↔
      ∃ b ≠ 0, b ∈ Module.End.eigenspace
        (ncoeff (S.antiChiral.field S.antiChiral.conformalVector) 1) μ := by
  obtain ⟨e⟩ := hS
  constructor
  · rintro ⟨a, ha, hmem⟩
    exact ⟨e.toLinearEquiv a, (LinearEquiv.map_ne_zero_iff _).mpr ha,
      (e.apply_mem_eigenspace_iff a μ).mpr hmem⟩
  · rintro ⟨b, hb, hmem⟩
    refine ⟨e.toLinearEquiv.symm b, (LinearEquiv.map_ne_zero_iff _).mpr hb, ?_⟩
    rw [← e.apply_mem_eigenspace_iff, LinearEquiv.apply_symm_apply]
    exact hmem

end General

/-- The swap `(x, y) ↦ (y, x)` of `ℂ × ℂ`, an isomorphism of its commutative chiral algebra
(it keeps `1`, `0` and products).
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
def swapIso : ChiralAlgebra.Iso (chiralAlgebra (ℂ × ℂ)) (chiralAlgebra (ℂ × ℂ)) where
  toLinearEquiv := LinearEquiv.prodComm ℂ ℂ ℂ
  map_vacuum := rfl
  map_conformalVector := map_zero _
  map_ncoeff a b n := by
    rw [ncoeff_chiralAlgebra_field, ncoeff_chiralAlgebra_field]
    split_ifs
    · rfl
    · exact map_zero _

/-- The swap is not the identity: it sends `(1, 0)` to `(0, 1)`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem swapIso_apply_ne : swapIso.toLinearEquiv ((1, 0) : ℂ × ℂ) ≠ (1, 0) := by
  intro h
  have h1 := congrArg Prod.fst h
  exact zero_ne_one h1

/-- Doubling `x ↦ 2x` on `ℂ` is a linear equivalence but no isomorphism of the chiral algebra
`ℂ`: it moves the vacuum `1` to `2`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem not_exists_iso_doubling :
    ¬∃ e : ChiralAlgebra.Iso (chiralAlgebra ℂ) (chiralAlgebra ℂ),
      e.toLinearEquiv = LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero := by
  rintro ⟨e, he⟩
  have h := e.map_vacuum
  rw [he] at h
  change (2 : ℂ) • (1 : ℂ) = 1 at h
  norm_num at h

/-- The pair `(A, Ā) = (ℂ × ℂ, ℂ × ℂ)` of commutative chiral algebras, central charge `0`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
def prodSymmetry : CFT.ChiralSymmetry (ℂ × ℂ) (ℂ × ℂ) where
  chiral := chiralAlgebra (ℂ × ℂ)
  antiChiral := chiralAlgebra (ℂ × ℂ)
  centralCharge_eq := rfl

/-- The pair `(A, Ā) = (ℂ, ℂ × ℂ)`: both at central charge `0`, of different dimensions.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
def mixedSymmetry : CFT.ChiralSymmetry ℂ (ℂ × ℂ) where
  chiral := chiralAlgebra ℂ
  antiChiral := chiralAlgebra (ℂ × ℂ)
  centralCharge_eq := rfl

/-- `(ℂ × ℂ, ℂ × ℂ)` is left-right isomorphic, through the swap (an isomorphism other than the
identity).
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem prodSymmetry_isLeftRightIsomorphic : prodSymmetry.IsLeftRightIsomorphic :=
  ⟨swapIso⟩

/-- `(ℂ, ℂ × ℂ)` is NOT left-right isomorphic although both central charges are `0`: an
isomorphism would be a linear equivalence `ℂ ≃ ℂ × ℂ`, and the dimensions are `1` and `2`. So
the restriction `A ≅ Ā` is not implied by the common central charge.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
Catalogue: qt-def-chiral-algebra. -/
theorem not_mixedSymmetry_isLeftRightIsomorphic : ¬mixedSymmetry.IsLeftRightIsomorphic := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

end ChiralSymmetryTests
