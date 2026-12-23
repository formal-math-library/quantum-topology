import Canon.FoamCategories.Webster.Braiding

/-!
# The functors of crossings of red strands

The degree of a `w`-Stendhal diagram is a rational number, as a crossing of red strands with the
labels `λ` and `λ'` counts `-⟨λ, λ'⟩`. All degrees lie in `1/D ℤ` for `D` the determinant of the
Cartan matrix, so the bimodule `B_w` is graded by `1/D ℤ`. For `w` the exchange of two neighbouring
red strands the derived tensor product with `B_w` is the functor of a positive crossing. It is an
equivalence, and its right adjoint is the functor of a negative crossing.

## Main definitions

* `FurtherTheory.Webster.diagramDegree`: the degree of a `w`-Stendhal diagram.
* `FurtherTheory.Webster.braidingBimodule`: the bimodule `B_w`, graded by `1/D ℤ`.
* `FurtherTheory.Webster.IsPositiveCrossing`, `FurtherTheory.Webster.IsNegativeCrossing`: a
  functor is that of a positive or of a negative crossing.
-/

universe u v

open CategoryTheory

namespace FurtherTheory.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The pairing `⟨λ_a, λ_b⟩` of two red labels, for the form on weights with
`⟨α_i, α_j⟩ = d_i c_ij`. -/
def redPairing {l : ℕ} (lam : Fin l → I → ℕ) (a b : Fin l) : ℚ :=
  C.scaledWeightForm (fun i => (lam a i : ℤ)) (fun i => (lam b i : ℤ)) / C.index

/-- The degree of a `w`-Stendhal diagram, a rational number: dots, crossings of black strands and
crossings of a black and a red strand count as in Stendhal diagrams, and a crossing of two red
strands with the labels `λ` and `λ'` counts `-⟨λ, λ'⟩`.

See more: webster-knot-invariants-higher-rep p.63
See more: webster-knot-invariants-higher-rep p.70
Convention: g is finite-dimensional, as from p.70 on, so the Cartan matrix is invertible and a label is given by its values on the coroots; for a singular matrix, outside this setting, red crossings get degree 0; the form has ⟨α_i, α_i⟩ = 2 d_i for the symmetrizers d_i of C. -/
def diagramDegree {l : ℕ} (lam : Fin l → I → ℕ) {w : Equiv.Perm (Fin l)} {ν : Multiset I}
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam w s t) : ℚ :=
  x.pairDegree C (redPairing C lam)

variable {D : ℕ} [NeZero D] (hD : (D : ℤ) = C.index) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The piece of degree `q` of the bimodule `B_w`, for a rational number `q`: the span of the
classes of the `w`-Stendhal diagrams of degree `q`.

See more: webster-knot-invariants-higher-rep p.63
Convention: one block, for the multiset ν of black labels; B_w is the quotient by the local relations and the violated diagrams, and classes are taken in it. -/
noncomputable def braidingPiece (w : Equiv.Perm (Fin l)) (ν : Multiset I) (q : ℚ) :
    Submodule k (BraidingBimodule Q lam w ν) :=
  BraidingBimodule.degreePiece Q lam w ν (fun x => diagramDegree C lam x.2.2) q

section Degree

variable {C lam} {w : Equiv.Perm (Fin l)} {ν : Multiset I}
include hD

/-- Pairings of red labels lie in `1/D ℤ` for `D` the determinant. -/
theorem redPair_eq (a b : Fin l) : (redPair C D lam a b : ℚ) = D * redPairing C lam a b := by
  have h : C.index ≠ 0 := hD ▸ Nat.cast_ne_zero.2 (NeZero.ne D)
  have hQ : (C.index : ℚ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [redPair, redPairing, hD, Int.mul_ediv_cancel_left _ h, ← Int.cast_natCast D, hD,
    mul_div_cancel₀ _ hQ]

/-- The degree of a stack in units of `1 / D`. -/
theorem stackDegree_eq (σ : Equiv.Perm (Fin l)) (x : List (WStendhalDiagram.Piece lam ν)) :
    ((WStendhalDiagram.stackDegree (scaledDatum C D) (redPair C D lam) σ x : ℤ) : ℚ) =
      D * WStendhalDiagram.stackDegree C (redPairing C lam) σ x := by
  induction x generalizing σ with
  | nil => simp [WStendhalDiagram.stackDegree]
  | cons p x ih =>
    simp only [WStendhalDiagram.stackDegree, Int.cast_add, ih, mul_add, add_left_inj]
    rcases p with (x | x | x | x) | x
    all_goals
      simp only [WStendhalDiagram.Piece.degree, Sum.elim_inl, Sum.elim_inr, Int.cast_neg,
        redPair_eq hD, mul_neg, CartanDatum.pairing, scaledDatum, WStendhalDiagram.redBlackDegree]
    all_goals try split_ifs
    all_goals push_cast
    all_goals ring

/-- The diagrams of degree `z / D` are those of degree `z` in units of `1 / D`. -/
theorem diagramDegree_eq_div_iff {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam w s t) (z : ℤ) :
    diagramDegree C lam x = z / D ↔ x.pairDegree (scaledDatum C D) (redPair C D lam) = z := by
  induction x using Quot.ind with
  | mk x =>
    rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne D)), mul_comm, ← Int.cast_inj (α := ℚ)]
    exact (stackDegree_eq hD 1 x.1).symm ▸ Iff.rfl

/-- The piece of degree `z / D` is that of degree `z` in units of `1 / D`. -/
theorem braidingPiece_eq (z : ℤ) :
    braidingPiece C Q lam w ν (z / D) = BraidingBimodule.degreePiece Q lam w ν
      (fun x => x.2.2.pairDegree (scaledDatum C D) (redPair C D lam)) z := by
  simp only [braidingPiece, BraidingBimodule.degreePiece, diagramDegree_eq_div_iff hD]

end Degree

variable [Fact (IsParameterPolynomials C Q)]

/-- The bimodule `B_w` of `w`-Stendhal diagrams modulo the local relations and the violated
diagrams, with `T^λ` at the top and `T^{w·λ}` at the bottom, graded by `1/D ℤ` for `D` the
determinant of the Cartan matrix: the piece of degree `z / D` is spanned by the classes of the
diagrams of this degree.

See more: webster-knot-invariants-higher-rep p.63
See more: webster-knot-invariants-higher-rep p.70
Convention: one block, for the multiset ν of black labels; w·λ = λ ∘ w⁻¹; the degree z / D is written z, in the bimodule as in the two algebras. -/
noncomputable def braidingBimodule (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D (lam ∘ ⇑w⁻¹) ν) ℤ where
  carrier := BraidingBimodule Q lam w ν
  central := BraidingBimodule.central
  deg z := (braidingPiece C Q lam w ν (z / D)).toAddSubgroup
  isInternal := by
    simp only [braidingPiece_eq hD Q]
    exact BraidingBimodule.isInternal_deg
  smul_mem {n z a p} ha hp := by
    rw [braidingPiece_eq hD Q] at hp ⊢
    refine BraidingBimodule.smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using ha
  op_smul_mem {n z b p} hb hp := by
    rw [braidingPiece_eq hD Q] at hp ⊢
    refine BraidingBimodule.op_smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using hb
  algebraMap_smul_mem r _ _ hp := by
    rw [braidingPiece_eq hD Q] at hp ⊢
    exact BraidingBimodule.algebraMap_smul_mem_deg r hp

/-- A functor `Φ : 𝒱^λ ⥤ 𝒱^{s·λ}` is that of a positive crossing of the `i`-th and the next red
strand, which `s` exchanges: on each block it is the derived tensor product with the bimodule
`B_s`.

See more: webster-knot-invariants-higher-rep p.64
See more: webster-knot-invariants-higher-rep p.83 -/
def IsPositiveCrossing (i : Fin (l - 1))
    (Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)) : Prop :=
  ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν,
    IsDerivedTensor (braidingBimodule C hD Q lam (crossingPerm i) ν) K ∧
      Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ ν ⋙ K)

/-- A functor `Ψ : 𝒱^{s·λ} ⥤ 𝒱^λ` is that of a negative crossing: it is right adjoint to the functor
`Φ : 𝒱^λ ⥤ 𝒱^{s·λ}` of a positive crossing. As `Φ` is an equivalence, `Ψ` is its inverse and left
adjoint to it as well.

See more: webster-knot-invariants-higher-rep p.83 -/
def IsNegativeCrossing (i : Fin (l - 1))
    (Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam) : Prop :=
  ∃ Φ, IsPositiveCrossing C hD Q lam i Φ ∧ Φ.IsEquivalence ∧ Nonempty (Φ ⊣ Ψ)

end FurtherTheory.Webster
