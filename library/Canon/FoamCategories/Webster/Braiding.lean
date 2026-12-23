import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.KLR.BraidingBimoduleGrading
import Canon.QuantumInvariant.WeightForm

/-!
# The functors of crossings

For two neighbouring red strands the bimodule `B` of diagrams in which they cross once gives,
by derived tensor product, the functor of a positive crossing. The functor of a negative
crossing is right adjoint to it. Degrees are in units of `1 / D`, so that a crossing of red
strands with labels `λ` and `λ'`, of degree `-⟨λ, λ'⟩` in the source, has an integral degree.

## Main definitions

* `FoamCat.Webster.crossingDegree`: the degree of the diagrams in units of `1 / D`.
* `FoamCat.Webster.crossingPiece`: the piece of each degree of the bimodule of a crossing.
* `FoamCat.Webster.crossingBimodule`: the bimodule of a single red crossing, graded by integers.
* `FoamCat.Webster.IsPositiveCrossing`, `FoamCat.Webster.IsNegativeCrossing`: a functor is that
  of a crossing.
-/

universe u v

open CategoryTheory

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D]

/-- The Cartan datum with every symmetrizer multiplied by `D`: its pairing is the pairing of `C`
in units of `1 / D`. -/
def scaledDatum : CartanDatum I where
  cartan := C.cartan
  d i := D * C.d i
  cartan_diag := C.cartan_diag
  cartan_nonpos := C.cartan_nonpos
  d_pos i := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne D)) (C.d_pos i)
  symm i j := by
    push_cast
    linear_combination (D : ℤ) * C.symm i j

/-- The pairing of the scaled datum is the pairing in units of `1 / D`. -/
theorem scaledDatum_pairing : (scaledDatum C D).pairing = form C D := by
  funext i j
  simp only [CartanDatum.pairing, form, scaledDatum]
  push_cast
  ring

/-- The symmetrizers of the scaled datum. -/
theorem scaledDatum_d : (fun i => ((scaledDatum C D).d i : ℤ)) = symmetrizer C D := by
  funext i
  simp [scaledDatum, symmetrizer]

variable [Fintype I] [DecidableEq I] {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The permutation of the red strands at a crossing of the `i`-th and the next one. -/
abbrev crossingPerm {l : ℕ} (i : Fin (l - 1)) : Equiv.Perm (Fin l) :=
  Equiv.swap (KLRAlgebra.lo i) (KLRAlgebra.hi i)

/-- The pairings `D⟨λ_a, λ_b⟩` of the red labels. The determinant times the pairing is the
integer `scaledWeightForm`, so the quotient is exact whenever the pairing is a multiple of `1 / D`,
as it is for `D` the determinant. -/
def redPair {l : ℕ} (lam : Fin l → I → ℕ) (a b : Fin l) : ℤ :=
  (D * C.scaledWeightForm (fun x => (lam a x : ℤ)) (fun x => (lam b x : ℤ))) / C.index

/-- The degree, in units of `1 / D`, of a diagram with one crossing of the `i`-th and the next
red strand, that is, `D` times the degree of the source: dots, crossings of black strands and
crossings of red and black strands count `D` times their degree in Stendhal diagrams, and a
crossing of red strands with labels `λ` and `λ'` counts `-D⟨λ, λ'⟩`.

See more: webster-knot-invariants-higher-rep p.63
See more: webster-knot-invariants-higher-rep p.70
Convention: D stands for the determinant of the Cartan matrix or a multiple, so D⟨λ,λ'⟩ is an integer; other D and singular matrices are outside the source's domain and get the integer quotient as a default; every clause is the source's times D; w is a simple transposition; ⟨α_i,α_i⟩ = 2 d_i. -/
def crossingDegree {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I}
    {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam (crossingPerm i) s t) : ℤ :=
  WStendhalDiagram.pairDegree (scaledDatum C D) (redPair C D lam) x

variable [Fact (IsParameterPolynomials C Q)]

instance fact_isHomogeneous_scaledDatum :
    Fact (KLRAlgebra.IsHomogeneous (scaledDatum C D).pairing Q) :=
  ⟨(scaledDatum_pairing C D).symm ▸ (fact_isHomogeneous C Q D).out⟩

variable {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) (ν : Multiset I)

omit [Fact (IsParameterPolynomials C Q)] in
/-- The piece of degree `z` of the bimodule `B` of the crossing of the `i`-th and the next red
strand: the span of the classes of the diagrams of `crossingDegree` equal to `z`.

See more: webster-knot-invariants-higher-rep p.63
Convention: degrees by crossingDegree, in units of 1/D; the piece is that of the quotient B, spanned by the images of the diagrams of that degree; D is the determinant or a multiple, and other D, outside the source's domain, get the default of crossingDegree. -/
noncomputable abbrev crossingPiece (z : ℤ) :
    Submodule k (BraidingBimodule Q lam (crossingPerm i) ν) :=
  BraidingBimodule.degreePiece Q lam (crossingPerm i) ν
    (fun x => crossingDegree C D lam i x.2.2) z

/-- The bimodule `B` of the crossing of the `i`-th and the next red strand: diagrams in which
these two strands cross once and no other red strands cross, modulo the local relations and the
violated diagrams, with `T^λ` acting at the top and the algebra of the exchanged labels at the
bottom. Degrees are in units of `1 / D`: a red crossing of labels `λ` and `λ'` has degree
`-D⟨λ, λ'⟩`.

See more: webster-knot-invariants-higher-rep p.63
Convention: w is the transposition of two neighbouring red strands, the case of a crossing; one block, for the multiset ν of black labels; degrees by crossingDegree, the source's times D, with D the determinant of the Cartan matrix in the source; other D, outside its domain, get the default of crossingDegree. -/
noncomputable def crossingBimodule :
    RightGradedModuleCat.GradedBimodule
      (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν)
      (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
      ℤ where
  carrier := BraidingBimodule Q lam (crossingPerm i) ν
  central := BraidingBimodule.central
  deg z := (crossingPiece C D Q lam i ν z).toAddSubgroup
  isInternal := BraidingBimodule.isInternal_deg (C := scaledDatum C D) (pair := redPair C D lam)
  smul_mem {n z a p} ha hp := by
    refine BraidingBimodule.smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using ha
  op_smul_mem {n z b p} hb hp := by
    refine BraidingBimodule.op_smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using hb
  algebraMap_smul_mem r _ _ hp := BraidingBimodule.algebraMap_smul_mem_deg r hp

/-- A functor `Φ : 𝒱^λ ⥤ 𝒱^{λ'}` is that of a positive crossing of the `i`-th and the next red
strand, `λ'` having these two labels exchanged: on each block it is the derived tensor product
with the bimodule of the crossing.

See more: webster-knot-invariants-higher-rep p.64
See more: webster-knot-invariants-higher-rep p.83
Convention: D is the determinant of the Cartan matrix in the source; other D, outside its domain, get the default of crossingDegree. -/
def IsPositiveCrossing (Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)) : Prop :=
  ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν,
    IsDerivedTensor (crossingBimodule C D Q lam i ν) K ∧
      Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ ν ⋙ K)

/-- A functor is that of a negative crossing: it is right adjoint to the functor of the positive
crossing that it undoes.

See more: webster-knot-invariants-higher-rep p.83
Convention: the right adjoint, as in the source; the left one is isomorphic to it, as a positive crossing is an equivalence; D as for positive crossings. -/
def IsNegativeCrossing (Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam) : Prop :=
  ∃ Φ, IsPositiveCrossing C D Q lam i Φ ∧ Nonempty (Φ ⊣ Ψ)

end FoamCat.Webster
