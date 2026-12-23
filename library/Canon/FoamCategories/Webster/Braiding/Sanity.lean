import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.DerivedCategory.Sanity
import Canon.KLR.BraidingBimodule.Sanity
import Canon.Lemmas.FurtherTheory.Webster.CrossingFunctors
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.FoamCategories.Webster.ScalarBlocks
import Canon.Lemmas.FoamCategories.Webster.TensorIdentity
import Canon.Lemmas.FoamCategories.Webster.ZeroLabels
import Canon.Lemmas.KLR.WStendhalExamples
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.TwoFundamental
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Actions
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Blocks
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Equivalences
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.ScalarLine
import Canon.Lemmas.KhovanovStudies.WebsterCrossingBlack
import Canon.Lemmas.KhovanovStudies.WebsterNegativeCrossing.ZeroOneCrossing
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Models.FurtherTheory.Webster.OneBlack.Derived
import Canon.Models.FurtherTheory.Webster.OneBlack.Dimension
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases

/-!
# Tests for the functors of crossings

* For `sl₂` with two labels `ω` and `D = 2` the crossing has degree `-1`, it gets `-2` for the
  labels `ω` and `2ω`, and a black strand that then crosses `ω` adds `2`. For `D = 4` these values
  double. For `sl₃` and `D = 3` two labels `ω₁` give `-2` and the labels `ω₁`, `ω₂` give `-1`.
* For `B₂` and `D = 2` the crossings of the short and long labels give `-2`, `-4` and `-2`, and
  a long black strand that crosses the long label adds `4`.
* The red crossing has degree `-D⟨λ, λ'⟩`: for `D` the determinant this is `-scaledWeightForm`,
  and in general the degree times the determinant is that times `D` whenever it is divisible.
* In finite type the degree is for every `D` the rational degree of the source times `D`, rounded
  up, with nothing to round when the determinant divides `D`. The pieces are those of the rational
  degrees. For `D` the determinant the bimodule and the functors are those of
  `FurtherTheory.Webster`, where degrees are fractions.
* Without black strands the class of a diagram of two red strands has the degree of the diagram
  and no other: for two labels `ω` of `sl₂` it lies in the piece of degree `-1`, not `0`.
* A positive crossing sends the ground field to cohomology in homological degree `0` and in the
  degree of the crossing, which is `-1` for two labels `ω` of `sl₂`.
* For two red strands labelled `0` the functors of both crossings are the identity of `𝒱^λ`: a
  positive and a negative crossing exist and undo each other.
* Functors of crossings of one kind are isomorphic, a negative one is a right adjoint, and a
  constant functor at the ground field is of neither kind.
* In the bimodule of a crossing a diagram with a black strand leftmost at some height vanishes,
  the moves through the crossing hold, and a crossing with a black strand on its right is not
  zero when one of the two labels is positive at its letter.
* With one letter and the labels `0`, `1` a positive crossing exists, and on the block with one
  black strand it is not zero. For two labels `ω` of `sl₂` a positive crossing exists, and on the
  block without black strands it has the degree `-1`.
* With one letter and the labels `0`, `1` a negative crossing exists and is inverse to the positive
  one, as well as left adjoint to it. For any two labels the positive crossing is an equivalence
  on the block without black strands, and there every negative crossing takes its values back.
* With one black strand the diagrams with fewer dots than the labels allow are a basis of the
  bimodule. A positive crossing sends a projective module to the span of its diagrams, and to a
  projective module with shifted degrees if the black strand is not between the two crossing red
  ones. It satisfies the braid relation.
-/

namespace FoamCat.WebsterBraidingSanity

universe u v

open CategoryTheory Limits MulOpposite KLR KLR.CupCap QuantumGroup Webster KLR.WStendhalDiagram
  KLR.WStendhalExamples WebsterDerivedSanity

/-! ### Degrees -/

/-- The diagrams of one crossing, bare and above a crossing with a black strand. -/
theorem crossing_diagrams {I : Type u} (lam : Fin 2 → I → ℕ) (i : I) :
    (IsStack [redCross (0 : Fin 1) (bare lam)]
        (((bare lam).relabel (lam ∘ ⇑(crossingPerm (l := 2) 0)⁻¹)).relabel lam) (bare lam) ∧
      IsReducedFor (crossingPerm (l := 2) 0) [redCross (0 : Fin 1) (bare lam)]) ∧
    (IsStack [redCross (0 : Fin 1) (last lam i),
          Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]
        (((middle lam i).relabel (lam ∘ ⇑(crossingPerm (l := 2) 0)⁻¹)).relabel lam)
        (last lam i) ∧
      IsReducedFor (crossingPerm (l := 2) 0) [redCross (0 : Fin 1) (last lam i),
        Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]) :=
  ⟨⟨⟨rfl, rfl, rfl⟩, ⟨(Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩⟩,
    ⟨rfl, rfl, ⟨rfl, rfl, fun m' hm' => by
      fin_cases m'
      · rfl
      · exact absurd rfl hm'⟩, rfl, rfl⟩,
    (Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩

/-- The crossing of two red strands. -/
def crossing {I : Type u} (lam : Fin 2 → I → ℕ) (i : I) :
    WStendhalDiagram lam (crossingPerm (l := 2) 0)
      ((bare lam).relabel (lam ∘ ⇑(crossingPerm (l := 2) 0)⁻¹)) (bare lam) :=
  WStendhalDiagram.mk [redCross (0 : Fin 1) (bare lam)]
    (crossing_diagrams lam i).1.1 (crossing_diagrams lam i).1.2

/-- The crossing above the crossing of a black strand with the first red label. -/
def crossingBelow {I : Type u} (lam : Fin 2 → I → ℕ) (i : I) :
    WStendhalDiagram lam (crossingPerm (l := 2) 0)
      ((middle lam i).relabel (lam ∘ ⇑(crossingPerm (l := 2) 0)⁻¹)) (last lam i) :=
  WStendhalDiagram.mk [redCross (0 : Fin 1) (last lam i),
      Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]
    (crossing_diagrams lam i).2.1 (crossing_diagrams lam i).2.2

/-- Example. For `sl₂` and `D = 2`: the crossing of `ω` and `ω` has degree `-1`, that of `ω` and
`2ω` has `-2`, and a black strand crossing `ω` adds `2`. -/
theorem crossingDegree_values :
    crossingDegree (CartanDatum.typeA 1) 2 ![fun _ => 1, fun _ => 1] (0 : Fin (2 - 1))
        (crossing _ 0) = -1 ∧
      crossingDegree (CartanDatum.typeA 1) 2 ![fun _ => 1, fun _ => 2] (0 : Fin (2 - 1))
        (crossing _ 0) = -2 ∧
      crossingDegree (CartanDatum.typeA 1) 2 ![fun _ => 1, fun _ => 1] (0 : Fin (2 - 1))
        (crossingBelow _ 0) = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- Example. For `sl₂` and `D = 4` every degree doubles: the red crossings as much as the crossing
of the black strand. -/
theorem crossingDegree_values_four :
    crossingDegree (CartanDatum.typeA 1) 4 ![fun _ => 1, fun _ => 1] (0 : Fin (2 - 1))
        (crossing _ 0) = -2 ∧
      crossingDegree (CartanDatum.typeA 1) 4 ![fun _ => 1, fun _ => 2] (0 : Fin (2 - 1))
        (crossing _ 0) = -4 ∧
      crossingDegree (CartanDatum.typeA 1) 4 ![fun _ => 1, fun _ => 1] (0 : Fin (2 - 1))
        (crossingBelow _ 0) = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- Example. For `sl₃` the determinant is `3`, two labels `ω₁` give a crossing of degree `-2`
and the labels `ω₁`, `ω₂` one of degree `-1`, in thirds. -/
theorem crossingDegree_values_sl3 :
    (CartanDatum.typeA 2).index = 3 ∧
      crossingDegree (CartanDatum.typeA 2) 3 ![![1, 0], ![1, 0]] (0 : Fin (2 - 1))
        (crossing _ 0) = -2 ∧
      crossingDegree (CartanDatum.typeA 2) 3 ![![1, 0], ![0, 1]] (0 : Fin (2 - 1))
        (crossing _ 0) = -1 :=
  ⟨by decide, by decide, by decide⟩

/-- Example. For `B₂` with symmetrizers `1` and `2` the determinant is `2`. The labels at the short
and the long root have squares `1` and `2` and pairing `1`, so in halves their crossings count
`-2`, `-4` and `-2`; a black strand of the long root that crosses the long label adds `4`. -/
theorem crossingDegree_values_B2 :
    CartanDatum.typeB2.index = 2 ∧
      crossingDegree CartanDatum.typeB2 2 ![![1, 0], ![1, 0]] (0 : Fin (2 - 1))
        (crossing _ 0) = -2 ∧
      crossingDegree CartanDatum.typeB2 2 ![![0, 1], ![0, 1]] (0 : Fin (2 - 1))
        (crossing _ 1) = -4 ∧
      crossingDegree CartanDatum.typeB2 2 ![![1, 0], ![0, 1]] (0 : Fin (2 - 1))
        (crossing _ 0) = -2 ∧
      crossingDegree CartanDatum.typeB2 2 ![![0, 1], ![1, 0]] (0 : Fin (2 - 1))
        (crossingBelow _ 1) = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Property. A crossing of red strands has degree `-D⟨λ, λ'⟩`, where the determinant times the
pairing is `scaledWeightForm`: it is `-scaledWeightForm` for `D` the determinant, and the degree
times the determinant is `-D` times that whenever the quotient is whole. -/
theorem crossingDegree_crossing {I : Type u} (C : CartanDatum I) [Fintype I] [DecidableEq I]
    (D : ℕ) [NeZero D] (lam : Fin 2 → I → ℕ) (i : I) :
    let S := C.scaledWeightForm (fun x => (lam 0 x : ℤ)) (fun x => (lam 1 x : ℤ))
    let d := crossingDegree C D lam (0 : Fin (2 - 1)) (crossing lam i)
    ((D : ℤ) = C.index → d = -S) ∧ (C.index ∣ D * S → C.index * d = -(D * S)) := by
  intro S d
  have hd : d = -(redPair C D lam 0 1) := add_zero _
  refine ⟨fun hD => ?_, fun h => ?_⟩
  · have h0 : C.index ≠ 0 := hD ▸ Int.natCast_ne_zero.2 (NeZero.ne D)
    rw [hd, redPair, hD, Int.mul_ediv_cancel_left _ h0]
  · rw [hd, redPair, mul_neg]
    exact congrArg Neg.neg (Int.mul_ediv_cancel' h)

/-- Property. In finite type the degree is for every `D` the rational degree of the source times
`D`, rounded up. Nothing is rounded when the determinant divides `D`. -/
theorem crossingDegree_eq_ceil {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (D : ℕ) [NeZero D] {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1))
    {ν : Multiset I} {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam (crossingPerm i) s t) :
    crossingDegree C D lam i x = ⌈(D * FurtherTheory.Webster.diagramDegree C lam x : ℚ)⌉ ∧
      (C.index ∣ D → (crossingDegree C D lam i x : ℚ) =
        D * FurtherTheory.Webster.diagramDegree C lam x) := by
  have h := FurtherTheory.Webster.crossingDegree_eq_mul_diagramDegree (D := D) (C.index_pos hC) x
  refine ⟨(Int.ceil_eq_iff.2 ⟨?_, ?_⟩).symm, fun hD => ?_⟩
  · rw [h, sub_lt_iff_lt_add]
    exact add_lt_add_of_le_of_lt le_rfl (Int.fract_lt_one _)
  · rw [h]
    exact le_add_of_nonneg_right (Int.fract_nonneg _)
  · rw [h, FurtherTheory.Webster.fract_mul_redPairing (C.index_pos hC) hD, add_zero]

/-! ### The bimodule -/

section Bimodule

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 2 → I → ℕ) (w : Equiv.Perm (Fin 2))

/-- Property. Without black strands the local relations between diagrams of two red strands are empty. -/
theorem localRelationSpan_eq_bot : localRelationSpan Q lam w (0 : Multiset I) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · let μ := lam ∘ ⇑(redPerm u)
    have hw : (rawWord : FreeAlgebra k (StendhalAlgebra.Gen μ (0 : Multiset I)) →ₐ[k]
        Module.End k (Raw lam (0 : Multiset I) →₀ k)) =
        (Algebra.ofId k _).comp
          ((StendhalAlgebra.toBase Q μ).comp (StendhalAlgebra.mk Q μ)) := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      rcases g with s | ⟨a, _⟩ | ⟨⟨a, _⟩, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · have h1 : StendhalAlgebra.toBase Q μ (StendhalAlgebra.idem Q μ s) = 1 := by
          rw [StendhalAlgebra.idem_eq_one_zero, map_one]
        show rawWord (FreeAlgebra.ι k _) =
          algebraMap k _ (StendhalAlgebra.toBase Q μ (StendhalAlgebra.idem Q μ s))
        rw [h1, map_one]
        refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
        have : Subsingleton (StendhalTriple lam (0 : Multiset I)) :=
          StendhalTriple.subsingleton_zero
        simp only [rawWord, FreeAlgebra.lift_ι_apply, rawGen, LinearMap.comp_apply,
          Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
          Module.End.one_apply]
        rw [if_pos (Subsingleton.elim _ _)]
        exact congrArg (fun z => Finsupp.single z (1 : k))
          (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
      · exact (KLRAlgebra.not_fin_zero a).elim
      · exact (KLRAlgebra.not_fin_zero_pred a).elim
      · exact (StendhalTriple.not_step_zero h).elim
      · exact (StendhalTriple.not_step_zero h).elim
    have e : (rawWord p : Module.End k (Raw lam (0 : Multiset I) →₀ k)) = rawWord q := by
      rw [hw]
      exact congrArg (fun a => algebraMap k _ (StendhalAlgebra.toBase Q μ a))
        (RingQuot.mkAlgHom_rel k h)
    rw [LinearMap.sub_apply, e]
    exact (congrArg _ (congrArg _ (sub_self _))).trans (by rw [map_zero, map_zero])
  · rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨m, m', _, hm, _⟩
    iterate 3 exact (StendhalTriple.not_step_zero h).elim
    have h1 := m.isLt
    have h2 := m'.isLt
    have h3 := congrArg Fin.val hm
    simp only [KLRAlgebra.lo, KLRAlgebra.hi] at h3
    omega

/-- Property. Without black strands the diagrams of two red strands are independent in `B_w`. -/
theorem mk_of_ne_zero (x : WStendhalModule.Index lam w (0 : Multiset I)) :
    BraidingBimodule.mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) ≠ 0 := by
  intro h
  obtain ⟨v, hv, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have hv0 : v = 0 := by
    refine (Submodule.mem_bot k).1 ((Submodule.span_eq_bot.2 ?_).le hv)
    rintro _ ⟨s, t, D, hD, rfl⟩
    rcases hD with hD | ⟨p, _, hp⟩
    · exact absurd hD (StendhalTriple.not_isViolated_zero s)
    · exact absurd hp (StendhalTriple.not_isViolated_zero _)
  subst hv0
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 (e.symm.trans (map_zero _))
  rw [localRelationSpan_eq_bot, Submodule.mem_bot] at h2
  exact Finsupp.single_ne_zero.2 one_ne_zero h2

end Bimodule

/-- Property. Without black strands a diagram of two red strands has the degree of the diagram in
the bimodule, and no other. -/
theorem mem_deg_iff {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I]
    [DecidableEq I] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] (lam : Fin 2 → I → ℕ) (z : ℤ)
    (x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I)) :
    BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
        (LocalWQuotient.mk (WStendhalModule.of x)) ∈
      (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).deg z ↔
      z = crossingDegree C D lam (0 : Fin (2 - 1)) x.2.2 := by
  refine ⟨fun h => ?_, fun h => (Submodule.subset_span ⟨x, h.symm, rfl⟩ :
    _ ∈ BraidingBimodule.degreePiece Q lam _ 0 (fun x => crossingDegree C D lam _ x.2.2) z)⟩
  exact Finsupp.single_left_injective (mk_of_ne_zero Q lam _ x)
    ((BraidingBimodule.components_of_mem (C := scaledDatum C D) (pair := redPair C D lam) h).symm.trans
      (BraidingBimodule.components_mk x))

/-- Property. Without black strands the class of a diagram lies in the piece of its degree and in
no other. -/
theorem mem_crossingPiece_iff {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I]
    [DecidableEq I] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] (lam : Fin 2 → I → ℕ) (z : ℤ)
    (x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I)) :
    BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
        (LocalWQuotient.mk (WStendhalModule.of x)) ∈
      crossingPiece C D Q lam (0 : Fin (2 - 1)) 0 z ↔
      z = crossingDegree C D lam (0 : Fin (2 - 1)) x.2.2 :=
  mem_deg_iff C D Q lam z x

/-- Example. For `sl₂`, `D = 2` and two labels `ω` the class of the crossing lies in the piece of
degree `-1`, and the piece of degree `0` does not contain it. -/
theorem crossingPiece_omega {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] :
    let lam : Fin 2 → Fin 1 → ℕ := ![fun _ => 1, fun _ => 1]
    ∃ x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset (Fin 1)),
      BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
          (LocalWQuotient.mk (WStendhalModule.of x)) ∈
        crossingPiece (CartanDatum.typeA 1) 2 Q lam (0 : Fin (2 - 1)) 0 (-1) ∧
      BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
          (LocalWQuotient.mk (WStendhalModule.of x)) ∉
        crossingPiece (CartanDatum.typeA 1) 2 Q lam (0 : Fin (2 - 1)) 0 0 := by
  intro lam
  refine ⟨⟨_, _, crossing lam 0⟩, ?_, ?_⟩
  · exact (mem_crossingPiece_iff _ 2 Q lam _ _).2 crossingDegree_values.1.symm
  · rw [mem_crossingPiece_iff]
    exact fun h => absurd (h.trans crossingDegree_values.1) (by decide)

/-- Property. In finite type the pieces are for every `D` those of the rational degrees of the
source, only numbered by integers: with one `ε` from `0` to `1` for all of them the piece `j` is that
of the degree `(j - ε) / D`, and `ε = 0` when the determinant divides `D`. -/
theorem exists_crossingPiece_eq {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (D : ℕ) [NeZero D] {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) :
    ∃ ε : ℚ, 0 ≤ ε ∧ ε < 1 ∧ (C.index ∣ D → ε = 0) ∧
      ∀ (ν : Multiset I) (j : ℤ), crossingPiece C D Q lam i ν j =
        FurtherTheory.Webster.braidingPiece C Q lam (crossingPerm i) ν ((j - ε) / D) :=
  ⟨_, Int.fract_nonneg _, Int.fract_lt_one _,
    fun hD => FurtherTheory.Webster.fract_mul_redPairing (C.index_pos hC) hD (KLRAlgebra.lo i)
      (KLRAlgebra.hi i),
    fun _ j => FurtherTheory.Webster.crossingPiece_eq_braidingPiece (C.index_pos hC) Q j⟩

open Classical in
/-- Property. In every block the class of a list of pieces lies in the piece of its degree, the
algebra of the labels in order acts at the top from the left and that of the exchanged labels at
the bottom from the right. -/
theorem crossingBimodule_stackClass {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I]
    [DecidableEq I] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1))
    {ν : Multiset I} (a b : StendhalTriple lam ν) (E : List (WStendhalDiagram.Piece lam ν)) :
    let x : (crossingBimodule C D Q lam i ν).carrier := stackClass (crossingPerm i) Q (a, E, b)
    x ∈ (crossingBimodule C D Q lam i ν).deg
        (WStendhalDiagram.stackDegree (scaledDatum C D) (redPair C D lam) 1 E) ∧
      (∀ s, TensorProductAlgebra.idem Q lam s • x = if b = s then x else 0) ∧
      ∀ s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν,
        op (TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) s) • x =
          if a = s.relabel lam then x else 0 :=
  ⟨KhovanovStudies.WebsterCrossingAdjoint.stackClass_mem_crossingPiece Q a b E,
    fun s => KhovanovStudies.WebsterCrossingAdjoint.idem_smul_stackClass Q s a b E,
    fun s => KhovanovStudies.WebsterCrossingAdjoint.op_idem_smul_stackClass Q s a b E⟩

/-! ### The functors -/

section Functors

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1))

/-- The functors of a positive crossing are isomorphic. -/
theorem nonempty_iso_of_isPositiveCrossing
    {Φ Φ' : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q lam i Φ) (h' : IsPositiveCrossing C D Q lam i Φ') :
    Nonempty (Φ ≅ Φ') := by
  have e : ∀ ν, Nonempty (Φ ⋙ Pi.eval _ ν ≅ Φ' ⋙ Pi.eval _ ν) := fun ν => by
    obtain ⟨K, ⟨_, α, hα⟩, ⟨eK⟩⟩ := h ν
    obtain ⟨K', ⟨_, α', hα'⟩, ⟨eK'⟩⟩ := h' ν
    exact ⟨eK ≪≫ Functor.isoWhiskerLeft _ (Functor.leftDerivedUnique (LF := K) (LF' := K')
      (α := α) (α'₂ := α') (W := scaledQuasiIso C Q D lam ν)) ≪≫ eK'.symm⟩
  exact ⟨NatIso.ofComponents (fun X => Pi.isoMk fun ν => (e ν).some.app X) fun f =>
    funext fun ν => (e ν).some.hom.naturality f⟩

/-- The functors of a negative crossing are isomorphic. -/
theorem nonempty_iso_of_isNegativeCrossing
    {Ψ Ψ' : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) (h' : IsNegativeCrossing C D Q lam i Ψ') :
    Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨Φ, hΦ, ⟨a⟩⟩ := h
  obtain ⟨Φ', hΦ', ⟨a'⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_iso_of_isPositiveCrossing C D Q lam i hΦ hΦ'
  exact ⟨a.rightAdjointUniq (a'.ofNatIsoLeft e.symm)⟩

/-- A negative crossing is a right adjoint. -/
theorem isRightAdjoint_of_isNegativeCrossing
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) : Ψ.IsRightAdjoint :=
  let ⟨_, _, ⟨a⟩⟩ := h
  ⟨_, ⟨a⟩⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The complex without nonzero terms. -/
noncomputable def zeroCplx (ls : Fin l → I → ℕ) (ν : Multiset I) : Cplx C Q D ls ν :=
  single C Q D (GradedModuleCatB.fdZero k _) 0

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The identity of the complex without nonzero terms is its zero map. -/
theorem id_zeroCplx (ls : Fin l → I → ℕ) (ν : Multiset I) :
    𝟙 (zeroCplx C D Q ls ν) = 0 := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j =>
    ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun x => ?_)))
  have : Subsingleton ((zeroCplx C D Q ls ν).obj.X j).obj.carrier := by
    show Subsingleton (if j = 0 then GradedModuleCatB.fdZero k _
      else GradedModuleCatB.fdZero k _).obj.carrier
    rw [ite_self]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  exact Subsingleton.elim (α := ((zeroCplx C D Q ls ν).obj.X j).obj.carrier) _ _

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Every object of a block has exactly one map to the zero complex and one from it. -/
theorem unique_zero {ls : Fin l → I → ℕ} {ν : Multiset I} (X : ScaledDerivedCategory C Q D ls ν) :
    (∀ f g : X ⟶ (scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C D Q ls ν), f = g) ∧
      ∀ f g : (scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C D Q ls ν) ⟶ X, f = g := by
  let W := scaledQuasiIso C Q D ls ν
  let Z := zeroCplx C D Q ls ν
  let τ₀ : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ (Functor.const _).obj (W.Q.obj Z) :=
    { app := fun L => W.Q.map (0 : L ⟶ Z)
      naturality := fun L L' f => by
        show W.Q.map f ≫ W.Q.map 0 = W.Q.map 0 ≫ 𝟙 _
        rw [← W.Q.map_comp, comp_zero, Category.comp_id] }
  let σ₀ : W.Q ⋙ (Functor.const _).obj (W.Q.obj Z) ⟶ W.Q ⋙ 𝟭 _ :=
    { app := fun L => W.Q.map (0 : Z ⟶ L)
      naturality := fun L L' f => by
        show 𝟙 _ ≫ W.Q.map 0 = W.Q.map 0 ≫ W.Q.map f
        rw [← W.Q.map_comp, zero_comp, Category.id_comp] }
  let τ := Localization.Construction.natTransExtension τ₀
  let σ := Localization.Construction.natTransExtension σ₀
  have h1 : W.Q.map (0 : Z ⟶ Z) = 𝟙 _ := by
    rw [← id_zeroCplx C D Q, W.Q.map_id]
  have hτ : τ.app (W.Q.obj Z) = 𝟙 _ := h1
  have hσ : σ.app (W.Q.obj Z) = 𝟙 _ := h1
  exact ⟨fun f g => (((Category.comp_id f).symm.trans (congrArg (f ≫ ·) hτ.symm)).trans
      ((τ.naturality f).trans (τ.naturality g).symm)).trans
        ((congrArg (g ≫ ·) hτ).trans (Category.comp_id g)),
    fun f g => (((Category.id_comp f).symm.trans (congrArg (· ≫ f) hσ.symm)).trans
      ((σ.naturality f).symm.trans (σ.naturality g))).trans
        ((congrArg (· ≫ g) hσ).trans (Category.id_comp g))⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An endomorphism conjugate to the identity is the identity. -/
theorem eq_id_of_conj {ls : Fin l → I → ℕ} {ν : Multiset I}
    {A B : ScaledDerivedCategory C Q D ls ν} (E : A ≅ B) (g : B ⟶ B)
    (h : 𝟙 A = E.hom ≫ g ≫ E.inv) : g = 𝟙 B := by
  have h' := congrArg (fun t => E.inv ≫ t ≫ E.hom) h
  simpa using h'.symm

/-- The family with the ground field in the block without black strands. -/
noncomputable def unitObj (ls : Fin l → I → ℕ) : Cat C Q D ls := fun ν =>
  (scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν)

omit [Fintype I] [NeZero D] in
/-- The ground field is not the zero object. -/
theorem not_iso_zero (ls : Fin l → I → ℕ) :
    IsEmpty (unitObj C D Q ls (0 : Multiset I) ≅
      (scaledQuasiIso C Q D ls 0).Q.obj (zeroCplx C D Q ls 0)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) := by
    by_contra hne
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I))
      ((TensorProductAlgebra.sum_idem Q ls).symm.trans
        (Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne))
  have h := ((cohomology C Q D ls s 0 0).mapIso e).isZero_iff
  simp only [unitObj, zeroCplx, unitFamily, dite_true] at h
  rw [isZero_cohomology_unit_iff, isZero_cohomology_single_iff] at h
  refine absurd (h.2 ?_) (by simp)
  rintro ⟨-, x, -, -, hx⟩
  exact hx (PUnit.ext x 0)

/-- Non-example. A constant functor at the ground field is not that of a negative crossing. -/
theorem not_isNegativeCrossing_const :
    ∃ X, ¬ IsNegativeCrossing C D Q lam i ((Functor.const _).obj X) := by
  refine ⟨unitObj C D Q lam, fun h => ?_⟩
  obtain ⟨L, ⟨a⟩⟩ := (isRightAdjoint_of_isNegativeCrossing C D Q lam i h).exists_leftAdjoint
  -- the value of a constant right adjoint is terminal
  have huniq : ∀ (A : Cat C Q D lam) (f g : A ⟶ unitObj C D Q lam), f = g := fun A f g => by
    obtain ⟨f', rfl⟩ := (a.homEquiv A (L.obj A)).surjective f
    obtain ⟨g', rfl⟩ := (a.homEquiv A (L.obj A)).surjective g
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    rfl
  let Z : Cat C Q D lam := fun ν => (scaledQuasiIso C Q D lam ν).Q.obj (zeroCplx C D Q lam ν)
  obtain ⟨f⟩ : Nonempty (unitObj C D Q lam ⟶ Z) :=
    ⟨fun ν => (scaledQuasiIso C Q D lam ν).Q.map 0⟩
  obtain ⟨g⟩ : Nonempty (Z ⟶ unitObj C D Q lam) :=
    ⟨fun ν => (scaledQuasiIso C Q D lam ν).Q.map 0⟩
  exact (not_iso_zero C D Q lam).false
    ⟨f 0, g 0, congrFun (huniq _ (f ≫ g) (𝟙 _)) 0, (unique_zero C D Q _).1 _ _⟩

/-- Non-example. A constant functor at the ground field is not that of a positive crossing. -/
theorem not_isPositiveCrossing_const :
    ∃ X, ¬ IsPositiveCrossing C D Q lam i ((Functor.const _).obj X) := by
  classical
  let μ := lam ∘ ⇑(crossingPerm i)⁻¹
  refine ⟨unitObj C D Q μ, fun h => ?_⟩
  obtain ⟨K, ⟨_, α, hα⟩, ⟨e⟩⟩ := h 0
  let W := scaledQuasiIso C Q D lam (0 : Multiset I)
  let Z' := (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.obj (zeroCplx C D Q μ 0)
  let X₀ := unitObj C D Q μ (0 : Multiset I)
  -- the block functor is constant as well
  let S : ScaledDerivedCategory C Q D lam 0 ⥤ Cat C Q D lam := Functor.pi' fun ν =>
    if h : ν = 0 then h ▸ 𝟭 _ else (Functor.const _).obj
      ((scaledQuasiIso C Q D lam ν).Q.obj (zeroCplx C D Q lam ν))
  have hS : S ⋙ Pi.eval _ (0 : Multiset I) = 𝟭 _ := by
    show Functor.pi' _ ⋙ Pi.eval _ _ = _
    rw [Functor.pi'_eval]
    simp
  let eK : K ≅ (Functor.const _).obj X₀ :=
    (Functor.leftUnitor K).symm ≪≫ Functor.isoWhiskerRight (eqToIso hS.symm) K ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S e.symm ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [X₀]; rfl)
  -- every map from the constant value to the tensor product of a complex factors through zero
  let u : X₀ ⟶ Z' := (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.map 0
  let v : Z' ⟶ X₀ := (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.map 0
  let γ : K ⟶ K :=
    { app := fun A => eK.hom.app A ≫ (u ≫ v) ≫ eK.inv.app A
      naturality := fun A B f => by
        have h1 := eK.hom.naturality f
        have h2 := eK.inv.naturality f
        simp only [Functor.const_obj_map] at h1 h2
        rw [reassoc_of% h1]
        simp only [Category.assoc]
        rw [← h2]
        exact congrArg (eK.hom.app A ≫ ·) ((Category.id_comp _).trans
          (congrArg (fun t => u ≫ v ≫ t) (Category.id_comp _).symm)) }
  have hzero : ∀ (B : ScaledDerivedCategory C Q D μ 0) (p : Z' ⟶ B) (A : W.Localization)
      (f : K.obj A ⟶ Z'), f ≫ p = γ.app A ≫ f ≫ p := fun B p A f => by
    rw [← Category.assoc, (unique_zero C D Q _).1 (γ.app A ≫ f) f]
  have key : 𝟙 K = γ := by
    refine Functor.leftDerived_ext (LF := K) (α := α) (W := W) _ _ _ ?_
    ext L
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerLeft_app]
    refine (Category.id_comp _).trans ?_
    have hn := α.naturality (0 : L ⟶ L)
    have hK : K.map (W.Q.map (0 : L ⟶ L)) = 𝟙 _ := by
      have := eK.hom.naturality (W.Q.map (0 : L ⟶ L))
      exact (cancel_mono (eK.hom.app _)).1
        ((this.trans (Category.comp_id _)).trans (Category.id_comp _).symm)
    rw [Functor.comp_map] at hn
    replace hn := (Category.id_comp _).symm.trans ((congrArg (· ≫ α.app L) hK).symm.trans hn)
    have hfac : ∀ {M N : Cplx C Q D μ 0} (g : M ⟶ N), g = 0 → ∀ {A : W.Localization}
        (f : K.obj A ⟶ (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.obj M),
        f ≫ (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.map g =
          γ.app A ≫ f ≫ (scaledQuasiIso C Q D μ (0 : Multiset I)).Q.map g := by
      rintro M N g rfl A f
      rw [← zero_comp (X := M) (f := (0 : zeroCplx C D Q μ 0 ⟶ N)), Functor.map_comp,
        ← Category.assoc]
      exact hzero _ _ _ _
    refine hn.trans ((hfac _ ?_ _).trans (congrArg (γ.app _ ≫ ·) hn.symm))
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
    exact (tensorWith (crossingBimodule C D Q lam i 0)).map_zero (L.obj.X j) (L.obj.X j)
  refine (not_iso_zero C D Q μ).false ⟨u, v, ?_, (unique_zero C D Q _).1 _ _⟩
  let E : K.obj (W.Q.obj (zeroCplx C D Q lam 0)) ≅ X₀ := eK.app _
  have hA : 𝟙 _ = E.hom ≫ (u ≫ v) ≫ E.inv :=
    congrArg (fun t : K ⟶ K => t.app (W.Q.obj (zeroCplx C D Q lam 0))) key
  exact eq_id_of_conj C D Q E (u ≫ v) hA

end Functors

/-! ### Crossings of strands labelled zero -/

section Existence

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] in
/-- The pieces of a stack without black strands are crossings of the red strands. -/
theorem eq_redCross {lam : Fin 2 → I → ℕ} {p : Piece lam (0 : Multiset I)} (hp : p.IsValid) :
    p = redCross (0 : Fin 1) (bare lam) := by
  rcases p with (⟨a, _⟩ | ⟨a, _⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
  · exact (KLRAlgebra.not_fin_zero a).elim
  · exact (KLRAlgebra.not_fin_zero_pred a).elim
  · exact (StendhalTriple.not_step_zero hp).elim
  · exact (StendhalTriple.not_step_zero hp).elim
  · have := StendhalTriple.subsingleton_zero (lam := lam)
    exact congrArg Sum.inr (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim _ _))

omit [Fintype I] [DecidableEq I] in
/-- A stack without black strands is a power of the crossing. -/
theorem eq_replicate {lam : Fin 2 → I → ℕ} :
    ∀ {E : List (Piece lam (0 : Multiset I))} {s t}, IsStack E s t →
      E = List.replicate (E.map Piece.redCount).sum (redCross (0 : Fin 1) (bare lam))
  | [], _, _, _ => rfl
  | p :: E, _, _, h => by
    have h1 := eq_redCross h.1
    have h2 := eq_replicate h.2.2
    subst h1
    rw [List.map_cons, List.sum_cons]
    show _ = List.replicate (1 + _) _
    rw [Nat.add_comm, List.replicate_succ, ← h2]

omit [Fintype I] [DecidableEq I] in
/-- Without black strands there is one diagram of the crossing. -/
theorem subsingleton_index (lam : Fin 2 → I → ℕ) :
    Subsingleton (WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I)) := by
  have h1 := StendhalTriple.subsingleton_zero (lam := lam)
  have h2 := StendhalTriple.subsingleton_zero (lam := lam ∘ ⇑(crossingPerm (l := 2) 0)⁻¹)
  refine ⟨fun x y => ?_⟩
  obtain ⟨s, t, d⟩ := x
  obtain ⟨s', t', d'⟩ := y
  obtain rfl := Subsingleton.elim s s'
  obtain rfl := Subsingleton.elim t t'
  induction d using Quot.ind with
  | mk E =>
    induction d' using Quot.ind with
    | mk E' =>
      have : E = E' := Subtype.ext ((eq_replicate E.2.1).trans ((congrArg (List.replicate · _)
        (E.2.2.2.trans E'.2.2.2.symm)).trans (eq_replicate E'.2.1).symm))
      rw [this]

omit [Fintype I] [DecidableEq I] in
/-- The crossing of two red strands without black strands. -/
def crossingIndex (lam : Fin 2 → I → ℕ) :
    WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I) :=
  ⟨(bare lam).relabel _, bare lam, WStendhalDiagram.mk [redCross (0 : Fin 1) (bare lam)]
    ⟨rfl, rfl, rfl⟩ ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- A scalar of the algebra acts as the scalar. -/
theorem algebraMap_smul_eq (lam : Fin 2 → I → ℕ) (r : k)
    (m : BraidingBimodule Q lam (crossingPerm (l := 2) 0) (0 : Multiset I)) :
    algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) r • m = r • m := by
  rw [Algebra.algebraMap_eq_smul_one, BraidingBimodule.smul_top_smul]
  exact congrArg (r • ·) (one_smul _ m)

/-- The class of the diagram of the crossing. -/
noncomputable def crossingClass (lam : Fin 2 → I → ℕ) :
    (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).carrier :=
  BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
    (LocalWQuotient.mk (WStendhalModule.of (crossingIndex lam)))

/-- Without black strands the bimodule of the crossing of two red strands is the line of that
class. -/
theorem exists_line (lam : Fin 2 → I → ℕ) :
    ∃ e : k ≃ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
        (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).carrier,
      ∀ r : k, e r = (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) r •
        crossingClass C D Q lam : (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).carrier) := by
  have := subsingleton_index lam
  let f : k →ₗ[k] BraidingBimodule Q lam (crossingPerm (l := 2) 0) (0 : Multiset I) :=
    LinearMap.toSpanSingleton k _ (BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
      (LocalWQuotient.mk (WStendhalModule.of (crossingIndex lam))))
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨(show WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I) →₀ k from v)
      (crossingIndex lam), ?_⟩
    have hv : v = (show WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I) →₀ k from v)
        (crossingIndex lam) • WStendhalModule.of (crossingIndex lam) := by
      refine Finsupp.ext fun x => ?_
      rw [Subsingleton.elim x (crossingIndex lam)]
      exact ((congrArg
        (fun t : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I) →₀ k =>
          t (crossingIndex lam))
        (Finsupp.smul_single_one (crossingIndex lam) _)).trans Finsupp.single_eq_same).symm
    exact ((map_smul _ _ _).symm.trans (congrArg _ ((map_smul _ _ _).symm.trans
      (congrArg _ hv.symm))))
  have hinj : Function.Injective f := fun r r' h => by
    have h0 : (r - r') • BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
        (LocalWQuotient.mk (WStendhalModule.of (crossingIndex lam))) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 h
    by_contra hr
    have hne := sub_ne_zero.2 hr
    refine mk_of_ne_zero Q lam _ (crossingIndex lam) ?_
    have := congrArg ((r - r')⁻¹ • ·) h0
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  exact ⟨LinearEquiv.ofBijective
    ({ toFun := fun r => f r
       map_add' := fun r r' => map_add f r r'
       map_smul' := fun r r' => (map_smul f r r').trans (algebraMap_smul_eq Q lam r _).symm } :
      k →ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
        (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).carrier) ⟨hinj, hf⟩,
    fun r => (LinearMap.toSpanSingleton_apply k _ _ r).trans
      (algebraMap_smul_eq Q lam r (crossingClass C D Q lam)).symm⟩

/-- The bimodule of the crossing of two red strands has finite dimension without black strands. -/
theorem finite_crossingBimodule (lam : Fin 2 → I → ℕ) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
      (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0).carrier) :=
  let ⟨e, _⟩ := exists_line C D Q lam
  Module.Finite.equiv e

/-- Two red strands labelled `0`: exchanging them changes nothing. -/
abbrev zeroLabels : Fin 2 → I → ℕ := fun _ _ => 0

omit [NeZero D] in
/-- Property. For labels `0` the crossing has degree `0`. -/
theorem redPair_zeroLabels (a b : Fin 2) : redPair C D (zeroLabels (I := I)) a b = 0 := by
  simp [redPair, CartanDatum.scaledWeightForm]
  
/-- Example. For two red strands labelled `0` the identity of `𝒱^λ` is the functor of a positive
crossing. -/
theorem isPositiveCrossing_id :
    IsPositiveCrossing C D Q (zeroLabels (I := I)) (0 : Fin (2 - 1)) (𝟭 _) := by
  intro ν
  refine ⟨𝟭 _, ?_, ⟨Iso.refl _⟩⟩
  let P : RightGradedModuleCat.GradedBimodule (grading C Q D (zeroLabels (I := I)) ν)
      (grading C Q D (zeroLabels (I := I)) ν) ℤ :=
    crossingBimodule C D Q (zeroLabels (I := I)) (0 : Fin (2 - 1)) ν
  show IsDerivedTensor P (𝟭 _)
  rcases eq_or_ne ν 0 with rfl | hν
  · have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q zeroLabels (0 : Multiset I))
        P.carrier) := finite_crossingBimodule C D Q zeroLabels
    have := subsingleton_index (I := I) zeroLabels
    have hA := (TensorProductAlgebra.algebraMap_zero_bijective (k := k) Q (zeroLabels (I := I))).2
    obtain ⟨e, he⟩ := exists_line C D Q (zeroLabels (I := I))
    have hxd : crossingClass C D Q zeroLabels ∈ P.deg 0 :=
      (mem_deg_iff C D Q zeroLabels 0 _).2 (by
        show (0 : ℤ) = -redPair C D zeroLabels 0 1 + 0
        rw [redPair_zeroLabels]
        rfl)
    refine isDerivedTensor_id P (lineTensorIso P hA e.symm.toLinearMap hxd
      (fun p => (he _).symm.trans (e.apply_symm_apply p)) ?_)
    have h1 : e.symm (crossingClass C D Q zeroLabels) = 1 :=
      (LinearEquiv.symm_apply_eq e).2
        (((congrArg (· • crossingClass C D Q zeroLabels) (map_one (algebraMap k _))).trans
          (one_smul _ _)).symm.trans (he 1).symm)
    exact (congrArg _ h1).trans (map_one _)
  · have hT := subsingleton_of_lam_eq_zero Q (zeroLabels (I := I))
      (fun _ _ => rfl) hν
    have hP : Subsingleton P.carrier := Module.subsingleton (TensorProductAlgebra Q zeroLabels ν) _
    have : Subsingleton (RestrictScalars k (TensorProductAlgebra Q zeroLabels ν) P.carrier) := hP
    exact isDerivedTensor_id P (lineTensorIso P (fun a => ⟨0, Subsingleton.elim _ _⟩)
      0 (P.deg 0).zero_mem (fun p => Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Example. So it is the functor of a negative crossing as well, and the two crossings undo each
other. -/
theorem isNegativeCrossing_id :
    IsNegativeCrossing C D Q (zeroLabels (I := I)) (0 : Fin (2 - 1)) (𝟭 _) :=
  ⟨_, isPositiveCrossing_id C D Q, ⟨Adjunction.id⟩⟩

/-- Property. For labels `0` every positive crossing followed by every negative one is isomorphic
to the identity, in both orders. -/
theorem nonempty_comp_iso_id {Φ Ψ : Cat C Q D (zeroLabels (I := I)) ⥤ Cat C Q D (zeroLabels (I := I))}
    (hΦ : IsPositiveCrossing C D Q (zeroLabels (I := I)) (0 : Fin (2 - 1)) Φ)
    (hΨ : IsNegativeCrossing C D Q (zeroLabels (I := I)) (0 : Fin (2 - 1)) Ψ) :
    Nonempty (Φ ⋙ Ψ ≅ 𝟭 _) ∧ Nonempty (Ψ ⋙ Φ ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_iso_of_isPositiveCrossing C D Q _ _ hΦ (isPositiveCrossing_id C D Q)
  obtain ⟨f⟩ := nonempty_iso_of_isNegativeCrossing C D Q _ _ hΨ (isNegativeCrossing_id C D Q)
  exact ⟨⟨NatIso.hcomp e f ≪≫ Functor.leftUnitor _⟩, ⟨NatIso.hcomp f e ≪≫ Functor.leftUnitor _⟩⟩

end Existence

/-! ### The value on the ground field -/

section Value

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

open TensorProductAlgebra (regularZero)

/-- The ground field, without black strands, as an object of the derived category. -/
noncomputable abbrev groundField (lam : Fin 2 → I → ℕ) :
    ScaledDerivedCategory C Q D lam (0 : Multiset I) :=
  (scaledQuasiIso C Q D lam 0).Q.obj
    (single C Q D (regularZero (form C D) (symmetrizer C D) Q lam) 0)

/-- Value. The derived tensor product with the bimodule of a crossing sends the ground field,
without black strands, to cohomology in homological degree `0` alone, and nonzero in the degree of
the diagram of the crossing. -/
theorem cohomology_derivedCrossing_unit (lam : Fin 2 → I → ℕ)
    {K : ScaledDerivedCategory C Q D lam (0 : Multiset I) ⥤ ScaledDerivedCategory C Q D
      (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) (0 : Multiset I)}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0) K)
    (x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I))
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) (0 : Multiset I)) :
    ¬ IsZero ((cohomology C Q D _ s 0 (crossingDegree C D lam (0 : Fin (2 - 1)) x.2.2)).obj
        (K.obj (groundField C D Q lam))) ∧
      ∀ p j : ℤ, p ≠ 0 → IsZero ((cohomology C Q D _ s p j).obj
        (K.obj (groundField C D Q lam))) := by
  have hfin := hK.1
  let P := crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0
  have hA := (TensorProductAlgebra.algebraMap_zero_bijective Q lam).2
  let U := single C Q D (regularZero (form C D) (symmetrizer C D) Q lam) 0
  let T := (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj U
  obtain ⟨eK⟩ := nonempty_iso_termwise_of_isDerivedTensor P hA hK U
  have hd : ∀ p q, T.obj.d p q = 0 := fun p q => (tensorWith P).map_zero (U.obj.X p) (U.obj.X q)
  have hH : ∀ p j, IsZero ((cohomology C Q D _ s p j).obj (K.obj ((scaledQuasiIso C Q D lam 0).Q.obj U))) ↔
      IsZero ((piece C Q D _ s j).obj (T.obj.X p)) := fun p j =>
    ((cohomology C Q D _ s p j).mapIso eK).isZero_iff.trans
      (isZero_cohomology_iff_of_d_eq_zero C D Q T hd s p j)
  refine ⟨fun h => ?_, fun p j hp => (hH p j).2 ?_⟩
  · rw [hH, ModuleCat.isZero_iff_subsingleton] at h
    let M := regularZero (form C D) (symmetrizer C D) Q lam
    have hs : TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) s = 1 := by
      have := StendhalTriple.subsingleton_zero
        (lam := lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) (I := I)
      rw [← TensorProductAlgebra.sum_idem Q _, Fintype.sum_subsingleton _ s]
    let one : M.obj := (1 : TensorProductAlgebra Q lam (0 : Multiset I))
    let p : P.carrier := BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
      (LocalWQuotient.mk (WStendhalModule.of x))
    let z := tensorOf (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) P M.obj one p
    have hz : z ∈ ((tensorWith P).obj M).obj.deg (crossingDegree C D lam (0 : Fin (2 - 1)) x.2.2) := by
      have h0 := tensorOf_mem_deg (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
        (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) P M.obj (m := one)
        (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
        (p := p) ((mem_deg_iff C D Q lam _ x).2 rfl)
      rwa [zero_add] at h0
    refine tensorOf_ne_zero (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) P hA M.obj one (fun r hr => ?_) p (mk_of_ne_zero Q lam _ x) ?_
    · refine (TensorProductAlgebra.algebraMap_zero_bijective Q lam).1 ?_
      rw [map_zero, ← mul_one (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) r)]
      exact hr
    · exact congrArg Subtype.val (h.elim
        (⟨z, hz, by rw [hs, one_smul]⟩ : pieceSubspace C Q D _ s _ ((tensorWith P).obj M))
        (0 : pieceSubspace C Q D _ s _ ((tensorWith P).obj M)))
  · rw [ModuleCat.isZero_iff_subsingleton]
    have hM : Subsingleton (U.obj.X p).obj := by
      show Subsingleton (if p = 0 then regularZero (form C D) (symmetrizer C D) Q lam
        else GradedModuleCatB.fdZero k _).obj
      rw [if_neg hp]
      exact ⟨fun _ _ => PUnit.ext _ _⟩
    have hT := subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q lam)
      (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) P
      (U.obj.X p).obj
    exact ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hT a.1 b.1)⟩

/-- Value. A positive crossing sends the ground field, without black strands, to cohomology in
homological degree `0` alone, and nonzero in the degree of the diagram of the crossing. -/
theorem cohomology_positiveCrossing_unit (lam : Fin 2 → I → ℕ)
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹)}
    (hΦ : IsPositiveCrossing C D Q lam (0 : Fin (2 - 1)) Φ)
    (x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset I))
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) (0 : Multiset I)) :
    ¬ IsZero ((cohomology C Q D _ s 0 (crossingDegree C D lam (0 : Fin (2 - 1)) x.2.2)).obj
        (Φ.obj (unitObj C D Q lam) 0)) ∧
      ∀ p j : ℤ, p ≠ 0 → IsZero ((cohomology C Q D _ s p j).obj
        (Φ.obj (unitObj C D Q lam) 0)) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ 0
  have hU : unitObj C D Q lam (0 : Multiset I) = (scaledQuasiIso C Q D lam 0).Q.obj
      (single C Q D (regularZero (form C D) (symmetrizer C D) Q lam) 0) := by
    simp only [unitObj, unitFamily, dite_true]
  have eT := e.app (unitObj C D Q lam) ≪≫ eqToIso (congrArg K.obj hU)
  have h := cohomology_derivedCrossing_unit C D Q lam hK x s
  exact ⟨fun hz => h.1 (((cohomology C Q D _ s 0 _).mapIso eT).isZero_iff.1 hz), fun p j hp =>
    ((cohomology C Q D _ s p j).mapIso eT).isZero_iff.2 (h.2 p j hp)⟩

/-- The Cartan datum of `sl₂`. -/
abbrev sl2 : CartanDatum (Fin 1) :=
  CartanDatum.typeA 1

/-- Two labels `ω` of `sl₂`. -/
abbrev omegas : Fin 2 → Fin 1 → ℕ :=
  ![fun _ => 1, fun _ => 1]

/-- Example. For `sl₂`, two labels `ω` and `D = 2` that degree is `-1`. -/
theorem cohomology_positiveCrossing_unit_omega {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials sl2 Q)]
    {Φ : Cat sl2 Q 2 omegas ⥤ _}
    (hΦ : IsPositiveCrossing sl2 2 Q omegas (0 : Fin (2 - 1)) Φ) (s) :
    ¬ IsZero ((cohomology sl2 Q 2 _ s 0 (-1)).obj
      (Φ.obj (unitObj sl2 2 Q omegas) (0 : Multiset (Fin 1)))) := by
  have h := (cohomology_positiveCrossing_unit (CartanDatum.typeA 1) 2 Q _ hΦ
    ⟨_, _, crossing _ 0⟩ s).1
  rwa [crossingDegree_values.1] at h

/-- Example. For two labels `ω` of `sl₂` the derived tensor product with the bimodule of the
crossing exists on the block without black strands and sends the ground field to degree `-1`. -/
theorem exists_isDerivedTensor_crossing_omega {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials sl2 Q)] (s) :
    ∃ K, IsDerivedTensor (crossingBimodule sl2 2 Q omegas (0 : Fin (2 - 1)) 0) K ∧
      ¬ IsZero ((cohomology sl2 Q 2 _ s 0 (-1)).obj (K.obj (groundField sl2 2 Q omegas))) := by
  let lam : Fin 2 → Fin 1 → ℕ := ![fun _ => 1, fun _ => 1]
  have hP := finite_crossingBimodule (CartanDatum.typeA 1) 2 Q lam
  have hK := isDerivedTensor_scalarTensor (hP := hP)
    (crossingBimodule (CartanDatum.typeA 1) 2 Q lam (0 : Fin (2 - 1)) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q lam).2
  refine ⟨_, hK, ?_⟩
  have h := (cohomology_derivedCrossing_unit (CartanDatum.typeA 1) 2 Q lam hK
    ⟨_, _, crossing _ 0⟩ s).1
  rwa [crossingDegree_values.1] at h

end Value

section NonzeroLabels

variable {I : Type u} {lam : Fin 2 → I → ℕ} {i : I}

/-- The dots that a stack with one black strand must pay to make the arrangement `b` at its top
violated: the labels of the red strands on the left of the black one. -/
def potential (i : I) (σ : Equiv.Perm (Fin 2)) (b : StendhalTriple lam ({i} : Multiset I)) : ℕ :=
  (if (b.kappa 0 : ℕ) = 0 then lam (σ 0) i else 0) + if (b.kappa 1 : ℕ) = 0 then lam (σ 1) i else 0

/-- A stack that is violated at some height has at least the exponent that its top asks for. -/
theorem potential_le_exponent (D : List (WStendhalDiagram.Piece lam ({i} : Multiset I)))
    (a b : StendhalTriple lam ({i} : Multiset I)) (σ : Equiv.Perm (Fin 2)) (hD : IsStack D a b)
    (hv : IsViolatedStack a D) :
    potential i σ b ≤ BraidingBimoduleSanity.exponent i σ D := by
  have hviol : ∀ (r : StendhalTriple lam ({i} : Multiset I)) (τ : Equiv.Perm (Fin 2)),
      r.IsViolated → potential i τ r = 0 := fun r τ ⟨x, hx⟩ => by
    rw [potential, if_neg (fun e => by have := hx 0; omega), if_neg (fun e => by have := hx 1; omega)]
  induction D generalizing b σ with
  | nil =>
    rcases hv with hv | ⟨p, hp, -⟩
    · rw [hviol b σ ((show a = b from hD) ▸ hv)]
      exact Nat.zero_le _
    · simp at hp
  | cons p D ih =>
    obtain ⟨hp, htop, hD⟩ := hD
    by_cases hb : b.IsViolated
    · rw [hviol b σ hb]
      exact Nat.zero_le _
    have hv' : IsViolatedStack a D := by
      rcases hv with hv | ⟨x, hx, hxv⟩
      · exact Or.inl hv
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd (htop ▸ hxv) hb
        · exact Or.inr ⟨x, hx, hxv⟩
    have h := ih p.bottom (σ * p.redPerm) hD hv'
    rcases p with (⟨x, r⟩ | ⟨x, r⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
    all_goals simp only [Piece.bottom, Piece.top, Piece.redPerm, Sum.elim_inl, Sum.elim_inr,
      StendhalDiagram.Piece.bottom, StendhalDiagram.Piece.top, mul_one] at h htop
    all_goals simp only [BraidingBimoduleSanity.exponent, Sum.elim_inl, Sum.elim_inr,
      Piece.redPerm, mul_one]
    all_goals subst htop
    · omega
    · exact absurd x.isLt (by simp)
    · have hst : r.Step m r' := hp
      have h1 := hst.2.1
      have h2 : ∀ m', m' ≠ m → (r'.kappa m' : ℕ) = r.kappa m' := fun m' e => by rw [hst.2.2 m' e]
      obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      · have := h2 1 (by decide)
        simp only [potential] at h ⊢
        split_ifs at h ⊢ <;> omega
      · have := h2 0 (by decide)
        simp only [potential] at h ⊢
        split_ifs at h ⊢ <;> omega
    · have hst : r.Step m r' := hp
      have h1 := hst.2.1
      have h2 : ∀ m', m' ≠ m → (r'.kappa m' : ℕ) = r.kappa m' := fun m' e => by rw [hst.2.2 m' e]
      have hlt : (r'.kappa m : ℕ) < 2 := (r'.kappa m).isLt
      obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      · have := h2 1 (by decide)
        simp only [potential] at h ⊢
        split_ifs at h ⊢ <;> omega
      · have := h2 0 (by decide)
        simp only [potential] at h ⊢
        split_ifs at h ⊢ <;> omega
    · have : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
      obtain rfl : m = 0 := Subsingleton.elim _ _
      have e : (r.kappa 0 : ℕ) = r.kappa 1 := congrArg Fin.val hp
      simp only [potential, e, Equiv.Perm.mul_apply] at h ⊢
      rw [show Equiv.swap (KLRAlgebra.lo (0 : Fin (2 - 1))) (KLRAlgebra.hi 0) (0 : Fin 2) = 1 from rfl,
        show Equiv.swap (KLRAlgebra.lo (0 : Fin (2 - 1))) (KLRAlgebra.hi 0) (1 : Fin 2) = 0 from rfl] at h
      split_ifs at h ⊢ <;> omega

variable {k : Type v} [Field k]

/-- Value. When one of the two labels is positive at `i`, the crossing with a black strand `i`
on the right of both red strands is not zero in the bimodule. -/
theorem stackClass_redCross_ne_zero (Q : I → I → MvPolynomial (Fin 2) k)
    (hlam : 0 < lam 0 i + lam 1 i) :
    stackClass (crossingPerm (l := 2) 0) Q
      (last lam i, [redCross (0 : Fin 1) (last lam i)], last lam i) ≠ 0 := by
  classical
  intro h
  obtain ⟨χ, hker, hval⟩ := BraidingBimoduleSanity.exists_pow_exponent (k := k) (Q := Q)
    (lam := lam) (w := crossingPerm (l := 2) 0) (i := i) 0
  let g : StendhalAlgebra.Gen lam ({i} : Multiset I) := Sum.inl (last lam i)
  let π := (WStendhalModule.topValue k lam (crossingPerm (l := 2) 0) ({i} : Multiset I)).gen g
  have hπ : ∀ a D b, χ (π (toSpan (crossingPerm (l := 2) 0) (Finsupp.single (a, D, b) 1))) =
      if b = last lam i ∧ IsStack D a b ∧ IsReducedFor (crossingPerm (l := 2) 0) D then
        0 ^ BraidingBimoduleSanity.exponent i 1 D else 0 := fun a D b => by
    refine (congrArg χ (LinearMap.congr_fun (topGen_comp_toSpan g) _)).trans ?_
    rw [LinearMap.comp_apply, rawGen, Finsupp.linearCombination_single, one_smul]
    by_cases hb : b = last lam i
    · subst hb
      rw [if_pos (show last lam i = (StendhalAlgebra.genBottom g).relabel lam from rfl)]
      by_cases hD : IsStack D a (last lam i) ∧ IsReducedFor (crossingPerm (l := 2) 0) D
      · rw [if_pos ⟨rfl, hD⟩]
        exact hval a D (last lam i) hD.1 hD.2
      · rw [if_neg (fun h => hD h.2)]
        exact (congrArg χ (toSpan_of_not hD)).trans (map_zero χ)
    · rw [if_neg (show ¬ (a, D, b).2.2 = (StendhalAlgebra.genBottom g).relabel lam from hb),
        map_zero, map_zero, if_neg (fun h => hb h.1)]
  have hker' : localRelationSpan Q lam (crossingPerm (l := 2) 0) ({i} : Multiset I) ≤
      LinearMap.ker (χ ∘ₗ π) :=
    (localRelationSpan_le_comap_top (Q := Q) g).trans (Submodule.comap_mono hker)
  have hviol : violatedSubmodule k lam (crossingPerm (l := 2) 0) ({i} : Multiset I) ≤
      LinearMap.ker (χ ∘ₗ π) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, D, hv, rfl⟩
    refine LinearMap.mem_ker.2 ((hπ a D b).trans ?_)
    split_ifs with hc
    · refine zero_pow ?_
      have hle := potential_le_exponent D a b 1 hc.2.1 hv
      rw [hc.1, potential] at hle
      simp [last] at hle
      omega
    · rfl
  obtain ⟨y, hy, hy'⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have e := LinearMap.mem_ker.1 (hker' ((Submodule.Quotient.eq _).1 hy'))
  rw [map_sub, LinearMap.mem_ker.1 (hviol hy), zero_sub, neg_eq_zero, LinearMap.comp_apply, hπ,
    if_pos ⟨rfl, ⟨rfl, rfl, rfl⟩, (Equiv.ext fun x => by fin_cases x <;> rfl), by rfl⟩] at e
  exact one_ne_zero ((show (0 : k) ^ BraidingBimoduleSanity.exponent i 1
    [redCross (0 : Fin 1) (last lam i)] = 1 from pow_zero 0).symm.trans e)

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]

/-- The class of a list of pieces in the bimodule of a crossing. -/
noncomputable def pictureClass {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1))
    {ν : Multiset I} (x : Raw lam ν) : (crossingBimodule C D Q lam m ν).carrier :=
  BraidingBimodule.mk Q lam (crossingPerm m) ν
    (LocalWQuotient.mk (toSpan (crossingPerm m) (Finsupp.single x 1)))

/-- Property. In every block of the bimodule of a crossing a diagram with a black strand leftmost
at some height vanishes, and two pictures that differ by a move through the crossing are equal. -/
theorem crossingBimodule_relations {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1))
    (ν : Multiset I) :
    (∀ (a b : StendhalTriple lam ν) (E : List (WStendhalDiagram.Piece lam ν)),
      IsViolatedStack a E → pictureClass C D Q lam m (a, E, b) = 0) ∧
      ∀ (a b : StendhalTriple lam ν) (u E p q : List (WStendhalDiagram.Piece lam ν)),
        CrossingMove p q → pictureClass C D Q lam m (a, u ++ p ++ E, b) =
          pictureClass C D Q lam m (a, u ++ q ++ E, b) :=
  ⟨fun _ _ _ h => KhovanovStudies.WebsterCrossingBlack.stackClass_eq_zero Q h,
    fun _ _ _ _ _ _ h => KhovanovStudies.WebsterCrossingBlack.stackClass_move Q h⟩

/-- Value. If one of the two labels is positive at `i` the bimodule of the crossing is not zero
in the block with one black strand `i`: the crossing with that strand on the right survives the
relations, while a crossing with the strand leftmost along the bottom vanishes. -/
theorem crossingBimodule_black {lam : Fin 2 → I → ℕ} {i : I} (hlam : 0 < lam 0 i + lam 1 i) :
    pictureClass C D Q lam (0 : Fin (2 - 1))
        (last lam i, [redCross (0 : Fin 1) (last lam i)], last lam i) ≠ 0 ∧
      ∀ (a b : StendhalTriple lam ({i} : Multiset I)), a.IsViolated →
        pictureClass C D Q lam (0 : Fin (2 - 1)) (a, [redCross (0 : Fin 1) a], b) = 0 :=
  ⟨stackClass_redCross_ne_zero Q hlam,
    fun _ _ h => KhovanovStudies.WebsterCrossingBlack.stackClass_eq_zero Q (Or.inl h)⟩

/-- The regular module of a block, with finite dimension. -/
noncomputable def regularBlock (ls : Fin 2 → I → ℕ) (ν : Multiset I) : Mod C Q D ls ν :=
  ⟨GradedModuleCatB.regular _,
    haveI := TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) ls ν
    Module.Finite.of_surjective
      ({ toFun := fun x => x
         map_add' := fun _ _ => rfl
         map_smul' := fun (r : k) (x : TensorProductAlgebra Q ls ν) => Algebra.smul_def r x } :
        TensorProductAlgebra Q ls ν →ₗ[k] RestrictScalars k (TensorProductAlgebra Q ls ν)
          (GradedModuleCatB.regular (grading C Q D ls ν))) fun x => ⟨x, rfl⟩⟩

/-- The labels `0`, `1`. -/
abbrev zeroOne : Fin 2 → I → ℕ :=
  ![fun _ => 0, fun _ => 1]

/-- The regular modules of all blocks. -/
noncomputable abbrev regularFamily (lam : Fin 2 → I → ℕ) : Cat C Q D lam :=
  fun ν => (scaledQuasiIso C Q D lam ν).Q.obj (single C Q D (regularBlock C D Q lam ν) 0)

/-- Example. With one letter, for the labels `0` and `1` the functor of a positive crossing
exists, and on the block with one black strand it sends the regular module to cohomology that is
not zero in homological and internal degree `0`, at the black strand on the right. -/
theorem exists_isPositiveCrossing_zero_one [Subsingleton I] (i : I) :
    ∃ Φ, IsPositiveCrossing C D Q zeroOne (0 : Fin (2 - 1)) Φ ∧
      ¬ IsZero ((cohomology C Q D _ ((last zeroOne i).relabel _) 0 0).obj
        (Φ.obj (regularFamily C D Q zeroOne) ({i} : Multiset I))) := by
  let lam : Fin 2 → I → ℕ := ![fun _ => 0, fun _ => 1]
  let P := fun ν => crossingBimodule C D Q lam (0 : Fin (2 - 1)) ν
  have : ∀ ν, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν) (P ν).carrier) :=
    fun ν => finite_carrier_crossingBimodule Q C D lam (0 : Fin (2 - 1)) ν
  have hA := surjective_algebraMap_zero_one Q lam (fun _ => rfl) (fun _ => rfl)
  refine ⟨Functor.pi fun ν => scalarTensor (P ν) (hA ν), fun ν =>
    ⟨scalarTensor (P ν) (hA ν), isDerivedTensor_scalarTensor _ _,
      ⟨Iso.refl _⟩⟩, fun h => ?_⟩
  let ν : Multiset I := {i}
  let T := (termwise (tensorWith (P ν)) (isDegreeBounded_tensorWith C Q D (P ν))).obj
    (single C Q D (regularBlock C D Q lam ν) 0)
  have hd : ∀ p q, T.obj.d p q = 0 := fun p q => (tensorWith (P ν)).map_zero _ _
  let ls' := lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹
  let s : StendhalTriple ls' ν := (last lam i).relabel ls'
  have h' : IsZero ((piece C Q D ls' s 0).obj (T.obj.X 0)) :=
    (isZero_cohomology_iff_of_d_eq_zero C D Q T hd s 0 0).1 h
  rw [ModuleCat.isZero_iff_subsingleton] at h'
  let p : (P ν).carrier :=
    stackClass (crossingPerm (l := 2) 0) Q (last lam i, [redCross (0 : Fin 1) (last lam i)], last lam i)
  have hp0 : p ≠ 0 := stackClass_redCross_ne_zero Q (by show 0 < 0 + 1; omega)
  have hpd : p ∈ (P ν).deg 0 := by
    have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
      (Q := Q) (w := crossingPerm (l := 2) 0)
      (last lam i, [redCross (0 : Fin 1) (last lam i)], last lam i)
    have e : stackDegree (scaledDatum C D) (redPair C D lam) 1
        [redCross (0 : Fin 1) (last lam i)] = 0 := by
      simp [stackDegree, Piece.degree, redCross, redPair, CartanDatum.scaledWeightForm, lam,
        KLRAlgebra.lo, KLRAlgebra.hi]
    rw [e] at h
    exact h
  have hidem : op (unop (TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s))) • p
      = p := by
    rw [show unop (TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s)) =
      TensorProductAlgebra.idem Q ls' s from TensorProductAlgebra.flip_idem Q ls' s]
    have hg := op_gen_smul_stackClass (w := crossingPerm (l := 2) 0) Q
      (Sum.inl s : StendhalAlgebra.Gen ls' ν) (last lam i) [redCross (0 : Fin 1) (last lam i)]
    exact hg
  let φ := TensorProductAlgebra.flipHom Q lam (ν := ν)
  let M := (regularBlock C D Q lam ν).obj
  let z := tensorOf φ (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls')
    (unop_flipHom_mem C Q D) (P ν) M (1 : TensorProductAlgebra Q lam ν) p
  have hz : z ∈ ((tensorWith (P ν)).obj (regularBlock C D Q lam ν)).obj.deg 0 := by
    have h0 := tensorOf_mem_deg φ (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls')
      (unop_flipHom_mem C Q D) (P ν) M (m := (1 : TensorProductAlgebra Q lam ν))
      (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)) hpd
    rwa [zero_add] at h0
  let z' : ((tensorWith (P ν)).obj (regularBlock C D Q lam ν)).obj := z
  have hzs : TensorProductAlgebra.idem Q ls' s • z' = z' := by
    show RightGradedModuleCat.GradedBimodule.rightAct (A := TensorProductAlgebra Q lam ν)
      (TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s)) z = z
    exact (RightGradedModuleCat.GradedBimodule.rightAct_tmul _ _ _).trans
      (congrArg (tensorOf φ (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls')
        (unop_flipHom_mem C Q D) (P ν) M (1 : TensorProductAlgebra Q lam ν)) hidem)
  refine tensorOf_ne_zero φ (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) (P ν) (hA ν) M
    (1 : TensorProductAlgebra Q lam ν) (fun r hr => ?_) p hp0
    (congrArg Subtype.val (h'.elim
      (⟨z, hz, hzs⟩ : pieceSubspace C Q D ls' s 0
        ((tensorWith (P ν)).obj (regularBlock C D Q lam ν)))
      (0 : pieceSubspace C Q D ls' s 0
        ((tensorWith (P ν)).obj (regularBlock C D Q lam ν)))))
  by_contra hr0
  have h1 : (1 : TensorProductAlgebra Q lam ν) = 0 := by
    rw [← map_one (algebraMap k (TensorProductAlgebra Q lam ν)), ← inv_mul_cancel₀ hr0, map_mul]
    rw [show algebraMap k (TensorProductAlgebra Q lam ν) r = 0 from (mul_one _).symm.trans hr,
      mul_zero]
  exact hp0 (((one_smul (TensorProductAlgebra Q lam ν) p).symm.trans
    (congrArg (· • p) h1)).trans (zero_smul _ p))

/-- Example. With one letter and the labels `0`, `1` the functors of both crossings exist and undo
each other in both orders; the negative one is left adjoint to the positive one as well, which is
not zero on the block with one black strand. -/
theorem exists_isNegativeCrossing_zero_one [Subsingleton I] (i : I) :
    ∃ Φ Ψ, IsPositiveCrossing C D Q zeroOne (0 : Fin (2 - 1)) Φ ∧
      IsNegativeCrossing C D Q zeroOne (0 : Fin (2 - 1)) Ψ ∧
      Nonempty (Φ ⋙ Ψ ≅ 𝟭 _) ∧ Nonempty (Ψ ⋙ Φ ≅ 𝟭 _) ∧ Nonempty (Ψ ⊣ Φ) ∧
      ¬ IsZero ((cohomology C Q D _ ((last zeroOne i).relabel _) 0 0).obj
        (Φ.obj (regularFamily C D Q zeroOne) ({i} : Multiset I))) := by
  have hbare : stackClass (crossingPerm (l := 2) 0) Q
      (bare (KhovanovStudies.WebsterNegativeCrossing.zeroOne (I := I)),
        [redCross (0 : Fin 1) (bare KhovanovStudies.WebsterNegativeCrossing.zeroOne)],
        bare KhovanovStudies.WebsterNegativeCrossing.zeroOne) ≠ 0 := by
    have hD : IsStack [redCross (0 : Fin 1)
        (bare (KhovanovStudies.WebsterNegativeCrossing.zeroOne (I := I)))]
        (bare KhovanovStudies.WebsterNegativeCrossing.zeroOne)
        (bare KhovanovStudies.WebsterNegativeCrossing.zeroOne) := ⟨rfl, rfl, rfl⟩
    rw [stackClass, toSpan_of hD ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩]
    exact mk_of_ne_zero Q _ _ _
  obtain ⟨Φ, Ψ, hΦ, hΨ, ⟨η⟩, ⟨ε⟩⟩ :=
    KhovanovStudies.WebsterNegativeCrossing.exists_isNegativeCrossing_zero_one C D Q hbare
      fun j => stackClass_redCross_ne_zero Q (by show 0 < 0 + 1; omega)
  have : Φ.IsEquivalence := (CategoryTheory.Equivalence.mk Φ Ψ η.symm ε).isEquivalence_functor
  obtain ⟨Φ', hΦ', hne⟩ := exists_isPositiveCrossing_zero_one C D Q i
  obtain ⟨e⟩ := nonempty_iso_of_isPositiveCrossing C D Q _ _ hΦ hΦ'
  exact ⟨Φ, Ψ, hΦ, hΨ, ⟨η⟩, ⟨ε⟩,
    (KhovanovStudies.WebsterCrossingAdjoint.nonempty_adjunction_symm hΦ hΨ).2,
    fun hz => hne (hz.of_iso ((cohomology C Q D _ _ 0 0).mapIso
      ((Pi.eval _ ({i} : Multiset I)).mapIso (e.symm.app _))))⟩

end NonzeroLabels

section TwoFundamental

variable {I : Type u} [Fintype I] [DecidableEq I] [Subsingleton I] (C : CartanDatum I) (D : ℕ)
  [NeZero D] {k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {lam : Fin 2 → I → ℕ} (hlam : ∀ m j, lam m j = 1)

include hlam

omit [Fintype I] [DecidableEq I] in
/-- With one letter and two labels `1` every block has the resolutions that derived tensor products
need, as its algebra is semisimple unless there is exactly one black strand. -/
theorem hasUpperResolutions_omega (ν : Multiset I) :
    FloerLinks.Webster.HasUpperResolutions C Q D lam ν := by
  by_cases h1 : Multiset.card ν = 1
  · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.1 h1
    exact KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i fun m => (hlam m i).ge
  have : IsSemisimpleRing (TensorProductAlgebra Q lam ν) := by
    rcases Nat.lt_or_ge (Multiset.card ν) 3 with h | h
    · obtain e | e : Multiset.card ν = 0 ∨ Multiset.card ν = 2 := by omega
      · obtain rfl := Multiset.card_eq_zero.1 e
        exact (RingEquiv.ofBijective (algebraMap k _)
          (TensorProductAlgebra.algebraMap_zero_bijective Q lam)).isSemisimpleRing
      · exact (KhovanovStudies.WebsterBlocks.TwoTwo.equivMatrix Q e hlam).symm.toRingEquiv.isSemisimpleRing
    · have := KhovanovStudies.WebsterBlocks.subsingleton_of_three_le_card Q hlam h
      infer_instance
  exact FloerLinks.Webster.hasUpperResolutions_of_hasFiniteGlobalDimension
    (FloerLinks.Webster.hasFiniteGlobalDimension_of_isSemisimpleRing _)

/-- Example. With one letter and two labels `1`, as two labels `ω` of `sl₂`, the functor of a
positive crossing exists. -/
theorem exists_isPositiveCrossing_omega :
    ∃ Φ, IsPositiveCrossing C D Q lam (0 : Fin (2 - 1)) Φ := by
  choose K hK using fun ν =>
    have := finite_carrier_crossingBimodule Q C D lam (0 : Fin (2 - 1)) ν
    FloerLinks.Webster.exists_isDerivedTensor C Q D (hasUpperResolutions_omega C D Q hlam ν)
      (crossingBimodule C D Q lam (0 : Fin (2 - 1)) ν)
  exact ⟨Functor.pi K, fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

end TwoFundamental

section Undoes

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

/-- Value. For any two labels, as two labels `ω` of `sl₂`, the derived tensor product with the
bimodule of the crossing is an equivalence on the block without black strands, and there every
negative crossing takes its values back to where they came from: the line of degree `-D⟨λ, λ'⟩`
to the ground field. -/
theorem nonempty_negativeCrossing_obj_iso (lam : Fin 2 → I → ℕ)
    {K : ScaledDerivedCategory C Q D lam (0 : Multiset I) ⥤ ScaledDerivedCategory C Q D
      (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) (0 : Multiset I)}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam (0 : Fin (2 - 1)) 0) K) :
    K.IsEquivalence ∧
      ∀ {Ψ}, IsNegativeCrossing C D Q lam (0 : Fin (2 - 1)) Ψ →
        ∀ X, Nonempty (Ψ.obj ((FloerLinks.Webster.insertFactor (fun μ =>
          (scaledQuasiIso C Q D _ μ).Q.obj (Webster.zeroCplx C Q D
            (lam ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹) μ)) 0).obj (K.obj X)) 0 ≅ X) := by
  obtain ⟨e, he⟩ := exists_line C D Q lam
  have := hK.1
  have hK' : K.IsEquivalence := KhovanovStudies.WebsterCrossingAdjoint.isEquivalence_of_line
    (TensorProductAlgebra.algebraMap_zero_bijective Q lam)
    (TensorProductAlgebra.algebraMap_zero_bijective Q _) (crossingClass C D Q lam)
    (by
      have h : Function.Bijective (fun r => e r) := e.bijective
      simp only [he] at h
      exact h) hK
  exact ⟨hK', fun hΨ X =>
    KhovanovStudies.WebsterCrossingAdjoint.nonempty_obj_iso_of_isNegativeCrossing hΨ 0 hK X⟩

end Undoes

/-! ### Rational degrees -/

/-- Property. For `D` the determinant the bimodule and the functors of positive crossings are those of
`FurtherTheory.Webster`, where degrees are fractions. So are the functors of negative crossings that
are equivalences, as is required there. -/
theorem crossings_iff {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
    (hD : (D : ℤ) = C.index) {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) :
    (∀ ν, crossingBimodule C D Q lam i ν =
        FurtherTheory.Webster.braidingBimodule C hD Q lam (crossingPerm i) ν) ∧
      (∀ Φ, IsPositiveCrossing C D Q lam i Φ ↔
        FurtherTheory.Webster.IsPositiveCrossing C hD Q lam i Φ) ∧
      ∀ Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam, Ψ.IsEquivalence →
        (IsNegativeCrossing C D Q lam i Ψ ↔
          FurtherTheory.Webster.IsNegativeCrossing C hD Q lam i Ψ) :=
  ⟨fun ν => (FurtherTheory.Webster.braidingBimodule_crossingPerm hD ν).symm,
    fun _ => (FurtherTheory.Webster.isPositiveCrossing_iff hD).symm,
    fun _ _ => exists_congr fun _ =>
      ⟨fun ⟨h, ⟨a⟩⟩ => ⟨(FurtherTheory.Webster.isPositiveCrossing_iff hD).2 h,
        a.isEquivalence_left_of_isEquivalence_right, ⟨a⟩⟩,
        fun ⟨h, _, a⟩ => ⟨(FurtherTheory.Webster.isPositiveCrossing_iff hD).1 h, a⟩⟩⟩

/-! ### One black strand -/

section OneBlack

open FloerLinks.Webster (bimoduleCorner)
open KLRAlgebra (lo hi)

/-- Value. With one black strand `i` the diagrams with `n` dots between two given triples are linearly
independent for `n < N` and zero for larger `n`, where `N` adds up the labels at `i` of the red
strands on its left at both ends. With `c` for those on its left at one end only, the degree in
units of `1 / D` is `D d_i (2 n + c)` less that of the pairing of the crossing labels. -/
theorem finrank_corner {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ)
    [NeZero D] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1)) (i : I)
    (t : StendhalTriple lam ({i} : Multiset I))
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm m)⁻¹) ({i} : Multiset I)) (j : ℤ) :
    let N := ∑ r with (t.kappa r : ℕ) = 0 ∧ (s.kappa (crossingPerm m r) : ℕ) = 0, lam r i
    let c := ∑ r with ¬((t.kappa r : ℕ) = 0 ↔ (s.kappa (crossingPerm m r) : ℕ) = 0), lam r i
    Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam m {i}) t s j) =
      ((Finset.range N).filter fun n : ℕ =>
        D * C.d i * (2 * n + c) - redPair C D lam (lo m) (hi m) = j).card :=
  FurtherTheory.Webster.finrank_bimoduleCorner_crossing t s j

/-- The bimodule of the crossing of two labels `ω` of `sl₂`, with one black strand and `D = 2`. -/
noncomputable def omegaBimodule {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] :=
  crossingBimodule (CartanDatum.typeA 1) 2 Q (l := 2) (fun _ _ => 1) 0 {0}

/-- The dimension of its part in degree `j` with the arrangements `a` and `b` at its two ends. -/
noncomputable def omegaRank {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] (j : ℤ)
    (a b : ∀ lam : Fin 2 → Fin 1 → ℕ, StendhalTriple lam ({0} : Multiset (Fin 1))) : ℕ :=
  Module.finrank k (bimoduleCorner (omegaBimodule Q) (a _) (b _) j)

/-- Example. For two labels `ω` of `sl₂` and `D = 2`: with the black strand on the right at both ends
the bimodule has the degrees `-1` and `3`, with the black strand between the red ones at one end
the degree `1`, and at both ends it is zero. -/
theorem finrank_corner_omega {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] (j : ℤ) :
    omegaRank Q j (last · 0) (last · 0) = (if j = -1 ∨ j = 3 then 1 else 0) ∧
      omegaRank Q j (middle · 0) (last · 0) = (if j = 1 then 1 else 0) ∧
      omegaRank Q j (last · 0) (middle · 0) = (if j = 1 then 1 else 0) ∧
      omegaRank Q j (middle · 0) (middle · 0) = 0 := by
  let lam : Fin 2 → Fin 1 → ℕ := fun _ _ => 1
  have h (N c : ℕ) : ((Finset.range N).filter fun n : ℕ => (2 * (1 : ℕ) * (2 * n + c) -
      redPair (CartanDatum.typeA 1) 2 lam (lo (0 : Fin (2 - 1))) (hi 0) : ℤ) = j) =
        (Finset.range N).filter fun n : ℕ => (4 * n + 2 * c - 1 : ℤ) = j := by
    have h1 : redPair (CartanDatum.typeA 1) 2 lam (lo (0 : Fin (2 - 1))) (hi 0) = 1 := by decide
    refine Finset.filter_congr fun n _ => ?_
    rw [h1]
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨(finrank_corner _ 2 Q lam 0 0 _ _ j).trans ((congrArg _ (h 2 0)).trans ?_),
    (finrank_corner _ 2 Q lam 0 0 _ _ j).trans ((congrArg _ (h 1 1)).trans ?_),
    (finrank_corner _ 2 Q lam 0 0 _ _ j).trans ((congrArg _ (h 1 1)).trans ?_),
    (finrank_corner _ 2 Q lam 0 0 _ _ j).trans (congrArg _ (h 0 2))⟩
  all_goals
    simp only [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    split_ifs <;> omega

open FurtherTheory.Webster (braidingBimodule redPairing)
open FloerLinks.Webster (castFunctor crossingPerm_braid projObj)
open KLR.StendhalTriple (onePos)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {m : Fin (l - 1)} {i : I}
  (hlam : ∀ r, 1 ≤ lam r i)

include hlam

/-- Value. With one black strand a positive crossing sends the projective module of a triple `t` to a
module in homological degree `0`, with the dimensions of the part of the bimodule that has `t` at the
top. -/
theorem exists_positiveCrossing_obj_iso {Φ} (hΦ : IsPositiveCrossing C D Q lam m Φ)
    (t : StendhalTriple lam ({i} : Multiset I)) (X : Cat C Q D lam)
    (hX : Nonempty (X {i} ≅ (scaledQuasiIso C Q D lam {i}).Q.obj
      (single C Q D (projObj C Q D t) 0))) :
    ∃ M : Mod C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) {i},
      Nonempty (Φ.obj X {i} ≅ (scaledQuasiIso C Q D _ {i}).Q.obj (single C Q D M 0)) ∧
      ∀ s j, Module.finrank k ((piece C Q D _ s j).obj M) =
        Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam m {i}) t s j) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ {i}
  obtain ⟨e'⟩ := hX
  have := finite_carrier_crossingBimodule Q C D lam m {i}
  have := FurtherTheory.Webster.projective_projObj (C := C) (Q := Q) (D := D) (t := t)
  obtain ⟨e''⟩ := FurtherTheory.Webster.nonempty_derivedTensor_single_iso
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam) hK (projObj C Q D t) 0
  exact ⟨_, ⟨e.app X ≪≫ K.mapIso e' ≪≫ e''⟩,
    FloerLinks.Webster.finrank_piece_tensorWith_projObj _ t⟩

/-- Value. With one black strand, not between the two crossing red ones, a positive crossing sends the
projective module to that of the same black strand. In finite type its degrees are lowered by
`D⟨λ, λ'⟩` for the two labels, rounded down if it is not an integer. -/
theorem nonempty_positiveCrossing_obj_iso (hC : C.IsFiniteType) {Φ}
    (hΦ : IsPositiveCrossing C D Q lam m Φ) (t : StendhalTriple lam ({i} : Multiset I))
    (ht : t.kappa (lo m) = t.kappa (hi m)) (X : Cat C Q D lam)
    (hX : Nonempty (X {i} ≅ (scaledQuasiIso C Q D lam {i}).Q.obj
      (single C Q D (projObj C Q D t) 0))) :
    Nonempty (Φ.obj X {i} ≅ (shift C Q D _ {i} ⌊(D * redPairing C lam (lo m) (hi m) : ℚ)⌋ 0).obj
      ((scaledQuasiIso C Q D _ {i}).Q.obj
        (single C Q D (projObj C Q D (t.relabel (lam ∘ ⇑(crossingPerm m)⁻¹))) 0))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ {i}
  obtain ⟨e'⟩ := hX
  obtain ⟨q, hq, rfl⟩ : ∃ q ≤ l, t = onePos lam i q := ⟨t.pos, t.pos_le, t.eq_onePos⟩
  have := finite_carrier_crossingBimodule Q C D lam m {i}
  have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
    (Q := Q) (w := crossingPerm m)
    (onePos lam i q, [redCross m (onePos lam i q)], onePos lam i q)
  rw [show stackDegree (scaledDatum C D) (redPair C D lam) 1 [redCross m (onePos lam i q)] =
    -redPair C D lam (lo m) (hi m) by simp [stackDegree, Piece.degree, redCross]] at h
  obtain ⟨e''⟩ := FurtherTheory.Webster.nonempty_derivedTensor_projObj_iso
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam) hK
    (FurtherTheory.Webster.isFreeCorner_bareCrossing hq
      ((FurtherTheory.Webster.kappa_lo_eq_hi_iff m q).1 ht)) h 0
  exact FurtherTheory.Webster.redPair_eq_floor (D := D) (C.index_pos hC) (lo m) (hi m) ▸
    ⟨e.app X ≪≫ K.mapIso e' ≪≫ e''⟩

omit hlam in
/-- On the block of one black strand `i` a functor is the derived tensor product with `B_w`. -/
def IsBraidingAt (i : I) (hD : (D : ℤ) = C.index) (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
    (Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w⁻¹)) : Prop :=
  ∃ K, IsDerivedTensor (braidingBimodule C hD Q lam w {i}) K ∧
    Nonempty (Φ ⋙ Pi.eval _ {i} ≅ Pi.eval _ {i} ⋙ K)

/-- The functors of a reduced product compose. -/
theorem IsBraidingAt.comp {hD : (D : ℤ) = C.index} {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {Φ₁ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑σ⁻¹)}
    {Φ₂ : Cat C Q D (lam ∘ ⇑σ⁻¹) ⥤ Cat C Q D ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹)}
    (h₁ : IsBraidingAt i hD lam σ Φ₁) (h₂ : IsBraidingAt i hD _ τ Φ₂) :
    IsBraidingAt i hD lam (τ * σ) (Φ₁ ⋙ Φ₂) := by
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨K, hK⟩ := FurtherTheory.Webster.exists_isDerivedTensor_braiding hD Q (τ * σ) hlam
  obtain ⟨c⟩ := FurtherTheory.Webster.nonempty_braiding_comp_iso hD hlam hlen hK₁ hK₂ hK
  exact ⟨K, hK, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ₁ e₂ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ K₂ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c⟩⟩

omit hlam in
/-- A functor is the composite of the positive crossings in the places `a`, `b` and again `a`. -/
def IsTripleCrossing (lam : Fin l → I → ℕ) (a b : Fin (l - 1)) (Φ : Cat C Q D lam ⥤ Cat C Q D
    (((lam ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm a)⁻¹)) : Prop :=
  ∃ Φ₁ Φ₂ Φ₃, IsPositiveCrossing C D Q lam a Φ₁ ∧ IsPositiveCrossing C D Q _ b Φ₂ ∧
    IsPositiveCrossing C D Q _ a Φ₃ ∧ Φ = (Φ₁ ⋙ Φ₂) ⋙ Φ₃

/-- Property. With one black strand positive crossings satisfy the braid relation, for `D` the
determinant. -/
theorem nonempty_braid_iso (hD : (D : ℤ) = C.index) {a b : Fin (l - 1)} (hab : (b : ℕ) = a + 1)
    {Φ : Cat C Q D lam ⥤ _} {Ψ : Cat C Q D lam ⥤ _} (hΦ : IsTripleCrossing lam a b Φ)
    (hΨ : IsTripleCrossing lam b a Ψ) :
    Nonempty ((Φ ⋙ castFunctor (congrArg (fun w : Equiv.Perm (Fin l) => lam ∘ ⇑w⁻¹)
      (crossingPerm_braid hab))) ⋙ Pi.eval _ {i} ≅ Ψ ⋙ Pi.eval _ {i}) := by
  obtain ⟨Φ₁, Φ₂, Φ₃, h₁, h₂, h₃, rfl⟩ := hΦ
  obtain ⟨Ψ₁, Ψ₂, Ψ₃, h₁', h₂', h₃', rfl⟩ := hΨ
  have one {lam : Fin l → I → ℕ} {a : Fin (l - 1)} {Φ} (h : IsPositiveCrossing C D Q lam a Φ) :
      IsBraidingAt i hD lam (crossingPerm a) Φ :=
    (FurtherTheory.Webster.isPositiveCrossing_iff hD).2 h {i}
  have three {a b : Fin (l - 1)} (hab : (b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1) {Φ₁ Φ₂ Φ₃}
      (h₁ : IsPositiveCrossing C D Q lam a Φ₁) (h₂ : IsPositiveCrossing C D Q _ b Φ₂)
      (h₃ : IsPositiveCrossing C D Q _ a Φ₃) :
      IsBraidingAt i hD lam (crossingPerm a * (crossingPerm b * crossingPerm a))
        ((Φ₁ ⋙ Φ₂) ⋙ Φ₃) :=
    .comp hlam (FloerLinks.Webster.inversions_crossingPerm_mul_mul hab)
      (.comp hlam (FloerLinks.Webster.inversions_crossingPerm_mul_adjacent hab) (one h₁) (one h₂))
      (one h₃)
  have cast {w w' : Equiv.Perm (Fin l)} (h : w = w') {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w⁻¹)}
      {Φ' : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w'⁻¹)} (hΦ : IsBraidingAt i hD lam w Φ)
      (hΦ' : IsBraidingAt i hD lam w' Φ') :
      Nonempty ((Φ ⋙ castFunctor (congrArg (fun w : Equiv.Perm (Fin l) => lam ∘ ⇑w⁻¹) h)) ⋙
        Pi.eval _ {i} ≅ Φ' ⋙ Pi.eval _ {i}) := by
    subst h
    obtain ⟨K, hK, ⟨e⟩⟩ := hΦ
    obtain ⟨K', hK', ⟨e'⟩⟩ := hΦ'
    obtain ⟨c⟩ := FloerLinks.Webster.nonempty_iso_of_isDerivedTensor hK hK'
    exact ⟨e ≪≫ Functor.isoWhiskerLeft _ c ≪≫ e'.symm⟩
  exact cast (crossingPerm_braid hab) (three (Or.inl hab) h₁ h₂ h₃)
    (three (Or.inr hab) h₁' h₂' h₃')

end OneBlack

end FoamCat.WebsterBraidingSanity
