import Canon.ChordDiagram.FramedSpace
import Canon.Lemmas.ChordDiagram.FramedSpace
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.ChordDiagram.DegreeFour
import Mathlib.Data.Real.Basic

/-!
# Tests for the space of chord diagrams of order `n`

The space `A_n^fr` is tested against the values and relations that Chmutov, Duzhin and Mostovoy
list after its definition (pp. 98 and 106), over the real numbers:

* `dim A_1^fr = 1`, `dim A_2^fr = 2` because the only four-term relation of order two is trivial
  (`framedFourTerm_two`), `dim A_3^fr = 3` with the two relations of order three
  (`of_three_parallel`, `of_triangle`), and `dim A_4^fr = 6`;
* the two diagrams of order two have different classes, and so have two of the diagrams of order
  three, while the diagram with one chord is not zero: the one-term relations are not imposed;
* the linear functionals on `A_n^fr` are the weight systems of order `n`
  (`exists_linearEquiv_dual`).

The space is also identified with the part of degree `n` of the space
`ChordDiagram.Space R 1` of chord diagrams of all orders (`exists_linearEquiv_degree`), and the
four-term combinations of order `n` with the combinations of diagrams of order `n` that lie in
`ChordDiagram.fourTerm R 1` (`mem_framedFourTerm_iff_mapDomain`).
-/

namespace ChordDiagram
namespace FramedSpaceSanity

open Finsupp

/-! ### Diagrams of small orders -/

/-- The diagram with one chord, as a diagram of order one. -/
abbrev oneChord : {D : OnCircles 1 // D.order = 1} :=
  ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩

/-- The two diagrams with two chords, as diagrams of order two: `two 0` has two chords side by
side, `0 0 1 1`, and `two 1` two crossing chords, `0 1 0 1`. -/
abbrev two (i : Fin 2) : {D : OnCircles 1 // D.order = 2} :=
  ⟨twoDiagram i, (OnCircles.order_eq_two_iff _).mpr ⟨i, rfl⟩⟩

/-- The five diagrams with three chords, as diagrams of order three: `0 0 1 1 2 2`,
`0 0 1 2 1 2`, `0 0 1 2 2 1`, `0 1 0 2 1 2` and `0 1 2 0 1 2`. -/
abbrev three (i : Fin 5) : {D : OnCircles 1 // D.order = 3} :=
  ⟨threeDiagram i, (OnCircles.order_eq_three_iff _).mpr ⟨i, rfl⟩⟩

/-- The eighteen diagrams with four chords, as diagrams of order four. -/
abbrev four (i : Fin 18) : {D : OnCircles 1 // D.order = 4} :=
  ⟨fourDiagram i, order_fourDiagram i⟩

/-! ### The space of all orders -/

/-- Link: the space of chord diagrams of order `n` is the part of degree `n` of the space
`ChordDiagram.Space R 1` of chord diagrams of all orders modulo the four-term relations, by the
linear equivalence that sends the class of a diagram to its class. -/
theorem exists_linearEquiv_degree (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : FramedSpace R n ≃ₗ[R] Space.degree R 1 n,
      ∀ D : {D : OnCircles 1 // D.order = n},
        (e (FramedSpace.of R n D) : Space R 1) = Space.of R D.1 :=
  ⟨FramedSpace.equivDegree R n, FramedSpace.coe_equivDegree_of R n⟩

/-- Link: a combination of diagrams of order `n` is a combination of four-term combinations of
order `n` exactly when, as a combination of diagrams of all orders, it lies in the submodule
`ChordDiagram.fourTerm R 1` of the four-term relations. -/
theorem mem_framedFourTerm_iff_mapDomain (R : Type*) [CommRing R] (n : ℕ)
    (x : {D : OnCircles 1 // D.order = n} →₀ R) :
    x ∈ framedFourTerm R n ↔ Finsupp.mapDomain Subtype.val x ∈ fourTerm R 1 :=
  mem_framedFourTerm_iff R n

/-- Link: the combinations that are divided out are the four-term combinations of diagrams of
order `n` on any number of circles, `ChordDiagram.fourTermOfOrder`, for one circle. -/
theorem framedFourTerm_eq_fourTermOfOrder (R : Type*) [CommRing R] (n : ℕ) :
    framedFourTerm R n = fourTermOfOrder R 1 n :=
  _root_.ChordDiagram.framedFourTerm_eq_fourTermOfOrder R n

/-- The classes of the diagrams of order `n` span the space. -/
theorem span_range_of (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (FramedSpace.of R n)) = ⊤ :=
  FramedSpace.span_range_of R n

/-! ### Relations -/

/-- The four-term relation: the classes of the four diagrams of a configuration have alternating
sum zero. -/
theorem of_fourTerm (R : Type*) [CommRing R] (n : ℕ) (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂)
    (e₁ : D₁.1 = OnCircles.mk _ h₁) (e₂ : D₂.1 = OnCircles.mk _ h₂)
    (e₃ : D₃.1 = OnCircles.mk _ h₃) (e₄ : D₄.1 = OnCircles.mk _ h₄) :
    FramedSpace.of R n D₁ - FramedSpace.of R n D₂ + FramedSpace.of R n D₃
      - FramedSpace.of R n D₄ = 0 :=
  FramedSpace.of_sub_of_add_of_sub_of R n w a b i₁ i₂ D₁ D₂ D₃ D₄ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    e₁ e₂ e₃ e₄

/-- The first relation of order three (CDM p.98): three parallel chords, `0 0 1 2 2 1`, and
three chords side by side, `0 0 1 1 2 2`, have the same class. -/
theorem of_three_parallel (R : Type*) [CommRing R] :
    FramedSpace.of R 3 (three 2) = FramedSpace.of R 3 (three 0) := by
  apply FramedSpace.toSpace_injective R 3
  rw [FramedSpace.toSpace_of, FramedSpace.toSpace_of]
  exact Space.of_threeDiagram_two R

/-- The second relation of order three (CDM p.98): the class of three chords crossing pairwise,
`0 1 2 0 1 2`, is twice the class of `0 1 0 2 1 2` minus the class of `0 0 1 2 1 2`. -/
theorem of_triangle (R : Type*) [CommRing R] :
    FramedSpace.of R 3 (three 4)
      = (2 : ℤ) • FramedSpace.of R 3 (three 3) - FramedSpace.of R 3 (three 1) := by
  apply FramedSpace.toSpace_injective R 3
  rw [map_sub, map_zsmul, FramedSpace.toSpace_of, FramedSpace.toSpace_of,
    FramedSpace.toSpace_of]
  exact Space.of_threeDiagram_four R

/-- A relation of order four: the class of the diagram `0 1 2 3 0 1 2 3`, in which every two
chords cross, in terms of four other diagrams. -/
theorem of_four_seventeen (R : Type*) [CommRing R] :
    FramedSpace.of R 4 (four 17)
      = FramedSpace.of R 4 (four 1) - (2 : ℤ) • FramedSpace.of R 4 (four 3)
        + FramedSpace.of R 4 (four 13) + FramedSpace.of R 4 (four 15) := by
  apply FramedSpace.toSpace_injective R 4
  simp only [map_add, map_sub, map_zsmul, FramedSpace.toSpace_of]
  exact Space.of_fourDiagram_seventeen R

/-! ### Dimensions -/

/-- The space of chord diagrams of order zero has dimension one: it is spanned by the circle
without chords. -/
theorem finrank_zero : Module.finrank ℝ (FramedSpace ℝ 0) = 1 :=
  (FramedSpace.finrank_eq ℝ 0).trans (Space.finrank_degree_zero ℝ)

/-- `dim A_1^fr = 1` (CDM p.106). -/
theorem finrank_one : Module.finrank ℝ (FramedSpace ℝ 1) = 1 :=
  (FramedSpace.finrank_eq ℝ 1).trans (Space.finrank_degree_one ℝ)

/-- `dim A_2^fr = 2` (CDM p.106). -/
theorem finrank_two : Module.finrank ℝ (FramedSpace ℝ 2) = 2 :=
  (FramedSpace.finrank_eq ℝ 2).trans (Space.finrank_degree_two ℝ)

/-- `dim A_3^fr = 3` (CDM p.106). -/
theorem finrank_three : Module.finrank ℝ (FramedSpace ℝ 3) = 3 :=
  (FramedSpace.finrank_eq ℝ 3).trans (Space.finrank_degree_three ℝ)

/-- `dim A_4^fr = 6` (CDM p.106). -/
theorem finrank_four : Module.finrank ℝ (FramedSpace ℝ 4) = 6 :=
  (FramedSpace.finrank_eq ℝ 4).trans (Space.finrank_degree_four ℝ)

/-- Over any nontrivial commutative ring the space of chord diagrams of order four is free of
rank six. -/
theorem finrank_four_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (FramedSpace R 4) = 6 :=
  (FramedSpace.finrank_eq R 4).trans (Space.finrank_degree_four R)

/-- The classes of the two diagrams of order two are linearly independent: they form a basis of
`A_2^fr` (CDM p.106). -/
theorem linearIndependent_two :
    LinearIndependent ℝ fun i : Fin 2 => FramedSpace.of ℝ 2 (two i) :=
  FramedSpace.linearIndependent_of ℝ 2 two (Space.linearIndependent_twoDiagram ℝ)

/-- The classes of three of the five diagrams of order three, `0 0 1 1 2 2`, `0 0 1 2 1 2` and
`0 1 0 2 1 2`, are linearly independent: they form a basis of `A_3^fr` (CDM p.106). -/
theorem linearIndependent_three :
    LinearIndependent ℝ fun j : Fin 3 => FramedSpace.of ℝ 3 (three (threeBasisIndex j)) :=
  FramedSpace.linearIndependent_of ℝ 3 (fun j => three (threeBasisIndex j))
    (Space.linearIndependent_threeDiagram ℝ)

/-- The classes of six of the eighteen diagrams of order four are linearly independent: they
form a basis of `A_4^fr`. -/
theorem linearIndependent_four :
    LinearIndependent ℝ fun j : Fin 6 => FramedSpace.of ℝ 4 (four (fourBasisIndex j)) :=
  FramedSpace.linearIndependent_of ℝ 4 (fun j => four (fourBasisIndex j))
    (Space.linearIndependent_fourDiagram ℝ)

/-! ### What is not a relation -/

/-- The class of the diagram with one chord is not zero: the one-term relations are not
imposed. -/
theorem of_oneChord_ne_zero : FramedSpace.of ℝ 1 oneChord ≠ 0 := by
  intro h
  have h1 := congrArg (FramedSpace.toSpace ℝ 1) h
  rw [FramedSpace.toSpace_of, map_zero] at h1
  exact Space.of_ne_zero ℝ _ h1

/-- The two diagrams of order two, two chords side by side and two crossing chords, have
different classes. -/
theorem of_two_ne : FramedSpace.of ℝ 2 (two 0) ≠ FramedSpace.of ℝ 2 (two 1) := by
  intro h
  exact absurd (linearIndependent_two.injective h) (by decide)

/-- In order three the diagram `0 0 1 2 1 2`, two crossing chords and a chord aside, and the
diagram `0 1 0 2 1 2`, in which one chord crosses the two others, have different classes. -/
theorem of_three_one_ne_of_three_three :
    FramedSpace.of ℝ 3 (three 1) ≠ FramedSpace.of ℝ 3 (three 3) := by
  intro h
  exact absurd (linearIndependent_three.injective (a₁ := 1) (a₂ := 2) h) (by decide)

/-- The only four-term relation among the diagrams of order two is trivial (CDM p.106): there
is no nonzero four-term combination of order two. -/
theorem framedFourTerm_two : framedFourTerm ℝ 2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx0 : FramedSpace.mkQ ℝ 2 x = 0 := (FramedSpace.mkQ_eq_zero_iff ℝ 2).mpr hx
  have hall : ∀ D : {D : OnCircles 1 // D.order = 2}, D = two 0 ∨ D = two 1 := by
    intro D
    obtain ⟨i, hi⟩ := (OnCircles.order_eq_two_iff D.1).mp D.2
    fin_cases i
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  have hne : two 0 ≠ two 1 := fun h => of_two_ne (congrArg (FramedSpace.of ℝ 2) h)
  have hsum : x = single (two 0) (x (two 0)) + single (two 1) (x (two 1)) := by
    ext D
    rcases hall D with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add]
  rw [FramedSpace.mkQ_eq_linearCombination, hsum, map_add, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at hx0
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_two
    (fun i => x (two i)) (by rw [Fin.sum_univ_two]; exact hx0)
  rw [hsum, hli 0, hli 1, Finsupp.single_zero, Finsupp.single_zero, add_zero]

/-- In order three there is a nonzero four-term combination: the difference of three parallel
chords and three chords side by side. -/
theorem single_sub_single_mem_framedFourTerm_three :
    single (three 2) (1 : ℝ) - single (three 0) 1 ∈ framedFourTerm ℝ 3 ∧
      single (three 2) (1 : ℝ) - single (three 0) 1 ≠ 0 := by
  constructor
  · rw [← FramedSpace.mkQ_eq_zero_iff, map_sub, ← FramedSpace.of_eq_mkQ, ← FramedSpace.of_eq_mkQ,
      of_three_parallel, sub_self]
  · intro h
    have h1 := congrArg (fun f => f (three 2)) h
    have hne : three 0 ≠ three 2 := fun e =>
      absurd (threeDiagram_injective (congrArg Subtype.val e)) (by decide)
    simp only [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.zero_apply, sub_zero] at h1
    exact one_ne_zero h1

/-! ### Linear functionals -/

/-- The space of weight systems of order `n` is dual to the space of chord diagrams of order
`n` (CDM p.105): the linear functionals on the space correspond to the weight systems of order
`n`, by their values at the classes of the diagrams. -/
theorem exists_linearEquiv_dual (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : Module.Dual R (FramedSpace R n) ≃ₗ[R] weightSystem R n,
      ∀ (φ : Module.Dual R (FramedSpace R n)) (D : {D : OnCircles 1 // D.order = n}),
        (e φ).1 D = φ (FramedSpace.of R n D) :=
  ⟨FramedSpace.dualEquiv R n, FramedSpace.dualEquiv_apply R n⟩

/-- The universal property: a function on the diagrams of order `n` with values in a module
whose values at the four diagrams of every configuration have alternating sum zero is given by
exactly one linear map on the space. -/
theorem existsUnique_lift (R : Type*) [CommRing R] (n : ℕ) {M : Type*} [AddCommGroup M]
    [Module R M] (f : {D : OnCircles 1 // D.order = n} → M)
    (hf : ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ) (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
      D₁.1 = OnCircles.mk _ h₁ → D₂.1 = OnCircles.mk _ h₂ →
      D₃.1 = OnCircles.mk _ h₃ → D₄.1 = OnCircles.mk _ h₄ →
        f D₁ - f D₂ + f D₃ - f D₄ = 0) :
    ∃! φ : FramedSpace R n →ₗ[R] M, ∀ D, φ (FramedSpace.of R n D) = f D :=
  ⟨FramedSpace.lift R n f hf, FramedSpace.lift_of R n f hf,
    fun _ hψ => FramedSpace.hom_ext R n fun D => (hψ D).trans (FramedSpace.lift_of R n f hf D).symm⟩

/-- A linear functional that tells the two diagrams of order two apart: the weight system of
order two with the value `1` at two crossing chords and `0` at two chords side by side. -/
theorem exists_dual_two :
    ∃ φ : Module.Dual ℝ (FramedSpace ℝ 2),
      φ (FramedSpace.of ℝ 2 (two 0)) = 0 ∧ φ (FramedSpace.of ℝ 2 (two 1)) = 1 := by
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_cross ℝ (0 : Fin 1)
  refine ⟨ε ∘ₗ FramedSpace.toSpace ℝ 2, ?_, ?_⟩
  · rw [LinearMap.comp_apply, FramedSpace.toSpace_of]
    show ε (Space.of ℝ (OnCircles.mk (fun _ => twoCode 0) (isCode_twoCode 0))) = 0
    rw [hε, if_neg (by decide)]
  · rw [LinearMap.comp_apply, FramedSpace.toSpace_of]
    show ε (Space.of ℝ (OnCircles.mk (fun _ => twoCode 1) (isCode_twoCode 1))) = 1
    rw [hε, if_pos (by decide)]

end FramedSpaceSanity
end ChordDiagram
