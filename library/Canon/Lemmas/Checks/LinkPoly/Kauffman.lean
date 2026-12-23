import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman polynomial exists, is unique, and takes its known value on the figure-eight knot

The library states the relations of the two-variable Kauffman polynomial for a function on
diagrams.  In the source they define a polynomial in `a` and `z`, whose values on small knots are
listed in a table.  This file proves that over the Laurent polynomials in `a` and `z` there is such
a function, that its values are determined, and that the value on the figure-eight knot is that of
the table.  The computation uses the relation at a crossing of both trefoils' kind, the second
Reidemeister move and curls of both signs.

* `exists_kauffmanF`: existence and uniqueness over the Laurent polynomials in `a` and `z`.
* `lambda_figureEight`: the invariant of regular isotopy on the standard diagram of the figure-eight
  knot.
* `kauffmanF_figureEight`: the Kauffman polynomial of the figure-eight knot.
-/

open Diagram LaurentPolynomial LinkPoly LinkPoly.KauffmanWitness

namespace Checks.LinkPoly

/-- **The Kauffman polynomial.**  Over the Laurent polynomials in `z` with coefficients in the
Laurent polynomials in a further variable, and for every unit `a` of this ring, such as the further
variable, there is a function on unoriented diagrams with the relations of Kauffman's invariant of
regular isotopy, and a function on oriented diagrams that is the Kauffman polynomial.  On the
diagrams with at least one component, their values are determined. -/
theorem exists_kauffmanF (a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) :
    (∃ Λ : PD → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanLambda a (T 1) Λ ∧
      ∀ Λ', IsKauffmanLambda a (T 1) Λ' → ∀ D : PD, 0 < D.numCrossings + D.loops → Λ' D = Λ D) ∧
    ∃ F : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹], IsKauffmanF a (T 1) F ∧
      ∀ F', IsKauffmanF a (T 1) F' → ∀ X : Σ D : PD, D.Orientation,
        0 < X.1.numCrossings + X.1.loops → F' X = F X := by
  have hz : IsLeftRegular (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) := (isUnit_T 1).isRegular.left
  have hT : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-1) = 1 := by
    rw [← T_add]
    simp
  have hδ : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * ((T (-1) *
      ((a : ℤ[T;T⁻¹][T;T⁻¹]) + ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) - 1) + 1) =
      (a : ℤ[T;T⁻¹][T;T⁻¹]) + ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
    rw [sub_add_cancel, ← mul_assoc, hT, one_mul]
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda a (T 1) _ hδ
  obtain ⟨F, hF⟩ := exists_isKauffmanF a (T 1) _ hδ
  exact ⟨⟨Λ, hΛ, fun Λ' h D hD => h.eq_of_isPlanar hz hΛ D D.isPlanar hD⟩,
    F, hF, fun F' h X hX => h.eq_of_isPlanar hz hF X.1 X.2 X.1.isPlanar hX⟩

/-- The standard diagram of the right-handed trefoil. -/
def trefoilRight : PD :=
  ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge, Example.trefoilEdge_ne,
    PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the figure-eight knot. -/
def figureEight : PD :=
  ⟨4, Example.figureEightEdge, Example.figureEightEdge_edge, Example.figureEightEdge_ne,
    PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- Changing the first crossing of the right-handed trefoil gives the diagram of the unknot with
one positive crossing with one strand pushed over another. -/
theorem addsBigon_kink_trefoilRight_crossingChange :
    PD.AddsBigon kink (trefoilRight.crossingChange (0 : Fin 3)) := by
  refine ⟨(⟨0, by decide⟩, 0), (⟨1, by decide⟩, 2), ?_, ?_, ?_, ?_, fun _ => ⟨2, by decide⟩,
    fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `A`-smoothing of the first crossing of the right-handed trefoil is the Hopf link. -/
theorem iso_hopf_trefoilRight_resolve_false :
    hopf.Iso (trefoilRight.resolve (0 : Fin 3) false) := by
  refine ⟨?_, Equiv.refl (Fin 2), ![3, 1], ?_, ?_⟩ <;> decide

/-- The `B`-smoothing of the first crossing of the right-handed trefoil is the diagram of the unknot
with one negative crossing with a second negative curl added. -/
theorem addsCurl_kinkNeg_trefoilRight_resolve_true :
    PD.AddsCurl false kinkNeg (trefoilRight.resolve (0 : Fin 3) true) := by
  refine ⟨(⟨0, by decide⟩, 2), ?_, ?_, fun _ => ⟨1, by decide⟩, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- Changing the first crossing of the figure-eight knot gives the diagram of the unknot with two
negative curls with one strand pushed over another. -/
theorem addsBigon_figureEight_crossingChange :
    PD.AddsBigon (trefoilRight.resolve (0 : Fin 3) true)
      (figureEight.crossingChange (0 : Fin 4)) := by
  refine ⟨(⟨0, by decide⟩, 2), (⟨1, by decide⟩, 2), ?_, ?_, ?_, ?_,
    fun x => if x.1 = 0 then ⟨3, by decide⟩ else ⟨2, by decide⟩,
    fun x => if x.1 = 0 then 1 else 3, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `A`-smoothing of the first crossing of the figure-eight knot is the Hopf link with a
positive curl added. -/
theorem addsCurl_hopf_figureEight_resolve_false :
    PD.AddsCurl true hopf (figureEight.resolve (0 : Fin 4) false) := by
  refine ⟨(⟨0, by decide⟩, 2), ?_, ?_, fun x => if x.1 = 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩,
    fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `B`-smoothing of the first crossing of the figure-eight knot is the right-handed
trefoil. -/
theorem iso_trefoilRight_figureEight_resolve_true :
    trefoilRight.Iso (figureEight.resolve (0 : Fin 4) true) := by
  refine ⟨?_, Equiv.refl (Fin 3), ![1, 1, 3], ?_, ?_⟩ <;> decide

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- The relation at one crossing of the right-handed trefoil and at one crossing of the figure-eight
knot: both reduce Kauffman's invariant of regular isotopy to its value on the Hopf link. -/
theorem lambda_skein {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ trefoilRight + a = z * (Λ hopf + ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R)) ∧
      Λ figureEight + ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) = z * (a * Λ hopf + Λ trefoilRight) := by
  obtain ⟨hinv, hone, hpos, hneg, hrel⟩ := isKauffmanLambda_iff.1 h
  have hU : Λ unknot = 1 := hone unknot rfl rfl
  have hk : Λ kink = a := by rw [hpos unknot kink addsCurl_unknot_kink, hU, mul_one]
  have hkn : Λ kinkNeg = ((a⁻¹ : Rˣ) : R) := by
    rw [hneg unknot kinkNeg addsCurl_unknot_kinkNeg, hU, mul_one]
  have hc := hneg _ _ addsCurl_kinkNeg_trefoilRight_resolve_true
  rw [hkn] at hc
  constructor
  · have hq := hrel trefoilRight _ _ _ ⟨(0 : Fin 3), rfl, rfl, rfl⟩
    rwa [← hinv kink _ (Or.inr (Or.inl
        ⟨Or.inl addsBigon_kink_trefoilRight_crossingChange, PD.sameGenus _ _⟩)), hk, hc,
      ← hinv hopf _ (Or.inl iso_hopf_trefoilRight_resolve_false)] at hq
  · have hq := hrel figureEight _ _ _ ⟨(0 : Fin 4), rfl, rfl, rfl⟩
    rwa [← hinv _ _ (Or.inr (Or.inl
        ⟨Or.inl addsBigon_figureEight_crossingChange, PD.sameGenus _ _⟩)), hc,
      hpos hopf _ addsCurl_hopf_figureEight_resolve_false,
      ← hinv trefoilRight _ (Or.inl iso_trefoilRight_figureEight_resolve_true)] at hq

/-- Kauffman's invariant of regular isotopy on the standard diagram of the figure-eight knot. -/
theorem lambda_figureEight {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    Λ figureEight = (-((a⁻¹ : Rˣ) : R) ^ 2 - 1 - (a : R) ^ 2) + (-((a⁻¹ : Rˣ) : R) - a) * z +
      (((a⁻¹ : Rˣ) : R) ^ 2 + 2 + (a : R) ^ 2) * z ^ 2 + (((a⁻¹ : Rˣ) : R) + a) * z ^ 3 := by
  obtain ⟨h1, h2⟩ := lambda_skein h
  obtain ⟨hinv, hone, hpos, hneg, hrel⟩ := isKauffmanLambda_iff.1 h
  obtain ⟨-, -, h3, h4, -⟩ := skein_values Λ (a : R) ((a⁻¹ : Rˣ) : R) z 1
    (fun D D' _ _ => hinv D D') hone (fun D D' _ _ => hpos D D') (fun D D' _ _ => hneg D D')
    fun Dp Dm D0 Di _ _ _ _ hq => by simpa using hrel Dp Dm D0 Di hq
  have hab : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  linear_combination h2 + z * h1 + ((a : R) + z) * (z * h4 - h3) + (z ^ 2 - 1) * hab

/-- The standard diagram of the figure-eight knot has writhe `0`, whichever way it is oriented. -/
theorem writhe_figureEight (o : figureEight.Orientation) : figureEight.writhe o = 0 := by
  -- from a dart one passes along an arc and then straight across a crossing
  have hstep : ∀ d, o.out (figureEight.opp (figureEight.edge d)) = o.out d := fun d => by
    rw [o.out_opp, o.out_edge, Bool.not_not]
  let c : Fin 4 → figureEight.Crossing := id
  have e1 : figureEight.opp (figureEight.edge (c 0, 2)) = (c 1, 1) := by decide
  have e5 : figureEight.opp (figureEight.edge (c 1, 2)) = (c 0, 1) := by decide
  have h1 : o.out (c 1, 1) = !o.out (c 0, 0) := by
    rw [← e1, hstep]
    exact o.out_opp (c 0, 0)
  have h2 : o.out (c 2, 2) = !o.out (c 0, 0) := (hstep (c 1, 1)).trans h1
  have h3 : o.out (c 3, 3) = !o.out (c 0, 0) := (hstep (c 2, 2)).trans h2
  have h4 : o.out (c 1, 2) = !o.out (c 0, 0) := (hstep (c 3, 3)).trans h3
  have h5 : o.out (c 0, 1) = !o.out (c 0, 0) := by rw [← e5, hstep, h4]
  have h6 : o.out (c 3, 2) = !o.out (c 0, 0) := (hstep (c 0, 1)).trans h5
  have k1 : o.out (c 1, 0) = o.out (c 0, 0) := by
    rw [← Bool.not_not (o.out (c 0, 0)), ← h4]
    exact o.out_opp (c 1, 2)
  have k2 : o.out (c 2, 0) = o.out (c 0, 0) := by
    rw [← Bool.not_not (o.out (c 0, 0)), ← h2]
    exact o.out_opp (c 2, 2)
  have k3 : o.out (c 3, 0) = o.out (c 0, 0) := by
    rw [← Bool.not_not (o.out (c 0, 0)), ← h6]
    exact o.out_opp (c 3, 2)
  have k4 : o.out (c 3, 1) = o.out (c 0, 0) := by
    rw [← Bool.not_not (o.out (c 0, 0)), ← h3]
    exact o.out_opp (c 3, 3)
  have k5 : o.out (c 2, 1) = o.out (c 0, 0) := by
    rw [← Bool.not_not (o.out (c 0, 0)), ← h6]
    exact o.out_edge (c 3, 2)
  have hodd : ∀ i, figureEight.oddOver (c i) = true := fun i => rfl
  have hw : figureEight.writhe o = figureEight.sign o (c 0) + figureEight.sign o (c 1) +
      figureEight.sign o (c 2) + figureEight.sign o (c 3) := Fin.sum_univ_four _
  rw [hw]
  unfold PD.sign
  rw [h5, k1, h1, k2, k5, k3, k4, hodd, hodd, hodd, hodd]
  cases o.out (c 0, 0) <;> rfl

/-- **The Kauffman polynomial of the figure-eight knot** is
`(-a⁻² - 1 - a ^ 2) + (-a⁻¹ - a) z + (a⁻² + 2 + a ^ 2) z ^ 2 + (a⁻¹ + a) z ^ 3`. -/
theorem kauffmanF_figureEight {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F)
    (o : figureEight.Orientation) :
    F ⟨figureEight, o⟩ =
      (-((a⁻¹ : Rˣ) : R) ^ 2 - 1 - (a : R) ^ 2) + (-((a⁻¹ : Rˣ) : R) - a) * z +
        (((a⁻¹ : Rˣ) : R) ^ 2 + 2 + (a : R) ^ 2) * z ^ 2 + (((a⁻¹ : Rˣ) : R) + a) * z ^ 3 := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  rw [hF figureEight o, writhe_figureEight, lambda_figureEight hΛ]
  simp

end Checks.LinkPoly
