/-
The groups of concordance classes of field theories of dimension 0|1: the proof.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Topological
import Canon.FurtherTheorems.StolzTeichner.Statements

/-!
# The groups of concordance classes of `0|1`-dimensional field theories: proof

Both isomorphisms send a theory to the class of its closed form, in the degrees of one parity for
Euclidean theories and in one degree for topological ones.
-/

open CategoryTheory DirectSum Supermanifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {m n : ℤ}
  {S : Supermanifold.{u}}

/-- The value of a sum of theories on a connected family. -/
theorem sum_onPath (Φ Ψ : EuclideanFieldTheory n I X) (P : OddPath I X S) :
    (sum Φ Ψ).onPath P = Φ.onPath P + Ψ.onPath P :=
  (Φ.exists_onPath_eq_add Ψ).choose_spec P

/-- The value of a tensor product of theories on a connected family. -/
theorem tensorProduct_onPath (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X)
    (P : OddPath I X S) : (tensorProduct Φ Ψ).onPath P = Φ.onPath P * Ψ.onPath P :=
  (Φ.exists_onPath_eq_mul Ψ).choose_spec P

/-- **Concordance classes of field theories are de Rham cohomology, with sums and products**
(Hohnhold, Kreck, Stolz and Teichner).

Route: the survey cites the proof and says in the untwisted case what it rests on: a theory is a
closed form, and closed forms are concordant if and only if they are cohomologous. Here a theory has
the class `FurtherTheorems.StolzTeichner.theoryClass` of its form in the degrees in question, every
class occurs (`FurtherTheorems.StolzTeichner.exists_theoryClass_eq`), and concordance is equality of
classes (`FurtherTheorems.StolzTeichner.exists_concordance_iff`, from the homotopy formula). That
topological theories of degree `n` are the closed `n`-forms is
`FurtherTheorems.StolzTeichner.closedPart_eq_zero_of_topological` and
`FurtherTheorems.StolzTeichner.exists_topologicalTheory`, from the effect of a dilation on monomials;
the source reads it off the action of all diffeomorphisms of the odd line. The groups and products
are compared by `FurtherTheorems.StolzTeichner.theoryClass_eq_add` and
`FurtherTheorems.StolzTeichner.theoryClass_eq_cup`. -/
theorem exists_addCommGroup_addEquiv_cup_proved
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] :
    (∃ _ : ∀ n : ℤ, AddCommGroup
        (Quot (EuclideanFieldTheory.IsConcordant (n := n) (I := I) (X := X))),
      (∀ (n : ℤ) (Φ Ψ : EuclideanFieldTheory n I X),
        (Quot.mk _ Φ + Quot.mk _ Ψ : Quot (EuclideanFieldTheory.IsConcordant (n := n))) =
          Quot.mk _ (sum Φ Ψ)) ∧
      ∃ e : ∀ n : ℤ, Quot (EuclideanFieldTheory.IsConcordant (n := n) (I := I) (X := X)) ≃+
          ⨁ q : {q : ℕ // Even ((q : ℤ) - n)}, Manifold.deRhamCohomology I X q,
        ∀ (m n : ℤ) (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X),
          e (m + n) (Quot.mk _ (tensorProduct Φ Ψ)) =
            DeRhamCup.cup I X (fun p q hp hq => by
              push_cast; rw [add_sub_add_comm]; exact hp.add hq)
              (e m (Quot.mk _ Φ)) (e n (Quot.mk _ Ψ))) ∧
    ∃ _ : ∀ n : ℤ, AddCommGroup (Quot (TopologicalTheory.IsConcordant (n := n) (I := I) (X := X))),
      (∀ (n : ℤ) (Φ Ψ : TopologicalTheory n I X), ∃ Θ : TopologicalTheory n I X,
        Θ.toEuclideanFieldTheory = sum Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory ∧
          (Quot.mk _ Φ + Quot.mk _ Ψ : Quot (TopologicalTheory.IsConcordant (n := n))) =
            Quot.mk _ Θ) ∧
      ∃ e : ∀ n : ℤ, Quot (TopologicalTheory.IsConcordant (n := n) (I := I) (X := X)) ≃+
          ⨁ q : {q : ℕ // (q : ℤ) = n}, Manifold.deRhamCohomology I X q,
        ∀ (m n : ℤ) (Φ : TopologicalTheory m I X) (Ψ : TopologicalTheory n I X),
          ∃ Θ : TopologicalTheory (m + n) I X,
            Θ.toEuclideanFieldTheory =
              tensorProduct Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory ∧
            e (m + n) (Quot.mk _ Θ) = DeRhamCup.cup I X (fun p q hp hq => by push_cast; rw [hp, hq])
              (e m (Quot.mk _ Φ)) (e n (Quot.mk _ Ψ)) := by
  constructor
  · have hs : ∀ (n : ℤ) (Φ : EuclideanFieldTheory n I X) (q : ℕ), ¬Even ((q : ℤ) - n) →
        Φ.closedPart q = 0 := fun n Φ q => closedPart_eq_zero_of_not_even Φ
    have hr : ∀ (n : ℤ) (Φ Ψ : EuclideanFieldTheory n I X), Φ.IsConcordant Ψ ↔
        theoryClass (fun q : ℕ => Even ((q : ℤ) - n)) Φ = theoryClass _ Ψ := fun n Φ Ψ => by
      rw [← exists_concordance_iff (fun _ h => h) (hs n Φ) (hs n Ψ)]
      exact ⟨fun ⟨Θ, h⟩ => ⟨Θ, fun q => closedPart_eq_zero_of_not_even Θ, h⟩,
        fun ⟨Θ, _, h⟩ => ⟨Θ, h⟩⟩
    have hc : ∀ n : ℤ, Function.Surjective (theoryClass (n := n) (I := I) (X := X)
        fun q : ℕ => Even ((q : ℤ) - n)) := fun n c =>
      (exists_theoryClass_eq (n := n) (fun _ h => h) c).imp fun _ h => h.2
    let e := fun n => (Quot.congrRight (hr n)).trans (Setoid.quotientKerEquivOfSurjective _ (hc n))
    refine ⟨fun n => (e n).addCommGroup, fun n Φ Ψ => (e n).injective ?_,
      fun n => (e n).addEquiv, fun m n Φ Ψ => ?_⟩
    · exact ((e n).apply_symm_apply _).trans (theoryClass_eq_add (sum_onPath Φ Ψ)).symm
    · exact theoryClass_eq_cup (tensorProduct_onPath Φ Ψ) _ (hs m Φ) (hs n Ψ)
  · have hs : ∀ (n : ℤ) (Φ : TopologicalTheory n I X) (q : ℕ), ¬(q : ℤ) = n →
        Φ.toEuclideanFieldTheory.closedPart q = 0 := fun n Φ => closedPart_eq_zero_of_topological Φ
    have hP : ∀ (n : ℤ) (q : ℕ), (q : ℤ) = n → Even ((q : ℤ) - n) := fun n q h => by
      rw [h, sub_self]
      exact Even.zero
    have hr : ∀ (n : ℤ) (Φ Ψ : TopologicalTheory n I X), Φ.IsConcordant Ψ ↔
        theoryClass (fun q : ℕ => (q : ℤ) = n) Φ.toEuclideanFieldTheory =
          theoryClass _ Ψ.toEuclideanFieldTheory := fun n Φ Ψ => by
      rw [← exists_concordance_iff (hP n) (hs n Φ) (hs n Ψ)]
      refine ⟨fun ⟨Θ, h⟩ => ⟨Θ.toEuclideanFieldTheory, closedPart_eq_zero_of_topological Θ, h⟩, ?_⟩
      rintro ⟨Θ, h, h'⟩
      obtain ⟨Θ, rfl⟩ := exists_topologicalTheory Θ h
      exact ⟨Θ, h'⟩
    have hc : ∀ n : ℤ, Function.Surjective fun Φ : TopologicalTheory n I X =>
        theoryClass (fun q : ℕ => (q : ℤ) = n) Φ.toEuclideanFieldTheory := fun n c => by
      obtain ⟨Φ, h, rfl⟩ := exists_theoryClass_eq (hP n) c
      obtain ⟨Φ, rfl⟩ := exists_topologicalTheory Φ h
      exact ⟨Φ, rfl⟩
    let e := fun n => (Quot.congrRight (hr n)).trans (Setoid.quotientKerEquivOfSurjective _ (hc n))
    refine ⟨fun n => (e n).addCommGroup, fun n Φ Ψ => ?_, fun n => (e n).addEquiv,
      fun m n Φ Ψ => ?_⟩
    · obtain ⟨Θ, hΘ⟩ := exists_topologicalTheory
        (sum Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory) fun q hq => by
          rw [closedPart_eq_add (sum_onPath _ _), hs n Φ q hq, hs n Ψ q hq, add_zero]
      have h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
          Θ.toEuclideanFieldTheory.onPath P = Φ.toEuclideanFieldTheory.onPath P +
            Ψ.toEuclideanFieldTheory.onPath P := hΘ ▸ sum_onPath _ _
      exact ⟨Θ, hΘ, (e n).injective (((e n).apply_symm_apply _).trans (theoryClass_eq_add h).symm)⟩
    · obtain ⟨Θ, hΘ⟩ := exists_topologicalTheory
        (tensorProduct Φ.toEuclideanFieldTheory Ψ.toEuclideanFieldTheory) fun r hr =>
          closedPart_eq_zero_of_mul (tensorProduct_onPath _ _) fun p q hpq => by
            by_cases hp : (p : ℤ) = m
            · exact Or.inr (hs n Ψ q fun hq => hr (by rw [← hpq, Nat.cast_add, hp, hq]))
            · exact Or.inl (hs m Φ p hp)
      have h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
          Θ.toEuclideanFieldTheory.onPath P = Φ.toEuclideanFieldTheory.onPath P *
            Ψ.toEuclideanFieldTheory.onPath P := hΘ ▸ tensorProduct_onPath _ _
      exact ⟨Θ, hΘ, theoryClass_eq_cup h _ (hs m Φ) (hs n Ψ)⟩

end FurtherTheorems.StolzTeichner
