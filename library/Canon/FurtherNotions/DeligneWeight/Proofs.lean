/-
Deligne's weight filtration is the weight filtration of the library.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.Truncation
import Canon.Lemmas.DeligneWeight.Total.WeightLE
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Agreement
import Canon.FurtherNotions.DeligneWeight.Statements

/-!
# Proof that the weight filtration of the library is Deligne's

The first levels of Deligne's hypercovering give the same filtration as all of them, and two
hypercoverings with finitely many levels give the same filtration, because they have a common
refinement and the maps of hypercoverings are strict for the weights.
-/

open Module Module.Grassmannian FurtherNotions FurtherNotions.DeligneWeight

namespace ComparisonTheorems.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

/-- Filtrations with the same steps are equal. -/
private theorem filtration_ext {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    {F G : IncreasingFiltration k W} (h : ∀ j, F j = G j) : F = G := by
  cases F
  cases G
  congr
  exact funext h

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i : ℕ}

/-- Deligne's filtration is that of each hypercovering with the levels `0, …, i + 1`. -/
private theorem weightFiltration_eq_of_levels (S : SmoothHypercovering X)
    (H : CompactifiedHypercovering X (i + 1)) : H.weightFiltration = S.weightFiltration i :=
  (filtration_ext (weightLE_eq H (S.truncate (i + 1)))).trans (weightFiltration_truncate S)

/-- Deligne's filtration is the intersection of those of all hypercoverings. -/
private theorem weightFiltration_eq_iInf (S : SmoothHypercovering X) :
    Grassmannian.weightFiltration M X i = S.weightFiltration i := by
  have := X.nonempty_compactifiedHypercovering (i + 1)
  refine filtration_ext fun k => Eq.trans (iInf_congr fun H => ?_) iInf_const
  exact congrArg (fun F : IncreasingFiltration ℚ _ => F k) (weightFiltration_eq_of_levels S H)

/-- **The weight filtration of the library is Deligne's**: all smooth hypercoverings of a complex
variety, with all their levels or with the first ones, give the same weight filtration.

Route: Deligne's argument. Hironaka's resolution of singularities is replaced by the weaker
`FurtherNotions.WeightFiltration.IsClosedLocus.exists_cover_crossing`; it gives the hypercoverings, and
common refinements, `FurtherNotions.DeligneWeight.exists_common_refinement`. Cohomological descent is
`CompactifiedHypercovering.exists_sub_pullback_eq` and
`CompactifiedHypercovering.mem_coboundaries_of_pullback_eq`. The logarithmic forms, filtered by the
number of poles, have the weights of `R j_* ℂ` with its canonical truncations by `logToSingular`.
Residues give the Hodge structures of the graded pieces, `logPurity`, by the lemma of `d` and `d^c`,
`FurtherNotions.WeightFiltration.IsKahler.exists_extDeriv_eq`. The lemma on two filtrations is
`FilteredComplex.HodgeFiltration.isDegenerate`. It is applied to the cones of the maps of
hypercoverings, so these maps are strict, `FilteredComplex.Hom.exists_weight_of_isDegenerate`.
Deligne's sheaves are compared with singular cochains in `DeligneWeight.weightFiltration_truncate`,
and the projective case is `FurtherNotions.weightFiltration_ofPair`. -/
theorem weightFiltration_eq_proved :
    (∀ {M : Type} [TopologicalSpace M] (X : ComplexVariety M) (i : ℕ),
      Nonempty (SmoothHypercovering X) ∧ Nonempty (CompactifiedHypercovering X (i + 1)) ∧
      ∀ S : SmoothHypercovering X,
        (∀ H : CompactifiedHypercovering X (i + 1), H.weightFiltration = S.weightFiltration i) ∧
        Grassmannian.weightFiltration M X i = S.weightFiltration i) ∧
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
        {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z),
      letI := Grassmannian.classicalTopology ℂ V a
      letI := Grassmannian.classicalTopology ℂ V b
      ∀ (S : SmoothHypercovering (ComplexVariety.ofPair hZ)) (i k : ℕ),
        S.weightFiltration i k =
          ⨅ (r : ℕ) (_ : r ≤ i - k) (D : SmoothTruncation Z r), pullbackKernel D i := by
  refine ⟨fun X i => ⟨nonempty_smoothHypercovering X, X.nonempty_compactifiedHypercovering (i + 1),
    fun S => ⟨weightFiltration_eq_of_levels S, weightFiltration_eq_iInf S⟩⟩, fun hZ S i k => ?_⟩
  rw [← weightFiltration_eq_iInf]
  exact congrArg (fun F : IncreasingFiltration ℚ _ => F k) (weightFiltration_ofPair hZ i)

end ComparisonTheorems.DeligneWeight
