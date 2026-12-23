/-
Proof that Lie algebra weight systems on the combinatorial integral give Reshetikhin–Turaev
invariants.
-/
import Canon.Kontsevich.Combinatorial.ReshetikhinTuraev.Statements
import Canon.Lemmas.ChordDiagram.LieWeightReindex
import Canon.Lemmas.Kontsevich.ClosedBraid.KillingValue
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.FramingLift
import Canon.Lemmas.QuantumInvariant.KillingLinkValueIff

/-!
# Lie algebra weight systems give Reshetikhin–Turaev invariants: proof

* `Kontsevich.ParenthesizedDiagram.lieWeightSeries_normalizedCombinatorialIntegral_div_eq_proved`.
-/

open scoped Manifold

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kontsevich.ParenthesizedDiagram

/-- For any Drinfeld associator the normalised integral of a diagram of a framed link is the
framed Kontsevich integral of the link. -/
theorem Presents.normalized_associatorOfSeries_eq {m : ℕ} {D : ParenthesizedDiagram m}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hD : D.Presents L)
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldSeries φ) :
    D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ) =
      framedLinkIntegral L :=
  hD.normalized_eq_framedLinkIntegral (StrandChord.isAssociator_evalChords hφ)
    (StrandChord.CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one)
    (StrandChord.CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike)

/-- **Lie algebra weight systems on `Ẑ` give the Reshetikhin–Turaev invariants**, proved.

Route: the source compares the weights of the elementary tangles with Drinfeld's quasi-Hopf
algebra and then twists it to the quantum group. Here the comparison is made for closed braids and
for any Drinfeld associator `φ`, as the normalised integral is the framed Kontsevich integral for
every Drinfeld associator, even or not (`Presents.normalized_associatorOfSeries_eq`). Its weight
on a closed braid is the trace, for the word read backwards, of the operators of `φ` times the
coproduct of the inverse zigzag: turning all strands exchanges `φ` and `φ(-A, -B)`, and the weight
system does not see the reversal of all circles, by the automorphism of `g` that gives the dual
characters (`Kontsevich.lieWeightSystem_framedLinkIntegral_eq_trace`). A twist carries the quantum
group to `U(g)⟦h⟧` with the associator of `φ`, and the inverse zigzag and the balanced element
have the same traces (`Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue`).
The value of the ribbon functor on a closed braid is the trace of its word in the quantum group
(`QuantumInvariant.isKillingLinkValue_iff_isKillingWordValue`).
Of the results that the source cites, Bar-Natan's, that weights satisfy the four-term relation, is
`ChordDiagram.lieStateSum_fourTerm`; the two of Drinfeld are
`Associator.IsDrinfeldAssociator.isAlgAssociator_eval`, the quasi-Hopf structure on `U(g)⟦h⟧`, and
`QuantumGroup.UhB.exists_isTwistPackageOp_killingParameter`, the twist; the link invariants of
ribbon quasi-Hopf algebras (Altschuler and Coste) are not used. So `W (Ẑ L)` is each value `x`
itself, the constant terms for the unknot are `dim V`
(`QuantumInvariant.IsKillingWordValue.constantCoeff_coeff_one`), and the quotients agree. -/
theorem lieWeightSeries_normalizedCombinatorialIntegral_div_eq_proved
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Nontrivial V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ g)
    (hb : ∀ i j, killingForm ℂ g (b i) (b j) = if i = j then 1 else 0)
    (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), Associator.IsDrinfeldSeries φ) ∧
      (∃ D : ParenthesizedDiagram m, D.Presents L) ∧
      (∃ E : ParenthesizedDiagram 1, E.Presents ⟨Knot.unknot, fun _ => 0⟩) ∧
      (∃ x, QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V) L.toSphere x) ∧
      (∃ y, QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V)
        ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ y) ∧
      ∀ φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), Associator.IsDrinfeldSeries φ →
        (∀ φ' : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
          Associator.IsDrinfeldSeries φ' →
          ∀ D D' : ParenthesizedDiagram m, D.Presents L → D'.Presents L →
            D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ) =
              D'.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ')) ∧
        ∀ (D : ParenthesizedDiagram m) (E : ParenthesizedDiagram 1) (x y : PowerSeries ℂ),
          D.Presents L → E.Presents ⟨Knot.unknot, fun _ => 0⟩ →
          QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V) L.toSphere x →
          QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V)
              ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ y →
            PowerSeries.constantCoeff
                (ChordDiagram.lieWeightSeries (killingForm ℂ g)
                  (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) 1
                  (E.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ))) =
                (Module.finrank ℂ V : ℂ) ∧
              PowerSeries.constantCoeff y = (Module.finrank ℂ V : ℂ) ∧
              ChordDiagram.lieWeightSeries (killingForm ℂ g)
                    (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) m
                    (D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ)) *
                  (ChordDiagram.lieWeightSeries (killingForm ℂ g)
                    (LieModule.traceForm_lieInvariant ℂ g g) b hb (LieModule.toEnd ℂ g V) 1
                    (E.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ)))⁻¹ =
                x * y⁻¹ := by
  refine ⟨Associator.exists_isDrinfeldAssociator_one, exists_presents L, exists_presents _,
    (QuantumInvariant.IsKillingLinkValue.existsUnique _ _).exists,
    (QuantumInvariant.IsKillingLinkValue.existsUnique _ _).exists,
    fun φ hφ => ⟨fun ψ hψ D D' hD hD' => ?_, fun D E x y hD hE hx hy => ?_⟩⟩
  · rw [hD.normalized_associatorOfSeries_eq hφ, hD'.normalized_associatorOfSeries_eq hψ]
  set ε := Fintype.equivFin ι
  have hb' : ∀ i j, killingForm ℂ g (b.reindex ε i) (b.reindex ε j) = if i = j then 1 else 0 :=
    fun i j => by simp only [Module.Basis.reindex_apply, hb, EmbeddingLike.apply_eq_iff_eq]
  have key : ∀ {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
      {D : ParenthesizedDiagram k} {x : PowerSeries ℂ}, D.Presents L →
      QuantumInvariant.IsKillingLinkValue (LieModule.toEnd ℂ g V) L.toSphere x →
      ChordDiagram.lieWeightSeries (killingForm ℂ g) (LieModule.traceForm_lieInvariant ℂ g g) b hb
        (LieModule.toEnd ℂ g V) k
        (D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ)) = x :=
    fun hD hx => by
    rw [hD.normalized_associatorOfSeries_eq hφ,
      ← ChordDiagram.lieWeightSeries_reindex _ _ b hb ε hb']
    exact Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue (b.reindex ε) hb'
      _ _ (QuantumInvariant.isKillingLinkValue_iff_isKillingWordValue.1 hx)
  have hWD := key hD hx
  have hWE := key (L := ⟨Knot.unknot, fun _ => 0⟩) hE hy
  have hy0 : PowerSeries.constantCoeff y = (Module.finrank ℂ V : ℂ) := by
    simpa using (QuantumInvariant.IsKillingWordValue.constantCoeff_coeff_one _
      (QuantumInvariant.isKillingLinkValue_iff_isKillingWordValue.1 hy) (b.reindex ε)
      (b.reindex ε) hb').1
  rw [hWD, hWE]
  exact ⟨hy0, hy0, rfl⟩

end Kontsevich.ParenthesizedDiagram

end
