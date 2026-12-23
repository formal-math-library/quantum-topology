import Canon.Braid.KohnoLie.Statements
import Canon.Lemmas.Braid.Magnus.LowerCentralGraded
import Canon.Lemmas.Braid.PureGenerators

/-!
# Kohno's theorem on the lower central series of the pure braid group: proof

The classes of the braids `A i j` satisfy the infinitesimal pure braid relations, and the leading
terms of the Magnus expansion give the inverse map.
-/

namespace Braid.PureBraidGroup

open ChordDiagram Group

/-- **Kohno's theorem on the rational associated graded Lie algebra of the pure braid group.** The
braids `A_ij` generate the pure braid group, and its rational graded Lie algebra of the lower
central series is the Drinfeld–Kohno Lie algebra, `t_ij` going to the class of `A_ij`.

Route: pure braids are combed (`Braid.combing`), so the `A_ij` generate
(`Braid.PureBraidGroup.closure_A_of_lt`). The product is almost direct
(`Braid.single_pureArtin_sub_single_mem_augPow_two`), so the powers of the augmentation ideal are
products (`GroupAlgebra.augPow_le_fil`). Hence the Magnus expansion of combed braids respects
degrees (`Braid.magnusLin_mem_degreeGE`), and its leading terms invert the map from horizontal chord
diagrams to the graded group ring (`Braid.grLeading_canonical`), the associative form of the book.
Departure: the book only alludes to the Lie form. Here the Drinfeld–Kohno Lie algebra embeds into
the diagrams (`ChordDiagram.DrinfeldKohnoLieAlgebra.toChords_injective`), where the leading terms of
the lower central series invert `t_ij ↦ A_ij` (`Braid.exists_lieEquiv_of_classes`). -/
theorem exists_lieEquiv_lowerCentralGraded_proved (n : ℕ) :
    Subgroup.closure {g : BraidGroup n | ∃ i j : Fin n, i < j ∧ g = A i j} = PureBraidGroup n ∧
    ∃ e : DrinfeldKohnoLieAlgebra ℚ n ≃ₗ⁅ℚ⁆ LowerCentralGraded ℚ (PureBraidGroup n),
      (∀ k : ℕ+, (DrinfeldKohnoLieAlgebra.gradedPart ℚ n k).map e.toLieHom.toLinearMap =
        LowerCentralGraded.degreePart ℚ (PureBraidGroup n) k) ∧
      ∀ (i j : Fin n) (hij : i < j), ∃ hA : A i j ∈ PureBraidGroup n,
        e (DrinfeldKohnoLieAlgebra.gen ℚ i j hij.ne) =
          LowerCentralGraded.classOf ℚ 1 (⟨A i j, hA⟩ : PureBraidGroup n)
            (Subgroup.mem_top (⟨A i j, hA⟩ : PureBraidGroup n)) := by
  obtain ⟨e, hdeg, hgen⟩ := exists_lieEquiv_lowerCentralGradedAux ℚ n
  exact ⟨closure_A_of_lt n, e, hdeg, fun i j hij => ⟨A_mem i j, hgen i j hij.ne⟩⟩

end Braid.PureBraidGroup
