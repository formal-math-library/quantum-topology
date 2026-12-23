import Canon.Lemmas.ClassicalLanglands.Koszul.Total
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.SumComplex

/-!
# The total Koszul complex on the direct sum of a complex

The direct sum of an unbounded complex of modules is graded.  So commuting elements of the ring have
a graded total complex on it.

## Main definitions and results

* `Koszul.sumDelta`, `Koszul.sumOp`, `Koszul.sumProj`: the direct sum of a complex, its operators
  and its grading.
* `Koszul.isTotallyExactAt_iff_forall_mem_range`: exactness in one total degree in terms of the
  cochains of this degree.
-/

noncomputable section

universe u

open CategoryTheory CochainComplex
open SatakeTheory.CoarseFunctor.Detect

namespace Koszul

variable {D : Type u} [Ring D] (K : CochainComplex (ModuleCat.{u} D) ℤ) {n : ℕ} (v : Fin n → D)

/-- The differential of the direct sum of a complex. -/
abbrev sumDelta : Module.End ℤ (sumObj K) :=
  (sumDiff K).hom.toAddMonoidHom.toIntLinearMap

/-- The projections of the direct sum of a complex to its terms. -/
def sumProj (j : ℤ) : Module.End ℤ (sumObj K) :=
  (sumπ K j ≫ sumι K j).hom.toAddMonoidHom.toIntLinearMap

/-- The action of elements on the direct sum of a complex. -/
abbrev sumOp (i : Fin n) : Module.End ℤ (sumObj K) :=
  Module.toModuleEnd ℤ (sumObj K) (v i)

theorem isGrading_sumProj : IsGrading (sumDelta K) (sumOp K v) (sumProj K) where
  proj_proj j x := by
    have h : (sumπ K j ≫ sumι K j) ≫ sumπ K j ≫ sumι K j = sumπ K j ≫ sumι K j := by
      rw [Category.assoc, sumι_sumπ_assoc]
    exact congr($h x)
  proj_op j i x := map_smul (sumπ K j ≫ sumι K j).hom (v i) x
  proj_diff j x := by
    have h : sumDiff K ≫ sumπ K (j + 1) ≫ sumι K (j + 1) =
        (sumπ K j ≫ sumι K j) ≫ sumDiff K := by
      rw [← Category.assoc, sumDiff_sumπ K rfl, Category.assoc, sumι_sumDiff K rfl,
        Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
    exact congr($h x)

/-- Exactness in one total degree in terms of the cochains of this degree. -/
theorem isTotallyExactAt_iff_forall_mem_range (m : ℤ) :
    IsTotallyExactAt (sumDelta K) (sumOp K v) (sumProj K) .univ m ↔
      ∀ b : Finset (Fin n) → sumObj K, (∀ t, b t ∈ LinearMap.range (sumι K (m - t.card)).hom) →
        (∀ t, total (sumDelta K) (sumOp K v) b t = 0) →
        ∃ c : Finset (Fin n) → sumObj K,
          (∀ t, c t ∈ LinearMap.range (sumι K (m - 1 - t.card)).hom) ∧
          ∀ t, total (sumDelta K) (sumOp K v) c t = b t := by
  have hK := isGrading_sumProj K v
  constructor
  · intro h b hb hb0
    obtain ⟨c, hc⟩ := h b fun t _ => hb0 t
    refine ⟨totalPart (sumProj K) (m - 1) c, fun t => ⟨_, rfl⟩, fun t => ?_⟩
    obtain ⟨y, hy⟩ := hb t
    rw [hK.total_totalPart, sub_add_cancel, totalPart_apply, hc t t.subset_univ, totalPart_apply,
      hK.proj_proj, ← hy]
    exact congrArg (sumι K _) congr($(sumι_sumπ K _) y)
  · intro h a ha
    obtain ⟨c, -, hc⟩ := h (totalPart (sumProj K) m a) (fun t => ⟨_, rfl⟩) fun t => by
      rw [hK.total_totalPart, totalPart_apply, ha t t.subset_univ, map_zero]
    exact ⟨c, fun t _ => hc t⟩

end Koszul

end
