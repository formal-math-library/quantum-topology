import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.FiniteOrderMove

/-!
# Frame extensions under moves

A move carries a smooth extension of the frame of a family to one of the frame of the moved
family, and with it the derivatives along the two vectors of the frame.

## Main results

* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.exists_moveField`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open CobordismLow.Generic (Move)
open CobordismLow.Opens (value)
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- **Moved frame extensions.** The derivative of a move carries an extension of the frame to one
of the frame of the moved family, and the derivatives along it to those along the moved one. -/
theorem IsFrameExtension.exists_moveField
    {x : StructuredFamily (fieldStructure labelType) m k a}
    {W : Set (Coords N × Canon.TopologicalSimplex a.len)}
    {f : Coords N × Canon.TopologicalSimplex a.len → Fin 2 → Coords N}
    (h : IsFrameExtension x W f) (F : Move 2 N (Canon.TopologicalSimplex a.len))
    (hF : F.Fits x.1) :
    ∃ (W' : Set (Coords N × Canon.TopologicalSimplex a.len))
      (f' : Coords N × Canon.TopologicalSimplex a.len → Fin 2 → Coords N),
      IsFrameExtension (Move.moveField x hF) W' f' ∧
      (∀ q, (F.chartMap q, q.2) ∈ W' ↔ q ∈ W) ∧
      (∀ q ∈ W, ∀ i, f' (F.chartMap q, q.2) i = fibreDeriv F.chartMap q (f q i)) ∧
      ∀ g, IsSmoothAlongFibres g W' → ∀ (j : ℕ) (i : Fin 2), ∀ q ∈ W,
        lieIter (fun p ↦ f p i) (fun p ↦ g (F.chartMap p, p.2)) j q =
          lieIter (fun p ↦ f' p i) g j (F.chartMap q, q.2) := by
  obtain ⟨hW, hf, hval⟩ := h
  choose W₁ V hW₁ hV hmem hVval hlie using fun i : Fin 2 ↦
    exists_movedField F hW (hf.comp_left (ContinuousLinearMap.proj (R := ℝ) i))
  let W' := W₁ 0 ∩ W₁ 1
  have hmem' : ∀ q, (F.chartMap q, q.2) ∈ W' ↔ q ∈ W := fun q ↦
    ⟨fun hq ↦ (hmem 0 q).1 hq.1, fun hq ↦ ⟨(hmem 0 q).2 hq, (hmem 1 q).2 hq⟩⟩
  have hsub : ∀ i, W' ⊆ W₁ i := by
    intro i
    fin_cases i
    exacts [inter_subset_left, inter_subset_right]
  let f' : Coords N × Canon.TopologicalSimplex a.len → Fin 2 → Coords N := fun q i ↦ V i q
  have hf' : IsSmoothAlongFibres f' W' := by
    refine ((isSmoothAlongFibres_iff_forall.2 fun k ↦
      (((hV 0).mono (hsub 0)).contDiffAlongFibres k).prodMk
        (((hV 1).mono (hsub 1)).contDiffAlongFibres k)).comp_left
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ (Coords N) (Coords N),
        ContinuousLinearMap.snd ℝ (Coords N) (Coords N)])).congr ((hW₁ 0).inter (hW₁ 1))
      fun q _ ↦ funext fun i ↦ ?_
    fin_cases i <;> rfl
  refine ⟨W', f', ⟨(hW₁ 0).inter (hW₁ 1), hf', fun q' hq' hp i ↦ ?_⟩, hmem',
    fun q hq i ↦ hVval i q hq, fun g hg j i q hq ↦ ?_⟩
  · have hp' := hp
    rw [show (Move.moveField x hF).family.total = F.apply '' x.1.total from
      hF.total_moveFamily] at hp'
    obtain ⟨p, hpx, hpq⟩ := hp'
    obtain ⟨q, rfl⟩ := exists_inclPoint (hF.chart.zero p hpx)
    rw [F.apply_inclPoint] at hpq
    obtain rfl : (F.chartMap q, q.2) = q' := inclPoint_injective hpq
    have hqW : q ∈ W := (hmem' q).1 hq'
    have hold : hF.oldPoint ⟨_, hp⟩ = ⟨inclPoint N q, hpx⟩ :=
      Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm)
    change (labelType.map (F.tangentMap (hF.oldPoint ⟨_, hp⟩).1).toLinearMap
      (TangentField.value x.2 (hF.oldPoint ⟨_, hp⟩))).1 i = _
    rw [hold]
    change (F.tangentMap (inclPoint N q)) ((value x ⟨inclPoint N q, hpx⟩).1 i) = _
    rw [hval q hqW hpx i, F.tangentMap_inclLinear]
    refine congrArg (inclLinear 2 N) ?_
    rw [show f' (F.chartMap q, q.2) i = fibreDeriv F.chartMap q (f q i) from hVval i q hqW,
      show fibreDeriv F.chartMap q = _ from (F.hasFDerivAt_chartMap q).fderiv]
    simp
  · -- on the part of the open set where the extension is defined
    have he : W₁ i ⊆ W' := fun p hp ↦ by
      obtain ⟨q₀, rfl⟩ : ∃ q₀, (F.chartMap q₀, q₀.2) = p :=
        ⟨(F.oldChart p, p.2), Prod.ext (F.chartMap_oldChart p) rfl⟩
      exact (hmem' q₀).2 ((hmem i q₀).1 hp)
    exact hlie i g (hg.mono he) j q hq

end CobordismLow.DimensionTwo.Framed
