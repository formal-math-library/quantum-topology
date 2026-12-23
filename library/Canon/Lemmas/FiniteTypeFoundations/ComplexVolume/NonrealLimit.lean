/-
Limits from flattenings of non-real shape through sequences.
-/
import Canon.FiniteTypeFoundations.NonrealLimit
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers

/-!
# Limits from flattenings of non-real shape through sequences

* `FiniteTypeFoundations.isLimitFromNonreal_iff`: a limit from flattenings of non-real shape is one
  along every sequence of them that converges.
-/

open Filter FlattenedBloch
open scoped Topology

namespace FiniteTypeFoundations

/-- **Limits from flattenings of non-real shape through sequences.**  The point `L` is the limit of
`f` at `F` exactly when `f (G n)` tends to `L` for every sequence of flattenings `G n` of non-real
shape whose two log-parameters tend to those of `F`. -/
theorem isLimitFromNonreal_iff {X : Type*} [TopologicalSpace X] {f : Flattening → X}
    {F : Flattening} {L : X} :
    IsLimitFromNonreal f F L ↔ ∀ G : ℕ → Flattening, (∀ n, (G n).z.1.im ≠ 0) →
      (∀ i : Fin 2,
        Tendsto (fun n => (G n).logParam i.castSucc) atTop (𝓝 (F.logParam i.castSucc))) →
      Tendsto (fun n => f (G n)) atTop (𝓝 L) := by
  have hb : ((𝓝 (F.logParam 0, F.logParam 1)).comap
      fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓ 𝓟 {G | G.z.1.im ≠ 0} ≠ ⊥ := by
    by_cases hF : F.z.1.im = 0
    · exact nonReal_neBot F hF
    · exact (neBot_of_le (le_inf (tendsto_iff_comap.1 (tendsto_pure_pure _ _ |>.mono_right
        (pure_le_nhds _))) (by simpa using hF) : pure F ≤ _)).ne
  have hp (G : ℕ → Flattening) : (∀ i : Fin 2, Tendsto (fun n => (G n).logParam i.castSucc) atTop
      (𝓝 (F.logParam i.castSucc))) ↔ Tendsto (fun n => ((G n).logParam 0, (G n).logParam 1)) atTop
        (𝓝 (F.logParam 0, F.logParam 1)) := by
    rw [Fin.forall_fin_two, nhds_prod_eq]
    exact ⟨fun h => h.1.prodMk h.2, fun h => ⟨h.fst, h.snd⟩⟩
  simp only [hp]
  rw [IsLimitFromNonreal, and_iff_right hb, tendsto_iff_seq_tendsto]
  simp only [tendsto_inf, tendsto_comap_iff, tendsto_principal]
  refine ⟨fun h G hG hG' => h G ⟨hG', .of_forall hG⟩, fun h G ⟨hG, hG'⟩ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hG'
  refine (tendsto_add_atTop_iff_nat N).1 (h (fun n => G (n + N)) (fun n => hN _ (by omega)) ?_)
  exact (tendsto_add_atTop_iff_nat N).2 hG

end FiniteTypeFoundations
