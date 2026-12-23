/-
The Alexander grading of a winding frame's knot diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection

/-!
# The levels and the Alexander grading

When any two generators of the knot's diagram of a winding frame are joined by a class of discs,
an integral Alexander grading of the diagram is `coreGrading` up to a constant.  So the hooks of
the normalised grading are those of the levels with the labels shifted.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_eq_coreGrading_add`.
-/

open Set Function HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ}

/-- **The levels are the Alexander grading up to a constant.** -/
theorem exists_eq_coreGrading_add (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    (hjoin : ∀ x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)),
      Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 y.1))
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {M A : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
    (hgr : IsGrading (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint)
      (fun _ : Fin 1 => F.zPoint) J id M fun x _ => (A x : ℚ)) :
    ∃ k : ℤ, ∀ x, A x = F.coreGrading Hb x.1 + k := by
  rcases isEmpty_or_nonempty ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) with h | ⟨⟨y⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  refine ⟨A y - F.coreGrading Hb y.1, fun x => ?_⟩
  obtain ⟨φ⟩ := hjoin x y
  have hoff : ∀ {t : ℝ}, |t| < 1 → t ≠ 0 →
      (∀ i, F.band F.μ (F.s₀, t) ∉ range (F.lower i)) ∧
        ∀ i, F.band F.μ (F.s₀, t) ∉ range (F.core i) := fun ht h0 =>
    ⟨fun i hi => F.notMem_lower ht (mem_iUnion.2 ⟨i, hi⟩),
      fun i hi => F.notMem_core ht h0 (mem_iUnion.2 ⟨i, hi⟩)⟩
  obtain ⟨hwl, hwc⟩ := hoff (t := -(1 / 4)) (by norm_num) (by norm_num)
  obtain ⟨hzl, hzc⟩ := hoff (t := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨m, hm, -⟩ := CLS.existsUnique_hasClassMultiplicity hwl hwc φ
  obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity hzl hzc φ
  have h := hgr.2.1 x y φ 0 (fun _ => m) (fun _ => n) (fun _ _ => hm) fun _ _ => hn
  have hl := level_coreGrading (a := 0) (b := 0) hW x y φ m n hm hn
  simp only [alexanderDifference, Finset.filter_true_of_mem, Finset.mem_univ,
    Subsingleton.elim _ (0 : Fin 1), implies_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul] at h
  have h' : A x - A y = n - m := by exact_mod_cast h
  omega

end WindingFrame

end FloerAnalysis.Surgery
