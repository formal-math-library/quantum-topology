/-
The common points of parallels whose levels change.
-/
import Canon.Lemmas.Diagram.ParallelFamily

/-!
# Parallels that change their levels

The common point of two parallels in the windows of a crossing depends continuously on the levels.

## Main results

* `Diagram.IsFamilyGrid.exists_continuous`: the common points at continuous levels.
-/

namespace Diagram.IsFamilyGrid

variable {n : ℕ} {D : PlaneDiagram n} {z : Fin n → ℝ → ℝ} {ε δ : ℝ} (h : IsFamilyGrid D z ε δ)
  {i j : Fin n} {a b : ℝ}
include h

/-- The windows of the two branches of a crossing have no point of the link in common. -/
theorem not_sameParam (hab : D.IsCrossingParam i j a b) {t t' : ℝ} (ht : |t - a| ≤ δ)
    (ht' : |t' - b| ≤ δ) : ¬ SameParam i j t t' := by
  rintro ⟨rfl, k, hk⟩
  have hper : SameParam i i (a - k * (2 * Real.pi)) a := ⟨rfl, -k, by push_cast; ring⟩
  have h1 : D.IsCrossingParam i i (a - k * (2 * Real.pi)) b :=
    ⟨((D.periodic i).sub_int_mul_eq k).trans hab.1, fun h' => hab.2 (hper.symm.trans h')⟩
  have h2 := h.separated _ _ _ _ _ _ _ h1 h1.symm fun h' => h1.2 (h' ▸ SameParam.refl _ _)
  have h3 := abs_sub_le (a - k * (2 * Real.pi)) t' b
  rw [show a - k * (2 * Real.pi) - t' = -(t - a) by linarith, abs_neg] at h3
  linarith [h.δ_pos]

/-- A parameter lies in the window of at most one crossing. -/
theorem eq_of_abs_sub_le {j' : Fin n} {a' b' : ℝ} (hab : D.IsCrossingParam i j a b)
    (hab' : D.IsCrossingParam i j' a' b') {t : ℝ} (ht : |t - a| ≤ δ) (ht' : |t - a'| ≤ δ) :
    a = a' := by
  by_contra hne
  have h1 := h.separated _ _ _ _ _ _ _ hab hab' hne
  have h2 := abs_sub_le a t a'
  rw [abs_sub_comm a t] at h2
  linarith [h.δ_pos]

/-- Parallels have no common points on the rims of the windows. -/
theorem abs_sub_lt_of_abs_sub_le (hab : D.IsCrossingParam i j a b) {s s' t t' : ℝ} (hs : |s| ≤ ε)
    (hs' : |s'| ≤ ε) (ht : |t - a| ≤ δ) (ht' : |t' - b| ≤ δ)
    (heq : parallel (D i) s t = parallel (D j) s' t') : |t - a| < δ ∧ |t' - b| < δ := by
  rcases h.complete i j s s' t t' hs hs' heq with ⟨-, hp⟩ | ⟨a', b', hab', ha, hb⟩
  · exact absurd hp (h.not_sameParam hab ht ht')
  · rw [h.eq_of_abs_sub_le hab hab' ht ha.le, h.eq_of_abs_sub_le hab.symm hab'.symm ht' hb.le]
    exact ⟨ha, hb⟩

/-- **The common point of two parallels depends continuously on the levels.** -/
theorem exists_continuous {X : Type*} [TopologicalSpace X] (hab : D.IsCrossingParam i j a b)
    {σ σ' : X → ℝ} (hσ : Continuous σ) (hσ' : Continuous σ') (hle : ∀ x, |σ x| ≤ ε)
    (hle' : ∀ x, |σ' x| ≤ ε) :
    ∃ q : X → ℝ × ℝ, Continuous q ∧ ∀ x, |(q x).1 - a| < δ ∧ |(q x).2 - b| < δ ∧
      parallel (D i) (σ x) (q x).1 = parallel (D j) (σ' x) (q x).2 := by
  choose q hq hq' using fun x => h.existsUnique i j a b hab _ _ (hle x) (hle' x)
  refine ⟨q, ?_, hq⟩
  -- they lie in a compact set
  let W : Set (ℝ × ℝ) := Metric.closedBall a δ ×ˢ Metric.closedBall b δ
  have hW : CompactSpace W := isCompact_iff_compactSpace.1
    ((isCompact_closedBall a δ).prod (isCompact_closedBall b δ))
  let f (x : X) : W := ⟨q x, (hq x).1.le, (hq x).2.1.le⟩
  suffices Continuous f from continuous_subtype_val.comp this
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have hS : IsClosed {p : X × W | p.2 ∈ C ∧
      parallel (D i) (σ p.1) p.2.1.1 = parallel (D j) (σ' p.1) p.2.1.2} := by
    have hpar : ∀ k : Fin n, Continuous fun p : ℝ × ℝ => parallel (D k) p.1 p.2 := fun k =>
      (contDiff_parallel (D.contDiff k)).continuous
    refine (hC.preimage continuous_snd).inter (isClosed_eq ?_ ?_)
    · exact (hpar i).comp ((hσ.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · exact (hpar j).comp ((hσ'.comp continuous_fst).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext x
  constructor
  · exact fun hx => ⟨(x, f x), ⟨hx, (hq x).2.2⟩, rfl⟩
  · rintro ⟨⟨x, p⟩, ⟨hp, he⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h.abs_sub_lt_of_abs_sub_le hab (hle x) (hle' x) p.2.1 p.2.2 he
    rwa [show p = f x from Subtype.ext (hq' x p.1 ⟨h1, h2, he⟩)] at hp

end Diagram.IsFamilyGrid
