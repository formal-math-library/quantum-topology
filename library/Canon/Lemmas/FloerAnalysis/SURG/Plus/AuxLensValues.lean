/-
The values of the loops on the lenses.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxTables

/-!
# Loops tell the lenses of their band apart

On the fibre of a loop just one of its two points lies between two graphs one of which is its
own.  So modulo two a loop takes the value one on the two lenses together in its band and zero on
those of the other bands.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.sum_lensValue_of_between`: lenses between two graphs.
* `FloerAnalysis.Surgery.TriangleFrame.IsAuxTable.sum_lensValue`: the six pairs.
-/

open Set Function Manifold Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy Isotopy.LensTable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} {n : ℕ} {α β : Fin n → Set S} {W : Set S} {C : Type*}

/-- **A loop on lenses between two graphs.**  When the two lenses of a band are, on the fibre of
the loops, the heights strictly between the graphs `a` and `b`, a functional that reads the loop
`i` of either graph is one on the pair of lenses of the band `i` and zero on the others. -/
theorem sum_lensValue_of_between {T : RegionTable α β W (Fin t × Bool) C} (hε : 0 < ε)
    (hε20 : ε < 1 / 20) {a b : Fin 4} (hab : a ≠ b)
    (hlens : ∀ i l y, |y| < 1 / 2 →
      ((∃ s, F.band i (2 * π / 3, y) ∈ T.region (l, s)) ↔ l = i ∧
        (auxGraphs ε a (2 * π / 3) < y ∧ y < auxGraphs ε b (2 * π / 3) ∨
          auxGraphs ε b (2 * π / 3) < y ∧ y < auxGraphs ε a (2 * π / 3))))
    {c : Fin 4} (hc : c = a ∨ c = b) {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] {l : ℕ}
    {w : Fin l → S} {m : Fin l → Λ} {i : Fin t}
    (hm : ∀ g : S → ℤ, ∑ k, g (w k) • m k = (F.loopJump ε i c g : Λ)) (i' : Fin t) :
    ∑ s, lensValue T w m (i', s) = if i' = i then 1 else 0 := by
  classical
  set g : S → ℤ := fun x => ∑ s, if x ∈ T.region (i', s) then 1 else 0 with hg
  have hsum : ∑ s, lensValue T w m (i', s) = ∑ k, g (w k) • m k := by
    simp only [lensValue, hg, Finset.sum_smul, ite_smul, one_smul, zero_smul]
    exact Finset.sum_comm
  have hval : ∀ x, g x = if ∃ s, x ∈ T.region (i', s) then 1 else 0 := fun x => by
    by_cases hx : ∃ s, x ∈ T.region (i', s)
    · obtain ⟨s, hs⟩ := hx
      rw [if_pos ⟨s, hs⟩, hg]
      exact (Finset.sum_eq_single s
        (fun r _ hr => if_neg fun h => hr (congrArg Prod.snd (T.region_eq h hs)))
        fun h => absurd (Finset.mem_univ s) h).trans (if_pos hs)
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun s _ => if_neg fun h => hx ⟨s, h⟩
  obtain ⟨o, ho, hgap⟩ : ∃ o, (c = a ∧ o = b ∨ c = b ∧ o = a) ∧
      ε / 3 < |auxGraphs ε o (2 * π / 3) - auxGraphs ε c (2 * π / 3)| := by
    rcases hc with rfl | rfl
    · exact ⟨b, Or.inl ⟨rfl, rfl⟩, abs_auxGraphs_sub_gt hε hab.symm⟩
    · exact ⟨a, Or.inr ⟨rfl, rfl⟩, abs_auxGraphs_sub_gt hε hab⟩
  have hy := abs_le.1 (abs_auxGraphs_le hε c (2 * π / 3))
  have hpt : ∀ r, |r| ≤ ε / 10 → g (F.loopPoint ε i r c) = if i' = i ∧
      (auxGraphs ε c (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
          auxGraphs ε c (2 * π / 3) + r < auxGraphs ε o (2 * π / 3) ∨
        auxGraphs ε o (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
          auxGraphs ε c (2 * π / 3) + r < auxGraphs ε c (2 * π / 3)) then 1 else 0 := fun r hr => by
    rw [hval]
    have hr' := abs_le.1 hr
    refine if_congr ((hlens i i' _ (abs_lt.2 ⟨by linarith, by linarith⟩)).trans
      (and_congr_right fun _ => ?_)) rfl rfl
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Iff.rfl, or_comm]
  rw [hsum, hm, loopJump, hpt _ (abs_of_pos (by linarith : (0 : ℝ) < ε / 10)).le,
    hpt _ (by rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < ε / 10)])]
  by_cases h : i' = i
  · simp only [h, true_and, if_true]
    rcases lt_abs.1 hgap with hlt | hlt
    · rw [if_pos (Or.inl ⟨by linarith, by linarith⟩),
        if_neg (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith)]
      simp
    · rw [if_neg (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith),
        if_pos (Or.inr ⟨by linarith, by linarith⟩)]
      simp [ZModModule.neg_eq_self]
  · simp [h]

/-- **The loops on the lenses of a pair.** -/
theorem IsAuxTable.sum_lensValue {hε : 0 < ε} {hε' : ε ≤ 1} {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (h : F.IsAuxTable T) (hε20 : ε < 1 / 20) (hab : a < b) {c : Fin 4} (hc : c = a ∨ c = b)
    {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] {l : ℕ} {w : Fin l → S} {m : Fin l → Λ}
    {i : Fin t} (hm : ∀ g : S → ℤ, ∑ k, g (w k) • m k = (F.loopJump ε i c g : Λ)) (i' : Fin t) :
    ∑ s, lensValue T w m (i', s) = if i' = i then 1 else 0 :=
  F.sum_lensValue_of_between hε hε20 hab.ne (fun i l y hy => by
    simp [h.region, Bool.exists_bool, F.band_mem_auxBand_lens_iff hε hε20 hab hy, or_comm])
    hc hm i'

end FloerAnalysis.Surgery.TriangleFrame

end
