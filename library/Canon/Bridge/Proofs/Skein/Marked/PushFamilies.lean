/-
Families of links pushed to families of links with good bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Skein.MarkedLinkMonoid

/-!
# Families of pushed links

The good push of a family of links, as a family in either of its two parameters, and the joining
of two families that begin alike.

## Main results

* `Skein.MarkedBridge.markedLinkClass_eq_of_family`, `Skein.MarkedBridge.exists_backAndForth`.
* `Skein.MarkedBridge.exists_pushFamilies`.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The links at the two ends of a family have one class. -/
theorem markedLinkClass_eq_of_family {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u))
    {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.1 = bandSystemSet (C 0) (A 0))
    (hL' : L'.1 = bandSystemSet (C 1) (A 1)) : MarkedLinkClass.mk L = MarkedLinkClass.mk L' :=
  Quot.sound ⟨n, m, C, A, hd, h, hL, hL'⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Rectangles that agree on the rectangle give the same set. -/
theorem bandSystemSet_congr {c : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
    (h : ∀ j, EqOn (a j) (a' j) bandRect) : bandSystemSet c a = bandSystemSet c a' := by
  simp only [bandSystemSet, arcBandSet]
  exact congrArg _ (iUnion_congr fun j => (h j).image_eq)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two families that begin alike are joined, the first run backwards, to one family. -/
theorem exists_backAndForth {A A' : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ × ℝ => A p.1 j p.2)
      (univ ×ˢ bandRect))
    (hA' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ × ℝ => A' p.1 j p.2)
      (univ ×ˢ bandRect))
    (h : ∀ j, EqOn (A 0 j) (A' 0 j) bandRect) :
    ∃ D : ℝ → Fin m → ℝ × ℝ → F × ℝ,
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun p : ℝ × ℝ × ℝ => D p.1 j p.2)
        (univ ×ˢ bandRect)) ∧ D 0 = A 1 ∧ D 1 = A' 1 ∧
      ∀ u, ∃ v ∈ Icc (0 : ℝ) 1, D u = A v ∨ D u = A' v := by
  set σ₁ : ℝ → ℝ := fun u => Real.smoothTransition (1 - 3 * u) with hσ₁
  set σ₂ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hσ₂
  have hI : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have h1 : ∀ u : ℝ, 1 / 3 ≤ u → σ₁ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : ∀ u : ℝ, u ≤ 2 / 3 → σ₂ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun u => if u ≤ 1 / 2 then A (σ₁ u) else A' (σ₂ u), fun j => ?_, ?_, ?_, fun u => ?_⟩
  · have hc₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
        (fun p : ℝ × ℝ × ℝ => A (σ₁ p.1) j p.2) (univ ×ˢ bandRect) :=
      (hA j).comp (f := fun p : ℝ × ℝ × ℝ => (σ₁ p.1, p.2))
        ((Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul contDiff_fst))).prodMk
            contDiff_snd).contMDiff.contMDiffOn fun p hp => ⟨trivial, hp.2⟩
    have hc₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
        (fun p : ℝ × ℝ × ℝ => A' (σ₂ p.1) j p.2) (univ ×ˢ bandRect) :=
      (hA' j).comp (f := fun p : ℝ × ℝ × ℝ => (σ₂ p.1, p.2))
        ((Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
            contDiff_snd).contMDiff.contMDiffOn fun p hp => ⟨trivial, hp.2⟩
    intro p hp
    rcases lt_or_ge p.1 (2 / 3) with hlt | hge
    · refine (hc₁ p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)] with q hq hq1
        show (if q.1 ≤ 1 / 2 then A (σ₁ q.1) else A' (σ₂ q.1)) j q.2 = _
        split_ifs with hq2
        · rfl
        · rw [h1 q.1 (by linarith), h2 q.1 (le_of_lt hq1)]
          exact (h j hq.2).symm
      · show (if p.1 ≤ 1 / 2 then A (σ₁ p.1) else A' (σ₂ p.1)) j p.2 = _
        split_ifs with hp2
        · rfl
        · rw [h1 p.1 (by linarith), h2 p.1 hlt.le]
          exact (h j hp.2).symm
    · refine (hc₂ p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 / 2 : ℝ) < p.1 by linarith))] with q hq
        show (if q.1 ≤ 1 / 2 then A (σ₁ q.1) else A' (σ₂ q.1)) j q.2 = _
        rw [if_neg (not_le.2 hq)]
      · show (if p.1 ≤ 1 / 2 then A (σ₁ p.1) else A' (σ₂ p.1)) j p.2 = _
        rw [if_neg (by linarith)]
  · norm_num [hσ₁, Real.smoothTransition.one]
  · norm_num [hσ₂, Real.smoothTransition.one]
  · show ∃ v ∈ Icc (0 : ℝ) 1, (if u ≤ 1 / 2 then A (σ₁ u) else A' (σ₂ u)) = A v ∨
      (if u ≤ 1 / 2 then A (σ₁ u) else A' (σ₂ u)) = A' v
    split_ifs
    · exact ⟨σ₁ u, hI _, .inl rfl⟩
    · exact ⟨σ₂ u, hI _, .inr rfl⟩

variable [T2Space F] [CompactSpace F]

/-- The good push of a family, run from time `0` to time `1` and defined at all times. -/
theorem exists_pushFamilies {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u)) :
    ∃ P : ℝ → ℝ → Fin m → ℝ × ℝ → F × ℝ,
      (∀ u, IsSmoothBandDeformation thickeningModel (fun _ => C u) fun δ => P δ u) ∧
      IsSmoothBandDeformation thickeningModel C (P 1) ∧
      (∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (P δ u)) ∧
      (∀ u j, EqOn (P 0 u j) (A u j) bandRect) ∧
      ∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, 0 < δ ∨ IsGood (A u j) → IsGood (P δ u j) := by
  obtain ⟨A', hs, hP, h0, hg⟩ := exists_goodPush hd h
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hI : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨fun δ => A' (σ δ), fun u => ⟨fun i => ?_, fun j => ?_⟩, ⟨hd.1, fun j => ?_⟩,
    fun δ u hu => hP _ (hI δ) u hu, fun u j p hp => ?_, fun δ u hu j hor => hg _ (hI δ) u hu j ?_⟩
  · exact (hd.1 i).comp (contDiff_const.prodMk contDiff_snd).contMDiff
  · exact (hs j).comp (f := fun p : ℝ × ℝ × ℝ => (σ p.1, u, p.2))
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn
      fun p hp => ⟨hI _, trivial, hp.2⟩
  · exact (hs j).comp (f := fun p : ℝ × ℝ × ℝ => (σ 1, p.1, p.2))
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contMDiff.contMDiffOn
      fun p hp => ⟨hI _, trivial, hp.2⟩
  · show A' (σ 0) u j p = _
    rw [hσ, Real.smoothTransition.zero]
    exact h0 u j p hp
  · exact hor.imp_left fun hδ => Real.smoothTransition.pos_of_pos hδ

end Skein.MarkedBridge
