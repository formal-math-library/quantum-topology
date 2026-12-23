/-
Isotopy of stated tangles is given by one smooth family.
-/
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Isotopy of stated tangles by one family

Smooth families of tangles can be reversed and, after their parameters have been made constant
near the junction, concatenated.  So one smooth family joins any two isotopic stated tangles.

## Main results

* `Skein.MarkedBridge.reindexedBand`: renumbering and turning components keeps a tangle.
* `Skein.MarkedBridge.statedStep_equivalence`: one step of isotopy is an equivalence relation.
* `Skein.MarkedBridge.isotopyStep_of_isIsotopic`: isotopic stated tangles are one step apart.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Renumbering the components of a tangle and turning some of them round keeps a tangle. -/
theorem reindexedBand {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) {ρ : Fin n' → Fin n}
    (hρ : Function.Injective ρ) (r' : Fin n' → Bool) {σ : Fin m' → Fin m}
    (hσ : Function.Injective σ) (r : Fin m' → Bool) :
    IsTangleBand (fun i t => loop (ρ i) (if r' i then -t else t))
      fun i t => arc (σ i) (if r i then 1 - t else t) := by
  let v : Fin m' → ℝ → ℝ := fun i t => if r i then 1 - t else t
  have hv : ∀ i, v i = (fun t => 1 - t) ∨ v i = id := fun i => by
    cases hr : r i <;> simp [v, hr, funext_iff]
  refine Tangle.isTangleBand_reparam (⟨n, m, loop, arc, h⟩ : Tangle F) (h.loops.reindex hρ r')
    (fun i t => mem_iUnion.2 ⟨ρ i, _, rfl⟩) hσ (v := v) (fun i => ?_) (fun i t ht => ?_)
    (fun i => ?_) (r := r) (fun i b => ?_) (fun i t ht => ?_)
  · rcases hv i with e | e <;> rw [e]
    · exact (contDiff_const.sub contDiff_id).contDiffOn
    · exact contDiffOn_id
  · rcases hv i with e | e <;> rw [e]
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    · exact ht
  · rcases hv i with e | e <;> rw [e]
    · exact fun a _ b _ hab => by simpa using hab
    · exact injOn_id _
  · cases hr : r i <;> cases b <;> simp [v, hr, endTime]
  · have hu := uniqueDiffOn_Icc zero_lt_one t ht
    rcases hv i with e | e <;> rw [e]
    · rw [((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt.derivWithin hu]
      norm_num
    · rw [derivWithin_id _ _ hu]
      norm_num

/-- Nothing moves in a constant family. -/
theorem statedStep_refl (α : StatedTangle F) : α.IsotopyStep α :=
  ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false, fun i p => α.loop i p.2,
    fun i p => α.arc i p.2,
    fun i => (α.isTangleBand.loops.smooth i).comp (contMDiff_iff_contDiff.2 contDiff_snd),
    fun i => (α.isTangleBand.smooth i).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn
      fun p hp => hp.2,
    fun _ => α.isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun i b => by simp⟩

/-- A step of isotopy can be reversed. -/
theorem statedStep_symm {α β : StatedTangle F} (h : α.IsotopyStep β) : β.IsotopyStep α := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := h
  refine ⟨e.symm, fun i => r (e.symm i), ⟨e'.symm, fun i => r' (e'.symm i),
    fun i p => Φ (e'.symm i) (1 - p.1, if r' (e'.symm i) then -p.2 else p.2),
    fun i p => Ψ (e.symm i) (1 - p.1, if r (e.symm i) then 1 - p.2 else p.2),
    fun i => ?_, fun i => ?_, fun s => reindexedBand (hb (1 - s)) e'.symm.injective _
      e.symm.injective _, fun i t => ?_, fun i t ht => ?_, fun i t => ?_, fun i t ht => ?_⟩,
    fun i b => ?_⟩
  · refine (hΦ _).comp (contMDiff_iff_contDiff.2 ?_)
    cases r' (e'.symm i) <;> simp <;> fun_prop
  · refine (hΨ _).comp (contMDiff_iff_contDiff.2 ?_).contMDiffOn fun p hp => ⟨mem_univ _, ?_⟩
    · cases r (e.symm i) <;> simp <;> fun_prop
    · cases r (e.symm i)
      · exact hp.2
      · exact ⟨sub_nonneg.2 hp.2.2, sub_le_self 1 hp.2.1⟩
  · simp only [sub_zero]
    rw [h1, e'.apply_symm_apply]
    cases r' (e'.symm i) <;> simp
  · simp only [sub_zero]
    rw [h1' _ _ (by cases r (e.symm i); exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩]),
      e.apply_symm_apply]
    cases r (e.symm i) <;> simp
  · simpa using h0 _ _
  · simpa using h0' _ _ (by cases r (e.symm i); exacts [ht, ⟨sub_nonneg.2 ht.2,
      sub_le_self 1 ht.1⟩])
  · have := hs (e.symm i) (xor (r (e.symm i)) b)
    rw [e.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
    exact this.symm

/-- Two steps of isotopy make one. -/
theorem statedStep_trans {α β γ : StatedTangle F} (h : α.IsotopyStep β) (h' : β.IsotopyStep γ) :
    α.IsotopyStep γ := by
  obtain ⟨e, r, ⟨f, q, Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := h
  obtain ⟨e₂, r₂, ⟨f₂, q₂, Φ₂, Ψ₂, hΦ₂, hΨ₂, hb₂, g0, g0', g1, g1'⟩, hs₂⟩ := h'
  let a : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let b : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hbb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have ha1 : ∀ s : ℝ, 1 / 3 < s → a s = 1 := fun s h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hb0 : ∀ s : ℝ, s < 2 / 3 → b s = 0 := fun s h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hrev : ∀ (c : Bool), ∀ t ∈ Icc (0 : ℝ) 1, (if c then 1 - t else t) ∈ Icc (0 : ℝ) 1 :=
    fun c t ht => by cases c; exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩]
  -- the first family, and the second read through the renumbering of the first
  let X : Fin α.numLoops → ℝ × ℝ → FramedPoint F := fun i p =>
    if p.1 ≤ 1 / 2 then Φ i (a p.1, p.2) else Φ₂ (f i) (b p.1, if q i then -p.2 else p.2)
  let Y : Fin α.numArcs → ℝ × ℝ → FramedPoint F := fun i p =>
    if p.1 ≤ 1 / 2 then Ψ i (a p.1, p.2) else Ψ₂ (e i) (b p.1, if r i then 1 - p.2 else p.2)
  have hXmid : ∀ i s t, 1 / 3 < s → s < 2 / 3 →
      Φ i (a s, t) = Φ₂ (f i) (b s, if q i then -t else t) := fun i s t l u => by
    rw [ha1 s l, hb0 s u, h1, g0]
  have hYmid : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 3 < s → s < 2 / 3 →
      Ψ i (a s, t) = Ψ₂ (e i) (b s, if r i then 1 - t else t) := fun i s t ht l u => by
    rw [ha1 s l, hb0 s u, h1' i t ht, g0' _ _ (hrev _ t ht)]
  refine ⟨e.trans e₂, fun i => xor (r i) (r₂ (e i)), ⟨f.trans f₂,
    fun i => xor (q i) (q₂ (f i)), X, Y, fun i p => ?_, fun i p hp => ?_, fun s => ?_,
    fun i t => ?_, fun i t ht => ?_, fun i t => ?_, fun i t ht => ?_⟩, fun i c => ?_⟩
  · have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        fun p : ℝ × ℝ => Φ i (a p.1, p.2) :=
      (hΦ i).comp (contMDiff_iff_contDiff.2 ((ha.comp contDiff_fst).prodMk contDiff_snd))
    have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        fun p : ℝ × ℝ => Φ₂ (f i) (b p.1, if q i then -p.2 else p.2) := by
      refine (hΦ₂ _).comp (contMDiff_iff_contDiff.2 ?_)
      cases q i <;> simp <;> fun_prop
    rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine (hA p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with z hz
      simp only [X]
      by_cases hz' : z.1 ≤ 1 / 2
      · rw [if_pos hz']
      · rw [if_neg hz']; exact (hXmid i z.1 z.2 (by linarith) hz).symm
    · refine (hB p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < p.1 by linarith)] with z hz
      simp only [X]
      by_cases hz' : z.1 ≤ 1 / 2
      · rw [if_pos hz']; exact hXmid i z.1 z.2 hz (by linarith)
      · rw [if_neg hz']
  · have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ => Ψ i (a p.1, p.2)) (univ ×ˢ Icc 0 1) :=
      (hΨ i).comp (contMDiff_iff_contDiff.2
        ((ha.comp contDiff_fst).prodMk contDiff_snd)).contMDiffOn fun z hz => ⟨mem_univ _, hz.2⟩
    have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ => Ψ₂ (e i) (b p.1, if r i then 1 - p.2 else p.2))
        (univ ×ˢ Icc 0 1) := by
      refine (hΨ₂ _).comp (contMDiff_iff_contDiff.2 ?_).contMDiffOn
        fun z hz => ⟨mem_univ _, hrev _ _ hz.2⟩
      cases r i <;> simp <;> fun_prop
    rcases lt_or_ge p.1 (2 / 3) with h | h
    · refine (hA p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_fst continuous_const).mem_nhds h), self_mem_nhdsWithin]
          with z hz hz2
        simp only [Y]
        by_cases hz' : z.1 ≤ 1 / 2
        · rw [if_pos hz']
        · rw [if_neg hz']; exact (hYmid i z.1 z.2 hz2.2 (by linarith) hz).symm
      · simp only [Y]
        by_cases hz' : p.1 ≤ 1 / 2
        · rw [if_pos hz']
        · rw [if_neg hz']; exact (hYmid i p.1 p.2 hp.2 (by linarith) h).symm
    · refine (hB p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 / 3 : ℝ) < p.1 by linarith)), self_mem_nhdsWithin] with z hz hz2
        simp only [Y]
        by_cases hz' : z.1 ≤ 1 / 2
        · rw [if_pos hz']; exact hYmid i z.1 z.2 hz2.2 hz (by linarith)
        · rw [if_neg hz']
      · simp only [Y]
        rw [if_neg (by linarith)]
  · by_cases hs2 : s ≤ 1 / 2
    · simpa only [X, Y, hs2, if_true] using hb (a s)
    · simpa only [X, Y, hs2, if_false] using reindexedBand (hb₂ (b s)) f.injective q e.injective r
  · simpa [X, a] using h0 i t
  · simpa [Y, a] using h0' i t ht
  · simp only [X, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [show b 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), g1]
    rcases Bool.eq_false_or_eq_true (q i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (q₂ (f i)) with hy | hy <;> simp [hx, hy]
  · simp only [Y, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [show b 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
      g1' _ _ (hrev _ t ht)]
    rcases Bool.eq_false_or_eq_true (r i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (r₂ (e i)) with hy | hy <;> simp [hx, hy]
  · have h₁ := hs i c
    have h₂ := hs₂ (e i) (xor (r i) c)
    rw [← h₁, ← h₂]
    simp only [Equiv.trans_apply]
    congr 2
    cases r i <;> cases r₂ (e i) <;> cases c <;> rfl

/-- One step of isotopy is an equivalence relation. -/
theorem statedStep_equivalence : Equivalence (StatedTangle.IsotopyStep (F := F)) :=
  ⟨statedStep_refl, statedStep_symm, statedStep_trans⟩

/-- One smooth family joins two isotopic stated tangles. -/
theorem isotopyStep_of_isIsotopic {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.IsotopyStep β :=
  statedStep_equivalence.eqvGen_iff.1 h

end Skein.MarkedBridge
