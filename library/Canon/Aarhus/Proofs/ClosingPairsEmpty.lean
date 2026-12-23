/-
The closing theorem for the tangle without strands.
-/
import Canon.Aarhus.Proofs.FramingLiftRepresentatives
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Kontsevich.StringLinkTerms

/-!
# The tangle without strands

The series `Δν · Z(T)` of a tangle without strands and the integral of the link without
components are both the empty diagram.

## Main results

* `Aarhus.isReducedClosure_fin_zero`: the reduced closure without strands.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Kontsevich Kontsevich.stringLinkIntegral Kontsevich.checkedStringLinkIntegral
open Finset ChordDiagram

/-- A chord diagram without circles has no chords. -/
theorem order_fin_zero (D : OnCircles 0) : D.order = 0 := by
  simp [OnCircles.order]

/-- Without strands the parallels of `ν` have only the term of degree zero. -/
theorem component_parallelNu_fin_zero {d : ℕ} (hd : d ≠ 0) :
    GradedCompletion.component _ d (parallelNu 0) = 0 := by
  rw [parallelNu, GradedCompletion.component_mk]
  change parallelStrands ℂ 0 (lineNu d) = 0
  unfold lineNu humpPower
  suffices ∀ a ∈ ChordDiagram.Space.degree ℂ 1 d, parallelStrands ℂ 0 (TangleSpace.connSum ℂ
      (fun _ : Unit => SiteKind.interval) () (Or.inl rfl) (ofChordSpace ℂ a)
      (TangleSpace.of ℂ _ (TangleDiagram.empty Unit))) = 0 from this _ (Subtype.prop _)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    rw [ofChordSpace_of_mk, TangleSpace.connSum_of_of]
    erw [TangleSpace.lift_of]
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨c, i, hc⟩ : ∃ c, ∃ i, i ∈ u c := by
      by_contra hc
      push Not at hc
      simp [OnCircles.order_mk, List.eq_nil_iff_forall_not_mem.2 (hc 0)] at hD
      exact hd hD.symm
    obtain ⟨l, hl, -⟩ := List.mem_iff_getElem.1 hc
    exact (f (Sum.inl ⟨l, by rwa [Subsingleton.elim (0 : Fin 1) c]⟩)).elim0
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- Without strands there is no term of positive degree. -/
theorem unframedClosing_fin_zero (T : TangleB 0 0) (d : ℕ) :
    unframedClosing T d = if d = 0 then
      TangleSpace.of ℂ (fun _ : Fin 0 => SiteKind.interval) (TangleDiagram.empty (Fin 0))
    else 0 := by
  have hu : ∀ q, q ≠ 0 → unframedTerm T q = 0 := by
    intro q hq
    refine unframedTerm_eq_zero fun W => coefficient_eq_zero_of_not_isFeetCode T fun hW => ?_
    obtain ⟨i, -⟩ := hW.2.2 (⟨0, Nat.pos_of_ne_zero hq⟩, false)
    exact i.elim0
  rw [unframedClosing, Finset.sum_eq_single (d, 0)]
  · rw [unframedTerm_zero, mul_one]
    rcases eq_or_ne d 0 with rfl | hd
    · rw [if_pos rfl, parallelNu, GradedCompletion.component_mk]
      change parallelStrands ℂ 0 (lineNu 0) = _
      rw [lineNu, humpPower_apply_zero]
      refine (congrArg _ (TangleSpace.connSum_empty_left ℂ _ () _ _)).trans ?_
      erw [TangleSpace.lift_of]
      have : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
      rw [Fintype.sum_unique]
      exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.refl _)
        (fun x => rfl) fun i => i.elim0)
    · rw [if_neg hd, component_parallelNu_fin_zero hd]
  · rintro ⟨p, q⟩ hpq hne
    rw [HasAntidiagonal.mem_antidiagonal] at hpq
    rw [hu q (by rintro rfl; exact hne (by simpa using hpq)), mul_zero]
  · simp

/-- **The reduced closure without strands.** -/
theorem isReducedClosure_fin_zero (T : TangleB 0 0)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    IsReducedClosure T K := by
  have hK : K.IsMorse := fun i => i.elim0
  have hfin : finalIntegral K = integral K := by
    rw [finalIntegral_of_isMorse hK]
    rfl
  refine ⟨framedIntegral.toFramed (integral K), fun d => ?_, ?_⟩
  · rcases eq_or_ne d 0 with rfl | hd
    · have h := deframe_mem_closurePairs (of_mem_closurePairs
        (hV := inferInstanceAs (IsEmpty Empty)) (TangleDiagram.empty (Fin 0))
        (fun l => l.elim) fun l => l.elim)
      have he := deframe_unframedClosing T 0
      rw [unframedClosing_fin_zero, if_pos rfl] at he ⊢
      rw [he] at h
      convert h using 2
      change unframedSection ℂ 0 (integral K 0 : ReducedSpace ℂ 0) = _
      rw [integral_apply_zero, ChordDiagram.Space.ofWords_of_isCode ℂ
        (w := fun i => ((TangleDiagram.empty (Fin 0)).legs i).map fun l => l.elim)
        (show IsCode _ from fun c => c.elim0), ← unframedSection_toReduced]
      rfl
    · rw [unframedClosing_fin_zero, if_neg hd]
      have h0 : ∀ a ∈ ChordDiagram.Space.degree ℂ 0 d, a = 0 := fun a ha => by
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨D, hD, -⟩ := hx
          exact absurd ((order_fin_zero D).symm.trans hD) (Ne.symm hd)
        | zero => rfl
        | add x y _ _ hx hy => rw [hx, hy, add_zero]
        | smul r x _ hx => rw [hx, smul_zero]
      rw [h0 _ (Subtype.prop _)]
      exact (closurePairs 0).zero_mem
  · rw [hfin]
    exact funext fun d => Subtype.ext (toReduced_unframedSection ℂ _)

end Aarhus

end
