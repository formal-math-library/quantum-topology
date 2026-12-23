/-
Transported signs of glued borders along glued paths of coefficient fields.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GluingTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingSign
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator

/-!
# Transport along glued paths

Two paths of Fredholm coefficient fields, matched at their inner ends and continuous uniformly on
the strip, glue to a path of Fredholm fields.  For late times of gluing the glued borders of two
ends are transported by the product of the two transported signs and the sign of reordering.

## Main results

* `FloerAnalysis.Orientation.exists_transportSign_gluedBorder`: the statement.
-/

open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {A A' B B' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}
  {f b f' b' : StripBorder d} {σ σ' : ℤ}

/-- Two framings of one operator have indices of one parity. -/
theorem IsFraming.neg_one_pow_eq {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : IsLinearMap ℝ fun u : sectionSubmodule d => D u) {u v : StripBorder d}
    (hu : u.IsFraming D (stripSections d) (stripTargets d) (stripForms d))
    (hv : v.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    (-1 : ℤ) ^ (u.m + u.n) = (-1) ^ (v.m + v.n) := by
  have h := Border.IsFraming.index_eq (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hD hu hv
  rcases Nat.le_total u.m v.m with h' | h'
  · rw [show v.m + v.n = u.m + u.n + 2 * (v.m - u.m) by omega, pow_add _ _ (2 * _), pow_mul]
    simp
  · rw [show u.m + u.n = v.m + v.n + 2 * (u.m - v.m) by omega, pow_add _ _ (2 * _), pow_mul]
    simp

/-- **Transport of glued borders along glued paths.** -/
theorem exists_transportSign_gluedBorder
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (A τ) (B τ))
    (hA' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (A' τ) (B' τ))
    (hcA : IsSupContinuous A (Icc 0 1)) (hcB : IsSupContinuous B (Icc 0 1))
    (hcA' : IsSupContinuous A' (Icc 0 1)) (hcB' : IsSupContinuous B' (Icc 0 1))
    (hm : ∀ τ ∈ Icc (0 : ℝ) 1, IsMatched R (A τ) (A' τ) ∧ IsMatched R (B τ) (B' τ))
    (hglue : ∀ T, |R| < T → ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top
      (glueField (A τ) (A' τ) T) (glueField (B τ) (B' τ) T))
    (hf : f.IsFraming (fieldOperator (A 0) (B 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb : b.IsFraming (fieldOperator (A 1) (B 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hf' : f'.IsFraming (fieldOperator (A' 0) (B' 0)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (A' 1) (B' 1)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (fun τ => fieldOperator (A τ) (B τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b σ)
    (hσ' : TransportSign (fun τ => fieldOperator (A' τ) (B' τ)) (stripSections d) (stripTargets d)
      (stripForms d) f' b' σ') :
    ∀ᶠ T in atTop,
      TransportSign (fun τ => fieldOperator (glueField (A τ) (A' τ) T) (glueField (B τ) (B' τ) T))
          (stripSections d) (stripTargets d) (stripForms d) (gluedBorder f f' T)
          (gluedBorder b b' T) ((-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * σ * σ') ∧
        (gluedBorder f f' T).IsFraming
          (fieldOperator (glueField (A 0) (A' 0) T) (glueField (B 0) (B' 0) T))
          (stripSections d) (stripTargets d) (stripForms d) ∧
        (gluedBorder b b' T).IsFraming
          (fieldOperator (glueField (A 1) (A' 1) T) (glueField (B 1) (B' 1) T))
          (stripSections d) (stripTargets d) (stripForms d) := by
  have cont : ∀ {A B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (A τ) (B τ)) →
      IsSupContinuous A (Icc 0 1) → IsSupContinuous B (Icc 0 1) →
      ContinuousOn (fun τ => (TR.linOperator (A τ) (B τ) : StripW d →L[ℝ] StripE d))
        (Icc 0 1) := fun hA hcA hcB => continuousOn_linOperator_of_isSupContinuous (p := 4)
    (fun τ hτ => (hA τ hτ).continuousOn_lead) (fun τ hτ => (hA τ hτ).continuousOn_zero)
    (fun τ hτ => (hA τ hτ).exists_bound) hcA hcB
  have hc := cont hA hcA hcB
  have hc' := cont hA' hcA' hcB'
  set D := fun τ => fieldOperator (A τ) (B τ)
  set D' := fun τ => fieldOperator (A' τ) (B' τ)
  obtain ⟨N, g, g', hg⟩ := (realisation d).exists_common_subdivision (D := D) (D' := D')
    (fun t ht => (hA t ht).realises) (fun t ht => (hA t ht).isFredholm) hc
    (fun t ht => (hA' t ht).realises) (fun t ht => (hA' t ht).isFredholm) hc'
  obtain ⟨hn0, hn1, hnm, hnI⟩ := uniformNode_spec N
  have hlast : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
  have hfr := hg 0 0 ⟨le_of_eq (by simp [hn0]), (hnI _).1⟩
  have hlr := hg (Fin.last N) 1 ⟨(hnI _).2, le_of_eq (by rw [hlast, hn1])⟩
  have hnode : ∀ i : Fin N, uniformNode N i.succ.castSucc ∈ uniformPart N i.castSucc ∧
      uniformNode N i.succ.castSucc ∈ uniformPart N i.succ := fun i =>
    ⟨⟨hnm.monotone (Fin.castSucc_le_castSucc_iff.2 Fin.castSucc_lt_succ.le),
      le_of_eq (by rw [Fin.succ_castSucc])⟩, le_rfl, hnm.monotone Fin.castSucc_lt_succ.le⟩
  have sub : ∀ {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ},
      IsSupContinuous S (Icc 0 1) → K ⊆ Icc 0 1 → IsSupContinuous S K :=
    fun h hK τ hτ ε hε => (h τ (hK hτ) ε hε).filter_mono (nhdsWithin_mono _ hK)
  have frame : ∀ K ⊆ Icc (0 : ℝ) 1, IsCompact K → ∀ u u' : StripBorder d,
      (∀ τ ∈ K, u.IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) ∧
        u'.IsFraming (D' τ) (stripSections d) (stripTargets d) (stripForms d)) →
      ∀ᶠ T in atTop, ∀ τ ∈ K, (gluedBorder u u' T).IsFraming
        (fieldOperator (glueField (A τ) (A' τ) T) (glueField (B τ) (B' τ) T))
        (stripSections d) (stripTargets d) (stripForms d) := fun K hK hKc u u' hu =>
    eventually_atTop.2 (exists_isFraming_gluedBorder_field hKc (R := R)
      (fun τ hτ => hA τ (hK hτ)) (fun τ hτ => hA' τ (hK hτ)) (sub hcA hK) (sub hcB hK)
      (sub hcA' hK) (sub hcB' hK) (fun τ hτ => hm τ (hK hτ))
      (fun T hT τ hτ => hglue T hT τ (hK hτ)) (fun τ hτ => (hu τ hτ).1) (fun τ hτ => (hu τ hτ).2))
  have sign : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u v u' v' : StripBorder d,
      u.IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) →
      v.IsFraming (D τ) (stripSections d) (stripTargets d) (stripForms d) →
      u'.IsFraming (D' τ) (stripSections d) (stripTargets d) (stripForms d) →
      v'.IsFraming (D' τ) (stripSections d) (stripTargets d) (stripForms d) →
      ∀ᶠ T in atTop, relSign (fieldOperator (glueField (A τ) (A' τ) T)
          (glueField (B τ) (B' τ) T)) (stripSections d) (stripTargets d)
          (stripForms d) (gluedBorder u u' T) (gluedBorder v v' T) =
        (-1) ^ ((u.m + v.m) * (u'.m + u'.n)) *
          relSign (D τ) (stripSections d) (stripTargets d) (stripForms d) u v *
          relSign (D' τ) (stripSections d) (stripTargets d) (stripForms d) u' v' :=
    fun τ hτ u v u' v' hu hv hu' hv' => eventually_atTop.2 (exists_relSign_gluedBorder_field
      (hA τ hτ) (hA' τ hτ) (hm τ hτ).1 (hm τ hτ).2 (fun T hT => hglue T hT τ hτ) hu hv hu' hv')
  filter_upwards [eventually_gt_atTop |R|,
    eventually_all.2 fun i => frame _ (uniformPart_subset N i) isCompact_Icc (g i) (g' i) (hg i),
    frame {0} (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)) isCompact_singleton f f'
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact ⟨hf, hf'⟩),
    frame {1} (singleton_subset_iff.2 (right_mem_Icc.2 zero_le_one)) isCompact_singleton b b'
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact ⟨hb, hb'⟩),
    sign 0 (left_mem_Icc.2 zero_le_one) f (g 0) f' (g' 0) hf hfr.1 hf' hfr.2,
    eventually_all.2 fun i : Fin N => sign _ (hnI i.succ.castSucc) (g i.castSucc) (g i.succ)
      (g' i.castSucc) (g' i.succ) (hg _ _ (hnode i).1).1 (hg _ _ (hnode i).2).1
      (hg _ _ (hnode i).1).2 (hg _ _ (hnode i).2).2,
    sign 1 (right_mem_Icc.2 zero_le_one) (g (Fin.last N)) b (g' (Fin.last N)) b' hlr.1 hb hlr.2
      hb'] with T hT hfrs hfr0 hfr1 hs0 hsi hs1
  refine ⟨?_, hfr0 0 rfl, hfr1 1 rfl⟩
  have hcg := cont (fun τ hτ => hglue T hT τ hτ) (hcA.glue hcA' T) (hcB.glue hcB' T)
  have cs : (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) = stripSections d := rfl
  have ct : (targetSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) = stripTargets d := rfl
  have hσg := (realisation d).transportSign_of_uniform (fun t ht => (hglue T hT t ht).realises)
    (fun t ht => (hglue T hT t ht).isFredholm) hcg (g := fun i => gluedBorder (g i) (g' i) T) hfrs
    (gluedBorder f f' T) (gluedBorder b b' T)
  have hσ₁ := (realisation d).transportSign_of_uniform (fun t ht => (hA t ht).realises)
    (fun t ht => (hA t ht).isFredholm) hc (fun i τ hτ => (hg i τ hτ).1) f b
  have hσ₂ := (realisation d).transportSign_of_uniform (fun t ht => (hA' t ht).realises)
    (fun t ht => (hA' t ht).isFredholm) hc' (fun i τ hτ => (hg i τ hτ).2) f' b'
  simp only [cs, ct] at hσg hσ₁ hσ₂
  rw [hσ.eq_sign hσ₁,
    hσ'.eq_sign hσ₂]
  have hlin : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : sectionSubmodule d => D' τ u :=
    fun τ hτ => (hA' τ hτ).realises.isLinearMap
  have hq : ∀ i, (-1 : ℤ) ^ ((g' i).m + (g' i).n) = (-1) ^ (b'.m + b'.n) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact IsFraming.neg_one_pow_eq (hlin 1 (right_mem_Icc.2 zero_le_one)) hlr.2 hb'
    | cast j ih =>
      exact (IsFraming.neg_one_pow_eq (hlin _ (hnI _)) (hg _ _ (hnode j).1).2
        (hg _ _ (hnode j).2).2).trans ih
  have hq0 : (-1 : ℤ) ^ (f'.m + f'.n) = (-1) ^ (b'.m + b'.n) :=
    (IsFraming.neg_one_pow_eq (hlin 0 (left_mem_Icc.2 zero_le_one)) hf' hfr.2).trans (hq 0)
  have tel := prod_sign_reorder f.m b.m (fun i => (g i).m) (fun i => (g' i).m + (g' i).n)
    (fun i : Fin N => relSign (D (uniformNode N i.succ.castSucc)) (stripSections d)
      (stripTargets d) (stripForms d) (g i.castSucc) (g i.succ))
    (fun i : Fin N => relSign (D' (uniformNode N i.succ.castSucc)) (stripSections d)
      (stripTargets d) (stripForms d) (g' i.castSucc) (g' i.succ))
    (relSign (D 0) (stripSections d) (stripTargets d) (stripForms d) f (g 0))
    (relSign (D 1) (stripSections d) (stripTargets d) (stripForms d) (g (Fin.last N)) b)
    (relSign (D' 0) (stripSections d) (stripTargets d) (stripForms d) f' (g' 0))
    (relSign (D' 1) (stripSections d) (stripTargets d) (stripForms d) (g' (Fin.last N)) b')
    hq hq0
  rw [hs0, hs1, Finset.prod_congr rfl fun i _ => hsi i, tel] at hσg
  rwa [pow_add, mul_comm f.m, pow_mul, hq0, ← pow_mul, mul_comm _ f.m, ← pow_add, ← add_mul]

end FloerAnalysis.Orientation
