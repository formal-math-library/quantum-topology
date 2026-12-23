/-
An insertion without zeros keeps orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Path

/-!
# Insertions without zeros

An insertion without zeros is a change of frame that is one on the edges and at the ends.  Such a
change is joined to one, so the insertion keeps every orientation, as the trivial one does.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.congr`: orientations see potentials on the strip only.
* `FloerAnalysis.Orientation.IsInsertion.isInsertionSign_one`: the sign without zeros is one.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ}

/-- The normal form depends on the potential on the strip only. -/
theorem modelOperator_congr {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (he : EqOn S S' strip) :
    modelOperator S = modelOperator S' := by
  funext ξ q
  by_cases hq : q ∈ strip
  · simp only [modelOperator, fieldOperator_apply _ _ _ hq, he hq]
  · simp only [modelOperator, fieldOperator_of_notMem _ _ _ hq]

/-- Potentials are given by their values on the strip. -/
theorem IsPotential.congr {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPotential a b S) (he : EqOn S' S strip) : IsPotential a b S' :=
  isPotential_of_endLimits (hS.contDiffOn.congr he)
    (hS.endLimit_left.congr (T₀ := 0) fun _ hq _ => he hq)
    (hS.endLimit_right.congr (T₀ := 0) fun _ hq _ => he hq)

/-- An orientation sees a potential on the strip only. -/
theorem IsModelSign.congr {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign a b sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) (he : EqOn S' S strip)
    {f : StripBorder d} (hf : IsModelFraming f S) : sgn S' f = sgn S f := by
  classical
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => if τ = 0 then S else S'
  have hγ : ∀ τ, EqOn (γ τ) S strip := fun τ => by
    simp only [γ]
    split
    exacts [fun _ _ => rfl, he]
  have hf' : IsModelFraming f S' := by
    unfold IsModelFraming
    rwa [modelOperator_congr he]
  have e := hs.transport γ f f 1 (fun τ _ => hS.congr (hγ τ))
    ((isSupContinuous_const S).congr fun τ _ => hγ τ) (by simpa [γ] using hf)
    (by simpa [γ] using hf') ?_
  · simpa [γ] using e
  rw [show (fun τ => modelOperator (γ τ)) = fun _ => modelOperator S from
    funext fun τ => modelOperator_congr (hγ τ)]
  exact transportSign_of_framing (realisation d)
    (fun _ _ => (stripModel d).realises a b S ha hb hS)
    (fun _ _ => (stripModel d).isFredholm a b S ha hb hS) continuousOn_const fun _ _ => hf

/-- A change of frame is an insertion without zeros. -/
theorem isInsertion_of_isChange {M S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : IsChange M)
    (hS : IsPotential a b S) (p : Fin 0 → ℝ × ℝ) (v : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ) :
    IsInsertion a b S (changePotential M S) M p v where
  potential := hS
  potential' := by simpa [shiftEnd_zero] using hM.isPotential hS
  contDiffOn := hM.contDiffOn
  map_smul_I q hq := commute_mulI_iff.1 (hM.commute q hq)
  edges t := ⟨hM.edge _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (Or.inl rfl),
    hM.edge _ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ (Or.inr rfl)⟩
  left := (hM.endLimit (-1)).convergesAtEnd
  right := ((hM.endLimit 1).congr_limit fun s _ => zeroRotation_zero s).convergesAtEnd
  injective := Function.injective_of_subsingleton p
  interior k := k.elim0
  bijective q hq _ := ContinuousLinearMap.isUnit_iff_bijective.1 (hM.isUnit q hq)
  surjective k := k.elim0
  eq_zero_iff k := k.elim0
  simpleZero k := k.elim0
  apply_smul_I k := k.elim0
  operator_comp ξ hξ :=
    (intertwines_changePotential hM.contDiffOn hM.commute hM.isUnit).operator_comp
      (hξ.1.2.1.differentiableOn (by simp))

namespace IsInsertion

variable {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin 0 → ℝ × ℝ}
  {v : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ}

/-- An insertion without zeros is a change of frame. -/
theorem isChange (h : IsInsertion a b S S' M p v) : IsChange M where
  contDiffOn := h.contDiffOn
  isUnit q hq := h.isUnit hq fun ⟨k, _⟩ => k.elim0
  commute _ hq := h.commute hq
  edge q _ hs := by
    rcases hs with e | e
    · rw [show q = (0, q.2) from Prod.ext e rfl]; exact (h.edges q.2).1
    · rw [show q = (1, q.2) from Prod.ext e rfl]; exact (h.edges q.2).2
  endLimit σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact h.endLimit_right.congr_limit fun s _ => (zeroRotation_zero s).symm
    · exact h.endLimit_left.congr_limit fun s _ => (zeroRotation_zero s).symm

/-- **An insertion without zeros keeps orientations.** -/
theorem isInsertionSign_one (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign a b sgn) : IsInsertionSign sgn sgn S S' M p v 1 := by
  have hs' : IsModelSign a (shiftEnd ((0 : ℕ) : ℤ) b) sgn := by simpa [shiftEnd_zero] using hs
  obtain ⟨Q, hQ0, hQ1, hQ, hQc⟩ := h.isChange.joined_one
  have hins : ∀ τ ∈ Icc (0 : ℝ) 1, IsInsertion a b S (changePotential (Q τ) S) (Q τ) p v :=
    fun τ hτ => isInsertion_of_isChange (hQ τ hτ) h.potential p v
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hη : IsInsertionSign sgn sgn S (changePotential (Q 0) S) (Q 0) p v 1 := by
    obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding ha hb h.potential (finite_range p)
    have hfix : ∀ ξ : ℝ × ℝ → Fin d → ℂ, (∀ x ∉ strip, ξ x = 0) → fieldMul (Q 0) ξ = ξ :=
      fun ξ hξ => funext fun x => by
        by_cases hx : x ∈ strip
        · rw [fieldMul_apply, hQ0 hx]; rfl
        · rw [fieldMul_apply, hξ x hx, map_zero]
    have hlift : IsLift (Q 0) f f.Q := ⟨hf.2.1, fun ξ hξ => congrArg f.Q (hfix ξ hξ.1.1)⟩
    refine (hins 0 h0).isInsertionSign_of_eq ha hb hs hs' hf hlift ?_
    have hg := (hins 0 h0).isFraming_of_isLift ha hb hf hlift
    have hS0 : EqOn (changePotential (Q 0) S) S strip := fun x hx => by
      have hz : fderivWithin ℝ (Q 0) strip x = 0 := by
        rw [fderivWithin_congr hQ0 (hQ0 hx), fderivWithin_fun_const]
        rfl
      simp [changePotential, dbarField, hz, hQ0 hx]
    have hgS : IsModelFraming (StripRep.sphereSumBorder f (Q 0) f.Q p v) S := by
      unfold IsModelFraming
      rw [← modelOperator_congr hS0]
      exact hg
    rw [hs.congr ha hb h.potential hS0 hgS, one_mul, hs.mul_relSign S f _ h.potential hf hgS]
    refine mul_right_eq_self₀.2 (Or.inl ?_)
    obtain ⟨m₀, n₀, ψ, Qf, Mf⟩ := f
    have hg' : Border.IsFraming
        (StripRep.sphereSumBorder (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d) (Q 0) Qf p v)
        (modelOperator S) (sectionSubmodule d) (targetSubmodule d) (stripForms d) := hgS
    refine (relSign_reindex (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (f := (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d))
      (g := StripRep.sphereSumBorder (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d) (Q 0) Qf p v)
      ((stripModel d).realises a b S ha hb h.potential).isLinearMap rfl rfl 1 1 (fun j => ?_)
      (fun u i => ?_) (fun i j => ?_) hg').trans (by simp)
    · refine Eq.trans ?_ (Fin.append_left (fun j => fieldMul (Q 0) (ψ j))
        (Border.ofComplex id 0 0 Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).ψ j).symm
      exact (hfix (ψ j) (hf.1 j).1).symm
    · exact (Fin.append_left (Qf u)
        ((Border.ofComplex id 0 0 Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).Q u)
        i).symm
    · refine Eq.symm ?_
      show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n₀ => Fin.addCases (motive := fun _ => ℝ) (Mf i₁)
          (0 : Fin (0 * 2) → ℝ) (Fin.castAdd (0 * 2) j))
        (fun i₂ : Fin (0 * 2) => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m₀ → ℝ)
          ((Border.ofComplex id 0 0 Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).M i₂)
          (Fin.castAdd (0 * 2) j)) (Fin.castAdd (0 * 2) i) = Mf i j
      rw [Fin.addCases_left, Fin.addCases_left]
  have key := IsInsertionSign.of_path (S := fun _ => S) (S' := fun τ => changePotential (Q τ) S)
    (M := Q) (p := fun _ => p) (v := fun _ => v) ha hb hins (isSupContinuous_const S)
    (isSupContinuous_changePotential hQ hQc h.potential) hQc.1 continuousOn_const
    continuousOn_const hs hs' hη
  intro f R hf hR
  have hR1 : IsLift (Q 1) f R := ⟨hR.mem, fun ξ hξ => by
    refine Eq.trans (congrArg R (funext fun x => ?_)) (hR.eq ξ hξ)
    by_cases hx : x ∈ strip
    · rw [hQ1 hx]
    · rw [hξ.1.1 x hx, map_zero, map_zero]⟩
  have e := key f R hf hR1
  have hsum : StripRep.sphereSumBorder f (Q 1) R p v = StripRep.sphereSumBorder f M R p v := by
    have : (fun j x => Q 1 x (f.ψ j x)) = fun j x => M x (f.ψ j x) := funext fun j => funext
      fun x => by
        by_cases hx : x ∈ strip
        · rw [hQ1 hx]
        · rw [(hf.1 j).1 x hx, map_zero, map_zero]
    simp only [StripRep.sphereSumBorder, this]
  have hSe : EqOn S' (changePotential (Q 1) S) strip := fun x hx => by
    have hi : Intertwines S S' (Q 1) := intertwines_of_operator_comp
      h.potential.contDiffOn.continuousOn h.potential'.contDiffOn.continuousOn
      (hQ 1 h1).contDiffOn (hQ 1 h1).commute fun ξ hξ => by
        have e1 : ∀ ζ : ℝ × ℝ → Fin d → ℂ, (∀ x ∉ strip, ζ x = 0) →
            fieldMul (Q 1) ζ = fieldMul M ζ := fun ζ hζ => funext fun y => by
          by_cases hy : y ∈ strip
          · rw [fieldMul_apply, fieldMul_apply, hQ1 hy]
          · rw [fieldMul_apply, fieldMul_apply, hζ y hy, map_zero, map_zero]
        rw [e1 ξ hξ.1.1, e1 _ fun y hy => fieldOperator_of_notMem _ _ _ hy]
        exact h.operator_comp ξ hξ
    exact hi.eq_changePotential hx ((hQ 1 h1).isUnit x hx)
  have hg1 := (hins 1 h1).isFraming_of_isLift ha hb hf hR1
  rw [hsum] at e hg1
  rw [hs'.congr ha (isGeneric_shiftEnd _ hb) (hins 1 h1).potential' hSe hg1]
  exact e

end IsInsertion

end FloerAnalysis.Orientation
