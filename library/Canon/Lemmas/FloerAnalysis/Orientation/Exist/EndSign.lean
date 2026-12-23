/-
An orientation of the normal forms with given ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ModelSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming

/-!
# Orientations over a convex set of potentials

The potentials with given ends being convex, an orientation of one of their normal forms extends
by transport along segments to all of them, and two orientations differ by one sign.

## Main definitions

* `FloerAnalysis.Orientation.ModelRealisation`: normal forms realised by Fredholm operators.

## Main results

* `FloerAnalysis.Orientation.exists_isModelSign`: each pair of ends has an orientation.
* `FloerAnalysis.Orientation.IsModelSign.exists_eq_mul`: two orientations differ by one sign.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The operators `L` realise the normal forms of all potentials with generic ends by Fredholm
operators, continuously in the potential. -/
structure ModelRealisation
    (R : Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d) W E)
    (L : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → W →L[ℝ] E) : Prop where
  realises : ∀ a b S, IsGeneric a → IsGeneric b → IsPotential a b S →
    R.Realises (modelOperator S) (L S)
  isFredholm : ∀ a b S, IsGeneric a → IsGeneric b → IsPotential a b S → IsFredholm (L S)
  continuousOn : ∀ {P : Type} [TopologicalSpace P] (K : Set P) (S : P → ℝ × ℝ → _) (a b),
    IsGeneric a → IsGeneric b → (∀ τ ∈ K, IsPotential a b (S τ)) → IsSupContinuous S K →
      ContinuousOn (fun τ => L (S τ)) K

variable {R : Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d) W E}
  {L : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → W →L[ℝ] E} {a b : Fin d → ℝ}

/-- One border that frames a whole path transports with the sign one. -/
theorem transportSign_of_framing {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (R : Realisation U0 T0 Q0 W E) {Dt : ℝ → U → T} {Lt : ℝ → W →L[ℝ] E}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (Dt τ) (Lt τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (Lt τ)) (hc : ContinuousOn Lt (Icc 0 1))
    {f : Border U T} (hf : ∀ τ ∈ Icc (0 : ℝ) 1, f.IsFraming (Dt τ) U0 T0 Q0) :
    TransportSign Dt (U0 : Set U) T0 Q0 f f 1 := by
  refine ⟨fun τ hτ => R.isLinearOn (hR τ hτ), 0, ![0, 1], fun _ => f, rfl, rfl, ?_,
    fun i τ hτ => hf τ ?_, fun i w hw y => ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    show (0 : ℝ) < 1
    exact one_pos
  · obtain rfl : i = 0 := Fin.eq_zero i
    exact hτ
  · obtain rfl : i = 0 := Fin.eq_zero i
    exact R.continuousOn_solve hR hL hc hf w hw y
  · rw [relSign_self (hf 0 (left_mem_Icc.2 zero_le_one)) U0.zero_mem T0.zero_mem
        (hR 0 (left_mem_Icc.2 zero_le_one)).isLinearMap.map_zero,
      relSign_self (hf 1 (right_mem_Icc.2 zero_le_one)) U0.zero_mem T0.zero_mem
        (hR 1 (right_mem_Icc.2 zero_le_one)).isLinearMap.map_zero]
    simp

namespace ModelRealisation

variable (hM : ModelRealisation R L)
include hM

/-- A path of potentials transports any border to any other by some sign. -/
theorem exists_transportSign (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) (hc : IsSupContinuous S (Icc 0 1))
    (f g : StripBorder d) : ∃ s : ℤ, TransportSign (fun τ => modelOperator (S τ)) (stripSections d)
      (stripTargets d) (stripForms d) f g s :=
  R.exists_transportSign (fun τ hτ => hM.realises a b _ ha hb (hS τ hτ))
    (fun τ hτ => hM.isFredholm a b _ ha hb (hS τ hτ))
    (hM.continuousOn _ S a b ha hb hS hc) f g

/-- Two paths of potentials with the same ends transport by the same sign. -/
theorem transportSign_eq (ha : IsGeneric a) (hb : IsGeneric b)
    {S S' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) (hc : IsSupContinuous S (Icc 0 1))
    (hS' : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S' τ)) (hc' : IsSupContinuous S' (Icc 0 1))
    (h0 : S 0 = S' 0) (h1 : S 1 = S' 1) {f g : StripBorder d} (hf : IsModelFraming f (S 0))
    (hg : IsModelFraming g (S 1)) {s s' : ℤ}
    (hs : TransportSign (fun τ => modelOperator (S τ)) (stripSections d) (stripTargets d)
      (stripForms d) f g s)
    (hs' : TransportSign (fun τ => modelOperator (S' τ)) (stripSections d) (stripTargets d)
      (stripForms d) f g s') : s = s' := by
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let H : ℝ × ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z p =>
    (1 - z.1) • S z.2 p + z.1 • S' z.2 p
  have hH : ∀ z ∈ K, IsPotential a b (H z) := fun z hz =>
    convex_isPotential a b (hS _ hz.2) (hS' _ hz.2) (sub_nonneg.2 hz.1.2) hz.1.1
      (sub_add_cancel 1 z.1)
  have hHc : IsSupContinuous H K := by
    refine IsSupContinuous.combination (u := fun z : ℝ × ℝ => 1 - z.1) (v := fun z => z.1)
      (S := fun z => S z.2) (S' := fun z => S' z.2) (continuousOn_const.sub continuousOn_fst)
      continuousOn_fst (hc.comp continuousOn_snd fun z hz => hz.2)
      (hc'.comp continuousOn_snd fun z hz => hz.2) (fun z hz => ?_) (fun z hz => ?_)
    · exact (hS _ hz.2).exists_bound
    · exact (hS' _ hz.2).exists_bound
  have e0 : ∀ σ, H (σ, 0) = S 0 := fun σ => by
    funext p
    simp only [H, ← h0]
    module
  have e1 : ∀ σ, H (σ, 1) = S 1 := fun σ => by
    funext p
    simp only [H, ← h1]
    module
  refine R.transportSign_eq_of_square (D := fun z => modelOperator (H z))
    (L := fun z => L (H z)) (fun z hz => hM.realises a b _ ha hb (hH z hz))
    (fun z hz => hM.isFredholm a b _ ha hb (hH z hz))
    (hM.continuousOn K H a b ha hb hH hHc) (f0 := f) (f1 := g)
    (fun σ _ => by rw [e0]; exact hf) (fun σ _ => by rw [e1]; exact hg) ?_ ?_
  · rw [show (fun τ => modelOperator (H (0, τ))) = fun τ => modelOperator (S τ) from
      funext fun τ => congrArg modelOperator (funext fun p => by simp only [H]; module)]
    exact hs
  · rw [show (fun τ => modelOperator (H (1, τ))) = fun τ => modelOperator (S' τ) from
      funext fun τ => congrArg modelOperator (funext fun p => by simp only [H]; module)]
    exact hs'

/-- A border transports to another along the constant path by their relative sign. -/
theorem transportSign_const (ha : IsGeneric a) (hb : IsGeneric b) {S} (hS : IsPotential a b S)
    {f g : StripBorder d} (hf : IsModelFraming f S) :
    TransportSign (fun _ => modelOperator S) (stripSections d) (stripTargets d) (stripForms d)
      f g (modelRelSign S f g) := by
  have hR := hM.realises a b S ha hb hS
  obtain ⟨hl, N, r, w, h0, h1, hm, hfr, hc, -⟩ := transportSign_of_framing (f := f) R
    (fun _ _ => hR) (fun _ _ => hM.isFredholm a b S ha hb hS) continuousOn_const (fun _ _ => hf)
  refine ⟨hl, 0, ![0, 1], fun _ => f, rfl, rfl, ?_, fun i _ _ => hf, fun i v hv y =>
    ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    show (0 : ℝ) < 1
    exact one_pos
  · show relSign (modelOperator S) (sectionSubmodule d : Set _) (targetSubmodule d : Set _)
        (stripForms d) f f * _ * _ = _
    rw [relSign_self (U0 := (sectionSubmodule d : Set _)) hf (sectionSubmodule d).zero_mem
      (targetSubmodule d).zero_mem hR.isLinearMap.map_zero]
    simp

/-- **Orientations for given ends.**  One framing of one normal form orients all of them. -/
theorem exists_isModelSign (ha : IsGeneric a) (hb : IsGeneric b) :
    ∃ sgn, IsModelSign a b sgn := by
  classical
  obtain ⟨S₀, hS₀, -⟩ := exists_static_potential a b
  obtain ⟨f₀, hf₀⟩ := R.exists_framing (hM.realises a b S₀ ha hb hS₀)
    (hM.isFredholm a b S₀ ha hb hS₀)
  let seg : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℝ → ℝ × ℝ →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun S τ p => (1 - τ) • S₀ p + τ • S p
  have hseg : ∀ {S}, IsPotential a b S → (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (seg S τ)) ∧
      IsSupContinuous (seg S) (Icc 0 1) ∧ seg S 0 = S₀ ∧ seg S 1 = S := by
    intro S hS
    obtain ⟨C, hC⟩ := hS.exists_bound
    obtain ⟨C₀, hC₀⟩ := hS₀.exists_bound
    refine ⟨fun τ hτ => convex_isPotential a b hS₀ hS (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel 1 τ),
      isSupContinuous_segment continuousOn_id fun p hp =>
        (norm_sub_le _ _).trans (add_le_add (hC p hp) (hC₀ p hp)), ?_, ?_⟩ <;>
    · funext p
      simp only [seg]
      module
  have hexist : ∀ S f, IsPotential a b S → ∃ s : ℤ, TransportSign
      (fun τ => modelOperator (seg S τ)) (stripSections d) (stripTargets d) (stripForms d)
        f₀ f s :=
    fun S f hS => hM.exists_transportSign ha hb (hseg hS).1 (hseg hS).2.1 f₀ f
  let sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ := fun S f =>
    if h : IsPotential a b S then (hexist S f h).choose else 0
  have hsgn : ∀ S f, IsPotential a b S → TransportSign (fun τ => modelOperator (seg S τ))
      (stripSections d) (stripTargets d) (stripForms d) f₀ f (sgn S f) := fun S f hS => by
    simp only [sgn, dif_pos hS]
    exact (hexist S f hS).choose_spec
  have htrans : ∀ (S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f g : StripBorder d) (σ : ℤ),
      (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) → IsSupContinuous S (Icc 0 1) →
      IsModelFraming f (S 0) → IsModelFraming g (S 1) →
      TransportSign (fun τ => modelOperator (S τ)) (stripSections d) (stripTargets d)
          (stripForms d) f g σ → sgn (S 1) g = σ * sgn (S 0) f := by
    intro S f g σ hS hc hf hg hσ
    have h0 := hS 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hS 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨hs0, hc0, e00, e01⟩ := hseg h0
    obtain ⟨hs1, hc1, e10, e11⟩ := hseg h1
    let c : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t =>
      if t ≤ 1 / 2 then seg (S 0) (2 * t) else S (2 * t - 1)
    have hcp : ∀ t ∈ Icc (0 : ℝ) 1, IsPotential a b (c t) := fun t ht => by
      simp only [c]
      split
      · exact hs0 _ ⟨by linarith [ht.1], by linarith⟩
      · exact hS _ ⟨by linarith, by linarith [ht.2]⟩
    have hcc : IsSupContinuous c (Icc 0 1) := by
      rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
      refine IsSupContinuous.union isClosed_Icc isClosed_Icc ?_ ?_
      · refine (hc0.comp (g := fun t => 2 * t) (continuousOn_const.mul continuousOn_id) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht p _ => ?_
        simp only [c, if_pos ht.2]
      · refine (hc.comp (g := fun t => 2 * t - 1)
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht p _ => ?_
        by_cases h : t ≤ 1 / 2
        · obtain rfl : t = 1 / 2 := le_antisymm h ht.1
          simp [c, e01]
        · simp only [c, if_neg h]
    have hcomp := TransportSign.trans (D := fun τ => modelOperator (seg (S 0) τ))
      (D' := fun τ => modelOperator (S τ))
      (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (hM.realises a b _ ha hb (hs0 1 (right_mem_Icc.2 zero_le_one))).isLinearMap
      (by simp [e01]) (f1 := f) (by rw [e01]; exact hf) (hsgn _ f h0) hσ
    have hcomp' : TransportSign (fun t => modelOperator (c t)) (stripSections d)
        (stripTargets d) (stripForms d) f₀ g (sgn (S 0) f * σ) := by
      rw [show (fun t => modelOperator (c t)) = fun t =>
        if t ≤ 1 / 2 then modelOperator (seg (S 0) (2 * t)) else modelOperator (S (2 * t - 1)) from
        funext fun t => by simp only [c]; split <;> rfl]
      exact hcomp
    have ec0 : c 0 = S₀ := by simp [c, e00]
    have ec1 : c 1 = S 1 := by norm_num [c]
    have := hM.transportSign_eq ha hb hcp hcc hs1 hc1 (ec0.trans e10.symm) (ec1.trans e11.symm)
      (f := f₀) (g := g) (by rw [ec0]; exact hf₀) (by rw [ec1]; exact hg) hcomp' (hsgn _ g h1)
    rw [← this, mul_comm]
  refine ⟨sgn, fun S f hS hf => ?_, fun S f g hS hf hg => ?_, htrans⟩
  · obtain ⟨hs, -, e0, e1⟩ := hseg hS
    exact Int.isUnit_iff.1 (TransportSign.isUnit
      (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (D := fun τ => modelOperator (seg S τ))
      (fun τ hτ => (hM.realises a b _ ha hb (hs τ hτ)).isLinearMap) (hsgn S f hS)
      (by rw [e0]; exact hf₀) (by rw [e1]; exact hf))
  · rw [mul_comm]
    exact htrans (fun _ => S) f g _ (fun _ _ => hS)
      (fun _ _ ε hε => Filter.Eventually.of_forall fun _ p _ => by simp [hε.le]) hf hg
      (hM.transportSign_const ha hb hS hf)

end ModelRealisation

/-- Two orientations for the same ends differ by one sign. -/
theorem IsModelSign.exists_eq_mul (hM : ModelRealisation R L) (ha : IsGeneric a)
    (hb : IsGeneric b) {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a b sgn) (h' : IsModelSign a b sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ S f, IsPotential a b S → IsModelFraming f S →
      sgn' S f = η * sgn S f := by
  obtain ⟨S₀, hS₀, -⟩ := exists_static_potential a b
  obtain ⟨f₀, hf₀⟩ := R.exists_framing (hM.realises a b S₀ ha hb hS₀)
    (hM.isFredholm a b S₀ ha hb hS₀)
  refine ⟨sgn S₀ f₀ * sgn' S₀ f₀, ?_, fun S f hS hf => ?_⟩
  · rcases h.eq_one_or _ _ hS₀ hf₀ with e | e <;>
      rcases h'.eq_one_or _ _ hS₀ hf₀ with e' | e' <;> simp [e, e']
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨C₀, hC₀⟩ := hS₀.exists_bound
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀ p + τ • S p
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (γ τ) := fun τ hτ =>
    convex_isPotential a b hS₀ hS (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hγc : IsSupContinuous γ (Icc 0 1) := isSupContinuous_segment continuousOn_id fun p hp =>
    (norm_sub_le _ _).trans (add_le_add (hC p hp) (hC₀ p hp))
  have e0 : γ 0 = S₀ := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S := funext fun p => by simp only [γ]; module
  obtain ⟨σ, hσ⟩ := hM.exists_transportSign ha hb hγ hγc f₀ f
  have a1 := h.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  have a2 := h'.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  rw [e0, e1] at a1 a2
  rw [a1, a2]
  rcases h.eq_one_or _ _ hS₀ hf₀ with e | e <;> simp [e] <;> ring

end FloerAnalysis.Orientation
