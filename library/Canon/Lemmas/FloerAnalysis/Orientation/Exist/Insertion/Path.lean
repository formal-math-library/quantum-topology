/-
The sign of an insertion is constant along paths of insertions.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Avoiding
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Paths of insertions

Along a path of insertions, continuous uniformly on the strip with continuous zeros and
coordinates, a framing off the zeros is carried to a continuous path of framings.  So both
orientations are constant along it, and so is the sign of the insertion.

## Main results

* `FloerAnalysis.Orientation.IsInsertionSign.of_path`: the sign is constant along paths.
-/

open Set Filter Topology MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : ℝ → Fin n → ℝ × ℝ} {v : ℝ → Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- A uniformly continuous family is continuous at each point of the strip. -/
theorem IsSupContinuous.continuousOn_apply {P F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup F] {G : P → ℝ × ℝ → F} {K : Set P} (hG : IsSupContinuous G K) {x : ℝ × ℝ}
    (hx : x ∈ strip) : ContinuousOn (fun τ => G τ x) K := by
  intro τ₀ hτ₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hG τ₀ hτ₀ (ε / 2) (half_pos hε)] with τ h
  exact ((dist_eq_norm _ _).trans_le (h x hx)).trans_lt (half_lt_self hε)

open Classical in
/-- The class of an admitted right-hand side, zero for others. -/
def targetClass (g : ℝ × ℝ → Fin d → ℂ) : StripE d :=
  if h : g ∈ targetSubmodule d then (realisation d).tgt ⟨g, h⟩ else 0

/-- The value on an admitted right-hand side. -/
theorem targetClass_of_mem {g : ℝ × ℝ → Fin d → ℂ} (h : g ∈ targetSubmodule d) :
    targetClass g = (realisation d).tgt ⟨g, h⟩ :=
  dif_pos h

/-- A right-hand side multiplied by a uniformly continuous family varies continuously in `L⁴`. -/
theorem continuousOn_targetClass_fieldMul {K : Set ℝ} (hM : IsSupContinuous M K)
    (g : targetSubmodule d)
    (hg : ∀ τ ∈ K, fieldMul (M τ) (g : ℝ × ℝ → Fin d → ℂ) ∈ targetSubmodule d) :
    ContinuousOn (fun τ => targetClass (fieldMul (M τ) (g : ℝ × ℝ → Fin d → ℂ))) K := by
  intro τ₀ hτ₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set N := ‖((realisation d).tgt g : StripE d)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  filter_upwards [hM τ₀ hτ₀ (ε / (N + 1)) (by positivity), self_mem_nhdsWithin] with τ h hτ
  rw [dist_eq_norm (E := StripE d), targetClass_of_mem (hg τ hτ), targetClass_of_mem (hg τ₀ hτ₀)]
  have hle : ‖(realisation d).tgt ⟨_, hg τ hτ⟩ - (realisation d).tgt ⟨_, hg τ₀ hτ₀⟩‖ ≤
      ε / (N + 1) * N := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((realisation d).tgt ⟨_, hg τ hτ⟩)
        ((realisation d).tgt ⟨_, hg τ₀ hτ₀⟩),
      targetEmb_ae_eq (p := 4) four_ne_top ⟨_, hg τ hτ⟩,
      targetEmb_ae_eq (p := 4) four_ne_top ⟨_, hg τ₀ hτ₀⟩,
      targetEmb_ae_eq (p := 4) four_ne_top g, CR.ae_mem_strip] with x h₁ h₂ h₃ h₄ hx
    rw [h₁, Pi.sub_apply]
    change ‖targetEmb four_ne_top _ x - targetEmb four_ne_top _ x‖ ≤
      _ * ‖targetEmb four_ne_top g x‖
    rw [h₂, h₃, h₄]
    show ‖M τ x _ - M τ₀ x _‖ ≤ _
    rw [← sub_apply]
    exact ((M τ x - M τ₀ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _))
  refine hle.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- A framing of all members that avoids their zeros has constant signs before and after. -/
theorem sign_eq_of_path (ha : IsGeneric a) (hb : IsGeneric b)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsInsertion a b (S τ) (S' τ) (M τ) (p τ) (v τ))
    (hS : IsSupContinuous S (Icc 0 1)) (hS' : IsSupContinuous S' (Icc 0 1))
    (hMc : IsSupContinuous M (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hs : IsModelSign a b sgn)
    (hs' : IsModelSign a (shiftEnd n b) sgn') {f : StripBorder d} {q : Fin f.n → ℝ × ℝ}
    {ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : ∀ τ ∈ Icc (0 : ℝ) 1, IsModelFraming f (S τ))
    (hq : ∀ τ ∈ Icc (0 : ℝ) 1, Avoids f (range (p τ)) q ℓ) :
    sgn (S 1) f = sgn (S 0) f ∧
      sgn' (S' 1) (StripRep.sphereSumBorder f (M 1) (liftForms (M 1) q ℓ) (p 1) (v 1)) =
        sgn' (S' 0) (StripRep.sphereSumBorder f (M 0) (liftForms (M 0) q ℓ) (p 0) (v 0)) := by
  set R := realisation d
  have hb' : IsGeneric (shiftEnd (n : ℤ) b) := isGeneric_shiftEnd _ hb
  have hL : ∀ τ ∈ Icc (0 : ℝ) 1, (modelMap d (S τ)).IsFredholm := fun τ hτ =>
    (stripModel d).isFredholm a b _ ha hb (h τ hτ).potential
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (modelOperator (S τ)) (modelMap d (S τ)) :=
    fun τ hτ => (stripModel d).realises a b _ ha hb (h τ hτ).potential
  have hL' : ∀ τ ∈ Icc (0 : ℝ) 1, (modelMap d (S' τ)).IsFredholm := fun τ hτ =>
    (stripModel d).isFredholm a _ _ ha hb' (h τ hτ).potential'
  have hR' : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (modelOperator (S' τ)) (modelMap d (S' τ)) :=
    fun τ hτ => (stripModel d).realises a _ _ ha hb' (h τ hτ).potential'
  have hc : ContinuousOn (fun τ => modelMap d (S τ)) (Icc 0 1) :=
    (stripModel d).continuousOn _ S a b ha hb (fun τ hτ => (h τ hτ).potential) hS
  have hc' : ContinuousOn (fun τ => modelMap d (S' τ)) (Icc 0 1) :=
    (stripModel d).continuousOn _ S' a _ ha hb' (fun τ hτ => (h τ hτ).potential') hS'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨(hs.transport S f f 1 (fun τ hτ => (h τ hτ).potential) hS (hf 0 h0) (hf 1 h1)
    (transportSign_of_framing R hR hL hc hf)).trans (one_mul _), ?_⟩
  obtain ⟨m₀, n₀, ψ, Qf, Mf⟩ := f
  let g : ℝ → StripBorder d := fun τ => StripRep.sphereSumBorder
    (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d) (M τ) (liftForms (M τ) q ℓ) (p τ) (v τ)
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1, IsModelFraming (g τ) (S' τ) := fun τ hτ =>
    (h τ hτ).isFraming_of_isLift ha hb (hf τ hτ) ((h τ hτ).isLift_liftForms (hq τ hτ))
  let c : ℝ → StripBorder d := fun τ =>
    Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v τ k (ξ (p τ k))) 0
  let Ψ : ℝ → Fin (m₀ + 0 * 2) → ℝ × ℝ → Fin d → ℂ := fun τ => (g τ).ψ
  let G : ℝ → (ℝ × ℝ → Fin d → ℂ) → Fin (n₀ + n * 2) → ℝ := fun τ => (g τ).Q
  let N : ℝ → Matrix (Fin (n₀ + n * 2)) (Fin (m₀ + 0 * 2)) ℝ := fun τ => (g τ).M
  let L : ℝ → Fin (n₀ + n * 2) → StripW d →L[ℝ] ℝ := fun τ i =>
    Fin.addCases (motive := fun _ => StripW d →L[ℝ] ℝ)
      (fun i : Fin n₀ => ((ℓ i).comp (Ring.inverse (M τ (q i)))).comp (evaluation d (q i)))
      (fun i : Fin (n * 2) => if (i.modNat : ℕ) = 0
        then Complex.reCLM.comp ((v τ i.divNat).comp (evaluation d (p τ i.divNat)))
        else Complex.imCLM.comp ((v τ i.divNat).comp (evaluation d (p τ i.divNat)))) i
  have hps : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k, p τ k ∈ strip := fun τ hτ k =>
    ⟨Ioo_subset_Icc_self ((h τ hτ).interior k).1, mem_univ _⟩
  have hval : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u : sectionSubmodule d,
      G τ u i = L τ i (R.emb u) := by
    intro τ hτ i u
    induction i using Fin.addCases with
    | left i =>
      refine Eq.trans (show G τ u (Fin.castAdd (n * 2) i) = liftForms (M τ) q ℓ u i from
        Fin.append_left (liftForms (M τ) q ℓ u) ((c τ).Q u) i) ?_
      simp only [L, Fin.addCases_left, ContinuousLinearMap.comp_apply, R,
        evaluation_emb d ((hq τ hτ).mem i).1]
      rfl
    | right i =>
      refine Eq.trans (show G τ u (Fin.natAdd n₀ i) = (c τ).Q u i from
        Fin.append_right (liftForms (M τ) q ℓ u) ((c τ).Q u) i) ?_
      show (if (i.modNat : ℕ) = 0 then (v τ i.divNat ((u : ℝ × ℝ → Fin d → ℂ) (p τ i.divNat))).re
        else (v τ i.divNat ((u : ℝ × ℝ → Fin d → ℂ) (p τ i.divNat))).im) = _
      simp only [L, Fin.addCases_right]
      split
      · simp only [ContinuousLinearMap.comp_apply, R, evaluation_emb d (hps τ hτ _)]
        rfl
      · simp only [ContinuousLinearMap.comp_apply, R, evaluation_emb d (hps τ hτ _)]
        rfl
  have hψc : ContinuousOn (fun τ j => targetClass (Ψ τ j)) (Icc 0 1) := by
    refine continuousOn_pi.2 fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      refine (continuousOn_targetClass_fieldMul hMc ⟨ψ j, (hf 0 h0).1 j⟩ fun τ hτ =>
        (h τ hτ).fieldMul_mem_targets ((hf 0 h0).1 j)).congr fun τ _ => congrArg targetClass ?_
      exact Fin.append_left (fun j => fieldMul (M τ) (ψ j)) (c τ).ψ j
    | right j => exact absurd (j.2.trans_le (Nat.zero_mul 2).le) (Nat.not_lt_zero _)
  have hℓc : ContinuousOn L (Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      simp only [L, Fin.addCases_left]
      refine ((continuousOn_const (c := ℓ i)).clm_comp ?_).clm_comp continuousOn_const
      intro τ hτ
      have hu := (h τ hτ).isUnit ((hq τ hτ).mem i).1 ((hq τ hτ).mem i).2
      have hi : ContinuousAt Ring.inverse (M τ (q i)) := by
        simpa using hu.unit.continuousAt_ringInverse
      exact hi.comp_continuousWithinAt (f := fun τ => M τ (q i))
        (hMc.continuousOn_apply ((hq 0 h0).mem i).1 τ hτ)
    | right i =>
      simp only [L, Fin.addCases_right]
      have he : ContinuousOn (fun τ => (v τ i.divNat).comp (evaluation d (p τ i.divNat)))
          (Icc 0 1) :=
        (continuousOn_pi.1 hv i.divNat).clm_comp
          ((continuousOn_evaluation d).comp (continuousOn_pi.1 hp i.divNat)
            fun τ hτ => hps τ hτ _)
      split
      · exact continuousOn_const.clm_comp he
      · exact continuousOn_const.clm_comp he
  have hNc : ContinuousOn N (Icc 0 1) := continuousOn_const (c := N 0)
  exact (hs'.transport S' (g 0) (g 1) 1 (fun τ hτ => (h τ hτ).potential') hS' (hg 0 h0) (hg 1 h1)
    (R.transportSign_of_varying (ψ := Ψ) (Q := G) (M := N)
      (eψ := fun τ j => targetClass (Ψ τ j)) (ℓ := L) hR' hL' hc' (fun τ hτ => hg τ hτ)
      (fun τ hτ j hj => targetClass_of_mem hj) hψc hval hℓc hNc)).trans (one_mul _)

/-- **The sign of an insertion is constant along paths.** -/
theorem IsInsertionSign.of_path (ha : IsGeneric a) (hb : IsGeneric b)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsInsertion a b (S τ) (S' τ) (M τ) (p τ) (v τ))
    (hS : IsSupContinuous S (Icc 0 1)) (hS' : IsSupContinuous S' (Icc 0 1))
    (hMc : IsSupContinuous M (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hs : IsModelSign a b sgn)
    (hs' : IsModelSign a (shiftEnd n b) sgn') {η : ℤ}
    (hη : IsInsertionSign sgn sgn' (S 0) (S' 0) (M 0) (p 0) (v 0) η) :
    IsInsertionSign sgn sgn' (S 1) (S' 1) (M 1) (p 1) (v 1) η := by
  choose! θ hθ1 hθ using fun τ hτ => (h τ hτ).exists_isInsertionSign ha hb hs hs'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  suffices hconst : ContinuousOn θ (Icc 0 1) by
    rw [(h 0 h0).isInsertionSign_unique ha hb hs hη (hθ 0 h0),
      isPreconnected_Icc.constant hconst h0 h1]
    exact hθ 1 h1
  intro τ₀ hτ₀
  obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding ha hb (h τ₀ hτ₀).potential
    (finite_range (p τ₀))
  have hfr : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, IsModelFraming f (S τ) :=
    (realisation d).eventually_isFraming
      (fun τ hτ => (stripModel d).realises a b _ ha hb (h τ hτ).potential)
      (fun τ hτ => (stripModel d).isFredholm a b _ ha hb (h τ hτ).potential)
      ((stripModel d).continuousOn _ S a b ha hb (fun τ hτ => (h τ hτ).potential) hS) hτ₀ hf
  have hav : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ i k, p τ k ≠ q i :=
    eventually_all.2 fun i => eventually_all.2 fun k =>
      ((continuousOn_pi.1 hp k τ₀ hτ₀).tendsto.eventually
        (isOpen_ne.mem_nhds fun e => (hq.mem i).2 ⟨k, e⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hfr.and hav)
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := θ τ₀))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hε)] with τ hτ hd
  set c : ℝ → ℝ := fun σ => (1 - σ) * τ₀ + σ * τ with hc
  have hc0 : c 0 = τ₀ := by simp [c]
  have hc1 : c 1 = τ := by simp [c]
  have hcm : ∀ σ ∈ Icc (0 : ℝ) 1, c σ ∈ Metric.ball τ₀ ε ∩ Icc 0 1 := fun σ hσ =>
    ((convex_ball τ₀ ε).inter (convex_Icc 0 1)) ⟨Metric.mem_ball_self hε, hτ₀⟩ ⟨hd, hτ⟩
      (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  have hm : MapsTo c (Icc 0 1) (Icc 0 1) := fun σ hσ => (hcm σ hσ).2
  have hcc : ContinuousOn c (Icc 0 1) :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  have hq' : ∀ σ ∈ Icc (0 : ℝ) 1, Avoids f (range (p (c σ))) q ℓ := fun σ hσ =>
    ⟨fun i => ⟨(hq.mem i).1, fun ⟨k, e⟩ => (hball (hcm σ hσ)).2 i k e⟩, hq.eq⟩
  obtain ⟨e, e'⟩ := sign_eq_of_path (S := fun σ => S (c σ)) (S' := fun σ => S' (c σ))
    (M := fun σ => M (c σ)) (p := fun σ => p (c σ)) (v := fun σ => v (c σ)) ha hb
    (fun σ hσ => h _ (hm hσ)) (hS.comp hcc hm) (hS'.comp hcc hm) (hMc.comp hcc hm)
    (hp.comp hcc hm) (hv.comp hcc hm) hs hs' (f := f) (q := q) (ℓ := ℓ)
    (fun σ hσ => (hball (hcm σ hσ)).1) hq'
  simp only [hc0, hc1] at e e'
  refine (h τ hτ).isInsertionSign_unique ha hb hs ((h τ hτ).isInsertionSign_of_eq ha hb hs hs'
    (hball ⟨hd, hτ⟩).1 ((h τ hτ).isLift_liftForms (hc1 ▸ hq' 1 h1)) ?_) (hθ τ hτ)
  rw [e', e]
  exact hθ τ₀ hτ₀ f _ hf ((h τ₀ hτ₀).isLift_liftForms hq)

end FloerAnalysis.Orientation
