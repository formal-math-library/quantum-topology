/-
The maxima of the height on the link of a closed tangle with a word.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Morse
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Tangle.MorseBridge
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The maxima of a drawn word

On the link of a closed tangle whose diagram reads as a word of slabs the height is a Morse
function, and its local maxima lie over the caps of the word, one over each.

## Main results

* `TangleB.IsMorseWord.isMorse_circleLink3`
* `TangleB.IsMorseWord.encard_heightMaxima_circleLink3`
-/

noncomputable section

open Set Filter Topology Autonomous.WordCat
open scoped Manifold ContDiff Real

namespace TangleB

variable {k : ℕ} {T : TangleB 0 k}

/-- Whether a slab is a cap. -/
def isCapSlab (s : Slab RibbonCat.sig) : Bool :=
  match s.gen with
  | .cap _ => true
  | _ => false

/-- The height along the link of a closed tangle, in the parameter of the tangle. -/
theorem height_circleLink3 (T : TangleB 0 k) (κ : Fin k) :
    (Kontsevich.circleLink3 T).height κ = fun t => T.circleHeight κ (t / (2 * π)) := by
  funext t
  show Kontsevich.circleLink3 T κ t 2 = _
  rw [Kontsevich.circleLink3_apply, Kontsevich.ofBoxSpace_apply]
  rfl

/-- The derivative of the height of a closed curve. -/
theorem deriv_circleHeight (T : TangleB 0 k) (κ : Fin k) :
    deriv (T.circleHeight κ) = fun σ => (deriv (T.circle κ) σ).2.2 := by
  funext σ
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt σ
      ((T.circle_contDiff κ).differentiable (by simp) σ).hasDerivAt).deriv

/-- **A drawn word is in Morse position.** -/
theorem IsMorseWord.isMorse_circleLink3 {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) :
    (Kontsevich.circleLink3 T).IsMorse := by
  intro κ t ht
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := by positivity
  have e : (Kontsevich.circleLink3 T).height κ = fun u => T.circleHeight κ ((2 * π)⁻¹ * u) := by
    rw [height_circleLink3]
    funext u
    rw [div_eq_inv_mul]
  have e₁ : deriv ((Kontsevich.circleLink3 T).height κ) =
      fun u => (2 * π)⁻¹ * deriv (T.circleHeight κ) ((2 * π)⁻¹ * u) := by
    funext u
    rw [e, deriv_comp_mul_left, smul_eq_mul]
  rw [e₁] at ht ⊢
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have h₀ : deriv (T.circleHeight κ) ((2 * π)⁻¹ * t) = 0 := (mul_eq_zero.1 ht).resolve_left hc
  rw [deriv_circleHeight] at h₀
  refine mul_ne_zero hc (mul_ne_zero hc ?_)
  have h₂ := h.iteratedDeriv_two_ne_zero (κ := Sum.inr κ) (t := (2 * π)⁻¹ * t) (mem_univ _) h₀
  rwa [show iteratedDeriv 2 (fun τ => (T.comp (Sum.inr κ) τ).2.2) =
    deriv (deriv (T.circleHeight κ)) by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl] at h₂

/-- The top points over the levels `zs` of nodes are as many as the caps among the slabs read
there. -/
theorem encard_maxima_levels {zs : List ℝ} {ws : List (List (Slab RibbonCat.sig))}
    (hf : List.Forall₂ (T.IsItemAt 0 T.width []) zs ws) (hd : zs.Pairwise (· < ·)) :
    {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 ∈ zs ∧
      IsLocalMax (T.circleHeight κ) σ}.encard = ws.flatten.countP isCapSlab := by
  induction hf with
  | nil => simp
  | @cons z wz zs ws hi hrest ih =>
    obtain ⟨s, ⟨-, x, -, -, hn, hL, hR⟩, rfl⟩ := isItemAt_nil_iff.1 hi
    rw [List.pairwise_cons] at hd
    -- the maxima on the level of the node lie over it
    have honly : ∀ κ σ, T.circleHeight κ σ = z → IsLocalMax (T.circleHeight κ) σ →
        proj (T.circle κ σ) = (x, z) := by
      intro κ σ hz hmax
      have h0 := hmax.deriv_eq_zero
      rw [deriv_circleHeight] at h0
      have hj : (T.circle κ σ, deriv (T.circle κ) σ) ∈ T.jets := Or.inr ⟨κ, σ, rfl⟩
      refine Prod.ext ?_ hz
      rcases lt_trichotomy (T.circle κ σ).1 x with hlt | heq | hgt
      · obtain ⟨js, hm, -, hr, -⟩ := hL
        exact absurd h0 (hr _ ((hm _).2 ⟨hj, hz, (T.circle_mem_openBox κ σ).1, hlt⟩))
      · exact heq
      · obtain ⟨js, hm, -, hr, -⟩ := hR
        exact absurd h0 (hr _ ((hm _).2 ⟨hj, hz, hgt, (T.circle_mem_openBox κ σ).2.1⟩))
    have hsplit : {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 ∈ z :: zs ∧
        IsLocalMax (T.circleHeight κ) σ} =
        {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 = z ∧ IsLocalMax (T.circleHeight κ) σ} ∪
        {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 ∈ zs ∧
          IsLocalMax (T.circleHeight κ) σ} := by
      ext p
      simp only [List.mem_cons, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨κ, σ, h1, h2 | h2, h3⟩
        exacts [Or.inl ⟨κ, σ, h1, h2, h3⟩, Or.inr ⟨κ, σ, h1, h2, h3⟩]
      · rintro (⟨κ, σ, h1, h2, h3⟩ | ⟨κ, σ, h1, h2, h3⟩)
        exacts [⟨κ, σ, h1, Or.inl h2, h3⟩, ⟨κ, σ, h1, Or.inr h2, h3⟩]
    have hdisj : Disjoint
        {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 = z ∧ IsLocalMax (T.circleHeight κ) σ}
        {p : ℝ × ℝ × ℝ | ∃ κ σ, T.circle κ σ = p ∧ p.2.2 ∈ zs ∧
          IsLocalMax (T.circleHeight κ) σ} := by
      rw [Set.disjoint_left]
      rintro p ⟨-, -, -, hz, -⟩ ⟨-, -, -, hmem, -⟩
      exact (hd.1 z (hz ▸ hmem)).ne rfl
    rw [hsplit, encard_union_eq hdisj, ih hd.2, List.flatten_cons, List.singleton_append,
      List.countP_cons]
    push_cast
    rw [add_comm]
    congr 1
    cases hg : s.gen with
    | box b =>
      rw [hg] at hn
      obtain ⟨J, hJ, J', hJ', -, -, -, hall, hv, hv', -⟩ := hn
      simp only [isCapSlab, hg, Bool.false_eq_true, if_false, encard_eq_zero]
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro p ⟨κ, σ, rfl, hz, hmax⟩
      have hq := honly κ σ hz hmax
      have h0 := hmax.deriv_eq_zero
      rw [deriv_circleHeight] at h0
      have hj : (T.circle κ σ, deriv (T.circle κ) σ) ∈ T.jets := Or.inr ⟨κ, σ, rfl⟩
      rcases hall _ hj hq with e | e
      · exact hv (T.jets_ext hj hJ e ▸ h0)
      · exact hv' (T.jets_ext hj hJ' e ▸ h0)
    | cup b =>
      rw [hg] at hn
      obtain ⟨κ', t, -, hpt, -, h2, -, -, hall⟩ := hn
      rcases κ' with i | κ'
      · exact i.elim0
      simp only [isCapSlab, hg, Bool.false_eq_true, if_false, encard_eq_zero]
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro p ⟨κ, σ, rfl, hz, hmax⟩
      have hj : (T.circle κ σ, deriv (T.circle κ) σ) ∈ T.jets := Or.inr ⟨κ, σ, rfl⟩
      have heq := hall _ hj (honly κ σ hz hmax)
      have h2' : 0 < iteratedDeriv 2 (T.circleHeight κ) σ := by
        have := T.iteratedDeriv_two_comp_eq_of_comp_eq (κ := Sum.inr κ) (κ' := Sum.inr κ')
          (t := σ) (t' := t) (mem_univ _) (mem_univ _) heq
        simp only [Bool.false_eq_true, if_false] at h2
        exact h2.trans_le this.ge
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2'
      have hmin := isLocalMin_of_deriv_deriv_pos h2' hmax.deriv_eq_zero
        (T.contDiff_circleHeight κ).continuous.continuousAt
      have hconst : T.circleHeight κ =ᶠ[𝓝 σ] fun _ => T.circleHeight κ σ :=
        (hmax.and hmin).mono fun τ hτ => le_antisymm hτ.1 hτ.2
      have := hconst.deriv.deriv_eq
      simp only [deriv_const'] at this
      exact h2'.ne' this
    | cap b =>
      rw [hg] at hn
      obtain ⟨κ', t, -, hpt, h1, h2, -, -, hall⟩ := hn
      rcases κ' with i | κ'
      · exact i.elim0
      simp only [isCapSlab, hg, if_true]
      refine encard_eq_one.2 ⟨T.circle κ' t, Set.ext fun p => ⟨?_, ?_⟩⟩
      · rintro ⟨κ, σ, rfl, hz, hmax⟩
        exact hall (T.circle κ σ, deriv (T.circle κ) σ) (Or.inr ⟨κ, σ, rfl⟩) (honly κ σ hz hmax)
      · rintro rfl
        refine ⟨κ', t, rfl, congrArg Prod.snd hpt, ?_⟩
        refine isLocalMax_of_deriv_deriv_neg ?_ ?_
          (T.contDiff_circleHeight κ').continuous.continuousAt
        · simp only [if_true] at h2
          rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
        · rw [deriv_circleHeight]
          exact h1

/-- **The maxima of a drawn word are its caps.** -/
theorem IsMorseWord.encard_heightMaxima_circleLink3 {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) :
    (⋃ i, Knot.heightMaxima ((Kontsevich.circleLink3 T).component i)).encard =
      w.countP isCapSlab := by
  obtain ⟨zs, ws, hd, -, hf, rfl, ho⟩ := h
  rw [← encard_maxima_levels hf hd, ← Kontsevich.ofBoxSpace_injective.encard_image]
  congr 1
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  ext q
  simp only [mem_iUnion, mem_image, mem_ofPred_eq, Knot.heightMaxima]
  constructor
  · rintro ⟨κ, t, rfl, hmax⟩
    have hmax' : IsLocalMax (T.circleHeight κ) (t / (2 * π)) := by
      have hm : IsLocalMax ((Kontsevich.circleLink3 T).height κ) (2 * π * (t / (2 * π))) := by
        rw [mul_div_cancel₀ t hc]; exact hmax
      have := hm.comp_continuous (g := fun u : ℝ => 2 * π * u) (b := t / (2 * π))
        (continuous_const_mul _).continuousAt
      convert this using 1
      funext u
      simp only [Function.comp, height_circleLink3, mul_div_cancel_left₀ u hc]
    refine ⟨T.circle κ (t / (2 * π)), ⟨κ, _, rfl, ?_, hmax'⟩, rfl⟩
    by_contra hnot
    have hbox := (T.circle_mem_openBox κ (t / (2 * π))).2.2.2.2
    obtain ⟨⟨l, -, js, hm, -, hr, -⟩, -⟩ := ho _ ⟨hbox.1.le, hbox.2.le⟩ hnot
    have h0 := hmax'.deriv_eq_zero
    rw [deriv_circleHeight] at h0
    exact hr _ ((hm (T.circle κ (t / (2 * π)), deriv (T.circle κ) (t / (2 * π)))).2
      ⟨Or.inr ⟨κ, _, rfl⟩, rfl, (T.circle_mem_openBox κ _).1, (T.circle_mem_openBox κ _).2.1⟩) h0
  · rintro ⟨-, ⟨κ, σ, rfl, -, hmax⟩, rfl⟩
    refine ⟨κ, 2 * π * σ, ?_, ?_⟩
    · show Kontsevich.circleLink3 T κ (2 * π * σ) = _
      rw [Kontsevich.circleLink3_apply, mul_div_cancel_left₀ σ hc]
    · show IsLocalMax ((Kontsevich.circleLink3 T).height κ) (2 * π * σ)
      rw [height_circleLink3]
      have hm : IsLocalMax (T.circleHeight κ) (2 * π * σ / (2 * π)) := by
        rwa [mul_div_cancel_left₀ σ hc]
      exact hm.comp_continuous (g := fun u : ℝ => u / (2 * π))
        (continuous_id.div_const _).continuousAt

end TangleB

end
