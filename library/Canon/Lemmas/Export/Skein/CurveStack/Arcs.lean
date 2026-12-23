/-
Arcs stacked over a surface, and their motion.
-/
import Canon.Lemmas.Export.Skein.CurveStack.Separation
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stacked arcs

Closed curves of a surface without crossings are lifted to the height `0`, and arcs between marked
points to heights that increase along each of them and are apart for different arcs.  The vertical
bands over them are a tangle, whatever the crossings of the arcs are.  So a homotopy of the arcs
through immersed arcs gives an isotopy of tangles.

## Main definitions

* `Export.CurveStack.level a`: the heights of the arc number `a`.

## Main results

* `Export.CurveStack.isTangleParam`: the tangle.
* `Export.CurveStack.exists_isotopicB`: the isotopy over a homotopy of the arcs.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.CurveStack

open Skein Skein.HomotopicMulticurves Surface BoundaryPush

/-- The heights of the arc number `a`: they rise along the arc. -/
def level (a : ℕ) (t : ℝ) : ℝ := 3 * (a + 1) + t

theorem two_le_abs_level_sub {a a' : ℕ} (ha : a ≠ a') {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) : 2 ≤ |level a t - level a' t'| := by
  have h : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
    have h1 : (1 : ℤ) ≤ |(a : ℤ) - a'| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast ha))
    exact_mod_cast h1
  have e : level a t - level a' t' = 3 * ((a : ℝ) - a') + (t - t') := by
    simp only [level]
    ring
  rw [e]
  rcases le_abs'.1 h with h | h
  · rw [abs_of_neg (by linarith [ht.2, ht'.1])]
    linarith [ht.2, ht'.1]
  · rw [abs_of_pos (by linarith [ht.1, ht'.2])]
    linarith [ht.1, ht'.2]

theorem level_sub (a : ℕ) (t t' : ℝ) : level a t - level a t' = t - t' := by
  simp only [level]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Set S} {n m : ℕ} {δ : Fin n → ℝ → S} {k : Fin m → ℕ} {r : ℝ}

/-- **Stacked arcs over closed curves are a tangle.** -/
theorem isTangleParam (hδ : IsCurveSystem δ) (hk : Function.Injective k) {γ : Fin m → ℝ → S}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1))
    (hM : ∀ j, γ j 0 ∈ M ∧ γ j 1 ∈ M) (hr : 0 < r) (hr' : r < 1 / 2)
    (hsep : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≠ t' → γ j t = γ j t' →
      2 * r < |t - t'|) :
    IsTangleParam (𝓡∂ 2) M (fun i => verticalBand (δ i) (fun _ => 0) r)
      fun j => verticalBand (γ j) (level (k j)) r := by
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  have hgap : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (j = j' → t ≠ t' → 2 * r < |t - t'|) →
      (j = j' ∧ t = t') ∨ r + r < |level (k j) t - level (k j') t'| := by
    intro j j' t ht t' ht' h
    by_cases hj : j = j'
    · subst hj
      by_cases e : t = t'
      · exact Or.inl ⟨rfl, e⟩
      · right
        rw [level_sub, ← two_mul]
        exact h rfl e
    · right
      have := two_le_abs_level_sub (hk.ne hj) ht ht'
      linarith
  refine isTangleParam_verticalArcs (r := fun _ => r)
    (isBandFamily_verticalBand (r := fun _ => r) (fun _ => hr) hδ.contMDiff
      (fun _ => contDiff_const) hδ.periodic (fun _ _ => rfl) hδ.mfderiv_ne_zero
      (fun i i' t t' e => Or.inl (hδ.eq_imp i i' t t' e)) hδ.isInteriorPoint) ?_ hγ hγ'
    (fun j => contDiffOn_const.add contDiffOn_id) (fun _ => hr)
    (fun j j' t ht t' ht' e => hgap j j' t ht t' ht' fun hj hne =>
      hsep j t ht t' ht' hne (by rw [e, hj])) hbd hM
    fun j j' t ht t' ht' _ => hgap j j' t (hend t ht) t' (hend t' ht') fun _ hne => ?_
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, u, hu, rfl⟩ := hx
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hx'
    have e2 : level (k j) p.1 + r * p.2 = 0 + r * u := congrArg Prod.snd e
    have h1 := hp.1.1
    have h2 := hp.2.1
    have h3 := (abs_le.1 hu).2
    simp only [level] at e2
    nlinarith [(k j).cast_nonneg (α := ℝ)]
  · have : |t - t'| = 1 := by
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp at hne ⊢
    rw [this]
    linarith

/-- **A homotopy of the arcs moves the stack**, if it runs in the interior of the surface and the
bands are narrow. -/
theorem eventually_isotopicB [IsManifold (𝓡∂ 2) ∞ S] (hM : M ⊆ (𝓡∂ 2).boundary S)
    (hk : Function.Injective k) {p q : Fin m → S} {G : Fin m → ℝ → ℝ → S}
    (hG : ∀ j, IsCurveFamily M false (p j) (q j) (G j))
    (hint : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G j s t))
    {γ γ' : Fin m → ℝ → S} (hγ : ∀ j, G j 0 = γ j) (hγ' : ∀ j, G j 1 = γ' j)
    {L : Type*} (σ : Fin m → Bool → L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {n : ℕ} {δ : Fin n → ℝ → S}, IsCurveSystem δ →
      ∃ (h : IsTangleParam (𝓡∂ 2) M (fun i => verticalBand (δ i) (fun _ => 0) r)
          fun j => verticalBand (γ j) (level (k j)) r)
        (h' : IsTangleParam (𝓡∂ 2) M (fun i => verticalBand (δ i) (fun _ => 0) r)
          fun j => verticalBand (γ' j) (level (k j)) r),
        (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) := by
  obtain rfl : (fun j => G j 0) = γ := funext hγ
  obtain rfl : (fun j => G j 1) = γ' := funext hγ'
  choose ρ hρ hsep using fun j => (hG j).exists_pos_lt_abs_sub
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r < ρ j / 2 := eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos (hρ j)))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with r hrρ hr' hr n δ hδ
  have hpair : ∀ s : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (s, t) := fun s =>
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1,
      IsTangleParam (𝓡∂ 2) M (fun i => verticalBand (δ i) (fun _ => 0) r)
        fun j => verticalBand (G j s) (level (k j)) r := by
    intro s hs
    have hends : ∀ j, G j s 0 ∈ M ∧ G j s 1 ∈ M := fun j => by
      obtain ⟨hp, hq, he⟩ := (hG j).ends rfl
      rw [(he s hs).1, (he s hs).2]
      exact ⟨hp, hq⟩
    refine isTangleParam hδ hk (fun j => (hG j).contMDiffOn.comp (hpair s).contMDiffOn
      fun t ht => mk_mem_prod hs ht) (fun j => (hG j).immersed s hs) (fun j t ht => ?_) hends hr hr'
      fun j t ht t' ht' hne e => ?_
    · constructor
      · intro hb
        by_contra hne
        push Not at hne
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint j s hs t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) hb
      · rintro (rfl | rfl)
        exacts [hM (hends j).1, hM (hends j).2]
    · have := hsep j s hs t ht t' ht' hne e
      linarith [hrρ j]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨hpar 0 h0, hpar 1 h1, n, m, fun _ i => verticalBand (δ i) (fun _ => 0) r,
    fun u j => verticalBand (G j (Real.smoothTransition u)) (level (k j)) r, σ,
    ⟨fun i => (contMDiff_verticalBand (hδ.contMDiff i) contDiff_const r).comp
      contDiff_snd.contMDiff, fun j => ?_⟩, fun u _ => hpar _ (hτ u), ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => level (k j) p.2.1 + r * p.2.2 := by
      unfold level
      fun_prop
    exact ((hG j).contMDiffOn.comp h2.contMDiff.contMDiffOn fun p hp =>
      mk_mem_prod (hτ p.1) hp.2.1).prodMk h3.contMDiff.contMDiffOn
  · simp only [Real.smoothTransition.zero]
    rfl
  · simp only [Real.smoothTransition.one]
    rfl

end Export.CurveStack
