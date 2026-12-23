/-
A homeomorphism of the plane carried into periodic tubes in space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Homeomorphisms along the discs of closed tubes

Disjoint closed tubes in three-space, given periodically, carry a homeomorphism of the plane fixed
outside their radius to a homeomorphism of space fixed outside the tubes.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_tubes_homeomorph`
-/

open Set Filter Topology Metric Function Module

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {ι : Type*} [Finite ι]

/-- **A homeomorphism of the disc is carried into the tubes.** -/
theorem exists_tubes_homeomorph {J : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hJ : ∀ j, ContinuousOn (J j) (univ ×ˢ closedBall 0 R))
    (hper : ∀ j t w, ‖w‖ ≤ R → J j (t + 1, w) = J j (t, w))
    (hinj : InjOn (fun p : ι × ℝ × ℂ => J p.1 p.2) {p | p.2.1 ∈ Ico 0 1 ∧ ‖p.2.2‖ ≤ R})
    (φ : ℂ ≃ₜ ℂ) (hφ : ∀ w, R ≤ ‖w‖ → φ w = w) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ j t w, ‖w‖ ≤ R → H (J j (t, w)) = J j (t, φ w)) ∧
      ∀ x, (∀ j t w, ‖w‖ ≤ R → x ≠ J j (t, w)) → H x = x := by
  classical
  have hint : ∀ (j : ι) (t : ℝ) (w : ℂ), ‖w‖ ≤ R → ∀ n : ℤ, J j (t + n, w) = J j (t, w) := by
    intro j t w hw n
    have hp : Periodic (fun s => J j (s, w)) 1 := fun s => hper j s w hw
    simpa using hp.int_mul n t
  have hfract : ∀ (j : ι) (t : ℝ) (w : ℂ), ‖w‖ ≤ R → J j (Int.fract t, w) = J j (t, w) :=
    fun j t w hw => by rw [← hint j t w hw (-⌊t⌋)]; simp [Int.fract, sub_eq_add_neg]
  have hsame : ∀ i j t s v w, ‖v‖ ≤ R → ‖w‖ ≤ R → J i (t, v) = J j (s, w) →
      i = j ∧ v = w ∧ ∃ n : ℤ, s = t + n := fun i j t s v w hv hw e => by
    rw [← hfract i t v hv, ← hfract j s w hw] at e
    have h := hinj (x₁ := (i, Int.fract t, v)) (x₂ := (j, Int.fract s, w))
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hv⟩
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hw⟩ e
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h.2.1.symm
    exact ⟨h.1, h.2.2, n, by linarith⟩
  -- the tubes as the image of a compact space
  let D := ι × Icc (0 : ℝ) 1 × closedBall (0 : ℂ) R
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let q : D → EuclideanSpace ℝ (Fin 3) := fun p => J p.1 (p.2.1, p.2.2)
  have hqc : Continuous q := continuous_prod_of_discrete_left.2 fun j =>
    (hJ j).comp_continuous (f := fun p : Icc (0 : ℝ) 1 × closedBall (0 : ℂ) R =>
      ((p.1 : ℝ), (p.2 : ℂ))) ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p => ⟨trivial, p.2.2⟩
  have hmem : ∀ j t w, ‖w‖ ≤ R → J j (t, w) ∈ range q := fun j t w hw =>
    ⟨(j, ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨w, mem_closedBall_zero_iff.2 hw⟩), hfract j t w hw⟩
  have hclosed : IsClosed (range q) := (isCompact_range hqc).isClosed
  have hopen : IsOpen (⋃ j, J j '' (univ ×ˢ ball (0 : ℂ) R)) := by
    refine isOpen_iUnion fun j => ?_
    have e : J j '' (univ ×ˢ ball (0 : ℂ) R) =
        ⋃ t₀ : ℝ, J j '' (Ioo t₀ (t₀ + 1) ×ˢ ball (0 : ℂ) R) := by
      rw [← image_iUnion]
      congr 1
      ext ⟨t, w⟩
      simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_Ioo]
      exact ⟨fun hw => ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
    rw [e]
    refine isOpen_iUnion fun t₀ => Brouwer.isOpen_image_of_injOn_of_finrank_eq ?_
      (isOpen_Ioo.prod isOpen_ball) ((hJ j).mono ?_) ?_
    · simp [Complex.finrank_real_complex]
    · exact prod_mono (subset_univ _) ball_subset_closedBall
    · rintro ⟨t, v⟩ ⟨ht, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩ e
      obtain ⟨-, rfl, n, rfl⟩ := hsame j j t s v w (mem_ball_zero_iff.1 hv).le
        (mem_ball_zero_iff.1 hw).le e
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
      have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      simp [hn0]
  -- a map of the plane carried into the tubes
  have hcarry : ∀ ψ : ℂ ≃ₜ ℂ, (∀ w, R ≤ ‖w‖ → ψ w = w) →
      (∀ w, ‖w‖ ≤ R → ‖ψ w‖ ≤ R) ∧ ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Continuous T ∧ (∀ j t w, ‖w‖ ≤ R → T (J j (t, w)) = J j (t, ψ w)) ∧
        ∀ x ∉ range q, T x = x := by
    intro ψ hψ
    have hball : ∀ w, ‖w‖ ≤ R → ‖ψ w‖ ≤ R := fun w hw => by
      by_contra h
      have h' := ψ.injective (hψ _ (not_le.1 h).le)
      exact h (h'.symm ▸ hw)
    let T := fun x => if h : x ∈ range q then
      J h.choose.1 ((h.choose.2.1 : ℝ), ψ h.choose.2.2) else x
    have hTJ : ∀ j t w, ‖w‖ ≤ R → T (J j (t, w)) = J j (t, ψ w) := by
      intro j t w hw
      simp only [T, dif_pos (hmem j t w hw)]
      generalize hp : (hmem j t w hw).choose = p
      have hq : q p = J j (t, w) := hp ▸ (hmem j t w hw).choose_spec
      obtain ⟨i, ⟨s, hs⟩, ⟨v, hv⟩⟩ := p
      obtain ⟨rfl, rfl, n, rfl⟩ := hsame i j s t v w (mem_closedBall_zero_iff.1 hv) hw hq
      exact (hint i s _ (hball v hw) n).symm
    have hTq : ∀ p : D, T (q p) = J p.1 (p.2.1, ψ p.2.2) := fun p =>
      hTJ p.1 p.2.1 p.2.2 (mem_closedBall_zero_iff.1 p.2.2.2)
    refine ⟨hball, T, ?_, hTJ, fun x hx => dif_neg hx⟩
    have hon : ContinuousOn T (range q) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : CompactSpace D := inferInstance
      have hquot : IsQuotientMap (rangeFactorization q) :=
        IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
          hqc.rangeFactorization
      rw [hquot.continuous_iff]
      refine Continuous.congr ?_ fun p => (hTq p).symm
      exact continuous_prod_of_discrete_left.2 fun j =>
        (hJ j).comp_continuous (f := fun p : Icc (0 : ℝ) 1 × closedBall (0 : ℂ) R =>
          ((p.1 : ℝ), ψ p.2)) ((continuous_subtype_val.comp continuous_fst).prodMk
            (ψ.continuous.comp (continuous_subtype_val.comp continuous_snd)))
          fun p => ⟨trivial, mem_closedBall_zero_iff.2 (hball _ (mem_closedBall_zero_iff.1 p.2.2))⟩
    have hoff : ContinuousOn T (closure (range q)ᶜ) := by
      refine continuousOn_id.congr fun x hx => ?_
      by_cases hq : x ∈ range q
      · obtain ⟨⟨j, t, w⟩, rfl⟩ := hq
        have hw : R ≤ ‖(w : ℂ)‖ := by
          by_contra h
          have hm : q (j, t, w) ∈ ⋃ j, J j '' (univ ×ˢ ball (0 : ℂ) R) :=
            mem_iUnion.2 ⟨j, ((t : ℝ), (w : ℂ)), ⟨trivial, mem_ball_zero_iff.2 (not_le.1 h)⟩, rfl⟩
          obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ hopen hm
          obtain ⟨i, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hy
          exact hy' (hmem i s v (mem_ball_zero_iff.1 hv).le)
        rw [id, hTq, hψ _ hw]
      · exact dif_neg hq
    have := hon.union_of_isClosed hoff hclosed isClosed_closure
    rwa [show range q ∪ closure (range q)ᶜ = univ from eq_univ_of_forall fun x =>
      (em (x ∈ range q)).imp id fun h => subset_closure h, continuousOn_univ] at this
  have hφ' : ∀ w, R ≤ ‖w‖ → φ.symm w = w := fun w hw => by
    rw [Homeomorph.symm_apply_eq, hφ w hw]
  obtain ⟨hb, T, hTc, hTJ, hTo⟩ := hcarry φ hφ
  obtain ⟨hb', T', hTc', hTJ', hTo'⟩ := hcarry φ.symm hφ'
  have hleft : ∀ x, T' (T x) = x ∧ T (T' x) = x := fun x => by
    by_cases hx : x ∈ range q
    · obtain ⟨⟨j, t, w⟩, rfl⟩ := hx
      have hw : ‖(w : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 w.2
      exact ⟨by simp only [q]; rw [hTJ j t w hw, hTJ' j t _ (hb _ hw), φ.symm_apply_apply],
        by simp only [q]; rw [hTJ' j t w hw, hTJ j t _ (hb' _ hw), φ.apply_symm_apply]⟩
    · rw [hTo x hx, hTo' x hx, hTo x hx]
      exact ⟨rfl, rfl⟩
  exact ⟨{ toFun := T
           invFun := T'
           left_inv := fun x => (hleft x).1
           right_inv := fun x => (hleft x).2
           continuous_toFun := hTc
           continuous_invFun := hTc' }, hTJ, fun x hx => hTo x fun ⟨p, hp⟩ =>
    hx p.1 _ _ (mem_closedBall_zero_iff.1 p.2.2.2) hp.symm⟩

end FiniteTypeFoundations.RelativeKirby

end
