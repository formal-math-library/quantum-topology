/-
Every surface in the solid cylinder can be made vertical near the two discs.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.StraightenFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a surface near the two discs

A surface in the solid cylinder that is transverse to its boundary is isotopic to one which is
vertical near the bottom and near the top disc.  The isotopy is smooth, fixes the boundary of the
cylinder and moves only points that are as close to the two discs as we like.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isVertical`: the vertical surface and the isotopy.
-/

open Set Metric Filter Topology Function BarNatan BarNatan.CylinderCobordism
open BarNatan.EmbeddedCob3 (IsVertical)
open scoped ContDiff

namespace ComparisonTheorems.WehrliEmbedded

/-- A smooth function which is constant near the ends of the unit interval, the identity in the
middle, and keeps each of the three parts. -/
theorem exists_flat_ends {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t ≤ ε / 3, a t = 0) ∧ (∀ t, 1 - ε / 3 ≤ t → a t = 1) ∧
      (∀ t, 2 * ε / 3 ≤ t → t ≤ 1 - 2 * ε / 3 → a t = t) ∧
      (∀ t, 0 ≤ t → t ≤ ε → a t ∈ Icc 0 ε) ∧ ∀ t, 1 - ε ≤ t → t ≤ 1 → a t ∈ Icc (1 - ε) 1 := by
  let α : ℝ → ℝ := fun t => Real.smoothTransition (3 * t / ε - 1)
  have h0 : ∀ t ≤ ε / 3, α t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_nonpos, div_le_one hε]
    linarith
  have h1 : ∀ t, 2 * ε / 3 ≤ t → α t = 1 := fun t ht => Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  have hα : ∀ t, 0 ≤ α t ∧ α t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hαs : ContDiff ℝ ∞ α := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun t => t * α t + (1 - t) * (1 - α (1 - t)), ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht ht' => ?_, fun t ht ht' => ?_, fun t ht ht' => ?_⟩
  · exact (contDiff_id.mul hαs).add ((contDiff_const.sub contDiff_id).mul
      (contDiff_const.sub (hαs.comp (contDiff_const.sub contDiff_id))))
  · simp only [h0 t ht, h1 (1 - t) (by linarith)]
    ring
  · simp only [h0 (1 - t) (by linarith), h1 t (by linarith)]
    ring
  · simp only [h1 t ht, h1 (1 - t) (by linarith)]
    ring
  · simp only [h1 (1 - t) (by linarith), sub_self, mul_zero, add_zero]
    exact ⟨mul_nonneg ht (hα t).1, (mul_le_of_le_one_right ht (hα t).2).trans ht'⟩
  · simp only [h1 t (by linarith), mul_one]
    have h2 := mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 (hα (1 - t)).2)
    have h3 := mul_le_of_le_one_right (sub_nonneg.2 ht') (sub_le_self 1 (hα (1 - t)).1)
    exact ⟨by linarith, by linarith⟩

/-- **Straightening near the two discs.**  A smooth isotopy that fixes the boundary of the cylinder,
and all points at levels between `η` and `1 - η`, carries the surface `C` to one which is vertical
near the two discs. -/
theorem exists_isVertical {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C) {η : ℝ}
    (hη : 0 < η) :
    ∃ H G : ℝ → ℂ × ℝ → ℂ × ℝ,
      ContDiff ℝ ∞ (fun x : ℝ × ℂ × ℝ => H x.1 x.2) ∧
      ContDiff ℝ ∞ (fun x : ℝ × ℂ × ℝ => G x.1 x.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, MapsTo (H s) solidCylinder solidCylinder ∧
        MapsTo (G s) solidCylinder solidCylinder ∧ (∀ p, G s (H s p) = p ∧ H s (G s p) = p) ∧
        (∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p) ∧
        ∀ p : ℂ × ℝ, p.2 ∈ Icc η (1 - η) → H s p = p) ∧
      (∀ p, H 0 p = p) ∧ IsCobordism B T₀ T₁ (H 1 '' C) ∧ IsVertical (H 1 '' C) := by
  obtain ⟨ε₀, Θ, hε₀, hε₀', hreg, hΘ, h0, hadd, hsnd, hcyl, hkC, hwall⟩ := exists_climbing_flow hC
  obtain ⟨hT₀, hT₁, hCc, hCs, hCn, hCb, hCt, hCw⟩ := id hC
  obtain ⟨ε, hε, hεε⟩ := exists_between (lt_min hε₀ hη)
  rw [lt_min_iff] at hεε
  obtain ⟨a, ha, ha0, ha1, haid, halo, hahi⟩ := exists_flat_ends hε (hεε.1.trans hε₀')
  -- the levels that are moved lie in one of the two layers
  have hlay : ∀ t ∈ Icc (0 : ℝ) 1, a t = t ∨ (t ≤ ε ∧ a t ∈ Icc 0 ε) ∨
      (1 - ε ≤ t ∧ a t ∈ Icc (1 - ε) 1) := fun t ht => by
    rcases le_total t ε with h | h
    · exact Or.inr (Or.inl ⟨h, halo t ht.1 h⟩)
    rcases le_total (1 - ε) t with h' | h'
    · exact Or.inr (Or.inr ⟨h', hahi t h' ht.2⟩)
    · exact Or.inl (haid t (by linarith) (by linarith))
  have haI : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases hlay t ht with h | h | h
    · rwa [h]
    · exact ⟨h.2.1, by linarith [h.2.2]⟩
    · exact ⟨by linarith [h.2.1], h.2.2⟩
  -- the flow keeps these sets along the way from the level `t` to the level `a t`, and back
  have hkeep : ∀ S, KeepsNearEnds Θ ε₀ S → ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ∀ t ∈ Icc (0 : ℝ) 1,
      ((z, t) ∈ S → Θ (s * (a t - t)) (z, t) ∈ S) ∧
      ((z, t + s * (a t - t)) ∈ S → Θ (-(s * (a t - t))) (z, t + s * (a t - t)) ∈ S) :=
    fun S hS s hs z t ht => by
      rcases hlay t ht with h | h
      · simp [h, h0]
      have h1 : min t (a t) ≤ t + s * (a t - t) ∧ t + s * (a t - t) ≤ max t (a t) := by
        have e : t + s * (a t - t) = (1 - s) • t + s • a t := by
          simp only [smul_eq_mul]
          ring
        have h2 := (convex_uIcc t (a t)) left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel 1 s)
        rwa [← e] at h2
      have h2 : t + s * (a t - t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_min ht.1 (haI t ht).1).trans h1.1, h1.2.trans (max_le ht.2 (haI t ht).2)⟩
      have h3 : (t ≤ ε₀ ∧ t + s * (a t - t) ≤ ε₀) ∨ (1 - ε₀ ≤ t ∧ 1 - ε₀ ≤ t + s * (a t - t)) :=
        h.imp (fun h => ⟨by linarith [h.1], h1.2.trans (max_le (by linarith [h.1])
            (by linarith [h.2.2]))⟩)
          fun h => ⟨by linarith [h.1],
            (le_min (by linarith [h.1]) (by linarith [h.2.1])).trans h1.1⟩
      exact ⟨fun hz => hS _ hz _ ht h2 h3, fun hz => hS _ hz _ h2 (by simpa using ht)
        (by simpa using h3.imp And.symm And.symm)⟩
  let H : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p => ((Θ (s * (a p.2 - p.2)) p).1, p.2)
  let G : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p =>
    ((Θ (-(s * (a p.2 - p.2))) (p.1, p.2 + s * (a p.2 - p.2))).1, p.2)
  have hGH : ∀ s p, G s (H s p) = p := fun s p => by
    set τ := s * (a p.2 - p.2)
    have e : ((Θ τ p).1, p.2 + τ) = Θ τ p := Prod.ext rfl (hsnd _ _).symm
    show ((Θ (-τ) ((Θ τ p).1, p.2 + τ)).1, p.2) = p
    rw [e, ← hadd, neg_add_cancel, h0]
  have hHG : ∀ s p, H s (G s p) = p := fun s p => by
    set τ := s * (a p.2 - p.2)
    have e : ((Θ (-τ) (p.1, p.2 + τ)).1, p.2) = Θ (-τ) (p.1, p.2 + τ) :=
      Prod.ext rfl (by rw [hsnd]; simp)
    show ((Θ τ ((Θ (-τ) (p.1, p.2 + τ)).1, p.2)).1, p.2) = p
    rw [e, ← hadd, add_neg_cancel, h0]
  have has : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => x.1 * (a x.2.2 - x.2.2) :=
    contDiff_fst.mul ((ha.comp (contDiff_snd.comp contDiff_snd)).sub
      (contDiff_snd.comp contDiff_snd))
  have hH : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => H x.1 x.2 :=
    (contDiff_fst.comp (hΘ.comp (has.prodMk contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => G x.1 x.2 :=
    (contDiff_fst.comp (hΘ.comp (has.neg.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add has))))).prodMk (contDiff_snd.comp contDiff_snd)
  -- the new surface
  have hmem : ∀ q : ℂ × ℝ, q ∈ H 1 '' C ↔ q ∈ solidCylinder ∧ (q.1, a q.2) ∈ C := fun q => by
    have e : ∀ t, t + 1 * (a t - t) = a t := fun t => by ring
    constructor
    · rintro ⟨⟨z, t⟩, hp, rfl⟩
      have ht := (hCs hp).2
      have h1 := (hkeep C hkC 1 ⟨zero_le_one, le_rfl⟩ z t ht).1 hp
      have h2 : Θ (1 * (a t - t)) (z, t) = ((Θ (1 * (a t - t)) (z, t)).1, a t) :=
        Prod.ext rfl (by rw [hsnd, e])
      rw [h2] at h1
      exact ⟨⟨(hCs h1).1, ht⟩, h1⟩
    · rintro ⟨hq, hqC⟩
      refine ⟨G 1 q, ?_, hHG 1 q⟩
      have h1 := (hkeep C hkC 1 ⟨zero_le_one, le_rfl⟩ q.1 q.2 hq.2).2 (by rwa [e])
      have h2 : Θ (-(1 * (a q.2 - q.2))) (q.1, q.2 + 1 * (a q.2 - q.2)) = G 1 q :=
        Prod.ext rfl (by rw [hsnd]; simp [G])
      rwa [h2] at h1
  refine ⟨H, G, hH, hG, fun s hs => ⟨fun p hp => ⟨?_, hp.2⟩, fun p hp => ⟨?_, hp.2⟩,
    fun p => ⟨hGH s p, hHG s p⟩, fun p hp hb => ?_, fun p hp => ?_⟩, fun p => ?_,
    ⟨hT₀, hT₁, hCc.image (hH.continuous.comp (continuous_const.prodMk continuous_id)),
      fun q hq => ((hmem q).1 hq).1, fun q hq => ?_, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩,
    ε / 3, by positivity, fun z t => ⟨fun ht ht' => ?_, fun ht ht' => ?_⟩⟩
  · exact ((hkeep _ hcyl s hs p.1 p.2 hp.2).1 hp).1
  · refine ((hkeep _ hcyl s hs p.1 p.2 hp.2).2 ⟨hp.1, ?_⟩).1
    have h1 := (convex_Icc (0 : ℝ) 1) hp.2 (haI _ hp.2) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel 1 s)
    convert h1 using 1
    simp only [smul_eq_mul]
    ring
  · rcases hb with hb | hb
    · exact Prod.ext ((hkeep _ (hwall p.1 hb) s hs p.1 p.2 hp.2).1 ⟨rfl, hp.2⟩).1 rfl
    · have h1 : a p.2 = p.2 := by
        rcases hb with hb | hb
        · rw [hb, ha0 0 (by positivity)]
        · rw [hb, ha1 1 (by linarith)]
      simp [H, h1, h0]
  · simp [H, haid p.2 (by linarith [hp.1]) (by linarith [hp.2]), h0]
  · simp [H, h0]
  · obtain ⟨hqc, hqC⟩ := (hmem q).1 hq
    by_cases hmid : 2 * ε / 3 < q.2 ∧ q.2 < 1 - 2 * ε / 3
    · -- the surface has not changed here
      rw [haid _ hmid.1.le hmid.2.le] at hqC
      obtain ⟨U, g, hU, hqU, hg, hv, heq⟩ := hCn q hqC
      refine ⟨U ∩ {x | 2 * ε / 3 < x.2 ∧ x.2 < 1 - 2 * ε / 3}, g,
        hU.inter ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)), ⟨hqU, hmid⟩, hg, fun x hx => hv x hx.1, ?_⟩
      ext x
      have h1 : x ∈ C ∩ U ↔ x ∈ {x | x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0} := by rw [heq]
      constructor
      · rintro ⟨hxC, hxU, hx⟩
        have h2 := ((hmem x).1 hxC).2
        rw [haid _ hx.1.le hx.2.le] at h2
        exact ⟨⟨hxU, hx⟩, (h1.1 ⟨h2, hxU⟩).2⟩
      · rintro ⟨⟨hxU, hx⟩, hx'⟩
        refine ⟨(hmem x).2 ⟨hx'.1, ?_⟩, hxU, hx⟩
        rw [haid _ hx.1.le hx.2.le]
        exact (h1.2 ⟨hxU, hx'⟩).1
    · -- near the discs use the equation of the level `a q.2`
      have hl : a q.2 ≤ ε₀ ∨ 1 - ε₀ ≤ a q.2 := by
        rw [not_and_or, not_lt, not_lt] at hmid
        rcases hmid with h | h
        · exact Or.inl ((halo _ hqc.2.1 (by linarith)).2.trans hεε.1.le)
        · exact Or.inr (le_trans (by linarith) (hahi _ (by linarith) hqc.2.2).1)
      obtain ⟨U, g, hU, hqU, hg, hv, heq⟩ := hreg _ hqC hl
      have hΦ : ContDiff ℝ ∞ fun x : ℂ × ℝ => (x.1, a x.2) :=
        contDiff_fst.prodMk (ha.comp contDiff_snd)
      refine ⟨(fun x : ℂ × ℝ => (x.1, a x.2)) ⁻¹' U, fun x => g (x.1, a x.2),
        hU.preimage hΦ.continuous, hqU, hg.comp hΦ, fun x hx => ?_, ?_⟩
      · obtain ⟨v, hvt, hne⟩ := hv _ hx
        refine ⟨(v, 0), ⟨hvt, fun _ => rfl⟩, fun h => hne ?_⟩
        have h1 : HasFDerivAt (fun x : ℂ × ℝ => (x.1, a x.2))
            ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
              ((fderiv ℝ a x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) x :=
          hasFDerivAt_fst.prodMk
            (((ha.differentiable (by simp)) x.2).hasFDerivAt.comp x hasFDerivAt_snd)
        have h2 := (((hg.differentiable (by simp)) (x.1, a x.2)).hasFDerivAt.comp x h1).fderiv
        have h3 : fderiv ℝ (fun x : ℂ × ℝ => g (x.1, a x.2)) x (v, 0) =
            fderiv ℝ g (x.1, a x.2) (v, 0) := by
          rw [← comp_def g fun x : ℂ × ℝ => (x.1, a x.2), h2]
          simp
        rw [← h3, h]
      · ext x
        have h1 : (x.1, a x.2) ∈ C ∩ U ↔
            (x.1, a x.2) ∈ {x | x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0} := by rw [heq]
        constructor
        · rintro ⟨hxC, hxU⟩
          have h2 := (hmem x).1 hxC
          exact ⟨hxU, h2.1, (h1.1 ⟨h2.2, hxU⟩).2.2⟩
        · rintro ⟨hxU, hx, hx0⟩
          exact ⟨(hmem x).2 ⟨hx, (h1.2 ⟨hxU, ⟨hx.1, haI _ hx.2⟩, hx0⟩).1⟩, hxU⟩
  · rw [hmem, ← hCb, show a (z, (0 : ℝ)).2 = 0 from ha0 0 (by positivity)]
    exact and_iff_right_of_imp fun h => hCs h
  · rw [hmem, ← hCt, show a (z, (1 : ℝ)).2 = 1 from ha1 1 (by linarith)]
    exact and_iff_right_of_imp fun h => hCs h
  · rw [hmem]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((hCw _ _ hz).1 h2).1, h1.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨mem_closedBall_zero_iff.2 hz.le, h2⟩, (hCw _ _ hz).2 ⟨h1, haI _ h2⟩⟩
  · rw [hmem, hmem, show a (z, t).2 = 0 from ha0 t ht'.le,
      show a (z, (0 : ℝ)).2 = 0 from ha0 0 (by positivity)]
    exact ⟨fun h => ⟨hCs h.2, h.2⟩, fun h => ⟨⟨h.1.1, ht, by linarith⟩, h.2⟩⟩
  · rw [hmem, hmem, show a (z, t).2 = 1 from ha1 t ht.le,
      show a (z, (1 : ℝ)).2 = 1 from ha1 1 (by linarith)]
    exact ⟨fun h => ⟨hCs h.2, h.2⟩, fun h => ⟨⟨h.1.1, by linarith, ht'⟩, h.2⟩⟩

end ComparisonTheorems.WehrliEmbedded
