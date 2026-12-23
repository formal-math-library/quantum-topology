/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Curves
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation

/-!
# Meridians and shifts after erasing

A diffeomorphism of the sphere carries the kept strands of a presentation of a refinement to a
drawing of their own.  The meridians of its slots and the paths to its coupons have, along the
map seen by the viewer behind the erased part, the classes of those of the kept slots and coupons.

## Main results

* `ShortProofs.SurgeryHQFT.exists_meridian_erased`: the meridians.
* `ShortProofs.SurgeryHQFT.exists_shift_erased`: the shifts.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A meridian of a slot is below the line of the slots or on the circle about its slot. -/
theorem slotLoop_cases (s : ℝ) :
    (∀ a, (slotLoop a s).im < 0) ∨
      ∃ v : ℂ, Complex.normSq v ≤ 1 / 16 ∧ ∀ a : ℕ, slotLoop a s = (a : ℂ) + v := by
  by_cases h1 : s ≤ 1 / 3
  · refine Or.inl fun a => ?_
    simp only [slotLoop, if_pos h1, Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.natCast_re,
      Complex.natCast_im, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re]
    nlinarith
  by_cases h2 : s ≤ 2 / 3
  · refine Or.inr ⟨-(1 / 4 * Complex.I *
      Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I))), ?_, fun a => by
        rw [slotLoop, if_neg h1, if_pos h2, sub_eq_add_neg]⟩
    rw [Complex.normSq_neg, Complex.normSq_eq_norm_sq, norm_mul, norm_mul, Complex.norm_I,
      show -(((2 * Real.pi * (3 * s - 1) : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * (3 * s - 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  · refine Or.inl fun a => ?_
    simp only [slotLoop, if_neg h1, if_neg h2, Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.natCast_re,
      Complex.natCast_im, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re]
    nlinarith

/-- A meridian of a slot is left of the axis. -/
theorem slotLoop_re_lt {n : ℕ} (a : Fin n) {s : ℝ} (hs : s ∈ I) : (slotLoop a s).re < n := by
  have ha : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have ha0 : (0 : ℝ) ≤ a.val := by positivity
  by_cases h1 : s ≤ 1 / 3
  · simp only [slotLoop, if_pos h1, Complex.add_im, Complex.neg_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.natCast_re,
      Complex.natCast_im, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re]
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 h1), hs.1]
  by_cases h2 : s ≤ 2 / 3
  · have h : ‖(1 / 4 * Complex.I *
        Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I)) : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, norm_mul, Complex.norm_I,
        show -(((2 * Real.pi * (3 * s - 1) : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * (3 * s - 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h' := (abs_le.1 ((Complex.abs_re_le_norm _).trans h.le)).1
    rw [slotLoop, if_neg h1, if_pos h2, Complex.sub_re, Complex.natCast_re]
    linarith
  · simp only [slotLoop, if_neg h1, if_neg h2, Complex.add_im, Complex.neg_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.natCast_re,
      Complex.natCast_im, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re]
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 (not_le.1 h2).le), hs.2]

/-- The meridian of a slot is continuous. -/
private theorem continuous_slotLoop (a : ℕ) : Continuous (slotLoop a) := by
  have he : Complex.exp (-((2 * Real.pi * (3 * (2 / 3) - 1) : ℝ) * Complex.I)) = 1 := by
    rw [show (2 * Real.pi * (3 * (2 / 3) - 1) : ℝ) = 2 * Real.pi by ring, Complex.exp_neg]
    push_cast
    rw [Complex.exp_two_pi_mul_I, inv_one]
  have he' : Complex.exp (-((2 * Real.pi * (3 * (1 / 3) - 1) : ℝ) * Complex.I)) = 1 := by
    rw [show (2 * Real.pi * (3 * (1 / 3) - 1) : ℝ) = 0 by ring, Complex.ofReal_zero, zero_mul,
      neg_zero, Complex.exp_zero]
  unfold slotLoop
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro s hs
    obtain rfl : s = 2 / 3 := hs
    simp only [he]
    push_cast
    ring
  · intro s hs
    obtain rfl : s = 1 / 3 := hs
    simp only [if_pos (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num), he']
    push_cast
    ring

/-- The class of a path followed by a track depends only on the values of the track. -/
theorem mk_cast_trans_congr {X : Type*} [TopologicalSpace X] {x a a' : X} (e : a = a')
    (q : Path x a') {t : Path x a} {t' : Path x a'} (h : ∀ s, t' s = t s) :
    FundamentalGroup.Concat.mk ((q.cast rfl e).trans t.symm) =
      FundamentalGroup.Concat.mk (q.trans t'.symm) := by
  subst e
  rw [show t' = t from Path.ext (funext h)]
  simp

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A point whose image misses the larger graph misses the graph. -/
theorem mem_compl_of_image {P Q : Filling S φ} {j : P.bare.W → Q.bare.W}
    (F : P.GraphImage Q j) {z : P.bare.W} (h : j z ∈ Q.graph.supportᶜ) :
    z ∈ P.graph.supportᶜ := by
  rintro (hz | hz) <;> simp only [mem_iUnion, mem_image] at hz <;>
    obtain ⟨c, p, hp, rfl⟩ := hz <;> refine h ?_
  · rw [← F.coupon_eq c p ⟨hp.1, hp.2.1, by
      rw [show p.2.2 = 0 from hp.2.2]; norm_num⟩]
    exact Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ hp⟩)
  · rw [← F.arc_eq c p ⟨by rw [show p.1 = 1 / 2 from hp.1]; norm_num, hp.2.1, by
      rw [show p.2.2 = 0 from hp.2.2]; norm_num⟩]
    exact Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hp⟩)

variable {P : Filling S φ} {ρ : Refinement P} (Q : SurgeryPresentation ρ.toFilling)
  (hQ : Q.components = 0) {K : Fin Q.slots → Bool} {n' : ℕ}
  {Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {g : C(↥P.graph.supportᶜ, X)} {H : P.map.Homotopy g}
  (hhigh : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
    ∀ h, g ⟨Q.surgery (Knot.stereoInv p), h⟩ = x)
  (hview : ∀ l : ℝ → EuclideanSpace ℝ (Fin 3), Continuous l → 1 ≤ l 0 2 →
    (∀ s ∈ I, Q.surgery (Knot.stereoInv (l s)) ∈ ρ.graph.supportᶜ) →
    ∀ (z : ↥P.graph.supportᶜ) (zu : ↥ρ.graph.supportᶜ),
      (z : P.bare.W) = Q.surgery (Knot.stereoInv (l 1)) →
      (zu : P.bare.W) = Q.surgery (Knot.stereoInv (l 1)) →
      ∀ (e : P.map z = ρ.map zu) (p : Path x (Q.viewed zu)) (p₁ : Path x (g z)),
        LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (l s))) p →
        LiesAlong g (fun s => Q.surgery (Knot.stereoInv (l s))) p₁ →
        (p₁.trans (H.evalAt z).symm).Homotopic
          ((p.trans (Q.homotopy.evalAt zu).symm).cast rfl e))

include hQ hhigh hview in
/-- A curve from high above with the paths along it: that of the viewer behind the erased part
and that of the whole presentation, which differ by the homotopies alone. -/
theorem exists_paths_along {l : ℝ → EuclideanSpace ℝ (Fin 3)} (hl : Continuous l)
    (hl0 : 1 ≤ l 0 2) (hmiss : ∀ s ∈ I, Q.surgery (Knot.stereoInv (l s)) ∈ ρ.graph.supportᶜ)
    (z : ↥P.graph.supportᶜ) (zu : ↥ρ.graph.supportᶜ)
    (hz : (z : P.bare.W) = Q.surgery (Knot.stereoInv (l 1)))
    (hzu : (zu : P.bare.W) = Q.surgery (Knot.stereoInv (l 1))) (e : P.map z = ρ.map zu) :
    ∃ (p : Path x (Q.viewed zu)) (p₁ : Path x (g z)),
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (l s))) p ∧
      LiesAlong g (fun s => Q.surgery (Knot.stereoInv (l s))) p₁ ∧
      (p₁.trans (H.evalAt z).symm).Homotopic
        ((p.trans (Q.homotopy.evalAt zu).symm).cast rfl e) := by
  have hc : Continuous fun s : I => Q.surgery (Knot.stereoInv (l s)) :=
    (continuous_injective_surgery Q hQ).1.comp
      (Knot.continuous_stereoInv.comp (hl.comp continuous_subtype_val))
  have hP : ∀ s : I, Q.surgery (Knot.stereoInv (l s)) ∈ P.graph.supportᶜ := fun s =>
    mem_compl_of_image ρ.image (hmiss s s.2)
  let p : Path x (Q.viewed zu) :=
    { toFun := fun s => Q.viewed ⟨Q.surgery (Knot.stereoInv (l s)), hmiss s s.2⟩
      continuous_toFun := Q.viewed.continuous.comp (hc.subtype_mk _)
      source' := Q.viewed_high _ hl0 _
      target' := congrArg Q.viewed (Subtype.ext hzu.symm) }
  let p₁ : Path x (g z) :=
    { toFun := fun s => g ⟨Q.surgery (Knot.stereoInv (l s)), hP s⟩
      continuous_toFun := g.continuous.comp (hc.subtype_mk _)
      source' := hhigh _ hl0 _
      target' := congrArg g (Subtype.ext hz.symm) }
  have hp : LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (l s))) p :=
    fun s => ⟨hmiss s s.2, rfl⟩
  have hp₁ : LiesAlong g (fun s => Q.surgery (Knot.stereoInv (l s))) p₁ := fun s => ⟨hP s, rfl⟩
  exact ⟨p, p₁, hp, hp₁, hview l hl hl0 hmiss z zu hz hzu e p p₁ hp hp₁⟩

variable {hn : slotRank K Q.slots = n'}
  (hdisc : ∀ (i : Fin n') (θ : ℝ) (v : ℂ), Complex.normSq v ≤ 1 / 16 →
    Ξ (Knot.stereoInv (spacePoint Q.slots (drawnPoint Q.word (keptSlot hn i) θ + v) θ)) =
      Knot.stereoInv (spacePoint n' (drawnPoint (dropWord n' Q.word K) i θ + v) θ))
  (hpage : ∀ θ, |θ| ≤ Real.pi / 2 → ∀ z : ℂ, z.re < n' → ∃ q : ℂ, q.re < Q.slots ∧
    q.im = z.im ∧
      Ξ (Knot.stereoInv (spacePoint Q.slots q θ)) = Knot.stereoInv (spacePoint n' z θ))

include hQ hhigh hview hdisc hpage in
/-- **The meridians after erasing.** -/
theorem exists_meridian_erased (i : Fin n') {pu : Path x x}
    (hpu : LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (slotLoop (keptSlot hn i) s) (Real.pi / 2)))) pu) :
    ∃ p : Path x x, LiesAlong g (fun s => (Q.surgery ∘ Ξ.symm) (Knot.stereoInv
        (spacePoint n' (slotLoop i s) (Real.pi / 2)))) p ∧
      FundamentalGroup.Concat.mk p = FundamentalGroup.Concat.mk pu := by
  have hθ : |Real.pi / 2| ≤ Real.pi / 2 := (abs_of_pos (by positivity)).le
  have hcont : ∀ a, Continuous (slotLoop a) := continuous_slotLoop
  have hends : ∀ a, slotLoop a 0 = -Complex.I ∧ slotLoop a 1 = -Complex.I := fun a => by
    constructor <;> norm_num [slotLoop]
  obtain ⟨l, F, q, hl, hlq, hF⟩ := exists_pullback_square Q hQ Ξ hθ (hpage _ hθ)
    (c₀ := slotLoop (keptSlot hn i)) (c := slotLoop i) (hcont _) (hcont _)
    (fun s hs => slotLoop_re_lt _ hs) (fun s hs => slotLoop_re_lt _ hs)
    (fun s hs => (hpu ⟨s, hs⟩).1) fun s hs => by
      rcases slotLoop_cases s with h | ⟨v, hv, h⟩
      · exact Or.inl ⟨h _, h _⟩
      · have hd := hdisc i (Real.pi / 2) v hv
        rw [Exact.drawnPoint_of_abs_le _ _ hθ, Exact.drawnPoint_of_abs_le _ _ hθ] at hd
        exact Or.inr (by rw [h, h]; exact hd)
  have hlow : ∀ s : I, (slotLoop i s).im = -1 → 1 ≤ l s 2 := fun s h => by
    obtain ⟨e, him, -⟩ := hlq s
    rw [e, spacePoint_apply_two, him, h]
    norm_num
  have h0 : 1 ≤ l 0 2 := hlow 0 (by simp [hends])
  have h1 : 1 ≤ l 1 2 := hlow 1 (by simp [hends])
  have hmiss : ∀ s ∈ I, Q.surgery (Knot.stereoInv (l s)) ∈ ρ.graph.supportᶜ := fun s hs => by
    have hF1 := hF 1 ⟨s, hs⟩
    simp only [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] at hF1
    rw [(hlq ⟨s, hs⟩).1, ← hF1]
    exact (F (1, ⟨s, hs⟩)).2
  let zu : ↥ρ.graph.supportᶜ :=
    ⟨Q.surgery (Knot.stereoInv (l 1)), hmiss 1 ⟨zero_le_one, le_rfl⟩⟩
  let z : ↥P.graph.supportᶜ := ⟨zu.1, mem_compl_of_image ρ.image zu.2⟩
  have ha : g z = x := hhigh _ h1 _
  have ha' : Q.viewed zu = x := Q.viewed_high _ h1 _
  have e : P.map z = ρ.map zu := (ρ.image.map_eq z.1 z.2 zu.2).symm
  obtain ⟨pl, p₁, hpl, hp₁, hh⟩ :=
    exists_paths_along Q hQ hhigh hview hl h0 hmiss z zu rfl rfl e
  have hconst := hview (fun _ => l 1) continuous_const h1 (fun _ _ => zu.2) z zu rfl rfl e
    ((Path.refl x).cast rfl ha') ((Path.refl x).cast rfl ha)
    (fun _ => ⟨zu.2, ha'.symm⟩) (fun _ => ⟨z.2, ha.symm⟩)
  refine ⟨p₁.cast rfl ha.symm, fun s => ?_, ?_⟩
  · obtain ⟨-, -, hΞ, -⟩ := hlq s
    obtain ⟨h, e⟩ := hp₁ s
    have hs : (Q.surgery ∘ Ξ.symm) (Knot.stereoInv
        (spacePoint n' (slotLoop i s) (Real.pi / 2))) = Q.surgery (Knot.stereoInv (l s)) := by
      rw [Function.comp_apply, ← hΞ, Diffeomorph.symm_apply_apply]
    beta_reduce
    rw [hs]
    exact ⟨h, e⟩
  · have hpx : pl.cast rfl ha'.symm |>.Homotopic pu := by
      refine (homotopic_of_square Q.viewed F (x := x) (y := x) (fun u => ?_) (fun u => ?_) pu
        (pl.cast rfl ha'.symm) (fun s => ?_) fun s => ?_).symm
      · obtain ⟨e₀, hi, -⟩ := hlq 0
        have hm := (F (u, 0)).2
        rw [hF] at hm
        rw [show F (u, 0) = ⟨_, hm⟩ from Subtype.ext (hF u 0)]
        refine Q.viewed_high _ ?_ _
        simp only [Icc.coe_zero] at hi ⊢
        simp [spacePoint_apply_two, hi, hends]
      · obtain ⟨e₀, hi, -⟩ := hlq 1
        have hm := (F (u, 1)).2
        rw [hF] at hm
        rw [show F (u, 1) = ⟨_, hm⟩ from Subtype.ext (hF u 1)]
        refine Q.viewed_high _ ?_ _
        simp only [Icc.coe_one] at hi ⊢
        simp [spacePoint_apply_two, hi, hends]
      · obtain ⟨h, e⟩ := hpu s
        refine e.trans (congrArg Q.viewed (Subtype.ext ?_))
        rw [hF]
        simp
      · obtain ⟨h, e⟩ := hpl s
        refine e.trans (congrArg Q.viewed (Subtype.ext ?_))
        rw [hF]
        simp [(hlq s).1]
    exact congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r))
      (Path.Homotopic.Quotient.eq.2 ((homotopic_loop_of_trans ha ha' e hconst hh).trans hpx))

include hQ hhigh hview hpage in
/-- **The shifts after erasing.** -/
theorem exists_shift_erased (c : Fin P.graph.coupons) {m₀ m : ℝ} (hm₀ : m₀ < Q.slots)
    (hm : m < n')
    (hbase : ρ.graph.coupon (ρ.image.index c) (1 / 2, 1 / 2, 1) = Q.surgery (Knot.stereoInv
      (spacePoint Q.slots ((m₀ : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I) 0)))
    (hΞ : Ξ (Knot.stereoInv (spacePoint Q.slots ((m₀ : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I) 0)) =
      Knot.stereoInv (spacePoint n' ((m : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I) 0))
    {pu : Path x (Q.viewed (ρ.graph.couponBase (ρ.image.index c)))}
    (hpu : LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
      ((m₀ : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) pu) :
    ∃ p : Path x (g (P.graph.couponBase c)),
      LiesAlong g (fun s => (Q.surgery ∘ Ξ.symm) (Knot.stereoInv (spacePoint n'
        ((m : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
      FundamentalGroup.Concat.mk ((p.trans (H.evalAt (P.graph.couponBase c)).symm).trans
          (P.colouring.couponTrack c).symm) =
        FundamentalGroup.Concat.mk ((pu.trans
          (Q.homotopy.evalAt (ρ.graph.couponBase (ρ.image.index c))).symm).trans
            (ρ.colouring.couponTrack (ρ.image.index c)).symm) := by
  have hθ : |(0 : ℝ)| ≤ Real.pi / 2 := by rw [abs_zero]; positivity
  have him : ∀ (r : ℝ) (s : ℝ), ((r : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I).im = -(1 - 7 / 8 * s) ∧
      ((r : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I).re = r := fun r s => by simp
  obtain ⟨l, F, q, hl, hlq, hF⟩ := exists_pullback_square Q hQ Ξ hθ (hpage _ hθ)
    (c₀ := fun s => (m₀ : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I)
    (c := fun s => (m : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I) (by fun_prop) (by fun_prop)
    (fun s _ => by rw [(him _ s).2]; exact hm₀) (fun s _ => by rw [(him _ s).2]; exact hm)
    (fun s hs => (hpu ⟨s, hs⟩).1) fun s hs => Or.inl
      ⟨by rw [(him _ s).1]; linarith [hs.2], by rw [(him _ s).1]; linarith [hs.2]⟩
  have h0 : 1 ≤ l 0 2 := by
    obtain ⟨e₀, hi, -⟩ := hlq 0
    simp only [Icc.coe_zero] at e₀ hi
    rw [e₀, spacePoint_apply_two, hi, (him _ _).1]
    norm_num
  have hq1 : q 1 = (m₀ : ℂ) - (1 - 7 / 8 * (1 : ℝ) : ℝ) * Complex.I := by
    obtain ⟨-, -, -, h⟩ := hlq 1
    simp only [Icc.coe_one] at h
    refine h ?_
    norm_num
    norm_num at hΞ
    exact hΞ
  have hmiss : ∀ s ∈ I, Q.surgery (Knot.stereoInv (l s)) ∈ ρ.graph.supportᶜ := fun s hs => by
    have hF1 := hF 1 ⟨s, hs⟩
    simp only [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] at hF1
    rw [(hlq ⟨s, hs⟩).1, ← hF1]
    exact (F (1, ⟨s, hs⟩)).2
  have hzu : ((ρ.graph.couponBase (ρ.image.index c)) : P.bare.W) = Q.surgery (Knot.stereoInv (l 1)) := by
    obtain ⟨e₁, -⟩ := hlq 1
    simp only [Icc.coe_one] at e₁
    rw [e₁, hq1]
    refine hbase.trans ?_
    norm_num
  have hz : ((P.graph.couponBase c) : P.bare.W) = Q.surgery (Knot.stereoInv (l 1)) := hzu ▸
    (ρ.image.coupon_eq c _ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by norm_num, by norm_num⟩).symm
  have e : P.map (P.graph.couponBase c) = ρ.map (ρ.graph.couponBase (ρ.image.index c)) := by
    have h := ρ.image.map_eq (P.graph.couponBase c).1 (P.graph.couponBase c).2
      (hz.trans hzu.symm ▸ (ρ.graph.couponBase (ρ.image.index c)).2)
    exact h.symm.trans (congrArg ρ.map (Subtype.ext (hz.trans hzu.symm)))
  obtain ⟨pl, p₁, hpl, hp₁, hh⟩ :=
    exists_paths_along Q hQ hhigh hview hl h0 hmiss (P.graph.couponBase c) (ρ.graph.couponBase (ρ.image.index c)) hz hzu e
  refine ⟨p₁, fun s => ?_, ?_⟩
  · obtain ⟨-, -, hΞ', -⟩ := hlq s
    obtain ⟨h, e⟩ := hp₁ s
    have hs : (Q.surgery ∘ Ξ.symm) (Knot.stereoInv (spacePoint n'
        ((m : ℂ) - (1 - 7 / 8 * s : ℝ) * Complex.I) 0)) = Q.surgery (Knot.stereoInv (l s)) := by
      rw [Function.comp_apply, ← hΞ', Diffeomorph.symm_apply_apply]
    beta_reduce
    rw [hs]
    exact ⟨h, e⟩
  · have hpx : pl.Homotopic pu := by
      refine (homotopic_of_square Q.viewed F (fun u => ?_) (fun u => ?_) pu pl
        (fun s => ?_) fun s => ?_).symm
      · obtain ⟨-, hi, -⟩ := hlq 0
        have hm := (F (u, 0)).2
        rw [hF] at hm
        rw [show F (u, 0) = ⟨_, hm⟩ from Subtype.ext (hF u 0)]
        refine Q.viewed_high _ ?_ _
        simp only [Icc.coe_zero] at hi ⊢
        simp [spacePoint_apply_two, hi]
      · refine congrArg Q.viewed (Subtype.ext ?_)
        obtain ⟨e₁, -⟩ := hlq 1
        simp only [Icc.coe_one] at e₁
        rw [hF, hzu, e₁]
        simp only [Icc.coe_one, hq1, ← add_smul, sub_add_cancel, one_smul]
      · obtain ⟨h, e⟩ := hpu s
        refine e.trans (congrArg Q.viewed (Subtype.ext ?_))
        rw [hF]
        simp
      · obtain ⟨h, e⟩ := hpl s
        refine e.trans (congrArg Q.viewed (Subtype.ext ?_))
        rw [hF]
        simp [(hlq s).1]
    have h2 := (hh.trans ((hpx.hcomp (Path.Homotopic.refl _)).pathCast rfl e)).hcomp
      (Path.Homotopic.refl (P.colouring.couponTrack c).symm)
    exact (congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r))
      (Path.Homotopic.Quotient.eq.2 h2)).trans
      (mk_cast_trans_congr e _ (ρ.image.couponTrack_eq c))

end ShortProofs.SurgeryHQFT
