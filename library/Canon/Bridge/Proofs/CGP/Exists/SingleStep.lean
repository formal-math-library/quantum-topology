import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies of closed graphs in a vector space in one step

In a vector space one smooth family of closed graphs is run after another by adding the two and
taking away the graph where they meet, so isotopic closed graphs are joined by one family.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.isotopyStep_of_isIsotopic`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ClosedEmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A map into the tangent bundle of a vector space is smooth when its two coordinates are. -/
theorem contMDiffOn_tangentBundle_iff {f : X → TangentBundle 𝓘(ℝ, E) E} {S : Set X} :
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E).tangent ∞ f S ↔
      ContDiffOn ℝ ∞ (fun p => (f p).proj) S ∧ ContDiffOn ℝ ∞ (fun p => ((f p).2 : E)) S := by
  constructor
  · intro h
    have h1 := contMDiff_tangentBundleModelSpaceHomeomorph.comp_contMDiffOn h (n := ∞)
    have h2 : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E × E) ∞ (fun p => ((f p).proj, ((f p).2 : E))) S := by
      rw [modelWithCornersSelf_prod]
      exact h1
    rw [contMDiffOn_iff_contDiffOn] at h2
    exact ⟨h2.fst, h2.snd⟩
  · rintro ⟨h1, h2⟩
    have h3 := h1.contMDiffOn.prodMk h2.contMDiffOn
    rw [chartedSpaceSelf_prod] at h3
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h3

/-- The point and vector `a + b - c` of three points with vectors. -/
def combine (a b c : TangentBundle 𝓘(ℝ, E) E) : TangentBundle 𝓘(ℝ, E) E :=
  ⟨a.proj + b.proj - c.proj, (show E from a.2) + (show E from b.2) - (show E from c.2)⟩

theorem combine_left (a b : TangentBundle 𝓘(ℝ, E) E) : combine a b b = a := by
  refine Bundle.TotalSpace.ext (add_sub_cancel_right _ _) (heq_of_eq ?_)
  exact add_sub_cancel_right (show E from a.2) _

theorem combine_right (a b : TangentBundle 𝓘(ℝ, E) E) : combine a b a = b := by
  refine Bundle.TotalSpace.ext (add_sub_cancel_left _ _) (heq_of_eq ?_)
  exact add_sub_cancel_left (show E from a.2) _

theorem contMDiffOn_combine {f g h : X → TangentBundle 𝓘(ℝ, E) E} {S : Set X}
    (hf : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E).tangent ∞ f S)
    (hg : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E).tangent ∞ g S)
    (hh : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E).tangent ∞ h S) :
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E).tangent ∞ (fun p => combine (f p) (g p) (h p)) S := by
  obtain ⟨f1, f2⟩ := contMDiffOn_tangentBundle_iff.1 hf
  obtain ⟨g1, g2⟩ := contMDiffOn_tangentBundle_iff.1 hg
  obtain ⟨h1, h2⟩ := contMDiffOn_tangentBundle_iff.1 hh
  exact contMDiffOn_tangentBundle_iff.2 ⟨(f1.add g1).sub h1, (f2.add g2).sub h2⟩

variable {T T' T'' : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E}

theorem IsotopyStep.refl (T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E) : IsotopyStep T T :=
  .of_hasPieces (EmbeddedRibbonGraph.hasPieces_self T.1)

/-- A step run backwards is a step. -/
theorem IsotopyStep.symm (h : IsotopyStep T T') : IsotopyStep T' T := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hmid, hl0, he0, hc0,
    eL, eE, eC, cl, ce, cc, hl1, he1, hc1⟩ := h
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  have hs' : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
      fun p : ℝ × (ℝ × ℝ) => (1 - p.1, p.2) :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨fun i p => loop (eL.symm i) (1 - p.1, p.2), fun i p => edge (eE.symm i) (1 - p.1, p.2),
    fun c p => coupon (eC.symm c) (1 - p.1, p.2), fun i => (hl _).comp hs,
    fun i => (he _).comp hs.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
    fun c => (hc _).comp hs', fun s => ?_, fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_, ?_⟩
  · obtain ⟨S, fL, fE, fC, dl, de, dc, hL, hE, hC⟩ := hmid (1 - s)
    refine ⟨S, eL.symm.trans fL, eE.symm.trans fE, eC.symm.trans fC, fun i => ?_, fun i => ?_,
      fun i => ?_, fun i t => hL _ t, fun i t ht => hE _ t ht, fun i p hp => hC _ p hp⟩
    · rw [Equiv.trans_apply, dl, ← cl (eL.symm i), Equiv.apply_symm_apply]
    · rw [Equiv.trans_apply, de, ← ce (eE.symm i), Equiv.apply_symm_apply]
    · rw [Equiv.trans_apply, dc, ← cc (eC.symm i), Equiv.apply_symm_apply]
  · show loop (eL.symm i) (1 - 0, t) = _
    rw [sub_zero]
    exact (hl1 _ t).symm.trans (by rw [Equiv.apply_symm_apply])
  · show edge (eE.symm i) (1 - 0, t) = _
    rw [sub_zero]
    exact (he1 _ t ht).symm.trans (by rw [Equiv.apply_symm_apply])
  · show coupon (eC.symm c) (1 - 0, p) = _
    rw [sub_zero]
    exact (hc1 _ p hp).symm.trans (by rw [Equiv.apply_symm_apply])
  · refine ⟨eL.symm, eE.symm, eC.symm, fun i => ?_, fun i => ?_, fun i => ?_, fun i t => ?_,
      fun i t ht => ?_, fun i p hp => ?_⟩
    · rw [← cl (eL.symm i), Equiv.apply_symm_apply]
    · rw [← ce (eE.symm i), Equiv.apply_symm_apply]
    · rw [← cc (eC.symm i), Equiv.apply_symm_apply]
    · show _ = loop (eL.symm i) (1 - 1, t)
      rw [sub_self, hl0]
    · show _ = edge (eE.symm i) (1 - 1, t)
      rw [sub_self, he0 _ t ht]
    · show _ = coupon (eC.symm i) (1 - 1, p)
      rw [sub_self, hc0 _ p hp]

/-- One step after another is a step. -/
theorem IsotopyStep.trans (h : IsotopyStep T T') (h' : IsotopyStep T' T'') :
    IsotopyStep T T'' := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hmid, hl0, he0, hc0,
    eL, eE, eC, cl, ce, cc, hl1, he1, hc1⟩ := h
  obtain ⟨loop', edge', coupon', hl', he', hc', hmid', hl0', he0', hc0',
    eL', eE', eC', cl', ce', cc', hl1', he1', hc1'⟩ := h'
  set θ := Real.smoothTransition with hθ
  have hθd : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have ha : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => (θ (2 * p.1), p.2) := fun {Y} _ _ =>
    (hθd.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hb : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => (θ (2 * p.1 - 1), p.2) := fun {Y} _ _ =>
    (hθd.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  have h1 : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => ((1 : ℝ), p.2) := fun {Y} _ _ =>
    contDiff_const.prodMk contDiff_snd
  set L : Fin T.1.numLoops → ℝ × ℝ → TangentBundle 𝓘(ℝ, E) E := fun i p =>
    combine (loop i (θ (2 * p.1), p.2)) (loop' (eL i) (θ (2 * p.1 - 1), p.2)) (loop i (1, p.2))
    with hL
  set G : Fin T.1.numEdges → ℝ × ℝ → TangentBundle 𝓘(ℝ, E) E := fun i p =>
    combine (edge i (θ (2 * p.1), p.2)) (edge' (eE i) (θ (2 * p.1 - 1), p.2)) (edge i (1, p.2))
    with hG
  set K : Fin T.1.numCoupons → ℝ × (ℝ × ℝ) → E := fun c p =>
    coupon c (θ (2 * p.1), p.2) + coupon' (eC c) (θ (2 * p.1 - 1), p.2) - coupon c (1, p.2)
    with hK
  -- the family is the first one up to one half and the second one afterwards
  have h10 : ∀ i t, loop' (eL i) (0, t) = loop i (1, t) := fun i t => (hl0' _ t).trans (hl1 i t)
  have h10e : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge' (eE i) (0, t) = edge i (1, t) := fun i t ht =>
    (he0' _ t ht).trans (he1 i t ht)
  have h10c : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon' (eC c) (0, p) = coupon c (1, p) :=
    fun c p hp => (hc0' _ p hp).trans (hc1 c p hp)
  have hfirst : ∀ s : ℝ, 2 * s ≤ 1 → (∀ i t, L i (s, t) = loop i (θ (2 * s), t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G i (s, t) = edge i (θ (2 * s), t)) ∧
      ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, K c (s, p) = coupon c (θ (2 * s), p) := fun s hs => by
    have e : θ (2 * s - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_⟩
    · simp only [hL, e, h10, combine_left]
    · simp only [hG, e, h10e i t ht, combine_left]
    · simp only [hK, e, h10c c p hp, add_sub_cancel_right]
  have hsecond : ∀ s : ℝ, 1 ≤ 2 * s → (∀ i t, L i (s, t) = loop' (eL i) (θ (2 * s - 1), t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G i (s, t) = edge' (eE i) (θ (2 * s - 1), t)) ∧
      ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, K c (s, p) = coupon' (eC c) (θ (2 * s - 1), p) :=
    fun s hs => by
    have e : θ (2 * s) = 1 := Real.smoothTransition.one_of_one_le hs
    exact ⟨fun i t => by simp only [hL, e, combine_right],
      fun i t _ => by simp only [hG, e, combine_right],
      fun c p _ => by simp only [hK, e, add_sub_cancel_left]⟩
  refine ⟨L, G, K, fun i => contMDiffOn_univ.1 (contMDiffOn_combine
      ((hl i).comp ha.contMDiff).contMDiffOn ((hl' _).comp hb.contMDiff).contMDiffOn
      ((hl i).comp h1.contMDiff).contMDiffOn),
    fun i => contMDiffOn_combine ((he i).comp ha.contMDiff.contMDiffOn fun p hp => ⟨trivial, hp.2⟩)
      ((he' _).comp hb.contMDiff.contMDiffOn fun p hp => ⟨trivial, hp.2⟩)
      ((he i).comp h1.contMDiff.contMDiffOn fun p hp => ⟨trivial, hp.2⟩),
    fun c => contMDiff_iff_contDiff.2
      ((((contMDiff_iff_contDiff.1 (hc c)).comp ha).add
        ((contMDiff_iff_contDiff.1 (hc' _)).comp hb)).sub
        ((contMDiff_iff_contDiff.1 (hc c)).comp h1)),
    fun s => ?_, fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_, ?_⟩
  · rcases le_total (2 * s) 1 with hs | hs
    · obtain ⟨a, b, c⟩ := hfirst s hs
      obtain ⟨S, hS⟩ := hmid (θ (2 * s))
      exact ⟨S, hS.congr (fun i t => (a i t).symm) (fun i t ht => (b i t ht).symm)
        fun i p hp => (c i p hp).symm⟩
    · obtain ⟨a, b, c⟩ := hsecond s hs
      obtain ⟨S, fL, fE, fC, dl, de, dc, hL', hE', hC'⟩ := hmid' (θ (2 * s - 1))
      exact ⟨S, eL.trans fL, eE.trans fE, eC.trans fC, fun i => (dl _).trans (cl i),
        fun i => (de _).trans (ce i), fun i => (dc _).trans (cc i),
        fun i t => (hL' _ t).trans (a i t).symm, fun i t ht => (hE' _ t ht).trans (b i t ht).symm,
        fun i p hp => (hC' _ p hp).trans (c i p hp).symm⟩
  · rw [(hfirst 0 (by norm_num)).1, mul_zero, show θ 0 = 0 from Real.smoothTransition.zero, hl0]
  · rw [(hfirst 0 (by norm_num)).2.1 i t ht, mul_zero,
      show θ 0 = 0 from Real.smoothTransition.zero, he0 i t ht]
  · rw [(hfirst 0 (by norm_num)).2.2 c p hp, mul_zero,
      show θ 0 = 0 from Real.smoothTransition.zero, hc0 c p hp]
  · obtain ⟨a, b, c⟩ := hsecond 1 (by norm_num)
    have e : θ (2 * 1 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    exact ⟨eL.trans eL', eE.trans eE', eC.trans eC', fun i => (cl' _).trans (cl i),
      fun i => (ce' _).trans (ce i), fun i => (cc' _).trans (cc i),
      fun i t => (hl1' _ t).trans (by simp only [a, e]),
      fun i t ht => (he1' _ t ht).trans (by simp only [b i t ht, e]),
      fun i p hp => (hc1' _ p hp).trans (by simp only [c i p hp, e])⟩

/-- **Isotopic closed graphs in a vector space are joined by one step.** -/
theorem isotopyStep_of_isIsotopic (h : IsIsotopic T T') : IsotopyStep T T' :=
  (⟨IsotopyStep.refl, IsotopyStep.symm, IsotopyStep.trans⟩ :
    Equivalence (IsotopyStep (κ := κ) (Coupon := Coupon) (I := 𝓘(ℝ, E)) (M := E))).eqvGen_iff.1 h

end Canon.ClosedEmbeddedRibbonGraph

end
