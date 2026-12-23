/-
Untwisted bands under changes of parameters and deformations.
-/
import Canon.Lemmas.Skein.MarkedLinkStack
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Untwisted bands

A band with two ends is untwisted when it can be flattened with its ends held fixed.  A band
deformed to an untwisted one with its ends held fixed is untwisted, and so is a smaller band
inside an untwisted one.

## Main definitions and results

* `Skein.MarkedBridge.IsRectBand`: one embedded band with two ends.
* `Skein.MarkedBridge.isUntwistedBand_of_deformation`: deformations with fixed ends.
* `Skein.MarkedBridge.isUntwistedBand_comp`: an untwisted band in new parameters is untwisted.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (I) in
/-- The map `g` parametrises one embedded rectangle of `F × ℝ` which meets the boundary exactly
in its two ends. -/
structure IsRectBand (g : ℝ × ℝ → F × ℝ) : Prop where
  /-- The map is smooth on the rectangle. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g bandRect
  /-- Its differential along the rectangle is injective. -/
  immersion : ∀ p ∈ bandRect,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g bandRect p)
  /-- It is injective on the rectangle. -/
  injOn : InjOn g bandRect
  /-- Exactly the two ends lie on the boundary. -/
  boundary_iff : ∀ p ∈ bandRect,
    g p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1

/-- One rectangle is a system of bands exactly when it is an embedded band. -/
theorem isBandSystem_single_iff {c : Fin 0 → ℝ × ℝ → F × ℝ} {a : Fin 1 → ℝ × ℝ → F × ℝ} :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a ↔ IsRectBand I (a 0) := by
  constructor
  · rintro ⟨-, h2, h3, h4, h5, -⟩
    exact ⟨h2 0, h3 0, fun p hp q hq e => (h4 0 0 p hp q hq e).2, h5 0⟩
  · intro h
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j; exact h.smooth
    · intro j; fin_cases j; exact h.immersion
    · intro j j' p hp q hq e
      obtain rfl : j = j' := Subsingleton.elim _ _
      fin_cases j
      exact ⟨rfl, h.injOn hp hq e⟩
    · intro j; fin_cases j; exact h.boundary_iff
    · rw [disjoint_left]
      rintro x ⟨i, -⟩
      exact i.elim0

/-- The ends of the rectangle lie in it. -/
theorem mem_bandRect_end {t a : ℝ} (ht : t = 0 ∨ t = 1) (ha : a ∈ Icc (-1 : ℝ) 1) :
    (t, a) ∈ bandRect := by
  rcases ht with rfl | rfl
  exacts [⟨left_mem_Icc.2 zero_le_one, ha⟩, ⟨right_mem_Icc.2 zero_le_one, ha⟩]

/-! ### Flat bands and deformations -/

/-- Bands which agree on the rectangle are flat together. -/
theorem isFlatBand_congr {g g' : ℝ × ℝ → F × ℝ} (h : EqOn g g' bandRect)
    (hg : IsFlatBand I g) : IsFlatBand I g' := fun p hp => by
  have e := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (f := fun q => (g q).1)
    (f₁ := fun q => (g' q).1) (x := p) (fun q hq => congrArg Prod.fst (h hq).symm)
    (congrArg Prod.fst (h hp).symm)
  exact e ▸ hg p hp

/-- A deformation with fixed ends to an untwisted band shows that a band is untwisted. -/
theorem isUntwistedBand_of_deformation {g : ℝ × ℝ → F × ℝ} {G : ℝ → ℝ × ℝ → F × ℝ}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ => G p.1 p.2) (univ ×ˢ bandRect))
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, IsRectBand I (G u))
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u p = g p)
    (h0 : ∀ p ∈ bandRect, G 0 p = g p) (h1 : IsUntwistedBand I (G 1)) :
    IsUntwistedBand I g := by
  obtain ⟨K, ⟨-, hK⟩, hKb, hKe, hK0, hKf⟩ := h1
  let P : ℝ → ℝ × ℝ → F × ℝ := fun u p =>
    if u ≤ 1 / 2 then G (Real.smoothTransition (3 * u)) p else K (Real.smoothTransition (3 * u - 2))
        0 p
  have hlate : ∀ u, 1 / 3 < u → ∀ p ∈ bandRect, P u p = K (Real.smoothTransition (3 * u - 2)) 0 p :=
      by
    intro u hu p hp
    by_cases h : u ≤ 1 / 2
    · show (if u ≤ 1 / 2 then G (Real.smoothTransition (3 * u)) p else _) = _
      rw [if_pos h, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
        Real.smoothTransition.zero_of_nonpos (show 3 * u - 2 ≤ 0 by linarith), hK0 p hp]
    · exact if_neg h
  have hearly : ∀ u, u < 2 / 3 → ∀ p ∈ bandRect, P u p = G (Real.smoothTransition (3 * u)) p := by
    intro u hu p hp
    by_cases h : u ≤ 1 / 2
    · exact if_pos h
    · show (if u ≤ 1 / 2 then _ else K (Real.smoothTransition (3 * u - 2)) 0 p) = _
      rw [if_neg h, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
        Real.smoothTransition.zero_of_nonpos (show 3 * u - 2 ≤ 0 by linarith), hK0 p hp]
  have hσ : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hrect : ∀ u, ∀ p ∈ bandRect, ∃ Q : ℝ × ℝ → F × ℝ, IsRectBand I Q ∧ EqOn Q (P u) bandRect ∧
      (p.1 = 0 ∨ p.1 = 1 → Q p = g p) := by
    intro u p hp
    by_cases h : u ≤ 1 / 2
    · exact ⟨_, hG _ (hσ (3 * u)), fun q hq => (hearly u (by linarith) q hq).symm,
        hends _ (hσ _) p hp⟩
    · refine ⟨_, isBandSystem_single_iff.1 (hKb _ (hσ (3 * u - 2))),
        fun q hq => (hlate u (by linarith) q hq).symm, fun he => ?_⟩
      exact (hKe _ (hσ _) p hp he).trans (hends 1 (right_mem_Icc.2 zero_le_one) p hp he)
  refine ⟨fun u _ => P u, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => isBandSystem_single_iff.2 ?_,
    fun u _ p hp he => ?_, fun p hp => ?_, ?_⟩
  · have hG' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => G (Real.smoothTransition (3 * p.1)) p.2) (univ ×ˢ bandRect) :=
      hs.comp (f := fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2))
        (((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
          contDiff_snd).contMDiff.contMDiffOn) fun p hp => ⟨trivial, hp.2⟩
    have hK' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => K (Real.smoothTransition (3 * p.1 - 2)) 0 p.2) (univ ×ˢ bandRect) :=
      (hK 0).comp (f := fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2))
        (((Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          contDiff_snd).contMDiff.contMDiffOn) fun p hp => ⟨trivial, hp.2⟩
    rintro ⟨u, p⟩ ⟨-, hp⟩
    rcases lt_or_ge u (1 / 2) with hu | hu
    · refine (hG' (u, p) ⟨trivial, hp⟩).congr_of_eventuallyEq ?_ (hearly u (by linarith) p hp)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_fst).mem_nhds (show u < 2 / 3 by linarith))] with q hq hq'
      exact hearly q.1 hq' q.2 hq.2
    · refine (hK' (u, p) ⟨trivial, hp⟩).congr_of_eventuallyEq ?_ (hlate u (by linarith) p hp)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show 1 / 3 < u by linarith))] with q hq hq'
      exact hlate q.1 hq' q.2 hq.2
  · exact
      { smooth := by
          obtain ⟨Q, hQ, hQP, -⟩ := hrect u (0, 0) (mem_bandRect_end (.inl rfl) (by simp))
          exact hQ.smooth.congr fun q hq => (hQP hq).symm
        immersion := fun p hp => by
          obtain ⟨Q, hQ, hQP, -⟩ := hrect u p hp
          rw [mfderivWithin_congr (fun q hq => (hQP hq).symm) (hQP hp).symm]
          exact hQ.immersion p hp
        injOn := by
          obtain ⟨Q, hQ, hQP, -⟩ := hrect u (0, 0) (mem_bandRect_end (.inl rfl) (by simp))
          exact hQP.injOn_iff.1 hQ.injOn
        boundary_iff := fun p hp => by
          obtain ⟨Q, hQ, hQP, -⟩ := hrect u p hp
          show P u p ∈ _ ↔ _
          rw [← hQP hp]
          exact hQ.boundary_iff p hp }
  · obtain ⟨Q, -, hQP, hQe⟩ := hrect u p hp
    exact (hQP hp).symm.trans (hQe he)
  · show P 0 p = g p
    rw [show P 0 p = G (Real.smoothTransition (3 * 0)) p from if_pos (by norm_num), mul_zero,
      Real.smoothTransition.zero, h0 p hp]
  · refine isFlatBand_congr (fun q hq => ?_) hKf
    show K 1 0 q = P 1 q
    rw [hlate 1 (by norm_num) q hq, Real.smoothTransition.one_of_one_le (by norm_num)]

/-! ### New parameters -/

/-- An untwisted band read through a change of parameters into the rectangle, immersive,
injective and keeping exactly the ends at the ends, is untwisted. -/
theorem isUntwistedBand_comp [IsManifold I ∞ F] {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g)
    {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : ContDiffOn ℝ ∞ Λ bandRect) (hm : MapsTo Λ bandRect bandRect)
    (hinj : InjOn Λ bandRect) (himm : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Λ bandRect p))
    (hend : ∀ p ∈ bandRect, (Λ p).1 = 0 ∨ (Λ p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) :
    IsUntwistedBand I (g ∘ Λ) := by
  obtain ⟨G, ⟨-, hs⟩, hb, he, h0, hf⟩ := hg
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect := TangleStack.uniqueMDiffOn_bandRect
  have himm' : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ bandRect p) := fun p hp => by
    rw [mfderivWithin_eq_fderivWithin]
    exact himm p hp
  have hΛd : ∀ p ∈ bandRect, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ bandRect p :=
    fun p hp => (hΛ.differentiableOn (by simp) p hp).mdifferentiableWithinAt
  have hR := fun u hu' => isBandSystem_single_iff.1 (hb u hu')
  refine ⟨fun u _ => G u 0 ∘ Λ, ⟨fun i => i.elim0, fun _ => ?_⟩,
    fun u hu' => isBandSystem_single_iff.2 ⟨?_, fun p hp => ?_, fun p hp q hq e => ?_,
      fun p hp => ?_⟩, fun u hu' p hp hp' => ?_, fun p hp => h0 _ (hm hp), fun p hp => ?_⟩
  · exact (hs 0).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, Λ q.2))
      ((contDiffOn_fst.prodMk (hΛ.comp contDiffOn_snd fun q hq => hq.2)).contMDiffOn)
      fun q hq => ⟨trivial, hm hq.2⟩
  · exact (hR u hu').smooth.comp hΛ.contMDiffOn hm
  · show Injective (mfderivWithin _ _ (G u 0 ∘ Λ) bandRect p)
    rw [mfderivWithin_comp p ((hR u hu').smooth.mdifferentiableOn (by simp) _ (hm hp))
      (hΛd p hp) hm (hu p hp)]
    exact ((hR u hu').immersion _ (hm hp)).comp (himm' p hp)
  · exact hinj hp hq ((hR u hu').injOn (hm hp) (hm hq) e)
  · exact ((hR u hu').boundary_iff _ (hm hp)).trans (hend p hp)
  · exact he u hu' _ (hm hp) ((hend p hp).2 hp')
  · show Injective (mfderivWithin _ I ((Prod.fst ∘ G 1 0) ∘ Λ) bandRect p)
    rw [mfderivWithin_comp p ((contMDiff_fst.comp_contMDiffOn
      (hR 1 (right_mem_Icc.2 zero_le_one)).smooth).mdifferentiableOn (by simp) _ (hm hp))
      (hΛd p hp) hm (hu p hp)]
    exact (hf _ (hm hp)).comp (himm' p hp)

end Skein.MarkedBridge
