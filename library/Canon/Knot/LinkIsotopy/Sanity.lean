/-
Tests for isotopies of oriented links, their composition and isotopies between isotopies.
-/
import Canon.Knot.LinkIsotopy
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Tangle.CollaredCurves
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Knot.Link.Isotopy.Sanity

open scoped Manifold ContDiff Topology
open TangleB.Curve

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {L L' L'' : Link I M n}

/-- An isotopy of oriented links exists between two links exactly when they are equivalent as
oriented links with unnumbered components: same number, renumbering and isotopy. -/
theorem nonempty_isotopy_iff : Nonempty (Isotopy L L') ↔ L.Equivalent L' := by
  constructor
  · rintro ⟨f⟩
    have h1 : L.IsotopicB (f.toFun 1) := by
      obtain ⟨ε, hε, h0⟩ := f.start'
      exact ⟨f.toFun, f.contMDiff', h0 0 hε, rfl⟩
    obtain ⟨σ, θ, hθ⟩ := f.isReparametrization'
    have h2 : (L'.reindex σ).IsotopicB (f.toFun 1) :=
      isotopic_of_reparam θ (fun i => (hθ i).1) (fun i => (hθ i).2.1) (fun i => (hθ i).2.2.1)
        fun i t => (hθ i).2.2.2 t
    exact Equivalent.symm ⟨σ, h2.trans h1.symm⟩
  · intro h
    obtain ⟨σ, F, hF, h0, h1⟩ := h.symm
    refine ⟨⟨fun t => F (1 - smoothStep t), fun i => ?_, ⟨1 / 3, by norm_num, fun t ht => ?_⟩,
      ⟨1 / 3, by norm_num, fun t ht => ?_⟩, ?_⟩⟩
    · have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => 1 - smoothStep p.1 :=
        (contMDiff_iff_contDiff.2 (contDiff_const.sub smoothStep_contDiff)).comp contMDiff_fst
      exact (hF i).comp (hφ.prodMk contMDiff_snd)
    · rw [smoothStep_of_le ht.le, sub_zero, h1]
    · rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ t by linarith),
        smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    · refine ⟨σ, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => ?_⟩⟩
      rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), sub_self, h0]
      rfl

/-- No isotopy of oriented links carries the Hopf link to the unlink. -/
theorem isEmpty_isotopy_hopfLink_unlink : IsEmpty (Isotopy hopfLink (unlink 2)) :=
  ⟨fun f => not_equivalent_hopfLink_unlink (nonempty_isotopy_iff.1 ⟨f⟩)⟩

/-! ### The directions of the components -/

/-- An isotopy respects the directions of the components: none carries the Hopf link to the Hopf
link with one of its two circles run backwards, whose linking number has the other sign. -/
theorem isEmpty_isotopy_hopfLink_reorient :
    IsEmpty (Isotopy hopfLink (hopfLink.reorient ![true, false])) :=
  ⟨fun f => not_equivalent_reorient_hopfLink (nonempty_isotopy_iff.1 ⟨f⟩).symm⟩

/-- Running both circles of the Hopf link backwards keeps the linking number, and an isotopy
carries the link there. -/
theorem nonempty_isotopy_hopfLink_reverse : Nonempty (Isotopy hopfLink hopfLink.reverse) :=
  nonempty_isotopy_iff.2 ⟨1, hopfLink_isotopic_reverse⟩

/-- No isotopy carries the left trefoil to the unknot. -/
theorem isEmpty_isotopy_leftTrefoil_unknot : IsEmpty (Isotopy leftTrefoil unknot) :=
  ⟨fun f => not_isotopic_leftTrefoil_unknot <| by
    obtain ⟨σ, h⟩ := nonempty_isotopy_iff.1 ⟨f⟩
    rwa [show leftTrefoil.reindex σ = leftTrefoil by
      rw [Subsingleton.elim σ 1]; rfl] at h⟩

/-- The left trefoil is invertible: an isotopy of oriented knots carries it to itself run
backwards. -/
theorem nonempty_isotopy_leftTrefoil_reverse :
    Nonempty (Isotopy leftTrefoil leftTrefoil.reverse) :=
  nonempty_isotopy_iff.2 ⟨1, leftTrefoil_isotopic_reverse⟩

/-- Forgetting the directions gives the unoriented notion: two links are equivalent as unoriented
links exactly when some choice of directions on the first is carried to the second by an isotopy
of oriented links. -/
theorem exists_nonempty_isotopy_reorient_iff :
    (∃ ε, Nonempty (Isotopy (L.reorient ε) L')) ↔ L.UnorientedEquivalent L' := by
  constructor
  · rintro ⟨ε, h⟩
    obtain ⟨σ, hσ⟩ := nonempty_isotopy_iff.1 h
    exact ⟨σ, fun i => ε (σ i), hσ⟩
  · rintro ⟨σ, ε, h⟩
    refine ⟨fun i => ε (σ.symm i), nonempty_isotopy_iff.2 ⟨σ, ?_⟩⟩
    have e : (L.reorient fun i => ε (σ.symm i)).reindex σ = (L.reindex σ).reorient ε := by
      ext i t
      show L (σ i) (flip (ε (σ.symm (σ i))) t) = L (σ i) (flip (ε i) t)
      rw [σ.symm_apply_apply]
    rwa [e]

/-- The isotopy that does not move is at rest at every time. -/
theorem refl_apply (L : Link I M n) (t : ℝ) : (Isotopy.refl L).toFun t = L := rfl

/-- A composite starts where the first isotopy starts. -/
theorem trans_apply_zero (f : Isotopy L L') (g : Isotopy L' L'') : (f.trans g).toFun 0 = L := by
  obtain ⟨ε, hε, h⟩ := (f.trans g).start'
  exact h 0 hε

/-- Halfway a composite is where the first isotopy arrives. -/
theorem trans_apply_half (f : Isotopy L L') (g : Isotopy L' L'') :
    (f.trans g).toFun (1 / 2) = f.toFun 1 := by
  rw [f.trans_apply_of_le g le_rfl]; norm_num

/-- Being isotopic is reflexive. -/
theorem isIsotopic_self (f : Isotopy L L') : f.IsIsotopic f :=
  ⟨fun _ => f, rfl, rfl, fun i => (f.contMDiff' i).comp contMDiff_snd⟩

/-- Two isotopies with the same motion are equal. -/
theorem eq_of_toFun {f g : Isotopy L L'} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-! ### Sliding a link along itself -/

/-- The smooth motion that slides each component of `L` along itself through the parameter `c`. -/
def slide (L : Link I M n) (c : ℝ) : Isotopy L L where
  toFun t := L.reparam (fun _ s => s + c * smoothStep t) (fun _ => contDiff_id.add contDiff_const)
    (fun _ s => by simp) fun _ s => by ring
  contMDiff' i := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × ℝ => p.2 + c * smoothStep p.1 :=
      contMDiff_snd.add
        ((contMDiff_iff_contDiff.2 (contDiff_const.mul smoothStep_contDiff)).comp contMDiff_fst)
    exact (L.contMDiff i).comp h
  start' := ⟨1 / 3, by norm_num, fun t ht => by
    ext i s; simp [reparam_apply, smoothStep_of_le ht.le]⟩
  finish' := ⟨1 / 3, by norm_num, fun t ht => by
    ext i s
    simp [reparam_apply, smoothStep_of_ge (show (2 : ℝ) / 3 ≤ t by linarith),
      smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]⟩
  isReparametrization' := ⟨1, fun _ s => s + c, fun i => ⟨contDiff_id.add contDiff_const,
    fun t => by simp, fun t => by ring, fun t => by
      simp [reparam_apply, smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]⟩⟩

/-- Halfway through sliding by `c` the components are shifted by a part of `c`. -/
theorem slide_apply (L : Link I M n) (c t : ℝ) (i : Fin n) (s : ℝ) :
    (slide L c).toFun t i s = L i (s + c * smoothStep t) := rfl

/-- An oriented link slid along itself, by a full turn or by any part of one, is isotopic to the
link at rest: the parametrization at the end of an isotopy is no part of it. -/
theorem slide_isIsotopic_refl (L : Link I M n) (c : ℝ) :
    (slide L c).IsIsotopic (Isotopy.refl L) := by
  refine ⟨fun u => slide L (c * (1 - u)), by simp, eq_of_toFun ?_, fun i => ?_⟩
  · funext t
    ext i s
    simp [slide, refl, reparam_apply]
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × ℝ × ℝ => p.2.2 + c * (1 - p.1) * smoothStep p.2.1 :=
      (contMDiff_snd.comp contMDiff_snd).add
        (((contMDiff_iff_contDiff.2 (contDiff_const.mul (contDiff_const.sub contDiff_id))).comp
          contMDiff_fst).mul
          ((contMDiff_iff_contDiff.2 smoothStep_contDiff).comp (contMDiff_fst.comp contMDiff_snd)))
    exact (L.contMDiff i).comp h

/-- An isotopy that only slides a link along itself is isotopic to the link at rest, whatever
parametrization it ends at. -/
theorem isIsotopic_refl_of_sliding (L : Link I M n) (c : ℝ) (f : Isotopy L L)
    (hf : ∀ t i s, f.toFun t i s = L i (s + c * smoothStep t)) :
    f.IsIsotopic (Isotopy.refl L) := by
  rw [show f = slide L c from eq_of_toFun (funext fun t => Link.ext fun i s => hf t i s)]
  exact slide_isIsotopic_refl L c

/-- Slides add up under composition: the composite of the slides by `c` and by `d` ends shifted
by `c + d`. -/
theorem slide_trans_slide_apply_one (L : Link I M n) (c d : ℝ) (i : Fin n) (s : ℝ) :
    ((slide L c).trans (slide L d)).toFun 1 i s = L i (s + (c + d)) := by
  have h : (slide L c).toFun 1 i s = L i (s + c) := by
    simp [slide, reparam_apply, smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
  rw [(slide L c).trans_apply_of_gt (slide L d) (by norm_num) i s h, slide_apply,
    show (2 * 1 - 1 : ℝ) = 1 by norm_num, smoothStep_of_ge (by norm_num), mul_one, add_assoc]

/-- Three quarters of the way the composite of a slide by `c` and a slide by `d` has shifted the
components by `c` and half of `d`. -/
theorem trans_of_slides_apply_three_quarters (L : Link I M n) (c d : ℝ) (f g : Isotopy L L)
    (hf : ∀ t i s, f.toFun t i s = L i (s + c * smoothStep t))
    (hg : ∀ t i s, g.toFun t i s = L i (s + d * smoothStep t)) (i : Fin n) (s : ℝ) :
    (f.trans g).toFun (3 / 4) i s = L i (s + c + d / 2) := by
  have h : f.toFun 1 i s = L i (s + c) := by
    rw [hf, smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), mul_one]
  rw [f.trans_apply_of_gt g (by norm_num) i s h, hg, show (2 * (3 / 4) - 1 : ℝ) = 1 / 2 by norm_num,
    smoothStep_eq_half_iff.2 rfl, mul_one_div]

/-- A quarter of the way a composite has slid the components by half of the `c` by which its first
isotopy slides them. -/
theorem trans_of_slide_apply_quarter {L L' : Link I M n} (c : ℝ) (f : Isotopy L L)
    (g : Isotopy L L') (hf : ∀ t i s, f.toFun t i s = L i (s + c * smoothStep t)) (i : Fin n)
    (s : ℝ) : (f.trans g).toFun (1 / 4) i s = L i (s + c / 2) := by
  rw [f.trans_apply_of_le g (by norm_num), hf, show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num,
    smoothStep_eq_half_iff.2 rfl, mul_one_div]

/-! ### Isotopic isotopies move each component to the same component -/

/-- Isotopic isotopies send each component of the first link to the same component of the second
link. -/
theorem endPerm_eq_of_isIsotopic {f g : Isotopy L L'} (h : f.IsIsotopic g) :
    f.endPerm = g.endPerm := by
  obtain ⟨F, rfl, rfl, hF⟩ := h
  have := L.t2Space
  refine Equiv.ext fun i => ?_
  have hc : Continuous fun u : ℝ => (F u).toFun 1 i 0 :=
    ((hF i).continuous.comp (by fun_prop : Continuous fun u : ℝ => ((u, (1 : ℝ), (0 : ℝ)))))
  have hloc : IsLocallyConstant fun u : ℝ => (F u).endPerm i := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ (F u).endPerm i}, Set.range (L' j)) := by
      refine (Set.toFinite _).isClosed_biUnion fun j _ => ?_
      rw [← (L'.periodic j).image_Icc (by positivity) 0]
      exact (isCompact_Icc.image (L'.contMDiff j).continuous).isClosed
    have hu : (F u).toFun 1 i 0 ∉ ⋃ j ∈ {j | j ≠ (F u).endPerm i}, Set.range (L' j) := by
      simp only [Set.mem_iUnion, Set.mem_range, not_exists]
      intro j hj s hs
      rw [((F u).endParam_spec i).2.2.2 0] at hs
      exact hj (L'.injective hs).1
    filter_upwards [hc.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds hu)] with v hv
    by_contra hne
    exact hv (Set.mem_biUnion hne ⟨_, (((F v).endParam_spec i).2.2.2 0).symm⟩)
  exact hloc.apply_eq_of_preconnectedSpace 0 1

/-! ### The numbering and the parameters at the arrival are determined -/

/-- An isotopy arrives at one numbering of the components, and at parameters that are unique up
to whole turns, so that the choice of them is harmless. -/
theorem endPerm_endParam_unique (f : Isotopy L L') (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ → ℝ)
    (h : ∀ i t, f.toFun 1 i t = L' (σ i) (θ i t)) :
    σ = f.endPerm ∧ ∀ i t, ∃ k : ℤ, θ i t = f.endParam i t + k * (2 * Real.pi) := by
  have key : ∀ i t, σ i = f.endPerm i ∧
      ∃ k : ℤ, θ i t = f.endParam i t + k * (2 * Real.pi) := fun i t => by
    have e := h i t
    rw [(f.endParam_spec i).2.2.2 t] at e
    obtain ⟨h1, k, hk⟩ := L'.injective e.symm
    exact ⟨h1, k, by linarith⟩
  exact ⟨Equiv.ext fun i => (key i 0).1, fun i t => (key i t).2⟩

/-- After the time `1 / 2` the composite is the second isotopy seen through any numbering and
parameters at which the first arrives, not just the chosen ones. -/
theorem trans_apply_of_arrival (f : Isotopy L L') (g : Isotopy L' L'') (σ : Equiv.Perm (Fin n))
    (θ : Fin n → ℝ → ℝ) (h : ∀ i t, f.toFun 1 i t = L' (σ i) (θ i t)) {t : ℝ} (ht : 1 / 2 < t)
    (i : Fin n) (s : ℝ) :
    (f.trans g).toFun t i s = g.toFun (2 * t - 1) (σ i) (θ i s) :=
  f.trans_apply_of_gt g ht i s (h i s)

/-- A composite moves the components by the product of the two renumberings. -/
theorem endPerm_trans (f : Isotopy L L') (g : Isotopy L' L'') :
    (f.trans g).endPerm = f.endPerm.trans g.endPerm := by
  refine (endPerm_endParam_unique _ _ (fun i t => g.endParam (f.endPerm i) (f.endParam i t))
    fun i t => ?_).1.symm
  rw [f.trans_apply_of_gt g (by norm_num) i t ((f.endParam_spec i).2.2.2 t),
    show (2 * 1 - 1 : ℝ) = 1 by norm_num, (g.endParam_spec _).2.2.2]
  rfl

/-- Three quarters of the way a composite is the second isotopy half way. -/
theorem trans_apply_three_quarters (f : Isotopy L L') (g : Isotopy L' L'') (i j : Fin n) (s u : ℝ)
    (h : f.toFun 1 i s = L' j u) : (f.trans g).toFun (3 / 4) i s = g.toFun (1 / 2) j u := by
  rw [f.trans_apply_of_gt g (by norm_num) i s h]
  norm_num

/-- An isotopy followed by rest stays, in its second half, at the link where it arrived. -/
theorem trans_refl_apply_three_quarters (f : Isotopy L L') :
    (f.trans (Isotopy.refl L')).toFun (3 / 4) = f.toFun 1 := by
  ext i s
  rw [f.trans_apply_of_gt _ (by norm_num) i s ((f.endParam_spec i).2.2.2 s),
    (f.endParam_spec i).2.2.2 s]
  rfl

/-- A link and any renumbering and reparametrization of it in its directions are joined by an
isotopy that does not move. -/
theorem exists_isotopy_at_rest (h : L'.IsReparametrization L) :
    ∃ f : Isotopy L L', ∀ t, f.toFun t = L :=
  ⟨⟨fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, h⟩, fun _ => rfl⟩

/-- At rest every component stays in its own place. -/
theorem endPerm_refl (L : Link I M n) : (Isotopy.refl L).endPerm = 1 :=
  Equiv.ext fun i =>
    (L.injective (show L i 0 = _ from ((Isotopy.refl L).endParam_spec i).2.2.2 0)).1.symm

/-- A loop isotopic to rest brings every component back to its own place. -/
theorem endPerm_eq_one_of_isIsotopic_refl (f : Isotopy L L) (h : f.IsIsotopic (Isotopy.refl L)) :
    f.endPerm = 1 :=
  (endPerm_eq_of_isIsotopic h).trans (endPerm_refl L)

/-- The isotopy at rest is the only loop that composes with itself to itself: such a loop moves
at each time as it does at half that time, so it never leaves the link. -/
theorem trans_self_eq_iff (f : Isotopy L L) : f.trans f = f ↔ f = Isotopy.refl L := by
  constructor
  · intro h
    obtain ⟨ε, hε, hf⟩ := f.start'
    have hhalf : ∀ t ≤ (1 : ℝ), f.toFun t = f.toFun (t / 2) := fun t ht => by
      conv_rhs => rw [← h]
      rw [f.trans_apply_of_le f (by linarith), show 2 * (t / 2) = t by ring]
    have hpow : ∀ (k : ℕ) (t : ℝ), t ≤ 1 → f.toFun t = f.toFun (t / 2 ^ k) := by
      intro k
      induction k with
      | zero => intro t _; simp
      | succ k ih =>
        intro t ht
        have hle : t / 2 ^ k ≤ 1 := by
          rcases le_or_gt t 0 with h0 | h0
          · exact le_trans (div_nonpos_of_nonpos_of_nonneg h0 (by positivity)) zero_le_one
          · exact (div_le_self h0.le (one_le_pow₀ one_le_two)).trans ht
        rw [ih t ht, hhalf _ hle, pow_succ, div_div]
    have hrest : ∀ t ≤ (1 : ℝ), f.toFun t = L := fun t ht => by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two (α := ℝ))
      rw [hpow k t ht]
      refine hf _ (lt_of_le_of_lt (div_le_div_of_nonneg_right ht (by positivity)) ?_)
      rw [div_lt_iff₀ (by positivity)]
      rwa [div_lt_iff₀ hε, mul_comm] at hk
    refine eq_of_toFun (funext fun t => ?_)
    rcases le_or_gt t 1 with ht | ht
    · exact hrest t ht
    · obtain ⟨δ, hδ, hg⟩ := f.finish'
      rw [hg t (by linarith), hrest 1 le_rfl]
      rfl
  · rintro rfl
    refine eq_of_toFun (funext fun t => ?_)
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [(Isotopy.refl L).trans_apply_of_le _ ht]
      rfl
    · ext i s
      rw [(Isotopy.refl L).trans_apply_of_gt _ ht i s (refl_apply L 1 ▸ rfl : _ = L i s)]
      rfl

/-! ### Isotopy of isotopies is an equivalence relation compatible with composition -/

/-- Isotopy of isotopies is symmetric. -/
theorem isIsotopic_symm {f g : Isotopy L L'} (h : f.IsIsotopic g) : g.IsIsotopic f := by
  obtain ⟨F, h0, h1, hF⟩ := h
  refine ⟨fun u => F (1 - u), by simp [h1], by simp [h0], fun i => ?_⟩
  exact (hF i).comp (((contMDiff_iff_contDiff.2 (contDiff_const.sub contDiff_id)).comp
    contMDiff_fst).prodMk contMDiff_snd)

/-- Isotopy of isotopies is transitive. -/
theorem isIsotopic_trans {f g k : Isotopy L L'} (hfg : f.IsIsotopic g) (hgk : g.IsIsotopic k) :
    f.IsIsotopic k := by
  obtain ⟨F, hF0, hF1, hF⟩ := hfg
  obtain ⟨G, hG0, hG1, hG⟩ := hgk
  refine ⟨fun u => if u ≤ 1 / 2 then F (smoothStep (2 * u)) else G (smoothStep (2 * u - 1)),
    ?_, ?_, fun i => ?_⟩
  · simp [smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num), hF0]
  · norm_num [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), hG1]
  intro p
  have hs1 : ContDiff ℝ ∞ fun u : ℝ => smoothStep (2 * u) :=
    smoothStep_contDiff.comp (contDiff_const.mul contDiff_id)
  have hs2 : ContDiff ℝ ∞ fun u : ℝ => smoothStep (2 * u - 1) :=
    smoothStep_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hu : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
  · refine ((hF i).comp (((contMDiff_iff_contDiff.2 hs1).comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually_lt continuousAt_const hp] with q hq
    simp only [Function.comp, if_pos hq.le]
  · refine ((g.contMDiff' i).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hu (show (1 : ℝ) / 3 < p.1 by linarith),
      hu.eventually_lt continuousAt_const (show p.1 < 2 / 3 by linarith)] with q hq hq'
    simp only [Function.comp]
    split_ifs
    · rw [smoothStep_of_ge (by linarith), hF1]
    · rw [smoothStep_of_le (by linarith), hG0]
  · refine ((hG i).comp (((contMDiff_iff_contDiff.2 hs2).comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hu hp] with q hq
    simp only [Function.comp, if_neg (not_le.2 hq)]

/-- The isotopy `f` run at the times `ψ`. -/
def retime (f : Isotopy L L') (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t ≤ 0, ψ t ≤ 0)
    (h1 : ∀ t ≥ 1, 1 ≤ ψ t) : Isotopy L L' where
  toFun t := f.toFun (ψ t)
  contMDiff' i := (f.contMDiff' i).comp
    (((contMDiff_iff_contDiff.2 hψ).comp contMDiff_fst).prodMk contMDiff_snd)
  start' := by
    obtain ⟨ε, hε, hf⟩ := f.start'
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (hψ.continuous.continuousAt.eventually_lt
      continuousAt_const ((h0 0 le_rfl).trans_lt hε))
    refine ⟨δ, hδ, fun t ht => hf _ ?_⟩
    by_cases h : t ≤ 0
    · exact (h0 t h).trans_lt hε
    · exact hd (by rw [Real.dist_eq, sub_zero, abs_of_pos (not_le.1 h)]; exact ht)
  finish' := by
    obtain ⟨ε, hε, hf⟩ := f.finish'
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (continuousAt_const.eventually_lt
      (hψ.continuous.continuousAt (x := 1)) (show 1 - ε < ψ 1 by linarith [h1 1 le_rfl]))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [hf (ψ 1) (by linarith [h1 1 le_rfl])]
    refine hf _ ?_
    by_cases h : 1 ≤ t
    · linarith [h1 t h]
    · exact hd (by rw [Real.dist_eq, abs_of_neg (by linarith [not_le.1 h])]; linarith)
  isReparametrization' := by
    obtain ⟨ε, hε, hf⟩ := f.finish'
    rw [hf (ψ 1) (by linarith [h1 1 le_rfl])]
    exact f.isReparametrization'

/-- An isotopy run at other times is isotopic to it. -/
theorem retime_isIsotopic (f : Isotopy L L') (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t ≤ 0, ψ t ≤ 0) (h1 : ∀ t ≥ 1, 1 ≤ ψ t) : (retime f ψ hψ h0 h1).IsIsotopic f := by
  have hw : ∀ u, 0 ≤ smoothStep u ∧ smoothStep u ≤ 1 :=
    fun u => ⟨smoothStep_nonneg u, smoothStep_le_one u⟩
  refine ⟨fun u => retime f (fun t => (1 - smoothStep u) * ψ t + smoothStep u * t)
    ((contDiff_const.mul hψ).add (contDiff_const.mul contDiff_id))
    (fun t ht => by nlinarith [hw u, h0 t ht]) (fun t ht => by nlinarith [hw u, h1 t ht]),
    ?_, ?_, fun i => ?_⟩
  · exact eq_of_toFun (funext fun t => by
      simp [retime, smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)])
  · exact eq_of_toFun (funext fun t => by
      simp [retime, smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)])
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ × ℝ => smoothStep q.1 :=
    (contMDiff_iff_contDiff.2 smoothStep_contDiff).comp contMDiff_fst
  exact (f.contMDiff' i).comp ((((contMDiff_const.sub hu).mul
    ((contMDiff_iff_contDiff.2 hψ).comp (contMDiff_fst.comp contMDiff_snd))).add
    (hu.mul (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd))

/-- Rest followed by an isotopy is isotopic to the isotopy. -/
theorem refl_trans_isIsotopic (f : Isotopy L L') : ((Isotopy.refl L).trans f).IsIsotopic f := by
  have e : (Isotopy.refl L).trans f = retime f (fun t => 2 * t - 1)
      ((contDiff_const.mul contDiff_id).sub contDiff_const) (fun t ht => by linarith)
      (fun t ht => by linarith) := by
    refine eq_of_toFun (funext fun t => Link.ext fun i s => ?_)
    by_cases ht : t ≤ 1 / 2
    · obtain ⟨ε, hε, hf⟩ := f.start'
      rw [(Isotopy.refl L).trans_apply_of_le f ht]
      show L i s = f.toFun (2 * t - 1) i s
      rw [hf _ (by linarith)]
    · exact (Isotopy.refl L).trans_apply_of_gt f (not_le.1 ht) i s rfl
  exact e ▸ retime_isIsotopic f _ _ _ _

/-- An isotopy followed by rest is isotopic to the isotopy. -/
theorem trans_refl_isIsotopic (f : Isotopy L L') : (f.trans (Isotopy.refl L')).IsIsotopic f := by
  have e : f.trans (Isotopy.refl L') = retime f (fun t => 2 * t)
      (contDiff_const.mul contDiff_id) (fun t ht => by linarith) (fun t ht => by linarith) := by
    refine eq_of_toFun (funext fun t => Link.ext fun i s => ?_)
    by_cases ht : t ≤ 1 / 2
    · rw [f.trans_apply_of_le _ ht]
      rfl
    · obtain ⟨ε, hε, hf⟩ := f.finish'
      rw [f.trans_apply_of_gt _ (not_le.1 ht) i s ((f.endParam_spec i).2.2.2 s)]
      show L' _ _ = f.toFun (2 * t) i s
      rw [hf _ (by linarith), (f.endParam_spec i).2.2.2 s]
  exact e ▸ retime_isIsotopic f _ _ _ _

/-- The isotopy at rest is, up to isotopy, the only unit of composition: a loop at `L` after
which every isotopy out of `L` is unchanged up to isotopy is isotopic to it. -/
theorem isIsotopic_refl_of_unit (e : Isotopy L L)
    (h : ∀ g : Isotopy L L, (e.trans g).IsIsotopic g) : e.IsIsotopic (Isotopy.refl L) :=
  isIsotopic_trans (isIsotopic_symm (trans_refl_isIsotopic e)) (h (Isotopy.refl L))

/-- Composition is associative up to isotopy. -/
theorem trans_assoc_isIsotopic {L₃ : Link I M n} (f : Isotopy L L') (g : Isotopy L' L'')
    (k : Isotopy L'' L₃) : ((f.trans g).trans k).IsIsotopic (f.trans (g.trans k)) := by
  obtain ⟨εf, hεf, hf⟩ := f.finish'
  obtain ⟨εg, hεg, hg0⟩ := g.start'
  obtain ⟨εg', hεg', hg1⟩ := g.finish'
  obtain ⟨εk, hεk, hk0⟩ := k.start'
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4, hδ5⟩ : ∃ δ > 0, 16 * δ ≤ εf ∧ 16 * δ ≤ εg ∧ 16 * δ ≤ εg' ∧
      16 * δ ≤ εk ∧ 16 * δ ≤ 1 := by
    set m := min (min εf εg) (min εg' (min εk 1))
    refine ⟨m / 16, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [mul_div_cancel₀ m (show (16 : ℝ) ≠ 0 by norm_num), m]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set a := fun t : ℝ => smoothStep ((t - 1 / 2) / δ + 1 / 2)
  set b := fun t : ℝ => smoothStep ((t - 3 / 4) / δ + 1 / 2)
  set ψ := fun t : ℝ => t / 2 + a t * (t / 2 - 1 / 4) + b t * (t - 3 / 4) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := by
    have h : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => smoothStep ((t - c) / δ + 1 / 2) := fun c =>
      smoothStep_contDiff.comp (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)
    simp only [ψ, a, b]
    exact ((contDiff_id.div_const _).add
      ((h _).mul ((contDiff_id.div_const _).sub contDiff_const))).add
        ((h _).mul (contDiff_id.sub contDiff_const))
  have ha0 : ∀ t, t ≤ 1 / 2 - δ → a t = 0 := fun t ht => smoothStep_of_le (by
    have : (t - 1 / 2) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith)
  have ha1 : ∀ t, 1 / 2 + δ ≤ t → a t = 1 := fun t ht => smoothStep_of_ge (by
    have : 1 ≤ (t - 1 / 2) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith)
  have hb0 : ∀ t, t ≤ 3 / 4 - δ → b t = 0 := fun t ht => smoothStep_of_le (by
    have : (t - 3 / 4) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith)
  have hb1 : ∀ t, 3 / 4 + δ ≤ t → b t = 1 := fun t ht => smoothStep_of_ge (by
    have : 1 ≤ (t - 3 / 4) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith)
  have e : f.trans (g.trans k) = retime ((f.trans g).trans k) ψ hψ
      (fun t ht => by
        simp only [hψdef, ha0 t (by linarith), hb0 t (by linarith)]; linarith)
      (fun t ht => by
        simp only [hψdef, ha1 t (by linarith), hb1 t (by linarith)]; linarith) := by
    refine eq_of_toFun (funext fun t => Link.ext fun i s => ?_)
    have hmid := (f.endParam_spec i).2.2.2 s
    have hfg : (f.trans g).toFun 1 i s =
        L'' (g.endPerm (f.endPerm i)) (g.endParam (f.endPerm i) (f.endParam i s)) := by
      rw [f.trans_apply_of_gt g (by norm_num) i s hmid, show (2 * 1 - 1 : ℝ) = 1 by norm_num,
        (g.endParam_spec _).2.2.2]
    show (f.trans (g.trans k)).toFun t i s = ((f.trans g).trans k).toFun (ψ t) i s
    rcases le_total t (1 / 2 - δ) with ht | ht
    · rw [show ψ t = t / 2 by simp only [hψdef, ha0 t ht, hb0 t (by linarith)]; ring,
        f.trans_apply_of_le _ (by linarith), (f.trans g).trans_apply_of_le k (by linarith),
        f.trans_apply_of_le g (by linarith)]
      ring_nf
    rcases le_total t (1 / 2 + δ) with ht' | ht'
    · -- both composites rest at the link where `f` arrives
      have hψt : 1 / 4 - 2 * δ ≤ ψ t ∧ ψ t ≤ 1 / 4 + 2 * δ := by
        have h1 := smoothStep_nonneg ((t - 1 / 2) / δ + 1 / 2)
        have h2 := smoothStep_le_one ((t - 1 / 2) / δ + 1 / 2)
        simp only [hψdef, hb0 t (by linarith)]
        constructor <;> nlinarith
      have hr : ((f.trans g).trans k).toFun (ψ t) i s = f.toFun 1 i s := by
        rw [(f.trans g).trans_apply_of_le k (by linarith [hψt.2])]
        by_cases h : 2 * ψ t ≤ 1 / 2
        · rw [f.trans_apply_of_le g h, hf _ (by linarith [hψt.1])]
        · rw [f.trans_apply_of_gt g (not_le.1 h) i s hmid, hg0 _ (by linarith [hψt.2]), hmid]
      rw [hr]
      by_cases h : t ≤ 1 / 2
      · rw [f.trans_apply_of_le _ h, hf _ (by linarith)]
      · rw [f.trans_apply_of_gt _ (not_le.1 h) i s hmid, g.trans_apply_of_le k (by linarith),
          hg0 _ (by linarith), hmid]
    rcases le_total t (3 / 4 - δ) with hu | hu
    · rw [show ψ t = t - 1 / 4 by simp only [hψdef, ha1 t ht', hb0 t hu]; ring,
        (f.trans g).trans_apply_of_le k (by linarith),
        f.trans_apply_of_gt g (by linarith) i s hmid,
        f.trans_apply_of_gt _ (by linarith) i s hmid, g.trans_apply_of_le k (by linarith)]
      ring_nf
    rcases le_total t (3 / 4 + δ) with hu' | hu'
    · -- both composites rest at the link where `g` arrives
      have hψt : 1 / 2 - 2 * δ ≤ ψ t ∧ ψ t ≤ 1 / 2 + 2 * δ := by
        have h1 := smoothStep_nonneg ((t - 3 / 4) / δ + 1 / 2)
        have h2 := smoothStep_le_one ((t - 3 / 4) / δ + 1 / 2)
        simp only [hψdef, ha1 t ht']
        constructor <;> nlinarith
      have hg1' := (g.endParam_spec (f.endPerm i)).2.2.2 (f.endParam i s)
      have hr : ((f.trans g).trans k).toFun (ψ t) i s =
          g.toFun 1 (f.endPerm i) (f.endParam i s) := by
        by_cases h : ψ t ≤ 1 / 2
        · rw [(f.trans g).trans_apply_of_le k h,
            f.trans_apply_of_gt g (by linarith [hψt.1]) i s hmid, hg1 _ (by linarith [hψt.1])]
        · rw [(f.trans g).trans_apply_of_gt k (not_le.1 h) i s hfg,
            hk0 _ (by linarith [hψt.2]), hg1']
      rw [hr, f.trans_apply_of_gt _ (by linarith) i s hmid]
      by_cases h : 2 * t - 1 ≤ 1 / 2
      · rw [g.trans_apply_of_le k h, hg1 _ (by linarith)]
      · rw [g.trans_apply_of_gt k (not_le.1 h) _ _ hg1', hk0 _ (by linarith), hg1']
    rw [show ψ t = 2 * t - 1 by simp only [hψdef, ha1 t ht', hb1 t hu']; ring,
      (f.trans g).trans_apply_of_gt k (by linarith) i s hfg,
      f.trans_apply_of_gt _ (by linarith) i s hmid,
      g.trans_apply_of_gt k (by linarith) _ _ ((g.endParam_spec _).2.2.2 _)]
  exact isIsotopic_symm (e ▸ retime_isIsotopic ((f.trans g).trans k) _ _ _ _)

/-- Composing with one isotopy before keeps isotopy of isotopies. -/
theorem isIsotopic_trans_congr_right (f : Isotopy L L') {g g' : Isotopy L' L''}
    (h : g.IsIsotopic g') : (f.trans g).IsIsotopic (f.trans g') := by
  obtain ⟨G, h0, h1, hG⟩ := h
  refine ⟨fun u => f.trans (G u), congrArg f.trans h0, congrArg f.trans h1, fun i => ?_⟩
  obtain ⟨ε, hε, hf⟩ := f.finish'
  intro p
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  have htwo : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ × ℝ => 2 * q.2.1 - c := fun c =>
    (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp
      (contMDiff_fst.comp contMDiff_snd)
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ × ℝ => f.endParam i q.2.2 :=
    (contMDiff_iff_contDiff.2 (f.endParam_spec i).1).comp (contMDiff_snd.comp contMDiff_snd)
  rcases lt_or_ge p.2.1 (1 / 2) with hp | hp
  · refine ((f.contMDiff' i).comp ((htwo 0).prodMk
      (contMDiff_snd.comp contMDiff_snd))).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually_lt continuousAt_const hp] with q hq
    simp only [Function.comp]
    rw [f.trans_apply_of_le _ hq.le, sub_zero]
  · refine ((hG (f.endPerm i)).comp (contMDiff_fst.prodMk
      ((htwo 1).prodMk hθ))).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt ht
      (show (1 - ε) / 2 < p.2.1 by linarith)] with q hq
    simp only [Function.comp]
    have hend := (f.endParam_spec i).2.2.2 q.2.2
    by_cases hle : q.2.1 ≤ 1 / 2
    · obtain ⟨δ, hδ, hg⟩ := (G q.1).start'
      rw [f.trans_apply_of_le _ hle, hf _ (by linarith), hg _ (by linarith), hend]
    · exact f.trans_apply_of_gt _ (not_le.1 hle) i q.2.2 hend

/-- Whatever is smooth and periodic in the parameter of a component of a link is smooth in a point
that moves smoothly on the component. -/
theorem contMDiff_comp_parameter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] (L : Link I M n) (j : Fin n) {θ : X → ℝ}
    (hθ : ContMDiff J I ∞ fun x => L j (θ x)) {G : X × ℝ → M}
    (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ G)
    (hper : ∀ x, Function.Periodic (fun t => G (x, t)) (2 * Real.pi)) :
    ContMDiff J I ∞ fun x => G (x, θ x) := by
  intro x₀
  have := L.isManifold
  have := L.t2Space
  set t₀ := θ x₀
  -- a coordinate on the manifold that is a coordinate on the component near `t₀`
  have hc : ContDiffAt ℝ ∞ (fun t => extChartAt I (L j t₀) (L j t)) t₀ :=
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := L j t₀)).comp t₀
      (L.contMDiff j t₀)).contDiffAt
  have hv : fderiv ℝ (fun t => extChartAt I (L j t₀) (L j t)) t₀ ≠ 0 := by
    have h := L.mfderiv_ne_zero j t₀
    rw [((L.contMDiff j).mdifferentiable (by simp) t₀).mfderiv, ModelWithCorners.range_eq_univ,
      fderivWithin_univ] at h
    exact h
  set c := fun t => extChartAt I (L j t₀) (L j t)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv c t₀) ≠ 0 :=
    SeparatingDual.exists_ne_zero fun h => hv (by ext; simpa using h)
  have hu : ContDiffAt ℝ ∞ (fun t => ℓ (c t)) t₀ := ℓ.contDiff.contDiffAt.comp t₀ hc
  have hu' : HasDerivAt (fun t => ℓ (c t)) (ℓ (deriv c t₀)) t₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt t₀ (hc.differentiableAt (by simp)).hasDerivAt
  have hf' := hu'.hasFDerivAt_equiv hℓ
  set σ := hu.localInverse hf' (by simp)
  have hσ : ContDiffAt ℝ ∞ σ (ℓ (c t₀)) := hu.to_localInverse hf' (by simp)
  obtain ⟨p, q, ⟨hpt, htq⟩, hinv⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hu.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  -- points of the component near `L j t₀` have, up to whole turns, parameters near `t₀`
  set K := Set.Icc (t₀ - Real.pi) (t₀ + Real.pi) \ Set.Ioo p q
  have hK : IsCompact (L j '' K) :=
    (isCompact_Icc.diff isOpen_Ioo).image (L.contMDiff j).continuous
  have hnot : L j t₀ ∉ L j '' K := by
    rintro ⟨t, ⟨ht, hnb⟩, e⟩
    obtain ⟨-, k, hk⟩ := L.injective e
    have hlt : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact hnb (by simp [show t = t₀ by simpa [sub_eq_zero] using hk, hpt, htq])
  have heq : (fun x => G (x, θ x)) =ᶠ[𝓝 x₀] fun x => G (x, σ (ℓ (extChartAt I (L j t₀)
      (L j (θ x))))) := by
    filter_upwards [hθ.continuous.continuousAt.eventually
      (hK.isClosed.isOpen_compl.mem_nhds hnot)] with x hx
    have hpi := Real.two_pi_pos
    set k : ℤ := -round ((θ x - t₀) / (2 * Real.pi))
    have hk : |θ x + k * (2 * Real.pi) - t₀| ≤ Real.pi := by
      have h := abs_sub_round ((θ x - t₀) / (2 * Real.pi))
      have he : θ x + k * (2 * Real.pi) - t₀ = ((θ x - t₀) / (2 * Real.pi) -
          (round ((θ x - t₀) / (2 * Real.pi)) : ℤ)) * (2 * Real.pi) := by
        simp only [k, Int.cast_neg]
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos hpi]
      nlinarith
    have hγk : L j (θ x + k * (2 * Real.pi)) = L j (θ x) := (L.periodic j).int_mul k (θ x)
    have hb : θ x + k * (2 * Real.pi) ∈ Set.Ioo p q := by
      by_contra hn
      exact hx ⟨_, ⟨⟨by linarith [(abs_le.1 hk).1], by linarith [(abs_le.1 hk).2]⟩, hn⟩, hγk⟩
    have h : σ (ℓ (c (θ x + k * (2 * Real.pi)))) = θ x + k * (2 * Real.pi) := hinv hb
    simp only [c, hγk] at h
    rw [h]
    exact ((hper x).int_mul k (θ x)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hin : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun x => σ (ℓ (extChartAt I (L j t₀) (L j (θ x))))) x₀ :=
    hσ.contMDiffAt.comp x₀ (ℓ.contDiff.contMDiff.contMDiffAt.comp x₀
      ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := L j t₀)).comp x₀ (hθ x₀)))
  exact (hG _).comp x₀ (contMDiffAt_id.prodMk hin)

/-- Composition is well defined on isotopy classes of isotopies, in every manifold. -/
theorem isIsotopic_trans_congr {f f' : Isotopy L L'} {g g' : Isotopy L' L''}
    (h : f.IsIsotopic f') (h' : g.IsIsotopic g') : (f.trans g).IsIsotopic (f'.trans g') := by
  refine isIsotopic_trans ?_ (isIsotopic_trans_congr_right f' h')
  obtain ⟨F, h0, h1, hF⟩ := h
  refine ⟨fun u => (F u).trans g, congrArg (·.trans g) h0, congrArg (·.trans g) h1, fun i => ?_⟩
  have hperm : ∀ u, (F u).endPerm i = (F 0).endPerm i := fun u => by
    refine congrFun (congrArg DFunLike.coe (endPerm_eq_of_isIsotopic
      ⟨fun v => F (u * (1 - v)), by simp, by simp, fun j => ?_⟩)) i
    exact (hF j).comp (((contMDiff_iff_contDiff.2
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).comp contMDiff_fst).prodMk
      contMDiff_snd)
  set j := (F 0).endPerm i
  have hend : ∀ u s, (F u).toFun 1 i s = L' j ((F u).endParam i s) := fun u s => by
    rw [((F u).endParam_spec i).2.2.2 s, hperm u]
  have htwo : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ × ℝ => 2 * q.2.1 - c := fun c =>
    (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp
      (contMDiff_fst.comp contMDiff_snd)
  obtain ⟨ε, hε, hg⟩ := g.start'
  intro p
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (continuous_fst.comp continuous_snd).continuousAt
  rcases lt_or_ge (1 / 2) p.2.1 with hp | hp
  · -- after half of the time: the second isotopy at a smoothly moving parameter
    have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I ∞
        fun q : ℝ × ℝ × ℝ => L' j ((F q.1).endParam i q.2.2) := by
      simp only [← hend]
      exact (hF i).comp (contMDiff_fst.prodMk
        (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_snd)))
    refine (contMDiff_comp_parameter L' j hθ
      (G := fun y : (ℝ × ℝ × ℝ) × ℝ => g.toFun (2 * y.1.2.1 - 1) j y.2)
      ((g.contMDiff' j).comp (((htwo 1).comp contMDiff_fst).prodMk contMDiff_snd))
      fun y => (g.toFun (2 * y.2.1 - 1)).periodic j).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt ht hp] with q hq
    exact (F q.1).trans_apply_of_gt g hq i q.2.2 (hend q.1 q.2.2)
  · -- until a moment after half of the time: the isotopies of the family at double speed
    refine ((hF i).comp (contMDiff_fst.prodMk ((htwo 0).prodMk
      (contMDiff_snd.comp contMDiff_snd)))).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually_lt continuousAt_const
      (show p.2.1 < (1 + ε) / 2 by linarith)] with q hq
    simp only [Function.comp, sub_zero]
    by_cases hle : q.2.1 ≤ 1 / 2
    · rw [(F q.1).trans_apply_of_le g hle]
    · obtain ⟨δ, hδ, hf⟩ := (F q.1).finish'
      rw [(F q.1).trans_apply_of_gt g (not_le.1 hle) i q.2.2 (hend q.1 q.2.2),
        hg _ (by linarith), hf _ (by linarith [not_le.1 hle]), hend]

/-- In space, composing with one isotopy afterwards keeps isotopy of isotopies. -/
theorem isIsotopic_trans_congr_left
    {K K' K'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f f' : Isotopy K K'}
    (h : f.IsIsotopic f') (g : Isotopy K' K'') : (f.trans g).IsIsotopic (f'.trans g) :=
  isIsotopic_trans_congr h (isIsotopic_self g)

/-- An isotopy can be run backwards: each point goes back the way on which it has come. -/
theorem exists_reverse (f : Isotopy L L') : ∃ g : Isotopy L' L, ∀ t i s j u,
    f.toFun 1 i s = L' j u → g.toFun t j u = f.toFun (1 - t) i s := by
  obtain ⟨σ, θ, hθ⟩ := f.isReparametrization'.symm
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  refine ⟨⟨fun t => ((f.toFun (1 - t)).reindex σ).reparam θ (fun i => (hθ i).1)
    (fun i => (hθ i).2.1) fun i => (hθ i).2.2.1, fun i => ?_, ⟨ε', hε', fun t ht => ?_⟩,
    ⟨ε, hε, fun t ht => ?_⟩, σ, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩,
    fun t i s j u h => ?_⟩
  · exact (f.contMDiff' (σ i)).comp (((contMDiff_iff_contDiff.2
      (contDiff_const.sub contDiff_id)).comp contMDiff_fst).prodMk
      ((contMDiff_iff_contDiff.2 (hθ i).1).comp contMDiff_snd))
  · ext i s
    show f.toFun (1 - t) (σ i) (θ i s) = _
    rw [h1 _ (by linarith), (hθ i).2.2.2 s]
  · ext i s
    show f.toFun (1 - t) (σ i) (θ i s) = f.toFun (1 - 1) (σ i) (θ i s)
    rw [h0 _ (by linarith), h0 _ (by linarith)]
  · show f.toFun (1 - 1) (σ i) (θ i t) = _
    rw [h0 _ (by linarith)]
  · rw [(hθ j).2.2.2 u] at h
    obtain ⟨rfl, k, hk⟩ := (f.toFun 1).injective h
    show f.toFun (1 - t) (σ j) (θ j u) = _
    rw [show s = θ j u + k * (2 * Real.pi) by linarith]
    exact (((f.toFun (1 - t)).periodic _).int_mul k _).symm

/-- An isotopy followed by its own way back is isotopic to rest. -/
theorem trans_isIsotopic_refl_of_reverse (f : Isotopy L L') (g : Isotopy L' L)
    (hg : ∀ t i s j u, f.toFun 1 i s = L' j u → g.toFun t j u = f.toFun (1 - t) i s) :
    (f.trans g).IsIsotopic (Isotopy.refl L) := by
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, 4 * δ ≤ ε' ∧ 4 * δ ≤ 1 :=
    ⟨min ε' 1 / 4, by positivity, by linarith [min_le_left ε' 1], by linarith [min_le_right ε' 1]⟩
  -- the time goes up to one and, while `f` rests, smoothly turns back to zero
  set a := fun t : ℝ => smoothStep ((t - 1 / 2) / δ + 1 / 2)
  set τ := fun t : ℝ => 2 * t + a t * (2 - 4 * t) with hτdef
  have hτ : ContDiff ℝ ∞ τ := by
    simp only [τ, a]
    exact (contDiff_const.mul contDiff_id).add ((smoothStep_contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hτ0 : ∀ t, t ≤ 1 / 2 - δ → τ t = 2 * t := fun t ht => by
    have : (t - 1 / 2) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    simp only [τ, a, smoothStep_of_le (show (t - 1 / 2) / δ + 1 / 2 ≤ 1 / 3 by linarith)]
    ring
  have hτ1 : ∀ t, 1 / 2 + δ ≤ t → τ t = 2 - 2 * t := fun t ht => by
    have : 1 ≤ (t - 1 / 2) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [τ, a, smoothStep_of_ge (show 2 / 3 ≤ (t - 1 / 2) / δ + 1 / 2 by linarith)]
    ring
  have hw : ∀ u, 0 ≤ 1 - smoothStep u ∧ 1 - smoothStep u ≤ 1 := fun u =>
    ⟨by linarith [smoothStep_le_one u], by linarith [smoothStep_nonneg u]⟩
  have hsmall : ∀ u r : ℝ, r < ε → (1 - smoothStep u) * r < ε := fun u r hr => by
    rcases le_or_gt r 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (hw u).1 h).trans_lt hε
    · exact (mul_le_of_le_one_left h.le (hw u).2).trans_lt hr
  have hlast : ∀ u, f.toFun ((1 - smoothStep u) * τ 1) = L := fun u =>
    h0 _ (hsmall u _ (by rw [hτ1 1 (by linarith)]; linarith))
  refine ⟨fun u => ⟨fun t => f.toFun ((1 - smoothStep u) * τ t), fun i => ?_,
    ⟨min (ε / 2) (1 / 4), by positivity, fun t ht => h0 _ (hsmall u _ ?_)⟩,
    ⟨min (ε / 2) (1 / 4), by positivity, fun t ht => ?_⟩, ?_⟩, eq_of_toFun ?_, eq_of_toFun ?_,
    fun i => ?_⟩
  · exact (f.contMDiff' i).comp (((contMDiff_iff_contDiff.2
      (contDiff_const.mul hτ)).comp contMDiff_fst).prodMk contMDiff_snd)
  · rw [hτ0 t (by linarith [min_le_right (ε / 2) (1 / 4)])]
    linarith [min_le_left (ε / 2) (1 / 4)]
  · rw [hlast u]
    refine h0 _ (hsmall u _ ?_)
    rw [hτ1 t (by linarith [min_le_right (ε / 2) (1 / 4)])]
    linarith [min_le_left (ε / 2) (1 / 4)]
  · rw [hlast u]
    exact (Isotopy.refl L).isReparametrization'
  · funext t
    simp only [smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num), sub_zero, one_mul]
    have hrest : ∀ r, 1 - ε' < r → f.toFun r = f.toFun 1 := fun r hr => h1 r hr
    have hgt : 1 / 2 < t → (f.trans g).toFun t = f.toFun (2 - 2 * t) := fun ht => by
      ext i s
      have h := (f.endParam_spec i).2.2.2 s
      rw [f.trans_apply_of_gt g ht i s h, hg _ i s _ _ h]
      ring_nf
    rcases le_total t (1 / 2 - δ) with ht | ht
    · rw [hτ0 t ht, f.trans_apply_of_le g (by linarith)]
    rcases le_total (1 / 2 + δ) t with ht' | ht'
    · rw [hτ1 t ht', hgt (by linarith)]
    · have hτt : 1 - 2 * δ ≤ τ t := by
        have h2 := smoothStep_nonneg ((t - 1 / 2) / δ + 1 / 2)
        have h3 := smoothStep_le_one ((t - 1 / 2) / δ + 1 / 2)
        simp only [hτdef]
        nlinarith
      rw [hrest (τ t) (by linarith)]
      rcases le_or_gt t (1 / 2) with h | h
      · rw [f.trans_apply_of_le g h, hrest (2 * t) (by linarith)]
      · rw [hgt h, hrest (2 - 2 * t) (by linarith)]
  · funext t
    show f.toFun ((1 - smoothStep 1) * τ t) = L
    rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), sub_self, zero_mul, h0 0 hε]
  · have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × ℝ × ℝ => (1 - smoothStep q.1) * τ q.2.1 :=
      ((contMDiff_iff_contDiff.2 (contDiff_const.sub smoothStep_contDiff)).comp contMDiff_fst).mul
        ((contMDiff_iff_contDiff.2 hτ).comp (contMDiff_fst.comp contMDiff_snd))
    exact (f.contMDiff' i).comp (hu.prodMk (contMDiff_snd.comp contMDiff_snd))

/-- Every isotopy has an inverse up to isotopy: links and isotopy classes of isotopies form a
groupoid. -/
theorem exists_inverse (f : Isotopy L L') : ∃ g : Isotopy L' L,
    (f.trans g).IsIsotopic (Isotopy.refl L) ∧ (g.trans f).IsIsotopic (Isotopy.refl L') := by
  obtain ⟨g, hg⟩ := exists_reverse f
  obtain ⟨k, hk⟩ := exists_reverse g
  have hfg := trans_isIsotopic_refl_of_reverse f g hg
  have hgk := trans_isIsotopic_refl_of_reverse g k hk
  have hfk : f.IsIsotopic k :=
    isIsotopic_trans (isIsotopic_symm (trans_refl_isIsotopic f)) <|
    isIsotopic_trans (isIsotopic_trans_congr_right f (isIsotopic_symm hgk)) <|
    isIsotopic_trans (isIsotopic_symm (trans_assoc_isIsotopic f g k)) <|
    isIsotopic_trans (isIsotopic_trans_congr hfg (isIsotopic_self k)) (refl_trans_isIsotopic k)
  exact ⟨g, hfg, isIsotopic_trans (isIsotopic_trans_congr_right g hfk) hgk⟩

/-- At rest every point comes back to its own parameter, up to whole turns. -/
theorem endParam_refl (L : Link I M n) (i : Fin n) (s : ℝ) :
    ∃ k : ℤ, (Isotopy.refl L).endParam i s = s + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ :=
    ((endPerm_endParam_unique (Isotopy.refl L) 1 (fun _ t => t) fun _ _ => rfl).2 i s)
  exact ⟨-k, by push_cast; linarith⟩

/-- The loop at rest is the only loop that no change of the clock alters: a loop that leaves the
link, if only to come back, is seen at another moment after such a change. -/
theorem eq_refl_iff_forall_retime_eq (f : Isotopy L L) :
    f = Isotopy.refl L ↔ ∀ ψ hψ h0 h1, retime f ψ hψ h0 h1 = f := by
  refine ⟨?_, fun h => eq_of_toFun (funext fun t => ?_)⟩
  · rintro rfl ψ hψ h0 h1
    exact eq_of_toFun (funext fun t => rfl)
  obtain ⟨ε, hε, hf⟩ := f.start'
  have hrest : ∀ t < (1 : ℝ), f.toFun t = L := fun t ht => by
    rcases le_or_gt t 0 with h0 | h0
    · exact hf _ (h0.trans_lt hε)
    have hd : 0 < 1 - t := by linarith
    have e := h (fun u => smoothStep ((u - t) / (1 - t)))
      (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
      (fun u hu => le_of_eq (smoothStep_of_le (le_trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) (by norm_num))))
      (fun u hu => le_of_eq (smoothStep_of_ge (le_trans (by norm_num : (2 : ℝ) / 3 ≤ 1)
        ((le_div_iff₀ hd).2 (by linarith)))).symm)
    have e' := congrArg (fun k : Isotopy L L => k.toFun t) e
    simp only [retime, sub_self, zero_div,
      smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)] at e'
    rw [← e', hf 0 hε]
  obtain ⟨δ, hδ, hg⟩ := f.finish'
  rcases lt_or_ge t 1 with ht | ht
  · exact hrest t ht
  · rw [hg t (by linarith), ← hg (1 - δ / 2) (by linarith), hrest _ (by linarith)]
    rfl

/-- The circle of radius one in the horizontal plane with centre at distance three from the
origin, in the direction `a`. -/
def circleAt (a s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * Real.cos a + Real.cos s, 3 * Real.sin a + Real.sin s, 0]

theorem contDiff_circleAt : ContDiff ℝ ∞ fun p : ℝ × ℝ => circleAt p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [circleAt] <;> fun_prop

/-- Circles at opposite points are disjoint. -/
theorem circleAt_ne_opposite (a s t : ℝ) : circleAt a s ≠ circleAt (a + Real.pi) t := by
  intro h
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [circleAt, Real.cos_add_pi, Real.sin_add_pi] at hx hy
  have h36 : (Real.cos t - Real.cos s) ^ 2 + (Real.sin t - Real.sin s) ^ 2 = 36 := by
    rw [show Real.cos t - Real.cos s = 6 * Real.cos a by linarith,
      show Real.sin t - Real.sin s = 6 * Real.sin a by linarith]
    linear_combination 36 * Real.sin_sq_add_cos_sq a
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t,
    sq_nonneg (Real.cos s + Real.cos t), sq_nonneg (Real.sin s + Real.sin t)]

/-- A point of a circle determines its parameter up to whole turns. -/
theorem exists_of_circleAt_eq {a s t : ℝ} (h : circleAt a s = circleAt a t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [circleAt] at hx hy
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := s) (ψ := t) hx hy)
  exact ⟨k, by linarith⟩

/-- The two circles are disjoint embedded circles. -/
theorem eq_of_circleAt_eq (a : ℝ) (i j : Fin 2) (s t : ℝ)
    (h : circleAt (a + (i : ℕ) * Real.pi) s = circleAt (a + (j : ℕ) * Real.pi) t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, exists_of_circleAt_eq h⟩
  · exfalso
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    · exact circleAt_ne_opposite a s t (by simpa using h)
    · exact circleAt_ne_opposite a t s (by simpa using h.symm)

/-- A circle is smooth. -/
theorem contDiff_circleAt_right (a : ℝ) : ContDiff ℝ ∞ (circleAt a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [circleAt] <;> fun_prop

/-- A moving circle is smooth. -/
theorem contDiff_circleAt_moving {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => circleAt (g p.1) p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [circleAt] <;> fun_prop

/-- The velocity of a circle vanishes nowhere. -/
theorem deriv_circleAt_ne_zero (a s : ℝ) : deriv (circleAt a) s ≠ 0 := by
  intro h
  have hd : HasDerivAt (circleAt a) 0 s := by
    simpa [h] using ((contDiff_circleAt_right a).differentiable (by simp) s).hasDerivAt
  have c0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
  have c1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
  have h0 : -Real.sin s = 0 := by
    have e : HasDerivAt (fun x => 3 * Real.cos a + Real.cos x) (0 : ℝ) s := by
      simpa [circleAt, Function.comp_def] using c0
    exact ((Real.hasDerivAt_cos s).const_add (3 * Real.cos a)).unique e
  have h1 : Real.cos s = 0 := by
    have e : HasDerivAt (fun x => 3 * Real.sin a + Real.sin x) (0 : ℝ) s := by
      simpa [circleAt, Function.comp_def] using c1
    exact ((Real.hasDerivAt_sin s).const_add (3 * Real.sin a)).unique e
  replace h0 : Real.sin s = 0 := by linarith
  have := Real.sin_sq_add_cos_sq s
  rw [h0, h1] at this
  norm_num at this

/-- A circle closes up after a whole turn. -/
theorem circleAt_periodic (a : ℝ) : Function.Periodic (circleAt a) (2 * Real.pi) := fun s => by
  simp [circleAt]

/-- Two unit circles at opposite points of the circle of radius three. -/
def twoCircles (a : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i s => circleAt (a + (i : ℕ) * Real.pi) s)
    (fun i => contDiff_circleAt_right (a + (i : ℕ) * Real.pi))
    (fun _ => circleAt_periodic _) (fun _ => deriv_circleAt_ne_zero _) (eq_of_circleAt_eq a)

/-- The isotopy that exchanges two circles by half a turn of the plane. -/
def exchange : Isotopy (twoCircles 0) (twoCircles 0) where
  toFun t := twoCircles (Real.pi * smoothStep t)
  contMDiff' i := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        circleAt (Real.pi * smoothStep p.1 + (i : ℕ) * Real.pi) p.2 :=
      contDiff_circleAt_moving (g := fun t => Real.pi * smoothStep t + (i : ℕ) * Real.pi)
        ((contDiff_const.mul smoothStep_contDiff).add contDiff_const)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  start' := ⟨1 / 3, by norm_num, fun t ht => by simp [smoothStep_of_le ht.le]⟩
  finish' := ⟨1 / 3, by norm_num, fun t ht => by
    simp [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ t by linarith),
      smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]⟩
  isReparametrization' := ⟨Equiv.swap 0 1, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp,
    fun _ => rfl, fun t => by
      rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), mul_one]
      fin_cases i
      · simp [twoCircles, circleAt, Link.ofContDiff]
      · simp [twoCircles, circleAt, Link.ofContDiff, ← two_mul]⟩⟩

/-- Two isotopies from a link to itself need not be isotopic: exchanging two circles is not
isotopic to keeping them at rest. -/
theorem not_isIsotopic_exchange_refl :
    ¬ exchange.IsIsotopic (Isotopy.refl (twoCircles 0)) := by
  intro h
  have h' := Equiv.congr_fun (endPerm_eq_of_isIsotopic h) 0
  have e1 : exchange.endPerm 0 = 1 := by
    have h1 : exchange.toFun 1 0 0 = twoCircles 0 1 0 := by
      simp [exchange, twoCircles, circleAt, Link.ofContDiff,
        smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    rw [(exchange.endParam_spec 0).2.2.2 0] at h1
    exact ((twoCircles 0).injective h1).1
  have e2 : (Isotopy.refl (twoCircles 0)).endPerm 0 = 0 :=
    ((twoCircles 0).injective (((Isotopy.refl (twoCircles 0)).endParam_spec 0).2.2.2 0).symm).1
  rw [e1, e2] at h'
  exact absurd h' (by decide)

/-- Exchanging the circles twice brings each back to its own place. -/
theorem exchange_trans_exchange_apply (i : Fin 2) (s : ℝ) :
    (exchange.trans exchange).toFun 1 i s = twoCircles 0 i s := by
  have h : ∀ i s, exchange.toFun 1 i s = twoCircles 0 (Equiv.swap 0 1 i) s := fun i s => by
    fin_cases i
    · simp [exchange, twoCircles, circleAt, Link.ofContDiff,
        smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    · simp [exchange, twoCircles, circleAt, Link.ofContDiff,
        smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), ← two_mul]
  rw [exchange.trans_apply_of_gt exchange (by norm_num) i s (h i s),
    show (2 * 1 - 1 : ℝ) = 1 by norm_num, h, Equiv.swap_apply_self]

/-- Half way through the composite of an exchange with rest the first circle has moved to the
second place. -/
theorem exchange_trans_refl_apply_half (s : ℝ) :
    (exchange.trans (Isotopy.refl _)).toFun (1 / 2) 0 s = twoCircles 0 1 s := by
  rw [exchange.trans_apply_of_le _ le_rfl]
  simp [exchange, twoCircles, circleAt, Link.ofContDiff,
    smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]

end

end Knot.Link.Isotopy.Sanity
