/-
Diagrams joined by moving first the places, then the depths and then the heights.
-/
import Canon.RibbonGraph.Family
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Diagrams joined in three stages

Two diagrams on one graph, framed towards the viewer, are joined by moving in straight lines
first the places, then the depths and at last the heights.  No two points meet on the way if at
each stage the points differ in a coordinate which stands still or keep their order in the one
which moves; so the two diagrams have one value.

## Main definitions

* `DefectTQFT.FRS.SameOrder`: two pairs of numbers in the same strict order.
* `DefectTQFT.FRS.StageApart`: two pairs of points which stay apart in the three stages.
* `DefectTQFT.FRS.StageSteep`: two velocities which the stages keep off the depth.
* `DefectTQFT.FRS.IsUprightBox`: upright rectangles in the plane of the centres.

## Main results

* `DefectTQFT.FRS.presentedVal_eq_of_stagewise`: equal values.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- `a` is to `b` as `a'` is to `b'`, strictly. -/
def SameOrder (a b a' b' : ℝ) : Prop :=
  a < b ∧ a' < b' ∨ b < a ∧ b' < a'

/-- An interpolation keeps a strict order. -/
theorem interp_lt_interp {a b a' b' u : ℝ} (h : a < b) (h' : a' < b') (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * a' < (1 - u) * b + u * b' := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa using h
  · nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hu.2),
      mul_lt_mul_of_pos_left h' hu0]

/-- Interpolations of pairs on the same side differ. -/
theorem SameOrder.interp_ne {a b a' b' u : ℝ} (h : SameOrder a b a' b') (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * a' ≠ (1 - u) * b + u * b' := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  exacts [(interp_lt_interp h h' hu).ne, (interp_lt_interp h h' hu).ne']

/-- The points `p`, `q` and their targets `p'`, `q'`, in depth, place and height, stay apart while
first the place, then the depth and then the height moves. -/
def StageApart (p p' q q' : ℝ × ℝ × ℝ) : Prop :=
  (SameOrder p.2.1 q.2.1 p'.2.1 q'.2.1 ∨ p.1 ≠ q.1 ∨ p.2.2 ≠ q.2.2) ∧
    (p'.2.1 ≠ q'.2.1 ∨ SameOrder p.1 q.1 p'.1 q'.1 ∨ p.2.2 ≠ q.2.2) ∧
      (p'.2.1 ≠ q'.2.1 ∨ p'.1 ≠ q'.1 ∨ SameOrder p.2.2 q.2.2 p'.2.2 q'.2.2)

/-- Exchanging the two points. -/
protected theorem SameOrder.symm {a b a' b' : ℝ} (h : SameOrder a b a' b') :
    SameOrder b a b' a' :=
  Or.symm h

/-- Exchanging the two points. -/
protected theorem StageApart.symm {p p' q q' : ℝ × ℝ × ℝ} (h : StageApart p p' q q') :
    StageApart q q' p p' :=
  ⟨h.1.imp SameOrder.symm (Or.imp Ne.symm Ne.symm),
    h.2.1.imp Ne.symm (Or.imp SameOrder.symm Ne.symm),
    h.2.2.imp Ne.symm (Or.imp Ne.symm SameOrder.symm)⟩

/-- The velocity `v` and its target `v'` do not become depthwise in the stages. -/
def StageSteep (v v' : ℝ × ℝ × ℝ) : Prop :=
  (v.2.2 ≠ 0 ∨ 0 < v.2.1 * v'.2.1) ∧ (v'.2.1 ≠ 0 ∨ 0 < v.2.2 * v'.2.2)

/-- Weights of depth, place and height which occur in the stages. -/
def IsStage (w : ℝ × ℝ × ℝ) : Prop :=
  (w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.2 ∈ Icc (0 : ℝ) 1) ∧
    ((w.1 = 0 ∧ w.2.2 = 0) ∨ (w.2.1 = 1 ∧ w.2.2 = 0) ∨ (w.2.1 = 1 ∧ w.1 = 1))

/-- The point between `p` and `q` with the weights `w` in the three coordinates. -/
def stagePoint (w p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - w.1) * p.1 + w.1 * q.1, (1 - w.2.1) * p.2.1 + w.2.1 * q.2.1,
    (1 - w.2.2) * p.2.2 + w.2.2 * q.2.2)

theorem stagePoint_self (w p : ℝ × ℝ × ℝ) : stagePoint w p p = p :=
  Prod.ext (by simp only [stagePoint]; ring)
    (Prod.ext (by simp only [stagePoint]; ring) (by simp only [stagePoint]; ring))

theorem StageApart.ne {p p' q q' w : ℝ × ℝ × ℝ} (h : StageApart p p' q q') (hw : IsStage w) :
    stagePoint w p p' ≠ stagePoint w q q' := by
  intro e
  simp only [stagePoint, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨⟨hη, hx, hz⟩, hw⟩ := hw
  rcases hw with ⟨a, c⟩ | ⟨b, c⟩ | ⟨b, a⟩
  · rcases h.1 with h | h | h
    · exact h.interp_ne hx e2
    · exact h (by simpa [a] using e1)
    · exact h (by simpa [c] using e3)
  · rcases h.2.1 with h | h | h
    · exact h (by simpa [b] using e2)
    · exact h.interp_ne hη e1
    · exact h (by simpa [c] using e3)
  · rcases h.2.2 with h | h | h
    · exact h (by simpa [b] using e2)
    · exact h (by simpa [a] using e1)
    · exact h.interp_ne hz e3

theorem interp_ne_zero_of_mul_pos {a a' u : ℝ} (h : 0 < a * a') (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * a' ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p, p'⟩ | ⟨p, p'⟩
  · simpa using (interp_lt_interp p p' hu).ne'
  · simpa using (interp_lt_interp p p' hu).ne

theorem StageSteep.snd_ne {v v' w : ℝ × ℝ × ℝ} (h : StageSteep v v') (hw : IsStage w) :
    (stagePoint w v v').2.1 ≠ 0 ∨ (stagePoint w v v').2.2 ≠ 0 := by
  obtain ⟨⟨-, hx, hz⟩, hw⟩ := hw
  simp only [stagePoint]
  rcases hw with ⟨-, c⟩ | ⟨b, c⟩ | ⟨b, -⟩
  · rcases h.1 with h | h
    · exact Or.inr (by simpa [c] using h)
    · exact Or.inl (interp_ne_zero_of_mul_pos h hx)
  · rcases h.1 with h | h
    · exact Or.inr (by simpa [c] using h)
    · exact Or.inl (by simpa [b] using (right_ne_zero_of_mul h.ne'))
  · rcases h.2 with h | h
    · exact Or.inl (by simpa [b] using h)
    · exact Or.inr (interp_ne_zero_of_mul_pos h hz)

theorem deriv_stagePoint {f g : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : ℝ × ℝ × ℝ) (s : ℝ) :
    deriv (fun t => stagePoint w (f t) (g t)) s = stagePoint w (deriv f s) (deriv g s) := by
  have df := (hf.differentiable (by simp) s).hasDerivAt
  have dg := (hg.differentiable (by simp) s).hasDerivAt
  have h1 := fun (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (u : ℝ) =>
    ((L.hasFDerivAt.comp_hasDerivAt s df).const_mul (1 - u)).add
      ((L.hasFDerivAt.comp_hasDerivAt s dg).const_mul u)
  exact ((h1 (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) w.1).prodMk
    ((h1 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) w.2.1).prodMk
      (h1 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) w.2.2))).deriv

/-- The square `κ` is an upright rectangle in the plane of the centres, the place `Q` over the
first coordinate times the height `Z` over the second. -/
structure IsUprightBox (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (Q Z : ℝ → ℝ) : Prop where
  eq : ∀ q, κ q = (1 / 2, Q q.1, Z q.2)
  smooth : ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Z
  rising : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv Q x
  climbing : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv Z t

namespace IsUprightBox

variable {κ κ' : ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z Q' Z' : ℝ → ℝ}

theorem fderiv_apply (h : IsUprightBox κ Q Z) (q v : ℝ × ℝ) :
    fderiv ℝ κ q v = (0, v.1 * deriv Q q.1, v.2 * deriv Z q.2) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x, HasFDerivAt f
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv f x)) x := fun hf x =>
    ((hf.differentiable (by simp) x).hasDerivAt).hasFDerivAt
  have e : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), Q q.1, Z q.2)) _ q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk
      (((hd h.smooth.1 q.1).comp q hasFDerivAt_fst).prodMk
        ((hd h.smooth.2 q.2).comp q hasFDerivAt_snd))
  rw [show κ = fun q : ℝ × ℝ => ((1 / 2 : ℝ), Q q.1, Z q.2) from funext h.eq, e.fderiv]
  simp

theorem strictMonoOn (h : IsUprightBox κ Q Z) :
    StrictMonoOn Q (Icc 0 1) ∧ StrictMonoOn Z (Icc 0 1) :=
  ⟨strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) h.smooth.1.continuous.continuousOn
      fun x hx => h.rising x (interior_subset hx),
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) h.smooth.2.continuous.continuousOn
      fun x hx => h.climbing x (interior_subset hx)⟩

/-- The rectangle between two rectangles. -/
theorem stage (h : IsUprightBox κ Q Z) (h' : IsUprightBox κ' Q' Z') {w : ℝ × ℝ × ℝ}
    (hx : w.2.1 ∈ Icc (0 : ℝ) 1) (hz : w.2.2 ∈ Icc (0 : ℝ) 1) :
    IsUprightBox (fun q => stagePoint w (κ q) (κ' q))
      (fun x => (1 - w.2.1) * Q x + w.2.1 * Q' x) (fun t => (1 - w.2.2) * Z t + w.2.2 * Z' t) := by
  have hd : ∀ {f g : ℝ → ℝ} {u : ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x,
      deriv (fun x => (1 - u) * f x + u * g x) x = (1 - u) * deriv f x + u * deriv g x :=
    fun hf hg x => (((hf.differentiable (by simp) x).hasDerivAt.const_mul _).add
      ((hg.differentiable (by simp) x).hasDerivAt.const_mul _)).deriv
  refine ⟨fun q => ?_, ⟨(contDiff_const.mul h.smooth.1).add (contDiff_const.mul h'.smooth.1),
    (contDiff_const.mul h.smooth.2).add (contDiff_const.mul h'.smooth.2)⟩, fun x hxx => ?_,
    fun t ht => ?_⟩
  · rw [h.eq, h'.eq]
    exact Prod.ext (by simp only [stagePoint]; ring) rfl
  · rw [hd h.smooth.1 h'.smooth.1]
    simpa using interp_lt_interp (h.rising x hxx) (h'.rising x hxx) hx
  · rw [hd h.smooth.2 h'.smooth.2]
    simpa using interp_lt_interp (h.climbing t ht) (h'.climbing t ht) hz

end IsUprightBox

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {A B : Boundary C}

include hθ in
/-- **Diagrams joined in three stages have equal values.**

The second diagram has the graph and colouring of the first, the ribbons `γ` and the squares
`κ`. -/
theorem presentedVal_eq_of_stagewise (hA : A.IsCentred) (hB : B.IsCentred) (D D' : Diagram A B)
    (hann : ∀ r, D.graph.annular r = false) (γ : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ)
    (κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (hD' : D'.shape = ⟨D.graph, D.colouring, γ, fun _ _ => (1, 0, 0), κ⟩)
    (hframe : ∀ r s, D.framing r s = (1, 0, 0))
    (hfree : ∀ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b →
      γ b.1 (level b.2) = D.strand b.1 (level b.2))
    (hpair : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (r, s) ≠ (r', s') →
      StageApart (D.strand r s) (γ r s) (D.strand r' s') (γ r' s'))
    (hsteep : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, StageSteep (deriv (D.strand r) s) (deriv (γ r) s))
    (Q Z Q' Z' : Fin D.graph.coupons → ℝ → ℝ)
    (hsq : ∀ c, IsUprightBox (D.plaque c) (Q c) (Z c) ∧ IsUprightBox (κ c) (Q' c) (Z' c))
    (hsep : ∀ c c', c ≠ c' → ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      StageApart (D.plaque c q) (κ c q) (D.plaque c' q') (κ c' q'))
    (havoid : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      (∃ e top, (r, e) ∈ D.graph.legs c top ∧ s = level e ∧ q.2 = level top) ∨
        StageApart (D.strand r s) (γ r s) (D.plaque c q) (κ c q)) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  set D₁ := D'.ofShape _ hD'
  have hγ : ∀ r, ContDiff ℝ ∞ (γ r) := D₁.strand_contDiff
  have hmem : ∀ w, IsStage w → ∃ S : Diagram A B,
      S.shape = ⟨D.graph, D.colouring, fun r s => stagePoint w (D.strand r s) (γ r s),
        fun _ _ => (1, 0, 0), fun k q => stagePoint w (D.plaque k q) (κ k q)⟩ := by
    intro w hw
    obtain ⟨⟨wη, wx, wz⟩, -⟩ := id hw
    have hK := fun k => (hsq k).1.stage (hsq k).2 wx wz
    refine ⟨{
      graph := D.graph
      colouring := D.colouring
      strand := fun r s => stagePoint w (D.strand r s) (γ r s)
      framing := fun _ _ => (1, 0, 0)
      plaque := fun k q => stagePoint w (D.plaque k q) (κ k q)
      boundary_covered := fun top a ha => ?_
      plaque_upward := fun k q hq => ?_
      strand_contDiff := fun r => ?_
      framing_contDiff := fun _ => contDiff_const
      plaque_contDiff := fun k => ?_
      framing_independent := fun r s hs => ?_
      plaque_immersion := fun k q hq => ?_
      annular_periodic := fun r hr => by simp [hann r] at hr
      strand_injective := fun r r' s s' hs hs' e => ?_
      plaque_injective := fun k k' q q' hq hq' e => ?_
      strand_plaque := fun r k s q hs hq e => ?_
      legs_attached := fun k top => ?_
      strand_mem_openCube := fun r s hs hf => ?_
      plaque_mem_openCube := fun k q hq => ?_
      free_end := fun b hb => ?_ }, rfl⟩
    · obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
      exact ⟨b, hb, by rw [hfree b hb, stagePoint_self, e]⟩
    · simpa [(hK k).fderiv_apply] using (hK k).climbing q.2 hq.2
    · exact ((contDiff_const.mul (D.strand_contDiff r).fst).add
        (contDiff_const.mul (hγ r).fst)).prodMk
          (((contDiff_const.mul (D.strand_contDiff r).snd.fst).add
            (contDiff_const.mul (hγ r).snd.fst)).prodMk
          ((contDiff_const.mul (D.strand_contDiff r).snd.snd).add
            (contDiff_const.mul (hγ r).snd.snd)))
    · rw [show (fun q => stagePoint w (D.plaque k q) (κ k q)) = fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), (1 - w.2.1) * Q k q.1 + w.2.1 * Q' k q.1,
            (1 - w.2.2) * Z k q.2 + w.2.2 * Z' k q.2) from funext (hK k).eq]
      exact contDiff_const.prodMk (((hK k).smooth.1.comp contDiff_fst).prodMk
        ((hK k).smooth.2.comp contDiff_snd))
    · rw [deriv_stagePoint (D.strand_contDiff r) (hγ r), LinearIndependent.pair_iff]
      intro a b e
      set v := stagePoint w (deriv (D.strand r) s) (deriv (γ r) s)
      have ha : a = 0 := by
        rcases (hsteep r s hs).snd_ne hw with h | h
        · exact (mul_eq_zero.1 (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e)).resolve_right h
        · exact (mul_eq_zero.1 (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)).resolve_right h
      exact ⟨ha, by simpa [ha] using congrArg Prod.fst e⟩
    · intro v v' e
      simp only [(hK k).fderiv_apply, Prod.mk.injEq] at e
      exact Prod.ext (mul_right_cancel₀ ((hK k).rising q.1 hq.1).ne' e.2.1)
        (mul_right_cancel₀ ((hK k).climbing q.2 hq.2).ne' e.2.2)
    · by_cases hne : (r, s) = (r', s')
      · exact ⟨(Prod.mk.inj hne).1, Or.inl (Prod.mk.inj hne).2⟩
      exact absurd e ((hpair r r' s hs s' hs' hne).ne hw)
    · by_cases hkk : k = k'
      · subst hkk
        rw [(hK k).eq, (hK k).eq] at e
        simp only [Prod.mk.injEq] at e
        exact ⟨rfl, Prod.ext ((hK k).strictMonoOn.1.injOn hq.1 hq'.1 e.2.1)
          ((hK k).strictMonoOn.2.injOn hq.2 hq'.2 e.2.2)⟩
      · exact absurd e ((hsep k k' hkk q hq q' hq').ne hw)
    · rcases havoid r k s hs q hq with h | h
      exacts [h, absurd e (h.ne hw)]
    · obtain ⟨xs, hsorted, hx, hleg⟩ := D.legs_attached k top
      obtain ⟨xs', hsorted', hx', hleg'⟩ := D₁.legs_attached k top
      have L := List.forall₂_iff_get.1 hleg
      have L' := List.forall₂_iff_get.1 hleg'
      set l := D.graph.legs k top
      have key : ∀ i : Fin l.length, ∃ x ∈ Ioo (0 : ℝ) 1,
          (1 - w.2.1) * Q k x + w.2.1 * Q' k x =
            (1 - w.2.1) * Q k (xs.get (i.cast L.1)) + w.2.1 * Q' k (xs'.get (i.cast L'.1)) := by
        intro i
        obtain ⟨a0, a1⟩ := hx _ (List.get_mem xs (i.cast L.1))
        obtain ⟨b0, b1⟩ := hx' _ (List.get_mem xs' (i.cast L'.1))
        have m := (hsq k).1.strictMonoOn.1
        have m' := (hsq k).2.strictMonoOn.1
        exact intermediate_value_Ioo zero_le_one (hK k).smooth.1.continuous.continuousOn
          ⟨interp_lt_interp (m (left_mem_Icc.2 zero_le_one) ⟨a0.le, a1.le⟩ a0)
              (m' (left_mem_Icc.2 zero_le_one) ⟨b0.le, b1.le⟩ b0) wx,
            interp_lt_interp (m ⟨a0.le, a1.le⟩ (right_mem_Icc.2 zero_le_one) a1)
              (m' ⟨b0.le, b1.le⟩ (right_mem_Icc.2 zero_le_one) b1) wx⟩
      choose x hxm hxe using key
      refine ⟨List.ofFn x, ?_, fun y hy => ?_,
        List.forall₂_iff_get.2 ⟨by simp [l], fun i hi hi' => ?_⟩⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        intro i j hij
        refine ((hK k).strictMonoOn.1.lt_iff_lt (Ioo_subset_Icc_self (hxm i))
          (Ioo_subset_Icc_self (hxm j))).1 ?_
        show _ < _
        rw [hxe, hxe]
        exact interp_lt_interp
          ((hsq k).1.strictMonoOn.1 (Ioo_subset_Icc_self (hx _ (List.get_mem _ _)))
            (Ioo_subset_Icc_self (hx _ (List.get_mem _ _))) (hsorted.strictMono_get hij))
          ((hsq k).2.strictMonoOn.1 (Ioo_subset_Icc_self (hx' _ (List.get_mem _ _)))
            (Ioo_subset_Icc_self (hx' _ (List.get_mem _ _))) (hsorted'.strictMono_get hij)) wx
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        exact hxm i
      · obtain ⟨hp, ⟨a, β, hβ, hv⟩, -⟩ := L.2 i hi (L.1 ▸ hi)
        obtain ⟨hp', ⟨a', β', hβ', hv'⟩, -⟩ := L'.2 i hi (L'.1 ▸ hi)
        set b := l.get ⟨i, hi⟩
        set x₀ := xs.get ⟨i, L.1 ▸ hi⟩
        set x₁ := xs'.get ⟨i, L'.1 ▸ hi⟩
        set z := (List.ofFn x).get ⟨i, hi'⟩
        have hz : z ∈ Icc (0 : ℝ) 1 ∧ (1 - w.2.1) * Q k z + w.2.1 * Q' k z =
            (1 - w.2.1) * Q k x₀ + w.2.1 * Q' k x₁ := by
          simp only [z, List.get_ofFn]
          exact ⟨Ioo_subset_Icc_self (hxm _), hxe _⟩
        have hlev : (level top : ℝ) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
        have hv1 : deriv (D.strand b.1) (level b.2) =
            (-outward b.2)⁻¹ • (a • fderiv ℝ (D.plaque k) (x₀, level top) (1, 0) +
              (β * outward top) • fderiv ℝ (D.plaque k) (x₀, level top) (0, 1)) := by
          rw [← hv, smul_smul, inv_mul_cancel₀ (by cases b.2 <;> simp [outward]), one_smul]
        have hv1' : deriv (γ b.1) (level b.2) =
            (-outward b.2)⁻¹ • (a' • fderiv ℝ (κ k) (x₁, level top) (1, 0) +
              (β' * outward top) • fderiv ℝ (κ k) (x₁, level top) (0, 1)) := by
          have hv'' : -outward b.2 • deriv (γ b.1) (level b.2) =
              a' • fderiv ℝ (κ k) (x₁, level top) (1, 0) +
                (β' * outward top) • fderiv ℝ (κ k) (x₁, level top) (0, 1) := hv'
          rw [← hv'', smul_smul, inv_mul_cancel₀ (by cases b.2 <;> simp [outward]), one_smul]
        have hQz := (hK k).rising z hz.1
        have hZt := (hK k).climbing (level top) hlev
        have hβpos : 0 < (1 - w.2.2) * (β * deriv (Z k) (level top)) +
            w.2.2 * (β' * deriv (Z' k) (level top)) := by
          simpa using interp_lt_interp (mul_pos hβ ((hsq k).1.climbing _ hlev))
            (mul_pos hβ' ((hsq k).2.climbing _ hlev)) wz
        refine ⟨?_, ⟨((1 - w.2.1) * (a * deriv (Q k) x₀) + w.2.1 * (a' * deriv (Q' k) x₁)) /
          deriv (fun x => (1 - w.2.1) * Q k x + w.2.1 * Q' k x) z,
          ((1 - w.2.2) * (β * deriv (Z k) (level top)) +
            w.2.2 * (β' * deriv (Z' k) (level top))) /
              deriv (fun t => (1 - w.2.2) * Z k t + w.2.2 * Z' k t) (level top),
          div_pos hβpos hZt, ?_⟩, ?_⟩
        · show stagePoint w (D.strand b.1 (level b.2)) (γ b.1 (level b.2)) =
            stagePoint w (D.plaque k (z, level top)) (κ k (z, level top))
          rw [hp, show γ b.1 (level b.2) = κ k (x₁, level top) from hp', (hsq k).1.eq, (hsq k).1.eq,
            (hsq k).2.eq, (hsq k).2.eq]
          exact Prod.ext rfl (Prod.ext hz.2.symm rfl)
        · rw [deriv_stagePoint (D.strand_contDiff _) (hγ _), hv1, hv1', (hK k).fderiv_apply,
            (hK k).fderiv_apply, (hsq k).1.fderiv_apply, (hsq k).1.fderiv_apply,
            (hsq k).2.fderiv_apply, (hsq k).2.fderiv_apply]
          cases b.2 <;> simp only [stagePoint, outward, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
            Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
        · rw [(hK k).fderiv_apply, (hK k).fderiv_apply]
          simpa [det3] using mul_pos hQz hZt
    · obtain ⟨⟨h1, h2⟩, h3⟩ := D.strand_mem_openCube r s hs hf
      obtain ⟨⟨g1, g2⟩, g3⟩ := D₁.strand_mem_openCube r s hs hf
      exact ⟨⟨convex_Ioo (0 : ℝ) 1 h1 g1 (sub_nonneg.2 wη.2) wη.1 (by ring),
        convex_Ioo (0 : ℝ) 1 h2 g2 (sub_nonneg.2 wx.2) wx.1 (by ring)⟩,
        convex_Ioo (0 : ℝ) 1 h3 g3 (sub_nonneg.2 wz.2) wz.1 (by ring)⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := D.plaque_mem_openCube k q hq
      obtain ⟨⟨g1, g2⟩, g3⟩ := D₁.plaque_mem_openCube k q hq
      exact ⟨⟨convex_Ioo (0 : ℝ) 1 h1 g1 (sub_nonneg.2 wη.2) wη.1 (by ring),
        convex_Ioo (0 : ℝ) 1 h2 g2 (sub_nonneg.2 wx.2) wx.1 (by ring)⟩,
        convex_Ioo (0 : ℝ) 1 h3 g3 (sub_nonneg.2 wz.2) wz.1 (by ring)⟩
    · obtain ⟨top, a, ha, hcol, hdir, hp, hn, hev⟩ := D.free_end b hb
      obtain ⟨top', a', ha', -, -, hp', -, hev'⟩ := D₁.free_end b hb
      have heq : (a'.1.1, a'.1.2, (level top' : ℝ)) = (a.1.1, a.1.2, level top) :=
        hp'.symm.trans ((hfree b hb).trans hp)
      obtain ⟨e1, e2, -⟩ : a'.1.1 = a.1.1 ∧ a'.1.2 = a.1.2 ∧ (level top' : ℝ) = level top := by
        simpa using heq
      refine ⟨top, a, ha, hcol, hdir, ?_, (hframe b.1 _).symm.trans hn, ?_⟩
      · show stagePoint w (D.strand b.1 (level b.2)) (γ b.1 (level b.2)) = _
        rw [hfree b hb, stagePoint_self, hp]
      · filter_upwards [hev, hev'] with s h h'
        have g1 : (γ b.1 s).1 = a.1.1 := h'.1.trans e1
        have g2 : (γ b.1 s).2.1 = a.1.2 := h'.2.1.trans e2
        refine ⟨?_, ?_, rfl⟩ <;> simp only [stagePoint, h.1, h.2.1, g1, g2] <;> ring
  let W : ℝ → ℝ × ℝ × ℝ := fun u =>
    (smoothStep (1 / 3) (2 / 3) u, smoothStep 0 (1 / 3) u, smoothStep (2 / 3) 1 u)
  have hW : ∀ u, IsStage (W u) := fun u => by
    have hI : ∀ a b : ℝ, smoothStep a b u ∈ Icc (0 : ℝ) 1 := fun a b =>
      ⟨smoothStep_nonneg a b u, smoothStep_le_one a b u⟩
    refine ⟨⟨hI _ _, hI _ _, hI _ _⟩, ?_⟩
    rcases le_total u (1 / 3) with h | h
    · exact Or.inl ⟨smoothStep_of_le (by norm_num) h,
        smoothStep_of_le (by norm_num) (by linarith)⟩
    · rcases le_total u (2 / 3) with h' | h'
      · exact Or.inr (Or.inl ⟨smoothStep_of_ge (by norm_num) h, smoothStep_of_le (by norm_num) h'⟩)
      · exact Or.inr (Or.inr ⟨smoothStep_of_ge (by norm_num) h, smoothStep_of_ge (by norm_num) h'⟩)
  have h0 : W 0 = (0, 0, 0) := by
    simp only [W, smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num),
      smoothStep_of_le (show (0 : ℝ) < 1 / 3 by norm_num) le_rfl,
      smoothStep_of_le (show (2 / 3 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  have h1 : W 1 = (1, 1, 1) := by
    simp only [W, smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show (2 / 3 : ℝ) ≤ 1 by norm_num),
      smoothStep_of_ge (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      smoothStep_of_ge (show (2 / 3 : ℝ) < 1 by norm_num) le_rfl]
  have hWs : ContDiff ℝ ∞ W :=
    (contDiff_smoothStep _ _).prodMk ((contDiff_smoothStep _ _).prodMk (contDiff_smoothStep _ _))
  have hcomb : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ fun z : ℝ × E => stagePoint (W z.1) (f z.2) (g z.2) := by
    intro E _ _ f g hf hg
    have w := hWs.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E))
    have h := hf.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E))
    have h' := hg.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E))
    exact (((contDiff_const.sub w.fst).mul h.fst).add (w.fst.mul h'.fst)).prodMk
      ((((contDiff_const.sub w.snd.fst).mul h.snd.fst).add (w.snd.fst.mul h'.snd.fst)).prodMk
        (((contDiff_const.sub w.snd.snd).mul h.snd.snd).add (w.snd.snd.mul h'.snd.snd)))
  let F : Diagram.Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => stagePoint (W z.1) (D.strand r z.2) (γ r z.2)
      framing := fun _ _ => (1, 0, 0)
      plaque := fun k z => stagePoint (W z.1) (D.plaque k z.2) (κ k z.2)
      strand_contDiffOn := fun r => (hcomb (D.strand_contDiff r) (hγ r)).contDiffOn
      framing_contDiffOn := fun _ => contDiffOn_const
      plaque_contDiffOn := fun k =>
        (hcomb (D.plaque_contDiff k) (D₁.plaque_contDiff k)).contDiffOn
      exists_diagram := fun u _ => hmem _ (hW u) }
  have f0 : F.diagram 0 (mem_univ _) = D := Diagram.shape_injective (by
    show Shape.mk D.graph D.colouring (fun r s => stagePoint (W 0) (D.strand r s) (γ r s))
      (fun _ _ => (1, 0, 0)) (fun k q => stagePoint (W 0) (D.plaque k q) (κ k q)) = _
    have e : ∀ p q, stagePoint (W 0) p q = p := fun p q => by simp [stagePoint, h0]
    rw [Diagram.shape]
    simp only [e, Shape.mk, ← funext fun r => funext (hframe r)])
  have f1 : F.diagram 1 (mem_univ _) = D' := Diagram.shape_injective (by
    show Shape.mk D.graph D.colouring (fun r s => stagePoint (W 1) (D.strand r s) (γ r s))
      (fun _ _ => (1, 0, 0)) (fun k q => stagePoint (W 1) (D.plaque k q) (κ k q)) = _
    have e : ∀ p q, stagePoint (W 1) p q = q := fun p q => by simp [stagePoint, h1]
    simp only [e, hD'])
  have h := Diagram.Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ hann
    0 1 (mem_univ _) (mem_univ _)
  rwa [f0, f1] at h

end DefectTQFT.FRS

end
