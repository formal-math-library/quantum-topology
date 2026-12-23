/-
The chord that replaces a free arc.
-/
import Canon.Lemmas.Diagram.Layout.ArcProfile
import Canon.Lemmas.Diagram.Layout.ArcUpdate
import Canon.Lemmas.Diagram.Layout.SmoothPath

/-!
# The chord of a free arc

Two projections agree at the prohibited parameters.  For a free arc whose ends are joined along
the forest there is one curve for both of them, the chord: it starts as the arc does, follows the
forest and comes back along the end of the arc to the point `B` a quarter of the margin before that
end, which it reaches from the side opposite to the arc; from there it is the arc.  It stays in a
region that the inner points of the other free arcs of both projections avoid.

## Main definitions and results

* `Diagram.Layout.chordStop`: the parameter of the point `B`.
* `Diagram.Layout.exists_isChord`: the chord.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {η : ℝ}
  {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {g : F.Arc}

/-- Points left of the collapsed interval stay left of the centre. -/
theorem collapseMap_lt {c w t : ℝ} (hw : 0 < w) (h : t < c - w) : collapseMap c w t < c := by
  have hσ : 0 < Real.smoothTransition (((t - c) ^ 2 - w ^ 2) / (3 * w ^ 2)) :=
    Real.smoothTransition.pos_of_pos (div_pos (by nlinarith) (by positivity))
  rw [collapseMap]
  nlinarith

/-- A curve through a point at which it does not stop leaves it forwards on one side and backwards
on the other. -/
theorem exists_radial {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f) {b : ℝ}
    (hb : deriv f b ≠ 0) :
    ∃ δ > 0, ∀ s, s ≠ b → |s - b| < δ →
      0 < (s - b) * inner ℝ (f s - f b) (deriv f b) ∧
        0 < (s - b) * inner ℝ (f s - f b) (deriv f s) := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hf.differentiable (by simp) b).hasDerivAt
  have hpos : (0 : ℝ) < inner ℝ (deriv f b) (deriv f b) := real_inner_self_pos.2 hb
  have h1 := ((hslope.inner tendsto_const_nhds).eventually_const_lt hpos).and
    ((hslope.inner (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).eventually_const_lt hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ, hδ, fun s hs hd => ?_⟩
  obtain ⟨a, c⟩ := h (y := s) (by simpa [Real.dist_eq] using hd) hs
  rw [slope_def_module, real_inner_smul_left] at a c
  have hsq : 0 < (s - b) ^ 2 := by positivity
  have e : ∀ x : ℝ, (s - b) * x = (s - b) ^ 2 * ((s - b)⁻¹ * x) := fun x => by
    field_simp [sub_ne_zero.2 hs]
  exact ⟨e _ ▸ mul_pos hsq a, e _ ▸ mul_pos hsq c⟩

/-- The parameter of the point over which the lifted arc descends: a quarter of the margin before
its end. -/
def chordStop (F : Frame k) (η : ℝ) (g : F.Arc) : ℝ :=
  F.stop g - η / 4

/-- The stop of the chord lies in the arc, beyond the margin from its start. -/
theorem inArc_chordStop (hm : F.IsMargin η) :
    chordStop F η g ∈ Ioo (F.start g + η) (F.stop g) := by
  have := hm.1
  have := hm.2 g
  unfold chordStop
  constructor <;> linarith

/-- Another point of the circles has another image than the point at `chordStop`. -/
theorem apply_ne_chordStop (hp : IsProjection F η p) (hfree : g ∉ F.tree) {y : CirclePoint k}
    (h : ¬ SamePoint (F.comp g, chordStop F η g) y) :
    p y.1 y.2 ≠ p (F.comp g) (chordStop F η g) := by
  intro he
  have hmem := inArc_chordStop (g := g) hp.margin
  have hmem' : chordStop F η g ∈ Ioo (F.start g) (F.stop g) :=
    ⟨by linarith [hmem.1, hp.margin.1], hmem.2⟩
  rcases hp.unique (F.comp g, chordStop F η g) y ((Frame.prohibited_iff_of_mem hp.margin hfree
    hmem').2 (Or.inr (by unfold chordStop; linarith [hp.margin.1]))) he.symm with h' | h'
  · exact h h'
  · exact (Frame.inArc_of_mem hmem').not_isPair h'

/-- Another parameter of the arc has another image than `chordStop`. -/
theorem apply_ne_chordStop_of_mem (hp : IsProjection F η p) (hfree : g ∉ F.tree) {τ : ℝ}
    (hτ : τ ∈ Icc (F.start g) (F.stop g)) (h : τ ≠ chordStop F η g) :
    p (F.comp g) τ ≠ p (F.comp g) (chordStop F η g) :=
  apply_ne_chordStop hp hfree (y := (F.comp g, τ)) fun ⟨_, n, hn⟩ => h
    (lift_eq_of_mem (F.stop_le g)
      ⟨by linarith [(inArc_chordStop (g := g) hp.margin).1, hp.margin.1],
        (inArc_chordStop (g := g) hp.margin).2⟩ hτ hn).symm

/-- The points away from a short window about `chordStop` keep a distance from its image. -/
theorem exists_clearance (hp : IsProjection F η p) (hfree : g ∉ F.tree) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ y : CirclePoint k,
      (∀ n : ℤ, y.1 = F.comp g → y.2 + n * (2 * Real.pi) ∉
        Ioo (chordStop F η g - r) (chordStop F η g + r)) →
      ρ ≤ dist (p y.1 y.2) (p (F.comp g) (chordStop F η g)) := by
  classical
  set b := chordStop F η g with hb
  set I : Fin k → Set ℝ := fun j =>
    if j = F.comp g then Icc (b + r) (b + 2 * Real.pi - r) else Icc b (b + 2 * Real.pi) with hI
  set K : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j, p j '' I j with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun j => by
    refine (IsCompact.image ?_ (hp.contDiff j).continuous).isClosed
    simp only [hI]
    split_ifs <;> exact isCompact_Icc
  have hB : p (F.comp g) b ∉ K := by
    rw [hK, mem_iUnion]
    rintro ⟨j, τ, hτ, he⟩
    refine apply_ne_chordStop hp hfree (y := (j, τ)) ?_ he
    rintro ⟨hj, n, hn⟩
    simp only [hI, if_pos hj.symm, mem_Icc, ← hb] at hτ hn
    have h1 : (n : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
    have h2 : (-1 : ℝ) < n := by nlinarith [Real.two_pi_pos]
    have a : n < 0 := by exact_mod_cast h1
    have c : -1 < n := by exact_mod_cast h2
    omega
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl _ hB
  refine ⟨ρ, hρ, fun y hy => not_lt.1 fun hlt => hball (Metric.mem_ball.2 hlt) ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y.2 b
  rw [zsmul_eq_mul] at hm
  rw [hK, mem_iUnion]
  refine ⟨y.1, y.2 + m * (2 * Real.pi), ?_, (hp.periodic y.1).int_mul m y.2⟩
  simp only [hI]
  split_ifs with hj
  · have h0 := hy m hj
    have h1 := hy (m - 1) hj
    simp only [mem_Ioo, not_and, not_lt] at h0 h1
    push_cast at h1
    constructor
    · exact h0 (by linarith [hm.1])
    · by_contra hc
      linarith [h1 (by linarith [not_le.1 hc]), hm.2]
  · exact Ico_subset_Icc_self hm

/-- The data of the chord of the free arc `g`: a region `A`, the collapsing width `w` and the
chord `Q`. -/
structure IsChord (F : Frame k) (η : ℝ) (p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (g : F.Arc)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (w : ℝ) (Q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < w
  /-- The collapse stays within the margin. -/
  width_le : 8 * w ≤ η / 4
  /-- The arc comes to the point straight. -/
  radial : ∀ τ ∈ Ico (chordStop F η g - 8 * w) (chordStop F η g),
    inner ℝ (p (F.comp g) τ - p (F.comp g) (chordStop F η g)) (deriv (p (F.comp g)) τ) < 0
  /-- The other free arcs avoid the region. -/
  avoid : ∀ e, e ∉ F.tree → e ≠ g → ∀ x, F.InArc e x → p x.1 x.2 ∉ A ∧ q x.1 x.2 ∉ A
  /-- The chord is smooth. -/
  contDiff : ContDiff ℝ ∞ Q
  /-- It begins as the arc. -/
  eq_start : ∀ t ∈ Icc (F.start g) (F.start g + η / 2), Q t = p (F.comp g) t
  /-- It ends as the collapsed arc. -/
  eq_stop : ∀ t ∈ Icc (chordStop F η g - w) (F.stop g),
    Q t = p (F.comp g) (collapseMap (chordStop F η g) w t)
  /-- It comes to the point from the opposite side. -/
  flip : ∀ t ∈ Ico (chordStop F η g - 6 * w) (chordStop F η g - w),
    Q t - p (F.comp g) (chordStop F η g) =
      -(p (F.comp g) (collapseMap (chordStop F η g) w t) - p (F.comp g) (chordStop F η g))
  /-- It stays in the region. -/
  mem : ∀ t ∈ Ioo (F.start g) (F.stop g), Q t ∈ A
  /-- Before the collapse it avoids the point. -/
  ne : ∀ t ∈ Ioo (F.start g) (chordStop F η g - w), Q t ≠ p (F.comp g) (chordStop F η g)

/-- A chain along the forest is a smooth path in any set that contains the forest. -/
theorem apply_eq_or_smoothlyJoinedIn (hp : IsProjection F η p)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : ∀ x, F.Core x → p x.1 x.2 ∈ S) {x y : CirclePoint k}
    (h : F.TreeJoined x y) :
    p x.1 x.2 = p y.1 y.2 ∨ SmoothlyJoinedIn S (p x.1 x.2) (p y.1 y.2) := by
  induction h with
  | rel x y h =>
    rcases h with (h | ⟨c, h | h⟩) | ⟨e, he, hx, hy⟩
    · exact Or.inl (h.apply_eq hp.periodic)
    · exact Or.inl ((h.1.apply_eq hp.periodic).trans ((hp.meet c).trans
        (h.2.apply_eq hp.periodic).symm))
    · exact Or.inl ((h.1.apply_eq hp.periodic).trans ((hp.meet c).symm.trans
        (h.2.apply_eq hp.periodic).symm))
    · refine Or.inr ?_
      rw [hx.apply_eq hp.periodic, hy.apply_eq hp.periodic]
      simp only [Frame.endPoint, if_true, Bool.false_eq_true, if_false]
      refine smoothlyJoinedIn_of_curve (hp.contDiff _) _ _ fun t ht => hS (F.comp e, t) ?_
      rw [uIcc_of_le (F.start_lt_stop e).le] at ht
      exact Or.inr ⟨e, he, rfl, 0, by simpa using ht⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm SmoothlyJoinedIn.symm
  | trans x y w _ _ ih ih' =>
    rcases ih with ih | ih
    · rwa [ih]
    · rcases ih' with ih' | ih'
      · exact Or.inr (ih' ▸ ih)
      · exact Or.inr (ih.trans ih')

/-- **The chord.** -/
theorem exists_isChord (hp : IsProjection F η p) (hq : IsProjection F η q)
    (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2) (hfree : g ∉ F.tree)
    (hj : F.TreeJoined (F.endPoint g false) (F.endPoint g true)) :
    ∃ A w Q, IsChord F η p q g A w Q := by
  set i := F.comp g with hi
  set L := F.start g with hL
  set R := F.stop g with hR
  set b := chordStop F η g with hb
  set B := p i b with hBdef
  have hη := hp.margin.1
  have hηg := hp.margin.2 g
  have hbR : b = R - η / 4 := rfl
  have hbmem : b ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have hbP : F.Prohibited η (i, b) :=
    (Frame.prohibited_iff_of_mem hp.margin hfree hbmem).2 (Or.inr (by linarith))
  obtain ⟨ρp, hρp, hclearp⟩ := exists_clearance hp hfree (show (0 : ℝ) < η / 8 by positivity)
  obtain ⟨ρq, hρq, hclearq⟩ := exists_clearance hq hfree (show (0 : ℝ) < η / 8 by positivity)
  rw [← hb, ← hpq _ hbP] at hclearq
  obtain ⟨δ₀, hδ₀, hrad⟩ := exists_radial (hp.contDiff i) (hp.immersed (i, b) hbP)
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousAt_iff.1
    ((hp.contDiff i).continuous.continuousAt (x := b)) (min ρp ρq) (lt_min hρp hρq)
  obtain ⟨w, hw0, hw₀, hw₁, hwη⟩ : ∃ w : ℝ, 0 < w ∧ 8 * w < δ₀ ∧ 8 * w < δ₁ ∧ 8 * w ≤ η / 4 :=
    ⟨min (min δ₀ δ₁) (η / 4) / 9,
      div_pos (lt_min (lt_min hδ₀ hδ₁) (by positivity)) (by norm_num),
      by linarith [min_le_left (min δ₀ δ₁) (η / 4), min_le_left δ₀ δ₁],
      by linarith [min_le_left (min δ₀ δ₁) (η / 4), min_le_right δ₀ δ₁],
      by linarith [min_le_right (min δ₀ δ₁) (η / 4),
        (lt_min (lt_min hδ₀ hδ₁) (by positivity) : (0 : ℝ) < min (min δ₀ δ₁) (η / 4))]⟩
  set A : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((fun x : CirclePoint k => p x.1 x.2) '' {x | F.Core x}) ∪
      p i '' (Icc L (L + η) ∪ Icc (R - η) R) ∪ Metric.ball B (min ρp ρq) with hA
  set S : Set (EuclideanSpace ℝ (Fin 2)) := A \ {B} with hS
  have hgermA : ∀ t ∈ Icc L (L + η) ∪ Icc (R - η) R, p i t ∈ A := fun t ht =>
    Or.inl (Or.inr ⟨t, ht, rfl⟩)
  have hgermS : ∀ t ∈ Icc L (L + η) ∪ Icc (R - η) R, t ≠ b → p i t ∈ S := fun t ht hne =>
    ⟨hgermA t ht, apply_ne_chordStop_of_mem hp hfree
      (by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith) hne⟩
  have hcoreS : ∀ x, F.Core x → p x.1 x.2 ∈ S := fun x hx =>
    ⟨Or.inl (Or.inl ⟨x, hx, rfl⟩), apply_ne_chordStop hp hfree fun h =>
      (Frame.inArc_of_mem hbmem).not_core hfree (hx.congr h)⟩
  have hball : ∀ t, |t - b| ≤ 8 * w → p i t ∈ Metric.ball B (min ρp ρq) := fun t ht =>
    hnear (by rw [Real.dist_eq]; linarith)
  have hflipA : ∀ t, |t - b| ≤ 8 * w → B - (p i t - B) ∈ A := fun t ht => by
    refine Or.inr ?_
    have := hball t ht
    rw [Metric.mem_ball, dist_eq_norm] at this ⊢
    rwa [show B - (p i t - B) - B = -(p i t - B) by abel, norm_neg]
  have hK : ∀ t ∈ Icc (b - 8 * w) b, collapseMap b w t ∈ Icc (b - 8 * w) b := fun t ht => by
    have := collapseMap_mem_uIcc b w t
    rw [uIcc_of_ge ht.2] at this
    exact ⟨ht.1.trans this.1, this.2⟩
  have hKne : ∀ t, t < b - w → collapseMap b w t ≠ b := fun t ht => (collapseMap_lt hw0 ht).ne
  set g' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => B - (p i (collapseMap b w t) - B) with hg'
  have hg's : ContDiff ℝ ∞ g' :=
    contDiff_const.sub (((hp.contDiff i).comp (contDiff_collapseMap b w)).sub contDiff_const)
  have hg'A : ∀ t ∈ Icc (b - 8 * w) b, g' t ∈ A := fun t ht =>
    hflipA _ (abs_le.2 ⟨by linarith [(hK t ht).1], by linarith [(hK t ht).2]⟩)
  have hg'ne : ∀ t ∈ Ico (b - 8 * w) (b - w), g' t ≠ B := fun t ht he => by
    have h := hK t ⟨ht.1, by linarith [ht.2]⟩
    refine apply_ne_chordStop_of_mem hp hfree (τ := collapseMap b w t)
      ⟨by linarith [h.1], by linarith [h.2]⟩ (hKne t ht.2) ?_
    have he' : p i (collapseMap b w t) - B = 0 := by
      simpa [hg', sub_eq_self] using he
    exact sub_eq_zero.1 he'
  -- the three stretches
  obtain ⟨c₁, hc₁s, hc₁f, hc₁g, hc₁S⟩ := exists_splice (S := S) (hp.contDiff i)
    (contDiff_const (c := p i (L + 3 * η / 4)))
    (show L + 5 * η / 8 < L + 3 * η / 4 by linarith)
    (fun t ht => hgermS t (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith [ht.2]))
    (fun _ _ => hgermS _ (Or.inl ⟨by linarith, by linarith⟩) (by linarith))
    (SmoothlyJoinedIn.refl (hgermS _ (Or.inl ⟨by linarith, by linarith⟩) (by linarith)))
  obtain ⟨c₂, hc₂s, hc₂f, hc₂g, hc₂S⟩ := exists_splice (S := S)
    (contDiff_const (c := g' (b - 8 * w))) hg's
    (show b - 8 * w < b - 7 * w by linarith)
    (fun _ _ => ⟨hg'A _ ⟨le_rfl, by linarith⟩, hg'ne _ ⟨le_rfl, by linarith⟩⟩)
    (fun t ht => ⟨hg'A t ⟨ht.1, by linarith [ht.2]⟩, hg'ne t ⟨ht.1, by linarith [ht.2]⟩⟩)
    (SmoothlyJoinedIn.refl ⟨hg'A _ ⟨le_rfl, by linarith⟩, hg'ne _ ⟨le_rfl, by linarith⟩⟩)
  have hseg : SmoothlyJoinedIn S (p i (b + w)) (g' (b - 8 * w)) := by
    refine smoothlyJoinedIn_of_segment fun x hx => ⟨Or.inr ?_, fun hxB => ?_⟩
    · refine (convex_ball B _).segment_subset (hball _ ?_) ?_ hx
      · rw [add_sub_cancel_left, abs_of_pos hw0]
        linarith
      have h := hball (collapseMap b w (b - 8 * w)) (abs_le.2
        ⟨by linarith [(hK _ ⟨le_rfl, by linarith⟩).1], by linarith [(hK _ ⟨le_rfl, by linarith⟩).2]⟩)
      rw [Metric.mem_ball, dist_eq_norm] at h ⊢
      have e : g' (b - 8 * w) - B = -(p i (collapseMap b w (b - 8 * w)) - B) := by
        simp only [hg']
        abel
      rwa [e, norm_neg]
    · obtain ⟨a, c, ha, hc, hac, rfl⟩ := hx
      have h1 : 0 < inner ℝ (p i (b + w) - B) (deriv (p i) b) := by
        have := (hrad (b + w) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos hw0]; linarith)).1
        rw [add_sub_cancel_left] at this
        exact (pos_iff_pos_of_mul_pos this).1 hw0
      have e : collapseMap b w (b - 8 * w) = b - 8 * w :=
        collapseMap_of_le_abs hw0 (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)
      have e' : g' (b - 8 * w) - B = -(p i (b - 8 * w) - B) := by
        simp only [hg', e]
        abel
      have h2 : 0 < inner ℝ (g' (b - 8 * w) - B) (deriv (p i) b) := by
        have := (hrad (b - 8 * w) (by linarith)
          (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)).1
        rw [e', inner_neg_left]
        rw [sub_sub_cancel_left] at this
        nlinarith
      have h3 : inner ℝ (a • p i (b + w) + c • g' (b - 8 * w) - B) (deriv (p i) b) =
          a * inner ℝ (p i (b + w) - B) (deriv (p i) b) +
            c * inner ℝ (g' (b - 8 * w) - B) (deriv (p i) b) := by
        rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
        congr 1
        rw [show c = 1 - a by linarith]
        module
      rw [mem_singleton_iff] at hxB
      rw [hxB, sub_self, inner_zero_left] at h3
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hac
        subst hac
        linarith
      · nlinarith [mul_pos ha' h1, mul_nonneg hc h2.le]
  have hpath : SmoothlyJoinedIn S (p i (L + 3 * η / 4)) (g' (b - 8 * w)) := by
    have h1 : SmoothlyJoinedIn S (p i (L + 3 * η / 4)) (p i L) :=
      smoothlyJoinedIn_of_curve (hp.contDiff i) _ _ fun t ht => by
        rw [uIcc_of_ge (by linarith)] at ht
        exact hgermS t (Or.inl ⟨ht.1, by linarith [ht.2]⟩) (by linarith [ht.2])
    have h2 : SmoothlyJoinedIn S (p i L) (p i R) := by
      rcases apply_eq_or_smoothlyJoinedIn hp hcoreS hj with h | h
      · simp only [Frame.endPoint, if_true, Bool.false_eq_true, if_false] at h
        rw [← h]
        exact SmoothlyJoinedIn.refl (hgermS L (Or.inl ⟨le_rfl, by linarith⟩) (by linarith))
      · simpa [Frame.endPoint] using h
    have h3 : SmoothlyJoinedIn S (p i R) (p i (b + w)) :=
      smoothlyJoinedIn_of_curve (hp.contDiff i) _ _ fun t ht => by
        rw [uIcc_of_ge (by linarith)] at ht
        exact hgermS t (Or.inr ⟨by linarith [ht.1], ht.2⟩) (by linarith [ht.1])
    exact ((h1.trans h2).trans h3).trans hseg
  have hbig : L + 3 * η / 4 < b - 8 * w := by linarith
  obtain ⟨c, hcs, hcf, hcg, hcS⟩ := exists_splice (S := S) hc₁s hc₂s hbig
    (fun t ht => by rw [hc₁g t ht.1]; exact hgermS _ (Or.inl ⟨by linarith, by linarith⟩) (by linarith))
    (fun t ht => by rw [hc₂f t ht.2]; exact ⟨hg'A _ ⟨le_rfl, by linarith⟩, hg'ne _ ⟨le_rfl, by linarith⟩⟩)
    (by rw [hc₁g _ hbig.le, hc₂f _ hbig.le]; exact hpath)
  -- the chord
  have hcmem : ∀ t ∈ Ioo L (b - w), c t ∈ S := by
    intro t ht
    rcases le_or_gt t (L + 3 * η / 4) with h | h
    · rw [hcf t h]
      rcases le_or_gt t (L + 5 * η / 8) with h' | h'
      · rw [hc₁f t h']
        exact hgermS t (Or.inl ⟨ht.1.le, by linarith⟩) (by linarith)
      · exact hc₁S t ⟨h'.le, h⟩
    rcases le_or_gt t (b - 8 * w) with h' | h'
    · exact hcS t ⟨h.le, h'⟩
    rw [hcg t h'.le]
    rcases le_or_gt t (b - 7 * w) with h'' | h''
    · exact hc₂S t ⟨h'.le, h''⟩
    rw [hc₂g t h''.le]
    exact ⟨hg'A t ⟨h'.le, by linarith [ht.2]⟩, hg'ne t ⟨h'.le, ht.2⟩⟩
  have hclate : ∀ t, b - 7 * w ≤ t → c t = g' t := fun t ht => by
    rw [hcg t (by linarith), hc₂g t ht]
  have hflat : ∀ t, |t - b| ≤ w → g' t = p i (collapseMap b w t) := fun t ht => by
    simp [hg', hBdef, collapseMap_of_abs_le ht]
  refine ⟨A, w, fun t => if t < b then c t else p i (collapseMap b w t), hw0, hwη,
    fun τ hτ => ?_, fun e he heg x hx => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := (hrad τ hτ.2.ne (by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.1])).2
    exact neg_of_mul_pos_right this (by linarith [hτ.2])
  · have hnc := hx.not_core he
    have key : ∀ {r : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η r →
        (∀ y, F.Prohibited η y → p y.1 y.2 = r y.1 y.2) → ∀ {ρ : ℝ}, min ρp ρq ≤ ρ →
        (∀ y : CirclePoint k, (∀ n : ℤ, y.1 = i → y.2 + n * (2 * Real.pi) ∉
          Ioo (b - η / 8) (b + η / 8)) → ρ ≤ dist (r y.1 y.2) B) →
        r x.1 x.2 ∉ A := by
      intro r hr hrp ρ hle hcl
      have hother : ∀ y, F.Prohibited η y → p y.1 y.2 = r x.1 x.2 → SamePoint y x := by
        intro y hy h
        rw [hrp y hy] at h
        exact (hr.unique y x hy h).resolve_right fun h' => hx.not_isPair h'.symm
      rintro ((⟨y, hy, h⟩ | ⟨τ, hτ, h⟩) | h)
      · exact hnc (hy.congr (hother y (Frame.prohibited_of_core hη.le hy) h).symm)
      · have hy : F.Prohibited η (i, τ) := Or.inl ⟨g, hτ.imp
          (fun h => ⟨rfl, 0, by simpa using h⟩) fun h => ⟨rfl, 0, by simpa using h⟩⟩
        refine heg (hx.eq_of_onStretch ((show F.OnStretch g L R (i, τ) from ⟨rfl, 0, ?_⟩).congr
          (hother (i, τ) hy h).symm))
        push_cast
        rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      · refine absurd (hcl x fun n hn hmem => heg (hx.unique ⟨hn, n, ?_, ?_⟩)) ?_
        · linarith [hmem.1]
        · linarith [hmem.2]
        · exact not_le.2 (lt_of_lt_of_le (Metric.mem_ball.1 h) hle)
    exact ⟨key hp (fun _ _ => rfl) (min_le_left _ _) hclearp,
      key hq hpq (min_le_right _ _) hclearq⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_or_ge t b with h | h
    · refine hcs.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs using if_pos hs
    · refine ((hp.contDiff i).comp (contDiff_collapseMap b w)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show b - w < t by linarith)] with s hs
      split_ifs with hsb
      · rw [hclate s (by linarith), hflat s (abs_le.2 ⟨by linarith, by linarith⟩)]
        rfl
      · rfl
  · rw [if_pos (by linarith [ht.2]), hcf t (by linarith [ht.2]), hc₁f t (by linarith [ht.2])]
  · split_ifs with h
    · rw [hclate t (by linarith [ht.1]), hflat t (abs_le.2 ⟨by linarith [ht.1], by linarith⟩)]
    · rfl
  · rw [if_pos (by linarith [ht.2]), hclate t (by linarith [ht.1])]
    simp only [hg']
    abel
  · split_ifs with h
    · rcases lt_or_ge t (b - w) with h' | h'
      · exact (hcmem t ⟨ht.1, h'⟩).1
      · rw [hclate t (by linarith), hflat t (abs_le.2 ⟨by linarith, by linarith⟩),
          collapseMap_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        exact hgermA b (Or.inr ⟨by linarith, by linarith⟩)
    · refine hgermA _ (Or.inr ?_)
      have := collapseMap_mem_uIcc b w t
      rw [uIcc_of_le (not_lt.1 h)] at this
      exact ⟨by linarith [this.1], by linarith [this.2, ht.2]⟩
  · rw [if_pos (by linarith [ht.2])]
    exact (hcmem t ht).2

/-- The chord is the chord of the other projection too. -/
theorem IsChord.swap (hp : IsProjection F η p) (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2)
    {A : Set (EuclideanSpace ℝ (Fin 2))} {w : ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsChord F η p q g A w Q) :
    IsChord F η q p g A w Q := by
  have hη := hp.margin.1
  have hηg := hp.margin.2 g
  have hgerm : ∀ t ∈ Icc (F.start g) (F.start g + η) ∪ Icc (F.stop g - η) (F.stop g),
      p (F.comp g) t = q (F.comp g) t := fun t ht => hpq (F.comp g, t) <| Or.inl ⟨g, ht.imp
        (fun h => ⟨rfl, 0, by simpa using h⟩) fun h => ⟨rfl, 0, by simpa using h⟩⟩
  have hw := h.width_le
  have hb : chordStop F η g = F.stop g - η / 4 := rfl
  have hbq : p (F.comp g) (chordStop F η g) = q (F.comp g) (chordStop F η g) :=
    hgerm _ (Or.inr ⟨by linarith, by linarith⟩)
  have hK : ∀ t, chordStop F η g - 8 * w ≤ t → t ≤ F.stop g →
      collapseMap (chordStop F η g) w t ∈ Icc (F.stop g - η) (F.stop g) := fun t h1 h2 => by
    have h3 := collapseMap_mem_uIcc (chordStop F η g) w t
    rw [mem_uIcc] at h3
    rcases h3 with h3 | h3 <;> constructor <;> linarith [h3.1, h3.2]
  refine ⟨h.width_pos, hw, fun τ hτ => ?_, fun e he hne x hx => (h.avoid e he hne x hx).symm,
    h.contDiff, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, h.mem, fun t ht => ?_⟩
  · have hτ' : τ ∈ Icc (F.stop g - η) (F.stop g) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [← hgerm τ (Or.inr hτ'), ← hbq, show deriv (q (F.comp g)) τ = deriv (p (F.comp g)) τ from
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (show τ ∈ Ioo (F.stop g - η) (F.stop g) from
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)] with s hs
        exact (hgerm s (Or.inr ⟨hs.1.le, hs.2.le⟩)).symm)]
    exact h.radial τ hτ
  · rw [h.eq_start t ht, hgerm t (Or.inl ⟨ht.1, by linarith [ht.2]⟩)]
  · rw [h.eq_stop t ht, hgerm _ (Or.inr (hK t (by linarith [ht.1, h.width_pos]) ht.2))]
  · rw [← hbq, ← hgerm _ (Or.inr (hK t (by linarith [ht.1, h.width_pos])
      (by linarith [ht.2, h.width_pos])))]
    exact h.flip t ht
  · rw [← hbq]
    exact h.ne t ht

end Diagram.Layout
