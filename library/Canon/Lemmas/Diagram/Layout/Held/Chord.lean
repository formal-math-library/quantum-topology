/-
The chord that replaces a free arc, in a frame with held arcs.
-/
import Canon.Lemmas.Diagram.Layout.Chord
import Canon.Lemmas.Diagram.Layout.Held.Layout

/-!
# The chord of a free arc in a frame with held arcs

In a frame with held arcs the forest spans when it joins the ends of every other arc once all held
arcs are counted as joined.  The chord of a free arc then follows the forest and passes through the
region of the held arcs; the other free arcs still avoid it.

## Main definitions and results

* `Diagram.Layout.Frame.TreeJoinedOff`, `Diagram.Layout.Frame.IsSpanningOff`.
* `Diagram.Layout.IsLayoutOff.exists_isChordOff`: the chord.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))} {η : ℝ}
  {rank rank' : F.Arc → ℕ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z v : Fin k → ℝ → ℝ}
  {g : F.Arc}

/-- A chain of nodes, arcs of the forest and passages between held arcs leads from one point to the
other. -/
def Frame.TreeJoinedOff (F : Frame k) (H : Finset F.Arc) : CirclePoint k → CirclePoint k → Prop :=
  Relation.EqvGen fun x y => F.SameNode x y ∨
    (∃ e ∈ F.tree, SamePoint x (F.endPoint e false) ∧ SamePoint y (F.endPoint e true)) ∨
      x ∈ F.held H ∧ y ∈ F.held H

/-- The forest spans with the held arcs: it joins the two ends of every arc that is not held, if the
held arcs are counted as joined. -/
def Frame.IsSpanningOff (F : Frame k) (H : Finset F.Arc) : Prop :=
  ∀ e ∉ H, F.TreeJoinedOff H (F.endPoint e false) (F.endPoint e true)

/-- The data of the chord of the free arc `g` in a frame with held arcs: a region `A`, the
collapsing width `w` and the chord `Q`. -/
structure IsChordOff (F : Frame k) (H : Finset F.Arc) (η : ℝ)
    (p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (g : F.Arc) (A : Set (EuclideanSpace ℝ (Fin 2)))
      (w : ℝ) (Q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < w
  /-- The collapse stays within the margin. -/
  width_le : 8 * w ≤ η / 4
  /-- The arc comes to the point straight. -/
  radial : ∀ τ ∈ Ico (chordStop F η g - 8 * w) (chordStop F η g),
    inner ℝ (p (F.comp g) τ - p (F.comp g) (chordStop F η g)) (deriv (p (F.comp g)) τ) < 0
  /-- The other free arcs that are not held avoid the region. -/
  avoid : ∀ e ∉ H, e ∉ F.tree → e ≠ g → ∀ x, F.InArc e x → p x.1 x.2 ∉ A ∧ q x.1 x.2 ∉ A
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

/-- A chain along the forest and through the region is a smooth path in any set that contains the
forest and in which the points of the region are joined. -/
theorem apply_eq_or_smoothlyJoinedIn_off (hp : IsLayoutOff F H O η rank p z)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : ∀ x, F.Core x → p x.1 x.2 ∈ S)
    (hO : ∀ u ∈ O, ∀ u' ∈ O, SmoothlyJoinedIn S u u') {x y : CirclePoint k}
    (h : F.TreeJoinedOff H x y) :
    p x.1 x.2 = p y.1 y.2 ∨ SmoothlyJoinedIn S (p x.1 x.2) (p y.1 y.2) := by
  induction h with
  | rel x y h =>
    rcases h with h | h | ⟨hx, hy⟩
    · exact apply_eq_or_smoothlyJoinedIn hp.toIsProjection hS (Relation.EqvGen.rel _ _ (Or.inl h))
    · exact apply_eq_or_smoothlyJoinedIn hp.toIsProjection hS (Relation.EqvGen.rel _ _ (Or.inr h))
    · exact Or.inr (hO _ ((hp.mem_iff x).2 hx) _ ((hp.mem_iff y).2 hy))
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm SmoothlyJoinedIn.symm
  | trans x y w _ _ ih ih' =>
    rcases ih with ih | ih
    · rwa [ih]
    · rcases ih' with ih' | ih'
      · exact Or.inr (ih' ▸ ih)
      · exact Or.inr (ih.trans ih')

/-- **The chord.** -/
theorem IsLayoutOff.exists_isChordOff (hp' : IsLayoutOff F H O η rank p z)
    (hq' : IsLayoutOff F H O η rank' q v) (hO : ∀ u ∈ O, ∀ u' ∈ O, SmoothlyJoinedIn O u u')
    (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2) (hfree : g ∉ F.tree) (hgH : g ∉ H)
    (hj : F.TreeJoinedOff H (F.endPoint g false) (F.endPoint g true)) :
    ∃ A w Q, IsChordOff F H η p q g A w Q := by
  have hp : IsProjection F η p := hp'.toIsProjection
  have hq : IsProjection F η q := hq'.toIsProjection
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
      p i '' (Icc L (L + η) ∪ Icc (R - η) R) ∪ Metric.ball B (min ρp ρq) ∪ O with hA
  set S : Set (EuclideanSpace ℝ (Fin 2)) := A \ {B} with hS
  have hgermA : ∀ t ∈ Icc L (L + η) ∪ Icc (R - η) R, p i t ∈ A := fun t ht =>
    Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
  have hgermS : ∀ t ∈ Icc L (L + η) ∪ Icc (R - η) R, t ≠ b → p i t ∈ S := fun t ht hne =>
    ⟨hgermA t ht, apply_ne_chordStop_of_mem hp hfree
      (by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith) hne⟩
  have hcoreS : ∀ x, F.Core x → p x.1 x.2 ∈ S := fun x hx =>
    ⟨Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)), apply_ne_chordStop hp hfree fun h =>
      (Frame.inArc_of_mem hbmem).not_core hfree (hx.congr h)⟩
  have hOS : O ⊆ S := fun u hu => ⟨Or.inr hu, fun huB => by
    rw [mem_singleton_iff] at huB
    rw [huB] at hu
    exact (Frame.inArc_of_mem hbmem).notMem_held hgH ((hp'.mem_iff (i, b)).1 hu)⟩
  have hball : ∀ t, |t - b| ≤ 8 * w → p i t ∈ Metric.ball B (min ρp ρq) := fun t ht =>
    hnear (by rw [Real.dist_eq]; linarith)
  have hflipA : ∀ t, |t - b| ≤ 8 * w → B - (p i t - B) ∈ A := fun t ht => by
    refine Or.inl (Or.inr ?_)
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
    refine smoothlyJoinedIn_of_segment fun x hx => ⟨Or.inl (Or.inr ?_), fun hxB => ?_⟩
    · refine (convex_ball B _).segment_subset (hball _ ?_) ?_ hx
      · rw [add_sub_cancel_left, abs_of_pos hw0]
        linarith
      have h := hball (collapseMap b w (b - 8 * w)) (abs_le.2
        ⟨by linarith [(hK _ ⟨le_rfl, by linarith⟩).1],
          by linarith [(hK _ ⟨le_rfl, by linarith⟩).2]⟩)
      rw [Metric.mem_ball, dist_eq_norm] at h ⊢
      have e : g' (b - 8 * w) - B = -(p i (collapseMap b w (b - 8 * w)) - B) := by
        simp only [hg']
        abel
      rwa [e, norm_neg]
    · obtain ⟨a, c, ha, hc, hac, rfl⟩ := hx
      have h1 : 0 < inner ℝ (p i (b + w) - B) (deriv (p i) b) := by
        have := (hrad (b + w) (by linarith)
          (by rw [add_sub_cancel_left, abs_of_pos hw0]; linarith)).1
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
      rcases apply_eq_or_smoothlyJoinedIn_off hp' hcoreS
        (fun u hu u' hu' => (hO u hu u' hu').imp fun γ hγ => ⟨hγ.1, hγ.2.1, hγ.2.2.1,
          fun t => hOS (hγ.2.2.2 t)⟩) hj with h | h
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
    (fun t ht => by
      rw [hc₁g t ht.1]
      exact hgermS _ (Or.inl ⟨by linarith, by linarith⟩) (by linarith))
    (fun t ht => by
      rw [hc₂f t ht.2]
      exact ⟨hg'A _ ⟨le_rfl, by linarith⟩, hg'ne _ ⟨le_rfl, by linarith⟩⟩)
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
    fun τ hτ => ?_, fun e heH he heg x hx => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := (hrad τ hτ.2.ne (by rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.1])).2
    exact neg_of_mul_pos_right this (by linarith [hτ.2])
  · have hnc := hx.not_core he
    have key : ∀ {r : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η r →
        r x.1 x.2 ∉ O →
        (∀ y, F.Prohibited η y → p y.1 y.2 = r y.1 y.2) → ∀ {ρ : ℝ}, min ρp ρq ≤ ρ →
        (∀ y : CirclePoint k, (∀ n : ℤ, y.1 = i → y.2 + n * (2 * Real.pi) ∉
          Ioo (b - η / 8) (b + η / 8)) → ρ ≤ dist (r y.1 y.2) B) →
        r x.1 x.2 ∉ A := by
      intro r hr hrO hrp ρ hle hcl
      have hother : ∀ y, F.Prohibited η y → p y.1 y.2 = r x.1 x.2 → SamePoint y x := by
        intro y hy h
        rw [hrp y hy] at h
        exact (hr.unique y x hy h).resolve_right fun h' => hx.not_isPair h'.symm
      rintro (((⟨y, hy, h⟩ | ⟨τ, hτ, h⟩) | h) | h)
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
      · exact hrO h
    exact ⟨key hp (fun h => hx.notMem_held heH ((hp'.mem_iff x).1 h)) (fun _ _ => rfl)
      (min_le_left _ _) hclearp, key hq (fun h => hx.notMem_held heH ((hq'.mem_iff x).1 h)) hpq
      (min_le_right _ _) hclearq⟩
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
theorem IsChordOff.swap (hp : IsProjection F η p)
    (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2)
    {A : Set (EuclideanSpace ℝ (Fin 2))} {w : ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsChordOff F H η p q g A w Q) :
    IsChordOff F H η q p g A w Q := by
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
  refine ⟨h.width_pos, hw, fun τ hτ => ?_,
    fun e heH he hne x hx => (h.avoid e heH he hne x hx).symm,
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
