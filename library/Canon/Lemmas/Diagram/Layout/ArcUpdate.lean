/-
Points on the arcs of a frame, and changing a function on the inside of one arc.
-/
import Canon.Lemmas.Diagram.Layout.Arcs
import Canon.Lemmas.Diagram.Layout.Periodize

/-!
# Arcs of a frame

Every point of the circles is at a node, on the forest, or inside exactly one free arc, and inside
an arc the prohibited parameters are those within the margin of its ends.  Adding to a periodic
function a correction supported inside one arc changes nothing outside the arc.

## Main definitions and results

* `Diagram.Layout.Frame.InArc.eq_of_onStretch`: an inner point lies on one arc only.
* `Diagram.Layout.Frame.prohibited_iff_of_mem`: the prohibited parameters inside an arc.
* `Diagram.Layout.Frame.updateArc`: a correction added inside one arc.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ}

/-- Two lifts in an interval of length at most `2π`, one of them inside, are equal. -/
theorem lift_eq_of_mem {L R τ τ' : ℝ} (hLR : R ≤ L + 2 * Real.pi) (hτ : τ ∈ Ioo L R)
    (hτ' : τ' ∈ Icc L R) {n : ℤ} (h : τ - τ' = n * (2 * Real.pi)) : τ = τ' := by
  have hπ := Real.two_pi_pos
  have h1 : (n : ℝ) < 1 := by nlinarith [hτ.2, hτ'.1]
  have h2 : -1 < (n : ℝ) := by nlinarith [hτ.1, hτ'.2]
  have : n = 0 := by
    have a : n < 1 := by exact_mod_cast h1
    have b : -1 < n := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at h
  exact h

namespace Frame

variable {F : Frame k} {g e : F.Arc} {x y : CirclePoint k} {η : ℝ}

/-- A parameter strictly between the ends of an arc lies inside it. -/
theorem inArc_of_mem {τ : ℝ} (h : τ ∈ Ioo (F.start g) (F.stop g)) : F.InArc g (F.comp g, τ) :=
  ⟨rfl, 0, by simpa using h⟩

/-- A point inside an arc has a lift strictly between the ends of the arc. -/
theorem InArc.exists_lift (h : F.InArc g x) :
    ∃ τ ∈ Ioo (F.start g) (F.stop g), SamePoint x (F.comp g, τ) := by
  obtain ⟨hc, n, hn⟩ := h
  exact ⟨_, hn, hc, -n, by push_cast; ring⟩

/-- Lying on a stretch of an arc depends only on the point of the circles. -/
theorem OnStretch.congr {a b : ℝ} (hs : SamePoint x y) (h : F.OnStretch g a b y) :
    F.OnStretch g a b x := by
  obtain ⟨hc, n, hn⟩ := h
  obtain ⟨hc', m, hm⟩ := hs
  refine ⟨hc'.trans hc, n - m, ?_⟩
  push_cast
  rwa [show x.2 + ((n : ℝ) - m) * (2 * Real.pi) = y.2 + n * (2 * Real.pi) by linarith]

/-- Being at a node or on the forest depends only on the point of the circles. -/
theorem Core.congr (hs : SamePoint x y) (h : F.Core y) : F.Core x :=
  h.imp (fun ⟨e, he⟩ => ⟨e, hs.trans he⟩) fun ⟨e, he, h'⟩ => ⟨e, he, h'.congr hs⟩

/-- Being prohibited depends only on the point of the circles. -/
theorem Prohibited.congr (hs : SamePoint x y) (h : F.Prohibited η y) : F.Prohibited η x :=
  h.imp (fun ⟨e, he⟩ => ⟨e, he.imp (·.congr hs) (·.congr hs)⟩)
    fun ⟨e, he, h'⟩ => ⟨e, he, h'.congr hs⟩

/-- An inner point of an arc lies on no other closed arc. -/
theorem InArc.eq_of_onStretch (hg : F.InArc g x)
    (he : F.OnStretch e (F.start e) (F.stop e) x) : g = e := by
  obtain ⟨hc, n, hn⟩ := hg
  obtain ⟨hc', m, hm⟩ := he
  rcases hm.2.eq_or_lt with hlast | hlast
  · obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ F.start g + ε < x.2 + n * (2 * Real.pi) ∧
        ε < F.stop e - F.start e :=
      ⟨min (x.2 + n * (2 * Real.pi) - F.start g) (F.stop e - F.start e) / 2,
        half_pos (lt_min (sub_pos.2 hn.1) (sub_pos.2 (F.start_lt_stop e))),
        by linarith [min_le_left (x.2 + n * (2 * Real.pi) - F.start g) (F.stop e - F.start e),
          sub_pos.2 hn.1],
        by linarith [min_le_right (x.2 + n * (2 * Real.pi) - F.start g) (F.stop e - F.start e),
          F.start_lt_stop e]⟩
    exact InArc.unique (x := (x.1, x.2 - ε)) ⟨hc, n, by linarith, by linarith [hn.2]⟩
      ⟨hc', m, by linarith, by linarith⟩
  · exact (F.cover x).unique ⟨n, hc, hn.1.le, hn.2⟩ ⟨m, hc', hm.1, hlast⟩

/-- An inner point of an arc is no starting point of an arc. -/
theorem InArc.not_samePoint_start (hg : F.InArc g x) : ¬ SamePoint x (F.comp e, F.start e) :=
  fun hs => IsNode.not_inArc (x := x) ⟨e, hs⟩ g hg

/-- An inner point of an arc has no partner at a crossing. -/
theorem InArc.not_isPair (hg : F.InArc g x) : ¬ F.IsPair x y :=
  fun h => h.isNode.not_inArc g hg

/-- An inner point of a free arc is neither a node nor on the forest. -/
theorem InArc.not_core (hg : F.InArc g x) (hfree : g ∉ F.tree) : ¬ F.Core x := by
  rintro (⟨e, he⟩ | ⟨e, he, h⟩)
  · exact hg.not_samePoint_start he
  · exact hfree (hg.eq_of_onStretch h ▸ he)

/-- A point is at a node or on the forest, or inside a free arc. -/
theorem core_or_inArc (x : CirclePoint k) : F.Core x ∨ ∃ e, e ∉ F.tree ∧ F.InArc e x := by
  rcases exists_inArc_or_isNode x with ⟨e, he⟩ | h
  · by_cases ht : e ∈ F.tree
    · exact Or.inl (Or.inr ⟨e, ht, he.1, he.2.imp fun _ hn => ⟨hn.1.le, hn.2.le⟩⟩)
    · exact Or.inr ⟨e, ht, he⟩
  · exact Or.inl (Or.inl h)

/-- Nodes and points of the forest are prohibited. -/
theorem prohibited_of_core (hη : 0 ≤ η) (h : F.Core x) : F.Prohibited η x := by
  exact h.elim (fun h => IsNode.prohibited hη h) Or.inr

/-- The stretch near an end is part of the arc. -/
theorem InGerm.onStretch (hm : F.IsMargin η) (h : F.InGerm η e x) :
    F.OnStretch e (F.start e) (F.stop e) x := by
  have := hm.2 e
  rcases h with ⟨hc, n, h1, h2⟩ | ⟨hc, n, h1, h2⟩
  · exact ⟨hc, n, h1, by linarith [hm.1]⟩
  · exact ⟨hc, n, by linarith [hm.1], h2⟩

/-- Inside a free arc exactly the parameters within the margin of its ends are prohibited. -/
theorem prohibited_iff_of_mem (hm : F.IsMargin η) (hfree : g ∉ F.tree) {τ : ℝ}
    (hτ : τ ∈ Ioo (F.start g) (F.stop g)) :
    F.Prohibited η (F.comp g, τ) ↔ τ ≤ F.start g + η ∨ F.stop g - η ≤ τ := by
  constructor
  · rintro (⟨e, he⟩ | ⟨e, he, h⟩)
    · obtain rfl := (inArc_of_mem hτ).eq_of_onStretch (he.onStretch hm)
      have := hm.2 g
      rcases he with ⟨-, n, h1, h2⟩ | ⟨-, n, h1, h2⟩
      · refine Or.inl ?_
        rw [lift_eq_of_mem (F.stop_le g) hτ (τ' := τ + n * (2 * Real.pi)) (n := -n)
          ⟨h1, by linarith [hm.1]⟩ (by push_cast; ring)]
        exact h2
      · refine Or.inr ?_
        rw [lift_eq_of_mem (F.stop_le g) hτ (τ' := τ + n * (2 * Real.pi)) (n := -n)
          ⟨by linarith [hm.1], h2⟩ (by push_cast; ring)]
        exact h1
    · exact absurd ((inArc_of_mem hτ).eq_of_onStretch h ▸ he) hfree
  · rintro (h | h)
    · exact Or.inl ⟨g, Or.inl ⟨rfl, 0, by push_cast; constructor <;> linarith [hτ.1]⟩⟩
    · exact Or.inl ⟨g, Or.inr ⟨rfl, 0, by push_cast; constructor <;> linarith [hτ.2]⟩⟩

/-! ### A correction inside one arc -/

variable {E : Type*}

section

variable [AddMonoid E]

/-- The function `f` with the correction `d`, repeated along the circle of the arc, added. -/
def updateArc (F : Frame k) (g : F.Arc) (f : Fin k → ℝ → E) (d : ℝ → E) : Fin k → ℝ → E :=
  fun j t => f j t + if j = F.comp g then repeatCircle (F.start g) d t else 0

/-- Inside the arc the corrected function is the old one plus the correction. -/
theorem updateArc_of_mem (g : F.Arc) (f : Fin k → ℝ → E) (d : ℝ → E) {τ : ℝ}
    (hτ : τ ∈ Ioo (F.start g) (F.stop g)) :
    F.updateArc g f d (F.comp g) τ = f (F.comp g) τ + d τ := by
  simp [updateArc, repeatCircle_of_mem (f := d)
    (show τ ∈ Ico (F.start g) (F.start g + 2 * Real.pi) from
      ⟨hτ.1.le, hτ.2.trans_le (F.stop_le g)⟩)]

/-- Correcting a periodic function gives a periodic function. -/
theorem periodic_updateArc (g : F.Arc) {f : Fin k → ℝ → E} (d : ℝ → E)
    (hf : ∀ j, Function.Periodic (f j) (2 * Real.pi)) (j : Fin k) :
    Function.Periodic (F.updateArc g f d j) (2 * Real.pi) := fun t => by
  simp only [updateArc, hf j t, periodic_repeatCircle (F.start g) d t]

end

section

variable [NormedAddCommGroup E] {f : Fin k → ℝ → E} {d : ℝ → E} {u v : ℝ}

/-- Near a point outside the arc the corrected function is the old one. -/
theorem updateArc_eventuallyEq (hu : F.start g < u) (hv : v < F.stop g)
    (hd : ∀ t, t ∉ Icc u v → d t = 0) (hy : ¬ F.InArc g y) :
    F.updateArc g f d y.1 =ᶠ[𝓝 y.2] f y.1 := by
  by_cases hj : y.1 = F.comp g
  swap
  · exact Filter.Eventually.of_forall fun s => by simp [updateArc, hj]
  have hπ := Real.two_pi_pos
  have hR := F.stop_le g
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hπ y.2 (F.start g)
  rw [zsmul_eq_mul] at hm
  obtain ⟨lo, hlo1, hlo2⟩ : ∃ lo : ℝ, y.2 + m * (2 * Real.pi) ∈ Ioo (lo + v) (lo + u + 2 * Real.pi)
      ∧ ∃ i : ℤ, lo = i * (2 * Real.pi) := by
    rcases hm.1.eq_or_lt with h | h
    · exact ⟨(-1 : ℤ) * (2 * Real.pi), by push_cast; constructor <;> linarith, -1, rfl⟩
    · have h' : F.stop g ≤ y.2 + m * (2 * Real.pi) :=
        not_lt.1 fun h' => hy ⟨hj, m, h, h'⟩
      exact ⟨0, by constructor <;> linarith [hm.2], 0, by simp⟩
  obtain ⟨i, rfl⟩ := hlo2
  have hev : ∀ᶠ s in 𝓝 y.2, s + m * (2 * Real.pi) ∈
      Ioo (i * (2 * Real.pi) + v) (i * (2 * Real.pi) + u + 2 * Real.pi) :=
    (continuous_id.add continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hlo1)
  filter_upwards [hev] with s hs
  simp only [updateArc, if_pos hj]
  rw [repeatCircle_eq_zero hd fun n hn => ?_, add_zero]
  have h1 : ((n - m + i : ℤ) : ℝ) < 0 := by push_cast; nlinarith [hs.1, hn.2]
  have h2 : (-1 : ℝ) < ((n - m + i : ℤ) : ℝ) := by push_cast; nlinarith [hs.2, hn.1]
  have a : n - m + i < 0 := by exact_mod_cast h1
  have b : -1 < n - m + i := by exact_mod_cast h2
  omega

/-- Outside the arc the corrected function is the old one. -/
theorem updateArc_of_not_inArc (hu : F.start g < u) (hv : v < F.stop g)
    (hd : ∀ t, t ∉ Icc u v → d t = 0) (hy : ¬ F.InArc g y) :
    F.updateArc g f d y.1 y.2 = f y.1 y.2 :=
  (updateArc_eventuallyEq hu hv hd hy).eq_of_nhds

variable [NormedSpace ℝ E]

/-- A smooth family of corrections gives a smooth family. -/
theorem contDiff_updateArc_family {d : ℝ → ℝ → E} {j : Fin k} (hf : ContDiff ℝ ∞ (f j))
    (hds : ContDiff ℝ ∞ fun z : ℝ × ℝ => d z.1 z.2) (hu : F.start g < u) (huv : u ≤ v)
    (hv : v < F.stop g) (hd : ∀ s t, t ∉ Icc u v → d s t = 0) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => F.updateArc g f (d z.1) j z.2 := by
  refine (hf.comp contDiff_snd).add ?_
  by_cases hj : j = F.comp g
  · simp only [if_pos hj]
    exact contDiff_repeatCircle hds hu huv (hv.trans_le (F.stop_le g)) hd
  · simp only [if_neg hj]
    exact contDiff_const

/-- A smooth correction of a smooth function is smooth. -/
theorem contDiff_updateArc {j : Fin k} (hf : ContDiff ℝ ∞ (f j)) (hds : ContDiff ℝ ∞ d)
    (hu : F.start g < u) (huv : u ≤ v) (hv : v < F.stop g)
    (hd : ∀ t, t ∉ Icc u v → d t = 0) : ContDiff ℝ ∞ (F.updateArc g f d j) :=
  (contDiff_updateArc_family (d := fun _ => d) hf (hds.comp contDiff_snd) hu huv hv
    fun _ => hd).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))

/-- The velocity inside the arc. -/
theorem deriv_updateArc_of_mem {τ : ℝ} (hτ : τ ∈ Ioo (F.start g) (F.stop g)) :
    deriv (F.updateArc g f d (F.comp g)) τ = deriv (fun t => f (F.comp g) t + d t) τ := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht using updateArc_of_mem g f d ht

end

end Frame

end Diagram.Layout
