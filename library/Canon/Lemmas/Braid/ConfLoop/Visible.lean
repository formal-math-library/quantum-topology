import Canon.Lemmas.Braid.ConfLoop.LabelledStabilise

/-!
# The visibility form of the stabilisation of a loop of configurations

A loop of configurations of points of the half-plane is given by the radii `r` and the heights
`z` of its points over the angles of a full turn; after the turn the points come back up to a
permutation, the monodromy of the loop.

The main result, `Braid.Holonomy.lStabEquiv_of_visible`, recognises a stabilisation without
any normal form. Let `A` and `B` be two points of a loop such that `A` arrives after the turn
where `B` starts, and let a second loop have one point less: it follows `A` up to an angle `t₁`
and `B` from an angle `t₂` on. If `B` up to `t₁` and `A` from `t₂` on are visible from a point
of the axis, and if between `t₁` and `t₂` the triangle spanned by that point, `A` and `B` is not
degenerate, contains no other point of the first loop and contains the point of the second
loop, and if the points of the first loop carry labels, with the same label on `A` and `B`, then
the labelled braids of the two loops (`Braid.lbraid`) differ by one stabilisation up to conjugation.

The proof pulls `B` up to `t₂` and `A` from `t₁` on towards the point of the axis, until they are
inside all the other points, and applies the exchange form of a stabilisation
(`Braid.Holonomy.lStabEquiv_of_exchange`). Its steps keep track of the slots of the points at
the angle `0` (`Braid.SlotConj`):

* `Braid.Holonomy.slotConj_of_segment`: two loops with the same monodromy that are joined by the
  straight homotopy, the points of every intermediate configuration being distinct, have
  slot conjugate holonomies.
* `Braid.Holonomy.exists_slotConj_of_scale`: the same for a loop and the loop obtained from it
  by pulling its points towards a point of the axis by factors that depend on the point and on
  the angle.
* `Braid.Holonomy.exists_slotConj_of_pull`: two points, each of which is visible from a point of
  the axis over a part of the turn, can be pulled towards that point.
* `Braid.Holonomy.exists_slotConj_of_triangle`: a strand can be moved inside a triangle that
  contains no other point.

Two tools for the applications: a single strand can be moved along segments that contain no
other point (`Braid.Holonomy.exists_slotConj_of_move`), and a point outside a moving triangle
stays outside for a while (`Braid.exists_pos_forall_notMem_triangle`).
-/

open Set

namespace Braid

variable {m : ℕ}

/-! ### Straight homotopies -/

/-- **Two loops of configurations joined by a straight homotopy have slot conjugate holonomies.**
If two loops of configurations, continuous over a full turn, have the same monodromy `π` and the
points of every configuration on the straight segments from the first loop to the second are
distinct, the holonomies of the two loops over the full turn are slot conjugate
(`Braid.SlotConj`). -/
theorem Holonomy.slotConj_of_segment {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hr₁ : ∀ a, ContinuousOn (r₁ a) (Icc 0 (2 * Real.pi)))
    (hz₁ : ∀ a, ContinuousOn (z₁ a) (Icc 0 (2 * Real.pi)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b →
      (1 - u) * r a θ + u * r₁ a θ ≠ (1 - u) * r b θ + u * r₁ b θ ∨
        (1 - u) * z a θ + u * z₁ a θ ≠ (1 - u) * z b θ + u * z₁ b θ)
    (hπr : ∀ a, r a (2 * Real.pi) = r (π a) 0) (hπz : ∀ a, z a (2 * Real.pi) = z (π a) 0)
    (hπr₁ : ∀ a, r₁ a (2 * Real.pi) = r₁ (π a) 0)
    (hπz₁ : ∀ a, z₁ a (2 * Real.pi) = z₁ (π a) 0)
    {g g' : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g)
    (hg' : Holonomy r₁ z₁ 0 (2 * Real.pi) g') :
    SlotConj r z r₁ z₁ g g' := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- the angles are clamped to the turn, so that the family is defined and continuous everywhere
  set c : ℝ → ℝ := fun θ => (projIcc (0 : ℝ) (2 * Real.pi) hpi θ : ℝ) with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ θ, c θ ∈ Icc (0 : ℝ) (2 * Real.pi) := fun θ =>
    (projIcc (0 : ℝ) (2 * Real.pi) hpi θ).2
  have hce : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), c θ = θ := fun θ hθ => by
    simp only [hc]
    rw [projIcc_of_mem hpi hθ]
  have h0 : c 0 = 0 := hce 0 ⟨le_rfl, hpi⟩
  have h1 : c (2 * Real.pi) = 2 * Real.pi := hce _ ⟨hpi, le_rfl⟩
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (2 * Real.pi)) →
      Continuous fun p : ℝ × ℝ => f (c p.2) := fun f hf =>
    (hf.comp_continuous hcc hcm).comp continuous_snd
  have hR : ∀ a, Continuous fun p : ℝ × ℝ => (1 - p.1) * r a (c p.2) + p.1 * r₁ a (c p.2) :=
    fun a => ((continuous_const.sub continuous_fst).mul (hcont _ (hr a))).add
      (continuous_fst.mul (hcont _ (hr₁ a)))
  have hZ : ∀ a, Continuous fun p : ℝ × ℝ => (1 - p.1) * z a (c p.2) + p.1 * z₁ a (c p.2) :=
    fun a => ((continuous_const.sub continuous_fst).mul (hcont _ (hz a))).add
      (continuous_fst.mul (hcont _ (hz₁ a)))
  have key := Holonomy.slotConj_of_family (π := π)
    (R := fun u a θ => (1 - u) * r a (c θ) + u * r₁ a (c θ))
    (Z := fun u a θ => (1 - u) * z a (c θ) + u * z₁ a (c θ)) hR hZ
    (fun u hu θ hθ a b hab => by
      simp only [hce θ hθ]
      exact hinj u hu θ hθ a b hab)
    (fun u _ a => by simp only [h0, h1, hπr, hπr₁])
    (fun u _ a => by simp only [h0, h1, hπz, hπz₁])
    (hg.congr (fun a θ hθ => by simp [hce θ hθ]) fun a θ hθ => by simp [hce θ hθ])
    (hg'.congr (fun a θ hθ => by simp [hce θ hθ]) fun a θ hθ => by simp [hce θ hθ])
  exact ((SlotConj.of_eq (fun a => by simp [h0]) (fun a => by simp [h0]) g).trans key).trans
    (SlotConj.of_eq (fun a => by simp [h0]) (fun a => by simp [h0]) g')

/-- A path of configurations of distinct points that is continuous over a full turn has a
holonomy over the turn. -/
theorem exists_holonomy_of_continuousOn {r z : Fin (m + 1) → ℝ → ℝ}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hinj : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ) :
    ∃ g : BraidGroup (m + 1), Holonomy r z 0 (2 * Real.pi) g := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set c : ℝ → ℝ := fun θ => (projIcc (0 : ℝ) (2 * Real.pi) hpi θ : ℝ) with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ θ, c θ ∈ Icc (0 : ℝ) (2 * Real.pi) := fun θ =>
    (projIcc (0 : ℝ) (2 * Real.pi) hpi θ).2
  have hce : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), c θ = θ := fun θ hθ => by
    simp only [hc]
    rw [projIcc_of_mem hpi hθ]
  obtain ⟨g, hg⟩ := exists_holonomy (r := fun a θ => r a (c θ)) (z := fun a θ => z a (c θ))
    (fun a => (hr a).comp_continuous hcc hcm) (fun a => (hz a).comp_continuous hcc hcm)
    fun θ hθ a b hab => by
      simp only [hce θ hθ]
      exact hinj θ hθ a b hab
  exact ⟨g, hg.congr (fun a θ hθ => by simp [hce θ hθ]) fun a θ hθ => by simp [hce θ hθ]⟩

/-- A loop of configurations joined to a loop with a holonomy by a straight homotopy has a
holonomy, and the two holonomies are slot conjugate. -/
theorem Holonomy.exists_slotConj_of_segment {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hr₁ : ∀ a, ContinuousOn (r₁ a) (Icc 0 (2 * Real.pi)))
    (hz₁ : ∀ a, ContinuousOn (z₁ a) (Icc 0 (2 * Real.pi)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b →
      (1 - u) * r a θ + u * r₁ a θ ≠ (1 - u) * r b θ + u * r₁ b θ ∨
        (1 - u) * z a θ + u * z₁ a θ ≠ (1 - u) * z b θ + u * z₁ b θ)
    (hπr : ∀ a, r a (2 * Real.pi) = r (π a) 0) (hπz : ∀ a, z a (2 * Real.pi) = z (π a) 0)
    (hπr₁ : ∀ a, r₁ a (2 * Real.pi) = r₁ (π a) 0)
    (hπz₁ : ∀ a, z₁ a (2 * Real.pi) = z₁ (π a) 0)
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ g', Holonomy r₁ z₁ 0 (2 * Real.pi) g' ∧ SlotConj r z r₁ z₁ g g' := by
  obtain ⟨g', hg'⟩ := exists_holonomy_of_continuousOn hr₁ hz₁ fun θ hθ a b hab => by
    simpa using hinj 1 ⟨zero_le_one, le_rfl⟩ θ hθ a b hab
  exact ⟨g', hg', hg.slotConj_of_segment hr hz hr₁ hz₁ hinj hπr hπz hπr₁ hπz₁ hg'⟩

/-- **Pulling points towards a point of the axis.** Let a loop of configurations be continuous
over a full turn, and let `κ a θ ≤ 1` be factors that depend continuously on the angle and are
compatible with the monodromy. Suppose that distinct points `a`, `b` stay distinct when they are
pulled towards the point of the axis at the height `q` by any factors between `κ a θ` and `1`
and between `κ b θ` and `1`. Then the loop in which every point is pulled by its factor has a
holonomy, slot conjugate to the holonomy of the given loop. -/
theorem Holonomy.exists_slotConj_of_scale {r z κ : Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))} (q : ℝ)
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hκ : ∀ a, ContinuousOn (κ a) (Icc 0 (2 * Real.pi)))
    (hκ1 : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), κ a θ ≤ 1)
    (hinj : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → ∀ s ∈ Icc (κ a θ) 1,
      ∀ s' ∈ Icc (κ b θ) 1, s * r a θ ≠ s' * r b θ ∨ s * (z a θ - q) ≠ s' * (z b θ - q))
    (hπr : ∀ a, r a (2 * Real.pi) = r (π a) 0) (hπz : ∀ a, z a (2 * Real.pi) = z (π a) 0)
    (hπκ : ∀ a, κ a (2 * Real.pi) = κ (π a) 0)
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ g', Holonomy (fun a θ => κ a θ * r a θ) (fun a θ => q + κ a θ * (z a θ - q)) 0
      (2 * Real.pi) g' ∧
      SlotConj r z (fun a θ => κ a θ * r a θ) (fun a θ => q + κ a θ * (z a θ - q)) g g' := by
  refine Holonomy.exists_slotConj_of_segment (π := π) (r₁ := fun a θ => κ a θ * r a θ)
    (z₁ := fun a θ => q + κ a θ * (z a θ - q)) hr hz (fun a => (hκ a).mul (hr a))
    (fun a => continuousOn_const.add ((hκ a).mul ((hz a).sub continuousOn_const)))
    (fun u hu θ hθ a b hab => ?_) hπr hπz (fun a => by simp only [hπr, hπκ])
    (fun a => by simp only [hπz, hπκ]) hg
  have hs : ∀ c, 1 - u + u * κ c θ ∈ Icc (κ c θ) 1 := fun c => by
    have := hκ1 c θ hθ
    constructor <;> nlinarith [hu.1, hu.2]
  rcases hinj θ hθ a b hab _ (hs a) _ (hs b) with h | h
  · left
    intro h'
    apply h
    linarith
  · right
    intro h'
    apply h
    linarith

/-! ### Ramps -/

/-- The ramp over the interval from `u` to `v`: it vanishes up to `u`, is `1` from `v` on and is
linear between the two. -/
noncomputable def ramp (u v θ : ℝ) : ℝ :=
  max 0 (min 1 ((θ - u) / (v - u)))

/-- A ramp is continuous. -/
theorem continuous_ramp (u v : ℝ) : Continuous (ramp u v) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

/-- A ramp has nonnegative values. -/
theorem ramp_nonneg (u v θ : ℝ) : 0 ≤ ramp u v θ :=
  le_max_left _ _

/-- A ramp has values at most `1`. -/
theorem ramp_le_one (u v θ : ℝ) : ramp u v θ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- A ramp vanishes before its interval. -/
theorem ramp_of_le {u v θ : ℝ} (huv : u ≤ v) (h : θ ≤ u) : ramp u v θ = 0 := by
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-- A ramp is `1` after its interval. -/
theorem ramp_of_ge {u v θ : ℝ} (huv : u < v) (h : v ≤ θ) : ramp u v θ = 1 := by
  unfold ramp
  have h1 : 1 ≤ (θ - u) / (v - u) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-! ### Pulling two points towards the axis -/

/-- The factors by which two points are pulled towards the axis, one up to some angle and the
other one from some angle on, with three levels `c₃ < c₂ < c₁` of depth: the first factor is `1`
up to `t₁` and at most `c₂` from `T₁` on, the second factor is `c₃` up to `T₁`, at least `c₁`
from `T₂` on and `1` from `t₂` on. -/
theorem exists_push_factors {t₁ t₂ c₁ c₂ c₃ : ℝ} (ht : t₁ < t₂) (h₂₃ : c₃ < c₂)
    (h₁₂ : c₂ < c₁) (h₁ : c₁ < 1) :
    ∃ (T₁ T₂ : ℝ) (κA κB : ℝ → ℝ), t₁ < T₁ ∧ T₁ < T₂ ∧ T₂ < t₂ ∧ Continuous κA ∧
      Continuous κB ∧ (∀ θ, c₃ ≤ κA θ ∧ κA θ ≤ 1) ∧ (∀ θ, c₃ ≤ κB θ ∧ κB θ ≤ 1) ∧
      (∀ θ, θ ≤ t₁ → κA θ = 1) ∧ (∀ θ, t₂ ≤ θ → κB θ = 1) ∧ (∀ θ, t₂ ≤ θ → κA θ = c₃) ∧
      (∀ θ, θ ≤ T₁ → κB θ = c₃ ∧ c₂ ≤ κA θ) ∧
      (∀ θ, T₁ ≤ θ → θ ≤ T₂ → κA θ = c₂ ∧ κB θ ≤ c₁) ∧
      ∀ θ, T₂ ≤ θ → κA θ ≤ c₂ ∧ c₁ ≤ κB θ := by
  have hT₁ : t₁ < t₁ + (t₂ - t₁) / 3 := by linarith
  have hT₁₂ : t₁ + (t₂ - t₁) / 3 < t₁ + 2 * (t₂ - t₁) / 3 := by linarith
  have hT₂ : t₁ + 2 * (t₂ - t₁) / 3 < t₂ := by linarith
  set T₁ : ℝ := t₁ + (t₂ - t₁) / 3
  set T₂ : ℝ := t₁ + 2 * (t₂ - t₁) / 3
  have hb : ∀ u v θ, 0 ≤ ramp u v θ ∧ ramp u v θ ≤ 1 := fun u v θ =>
    ⟨ramp_nonneg u v θ, ramp_le_one u v θ⟩
  refine ⟨T₁, T₂, fun θ => 1 - (1 - c₂) * ramp t₁ T₁ θ - (c₂ - c₃) * ramp T₂ t₂ θ,
    fun θ => c₃ + (c₁ - c₃) * ramp T₁ T₂ θ + (1 - c₁) * ramp T₂ t₂ θ, hT₁, hT₁₂, hT₂,
    (continuous_const.sub (continuous_const.mul (continuous_ramp _ _))).sub
      (continuous_const.mul (continuous_ramp _ _)),
    (continuous_const.add (continuous_const.mul (continuous_ramp _ _))).add
      (continuous_const.mul (continuous_ramp _ _)), fun θ => ?_, fun θ => ?_, fun θ h => ?_,
    fun θ h => ?_, fun θ h => ?_, fun θ h => ?_, fun θ h h' => ?_, fun θ h => ?_⟩
  · obtain ⟨h1, h2⟩ := hb t₁ T₁ θ
    obtain ⟨h3, h4⟩ := hb T₂ t₂ θ
    beta_reduce
    refine ⟨?_, by nlinarith⟩
    rcases le_total θ T₂ with h | h
    · rw [ramp_of_le hT₂.le h]
      nlinarith
    · rw [ramp_of_ge hT₁ (hT₁₂.le.trans h)]
      nlinarith
  · obtain ⟨h1, h2⟩ := hb T₁ T₂ θ
    obtain ⟨h3, h4⟩ := hb T₂ t₂ θ
    beta_reduce
    constructor <;> nlinarith
  · simp only
    rw [ramp_of_le hT₁.le h, ramp_of_le hT₂.le (h.trans (hT₁.le.trans hT₁₂.le))]
    ring
  · simp only
    rw [ramp_of_ge hT₁₂ (hT₂.le.trans h), ramp_of_ge hT₂ h]
    ring
  · simp only
    rw [ramp_of_ge hT₁ ((hT₁₂.le.trans hT₂.le).trans h), ramp_of_ge hT₂ h]
    ring
  · obtain ⟨h1, h2⟩ := hb t₁ T₁ θ
    simp only
    rw [ramp_of_le hT₁₂.le h, ramp_of_le hT₂.le (h.trans hT₁₂.le)]
    constructor
    · ring
    · nlinarith
  · obtain ⟨h1, h2⟩ := hb T₁ T₂ θ
    simp only
    rw [ramp_of_ge hT₁ h, ramp_of_le hT₂.le h']
    constructor
    · ring
    · nlinarith
  · obtain ⟨h1, h2⟩ := hb T₂ t₂ θ
    simp only
    rw [ramp_of_ge hT₁ (hT₁₂.le.trans h), ramp_of_ge hT₁₂ h]
    constructor <;> nlinarith

/-- **Pulling two points towards a point of the axis.** Let `A` and `B` be two points of a loop
of configurations, `B` the point that follows `A` after a full turn. Suppose that up to the
angle `t₁` no other point lies on the segment from the axis point `(0, q)` to `B`, that from the
angle `t₂` on no other point lies on the segment from the axis point to `A`, and that between
`t₁` and `t₂` the points `A` and `B` are not on one ray from the axis point and no other point
lies in the triangle spanned by the axis point, `A` and `B`. Let `κ` be positive factors, at
most `1`, that are `1` for the other points, for `A` up to `t₁` and for `B` from `t₂` on. Then
the loop in which every point is pulled towards the axis point by its factor has a holonomy,
slot conjugate to the holonomy of the given loop. -/
theorem Holonomy.exists_slotConj_of_pull {r z κ : Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))} {A B : Fin (m + 1)} {q t₁ t₂ : ℝ}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hπr : ∀ a, r a (2 * Real.pi) = r (π a) 0) (hπz : ∀ a, z a (2 * Real.pi) = z (π a) 0)
    (hAB : π A = B) (hne : A ≠ B) (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ 2 * Real.pi)
    (hVB : ∀ θ ∈ Icc 0 t₁, ∀ x, x ≠ B → ∀ s ∈ Ioc (0 : ℝ) 1,
      ¬(r x θ = s * r B θ ∧ z x θ - q = s * (z B θ - q)))
    (hVA : ∀ θ ∈ Icc t₂ (2 * Real.pi), ∀ x, x ≠ A → ∀ s ∈ Ioc (0 : ℝ) 1,
      ¬(r x θ = s * r A θ ∧ z x θ - q = s * (z A θ - q)))
    (hN : ∀ θ ∈ Icc t₁ t₂, (z A θ - q) * r B θ ≠ (z B θ - q) * r A θ)
    (hfree : ∀ θ ∈ Icc t₁ t₂, ∀ x, x ≠ A → x ≠ B → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a + b + c = 1 → ¬(r x θ = a * r A θ + b * r B θ ∧ z x θ = a * z A θ + b * z B θ + c * q))
    (hκc : ∀ a, ContinuousOn (κ a) (Icc 0 (2 * Real.pi)))
    (hκpos : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < κ a θ)
    (hκle : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), κ a θ ≤ 1)
    (hκo : ∀ x, x ≠ A → x ≠ B → ∀ θ ∈ Icc 0 (2 * Real.pi), κ x θ = 1)
    (hκA : ∀ θ ∈ Icc 0 t₁, κ A θ = 1) (hκB : ∀ θ ∈ Icc t₂ (2 * Real.pi), κ B θ = 1)
    (hκAB : κ A (2 * Real.pi) = κ B 0)
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ g₁, Holonomy (fun a θ => κ a θ * r a θ) (fun a θ => q + κ a θ * (z a θ - q)) 0
      (2 * Real.pi) g₁ ∧
      SlotConj r z (fun a θ => κ a θ * r a θ) (fun a θ => q + κ a θ * (z a θ - q)) g g₁ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hpimem : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨hpi.le, le_rfl⟩
  have hdist : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ :=
    fun θ hθ a b hab => hg.ne_or_ne hθ hab
  have hπκ : ∀ a, κ a (2 * Real.pi) = κ (π a) 0 := fun a => by
    by_cases haA : a = A
    · rw [haA, hAB, hκAB]
    · have hπB : π a ≠ B := fun h => haA (π.injective (h.trans hAB.symm))
      have h1 : κ a (2 * Real.pi) = 1 := by
        by_cases haB : a = B
        · rw [haB, hκB _ ⟨ht₂, le_rfl⟩]
        · rw [hκo a haA haB _ hpimem]
      rw [h1]
      by_cases hπA : π a = A
      · rw [hπA, hκA 0 ⟨le_rfl, ht₁⟩]
      · rw [hκo _ hπA hπB _ h0mem]
  -- the point `B` pulled towards the axis point does not meet another point
  have K1 : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ x, x ≠ A → x ≠ B → ∀ s ∈ Icc (κ B θ) 1,
      ¬(r x θ = s * r B θ ∧ z x θ - q = s * (z B θ - q)) := by
    intro θ hθ x hxA hxB s hs hcon
    have hs0 : 0 < s := (hκpos B θ hθ).trans_le hs.1
    rcases le_total θ t₁ with h | h
    · exact hVB θ ⟨hθ.1, h⟩ x hxB s ⟨hs0, hs.2⟩ hcon
    · rcases le_total θ t₂ with h' | h'
      · exact hfree θ ⟨h, h'⟩ x hxA hxB 0 s (1 - s) le_rfl hs0.le (by linarith [hs.2]) (by ring)
          ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      · have hs1 : s = 1 := le_antisymm hs.2 (by
          rw [← hκB θ ⟨h', hθ.2⟩]
          exact hs.1)
        rw [hs1] at hcon
        rcases hdist θ hθ x B hxB with h1 | h1
        · exact h1 (by linarith [hcon.1])
        · exact h1 (by linarith [hcon.2])
  -- nor does the point `A`
  have K2 : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ x, x ≠ A → x ≠ B → ∀ s ∈ Icc (κ A θ) 1,
      ¬(r x θ = s * r A θ ∧ z x θ - q = s * (z A θ - q)) := by
    intro θ hθ x hxA hxB s hs hcon
    have hs0 : 0 < s := (hκpos A θ hθ).trans_le hs.1
    rcases le_total θ t₁ with h | h
    · have hs1 : s = 1 := le_antisymm hs.2 (by
        rw [← hκA θ ⟨hθ.1, h⟩]
        exact hs.1)
      rw [hs1] at hcon
      rcases hdist θ hθ x A hxA with h1 | h1
      · exact h1 (by linarith [hcon.1])
      · exact h1 (by linarith [hcon.2])
    · rcases le_total θ t₂ with h' | h'
      · exact hfree θ ⟨h, h'⟩ x hxA hxB s 0 (1 - s) hs0.le le_rfl (by linarith [hs.2]) (by ring)
          ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      · exact hVA θ ⟨h', hθ.2⟩ x hxA s ⟨hs0, hs.2⟩ hcon
  -- and the two pulled points do not meet each other
  have K3 : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ Icc (κ A θ) 1, ∀ s' ∈ Icc (κ B θ) 1,
      ¬(s * r A θ = s' * r B θ ∧ s * (z A θ - q) = s' * (z B θ - q)) := by
    intro θ hθ s hs s' hs' hcon
    have hs0 : 0 < s := (hκpos A θ hθ).trans_le hs.1
    have hs0' : 0 < s' := (hκpos B θ hθ).trans_le hs'.1
    rcases le_total θ t₁ with h | h
    · have hs1 : s = 1 := le_antisymm hs.2 (by
        rw [← hκA θ ⟨hθ.1, h⟩]
        exact hs.1)
      rw [hs1] at hcon
      exact hVB θ ⟨hθ.1, h⟩ A hne s' ⟨hs0', hs'.2⟩
        ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    · rcases le_total θ t₂ with h' | h'
      · apply hN θ ⟨h, h'⟩
        have h1 : (z A θ - q) * r B θ * (s * s') = (z B θ - q) * r A θ * (s * s') := by
          linear_combination (s' * r B θ) * hcon.2 - (s' * (z B θ - q)) * hcon.1
        exact mul_right_cancel₀ (mul_pos hs0 hs0').ne' h1
      · have hs1 : s' = 1 := le_antisymm hs'.2 (by
          rw [← hκB θ ⟨h', hθ.2⟩]
          exact hs'.1)
        rw [hs1] at hcon
        exact hVA θ ⟨h', hθ.2⟩ B hne.symm s ⟨hs0, hs.2⟩
          ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  refine Holonomy.exists_slotConj_of_scale (π := π) (κ := κ) q hr hz hκc hκle
    (fun θ hθ a b hab s hs s' hs' => ?_) hπr hπz hπκ hg
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have hone : ∀ x, x ≠ A → x ≠ B → ∀ σ ∈ Icc (κ x θ) 1, σ = 1 := fun x hxA hxB σ hσ =>
    le_antisymm hσ.2 (by
      rw [← hκo x hxA hxB θ hθ]
      exact hσ.1)
  by_cases haA : a = A
  · rw [haA] at hs hcon hab
    by_cases hbB : b = B
    · rw [hbB] at hs' hcon
      exact K3 θ hθ s hs s' hs' hcon
    · have hbA : b ≠ A := fun h => hab h.symm
      rw [hone b hbA hbB s' hs'] at hcon
      exact K2 θ hθ b hbA hbB s hs ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  · by_cases haB : a = B
    · rw [haB] at hs hcon hab
      by_cases hbA : b = A
      · rw [hbA] at hs' hcon
        exact K3 θ hθ s' hs' s hs ⟨hcon.1.symm, hcon.2.symm⟩
      · have hbB : b ≠ B := fun h => hab h.symm
        rw [hone b hbA hbB s' hs'] at hcon
        exact K1 θ hθ b hbA hbB s hs ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    · rw [hone a haA haB s hs] at hcon
      by_cases hbA : b = A
      · rw [hbA] at hs' hcon
        exact K2 θ hθ a haA haB s' hs' ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      · by_cases hbB : b = B
        · rw [hbB] at hs' hcon
          exact K1 θ hθ a haA haB s' hs' ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
        · rw [hone b hbA hbB s' hs'] at hcon
          rcases hdist θ hθ a b hab with h1 | h1
          · exact h1 (by linarith [hcon.1])
          · exact h1 (by linarith [hcon.2])

/-- **Two merged strands in a free triangle.** Let `r`, `z` be a loop of configurations and let
`r'`, `z'` be a loop with one point less, whose points other than `k₀` are the points of the
first loop other than `A` and `B`, numbered by `e`, and whose point `k₀` is `A` up to the angle
`t₁`, is `B` from the angle `t₂` on and lies between `t₁` and `t₂` in the triangle spanned by
the axis point `(0, q)`, `A` and `B`, which contains no other point of the first loop. If a
second loop `rh`, `zh` differs from `r'`, `z'` only in the path of the point `k₀` between `t₁`
and `t₂`, which also stays in that triangle, it has a holonomy, slot conjugate to the holonomy of
`r'`, `z'`. -/
theorem Holonomy.exists_slotConj_of_triangle {r z : Fin (m + 2) → ℝ → ℝ}
    {r' z' rh zh : Fin (m + 1) → ℝ → ℝ} {π' : Equiv.Perm (Fin (m + 1))}
    {e : Fin (m + 1) → Fin (m + 2)} {A B : Fin (m + 2)} {k₀ : Fin (m + 1)} {q t₁ t₂ : ℝ}
    (hr' : ∀ j, ContinuousOn (r' j) (Icc 0 (2 * Real.pi)))
    (hz' : ∀ j, ContinuousOn (z' j) (Icc 0 (2 * Real.pi)))
    (hrh : ∀ j, ContinuousOn (rh j) (Icc 0 (2 * Real.pi)))
    (hzh : ∀ j, ContinuousOn (zh j) (Icc 0 (2 * Real.pi)))
    (hπr' : ∀ j, r' j (2 * Real.pi) = r' (π' j) 0)
    (hπz' : ∀ j, z' j (2 * Real.pi) = z' (π' j) 0)
    (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ 2 * Real.pi)
    (he : Function.Injective e) (heB : ∀ j, e j ≠ B) (hek : e k₀ = A)
    (hother : ∀ j, j ≠ k₀ → ∀ θ ∈ Icc 0 (2 * Real.pi),
      r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ)
    (hmid : ∀ θ ∈ Icc t₁ t₂, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      r' k₀ θ = a * r A θ + b * r B θ ∧ z' k₀ θ = a * z A θ + b * z B θ + c * q)
    (hfree : ∀ θ ∈ Icc t₁ t₂, ∀ x, x ≠ A → x ≠ B → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a + b + c = 1 → ¬(r x θ = a * r A θ + b * r B θ ∧ z x θ = a * z A θ + b * z B θ + c * q))
    (hho : ∀ j, j ≠ k₀ → ∀ θ ∈ Icc 0 (2 * Real.pi), rh j θ = r' j θ ∧ zh j θ = z' j θ)
    (hleft : ∀ θ ∈ Icc 0 t₁, rh k₀ θ = r' k₀ θ ∧ zh k₀ θ = z' k₀ θ)
    (hright : ∀ θ ∈ Icc t₂ (2 * Real.pi), rh k₀ θ = r' k₀ θ ∧ zh k₀ θ = z' k₀ θ)
    (hhmid : ∀ θ ∈ Icc t₁ t₂, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      rh k₀ θ = a * r A θ + b * r B θ ∧ zh k₀ θ = a * z A θ + b * z B θ + c * q)
    {g : BraidGroup (m + 1)} (hg : Holonomy r' z' 0 (2 * Real.pi) g) :
    ∃ gh, Holonomy rh zh 0 (2 * Real.pi) gh ∧ SlotConj r' z' rh zh g gh := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hpimem : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨hpi.le, le_rfl⟩
  have hdist' : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r' a θ ≠ r' b θ ∨ z' a θ ≠ z' b θ :=
    fun θ hθ a b hab => hg.ne_or_ne hθ hab
  have hends : ∀ j, (rh j 0 = r' j 0 ∧ zh j 0 = z' j 0) ∧
      rh j (2 * Real.pi) = r' j (2 * Real.pi) ∧ zh j (2 * Real.pi) = z' j (2 * Real.pi) :=
    fun j => by
      by_cases hj : j = k₀
      · rw [hj]
        exact ⟨hleft 0 ⟨le_rfl, ht₁⟩, hright _ ⟨ht₂, le_rfl⟩⟩
      · exact ⟨hho j hj 0 h0mem, hho j hj _ hpimem⟩
  -- the strand `k₀` stays away from the other strands during the straight homotopy
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ j, j ≠ k₀ →
      ¬((1 - u) * r' k₀ θ + u * rh k₀ θ = r' j θ ∧
        (1 - u) * z' k₀ θ + u * zh k₀ θ = z' j θ) := by
    intro u hu θ hθ j hj hcon
    have hejA : e j ≠ A := fun h => hj (he (h.trans hek.symm))
    rcases le_total θ t₁ with h | h
    · rw [(hleft θ ⟨hθ.1, h⟩).1, (hleft θ ⟨hθ.1, h⟩).2] at hcon
      rcases hdist' θ hθ k₀ j (Ne.symm hj) with h1 | h1
      · exact h1 (by linarith [hcon.1])
      · exact h1 (by linarith [hcon.2])
    · rcases le_total θ t₂ with h' | h'
      · obtain ⟨a, b, c, ha, hb, hc, habc, hra, hza⟩ := hmid θ ⟨h, h'⟩
        obtain ⟨a', b', c', ha', hb', hc', habc', hra', hza'⟩ := hhmid θ ⟨h, h'⟩
        have hu0 := hu.1
        have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
        refine hfree θ ⟨h, h'⟩ (e j) hejA (heB j) ((1 - u) * a + u * a') ((1 - u) * b + u * b')
          ((1 - u) * c + u * c') (add_nonneg (mul_nonneg hu1 ha) (mul_nonneg hu0 ha'))
          (add_nonneg (mul_nonneg hu1 hb) (mul_nonneg hu0 hb'))
          (add_nonneg (mul_nonneg hu1 hc) (mul_nonneg hu0 hc')) ?_ ⟨?_, ?_⟩
        · linear_combination (1 - u) * habc + u * habc'
        · rw [← (hother j hj θ hθ).1, ← hcon.1, hra, hra']
          ring
        · rw [← (hother j hj θ hθ).2, ← hcon.2, hza, hza']
          ring
      · rw [(hright θ ⟨h', hθ.2⟩).1, (hright θ ⟨h', hθ.2⟩).2] at hcon
        rcases hdist' θ hθ k₀ j (Ne.symm hj) with h1 | h1
        · exact h1 (by linarith [hcon.1])
        · exact h1 (by linarith [hcon.2])
  refine Holonomy.exists_slotConj_of_segment (π := π') hr' hz' hrh hzh
    (fun u hu θ hθ j j' hjj' => ?_) hπr' hπz'
    (fun j => by rw [(hends j).2.1, hπr', (hends (π' j)).1.1])
    (fun j => by rw [(hends j).2.2, hπz', (hends (π' j)).1.2]) hg
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  by_cases hj : j = k₀
  · have hj' : j' ≠ k₀ := fun h => hjj' (hj.trans h.symm)
    rw [hj, (hho j' hj' θ hθ).1, (hho j' hj' θ hθ).2] at hcon
    exact hk u hu θ hθ j' hj' ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  · by_cases hj' : j' = k₀
    · rw [hj', (hho j hj θ hθ).1, (hho j hj θ hθ).2] at hcon
      exact hk u hu θ hθ j hj ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    · rw [(hho j hj θ hθ).1, (hho j hj θ hθ).2, (hho j' hj' θ hθ).1, (hho j' hj' θ hθ).2] at hcon
      rcases hdist' θ hθ j j' hjj' with h1 | h1
      · exact h1 (by linarith [hcon.1])
      · exact h1 (by linarith [hcon.2])

/-- **The factors that bring two pulled points into the position of an exchange.** Let `rA` and
`rB` be the radii of two points over a full turn, between the bounds `ρ` and `R`. There are
factors `κA` and `κB` between `0` and `1`, the first one being `1` up to `t₁` and the second one
from `t₂` on, and angles `t₁ < T₁ < T₂ < t₂` such that for the pulled radii `κA θ * rA θ` and
`κB θ * rB θ` the following holds: up to `T₁` the second one is smaller than the first one and
than `ρ`, between `T₁` and `T₂` both are smaller than `ρ`, and from `T₂` on the first one is
smaller than the second one and than `ρ`. -/
theorem exists_pull_factors {rA rB : ℝ → ℝ} {t₁ t₂ ρ R : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (ht₂ : t₂ ≤ 2 * Real.pi) (hρ : 0 < ρ)
    (hA : ∀ θ ∈ Icc 0 (2 * Real.pi), ρ ≤ rA θ ∧ rA θ ≤ R)
    (hB : ∀ θ ∈ Icc 0 (2 * Real.pi), ρ ≤ rB θ ∧ rB θ ≤ R) :
    ∃ (T₁ T₂ : ℝ) (κA κB : ℝ → ℝ), t₁ < T₁ ∧ T₁ < T₂ ∧ T₂ < t₂ ∧ Continuous κA ∧
      Continuous κB ∧ (∀ θ, 0 < κA θ ∧ κA θ ≤ 1) ∧ (∀ θ, 0 < κB θ ∧ κB θ ≤ 1) ∧
      (∀ θ, θ ≤ t₁ → κA θ = 1) ∧ (∀ θ, t₂ ≤ θ → κB θ = 1) ∧ κA (2 * Real.pi) = κB 0 ∧
      (∀ θ ∈ Icc 0 T₁, κB θ * rB θ < κA θ * rA θ ∧ κB θ * rB θ < ρ) ∧
      (∀ θ ∈ Icc T₁ T₂, κA θ * rA θ < ρ ∧ κB θ * rB θ < ρ) ∧
      ∀ θ ∈ Icc T₂ (2 * Real.pi), κA θ * rA θ < κB θ * rB θ ∧ κA θ * rA θ < ρ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hρR : ρ ≤ R := (hA 0 h0mem).1.trans (hA 0 h0mem).2
  have hRpos : 0 < R := hρ.trans_le hρR
  obtain ⟨μ, hμ, hμ1, hμR⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ * R = ρ :=
    ⟨ρ / R, div_pos hρ hRpos, (div_le_one hRpos).2 hρR, div_mul_cancel₀ ρ hRpos.ne'⟩
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hμ3 : 0 < μ ^ 3 := by positivity
  have hμR1 : 0 < μ * R := by positivity
  have hμR2 : 0 < μ ^ 2 * R := by positivity
  have hμR3 : 0 < μ ^ 3 * R := by positivity
  obtain ⟨T₁, T₂, κA, κB, hT₁, hT₁₂, hT₂, hκAc, hκBc, hκAb, hκBb, hκA0, hκB1, hκA1, hreg1,
    hreg2, hreg3⟩ := exists_push_factors (c₁ := μ / 2) (c₂ := μ ^ 2 / 4) (c₃ := μ ^ 3 / 8) ht
      (by nlinarith) (by nlinarith) (by linarith)
  have hκApos : ∀ θ, 0 < κA θ := fun θ => lt_of_lt_of_le (by positivity) (hκAb θ).1
  have hκBpos : ∀ θ, 0 < κB θ := fun θ => lt_of_lt_of_le (by positivity) (hκBb θ).1
  have h0T₁ : 0 ≤ T₁ := ht₁.trans hT₁.le
  have hT₂pi : T₂ ≤ 2 * Real.pi := hT₂.le.trans ht₂
  refine ⟨T₁, T₂, κA, κB, hT₁, hT₁₂, hT₂, hκAc, hκBc, fun θ => ⟨hκApos θ, (hκAb θ).2⟩,
    fun θ => ⟨hκBpos θ, (hκBb θ).2⟩, hκA0, hκB1, ?_, fun θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ => ?_⟩
  · rw [hκA1 _ ht₂, (hreg1 0 h0T₁).1]
  · have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.trans (hT₁₂.le.trans hT₂pi)⟩
    obtain ⟨h1, h2⟩ := hreg1 θ hθ.2
    have h3 : κB θ * rB θ ≤ μ ^ 3 / 8 * R := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hB θ hθ').2 (by positivity)
    have h4 : μ ^ 2 / 4 * ρ ≤ κA θ * rA θ :=
      mul_le_mul h2 (hA θ hθ').1 hρ.le (hκApos θ).le
    have h5 : μ ^ 3 / 8 * R < μ ^ 2 / 4 * ρ := by
      rw [← hμR]
      nlinarith
    have h6 : μ ^ 3 / 8 * R < ρ := by
      rw [← hμR]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨h0T₁.trans hθ.1, hθ.2.trans hT₂pi⟩
    obtain ⟨h1, h2⟩ := hreg2 θ hθ.1 hθ.2
    have h3 : κA θ * rA θ ≤ μ ^ 2 / 4 * R := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hA θ hθ').2 (by positivity)
    have h4 : κB θ * rB θ ≤ μ / 2 * R :=
      mul_le_mul h2 (hB θ hθ').2 (hρ.le.trans (hB θ hθ').1) (by positivity)
    have h6 : μ ^ 2 / 4 * R < ρ := by
      rw [← hμR]
      nlinarith
    have h7 : μ / 2 * R < ρ := by
      rw [← hμR]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨(h0T₁.trans hT₁₂.le).trans hθ.1, hθ.2⟩
    obtain ⟨h1, h2⟩ := hreg3 θ hθ.1
    have h3 : κA θ * rA θ ≤ μ ^ 2 / 4 * R :=
      mul_le_mul h1 (hA θ hθ').2 (hρ.le.trans (hA θ hθ').1) (by positivity)
    have h4 : μ / 2 * ρ ≤ κB θ * rB θ :=
      mul_le_mul h2 (hB θ hθ').1 hρ.le (hκBpos θ).le
    have h5 : μ ^ 2 / 4 * R < μ / 2 * ρ := by
      rw [← hμR]
      nlinarith
    have h6 : μ ^ 2 / 4 * R < ρ := by
      rw [← hμR]
      nlinarith
    exact ⟨by linarith, by linarith⟩

/-! ### The visibility form of a stabilisation -/

/-- **The monodromy of a loop.** If after a full turn every point of a path of configurations
with a holonomy arrives at the place at which some point has started, there is a permutation of
the points, the monodromy, such that every point `a` arrives where the point `π a` has
started. -/
theorem Holonomy.exists_monodromy {r z : Fin (m + 1) → ℝ → ℝ} {g : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g)
    (hloop : ∀ a, ∃ b, r a (2 * Real.pi) = r b 0 ∧ z a (2 * Real.pi) = z b 0) :
    ∃ π : Equiv.Perm (Fin (m + 1)), (∀ a, r a (2 * Real.pi) = r (π a) 0) ∧
      ∀ a, z a (2 * Real.pi) = z (π a) 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  choose f hf using hloop
  have hinj : Function.Injective f := by
    intro a a' haa'
    by_contra hne
    rcases hg.ne_or_ne ⟨hpi, le_rfl⟩ hne with h1 | h1
    · exact h1 (by rw [(hf a).1, (hf a').1, haa'])
    · exact h1 (by rw [(hf a).2, (hf a').2, haa'])
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩,
    fun a => (hf a).1, fun a => (hf a).2⟩

/-- **The visibility form of a stabilisation, with labels.** Let `r`, `z` be a loop of
configurations of `m + 2` points, continuous over a full turn, with positive radii, and let `A`
and `B` be two different points of it such that `A` arrives after the turn where `B` starts. Let
`(0, q)` be a point of the axis and `0 < t₁ < t₂ < 2π`. Suppose that up to the angle `t₁` no
other point of the configuration lies on the segment from the axis point to `B`, that from the
angle `t₂` on no other point lies on the segment from the axis point to `A`, and that between
`t₁` and `t₂` the points `A` and `B` are not on one ray from the axis point and no other point
lies in the triangle spanned by the axis point, `A` and `B`. Let `r'`, `z'` be a loop of `m + 1`
points whose points other than `k₀` are the points of the first loop other than `A` and `B`,
numbered by `e`, and whose point `k₀` is `A` up to `t₁`, is `B` from `t₂` on, and stays in that
triangle between `t₁` and `t₂`. Then, if the points of the first loop carry labels with the same
label on `A` and `B`, the labelled braids of the two loops (`Braid.lbraid`), the second loop
being labelled through `e`, differ by one stabilisation up to conjugation: the first loop is a
labelled stabilisation of the second. The stabilisation is positive, that is, the exponent sum
grows by one, when `A` is lower than `B` as seen from the axis point between `t₁` and `t₂`, and
negative when it is higher. -/
theorem Holonomy.lStabEquiv_of_visible {r z : Fin (m + 2) → ℝ → ℝ}
    {r' z' : Fin (m + 1) → ℝ → ℝ} {e : Fin (m + 1) → Fin (m + 2)} {A B : Fin (m + 2)}
    {k₀ : Fin (m + 1)} {q t₁ t₂ : ℝ}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hr' : ∀ j, ContinuousOn (r' j) (Icc 0 (2 * Real.pi)))
    (hz' : ∀ j, ContinuousOn (z' j) (Icc 0 (2 * Real.pi)))
    (hpos : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < r a θ)
    (hloop : ∀ a, ∃ b, r a (2 * Real.pi) = r b 0 ∧ z a (2 * Real.pi) = z b 0)
    (hloop' : ∀ j, ∃ i, r' j (2 * Real.pi) = r' i 0 ∧ z' j (2 * Real.pi) = z' i 0)
    (hAB : r A (2 * Real.pi) = r B 0 ∧ z A (2 * Real.pi) = z B 0) (hne : A ≠ B)
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (ht₂ : t₂ < 2 * Real.pi)
    (hVB : ∀ θ ∈ Icc 0 t₁, ∀ x, x ≠ B → ∀ s ∈ Ioc (0 : ℝ) 1,
      ¬(r x θ = s * r B θ ∧ z x θ - q = s * (z B θ - q)))
    (hVA : ∀ θ ∈ Icc t₂ (2 * Real.pi), ∀ x, x ≠ A → ∀ s ∈ Ioc (0 : ℝ) 1,
      ¬(r x θ = s * r A θ ∧ z x θ - q = s * (z A θ - q)))
    (hN : ∀ θ ∈ Icc t₁ t₂, (z A θ - q) * r B θ ≠ (z B θ - q) * r A θ)
    (he : Function.Injective e) (heB : ∀ j, e j ≠ B) (hek : e k₀ = A)
    (hother : ∀ j, j ≠ k₀ → ∀ θ ∈ Icc 0 (2 * Real.pi),
      r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ)
    (hbefore : ∀ θ ∈ Icc 0 t₁, r' k₀ θ = r A θ ∧ z' k₀ θ = z A θ)
    (hafter : ∀ θ ∈ Icc t₂ (2 * Real.pi), r' k₀ θ = r B θ ∧ z' k₀ θ = z B θ)
    (hmid : ∀ θ ∈ Icc t₁ t₂, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      r' k₀ θ = a * r A θ + b * r B θ ∧ z' k₀ θ = a * z A θ + b * z B θ + c * q)
    (hfree : ∀ θ ∈ Icc t₁ t₂, ∀ x, x ≠ A → x ≠ B → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a + b + c = 1 → ¬(r x θ = a * r A θ + b * r B θ ∧ z x θ = a * z A θ + b * z B θ + c * q))
    {g' : BraidGroup (m + 2)} {g : BraidGroup (m + 1)}
    (hg' : Holonomy r z 0 (2 * Real.pi) g') (hg : Holonomy r' z' 0 (2 * Real.pi) g)
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L A = L B) :
    LStabEquiv (lbraid r z 0 g' L) (lbraid r' z' 0 g (L ∘ e)) ∧
      ((∀ θ ∈ Icc t₁ t₂, (z A θ - q) * r B θ < (z B θ - q) * r A θ) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g') =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g) + 1) ∧
      ((∀ θ ∈ Icc t₁ t₂, (z B θ - q) * r A θ < (z A θ - q) * r B θ) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g') =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g) - 1) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hsub : Icc t₁ t₂ ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc ht₁.le ht₂.le
  -- the monodromies of the two loops
  obtain ⟨π, hπr, hπz⟩ := hg'.exists_monodromy hloop
  obtain ⟨π', hπr', hπz'⟩ := hg.exists_monodromy hloop'
  have hAB : π A = B := by
    by_contra hcon
    rcases hg'.ne_or_ne h0mem hcon with h1 | h1
    · exact h1 (by rw [← hπr, hAB.1])
    · exact h1 (by rw [← hπz, hAB.2])
  -- a lower bound of all the radii and an upper bound of the radii of `A` and `B`
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), ρ ≤ r a θ := by
    have h1 : ∀ a, ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Icc 0 (2 * Real.pi), c ≤ r a θ := fun a => by
      obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpi.le) (hr a)
      exact ⟨r a θ₀, hpos a θ₀ hθ₀, fun θ hθ => hmin hθ⟩
    choose c hc hcle using h1
    obtain ⟨ρ, hρ, hρc⟩ := exists_pos_le_of_finite c hc
    exact ⟨ρ, hρ, fun a θ hθ => (hρc a).trans (hcle a θ hθ)⟩
  obtain ⟨R, hRA, hRB⟩ : ∃ R : ℝ, (∀ θ ∈ Icc 0 (2 * Real.pi), r A θ ≤ R) ∧
      ∀ θ ∈ Icc 0 (2 * Real.pi), r B θ ≤ R := by
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image (hr A)
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image (hr B)
    exact ⟨max R₁ R₂, fun θ hθ => (hR₁ (mem_image_of_mem _ hθ)).trans (le_max_left _ _),
      fun θ hθ => (hR₂ (mem_image_of_mem _ hθ)).trans (le_max_right _ _)⟩
  -- the factors of the two pushes
  obtain ⟨T₁, T₂, κA, κB, hT₁, hT₁₂, hT₂, hκAc, hκBc, hκAb, hκBb, hκA0, hκB1, hκAB, hreg1,
    hreg2, hreg3⟩ := exists_pull_factors (rA := r A) (rB := r B) ht₁.le ht ht₂.le hρ
      (fun θ hθ => ⟨hρle A θ hθ, hRA θ hθ⟩) (fun θ hθ => ⟨hρle B θ hθ, hRB θ hθ⟩)
  have hκApos : ∀ θ, 0 < κA θ := fun θ => (hκAb θ).1
  have hκBpos : ∀ θ, 0 < κB θ := fun θ => (hκBb θ).1
  -- between `t₁` and `t₂` the point `A` stays on one side of the ray through `B`
  have hsign : (∀ θ ∈ Icc t₁ t₂, (z A θ - q) * r B θ < (z B θ - q) * r A θ) ∨
      ∀ θ ∈ Icc t₁ t₂, (z B θ - q) * r A θ < (z A θ - q) * r B θ := by
    have hD : ContinuousOn (fun θ => (z A θ - q) * r B θ - (z B θ - q) * r A θ) (Icc t₁ t₂) :=
      ((((hz A).sub continuousOn_const).mul (hr B)).sub
        (((hz B).sub continuousOn_const).mul (hr A))).mono hsub
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [not_forall, not_lt] at h1 h2
    obtain ⟨θ₁, hθ₁, h1⟩ := h1
    obtain ⟨θ₂, hθ₂, h2⟩ := h2
    have hsub' : uIcc θ₁ θ₂ ⊆ Icc t₁ t₂ := uIcc_subset_Icc hθ₁ hθ₂
    have h0 : (0 : ℝ) ∈ uIcc ((z A θ₁ - q) * r B θ₁ - (z B θ₁ - q) * r A θ₁)
        ((z A θ₂ - q) * r B θ₂ - (z B θ₂ - q) * r A θ₂) := by
      rw [mem_uIcc]
      right
      constructor <;> linarith
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_uIcc (hD.mono hsub') h0
    exact hN θ (hsub' hθ) (by
      simp only at hθ0
      linarith)
  -- the factor of every point
  set κ : Fin (m + 2) → ℝ → ℝ := fun x θ => if x = A then κA θ else if x = B then κB θ else 1
    with hκdef
  have hκA : ∀ θ, κ A θ = κA θ := fun θ => by simp [hκdef]
  have hκB : ∀ θ, κ B θ = κB θ := fun θ => by simp [hκdef, hne.symm]
  have hκo : ∀ x, x ≠ A → x ≠ B → ∀ θ, κ x θ = 1 := fun x hxA hxB θ => by
    simp [hκdef, hxA, hxB]
  have hκc : ∀ a, Continuous (κ a) := fun a => by
    by_cases haA : a = A
    · have h1 : κ a = κA := by
        funext θ
        rw [haA, hκA]
      rw [h1]
      exact hκAc
    · by_cases haB : a = B
      · have h1 : κ a = κB := by
          funext θ
          rw [haB, hκB]
        rw [h1]
        exact hκBc
      · have h1 : κ a = fun _ => 1 := by
          funext θ
          rw [hκo a haA haB]
        rw [h1]
        exact continuous_const
  have hκb : ∀ a θ, 0 < κ a θ ∧ κ a θ ≤ 1 := fun a θ => by
    by_cases haA : a = A
    · rw [haA, hκA]
      exact ⟨hκApos θ, (hκAb θ).2⟩
    · by_cases haB : a = B
      · rw [haB, hκB]
        exact ⟨hκBpos θ, (hκBb θ).2⟩
      · rw [hκo a haA haB]
        exact ⟨one_pos, le_rfl⟩
  -- the loop with the two points pulled towards the axis
  obtain ⟨g₁, hg₁, hconj₁⟩ := Holonomy.exists_slotConj_of_pull (κ := κ) hr hz hπr hπz hAB hne
    ht₁.le ht₂.le hVB hVA hN hfree (fun a => (hκc a).continuousOn) (fun a θ _ => (hκb a θ).1)
    (fun a θ _ => (hκb a θ).2) (fun x hxA hxB θ _ => hκo x hxA hxB θ)
    (fun θ hθ => by rw [hκA, hκA0 θ hθ.2]) (fun θ hθ => by rw [hκB, hκB1 θ hθ.1])
    (by rw [hκA, hκB, hκAB]) hg'
  -- the merged loop in which the strand `k₀` passes from the pulled `A` to the pulled `B`
  have hw0 : ∀ θ, 0 ≤ ramp T₁ T₂ θ := ramp_nonneg T₁ T₂
  have hw1 : ∀ θ, ramp T₁ T₂ θ ≤ 1 := ramp_le_one T₁ T₂
  set rh : Fin (m + 1) → ℝ → ℝ := fun j θ =>
    if j = k₀ then (1 - ramp T₁ T₂ θ) * (κA θ * r A θ) + ramp T₁ T₂ θ * (κB θ * r B θ)
    else r' j θ with hrh
  set zh : Fin (m + 1) → ℝ → ℝ := fun j θ =>
    if j = k₀ then (1 - ramp T₁ T₂ θ) * (q + κA θ * (z A θ - q)) +
      ramp T₁ T₂ θ * (q + κB θ * (z B θ - q))
    else z' j θ with hzh
  have hrhk : ∀ θ, rh k₀ θ =
      (1 - ramp T₁ T₂ θ) * (κA θ * r A θ) + ramp T₁ T₂ θ * (κB θ * r B θ) := fun θ => by
    simp [hrh]
  have hzhk : ∀ θ, zh k₀ θ = (1 - ramp T₁ T₂ θ) * (q + κA θ * (z A θ - q)) +
      ramp T₁ T₂ θ * (q + κB θ * (z B θ - q)) := fun θ => by
    simp [hzh]
  have hrho : ∀ j, j ≠ k₀ → ∀ θ, rh j θ = r' j θ := fun j hj θ => by simp [hrh, hj]
  have hzho : ∀ j, j ≠ k₀ → ∀ θ, zh j θ = z' j θ := fun j hj θ => by simp [hzh, hj]
  have hrhc : ∀ j, ContinuousOn (rh j) (Icc 0 (2 * Real.pi)) := fun j => by
    by_cases hj : j = k₀
    · have h1 : rh j = fun θ =>
          (1 - ramp T₁ T₂ θ) * (κA θ * r A θ) + ramp T₁ T₂ θ * (κB θ * r B θ) := by
        funext θ
        rw [hj, hrhk]
      rw [h1]
      exact ((continuous_const.sub (continuous_ramp _ _)).continuousOn.mul
        (hκAc.continuousOn.mul (hr A))).add
        ((continuous_ramp _ _).continuousOn.mul (hκBc.continuousOn.mul (hr B)))
    · have h1 : rh j = r' j := by
        funext θ
        rw [hrho j hj]
      rw [h1]
      exact hr' j
  have hzhc : ∀ j, ContinuousOn (zh j) (Icc 0 (2 * Real.pi)) := fun j => by
    by_cases hj : j = k₀
    · have h1 : zh j = fun θ => (1 - ramp T₁ T₂ θ) * (q + κA θ * (z A θ - q)) +
          ramp T₁ T₂ θ * (q + κB θ * (z B θ - q)) := by
        funext θ
        rw [hj, hzhk]
      rw [h1]
      exact ((continuous_const.sub (continuous_ramp _ _)).continuousOn.mul
        (continuousOn_const.add (hκAc.continuousOn.mul ((hz A).sub continuousOn_const)))).add
        ((continuous_ramp _ _).continuousOn.mul
          (continuousOn_const.add (hκBc.continuousOn.mul ((hz B).sub continuousOn_const))))
    · have h1 : zh j = z' j := by
        funext θ
        rw [hzho j hj]
      rw [h1]
      exact hz' j
  obtain ⟨gh, hgh, hconj₂⟩ := Holonomy.exists_slotConj_of_triangle (rh := rh) (zh := zh) hr' hz'
    hrhc hzhc hπr' hπz' ht₁.le ht₂.le he heB hek hother hmid hfree
    (fun j hj θ _ => ⟨hrho j hj θ, hzho j hj θ⟩)
    (fun θ hθ => by
      rw [hrhk, hzhk, ramp_of_le hT₁₂.le (hθ.2.trans hT₁.le), hκA0 θ hθ.2, (hbefore θ hθ).1,
        (hbefore θ hθ).2]
      constructor <;> ring)
    (fun θ hθ => by
      rw [hrhk, hzhk, ramp_of_ge hT₁₂ (hT₂.le.trans hθ.1), hκB1 θ hθ.1, (hafter θ hθ).1,
        (hafter θ hθ).2]
      constructor <;> ring)
    (fun θ hθ => by
      have hA1 := (hκAb θ).2
      have hB1 := (hκBb θ).2
      have hw := hw0 θ
      have h1w : 0 ≤ 1 - ramp T₁ T₂ θ := by linarith [hw1 θ]
      refine ⟨(1 - ramp T₁ T₂ θ) * κA θ, ramp T₁ T₂ θ * κB θ,
        1 - (1 - ramp T₁ T₂ θ) * κA θ - ramp T₁ T₂ θ * κB θ, mul_nonneg h1w (hκApos θ).le,
        mul_nonneg hw (hκBpos θ).le, ?_, by ring, ?_, ?_⟩
      · nlinarith [mul_nonneg h1w (sub_nonneg.2 hA1), mul_nonneg hw (sub_nonneg.2 hB1)]
      · rw [hrhk]
        ring
      · rw [hzhk]
        ring) hg
  -- the pulled loop and the merged loop are in the position of an exchange
  have hT₁mem : ∀ θ ∈ Icc 0 T₁, θ ∈ Icc 0 (2 * Real.pi) := fun θ hθ =>
    ⟨hθ.1, hθ.2.trans (hT₁₂.le.trans (hT₂.le.trans ht₂.le))⟩
  have hT₂mem : ∀ θ ∈ Icc T₂ (2 * Real.pi), θ ∈ Icc 0 (2 * Real.pi) := fun θ hθ =>
    ⟨(ht₁.le.trans (hT₁.le.trans hT₁₂.le)).trans hθ.1, hθ.2⟩
  have hTmem : ∀ θ ∈ Icc T₁ T₂, θ ∈ Icc t₁ t₂ := fun θ hθ =>
    ⟨hT₁.le.trans hθ.1, hθ.2.trans hT₂.le⟩
  -- at equal radii the heights of the two pulled points are in the order of their slopes
  have key : ∀ θ ∈ Icc T₁ T₂, κ A θ * r A θ = κ B θ * r B θ →
      (κ A θ * (z A θ - q) - κ B θ * (z B θ - q)) * (κ B θ * r B θ) =
        κ A θ * κ B θ * ((z A θ - q) * r B θ - (z B θ - q) * r A θ) := fun θ _ heq => by
    linear_combination (κ B θ * (z B θ - q)) * heq
  have hposB : ∀ θ ∈ Icc T₁ T₂, 0 < κ B θ * r B θ := fun θ hθ => by
    rw [hκB]
    exact mul_pos (hκBpos θ) (hpos B θ (hsub (hTmem θ hθ)))
  have hposAB : ∀ θ, 0 < κ A θ * κ B θ := fun θ => by
    rw [hκA, hκB]
    exact mul_pos (hκApos θ) (hκBpos θ)
  have hlow : (∀ θ ∈ Icc t₁ t₂, (z A θ - q) * r B θ < (z B θ - q) * r A θ) →
      ∀ θ ∈ Icc T₁ T₂, κ A θ * r A θ = κ B θ * r B θ →
        q + κ A θ * (z A θ - q) < q + κ B θ * (z B θ - q) := fun hs θ hθ heq => by
    have h2 : κ A θ * κ B θ * ((z A θ - q) * r B θ - (z B θ - q) * r A θ) < 0 :=
      mul_neg_of_pos_of_neg (hposAB θ) (by linarith [hs θ (hTmem θ hθ)])
    rw [← key θ hθ heq] at h2
    linarith [neg_of_mul_neg_left h2 (hposB θ hθ).le]
  have hhigh : (∀ θ ∈ Icc t₁ t₂, (z B θ - q) * r A θ < (z A θ - q) * r B θ) →
      ∀ θ ∈ Icc T₁ T₂, κ A θ * r A θ = κ B θ * r B θ →
        q + κ B θ * (z B θ - q) < q + κ A θ * (z A θ - q) := fun hs θ hθ heq => by
    have h2 : 0 < κ A θ * κ B θ * ((z A θ - q) * r B θ - (z B θ - q) * r A θ) :=
      mul_pos (hposAB θ) (by linarith [hs θ (hTmem θ hθ)])
    rw [← key θ hθ heq] at h2
    linarith [pos_of_mul_pos_left h2 (hposB θ hθ).le]
  have hM : LStabEquiv
      (lbraid (fun a θ => κ a θ * r a θ) (fun a θ => q + κ a θ * (z a θ - q)) 0 g₁ L)
      (lbraid rh zh 0 gh (L ∘ e)) ∧
      ((∀ θ ∈ Icc T₁ T₂, κ A θ * r A θ = κ B θ * r B θ →
          q + κ A θ * (z A θ - q) < q + κ B θ * (z B θ - q)) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g₁) =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) gh) + 1) ∧
      ((∀ θ ∈ Icc T₁ T₂, κ A θ * r A θ = κ B θ * r B θ →
          q + κ B θ * (z B θ - q) < q + κ A θ * (z A θ - q)) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g₁) =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) gh) - 1) := by
    refine Holonomy.lStabEquiv_of_exchange (t₁ := T₁) (t₂ := T₂) hg₁ hgh
      (ht₁.le.trans hT₁.le) hT₁₂.le (hT₂.le.trans ht₂.le) he heB hek ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      L hL
    · -- up to `T₁` the pulled `B` is the innermost point
      intro θ hθ x hxB
      obtain ⟨h1, h2⟩ := hreg1 θ hθ
      rw [hκB]
      by_cases hxA : x = A
      · rw [hxA, hκA]
        exact h1
      · rw [hκo x hxA hxB, one_mul]
        exact h2.trans_le (hρle x θ (hT₁mem θ hθ))
    · -- from `T₂` on the pulled `A` is the innermost point
      intro θ hθ x hxA
      obtain ⟨h1, h2⟩ := hreg3 θ hθ
      rw [hκA]
      by_cases hxB : x = B
      · rw [hxB, hκB]
        exact h1
      · rw [hκo x hxA hxB, one_mul]
        exact h2.trans_le (hρle x θ (hT₂mem θ hθ))
    · -- between `T₁` and `T₂` the two pulled points are inside all the others
      intro θ hθ x hxA hxB
      obtain ⟨h1, h2⟩ := hreg2 θ hθ
      have h3 := hρle x θ (hsub (hTmem θ hθ))
      rw [hκA, hκB, hκo x hxA hxB, one_mul]
      exact ⟨h1.trans_le h3, h2.trans_le h3⟩
    · exact ((hκc A).continuousOn.mul (hr A)).mono fun θ hθ => hsub (hTmem θ hθ)
    · exact ((hκc B).continuousOn.mul (hr B)).mono fun θ hθ => hsub (hTmem θ hθ)
    · -- at equal radii the heights of the two pulled points are in the order of their slopes
      rcases hsign with hs | hs
      · exact Or.inl (hlow hs)
      · exact Or.inr (hhigh hs)
    · -- the other strands
      intro j hj θ hθ
      have hejA : e j ≠ A := fun h => hj (he (h.trans hek.symm))
      rw [hrho j hj, hzho j hj, hκo _ hejA (heB j), (hother j hj θ hθ).1, (hother j hj θ hθ).2]
      constructor <;> ring
    · intro θ hθ
      rw [hrhk, hzhk, ramp_of_le hT₁₂.le hθ.2, hκA]
      constructor <;> ring
    · intro θ hθ
      rw [hrhk, hzhk, ramp_of_ge hT₁₂ hθ.1, hκB]
      constructor <;> ring
    · -- between `T₁` and `T₂` the strand `k₀` is inside all the others
      intro θ hθ j hj
      have hθ' := hsub (hTmem θ hθ)
      obtain ⟨h1, h2⟩ := hreg2 θ hθ
      have h5 : ρ ≤ rh j θ := by
        rw [hrho j hj, (hother j hj θ hθ').1]
        exact hρle _ θ hθ'
      have h7 : rh k₀ θ < ρ := by
        rw [hrhk]
        have hw := hw0 θ
        have hw' := hw1 θ
        rcases le_total (κA θ * r A θ) (κB θ * r B θ) with h | h
        · nlinarith [mul_nonneg (sub_nonneg.2 hw') (sub_nonneg.2 h)]
        · nlinarith [mul_nonneg hw (sub_nonneg.2 h)]
      linarith
  refine ⟨((hconj₁.lConjEquiv L).trans_lStabEquiv hM.1).trans_lConjEquiv
    (hconj₂.symm.lConjEquiv (L ∘ e)), ?_⟩
  have h1 := (hconj₁.lConjEquiv L).exponentSum_eq
  have h2 := (hconj₂.lConjEquiv (L ∘ e)).exponentSum_eq
  simp only [lbraid] at h1 h2
  exact ⟨fun hs => (h1.trans (hM.2.1 (hlow hs))).trans (congrArg (· + 1) h2.symm),
    fun hs => (h1.trans (hM.2.2 (hhigh hs))).trans (congrArg (· - 1) h2.symm)⟩

/-! ### Moving one strand -/

/-- **Moving one strand.** If two loops of configurations differ only in the path of one point
`X`, which starts and ends at the same places in both, and if at every angle the segment between
the two positions of `X` contains no other point, then the second loop has a holonomy, slot
conjugate to the holonomy of the first one. -/
theorem Holonomy.exists_slotConj_of_move {m : ℕ} {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ}
    {X : Fin (m + 1)}
    (hr : ∀ a, ContinuousOn (r a) (Icc 0 (2 * Real.pi)))
    (hz : ∀ a, ContinuousOn (z a) (Icc 0 (2 * Real.pi)))
    (hr₁ : ∀ a, ContinuousOn (r₁ a) (Icc 0 (2 * Real.pi)))
    (hz₁ : ∀ a, ContinuousOn (z₁ a) (Icc 0 (2 * Real.pi)))
    (hloop : ∀ a, ∃ b, r a (2 * Real.pi) = r b 0 ∧ z a (2 * Real.pi) = z b 0)
    (ho : ∀ a, a ≠ X → ∀ θ ∈ Icc 0 (2 * Real.pi), r₁ a θ = r a θ ∧ z₁ a θ = z a θ)
    (h0 : r₁ X 0 = r X 0 ∧ z₁ X 0 = z X 0)
    (h1 : r₁ X (2 * Real.pi) = r X (2 * Real.pi) ∧ z₁ X (2 * Real.pi) = z X (2 * Real.pi))
    (hfree : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a, a ≠ X → ∀ u ∈ Icc (0 : ℝ) 1,
      ¬(r a θ = (1 - u) * r X θ + u * r₁ X θ ∧ z a θ = (1 - u) * z X θ + u * z₁ X θ))
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ g₁, Holonomy r₁ z₁ 0 (2 * Real.pi) g₁ ∧ SlotConj r z r₁ z₁ g g₁ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hpimem : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨hpi.le, le_rfl⟩
  obtain ⟨π, hπr, hπz⟩ := hg.exists_monodromy hloop
  have hends : ∀ a, (r₁ a 0 = r a 0 ∧ z₁ a 0 = z a 0) ∧
      r₁ a (2 * Real.pi) = r a (2 * Real.pi) ∧ z₁ a (2 * Real.pi) = z a (2 * Real.pi) :=
    fun a => by
      by_cases ha : a = X
      · rw [ha]
        exact ⟨h0, h1⟩
      · exact ⟨ho a ha 0 h0mem, ho a ha _ hpimem⟩
  refine Holonomy.exists_slotConj_of_segment (π := π) hr hz hr₁ hz₁
    (fun u hu θ hθ a b hab => ?_) hπr hπz
    (fun a => by rw [(hends a).2.1, hπr, (hends (π a)).1.1])
    (fun a => by rw [(hends a).2.2, hπz, (hends (π a)).1.2]) hg
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  by_cases ha : a = X
  · have hb : b ≠ X := fun h => hab (ha.trans h.symm)
    rw [ha, (ho b hb θ hθ).1, (ho b hb θ hθ).2] at hcon
    exact hfree θ hθ b hb u hu ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  · by_cases hb : b = X
    · rw [hb, (ho a ha θ hθ).1, (ho a ha θ hθ).2] at hcon
      exact hfree θ hθ a ha u hu ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    · rw [(ho a ha θ hθ).1, (ho a ha θ hθ).2, (ho b hb θ hθ).1, (ho b hb θ hθ).2] at hcon
      rcases hg.ne_or_ne hθ hab with h2 | h2
      · exact h2 (by linarith [hcon.1])
      · exact h2 (by linarith [hcon.2])

/-! ### Openness of freeness -/

/-- **A point outside a moving triangle stays outside for a while.** Let the three vertices
`(r₁, z₁)`, `(r₂, z₂)`, `(r₃, z₃)` of a triangle and a point `(ρ, ζ)` of the half-plane depend
continuously on the angle over an interval. If at an angle `θ₀` of the interval the point is not
in the closed triangle, the same holds at all angles of the interval near `θ₀`. -/
theorem exists_pos_forall_notMem_triangle {r₁ z₁ r₂ z₂ r₃ z₃ ρ ζ : ℝ → ℝ} {α β θ₀ : ℝ}
    (hr₁ : ContinuousOn r₁ (Icc α β)) (hz₁ : ContinuousOn z₁ (Icc α β))
    (hr₂ : ContinuousOn r₂ (Icc α β)) (hz₂ : ContinuousOn z₂ (Icc α β))
    (hr₃ : ContinuousOn r₃ (Icc α β)) (hz₃ : ContinuousOn z₃ (Icc α β))
    (hρ : ContinuousOn ρ (Icc α β)) (hζ : ContinuousOn ζ (Icc α β))
    (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      ¬(ρ θ₀ = a * r₁ θ₀ + b * r₂ θ₀ + c * r₃ θ₀ ∧ ζ θ₀ = a * z₁ θ₀ + b * z₂ θ₀ + c * z₃ θ₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Icc α β, |θ - θ₀| < δ → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a + b + c = 1 →
      ¬(ρ θ = a * r₁ θ + b * r₂ θ + c * r₃ θ ∧ ζ θ = a * z₁ θ + b * z₂ θ + c * z₃ θ) := by
  -- the angles and weights at which the point is in the triangle form a compact set
  set box : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc α β ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hbox
  have hboxc : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hfst : ∀ f : ℝ → ℝ, ContinuousOn f (Icc α β) →
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => f p.1) box := fun f hf =>
    hf.comp continuous_fst.continuousOn fun p hp => hp.1
  have ha : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_snd.fst
  have hb : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := continuous_snd.snd.fst
  have hc : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 := continuous_snd.snd.snd
  have hF : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      ρ p.1 - (p.2.1 * r₁ p.1 + p.2.2.1 * r₂ p.1 + p.2.2.2 * r₃ p.1)) box :=
    (hfst ρ hρ).sub (((ha.continuousOn.mul (hfst r₁ hr₁)).add
      (hb.continuousOn.mul (hfst r₂ hr₂))).add (hc.continuousOn.mul (hfst r₃ hr₃)))
  have hG : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      ζ p.1 - (p.2.1 * z₁ p.1 + p.2.2.1 * z₂ p.1 + p.2.2.2 * z₃ p.1)) box :=
    (hfst ζ hζ).sub (((ha.continuousOn.mul (hfst z₁ hz₁)).add
      (hb.continuousOn.mul (hfst z₂ hz₂))).add (hc.continuousOn.mul (hfst z₃ hz₃)))
  have hS : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 + p.2.2.1 + p.2.2.2) box :=
    ((ha.add hb).add hc).continuousOn
  set C : Set (ℝ × ℝ × ℝ × ℝ) := (box ∩ (fun p : ℝ × ℝ × ℝ × ℝ =>
      ρ p.1 - (p.2.1 * r₁ p.1 + p.2.2.1 * r₂ p.1 + p.2.2.2 * r₃ p.1)) ⁻¹' {0}) ∩
    ((box ∩ (fun p : ℝ × ℝ × ℝ × ℝ =>
      ζ p.1 - (p.2.1 * z₁ p.1 + p.2.2.1 * z₂ p.1 + p.2.2.2 * z₃ p.1)) ⁻¹' {0}) ∩
    (box ∩ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 + p.2.2.1 + p.2.2.2) ⁻¹' {1})) with hC
  have hCc : IsCompact C := by
    refine hboxc.of_isClosed_subset ?_ fun p hp => hp.1.1
    exact (hF.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_singleton).inter
      ((hG.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_singleton).inter
        (hS.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_singleton))
  have hclosed : IsClosed (Prod.fst '' C) := (hCc.image continuous_fst).isClosed
  have hθ₀ : θ₀ ∉ Prod.fst '' C := by
    rintro ⟨⟨θ, a, b, c⟩, hp, rfl⟩
    obtain ⟨⟨⟨-, ha', hb', hc'⟩, h1⟩, ⟨-, h2⟩, -, h3⟩ := hp
    simp only [mem_preimage, mem_singleton_iff] at h1 h2 h3
    exact h a b c ha'.1 hb'.1 hc'.1 h3 ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hclosed.isOpen_compl.mem_nhds hθ₀)
  refine ⟨δ, hδ, fun θ hθ hd a b c ha' hb' hc' habc hcon => ?_⟩
  have hmem : θ ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hd
  refine hball hmem ⟨(θ, a, b, c), ?_, rfl⟩
  have hbx : (θ, a, b, c) ∈ box :=
    ⟨hθ, ⟨ha', by linarith⟩, ⟨hb', by linarith⟩, ⟨hc', by linarith⟩⟩
  refine ⟨⟨hbx, ?_⟩, ⟨hbx, ?_⟩, hbx, ?_⟩
  · simp only [mem_preimage, mem_singleton_iff]
    linarith [hcon.1]
  · simp only [mem_preimage, mem_singleton_iff]
    linarith [hcon.2]
  · simp only [mem_preimage, mem_singleton_iff]
    exact habc

end Braid
