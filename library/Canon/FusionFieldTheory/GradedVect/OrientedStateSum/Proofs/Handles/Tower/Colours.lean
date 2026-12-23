/-
Colourings of the standard handlebody by loops along its upper bridges.
-/
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Surface.StandardFan

/-!
# Colours of the standard handlebody

Over the slab of half width `a` about the centre of a hole the planar domain of the standard
handlebody has an upper and a lower bridge.  A tuple of loops at a point of a space colours the
handlebody: constant outside the upper bridges, the given loop along each.  The loop once round a
hole goes to the given loop up to homotopy, and since the domain is a retract of the handlebody a
homomorphism from its loops to a finite group is fixed by as many values as there are holes.

## Main results

* `FusionFieldTheory.Handles.handleColour`: the colours.
* `FusionFieldTheory.Handles.handleLoop`: the loops round the holes.
* `FusionFieldTheory.Handles.homotopic_map_handleLoop`: their colours.
* `FusionFieldTheory.Handles.bijective_loopValues`: homomorphisms from the loops of the domain.
-/

open Function Manifold3
open Surface.StandardModel

noncomputable section

namespace FusionFieldTheory.Handles

/-- The planar domain of the standard handlebody of genus `g`. -/
def planarDomain (g : ℕ) : Set ℂ :=
  {w | 0 ≤ profile g w.re w.im}

/-- Centres of different holes are more than three radii apart. -/
theorem three_radius_lt_abs_sub_centre {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    3 * radius g < |centre g i - centre g j| :=
  three_radius_lt_abs_centre_sub hij

/-- A point of the domain is outside every hole. -/
theorem radius_sq_le_of_mem {g : ℕ} {w : ℂ} (hw : w ∈ planarDomain g) (i : Fin g) :
    radius g ^ 2 ≤ (w.re - centre g i) ^ 2 + w.im ^ 2 :=
  sub_nonneg.1 ((profile_nonneg_iff.1 hw).2 i)

/-- The plane slit along the parts of the axis under the slabs of half width `a` about the
centres of the holes. -/
def slitPlane (g : ℕ) (a : ℝ) : Set ℂ :=
  {w | ∀ i : Fin g, |w.re - centre g i| ≤ a → w.im ≠ 0}

variable {g : ℕ} {a : ℝ}

/-- Over a slab narrower than the hole the domain avoids the axis. -/
theorem planarDomain_subset_slitPlane (har : a < radius g) :
    planarDomain g ⊆ slitPlane g a := by
  intro w hw i hi h
  have h1 := radius_sq_le_of_mem hw i
  rw [h, ← sq_abs (w.re - centre g i)] at h1
  nlinarith [abs_nonneg (w.re - centre g i)]

/-- The slabs are disjoint. -/
theorem eq_of_abs_sub_centre_le (har : a < radius g) {i j : Fin g} {x : ℝ}
    (hi : |x - centre g i| ≤ a) (hj : |x - centre g j| ≤ a) : i = j := by
  by_contra hij
  have h := three_radius_lt_abs_sub_centre hij
  have h' := abs_sub_le (centre g i) x (centre g j)
  rw [abs_sub_comm (centre g i) x] at h'
  linarith [abs_nonneg (x - centre g i)]

variable {B : Type} [TopologicalSpace B] {b : B}

open Classical in
/-- The colour of a point of the plane: the `i`-th loop along the `i`-th slab above the axis, the
base point elsewhere. -/
def planarColour (a : ℝ) (ℓ : Fin g → Path b b) (w : ℂ) : B :=
  if h : ∃ i : Fin g, |w.re - centre g i| < a ∧ 0 < w.im then
    (ℓ h.choose).extend ((w.re - centre g h.choose + a) / (2 * a))
  else b

/-- Over a slab above the axis the colour runs through its loop. -/
theorem planarColour_of_mem (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b)
    {i : Fin g} {w : ℂ} (hi : |w.re - centre g i| ≤ a) (him : 0 < w.im) :
    planarColour a ℓ w = (ℓ i).extend ((w.re - centre g i + a) / (2 * a)) := by
  rw [planarColour]
  split_ifs with h
  · rw [eq_of_abs_sub_centre_le har h.choose_spec.1.le hi]
  · have hb : |w.re - centre g i| = a :=
      hi.antisymm (not_lt.1 fun hlt => h ⟨i, hlt, him⟩)
    rcases (abs_eq ha.le).1 hb with he | he
    · rw [he, show (a + a) / (2 * a) = 1 by field_simp; ring, Path.extend_one]
    · rw [he, neg_add_cancel, zero_div, Path.extend_zero]

/-- Outside the slabs above the axis the colour is the base point. -/
theorem planarColour_of_forall (ℓ : Fin g → Path b b) {w : ℂ}
    (h : ∀ i : Fin g, a ≤ |w.re - centre g i| ∨ w.im ≤ 0) :
    planarColour a ℓ w = b :=
  dif_neg fun ⟨i, h₁, h₂⟩ => (h i).elim (fun h' => h'.not_gt h₁) fun h' => h'.not_gt h₂

/-- Colours agree at a point over whose slab, if any, both tuples have one loop. -/
theorem planarColour_congr {ℓ ℓ' : Fin g → Path b b} {w : ℂ}
    (h : ∀ i : Fin g, |w.re - centre g i| < a → 0 < w.im → ℓ i = ℓ' i) :
    planarColour a ℓ w = planarColour a ℓ' w := by
  rw [planarColour, planarColour]
  split_ifs with hw
  · rw [h _ hw.choose_spec.1 hw.choose_spec.2]
  · rfl

/-- The colour is continuous on the slit plane. -/
theorem continuousOn_planarColour (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) :
    ContinuousOn (planarColour a ℓ) (slitPlane g a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hre : Continuous fun w : slitPlane g a => (w : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun w : slitPlane g a => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have habs : ∀ i : Fin g, Continuous fun w : slitPlane g a => |(w : ℂ).re - centre g i| :=
    fun i => (hre.sub continuous_const).abs
  let S : Option (Fin g) → Set (slitPlane g a) := fun o =>
    o.elim (⋂ i : Fin g, {w | a ≤ |(w : ℂ).re - centre g i|} ∪ {w | (w : ℂ).im ≤ 0})
      fun i => {w | |(w : ℂ).re - centre g i| ≤ a ∧ 0 ≤ (w : ℂ).im}
  refine (locallyFinite_of_finite S).continuous ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun w => ?_
    by_cases h : ∀ i : Fin g, a ≤ |(w : ℂ).re - centre g i| ∨ (w : ℂ).im ≤ 0
    · exact Set.mem_iUnion.2 ⟨none, Set.mem_iInter.2 h⟩
    · push Not at h
      obtain ⟨i, h₁, h₂⟩ := h
      exact Set.mem_iUnion.2 ⟨some i, h₁.le, h₂.le⟩
  · rintro (_ | i)
    · exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (habs i)).union (isClosed_le him continuous_const)
    · exact (isClosed_le (habs i) continuous_const).inter (isClosed_le continuous_const him)
  · rintro (_ | i)
    · exact continuousOn_const.congr fun w hw =>
        planarColour_of_forall ℓ fun i => (Set.mem_iInter.1 hw : _) i
    · refine ContinuousOn.congr ?_ fun w hw =>
        planarColour_of_mem ha har ℓ hw.1 (hw.2.lt_of_ne' (w.2 i hw.1))
      exact ((ℓ i).continuous_extend.comp
        (((hre.sub continuous_const).add continuous_const).div_const _)).continuousOn

/-- The colour is continuous on the planar domain. -/
theorem continuous_planarColour (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) :
    Continuous fun w : planarDomain g => planarColour a ℓ w :=
  ((continuousOn_planarColour ha har ℓ).mono
    (planarDomain_subset_slitPlane har)).domRestrict

/-- The colour of a point of space: that of its planar point. -/
def spaceColour (a : ℝ) (ℓ : Fin g → Path b b) (q : EuclideanSpace ℝ (Fin 3)) : B :=
  planarColour a ℓ ⟨q 0, q 1⟩

/-- The colour of space is continuous off the points under the slabs on the plane of the axis. -/
theorem continuousOn_spaceColour (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) :
    ContinuousOn (spaceColour a ℓ)
      {q | ∀ i : Fin g, |q 0 - centre g i| ≤ a → q 1 ≠ 0} := by
  refine (continuousOn_planarColour ha har ℓ).comp ?_ fun q hq => hq
  exact (((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul
      (continuous_const (y := Complex.I)))).congr
        fun q => Complex.ext (by simp) (by simp)).continuousOn

/-- Over a slab above the axis the colour of space depends on the abscissa alone. -/
theorem spaceColour_of_mem (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) {i : Fin g}
    {q : EuclideanSpace ℝ (Fin 3)} (hi : |q 0 - centre g i| ≤ a) (hy : 0 < q 1) :
    spaceColour a ℓ q = (ℓ i).extend ((q 0 - centre g i + a) / (2 * a)) :=
  planarColour_of_mem ha har ℓ hi hy

/-- The planar point under a point of the standard handlebody. -/
def handleShadow (g : ℕ) : C(smoothHandlebody g, planarDomain g) :=
  ⟨fun q => ⟨⟨q.1 0, q.1 1⟩,
      (sq_nonneg (q.1 2)).trans (q.2 : q.1 2 ^ 2 ≤ profile g (q.1 0) (q.1 1))⟩, by
    refine Continuous.subtype_mk ?_ _
    refine ((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtype_val)).mul (continuous_const (y := Complex.I)))).congr fun q => ?_
    exact Complex.ext (by simp) (by simp)⟩

/-- The colour of the standard handlebody by a tuple of loops. -/
def handleColour (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) :
    C(smoothHandlebody g, B) :=
  ⟨fun q => spaceColour a ℓ q,
    (continuous_planarColour ha har ℓ).comp (handleShadow g).continuous⟩

/-- The upper sheet over the domain. -/
def upperSheet (g : ℕ) : C(planarDomain g, smoothHandlebody g) :=
  ⟨fun w => ⟨!₂[(w : ℂ).re, (w : ℂ).im, √(profile g (w : ℂ).re (w : ℂ).im)], by
      change (√(profile g (w : ℂ).re (w : ℂ).im)) ^ 2 ≤ profile g (w : ℂ).re (w : ℂ).im
      exact (Real.sq_sqrt w.2).le⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold profile
    fun_prop⟩

/-- The half side of the rectangles round the holes. -/
def handleReach (g : ℕ) : ℝ :=
  2 / (5 * (g : ℝ))

/-- A point of a rectangle round a hole is in the domain. -/
theorem mem_planarDomain_of_rectangle {g : ℕ} {w : ℂ} (hy : |w.im| ≤ handleReach g)
    (hx : |w.re| ≤ 1 - 3 / (5 * (g : ℝ)))
    (hholes : ∀ i : Fin g, handleReach g ≤ |w.re - centre g i| ∨ handleReach g ≤ |w.im|) :
    w ∈ planarDomain g := by
  refine profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [handleReach] at hy hx
      nlinarith [abs_le.1 hx]
    · have hg' : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
      have hu : handleReach g = 2 / 5 * (1 / g) := by rw [handleReach]; field_simp
      have hu' : 3 / (5 * (g : ℝ)) = 3 / 5 * (1 / g) := by field_simp
      have h1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one] <;> linarith
      have h0 : 0 < 1 / (g : ℝ) := by positivity
      rw [hu] at hy
      rw [hu'] at hx
      nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im,
        mul_self_le_mul_self (abs_nonneg _) hx, mul_self_le_mul_self (abs_nonneg _) hy]
  · have hr : radius g ≤ handleReach g := by
      have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
      rw [radius, handleReach, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hr0 : 0 ≤ radius g := (radius_pos i).le
    change 0 ≤ (w.re - centre g i) ^ 2 + w.im ^ 2 - radius g ^ 2
    rcases hholes i with h | h
    · nlinarith [sq_abs (w.re - centre g i), sq_nonneg w.im]
    · nlinarith [sq_abs w.im, sq_nonneg (w.re - centre g i)]

/-- A segment in the plane, coordinatewise. -/
theorem segment_apply_re_im (z w : ℂ) (t : unitInterval) :
    (Path.segment z w t).re = (1 - (t : ℝ)) * z.re + (t : ℝ) * w.re ∧
      (Path.segment z w t).im = (1 - (t : ℝ)) * z.im + (t : ℝ) * w.im := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  simp

/-- Between two values with absolute value at most `r` every combination is. -/
theorem abs_combination_le {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (t : unitInterval) :
    |(1 - (t : ℝ)) * u + (t : ℝ) * v| ≤ r := by
  rw [abs_le] at hu hv ⊢
  constructor <;> nlinarith [t.2.1, t.2.2]

/-- The centres and their rectangles lie over the disc. -/
theorem abs_centre_add_le (i : Fin g) {s : ℝ} (hs : |s| ≤ handleReach g) :
    |centre g i + s| ≤ 1 - 3 / (5 * (g : ℝ)) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hd : 3 / (5 * (g : ℝ)) = 3 / 5 * (1 / g) := by field_simp
  have hu : handleReach g = 2 / 5 * (1 / g) := by rw [handleReach]; field_simp
  have hc : centre g i = -1 + (2 * (i : ℝ) + 1) * (1 / g) := by
    rw [centre]; ring
  have hgu : (g : ℝ) * (1 / g) = 1 := mul_one_div_cancel hg.ne'
  have h0 : 0 < 1 / (g : ℝ) := by positivity
  rw [abs_le] at hs ⊢
  rw [hd, hc]
  rw [hu] at hs
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hi h0.le]

/-- The half side of a rectangle is nonnegative. -/
theorem handleReach_nonneg (g : ℕ) : 0 ≤ handleReach g := by
  rw [handleReach]
  positivity

/-- The slabs are narrower than the rectangles. -/
theorem le_handleReach (har : a < radius g) (i : Fin g) : a ≤ handleReach g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  refine har.le.trans ?_
  rw [radius, handleReach, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A rectangle keeps its half side away from the other centres. -/
theorem le_abs_centre_add_sub {i j : Fin g} {s : ℝ} (hs : |s| ≤ handleReach g)
    (h : i = j → |s| = handleReach g) :
    handleReach g ≤ |centre g i + s - centre g j| := by
  rcases eq_or_ne i j with rfl | hij
  · rw [add_sub_cancel_left, h rfl]
  · have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    have h3 : 2 * handleReach g ≤ 3 * radius g := by
      rw [handleReach, radius]
      field_simp
      norm_num
    have h' : |centre g i - centre g j| ≤
        |centre g i + s - centre g j| + |s| := by
      refine le_trans (le_of_eq (congrArg _ ?_)) (abs_sub _ s)
      ring
    linarith [three_radius_lt_abs_sub_centre hij]

/-- A segment of a rectangle, horizontal at half the height or vertical beside the holes, is in
the domain. -/
theorem segment_mem_planarDomain {z w : ℂ} (hz : |z.im| ≤ handleReach g)
    (hw : |w.im| ≤ handleReach g) (hz' : |z.re| ≤ 1 - 3 / (5 * (g : ℝ)))
    (hw' : |w.re| ≤ 1 - 3 / (5 * (g : ℝ)))
    (h : (z.im = w.im ∧ |z.im| = handleReach g) ∨
      (z.re = w.re ∧ ∀ j : Fin g, handleReach g ≤ |z.re - centre g j|)) (t : unitInterval) :
    Path.segment z w t ∈ planarDomain g := by
  obtain ⟨hre, him⟩ := segment_apply_re_im z w t
  refine mem_planarDomain_of_rectangle (him ▸ abs_combination_le hz hw t)
    (hre ▸ abs_combination_le hz' hw' t) fun j => ?_
  rcases h with ⟨he, habs⟩ | ⟨he, hj⟩
  · right
    rw [him, ← he, ← add_mul, sub_add_cancel, one_mul, habs]
  · left
    rw [hre, ← he, ← add_mul, sub_add_cancel, one_mul]
    exact hj j

/-- The lowest common point of the rectangles lies over the disc. -/
theorem mk_neg_handleReach_mem (g : ℕ) : (⟨0, -handleReach g⟩ : ℂ) ∈ planarDomain g := by
  refine mem_planarDomain_of_rectangle ?_ ?_ fun i => Or.inr ?_
  · simp [abs_of_nonneg (handleReach_nonneg g)]
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · have hg' : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
      rw [abs_zero, sub_nonneg, div_le_one (by linarith)]
      linarith
  · simp [abs_of_nonneg (handleReach_nonneg g)]

/-- The lowest common point of the rectangles. -/
def lowPoint (g : ℕ) : planarDomain g :=
  ⟨⟨0, -handleReach g⟩, mk_neg_handleReach_mem g⟩

/-- The rectangle round a hole, from the lowest common point. -/
def holeLoop (g : ℕ) (i : Fin g) : Path (lowPoint g) (lowPoint g) :=
  have hR := abs_of_nonneg (handleReach_nonneg g)
  have hn : |-handleReach g| = handleReach g := by rw [abs_neg, hR]
  have h0 : |(0 : ℝ)| ≤ 1 - 3 / (5 * (g : ℝ)) :=
    (abs_zero).trans_le ((abs_nonneg _).trans (abs_centre_add_le i hR.le))
  have hl : |centre g i + -handleReach g| ≤ 1 - 3 / (5 * (g : ℝ)) :=
    abs_centre_add_le i hn.le
  have hr : |centre g i + handleReach g| ≤ 1 - 3 / (5 * (g : ℝ)) :=
    abs_centre_add_le i hR.le
  let p : ℂ := ⟨0, -handleReach g⟩
  let p₁ : ℂ := ⟨centre g i + -handleReach g, -handleReach g⟩
  let p₂ : ℂ := ⟨centre g i + -handleReach g, handleReach g⟩
  let p₃ : ℂ := ⟨centre g i + handleReach g, handleReach g⟩
  let p₄ : ℂ := ⟨centre g i + handleReach g, -handleReach g⟩
  ((((Path.segment p p₁).subtypeMk
        (segment_mem_planarDomain hn.le hn.le h0 hl (.inl ⟨rfl, hn⟩))).trans
    ((Path.segment p₁ p₂).subtypeMk (segment_mem_planarDomain hn.le hR.le hl hl
      (.inr ⟨rfl, fun _ => le_abs_centre_add_sub hn.le fun _ => hn⟩)))).trans
    ((Path.segment p₂ p₃).subtypeMk
        (segment_mem_planarDomain hR.le hR.le hl hr (.inl ⟨rfl, hR⟩)))).trans
    (((Path.segment p₃ p₄).subtypeMk (segment_mem_planarDomain hR.le hn.le hr hr
      (.inr ⟨rfl, fun _ => le_abs_centre_add_sub hR.le fun _ => hR⟩))).trans
      ((Path.segment p₄ p).subtypeMk
        (segment_mem_planarDomain hn.le hn.le hr h0 (.inl ⟨rfl, hn⟩))))

/-- The loop round a hole on the upper sheet. -/
def handleLoop (g : ℕ) (i : Fin g) :
    Path (upperSheet g (lowPoint g)) (upperSheet g (lowPoint g)) :=
  (holeLoop g i).map (upperSheet g).continuous

/-- On the upper sheet the colour is that of the domain. -/
theorem handleColour_upperSheet (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b)
    (w : planarDomain g) : handleColour ha har ℓ (upperSheet g w) = planarColour a ℓ w :=
  congrArg (planarColour a ℓ) (Complex.ext rfl rfl)

/-- Every colour takes the lowest common point to the base point. -/
theorem handleColour_lowPoint (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b) :
    handleColour ha har ℓ (upperSheet g (lowPoint g)) = b :=
  (handleColour_upperSheet ha har ℓ _).trans (planarColour_of_forall ℓ fun _ =>
    Or.inr (neg_nonpos.2 (handleReach_nonneg g)))

omit [TopologicalSpace B] in
/-- Two composites of paths agree under maps when their pieces do. -/
theorem map_trans_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ x₁ x₂ : X}
    {y₀ y₁ y₂ : Y} {f : X → B} {f' : Y → B} {p : Path x₀ x₁} {q : Path x₁ x₂} {p' : Path y₀ y₁}
    {q' : Path y₁ y₂} (hp : ∀ t, f (p t) = f' (p' t)) (hq : ∀ t, f (q t) = f' (q' t))
    (t : unitInterval) : f (p.trans q t) = f' (p'.trans q' t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The progress of the colour while the abscissa runs over `[-R, R]` about a centre. -/
def upperProgress (ha : 0 < a) {R : ℝ} (hR : a ≤ R) : Path (0 : unitInterval) 1 where
  toFun t := Set.projIcc 0 1 zero_le_one
    (((1 - (t : ℝ)) * -R + (t : ℝ) * R + a) / (2 * a))
  continuous_toFun := continuous_projIcc.comp (by fun_prop)
  source' := Set.projIcc_of_le_left _
    (div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (by linarith))
  target' := Set.projIcc_of_right_le _ (by
    rw [le_div_iff₀ (by linarith)]
    simp
    linarith)

/-- Above the axis and nearer to a centre than the side of its rectangle, the colour is the loop
of that hole at the clamped abscissa. -/
theorem planarColour_of_abs_le (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b)
    {i : Fin g} {w : planarDomain g} (hi : |(w : ℂ).re - centre g i| ≤ handleReach g)
    (him : 0 ≤ (w : ℂ).im) :
    planarColour a ℓ w = (ℓ i).extend (((w : ℂ).re - centre g i + a) / (2 * a)) := by
  by_cases h : |(w : ℂ).re - centre g i| ≤ a
  · exact planarColour_of_mem ha har ℓ h
      (him.lt_of_ne' (planarDomain_subset_slitPlane har w.2 i h))
  · rw [planarColour_of_forall ℓ fun j => Or.inl ?_]
    · rcases le_abs'.1 (not_le.1 h).le with h' | h'
      · exact ((ℓ i).extend_of_le_zero
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))).symm
      · exact ((ℓ i).extend_of_one_le
          ((one_le_div (by linarith)).2 (by linarith))).symm
    · rcases eq_or_ne i j with rfl | hij
      · exact (not_le.1 h).le
      · refine (le_handleReach har i).trans ?_
        simpa using le_abs_centre_add_sub hi fun he => absurd he hij

/-- **The loops round the holes.** A colour takes the loop round a hole to the loop of that hole,
up to homotopy. -/
theorem homotopic_map_handleLoop (ha : 0 < a) (har : a < radius g) (ℓ : Fin g → Path b b)
    (i : Fin g) :
    (((handleLoop g i).map (handleColour ha har ℓ).continuous).cast
      (handleColour_lowPoint ha har ℓ).symm (handleColour_lowPoint ha har ℓ).symm).Homotopic
        (ℓ i) := by
  have hR := abs_of_nonneg (handleReach_nonneg g)
  have hn : |-handleReach g| = handleReach g := by rw [abs_neg, hR]
  have haR := le_handleReach har i
  have hb₀ : (ℓ i) 0 = b := (ℓ i).source
  have hb₁ : (ℓ i) 1 = b := (ℓ i).target
  let ψ : Path (0 : unitInterval) 1 :=
    (((Path.refl 0).trans (Path.refl 0)).trans (upperProgress ha haR)).trans
      ((Path.refl 1).trans (Path.refl 1))
  have hlow : ∀ (w : planarDomain g), (w : ℂ).im ≤ 0 → planarColour a ℓ w = b := fun w hw =>
    planarColour_of_forall ℓ fun _ => Or.inr hw
  have hside : ∀ (w : planarDomain g) (s : ℝ), (w : ℂ).re = centre g i + s →
      |s| = handleReach g → planarColour a ℓ w = b := fun w s hw hs =>
    planarColour_of_forall ℓ fun j => Or.inl (hw ▸ haR.trans
      (le_abs_centre_add_sub hs.le fun _ => hs))
  have hupper : ∀ (t : unitInterval) (w : planarDomain g),
      (w : ℂ) = Path.segment (⟨centre g i + -handleReach g, handleReach g⟩ : ℂ)
        ⟨centre g i + handleReach g, handleReach g⟩ t →
      planarColour a ℓ w = ℓ i (upperProgress ha haR t) := by
    intro t w hw
    have hre : (w : ℂ).re - centre g i =
        (1 - (t : ℝ)) * -handleReach g + (t : ℝ) * handleReach g := by
      rw [hw, (segment_apply_re_im _ _ t).1]
      ring
    have him : 0 ≤ (w : ℂ).im := by
      rw [hw, (segment_apply_re_im _ _ t).2]
      nlinarith [handleReach_nonneg g]
    have hup : ℓ i (upperProgress ha haR t) =
        (ℓ i).extend (((w : ℂ).re - centre g i + a) / (2 * a)) := by
      rw [hre]
      rfl
    rw [hup]
    exact planarColour_of_abs_le ha har ℓ (hre ▸ abs_combination_le hn.le hR.le t) him
  let F : planarDomain g → B := fun w => planarColour a ℓ w
  have key : ∀ t, F (holeLoop g i t) = ℓ i (ψ t) := by
    intro t
    refine map_trans_congr (f := F) (f' := ℓ i)
      (map_trans_congr (map_trans_congr ?_ ?_) ?_) (map_trans_congr ?_ ?_) t
    · intro t
      rw [Path.refl_apply, hb₀]
      refine hlow _ (le_of_eq_of_le (segment_apply_re_im _ _ t).2 ?_)
      nlinarith [handleReach_nonneg g]
    · intro t
      rw [Path.refl_apply, hb₀]
      refine hside _ _ ((segment_apply_re_im _ _ t).1.trans ?_) hn
      ring
    · exact fun t => hupper t _ rfl
    · intro t
      rw [Path.refl_apply, hb₁]
      refine hside _ _ ((segment_apply_re_im _ _ t).1.trans ?_) hR
      ring
    · intro t
      rw [Path.refl_apply, hb₁]
      refine hlow _ (le_of_eq_of_le (segment_apply_re_im _ _ t).2 ?_)
      nlinarith [handleReach_nonneg g]
  refine ⟨(Path.Homotopy.cast
    (Path.Homotopy.reparam (ℓ i) ψ ψ.continuous ψ.source ψ.target) rfl ?_).symm⟩
  exact Path.ext (funext fun t => ((handleColour_upperSheet ha har ℓ _).trans (key t)).symm)

/-- The fundamental group of the handlebody is free on `g` letters. -/
theorem nonempty_freeGroup_mulEquiv (x : smoothHandlebody g) :
    Nonempty (FreeGroup (Fin g) ≃* FundamentalGroup (smoothHandlebody g) x) := by
  obtain ⟨e, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  have : PathConnectedSpace (smoothHandlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_smoothHandlebody g)
  have : PathConnectedSpace (handlebody g) := e.surjective.pathConnectedSpace e.continuous
  exact ⟨(ψ.symm.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ (e x))).trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).symm⟩

/-- If homomorphisms to a finite group take every tuple of values on `g` loops of the domain, a
retract of the handlebody, they take each tuple once. -/
theorem bijective_loopValues {G : Type} [Group G] [Finite G] (x : planarDomain g)
    (γ : Fin g → FundamentalGroup (planarDomain g) x)
    (hγ : Surjective fun (β : FundamentalGroup (planarDomain g) x →* G) i => β (γ i)) :
    Bijective fun (β : FundamentalGroup (planarDomain g) x →* G) i => β (γ i) := by
  have hx : handleShadow g (upperSheet g x) = x := Subtype.ext (Complex.ext rfl rfl)
  let Ss := FundamentalGroup.mapOfEq (handleShadow g) hx
  have hS : Surjective Ss := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p =>
      refine ⟨FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (p.map (upperSheet g).continuous)), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
  obtain ⟨Θ⟩ := nonempty_freeGroup_mulEquiv (upperSheet g x)
  let E := (Θ.monoidHomCongrLeftEquiv (N := G)).symm.trans FreeGroup.lift.symm
  have : Finite (FundamentalGroup (smoothHandlebody g) (upperSheet g x) →* G) :=
    Finite.of_equiv _ E.symm
  have hinj : Injective fun β : FundamentalGroup (planarDomain g) x →* G => β.comp Ss :=
    fun _ _ h => (MonoidHom.cancel_right hS).1 h
  have := Finite.of_injective _ hinj
  exact hγ.bijective_of_nat_card_le
    ((Nat.card_le_card_of_injective _ hinj).trans (Nat.card_congr E).le)

end FusionFieldTheory.Handles
