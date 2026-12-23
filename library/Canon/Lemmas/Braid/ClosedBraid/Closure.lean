import Canon.Knot.Standard
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.ClosedBraid.Link

/-!
# Closed braids of words and closures of braids

The closed braid of a word is the link of the strands `Braid.ClosedBraid.strandPos` of the word
around the vertical axis. This file proves the first properties of `Braid.IsClosedBraid` and
`Braid.IsClosure`.

## Main results

* `Braid.ClosedBraid.closedBraid`: the closed braid of a word with given base slots.
* `Braid.ClosedBraid.exists_isClosedBraid`: every word has a closed braid.
* `Braid.IsClosedBraid.card_eq`, `Braid.IsClosure.card_eq`: the number of components is the
  number of cycles of the permutation.
* `Braid.IsClosedBraid.equivalent`: two closed braids of a word are equivalent oriented links.
* `Braid.IsClosure.of_equivalent`: being a closure of a braid is a property of the oriented link
  type.
* `Braid.ClosedBraid.exists_link_isClosure`: every braid has a closure.
* `Braid.ClosedBraid.isClosure_one_unknot`, `Braid.ClosedBraid.isClosure_leftTrefoil`: the
  unknot is a closure of the trivial braid on one strand, and the left trefoil is a closure of
  the braid `σ₀⁻³` on two strands.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-! ### Closed braids of words -/

/-- The closed braid of the word `w` whose components pass at the angle `0` through the base
slots `f c`, which meet every cycle of the permutation of the strands once. -/
noncomputable def closedBraid (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
  strandLink (strandPerm w) (strandPos w) f hf (contDiff_strandPos w) (strandPos_add_two_pi w)
    (strandPos_injective w) fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)

/-- The components of the closed braid of a word. -/
theorem closedBraid_apply (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) (c : Fin m) (t : ℝ) :
    closedBraid w f hf c t =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
        (Function.minimalPeriod (strandPerm w) (f c) * t) :=
  rfl

/-- The link `closedBraid w f hf` is a closed braid of the word `w`. -/
theorem isClosedBraid_closedBraid (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) :
    IsClosedBraid w (closedBraid w f hf) :=
  ⟨f, hf, fun _ _ => rfl⟩

/-- The link `closedBraid w f hf` is the closed braid of the word `w` whose components start in
the slots `f c`. -/
theorem isClosedBraidFrom_closedBraid (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) :
    IsClosedBraidFrom w f (closedBraid w f hf) :=
  ⟨hf, fun _ _ => rfl⟩

/-- A closed braid whose components start in the slots `f c` passes, at the time `0`, through
the points of these slots: the component `c` starts at distance `n - f c` from the axis, at the
angle `0` and at height `0`. -/
theorem apply_zero_of_isClosedBraidFrom {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (c : Fin m) :
    L c 0 = !₂[(n : ℝ) - ((f c : Fin n) : ℕ), 0, 0] := by
  rw [h.2 c 0, mul_zero, strandPos_zero]
  simp [cyl]

/-- **Every word has a closed braid**, with as many components as the permutation of its strands
has cycles. -/
theorem exists_isClosedBraid (w : List (Fin (n - 1) × Bool)) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (numCycles (strandPerm w)), IsClosedBraid w L :=
  ⟨_, isClosedBraid_closedBraid w (cycleMin (strandPerm w))
    (existsUnique_sameCycle_cycleMin (strandPerm w))⟩

end ClosedBraid

namespace IsClosedBraid

open ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A closed braid of a word has as many components as the permutation of the strands of the
word has cycles, fixed strands included. -/
theorem card_eq (h : IsClosedBraid w L) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (strandPerm w))) = m := by
  obtain ⟨f, hf, -⟩ := h
  exact card_quotient_sameCycle_eq hf

/-- The number of components of a closed braid of a word, in terms of the least slots of the
cycles. -/
theorem eq_numCycles (h : IsClosedBraid w L) : m = numCycles (strandPerm w) := by
  obtain ⟨f, hf, -⟩ := h
  exact card_eq_of_base hf (existsUnique_sameCycle_cycleMin (strandPerm w))

/-- **The closed braid of a word is unique** up to a renumbering of its components and isotopy:
any two closed braids of the same word are equivalent as oriented links. -/
theorem equivalent (h : IsClosedBraid w L) (h' : IsClosedBraid w L') : L.Equivalent L' := by
  obtain ⟨f, hf, hL⟩ := h
  obtain ⟨f', hf', hL'⟩ := h'
  exact equivalent_of_strands (strandPerm w) (strandPos w) (strandPos_add_two_pi w) hf hf' L L'
    hL hL'

/-- A closed braid of a word with its components renumbered is a closed braid of the word. -/
theorem reindex (h : IsClosedBraid w L) (σ : Equiv.Perm (Fin m)) :
    IsClosedBraid w (L.reindex σ) := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨f ∘ σ, fun k => ?_, fun c t => hL (σ c) t⟩
  obtain ⟨c, hc, huniq⟩ := hf k
  refine ⟨σ.symm c, by simpa using hc, fun c' hc' => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact huniq _ hc'

/-- The mirror image of a closed braid of a word is a closed braid of the word in which every
letter is replaced by its inverse. -/
theorem mirror (h : IsClosedBraid w L) : IsClosedBraid (w.map fun a => (a.1, !a.2)) L.mirror := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨f, ?_, fun c t => ?_⟩
  · simpa only [strandPerm_map_not] using hf
  · rw [strandPerm_map_not, strandPos_map_not]
    show !₂[L c t 0, L c t 1, -(L c t 2)] = _
    rw [hL c t]
    ext j
    fin_cases j <;> simp [cyl]

/-- The image of a closed braid of a word consists of the points of the strands of the word,
wound around the axis. -/
theorem carrier_eq (h : IsClosedBraid w L) :
    L.carrier = {x | ∃ (k : Fin n) (θ : ℝ), x = cyl (strandPos w k θ) θ} := by
  obtain ⟨f, hf, hL⟩ := h
  exact carrier_eq_of_strands (strandPerm w) (strandPos w) (strandPos_add_two_pi w) hf L hL

/-- A closed braid turns counterclockwise around the axis: seen from above, every component
sweeps the horizontal plane at a positive rate at every time. -/
theorem angular_velocity_pos (h : IsClosedBraid w L) (c : Fin m) (t : ℝ) :
    0 < L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0 := by
  obtain ⟨f, hf, hL⟩ := h
  have hfun : L c = fun t : ℝ =>
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
        (Function.minimalPeriod (strandPerm w) (f c) * t) := funext (hL c)
  rw [hfun, cyl_mul_deriv_sub (contDiff_strandPos w (f c))]
  have h1 := one_le_strandPos_fst w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t)
  have h2 : (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
    exact_mod_cast minimalPeriod_pos (strandPerm w) (f c)
  positivity

/-- **A closed braid is the geometric braid wrapped around the axis.** The image of a closed
braid of the word `w` is the image of the geometric braid of `w`, drawn in its box of height
`1`, under the map that sends the point `(x, y, h)` of the box to the point at distance `n - x`
from the axis, at the angle `2π (1 - h)` and at height `-y`: the top and the bottom of the box
go to the same half-plane, where the ends of the strands are joined. -/
theorem carrier_eq_image_geometricBraid (h : IsClosedBraid w L) :
    L.carrier = (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[((n : ℝ) - p 0) * Real.cos (2 * Real.pi * (1 - p 2)),
        ((n : ℝ) - p 0) * Real.sin (2 * Real.pi * (1 - p 2)), -p 1] :
          EuclideanSpace ℝ (Fin 3))) '' geometricBraid w := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hwrap : ∀ (z : ℂ) (s : ℝ),
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[((n : ℝ) - p 0) * Real.cos (2 * Real.pi * (1 - p 2)),
          ((n : ℝ) - p 0) * Real.sin (2 * Real.pi * (1 - p 2)), -p 1] :
            EuclideanSpace ℝ (Fin 3))) !₂[z.re, z.im, 1 - s] =
        cyl (pagePos n z) (2 * Real.pi * s) := by
    intro z s
    simp [cyl, pagePos]
  rw [h.carrier_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨k, θ, rfl⟩
    have hs0 : 0 ≤ Int.fract (θ / (2 * Real.pi)) := Int.fract_nonneg _
    have hs1 : Int.fract (θ / (2 * Real.pi)) ≤ 1 := (Int.fract_lt_one _).le
    refine ⟨_, strand_mem_geometricBraid w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k) hs0 hs1,
      (hwrap _ _).trans ?_⟩
    have hθ : θ = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) +
        (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      have := Int.fract_add_floor (θ / (2 * Real.pi))
      field_simp at this ⊢
      linarith
    have key : ∀ p : ℝ × ℝ, cyl p θ = cyl p (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) := by
      intro p
      have h1 := cyl_add_int_mul_two_pi p (2 * Real.pi * Int.fract (θ / (2 * Real.pi)))
        ⌊θ / (2 * Real.pi)⌋
      rw [← hθ] at h1
      exact h1
    rw [key]
    rfl
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨k, s, hs0, hs1, rfl⟩ := mem_geometricBraid.1 hp
    rcases hs1.lt_or_eq with hlt | rfl
    · refine ⟨k, 2 * Real.pi * s, (hwrap _ _).trans ?_⟩
      rw [strandPos_of_mem_Ico w k (by positivity) (by nlinarith)]
      have : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
      rw [this]
    · refine ⟨strandPerm w k, 0, (hwrap _ _).trans ?_⟩
      simp only [mul_one]
      rw [strand_length, strandPos_zero, pagePos_natCast]
      have := cyl_add_int_mul_two_pi ((n : ℝ) - ((strandPerm w k : Fin n) : ℕ), 0) 0 1
      simp only [Int.cast_one, one_mul, zero_add] at this
      exact this

end IsClosedBraid

namespace IsClosure

open ClosedBraid

variable {n m : ℕ} {β : BraidGroup n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A link isotopic to a closure of a braid is a closure of the braid. -/
theorem of_isotopic (h : IsClosure β L) (h' : L.IsotopicB L') : IsClosure β L' := by
  obtain ⟨w, L₀, hw, hL₀, hiso⟩ := h
  exact ⟨w, L₀, hw, hL₀, hiso.trans h'⟩

/-- A closure of a braid with its components renumbered is a closure of the braid. -/
theorem reindex (h : IsClosure β L) (σ : Equiv.Perm (Fin m)) : IsClosure β (L.reindex σ) := by
  obtain ⟨w, L₀, hw, hL₀, hiso⟩ := h
  exact ⟨w, L₀.reindex σ, hw, hL₀.reindex σ, hiso.reindex σ⟩

/-- A link equivalent, as an oriented link, to a closure of a braid is a closure of the braid. -/
theorem of_equivalent (h : IsClosure β L) (h' : L.Equivalent L') : IsClosure β L' := by
  obtain ⟨σ, hσ⟩ := h'
  exact (h.reindex σ).of_isotopic hσ

/-- A closure of a braid has as many components as the permutation of the braid has cycles,
fixed strands included. -/
theorem card_eq (h : IsClosure β L) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) = m := by
  obtain ⟨w, L₀, rfl, hL₀, -⟩ := h
  have h1 := hL₀.card_eq
  rw [strandPerm_eq_toPerm_inv] at h1
  rw [← h1]
  refine Nat.card_congr (Quotient.congrRight fun a b => ?_)
  exact Equiv.Perm.sameCycle_inv.symm

end IsClosure

namespace ClosedBraid

variable {n : ℕ}

/-- The closed braid of a word is a closure of the braid that the word represents. -/
theorem isClosure_of_isClosedBraid {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L :=
  ⟨w, L, rfl, h, Knot.Link.IsotopicB.refl L⟩

/-- **Every braid has a closure.** -/
theorem exists_link_isClosure (β : BraidGroup n) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure β L := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨L, hL⟩ := exists_isClosedBraid w
  exact ⟨_, L, isClosure_of_isClosedBraid hL⟩

/-! ### Examples: the unknot and the trefoil -/

/-- The round circle `t ↦ (cos t, sin t, 0)`, the standard unknot, is the closed braid of the
empty word on one strand. -/
theorem isClosedBraid_nil_unknot :
    IsClosedBraid ([] : List (Fin (1 - 1) × Bool)) Knot.unknot := by
  refine ⟨fun _ => 0, fun k => ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩, fun c t => ?_⟩
  · rw [Subsingleton.elim k 0]
  · have hd : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool))) 0 = 1 := by
      rw [strandPerm_nil, Equiv.Perm.coe_one, Function.minimalPeriod_id]
    rw [hd, Subsingleton.elim c 0]
    simp [Knot.unknot, Knot.unknotCurve, cyl, strandPos, pagePos]

/-- The unknot is a closure of the trivial braid on one strand. -/
theorem isClosure_one_unknot : IsClosure (1 : BraidGroup 1) Knot.unknot :=
  ⟨[], Knot.unknot, map_one _, isClosedBraid_nil_unknot, Knot.Link.IsotopicB.refl _⟩

/-- Two unit vectors at the angles `π s` and `π x` with `|s - x| < 1` are not opposite, so no
point of the segment from the first to twice the second is the origin. -/
theorem segment_unit_ne_zero {a s x : ℝ} (ha1 : a ≤ 1) (ha0 : 0 ≤ a) (hsx : |s - x| < 1)
    (h1 : (1 - a) * Real.cos (Real.pi * s) + 2 * a * Real.cos (Real.pi * x) = 0)
    (h2 : (1 - a) * Real.sin (Real.pi * s) + 2 * a * Real.sin (Real.pi * x) = 0) : False := by
  have hcs := Real.cos_sq_add_sin_sq (Real.pi * x)
  have hsin : (1 - a) * Real.sin (Real.pi * s - Real.pi * x) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos (Real.pi * x) * h2 - Real.sin (Real.pi * x) * h1
  rcases mul_eq_zero.1 hsin with h | h
  · have ha : a = 1 := by linarith
    subst ha
    nlinarith
  · have hlt := abs_lt.1 hsx
    have hpi := Real.pi_pos
    have h0 : Real.pi * s - Real.pi * x = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h
    have hs : s = x := by
      have : Real.pi * (s - x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hpi.ne'
      · linarith
    subst hs
    have hc : Real.cos (Real.pi * s) = 0 := by nlinarith
    have hs' : Real.sin (Real.pi * s) = 0 := by nlinarith
    rw [hc, hs'] at hcs
    norm_num at hcs

/-- The smooth step from `0` to `1` stays within distance less than `1` of the identity on the
unit interval. -/
theorem abs_smoothTransition_sub_lt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.smoothTransition x - x| < 1 := by
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  rw [abs_lt]
  constructor
  · linarith [Real.smoothTransition.nonneg x]
  · linarith [Real.smoothTransition.le_one x]

/-- On two strands, the place of the strand from the outer slot during the half turn of the
inverse of the generator. -/
theorem pagePos_halfTurn_zero (s : ℝ) :
    pagePos 2 (halfTurn ((0, false) : Fin (2 - 1) × Bool) (0 : Fin 2) s) =
      (3 / 2 + 1 / 2 * Real.cos (Real.pi * Real.smoothTransition s),
        1 / 2 * Real.sin (Real.pi * Real.smoothTransition s)) := by
  rw [halfTurn_left _ (by rfl)]
  simp only [turnAngle, cond_false, pagePos]
  have hre := Complex.exp_ofReal_mul_I_re (Real.pi * Real.smoothTransition s)
  have him := Complex.exp_ofReal_mul_I_im (Real.pi * Real.smoothTransition s)
  push_cast at hre him
  refine Prod.ext ?_ ?_
  · simp [hre]
    ring
  · simp [him]

/-- On two strands, the place of the strand from the inner slot during the half turn of the
inverse of the generator. -/
theorem pagePos_halfTurn_one (s : ℝ) :
    pagePos 2 (halfTurn ((0, false) : Fin (2 - 1) × Bool) (1 : Fin 2) s) =
      (3 / 2 - 1 / 2 * Real.cos (Real.pi * Real.smoothTransition s),
        -(1 / 2 * Real.sin (Real.pi * Real.smoothTransition s))) := by
  rw [halfTurn_right _ (by rfl)]
  simp only [turnAngle, cond_false, pagePos]
  have hre := Complex.exp_ofReal_mul_I_re (Real.pi * Real.smoothTransition s)
  have him := Complex.exp_ofReal_mul_I_im (Real.pi * Real.smoothTransition s)
  push_cast at hre him
  refine Prod.ext ?_ ?_
  · simp [hre]
    ring
  · simp [him]

/-- During the first turn, the two strands of the closed braid of the word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on
two strands are opposite points of the circle of radius `1 / 2` about the point at distance
`3 / 2` from the axis, at an angle `π s` that differs by less than `π` from the angle
`3 θ / 2` of the trefoil, up to a common sign `e`. -/
theorem strandPos_inv_cube_first_turn {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
    ∃ e s x : ℝ, (e = 1 ∨ e = -1) ∧ |s - x| < 1 ∧
      strandPos ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 0 θ =
        (3 / 2 + e * (1 / 2 * Real.cos (Real.pi * s)), e * (1 / 2 * Real.sin (Real.pi * s))) ∧
      strandPos ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 1 θ =
        (3 / 2 - e * (1 / 2 * Real.cos (Real.pi * s)), -(e * (1 / 2 * Real.sin (Real.pi * s)))) ∧
      Real.cos (3 * θ / 2) = e * Real.cos (Real.pi * x) ∧
      Real.sin (3 * θ / 2) = e * Real.sin (Real.pi * x) := by
  have hpi := Real.pi_pos
  have hu0 : 0 ≤ 3 * (θ / (2 * Real.pi)) := by positivity
  have hu3 : 3 * (θ / (2 * Real.pi)) < 3 := by
    have : θ / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).2 h1
    linarith
  have hθ : 3 * θ / 2 = Real.pi * (3 * (θ / (2 * Real.pi))) := by field_simp
  have hlen : ((([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)).length : ℕ) : ℝ)
      = 3 := by norm_num
  have hsw0 : BraidGroup.adjSwap 2 ((0, false) : Fin (2 - 1) × Bool).1 0 = 1 := by decide
  have hsw1 : BraidGroup.adjSwap 2 ((0, false) : Fin (2 - 1) × Bool).1 1 = 0 := by decide
  rw [strandPos_of_mem_Ico _ _ h0 h1, strandPos_of_mem_Ico _ _ h0 h1, hlen, hθ]
  set u := 3 * (θ / (2 * Real.pi)) with hu
  rcases le_or_gt u 1 with hu1 | hu1
  · refine ⟨1, Real.smoothTransition u, u, Or.inl rfl, abs_smoothTransition_sub_lt hu0 hu1, ?_, ?_,
      by simp, by simp⟩
    · rw [strand_cons_of_le _ _ _ hu1, pagePos_halfTurn_zero]; simp
    · rw [strand_cons_of_le _ _ _ hu1, pagePos_halfTurn_one]; simp
  rcases le_or_gt u 2 with hu2 | hu2
  · refine ⟨-1, Real.smoothTransition (u - 1), u - 1, Or.inr rfl,
      abs_smoothTransition_sub_lt (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_le _ _ _ (by linarith), hsw0,
        pagePos_halfTurn_one]
      refine Prod.ext ?_ ?_
      · simp; ring
      · simp
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_le _ _ _ (by linarith), hsw1,
        pagePos_halfTurn_zero]
      refine Prod.ext ?_ ?_ <;> simp
    · have : Real.pi * u = Real.pi * (u - 1) + Real.pi := by ring
      rw [this, Real.cos_add_pi]; ring
    · have : Real.pi * u = Real.pi * (u - 1) + Real.pi := by ring
      rw [this, Real.sin_add_pi]; ring
  · refine ⟨1, Real.smoothTransition (u - 2), u - 2, Or.inl rfl,
      abs_smoothTransition_sub_lt (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_one_le _ _ _ (by linarith),
        strand_cons_of_le _ _ _ (by linarith), hsw0, hsw1, pagePos_halfTurn_zero]
      have : u - 1 - 1 = u - 2 := by ring
      rw [this]; simp
    · rw [strand_cons_of_one_le _ _ _ hu1.le, strand_cons_of_one_le _ _ _ (by linarith),
        strand_cons_of_le _ _ _ (by linarith), hsw1, hsw0, pagePos_halfTurn_one]
      have : u - 1 - 1 = u - 2 := by ring
      rw [this]; simp
    · have : Real.pi * u = Real.pi * (u - 2) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]; ring
    · have : Real.pi * u = Real.pi * (u - 2) + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]; ring

/-- The left trefoil of the source, the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, is isotopic to a closed braid of the
word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands: it winds twice around the axis, and its two strands turn
around each other three half turns the other way than at a generator. -/
theorem exists_isClosedBraid_isotopic_leftTrefoil :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) L ∧
        L.IsotopicB Knot.leftTrefoil := by
  have hρ0 : strandPerm ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 0 = 1 :=
    by decide
  have hρ1 : strandPerm ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 1 = 0 :=
    by decide
  have hf : ∀ k : Fin 2, ∃! c : Fin 1,
      (strandPerm ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))).SameCycle
        ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    revert k
    decide
  have hd : Function.minimalPeriod
      (strandPerm ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))) 0 = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply Function.minimalPeriod_eq_prime
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, Function.iterate_one,
        Function.comp_apply, hρ0, hρ1]
    · rw [Function.IsFixedPt, hρ0]
      decide
  -- the two strands of the trefoil
  have hQ : ∀ k : Fin 2, ContDiff ℝ ∞ (fun θ : ℝ => if k = 0 then
      ((2 : ℝ) + Real.cos (3 * θ / 2), Real.sin (3 * θ / 2)) else
      ((2 : ℝ) - Real.cos (3 * θ / 2), -Real.sin (3 * θ / 2))) := by
    intro k
    have h3 : ContDiff ℝ ∞ fun θ : ℝ => 3 * θ / 2 := (contDiff_const.mul contDiff_id).div_const _
    split_ifs
    · exact (contDiff_const.add (Real.contDiff_cos.comp h3)).prodMk (Real.contDiff_sin.comp h3)
    · exact (contDiff_const.sub (Real.contDiff_cos.comp h3)).prodMk
        (Real.contDiff_sin.comp h3).neg
  have hQρ : ∀ (k : Fin 2) (θ : ℝ), (fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((2 : ℝ) + Real.cos (3 * θ / 2), Real.sin (3 * θ / 2)) else
      ((2 : ℝ) - Real.cos (3 * θ / 2), -Real.sin (3 * θ / 2))) k (θ + 2 * Real.pi) =
      (fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((2 : ℝ) + Real.cos (3 * θ / 2), Real.sin (3 * θ / 2)) else
      ((2 : ℝ) - Real.cos (3 * θ / 2), -Real.sin (3 * θ / 2)))
      (strandPerm ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) k) θ := by
    intro k θ
    have h3 : 3 * (θ + 2 * Real.pi) / 2 = 3 * θ / 2 + Real.pi + 2 * Real.pi := by ring
    have hc : Real.cos (3 * (θ + 2 * Real.pi) / 2) = -Real.cos (3 * θ / 2) := by
      rw [h3, Real.cos_add_two_pi, Real.cos_add_pi]
    have hs : Real.sin (3 * (θ + 2 * Real.pi) / 2) = -Real.sin (3 * θ / 2) := by
      rw [h3, Real.sin_add_two_pi, Real.sin_add_pi]
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hρ0]
      simp [hc, hs]
      ring
    · rw [hρ1]
      simp [hc, hs]
  have hQpos : ∀ (k : Fin 2) (θ : ℝ), 0 < ((fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((2 : ℝ) + Real.cos (3 * θ / 2), Real.sin (3 * θ / 2)) else
      ((2 : ℝ) - Real.cos (3 * θ / 2), -Real.sin (3 * θ / 2))) k θ).1 := by
    intro k θ
    have h1 := Real.neg_one_le_cos (3 * θ / 2)
    have h2 := Real.cos_le_one (3 * θ / 2)
    simp only
    split_ifs <;> simp <;> linarith
  refine ⟨closedBraid _ (fun _ => 0) hf, isClosedBraid_closedBraid _ _ hf, ?_⟩
  · refine isotopic_of_strand_segment _ (fun _ => 0) hf (strandPos _) _ (contDiff_strandPos _) hQ
      (strandPos_add_two_pi _) hQρ
      (fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst _ k θ)) hQpos
      (segment_ne_of_first_turn _ _ _ (strandPos_add_two_pi _) hQρ ?_) _ _ (fun c t => rfl) ?_
    · -- distinct strands do not meet on the way
      intro a ha θ hθ k l hkl heq
      obtain ⟨e, s, x, he, hsx, hp0, hp1, hcos, hsin⟩ := strandPos_inv_cube_first_turn hθ.1 hθ.2
      have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      have key : ∀ h : (1 - a) • strandPos
          ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 0 θ +
          a • ((2 : ℝ) + Real.cos (3 * θ / 2), Real.sin (3 * θ / 2)) =
          (1 - a) • strandPos
          ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) 1 θ +
          a • ((2 : ℝ) - Real.cos (3 * θ / 2), -Real.sin (3 * θ / 2)), False := by
        intro h
        rw [hp0, hp1, hcos, hsin] at h
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at e1 e2
        refine segment_unit_ne_zero ha.2 ha.1 hsx (mul_left_cancel₀ he0 ?_)
          (mul_left_cancel₀ he0 ?_)
        · linear_combination e1
        · linear_combination e2
      fin_cases k <;> fin_cases l
      · exact hkl rfl
      · exact key (by simpa using heq)
      · exact key (by simpa using heq.symm)
      · exact hkl rfl
    · -- the trefoil is the link of its two strands
      intro c t
      rw [hd, Subsingleton.elim c 0]
      have h3 : 3 * (2 * t) / 2 = 3 * t := by ring
      simp [Knot.leftTrefoil, Knot.trefoilCurve, cyl, h3]

/-- **The left trefoil is a closure of `σ₀⁻³`**, the braid `(σ 0)⁻¹ ^ 3` on two strands. -/
theorem isClosure_leftTrefoil :
    IsClosure ((BraidGroup.σ 0)⁻¹ ^ 3 : BraidGroup 2) Knot.leftTrefoil := by
  obtain ⟨L, hL, hiso⟩ := exists_isClosedBraid_isotopic_leftTrefoil
  refine ⟨_, L, ?_, hL, hiso⟩
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [h1, map_pow, map_inv, BraidGroup.mk_of]

/-- **The right trefoil is a closure of `σ₀³`**, the braid `σ 0 ^ 3` on two strands. -/
theorem isClosure_rightTrefoil :
    IsClosure (BraidGroup.σ 0 ^ 3 : BraidGroup 2) Knot.rightTrefoil := by
  obtain ⟨L, hL, hiso⟩ := exists_isClosedBraid_isotopic_leftTrefoil
  refine ⟨_, L.mirror, ?_, hL.mirror, hiso.map _ _ _ _⟩
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  simp only [List.map_cons, List.map_nil, Bool.not_false]
  rw [h1, map_pow, BraidGroup.mk_of]

end ClosedBraid

end Braid
