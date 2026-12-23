/-
The direction in which the circles with a braid inserted run through the bent box of the braid,
the reversed circles, and the closed components of a link and of a link obtained from it by the
insertion of a pure braid.
-/
import Canon.Lemmas.Clasper.PureBraidOutside
import Canon.Lemmas.Knot.Isotopy

/-!
# Direction of the circles through the bent box

The circles `Clasper.braidCircles w` contain the geometric braid of the word `w`, bent over half
a turn by `Clasper.sectorMap`.  As the parameter of a circle grows, the circle runs through the
bent box from the image of the top face to the image of the bottom face; the reversed circles
run through it the other way.

## Main results

* `Clasper.braidCircles_eq_sectorMap`: the points of the circles in the bent box, as images of
  points of the box at the corresponding height.
* `Clasper.braidCircles_height_antitone`: while a circle stays in the bent box, the height of
  its point in the box does not increase.
* `Clasper.reverse_braidCircles_height_lt`: a reversed circle passes through the bent box
  upwards.
* `Clasper.isBraidInsertion_reverse_braidCircles`: the reversed circles of a word are obtained
  from the reversed concentric circles by the insertion of the braid of the word.
* `Clasper.Link.IsBraidInsertion.circle_mem_iff_of_isClopen`: a closed component of a link and
  of a link obtained from it by the insertion of a pure braid lies on the same side of a set
  that is open and closed.
-/

open scoped Manifold ContDiff

namespace Clasper

section Direction

open Braid Braid.ClosedBraid

variable {n : ℕ}

/-- During the first half turn the point of the circle `k` at the angle `θ` is the image, under
the bending map, of the point of the strand `k` of the geometric braid at the height
`1 - θ / π`, which lies in the box. -/
theorem braidCircles_eq_sectorMap (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ∃ p ∈ braidBox n, p 2 = 1 - θ / Real.pi ∧ sectorMap p = braidCircles w hw k θ := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ θ / Real.pi := by positivity
  have hs1 : θ / Real.pi ≤ 1 := (div_le_one hpi).2 h1
  refine ⟨_, geometricBraid_subset_braidBox w (strand_mem_geometricBraid w k hs0 hs1), by simp,
    ?_⟩
  rw [sectorMap_strand w k hs0 hs1, braidCircles_apply]
  congr 2 <;> field_simp

/-- A point of the circle `k` that is the image of the point `p` under the bending map is at an
angle that differs from `π (1 - p 2)` by full turns. -/
theorem exists_int_of_sectorMap_eq_braidCircles (w : List (Fin (n - 1) × Bool))
    (hw : strandPerm w = 1) (k : Fin n) {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : sectorMap p = braidCircles w hw k t) :
    ∃ m : ℤ, t = Real.pi * (1 - p 2) + m * (2 * Real.pi) := by
  rw [braidCircles_apply] at h
  obtain ⟨-, m, hm⟩ := cyl_eq_cyl (halfTurnStrand_fst_pos w k t) (Real.exp_pos _) h.symm
  exact ⟨m, by linarith⟩

/-- During the second half of every turn the circles are outside the bent box. -/
theorem braidCircles_notMem_sectorMap_image (w : List (Fin (n - 1) × Bool))
    (hw : strandPerm w = 1) (k : Fin n) {θ : ℝ} (m : ℤ) (h1 : Real.pi < θ)
    (h2 : θ < 2 * Real.pi) :
    braidCircles w hw k (θ + m * (2 * Real.pi)) ∉ sectorMap '' braidBox n := by
  rintro ⟨q, hq, e⟩
  obtain ⟨m', hm'⟩ := exists_int_of_sectorMap_eq_braidCircles w hw k e
  have hpi := Real.pi_pos
  have hq0 : 0 ≤ q 2 := hq.2.2.2.2.1
  have hq1 : q 2 ≤ 1 := hq.2.2.2.2.2
  have hd : θ - Real.pi * (1 - q 2) = ((m' - m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have hlo : 0 < ((m' - m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← hd]
    nlinarith
  have hhi : ((m' - m : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← hd]
    nlinarith
  have h3 : (0 : ℝ) < ((m' - m : ℤ) : ℝ) := by
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  have h4 : ((m' - m : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right hhi (by positivity)
  have h5 : 0 < m' - m := by exact_mod_cast h3
  have h6 : m' - m < 1 := by exact_mod_cast h4
  omega

/-- **The circles run downwards through the bent box.** While the circle `k` stays in the image
of the box under the bending map, from a parameter `s` to a later parameter `t`, the height in
the box of its point does not increase. -/
theorem braidCircles_height_antitone (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) {s t : ℝ} (hst : s ≤ t)
    (hin : ∀ u, s ≤ u → u ≤ t → braidCircles w hw k u ∈ sectorMap '' braidBox n)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ braidBox n) (hq : q ∈ braidBox n)
    (hps : sectorMap p = braidCircles w hw k s) (hqt : sectorMap q = braidCircles w hw k t) :
    q 2 ≤ p 2 := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_int_of_sectorMap_eq_braidCircles w hw k hps
  obtain ⟨m', hm'⟩ := exists_int_of_sectorMap_eq_braidCircles w hw k hqt
  have hp0 : 0 ≤ p 2 := hp.2.2.2.2.1
  have hp1 : p 2 ≤ 1 := hp.2.2.2.2.2
  have hq0 : 0 ≤ q 2 := hq.2.2.2.2.1
  have hq1 : q 2 ≤ 1 := hq.2.2.2.2.2
  -- the two parameters lie in the same turn
  have hmm : m = m' := by
    by_contra hne
    have hle : m ≤ m' := by
      by_contra hgt
      have h1 : (m' : ℝ) + 1 ≤ m := by exact_mod_cast not_le.1 hgt
      nlinarith
    have hlt : (m : ℝ) + 1 ≤ m' := by exact_mod_cast lt_of_le_of_ne hle hne
    refine braidCircles_notMem_sectorMap_image w hw k (θ := 3 * Real.pi / 2) m (by linarith)
      (by linarith) (hin _ ?_ ?_)
    · rw [hm]
      nlinarith
    · rw [hm']
      nlinarith
  subst hmm
  rw [hm, hm'] at hst
  nlinarith

/-- **The reversed circles run upwards through the bent box.** The reversed circle `k` stays in
the image of the box under the bending map between the parameters `-π / 2` and `-π / 4`, and it
is higher in the box at the later parameter. -/
theorem reverse_braidCircles_height_lt (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (k : Fin n) :
    (∀ u, -(Real.pi / 2) ≤ u → u ≤ -(Real.pi / 4) →
      (braidCircles w hw).reverse k u ∈ sectorMap '' braidBox n) ∧
    ∃ p ∈ braidBox n, ∃ q ∈ braidBox n,
      sectorMap p = (braidCircles w hw).reverse k (-(Real.pi / 2)) ∧
      sectorMap q = (braidCircles w hw).reverse k (-(Real.pi / 4)) ∧ p 2 < q 2 := by
  have hpi := Real.pi_pos
  refine ⟨fun u h1 h2 => ?_, ?_⟩
  · obtain ⟨p, hp, -, e⟩ := braidCircles_eq_sectorMap w hw k (θ := -u) (by linarith) (by linarith)
    exact ⟨p, hp, e⟩
  · obtain ⟨p, hp, hp2, ep⟩ := braidCircles_eq_sectorMap w hw k (θ := Real.pi / 2)
      (by positivity) (by linarith)
    obtain ⟨q, hq, hq2, eq⟩ := braidCircles_eq_sectorMap w hw k (θ := Real.pi / 4)
      (by positivity) (by linarith)
    refine ⟨p, hp, q, hq, by simpa using ep, by simpa using eq, ?_⟩
    rw [hp2, hq2]
    have e1 : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp
    have e2 : Real.pi / 4 / Real.pi = 1 / 4 := by field_simp
    rw [e1, e2]
    norm_num

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- The reversed circles that contain the geometric braid of a word for the pure braid `b` are
obtained from the reversed concentric circles by the insertion of `b`: inside the cylinder, the
bent box, only the images of the links are compared. -/
theorem isBraidInsertion_reverse_braidCircles {w : List (Fin (n - 1) × Bool)}
    {b : PureBraidGroup n} (hw : BraidGroup.mk n (FreeGroup.mk w) = b) :
    (Link.ofLink (braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).reverse :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n).IsBraidInsertion
      (Manifold.Orientation.euclidean 3)
      (Link.ofLink (braidCircles w (strandPerm_eq_one_of_mk_eq hw)).reverse) b := by
  refine Link.isBraidInsertion_of_word w sectorMap hw
    contDiff_sectorMap.contMDiff preserves_sectorMap (injOn_sectorMap n) ?_ ?_
    (fun j => j.elim0) fun j s h => ?_
  · rw [Link.carrier_eq_toLink_carrier, Link.toLink_ofLink, Knot.Link.carrier_reverse]
    exact braidCircles_carrier_inter [] strandPerm_nil
  · rw [Link.carrier_eq_toLink_carrier, Link.toLink_ofLink, Knot.Link.carrier_reverse]
    exact braidCircles_carrier_inter w (strandPerm_eq_one_of_mk_eq hw)
  · exact braidCircles_eq_of_notMem w (strandPerm_eq_one_of_mk_eq hw) j (-s) h

end Direction

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}
  {o : Manifold.Orientation I M}

/-- A closed component of a link and of a link obtained from it by the insertion of a pure braid
lies on the same side of a set that is open and closed: the two components share a point, and
each of them is connected. -/
theorem IsBraidInsertion.circle_mem_iff_of_isClopen {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b) {A : Set M} (hA : IsClopen A)
    (j : Fin c) : (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  obtain ⟨s₀, t₀, e⟩ := h.exists_circle_eq j
  have hc : ∀ γ₁ : Link I M P c, IsPreconnected (Set.range (γ₁.toFun j)) := fun γ₁ =>
    isPreconnected_range (γ₁.toLink.contMDiff j).continuous
  constructor
  · intro hγ s
    exact (hc γ').subset_isClopen hA ⟨γ'.toFun j s₀, ⟨s₀, rfl⟩, e ▸ hγ t₀⟩ ⟨s, rfl⟩
  · intro hγ' t
    exact (hc γ).subset_isClopen hA ⟨γ.toFun j t₀, ⟨t₀, rfl⟩, e ▸ hγ' s₀⟩ ⟨t, rfl⟩

end Link

end Clasper
