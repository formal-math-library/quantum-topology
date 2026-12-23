/-
Tests of component-preserving mutation.
-/
import Canon.Khovanov.Mutation.ComponentPreserving
import Canon.Knot.ConwayMutation.Sanity
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.FurtherTheory.Mutation.Arcs
import Canon.Lemmas.FurtherTheory.Mutation.AxisExchange
import Canon.Lemmas.FurtherTheory.Mutation.FourCircles
import Canon.Lemmas.FurtherTheory.Mutation.TotalLinking
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.MutationModel
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.TopManifold.DomainImage
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of component-preserving mutation

* Every mutant of a knot is component-preserving, and every component-preserving mutant is a
  mutant; the relation is one of isotopy classes.
* The four points on one component are permuted by the turn, and conversely this gives the
  condition; two turns that keep the components give the third.
* The condition is the source's one: keeping outer and turning inner arcs makes components of
  components.
* The condition holds for the turned link as soon as it holds for the link: the partition of the
  four points into components does not change.
* A link without components has no such mutant, and the unknot is none of the left trefoil.
* The three kinds of mutation are the same: component-preserving mutation about any chosen axis
  gives the whole relation.
* The connectivity remark: for a component-preserving turn about the vertical axis an arc at a
  point ends at the crossed or at the horizontal point, and vertical connectivity on both sides is
  not preserved.
* Component-preserving mutants have the same linking numbers after renumbering.  So a link of four
  circles has a mutant that is no component-preserving mutant, and a link is none of itself with
  a component reversed.
* The model link: two strands cross the sphere along the two diagonals.  The turn about the
  vertical axis keeps the components and gives a component-preserving mutant; the turns about the
  two horizontal axes exchange the diagonals and fail.
-/

noncomputable section

namespace KhovanovB.Wehrli

namespace ComponentPreservingTests

open Knot
open scoped Manifold ContDiff
open Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}

/-- The four points are permuted by each half turn. -/
theorem halfTurn_mem (a : Fin 3) {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ mutationPoints) :
    halfTurn a p ∈ mutationPoints := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases a <;> exact ⟨by simpa [halfTurn] using h0, by simpa [halfTurn] using h1,
    by simpa [halfTurn] using h2⟩

/-- Two points of a link that are equal lie on the same component. -/
theorem index_eq {q : M} {i j : Fin n} (hi : q ∈ Set.range (L i)) (hj : q ∈ Set.range (L j)) :
    i = j := by
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, ht⟩ := hj
  exact (L.injective ht.symm).1

/-- Of the four points those on one component are permuted by a turn that keeps the components,
and a turn that permutes them on every component keeps the components. -/
theorem turnKeepsComponents_iff_invariant
    (hL : ∀ p ∈ mutationPoints, φ p ∈ L.carrier) :
    TurnKeepsComponents L φ a ↔
      ∀ i, ∀ p ∈ mutationPoints, φ p ∈ Set.range (L i) → φ (halfTurn a p) ∈ Set.range (L i) := by
  constructor
  · intro h i p hp hi
    obtain ⟨j, hj, hj'⟩ := h p hp
    exact index_eq hi hj ▸ hj'
  · intro h p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hL p hp)
    exact ⟨i, hi, h i p hp hi⟩

/-- If the turns about two axes keep the components, so does the turn about the third. -/
theorem turnKeepsComponents_third {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : TurnKeepsComponents L φ a) (hb : TurnKeepsComponents L φ b) :
    TurnKeepsComponents L φ c := by
  intro p hp
  obtain ⟨i, hi, hi'⟩ := ha p hp
  obtain ⟨j, hj, hj'⟩ := hb (halfTurn a p) (halfTurn_mem a hp)
  have hcomp : halfTurn b (halfTurn a p) = halfTurn c p := by
    ext k
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc <;>
      fin_cases k <;> simp [halfTurn]
  exact ⟨i, hi, by rw [← hcomp, index_eq hi' hj]; exact hj'⟩

/-- The link passes through the four points of the sphere at which it is cut. -/
theorem mem_carrier_of_isMutationAlong (h : L.IsMutationAlong L' φ a)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) : φ p ∈ L.carrier := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  have hn : ‖p‖ = 1 := by
    obtain ⟨h0, h1, h2⟩ := hp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, h0, h1, h2]
    simp [inv_pow]
    norm_num
  exact (hrad p (by simp [hn, hδ])).2 ⟨p, hp, by simp [hn]⟩

/-- A connected set of points of a link lies on one component. -/
theorem subset_range_of_isPreconnected {S : Set M} (hS : IsPreconnected S) (hsub : S ⊆ L.carrier)
    {q : M} (hq : q ∈ S) {j : Fin n} (hj : q ∈ Set.range (L j)) : S ⊆ Set.range (L j) := by
  have := L.t2Space
  obtain ⟨k, hk⟩ := L.exists_subset_range_of_subset_carrier hS ⟨q, hq⟩ hsub
  exact index_eq (hk hq) hj ▸ hk

/-- The two signs of one of the four points. -/
def signs (p : EuclideanSpace ℝ (Fin 3)) : Bool × Bool := (decide (0 < p 0), decide (0 < p 1))

/-- The signs of the coordinates determine one of the four points. -/
theorem eq_of_signs_eq {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (hq : q ∈ mutationPoints) (h : signs p = signs q) : p = q := by
  obtain ⟨p0, p1, p2⟩ := hp
  obtain ⟨q0, q1, q2⟩ := hq
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have key : ∀ x y : ℝ, |x| = (Real.sqrt 2)⁻¹ → |y| = (Real.sqrt 2)⁻¹ →
      decide (0 < x) = decide (0 < y) → x = y := fun x y hx hy hxy => by
    rw [decide_eq_decide] at hxy
    rcases (abs_eq hs.le).1 hx with rfl | rfl <;> rcases (abs_eq hs.le).1 hy with rfl | rfl <;>
      first
        | rfl
        | exfalso
          have := hxy
          simp only [hs, Left.neg_pos_iff, true_iff, iff_true] at this
          linarith
  simp only [signs, Prod.mk.injEq] at h
  ext k
  fin_cases k
  · exact key _ _ p0 q0 h.1
  · exact key _ _ p1 q1 h.2
  · simp [p2, q2]

/-- The signs change under a half turn by those of the turn. -/
theorem signs_halfTurn (a : Fin 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    signs (halfTurn a p) =
      (Bool.xor (decide (a ≠ 0)) (signs p).1, Bool.xor (decide (a ≠ 1)) (signs p).2) := by
  obtain ⟨p0, p1, -⟩ := hp
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  rcases (abs_eq hs.le).1 p0 with h0 | h0 <;> rcases (abs_eq hs.le).1 p1 with h1 | h1 <;>
    fin_cases a <;> simp [signs, halfTurn, h0, h1, hs]

/-- A half turn fixes none of the four points, and two of its orbits exhaust them. -/
theorem orbit_cases (a : Fin 3) {p q r : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (hq : q ∈ mutationPoints) (hr : r ∈ mutationPoints) (h1 : r ≠ p) (h2 : r ≠ halfTurn a p) :
    halfTurn a p ≠ p ∧ (q = p ∨ q = halfTurn a p ∨ q = r ∨ q = halfTurn a r) := by
  have key : ∀ (a : Fin 3) (x y z : Bool × Bool), z ≠ x →
      z ≠ (Bool.xor (decide (a ≠ 0)) x.1, Bool.xor (decide (a ≠ 1)) x.2) →
      (Bool.xor (decide (a ≠ 0)) x.1, Bool.xor (decide (a ≠ 1)) x.2) ≠ x ∧
      (y = x ∨ y = (Bool.xor (decide (a ≠ 0)) x.1, Bool.xor (decide (a ≠ 1)) x.2) ∨ y = z ∨
        y = (Bool.xor (decide (a ≠ 0)) z.1, Bool.xor (decide (a ≠ 1)) z.2)) := by decide
  have hp' := halfTurn_mem a hp
  obtain ⟨k1, k2⟩ := key a (signs p) (signs q) (signs r) (fun e => h1 (eq_of_signs_eq hr hp e))
    (fun e => h2 (eq_of_signs_eq hr hp' (by rw [signs_halfTurn a hp, e])))
  refine ⟨fun e => k1 (by rw [← signs_halfTurn a hp, e]), ?_⟩
  simp only [← signs_halfTurn a hp, ← signs_halfTurn a hr] at k2
  rcases k2 with e | e | e | e
  · exact Or.inl (eq_of_signs_eq hq hp e)
  · exact Or.inr (Or.inl (eq_of_signs_eq hq hp' e))
  · exact Or.inr (Or.inr (Or.inl (eq_of_signs_eq hq hr e)))
  · exact Or.inr (Or.inr (Or.inr (eq_of_signs_eq hq (halfTurn_mem a hr) e)))

/-- A half turn is continuous. -/
theorem continuous_halfTurn (a : Fin 3) : Continuous (halfTurn a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  by_cases hk : k = a <;> simp only [hk, if_true, if_false] <;> fun_prop

/-- A half turn keeps norms. -/
theorem norm_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn a x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = a <;> simp [halfTurn, h]

/-- The four points have norm one. -/
theorem norm_point {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) : ‖p‖ = 1 :=
  FurtherTheory.MutationArcs.norm_eq_one hp

/-- The image of the open ball of coordinates is open. -/
theorem isOpen_image_ball (h : L.IsMutationAlong L' φ a) : IsOpen (φ '' ball 0 1) :=
  TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3)
    (fun x => ⟨OpenPartialHomeomorph.refl _, Set.mem_univ x⟩)
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩)
    h.contMDiff.continuous h.injective _ isOpen_ball

/-- A component of the turned link through one of the four points goes through another. -/
theorem exists_second_point (h : L.IsMutationAlong L' φ a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ mutationPoints) {j : Fin n} (hj : φ p ∈ Set.range (L' j)) :
    ∃ r ∈ mutationPoints, r ≠ p ∧ φ r ∈ Set.range (L' j) := by
  have := L.t2Space
  by_contra hno
  push Not at hno
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  have hball : ∀ x, φ x ∈ φ '' ball 0 1 ↔ ‖x‖ < 1 := fun x => by
    rw [h.injective.mem_set_image, mem_ball_zero_iff]
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hnorm : ∀ r ∈ Set.Ioo (1 - ε) (1 + ε), ‖r • p‖ = r ∧ |r - 1| < δ := fun r hr => by
    have h1 := min_le_left δ (1 / 2)
    have h2 := min_le_right δ (1 / 2)
    obtain ⟨hl, hu⟩ := hr
    rw [← hε] at h1 h2
    refine ⟨?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    rw [norm_smul, norm_point hp, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
  have hseg : ∀ r ∈ Set.Ioo (1 - ε) (1 + ε), φ (r • p) ∈ L'.carrier := fun r hr => by
    obtain ⟨hn, hd⟩ := hnorm r hr
    by_cases hr1 : r < 1
    · have hx : halfTurn a (r • p) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_closedBall_zero_iff, norm_halfTurn, hn]; exact hr1.le
      have h1 := h.carrier_inside _ hx
      have hhh : halfTurn a (halfTurn a (r • p)) = r • p := by
        ext k; by_cases hk : k = a <;> simp [halfTurn, hk]
      rw [hhh] at h1
      rw [h1, hrad _ (by rwa [norm_halfTurn, hn]), norm_halfTurn, hn]
      exact ⟨halfTurn a p, halfTurn_mem a hp,
        by ext k; by_cases hk : k = a <;> simp [halfTurn, hk]⟩
    · rw [h.carrier_outside _ (by rw [hball, hn]; exact hr1), hrad _ (by rwa [hn]), hn]
      exact ⟨p, hp, rfl⟩
  have hsub := subset_range_of_isPreconnected (L := L') (j := j)
    (S := (fun r : ℝ => φ (r • p)) '' Set.Ioo (1 - ε) (1 + ε))
    (isPreconnected_Ioo.image _
      (h.contMDiff.continuous.comp (continuous_id.smul continuous_const)).continuousOn)
    (by rintro _ ⟨r, hr, rfl⟩; exact hseg r hr)
    (q := φ p) ⟨1, ⟨by linarith, by linarith⟩, by simp⟩ hj
  obtain ⟨t₀, ht₀⟩ := hj
  have hcov : ∀ {q : M}, q ∈ Set.range (L' j) → q ≠ φ p →
      q ∈ L' j '' Set.Ioo t₀ (t₀ + 2 * Real.pi) := by
    rintro _ ⟨t, rfl⟩ hne
    obtain ⟨u, hu, he⟩ := (L'.periodic j).exists_mem_Ico (by positivity : 0 < 2 * Real.pi) t t₀
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun e => hne ?_, hu.2⟩, he.symm⟩
    exact he.trans (e ▸ ht₀)
  have hends : ∀ s : ℝ, s ∈ Set.Ioo (-ε) ε → s ≠ 0 →
      φ ((1 + s) • p) ∈ L' j '' Set.Ioo t₀ (t₀ + 2 * Real.pi) := fun s hs hs0 => by
    have hr : 1 + s ∈ Set.Ioo (1 - ε) (1 + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hcov (hsub ⟨_, hr, rfl⟩) fun e => hs0 ?_
    have := congrArg norm (h.injective e)
    rw [(hnorm _ hr).1, norm_point hp] at this
    linarith
  have hin := hends (-(ε / 2)) ⟨by linarith, by linarith⟩ (by linarith)
  have hout := hends (ε / 2) ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_Ioo.image _
    (L'.contMDiff j).continuous.continuousOn
    (φ '' ball 0 1) (φ '' closedBall 0 1)ᶜ (isOpen_image_ball h)
    ((isCompact_closedBall _ _).image h.contMDiff.continuous).isClosed.isOpen_compl
    (by
      rintro _ ⟨t, ht, rfl⟩
      by_contra hc
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
      obtain ⟨x, hx, hxe⟩ := hc.2
      have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
        (not_lt.1 fun hlt => hc.1 ⟨x, mem_ball_zero_iff.2 hlt, hxe⟩)
      have hm : φ x ∈ L.carrier := (h.carrier_outside _ (by rw [hball, hx1]; exact lt_irrefl _)).1
        (hxe ▸ Set.mem_iUnion.2 ⟨j, t, rfl⟩)
      obtain ⟨r, hr, hxr⟩ := (hrad x (by simp [hx1, hδ])).1 hm
      rw [hx1, one_smul] at hxr
      subst hxr
      have hrp : x = p := by
        by_contra hne
        exact hno x hr hne ⟨t, hxe.symm⟩
      obtain ⟨k, hk⟩ := (L'.injective (hxe.symm.trans ((congrArg φ hrp).trans ht₀.symm))).2
      have hk1 : (0 : ℝ) < k * (2 * Real.pi) := by linarith [ht.1]
      have hk2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
      have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      have hkpos : (0 : ℤ) < k := by exact_mod_cast (pos_of_mul_pos_left hk1 h2π.le)
      have hklt : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk2 h2π.le
      omega)
    ⟨_, hin, by
      rw [hball, (hnorm _ ⟨by linarith, by linarith⟩).1]; linarith⟩
    ⟨_, hout, by
      rw [Set.mem_compl_iff, h.injective.mem_set_image, mem_closedBall_zero_iff,
        (hnorm _ ⟨by linarith, by linarith⟩).1]
      linarith⟩
  obtain ⟨x, hx, rfl⟩ := hw1
  exact hw2 ⟨x, ball_subset_closedBall hx, rfl⟩

/-- The turn keeps the components of the turned link as well, so the source's condition may be
read off either of the two links. -/
theorem turnKeepsComponents_turned (h : L.IsMutationAlong L' φ a)
    (hk : TurnKeepsComponents L φ a) : TurnKeepsComponents L' φ a := by
  have := L.t2Space
  intro p hp
  have hout : ∀ {q}, q ∈ mutationPoints → φ q ∉ φ '' ball 0 1 := fun hq => by
    rw [h.injective.mem_set_image, mem_ball_zero_iff, norm_point hq]; exact lt_irrefl _
  have hmem : ∀ {q}, q ∈ mutationPoints → φ q ∈ L'.carrier := fun hq =>
    (h.carrier_outside _ (hout hq)).2 (mem_carrier_of_isMutationAlong h hq)
  have hp' := halfTurn_mem a hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hmem hp)
  obtain ⟨k, hkp⟩ := Set.mem_iUnion.1 (hmem hp')
  by_contra hno
  have hjk : j ≠ k := fun e => hno ⟨j, hj, e ▸ hkp⟩
  have hhh : ∀ x, halfTurn a (halfTurn a x) = x := fun x => by
    ext l; by_cases hl : l = a <;> simp [halfTurn, hl]
  obtain ⟨r, hr, hrp, hrj⟩ := exists_second_point h hp hj
  have hrp' : r ≠ halfTurn a p := fun e => hjk (index_eq (e ▸ hrj) hkp)
  obtain ⟨r', hr', hr'p, hr'k⟩ := exists_second_point h hp' hkp
  have hr'eq : r' = halfTurn a r := by
    rcases (orbit_cases a hp hr' hr hrp hrp').2 with e | e | e | e
    · exact absurd (index_eq hj (e ▸ hr'k)) hjk
    · exact absurd e hr'p
    · exact absurd (index_eq hrj (e ▸ hr'k)) hjk
    · exact e
  have hrk : φ (halfTurn a r) ∈ Set.range (L' k) := hr'eq ▸ hr'k
  -- which of the four points lie on `j` is read off which turned points lie on `k`
  have hcons : ∀ q ∈ mutationPoints,
      φ q ∈ Set.range (L' j) ↔ φ (halfTurn a q) ∈ Set.range (L' k) := fun q hq => by
    rcases (orbit_cases a hp hq hr hrp hrp').2 with rfl | rfl | rfl | rfl
    · exact iff_of_true hj hkp
    · rw [hhh]
      exact iff_of_false (fun e => hjk (index_eq e hkp)) fun e => hjk (index_eq hj e)
    · exact iff_of_true hrj hrk
    · rw [hhh]
      exact iff_of_false (fun e => hjk (index_eq e hrk)) fun e => hjk (index_eq hrj e)
  obtain ⟨i, hi, hi'⟩ := hk p hp
  have hc : ∀ l : Fin n, IsClosed (⋃ m ∈ {m | m ≠ l}, Set.range (L' m)) := fun l =>
    (Set.toFinite _).isClosed_biUnion fun m _ => (L'.isCompact_range_component m).isClosed
  set Z : Set M → Set M := fun T =>
    φ '' (closedBall 0 1 ∩ (fun x => φ (halfTurn a x)) ⁻¹' T)
  have hZ : ∀ T, IsClosed T → IsClosed (Z T) := fun T hT =>
    (((isCompact_closedBall _ _).inter_right (hT.preimage
      (h.contMDiff.continuous.comp (continuous_halfTurn a)))).image
        h.contMDiff.continuous).isClosed
  have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, norm_point hp]
  obtain ⟨w, hwi, hwU, hwV⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (L.contMDiff i).continuous)
    (Z (Set.range (L' k)) ∪ ((φ '' ball 0 1)ᶜ ∩ Set.range (L' j)))
    (Z (⋃ m ∈ {m | m ≠ k}, Set.range (L' m)) ∪
      ((φ '' ball 0 1)ᶜ ∩ ⋃ m ∈ {m | m ≠ j}, Set.range (L' m)))
    ((hZ _ (L'.isCompact_range_component k).isClosed).union
      ((isOpen_image_ball h).isClosed_compl.inter (L'.isCompact_range_component j).isClosed))
    ((hZ _ (hc k)).union ((isOpen_image_ball h).isClosed_compl.inter (hc j)))
    (fun q hq => by
      have hqL : q ∈ L.carrier := Set.mem_iUnion.2 ⟨i, hq⟩
      by_cases hb : q ∈ φ '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hb
        have hx' := ball_subset_closedBall hx
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ((h.carrier_inside x hx').2 hqL)
        by_cases hmk : m = k
        · exact Or.inl (Or.inl ⟨x, ⟨hx', hmk ▸ hm⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨x, ⟨hx', Set.mem_biUnion (x := m) hmk hm⟩, rfl⟩)
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ((h.carrier_outside q hb).2 hqL)
        by_cases hmj : m = j
        · exact Or.inl (Or.inr ⟨hb, hmj ▸ hm⟩)
        · exact Or.inr (Or.inr ⟨hb, Set.mem_biUnion (x := m) hmj hm⟩))
    ⟨φ p, hi, Or.inr ⟨hout hp, hj⟩⟩
    ⟨φ (halfTurn a p), hi', Or.inr ⟨hout hp',
      Set.mem_biUnion (x := k) hjk.symm hkp⟩⟩
  have hwL : w ∈ L.carrier := Set.mem_iUnion.2 ⟨i, hwi⟩
  have hsphere : ∀ {x}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → φ x = w →
      w ∉ φ '' ball 0 1 → x ∈ mutationPoints := fun {x} hx hxw hb => by
    obtain ⟨δ, hδ, hrad⟩ := h.radial
    have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
      (not_lt.1 fun hlt => hb ⟨x, mem_ball_zero_iff.2 hlt, hxw⟩)
    obtain ⟨q, hq, hxq⟩ := (hrad x (by simp [hx1, hδ])).1 (hxw ▸ hwL)
    rwa [hxq, hx1, one_smul]
  rcases hwU with ⟨x, ⟨hx, hxk⟩, rfl⟩ | ⟨hb, hwj⟩ <;>
    rcases hwV with ⟨y, ⟨hy, hyk⟩, hyx⟩ | ⟨hb', hwo⟩
  · obtain rfl := h.injective hyx
    obtain ⟨m, hmk, hm⟩ := Set.mem_iUnion₂.1 hyk
    exact hmk (index_eq hm hxk)
  · obtain ⟨m, hmj, hm⟩ := Set.mem_iUnion₂.1 hwo
    exact hmj (index_eq hm ((hcons x (hsphere hx rfl hb')).2 hxk))
  · obtain ⟨m, hmk, hm⟩ := Set.mem_iUnion₂.1 hyk
    exact hmk (index_eq hm ((hcons y (hsphere hy hyx hb)).1 (hyx ▸ hwj)))
  · obtain ⟨m, hmj, hm⟩ := Set.mem_iUnion₂.1 hwo
    exact hmj (index_eq hm hwj)

/-- The part of the turned link that is made from the `i`-th component of `L`: its part outside
the open ball and the turned image of its part in the closed ball. -/
def turnedComponent (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin 3)
    (i : Fin n) : Set M :=
  (Set.range (L i) \ φ '' ball 0 1) ∪
    (fun x => φ (halfTurn a x)) '' (closedBall 0 1 ∩ φ ⁻¹' Set.range (L i))

/-- If the turn keeps the components, what is made from one component lies on one component. -/
theorem exists_turnedComponent_subset (h : L.IsMutationAlong L' φ a)
    (hk : TurnKeepsComponents L φ a) (i : Fin n) :
    ∃ j, turnedComponent L φ a i ⊆ Set.range (L' j) := by
  have := L.t2Space
  have hk' := turnKeepsComponents_turned h hk
  have hturned : ∀ {m : Fin n} {x : EuclideanSpace ℝ (Fin 3)}, x ∈ closedBall 0 1 →
      φ x ∈ Set.range (L m) → ∃ j, φ (halfTurn a x) ∈ Set.range (L' j) := fun hx hm =>
    Set.mem_iUnion.1 ((h.carrier_inside _ hx).2 (Set.mem_iUnion.2 ⟨_, hm⟩))
  -- on the sphere the two readings agree
  have hsphere : ∀ {x}, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → φ x ∈ L.carrier →
      φ x ∉ φ '' ball 0 1 → x ∈ mutationPoints := fun {x} hx hL hb => by
    obtain ⟨δ, hδ, hrad⟩ := h.radial
    have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
      (not_lt.1 fun hlt => hb ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩)
    obtain ⟨q, hq, hxq⟩ := (hrad x (by simp [hx1, hδ])).1 hL
    rwa [hxq, hx1, one_smul]
  have hagree : ∀ j, ∀ q ∈ mutationPoints,
      φ q ∈ Set.range (L' j) ↔ φ (halfTurn a q) ∈ Set.range (L' j) := fun j q hq => by
    obtain ⟨k, h1, h2⟩ := hk' q hq
    exact ⟨fun e => index_eq e h1 ▸ h2, fun e => index_eq e h2 ▸ h1⟩
  obtain ⟨t, ht⟩ : ∃ q, q ∈ Set.range (L i) := ⟨_, 0, rfl⟩
  let C : Fin n → Set M := fun j =>
    φ '' (closedBall 0 1 ∩ (fun x => φ (halfTurn a x)) ⁻¹' Set.range (L' j)) ∪
      ((φ '' ball 0 1)ᶜ ∩ Set.range (L' j))
  have hC : ∀ j, IsClosed (C j) := fun j =>
    ((((isCompact_closedBall _ _).inter_right
      ((L'.isCompact_range_component j).isClosed.preimage
        (h.contMDiff.continuous.comp (continuous_halfTurn a)))).image
          h.contMDiff.continuous).isClosed).union
      ((isOpen_image_ball h).isClosed_compl.inter (L'.isCompact_range_component j).isClosed)
  have hcover : ∀ q ∈ L.carrier, ∃ j, q ∈ C j := fun q hq => by
    by_cases hb : q ∈ φ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hb
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((h.carrier_inside x (ball_subset_closedBall hx)).2 hq)
      exact ⟨j, Or.inl ⟨x, ⟨ball_subset_closedBall hx, hj⟩, rfl⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((h.carrier_outside q hb).2 hq)
      exact ⟨j, Or.inr ⟨hb, hj⟩⟩
  have huniq : ∀ q ∈ L.carrier, ∀ j k, q ∈ C j → q ∈ C k → j = k := by
    intro q hq j k hj hk
    rcases hj with ⟨x, ⟨hx, hxj⟩, rfl⟩ | ⟨hb, hj⟩
    · rcases hk with ⟨y, ⟨-, hyk⟩, hyx⟩ | ⟨hb, hk⟩
      · obtain rfl := h.injective hyx
        exact index_eq hxj hyk
      · exact index_eq ((hagree j x (hsphere hx hq hb)).2 hxj) hk
    · rcases hk with ⟨y, ⟨hy, hyk⟩, rfl⟩ | ⟨-, hk⟩
      · exact index_eq hj ((hagree k y (hsphere hy hq hb)).2 hyk)
      · exact index_eq hj hk
  obtain ⟨j₀, hj₀⟩ := hcover t (Set.mem_iUnion.2 ⟨i, ht⟩)
  have hall : ∀ q ∈ Set.range (L i), q ∈ C j₀ := fun q hq => by
    by_contra hno
    obtain ⟨w, hwi, hw1, hw2⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (L.contMDiff i).continuous) (C j₀) (⋃ k ∈ {k | k ≠ j₀}, C k) (hC j₀)
      ((Set.toFinite _).isClosed_biUnion fun k _ => hC k)
      (fun w hw => by
        obtain ⟨k, hkw⟩ := hcover w (Set.mem_iUnion.2 ⟨i, hw⟩)
        by_cases hkj : k = j₀
        · exact Or.inl (hkj ▸ hkw)
        · exact Or.inr (Set.mem_biUnion (x := k) hkj hkw))
      ⟨t, ht, hj₀⟩
      (by
        obtain ⟨k, hkq⟩ := hcover q (Set.mem_iUnion.2 ⟨i, hq⟩)
        exact ⟨q, hq, Set.mem_biUnion (x := k) (fun e : k = j₀ => hno (e ▸ hkq)) hkq⟩)
    obtain ⟨k, hkj, hk⟩ := Set.mem_iUnion₂.1 hw2
    exact hkj (huniq w (Set.mem_iUnion.2 ⟨i, hwi⟩) k j₀ hk hw1)
  refine ⟨j₀, ?_⟩
  rintro _ (⟨hq, hb⟩ | ⟨x, ⟨hx, hxi⟩, rfl⟩)
  · rcases hall _ hq with ⟨x, ⟨hx, hxj⟩, rfl⟩ | ⟨-, hj⟩
    · exact (hagree j₀ x (hsphere hx (Set.mem_iUnion.2 ⟨i, hq⟩) hb)).2 hxj
    · exact hj
  · obtain ⟨j, hj⟩ := hturned hx hxi
    exact huniq _ (Set.mem_iUnion.2 ⟨i, hxi⟩) j j₀ (Or.inl ⟨x, ⟨hx, hj⟩, rfl⟩) (hall _ hxi) ▸ hj

/-- The turn keeps the components exactly when what is made from each component of the link, by
keeping its outer arcs and turning its inner arcs, is a whole component of the turned link. -/
theorem turnKeepsComponents_iff_turnedComponent (h : L.IsMutationAlong L' φ a) :
    TurnKeepsComponents L φ a ↔
      ∀ i, ∃ j, Set.range (L' j) = turnedComponent L φ a i := by
  have hhh : ∀ x, halfTurn a (halfTurn a x) = x := fun x => by
    ext k; by_cases hk : k = a <;> simp [halfTurn, hk]
  have hball : ∀ x, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      halfTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx => by
    rwa [mem_closedBall_zero_iff, norm_halfTurn, ← mem_closedBall_zero_iff]
  have h' := ConwayMutationTests.isMutationAlong_symm h
  constructor
  · intro hk i
    obtain ⟨j, hj⟩ := exists_turnedComponent_subset h hk i
    obtain ⟨i', hi'⟩ := exists_turnedComponent_subset h' (turnKeepsComponents_turned h hk) j
    refine ⟨j, Set.Subset.antisymm (fun w hw => ?_) hj⟩
    have hii : i' = i := by
      by_cases hb : L i 0 ∈ φ '' ball 0 1
      · obtain ⟨x, hx, hxe⟩ := hb
        have hx' := ball_subset_closedBall hx
        refine index_eq (L := L) (hi' (Or.inr ⟨halfTurn a x, ⟨hball x hx', hj (Or.inr
          ⟨x, ⟨hx', ⟨0, hxe.symm⟩⟩, rfl⟩)⟩, ?_⟩)) ⟨0, rfl⟩
        show φ (halfTurn a (halfTurn a x)) = L i 0
        rw [hhh, hxe]
      · exact index_eq (hi' (Or.inl ⟨hj (Or.inl ⟨⟨0, rfl⟩, hb⟩), hb⟩)) ⟨0, rfl⟩
    subst hii
    by_cases hb : w ∈ φ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hb
      refine Or.inr ⟨halfTurn a x, ⟨hball x (ball_subset_closedBall hx),
        hi' (Or.inr ⟨x, ⟨ball_subset_closedBall hx, hw⟩, rfl⟩)⟩, ?_⟩
      simp [hhh]
    · exact Or.inl ⟨hi' (Or.inl ⟨hw, hb⟩), hb⟩
  · intro hT
    refine turnKeepsComponents_turned h' fun p hp => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (mem_carrier_of_isMutationAlong h hp)
    obtain ⟨j, hj⟩ := hT i
    have hn := norm_point hp
    refine ⟨j, hj.ge (Or.inl ⟨hi, ?_⟩), hj.ge (Or.inr ⟨p, ⟨by simp [hn], hi⟩, rfl⟩)⟩
    rw [h.injective.mem_set_image, mem_ball_zero_iff, hn]
    exact lt_irrefl _

/-- A component-preserving mutant is a mutant. -/
theorem isMutant_of_componentPreserving (h : IsComponentPreservingMutant L L') :
    L.IsMutant L' := by
  obtain ⟨L₁, L₁', φ, a, h1, ⟨h2, -⟩, h3⟩ := h
  exact ⟨L₁, L₁', φ, a, h1, h2, h3⟩

/-- Every mutant of a knot is component-preserving. -/
theorem componentPreserving_of_knot {K K' : Link (𝓡 3) M 1} (h : K.IsMutant K') :
    IsComponentPreservingMutant K K' := by
  obtain ⟨L₁, L₁', φ, a, h1, h2, h3⟩ := h
  refine ⟨L₁, L₁', φ, a, h1, ⟨h2, fun p hp => ?_⟩, h3⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (mem_carrier_of_isMutationAlong h2 hp)
  obtain ⟨j, hj⟩ :=
    Set.mem_iUnion.1 (mem_carrier_of_isMutationAlong h2 (halfTurn_mem a hp))
  exact ⟨i, hi, Subsingleton.elim j i ▸ hj⟩

/-- Being component-preserving mutants is symmetric: a half turn is its own inverse and keeps the
components of the turned link. -/
theorem componentPreserving_symm (h : IsComponentPreservingMutant L L') :
    IsComponentPreservingMutant L' L := by
  obtain ⟨L₁, L₁', φ, a, h1, ⟨h2, hk⟩, h3⟩ := h
  exact ⟨L₁', L₁, φ, a, h3.symm, ⟨ConwayMutationTests.isMutationAlong_symm h2,
    turnKeepsComponents_turned h2 hk⟩, h1.symm⟩

/-- Isotopic links have the same component-preserving mutants. -/
theorem componentPreserving_of_isotopicB {K K' : Link (𝓡 3) M n} (hK : K.IsotopicB L)
    (h : IsComponentPreservingMutant L L') (hK' : L'.IsotopicB K') :
    IsComponentPreservingMutant K K' := by
  obtain ⟨L₁, L₁', φ, a, h1, h2, h3⟩ := h
  exact ⟨L₁, L₁', φ, a, hK.trans h1, h2, h3.trans hK'⟩

/-- The numbering of the components does not matter for the condition. -/
theorem componentPreserving_reindex (σ τ : Equiv.Perm (Fin n)) :
    (TurnKeepsComponents (L.reindex σ) φ a ↔ TurnKeepsComponents L φ a) ∧
      (L.IsMutationAlong L' φ a → (L.reindex σ).IsMutationAlong (L'.reindex τ) φ a) := by
  refine ⟨⟨fun h p hp => ?_, fun h p hp => ?_⟩, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := h p hp
    exact ⟨σ i, hi⟩
  · obtain ⟨i, hi⟩ := h p hp
    refine ⟨σ.symm i, ?_⟩
    show φ p ∈ Set.range (L (σ (σ.symm i))) ∧ φ (halfTurn a p) ∈ Set.range (L (σ (σ.symm i)))
    rwa [σ.apply_symm_apply]
  · obtain ⟨ε, hε⟩ := h.direction_inside
    exact ⟨h.contMDiff, h.injective, h.mfderiv_injective, by simpa using h.radial,
      by simpa using h.carrier_outside, by simpa using h.carrier_inside,
      fun i t j s => h.direction_outside (σ i) t (τ j) s,
      ε, fun x hx i t j s => hε x hx (σ i) t (τ j) s⟩

/-- The first two components of the model cross the sphere at the two diagonals. -/
theorem model_point_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (η σ τ : Bool) {i : Fin 3} (hi : i ≠ 2) (h : (if i = 0 then 1 else -1) * p 0 = p 1) :
    MutationModel.chart p ∈ Set.range (MutationModel.link η σ τ i) := by
  obtain ⟨h0, -, h2⟩ := hp
  have hsq : 1 / 4 ≤ Real.tan (Real.arctan (p 0)) * Real.tan (Real.arctan (p 0)) := by
    rw [Real.tan_arctan, ← sq, ← sq_abs, h0, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc := Real.cos_arctan_pos (p 0)
  have hpos : 0 < MutationModel.curve η σ τ i (Real.arctan (p 0)) 0 :=
    MutationModel.curve_apply_zero_pos_iff.2 (Or.inr hc)
  have hco : MutationModel.coords (MutationModel.curve η σ τ i (Real.arctan (p 0))) = p := by
    rw [MutationModel.coords_curve_strand η σ τ hi hc.ne',
      MutationModel.height_eq_zero hc hsq, Real.tan_arctan]
    ext k
    fin_cases k <;> simp [← h, h2]
  refine ⟨Real.arctan (p 0), (MutationModel.chart_coords
    (y := MutationModel.link η σ τ i (Real.arctan (p 0))) hpos).symm.trans ?_⟩
  rw [MutationModel.coe_link, hco]

/-- The turn about the vertical axis keeps the components of the model. -/
theorem model_turnKeepsComponents :
    TurnKeepsComponents (MutationModel.link false false false) MutationModel.chart 2 := by
  intro p hp
  have hq := halfTurn_mem 2 hp
  rcases abs_eq_abs.1 (hp.1.trans hp.2.1.symm) with h | h
  · exact ⟨0, model_point_mem hp _ _ _ (by decide) (by simpa using h),
      model_point_mem hq _ _ _ (by decide) (by simpa [halfTurn] using h)⟩
  · exact ⟨1, model_point_mem hp _ _ _ (by decide) (by simpa using (neg_eq_iff_eq_neg.2 h)),
      model_point_mem hq _ _ _ (by decide) (by simp [halfTurn, h])⟩

/-- The turns about the horizontal axes exchange the components of the model. -/
theorem model_not_turnKeepsComponents {a : Fin 3} (ha : a ≠ 2) :
    ¬ TurnKeepsComponents (MutationModel.link false false false) MutationModel.chart a := by
  intro h
  set p : EuclideanSpace ℝ (Fin 3) := !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] with hp'
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hp : p ∈ mutationPoints := by simp [hp', mutationPoints, abs_of_pos hs]
  obtain ⟨i, hi, hi'⟩ := h p hp
  have h0 := index_eq hi (model_point_mem hp false false false (i := 0) (by decide) (by simp [hp']))
  have h1 := index_eq hi' (model_point_mem (halfTurn_mem a hp) false false false (i := 1)
    (by decide) (by fin_cases a <;> simp [hp', halfTurn] at ha ⊢))
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The model link has a component-preserving mutant, the link with the ball turned about the
vertical axis; it has three components. -/
theorem model_componentPreservingMutant :
    IsComponentPreservingMutant (MutationModel.link false false false)
      (MutationModel.link true true false) := by
  have hturn : halfTurn 2 = MutationModel.turn := by
    funext x; ext k; fin_cases k <;> simp [halfTurn, MutationModel.turn]
  refine ⟨_, _, MutationModel.chart, 2, Link.IsotopicB.refl _,
    ⟨⟨MutationModel.contMDiff_chart, MutationModel.injective_chart,
      MutationModel.mfderiv_chart_injective,
      ⟨1 / 10, by norm_num, fun x hx => MutationModel.radial _ _ _ hx⟩,
      fun q hq => MutationModel.carrier_outside hq, fun x _ => ?_,
      fun i t j s e hq => ⟨1, one_pos, ?_⟩,
      ⟨-1, fun x _ i t j s w hi hj hw => ⟨1, one_pos, ?_⟩⟩⟩,
      model_turnKeepsComponents⟩, Link.IsotopicB.refl _⟩
  · rw [hturn]
    exact MutationModel.carrier_inside false false false false x
  · rw [one_smul]
    exact MutationModel.vel_outside e hq
  · rw [hturn] at hj ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one]
    exact MutationModel.vel_inside hi hj hw

/-- A half turn fixes none of the four points. -/
theorem halfTurn_ne (a : Fin 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    halfTurn a p ≠ p := by
  intro hfix
  obtain ⟨h0, h1, h2⟩ := hp
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hfix
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hfix
  fin_cases a <;> simp [halfTurn] at e0 e1 <;>
    first
      | (rw [show p 0 = 0 by linarith, abs_zero] at h0; linarith)
      | (rw [show p 1 = 0 by linarith, abs_zero] at h1; linarith)

/-- The components are matched by a permutation: a component of the turned link is what is made
from one component of the link. -/
theorem exists_componentPermutation (h : L.IsMutationAlong L' φ a)
    (hk : TurnKeepsComponents L φ a) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Set.range (L' (σ i)) = turnedComponent L φ a i := by
  choose f hf using (turnKeepsComponents_iff_turnedComponent h).1 hk
  have hsurj : Function.Surjective f := by
    intro j
    by_cases hb : L' j 0 ∈ φ '' ball 0 1
    · obtain ⟨x, hx, hxe⟩ := hb
      have hhh : halfTurn a (halfTurn a x) = x := ConwayMutationTests.halfTurn_halfTurn a x
      have hx' : halfTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_closedBall_zero_iff, norm_halfTurn]
        exact (mem_ball_zero_iff.1 hx).le
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((h.carrier_inside _ hx').1
        (by rw [hhh, hxe]; exact Set.mem_iUnion.2 ⟨j, 0, rfl⟩))
      exact ⟨i, index_eq (L := L') ((hf i).ge (Or.inr ⟨_, ⟨hx', hi⟩, by rw [← hxe]; simp [hhh]⟩))
        ⟨0, rfl⟩⟩
    · obtain ⟨i, hi⟩ :=
        Set.mem_iUnion.1 ((h.carrier_outside _ hb).1 (Set.mem_iUnion.2 ⟨j, 0, rfl⟩))
      exact ⟨i, index_eq (L := L') ((hf i).ge (Or.inl ⟨hi, hb⟩)) ⟨0, rfl⟩⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hsurj), hf⟩

/-- The velocity of a component run backwards or forwards. -/
theorem velocity_reorient (K : Link (𝓡 3) M n) (e : Fin n → Bool) (i : Fin n) (t : ℝ) :
    (K.reorient e).velocity i t =
      (bif e i then (-1 : ℝ) else 1) • K.velocity i (Link.flip (e i) t) := by
  cases he : e i
  · have hfun : (K.reorient e) i = K i := funext fun u => by simp [he, Link.flip]
    refine (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) hfun).trans ?_
    simp only [cond_false, Link.flip_false]
    exact (one_smul ℝ (K.velocity i t)).symm
  · have hfun : (K.reorient e) i = K i ∘ fun u : ℝ => -u := funext fun u => by
      simp [he, Link.flip_true]
    have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t
        (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id t).neg.hasMFDerivAt
    have hg : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (K i) (-t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) (-t)) :=
      ((K.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) hfun).trans ?_
    rw [(HasMFDerivAt.comp t hg hf).mfderiv]
    simp only [cond_true, neg_smul, one_smul, Link.flip_true]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) (-t)) (1 : ℝ)

/-- Reversing matched components of the two links gives again a mutation along the same
coordinates. -/
theorem isMutationAlong_reorient (h : L.IsMutationAlong L' φ a) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Set.range (L' (σ i)) = turnedComponent L φ a i) (e : Fin n → Bool) :
    (L.reorient e).IsMutationAlong (L'.reorient (e ∘ σ.symm)) φ a := by
  obtain ⟨ε, hε⟩ := h.direction_inside
  set g : Fin n → ℝ := fun i => bif e i then -1 else 1 with hg
  have hg2 : ∀ i, g i * g i = 1 := fun i => by simp [hg]; cases e i <;> simp
  refine ⟨h.contMDiff, h.injective, h.mfderiv_injective, by simpa using h.radial,
    fun q hq => by simpa using h.carrier_outside q hq,
    fun x hx => by simpa using h.carrier_inside x hx, fun i t j s he hq => ?_,
    ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩⟩
  · rw [Link.reorient_apply, Link.reorient_apply] at he
    rw [Link.reorient_apply] at hq
    obtain ⟨c, hc, hv⟩ := h.direction_outside i _ j _ he hq
    have hji : j = σ i :=
      index_eq (L := L') ⟨_, rfl⟩ ((hσ i).ge (Or.inl ⟨⟨_, he.symm⟩, by rwa [he]⟩))
    refine ⟨c, hc, ?_⟩
    rw [velocity_reorient, velocity_reorient, hv]
    simp only [hji, Function.comp_apply, Equiv.symm_apply_apply]
    exact smul_comm _ _ _
  · rw [Link.reorient_apply] at hi hj
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ x
    let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x)
    have hD : D (g i • w) = L.velocity i (Link.flip (e i) t) := by
      refine (map_smul D (g i) w).trans ?_
      have e1 : D w = g i • L.velocity i (Link.flip (e i) t) :=
        hw.trans (velocity_reorient L e i t)
      rw [e1, smul_smul, hg2, one_smul]
    obtain ⟨c, hc, hv⟩ := hε x hx i _ j _ (g i • w) hi hj hD
    have hji : j = σ i :=
      index_eq (L := L') ⟨_, hj⟩ ((hσ i).ge (Or.inr ⟨x, ⟨hx, ⟨_, hi⟩⟩, rfl⟩))
    refine ⟨c, hc, ?_⟩
    have hv' : L'.velocity j (Link.flip ((e ∘ σ.symm) j) s) =
        (((ε : ℤ) : ℝ) * c) • D' (g i • halfTurn a w) :=
      hv.trans (congrArg (fun v => (((ε : ℤ) : ℝ) * c) • D' v)
        (ConwayMutationTests.halfTurn_smul a _ w))
    refine (velocity_reorient L' (e ∘ σ.symm) j s).trans ?_
    show (bif (e ∘ σ.symm) j then (-1 : ℝ) else 1) • L'.velocity j _ =
      (((ε : ℤ) : ℝ) * c) • D' (halfTurn a w)
    rw [hv', map_smul]
    simp only [hji, Function.comp_apply, Equiv.symm_apply_apply]
    rw [smul_smul, smul_smul, mul_right_comm,
      show (bif e i then (-1 : ℝ) else 1) = g i from rfl,
      hg2, one_mul]

/-- The two changes of sign in a quadratic form pick out one pair. -/
theorem sum_flip_pair (m : Fin n → Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) :
    ∑ k, ∑ l, (if k < l then m k l *
      ((1 - (bif decide (k = i) then -1 else 1) * (bif decide (l = i) then -1 else 1)) *
        (1 - (bif decide (k = j) then -1 else 1) * (bif decide (l = j) then -1 else 1))) else 0) =
      if i < j then 4 * m i j else 4 * m j i := by
  have key : ∀ k l : Fin n, (if k < l then m k l *
      ((1 - (bif decide (k = i) then -1 else 1) * (bif decide (l = i) then -1 else 1)) *
        (1 - (bif decide (k = j) then -1 else 1) * (bif decide (l = j) then -1 else 1))) else 0) =
      if k < l ∧ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) then
        (if i < j then 4 * m i j else 4 * m j i) else 0 := by
    intro k l
    by_cases hkl : k < l
    · by_cases hki : k = i <;> by_cases hli : l = i <;> by_cases hkj : k = j <;>
        by_cases hlj : l = j <;> subst_vars <;>
        simp_all [Ne.symm, not_lt.2 (le_of_lt hkl)] <;> ring
    · simp [hkl]
  simp only [key]
  rw [Diagram.sum_sum_ite_lt_pair, if_pos hij]

/-- **Component-preserving mutants have the same linking numbers**, the components being
renumbered. -/
theorem componentPreserving_linkingNumber
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsComponentPreservingMutant K K') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j,
      i ≠ j → K'.sphereLinkingNumber (σ i) (σ j) = K.sphereLinkingNumber i j := by
  obtain ⟨L₁, L₁', ψ, b, h1, ⟨h2, hk⟩, h3⟩ := h
  obtain ⟨σ, hσ⟩ := exists_componentPermutation h2 hk
  refine ⟨σ, fun i j hij => ?_⟩
  rw [← h3.sphereLinkingNumber_eq, h1.sphereLinkingNumber_eq]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h0 => by subst h0; exact i.elim0
  -- the total linking numbers of all reorientations agree
  set S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → (Fin n → Bool) → ℤ :=
    fun J e => ∑ k, ∑ l, if k < l then
      (bif e k then -1 else 1) * (bif e l then -1 else 1) * J.sphereLinkingNumber k l else 0
    with hS
  have htot : ∀ e, S L₁ e = S L₁' (e ∘ σ.symm) := fun e => by
    have := FurtherTheory.MutationLinking.total_eq_of_isMutant hn
      (ConwayMutationTests.isMutant_of_isMutationAlong (isMutationAlong_reorient h2 hσ e))
    simpa only [hS, Link.sphereLinkingNumber_reorient] using this
  have hpair : ∀ (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (p q : Fin n),
      p ≠ q → S J (fun _ => false) - S J (fun k => decide (k = p)) -
        S J (fun k => decide (k = q)) + S J (fun k => decide (k = p) ^^ decide (k = q)) =
        4 * J.sphereLinkingNumber p q := by
    intro J p q hpq
    have hsum := sum_flip_pair (fun k l => J.sphereLinkingNumber k l) hpq
    rw [J.sphereLinkingNumber_symm q p, ite_self] at hsum
    rw [← hsum]
    simp only [hS, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k < l <;> simp only [hkl, if_true, if_false]
    · cases decide (k = p) <;> cases decide (k = q) <;> cases decide (l = p) <;>
        cases decide (l = q) <;> simp <;> ring
    · simp
  have e1 := hpair L₁ i j hij
  have e2 := hpair L₁' (σ i) (σ j) (σ.injective.ne hij)
  have hind : ∀ p, (fun k => decide (σ.symm k = p)) = fun k => decide (k = σ p) := fun p =>
    funext fun k => by simp [Equiv.symm_apply_eq]
  simp only [htot, Function.comp_def, hind] at e1
  have hind' : (fun k => decide (σ.symm k = i) ^^ decide (σ.symm k = j)) =
      fun k => decide (k = σ i) ^^ decide (k = σ j) := funext fun k => by
    simp [Equiv.symm_apply_eq]
  rw [hind'] at e1
  linarith

open FurtherTheory in
/-- The turn about the vertical axis keeps the components of the four circles. -/
theorem fourCircles_turnKeepsComponents (s : Bool) :
    TurnKeepsComponents (FourCircles.link s) MutationModel.chart 2 := by
  intro p hp
  refine ⟨if p 0 = p 1 then 0 else 1, FourCircles.point_mem s hp, ?_⟩
  have := FourCircles.point_mem s (halfTurn_mem 2 hp)
  simpa [halfTurn] using this

open FurtherTheory in
/-- The four circles are a component-preserving mutant of themselves. -/
theorem fourCircles_componentPreserving_self (s : Bool) :
    IsComponentPreservingMutant (FourCircles.link s) (FourCircles.link s) :=
  ⟨_, _, MutationModel.chart, 2, Link.IsotopicB.refl _,
    ⟨FourCircles.isMutationAlong_two s, fourCircles_turnKeepsComponents s⟩,
    Link.IsotopicB.refl _⟩

open FurtherTheory in
/-- A mutant that is no component-preserving mutant: the turn exchanges the great circles, and
afterwards no circle links the three others. -/
theorem fourCircles_not_componentPreserving :
    (FourCircles.link false).IsMutant (FourCircles.link true) ∧
      ¬ IsComponentPreservingMutant (FourCircles.link false) (FourCircles.link true) := by
  refine ⟨ConwayMutationTests.isMutant_of_isMutationAlong (FourCircles.isMutationAlong_zero false),
    fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := componentPreserving_linkingNumber h
  have hne : ∀ j, j ≠ 0 → (FourCircles.link true).sphereLinkingNumber (σ 0) (σ j) ≠ 0 := by
    intro j hj
    rw [hσ 0 j hj.symm]
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · simp [FourCircles.linking_A_B]
    · simp [FourCircles.linking_A_inner]
    · simp [FourCircles.linking_A_outer]
  have key : ∀ p q : Fin 4, p ≠ q → σ 0 = p →
      (FourCircles.link true).sphereLinkingNumber p q = 0 → False := by
    intro p q hpq h0 hlk
    refine hne (σ.symm q) (fun he => hpq ?_) (by rw [h0, σ.apply_symm_apply]; exact hlk)
    rw [← h0, ← he, σ.apply_symm_apply]
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) (σ 0) with e | e | e | e
  · exact key 0 2 (by decide) e FourCircles.linking_turned_A_inner
  · exact key 1 3 (by decide) e FourCircles.linking_turned_B_outer
  · exact key 2 0 (by decide) e
      (by rw [Link.sphereLinkingNumber_symm, FourCircles.linking_turned_A_inner])
  · exact key 3 1 (by decide) e
      (by rw [Link.sphereLinkingNumber_symm, FourCircles.linking_turned_B_outer])

open FurtherTheory in
/-- The orientation counts: reversing one great circle alone gives no component-preserving
mutant. -/
theorem fourCircles_not_componentPreserving_reorient :
    ¬ IsComponentPreservingMutant (FourCircles.link false)
      ((FourCircles.link false).reorient fun i => decide (i = 0)) := by
  intro h
  have := MutationLinking.total_eq_of_isMutant (by norm_num) (isMutant_of_componentPreserving h)
  simp only [Link.sphereLinkingNumber_reorient, Fin.sum_univ_four] at this
  simp [FourCircles.linking_A_B, FourCircles.linking_A_inner, FourCircles.linking_A_outer] at this

/-- **The three kinds of mutation are the same**: the component-preserving mutants are those by
turns about one chosen axis, here the vertical one. -/
theorem componentPreserving_iff_vertical :
    IsComponentPreservingMutant L L' ↔
      ∃ (L₁ L₁' : Link (𝓡 3) M n) (ψ : EuclideanSpace ℝ (Fin 3) → M), L.IsotopicB L₁ ∧
        (L₁.IsMutationAlong L₁' ψ 2 ∧ TurnKeepsComponents L₁ ψ 2) ∧ L₁'.IsotopicB L' := by
  refine ⟨?_, fun ⟨L₁, L₁', ψ, h⟩ => ⟨L₁, L₁', ψ, 2, h⟩⟩
  rintro ⟨L₁, L₁', ψ, b, h1, ⟨h2, hk⟩, h3⟩
  obtain ⟨G, hG⟩ := FurtherTheory.MutationAxes.exists_isAxisChange b
  refine ⟨L₁, L₁', ψ ∘ G, h1, ⟨hG.isMutationAlong h2, fun p hp => ?_⟩, h3⟩
  obtain ⟨i, hi, hi'⟩ := hk (G p) ((hG.points p).2 hp)
  exact ⟨i, hi, by rwa [Function.comp_apply, hG.turn]⟩

open FurtherTheory.MutationArcs in
/-- **Vertical connectivity on both sides is not component-preserving**: if the arc inside and
the arc outside at a point end at one point, the turn must take the one end to the other. -/
theorem halfTurn_eq_of_arcs (h : L.IsMutationAlong L' φ a) (hk : TurnKeepsComponents L φ a)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) (hpq : p ≠ q) {To Ti : Set M}
    (ho : IsArc L φ (φ '' ball 0 1)ᶜ p q To) (hi : IsArc L φ (φ '' closedBall 0 1) p q Ti) :
    halfTurn a p = q := by
  obtain ⟨i, hpi, hri⟩ := hk p hp
  obtain ⟨-, he⟩ := range_subset_of_arcs h (h.injective.ne hpq) ho hi hpi
  rcases he.le ⟨hri, _, halfTurn_mem a hp, rfl⟩ with e | e
  · exact absurd (h.injective e) (halfTurn_ne a hp)
  · exact h.injective e

open FurtherTheory.MutationArcs in
/-- **The connectivity remark**: at each point of a component-preserving turn about the vertical
axis one of the two arcs ends at the crossed point or at the horizontal one. -/
theorem crossed_or_horizontal (h : L.IsMutationAlong L' φ 2) (hk : TurnKeepsComponents L φ 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    ∃ S T, (S = (φ '' ball 0 1)ᶜ ∨ S = φ '' closedBall 0 1) ∧
      (IsArc L φ S p (halfTurn 2 p) T ∨ IsArc L φ S p (halfTurn 1 p) T) := by
  obtain ⟨q, hq, q', hq', hqp, hq'p, ⟨T, hT⟩, T', hT'⟩ := exists_arcs h hp
  have key : ∀ r ∈ mutationPoints, r ≠ p →
      r = halfTurn 2 p ∨ r = halfTurn 1 p ∨ r = halfTurn 0 p := by
    intro r hr hrp
    by_contra hc
    push Not at hc
    have h1 : halfTurn 1 p ≠ halfTurn 2 p := fun e => by
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      obtain ⟨-, h1, -⟩ := hp
      simp [halfTurn] at e1
      rw [show p 1 = 0 by linarith, abs_zero] at h1
      have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      linarith
    rcases (orbit_cases 2 hp hr (halfTurn_mem 1 hp) (halfTurn_ne 1 hp) h1).2 with e | e | e | e
    · exact hrp e
    · exact hc.1 e
    · exact hc.2.1 e
    · exact hc.2.2 (e.trans (by ext k; fin_cases k <;> simp [halfTurn]))
  rcases key q hq hqp with rfl | rfl | rfl
  · exact ⟨_, T, Or.inl rfl, Or.inl hT⟩
  · exact ⟨_, T, Or.inl rfl, Or.inr hT⟩
  rcases key q' hq' hq'p with rfl | rfl | rfl
  · exact ⟨_, T', Or.inr rfl, Or.inl hT'⟩
  · exact ⟨_, T', Or.inr rfl, Or.inr hT'⟩
  have := halfTurn_eq_of_arcs h hk hp hqp.symm hT hT'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) this
  obtain ⟨h0, -, -⟩ := hp
  simp [halfTurn] at e0
  rw [show p 0 = 0 by linarith, abs_zero] at h0
  have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- A link without components has no component-preserving mutant. -/
theorem not_componentPreserving_of_no_components (L L' : Link (𝓡 3) M 0) :
    ¬ IsComponentPreservingMutant L L' := by
  rintro ⟨L₁, L₁', φ, a, -, ⟨-, hk⟩, -⟩
  have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  obtain ⟨i, -⟩ := hk !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    (by simp [mutationPoints, abs_of_pos hs])
  exact i.elim0

open Diagram Module in
/-- The unknot is no component-preserving mutant of the left trefoil. -/
theorem leftTrefoil_not_componentPreserving_unknot :
    ¬ IsComponentPreservingMutant leftTrefoil.toSphere unknot.toSphere := by
  intro hc
  have h := isMutant_of_componentPreserving hc
  obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := Link.IsMutant.exists_turnedPair h
  obtain ⟨D₀, o₀, hD₀, hP₀⟩ : ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o unknot.toSphere ∧ P.numCrossings = 0 ∧ P.loops = 1 := by
    refine ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      fun d => d.1.elim0, fun c => c.elim0, 1⟩, ⟨fun d => d.1.elim0, fun d => d.1.elim0,
      fun d => d.1.elim0, fun _ => true⟩, ?_, rfl, rfl⟩
    have h1 : unlink 1 = unknot := by
      refine Link.ext fun i t => ?_
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
      rw [Fin.val_zero, unlinkCurve_zero]
    rw [← h1]
    exact PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  have hD := PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere
  obtain ⟨e⟩ := T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD hD₀ (-3) (-9)
  have hr := e.finrank_eq
  rw [KhovanovB.finrank_homology_of_crossingless_loop (ZMod 2) hP₀.1 hP₀.2] at hr
  simp only [show ¬((-3 : ℤ) = 0) by decide, false_and, if_false] at hr
  rw [KhovanovB.finrank_homology_of_forall_ne (ZMod 2) hD.isPlanar] at hr
  · revert hr
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  all_goals decide +kernel

end ComponentPreservingTests

end KhovanovB.Wehrli

end
