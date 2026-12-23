/-
The bound at the far points of non-negative domains with corners.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.SURG.TriangleLevels

/-!
# Non-negative domains at far points

Let the weighted far points `z` give weight zero to the periodic domains of a picture at the far
basepoint `p`.  A function that jumps across the circles of the picture by the passages of some
angles changes its alternating sum at each crossing by a number between `-1` and `1`, so up to a
constant and a periodic domain it is one of finitely many.  Hence, if it is non-negative on `z`
and at most `N` at `p`, its values at all far points are bounded by a number that depends on the
picture and on `N` alone, whatever curves miss the compact set of the picture.

## Main results

* `FloerAnalysis.Surgery.exists_far_bound`: the bound.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ} {a : Fin d → Circle → S}
  {c : Fin e → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- The crossings of far data are finitely many. -/
theorem finite_crossings (hfar : HS.IsFarData a c Q K circ lo hi ch q)
    (hA : IsCompact (circleSet a)) (hc : IsClosed (circleSet c)) :
    (circleSet a ∩ circleSet c).Finite := by
  have hiso : ∀ p ∈ circleSet a ∩ circleSet c,
      ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ U ∩ (circleSet a ∩ circleSet c) ⊆ {p} := by
    intro p hp
    obtain ⟨htgt, hzero, hax⟩ := hfar.chart p hp
    refine ⟨Subtype.val '' (ch p).source,
      isOpen_univ.isOpenMap_subtype_val _ (ch p).open_source,
      ⟨_, (ch p).map_target (by rw [htgt]; exact Metric.mem_ball_self one_pos), hzero⟩, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hxA, hxc⟩
    have hz : ch p x ∈ Metric.ball (0 : ℂ) 1 := htgt ▸ (ch p).map_source hx
    obtain ⟨h1, h2⟩ := hax _ hz
    rw [(ch p).left_inv hx] at h1 h2
    have h0 : ch p x = 0 := Complex.ext (h2.1 hxc) (h1.1 hxA)
    rw [mem_singleton_iff, ← hzero, ← h0, (ch p).left_inv hx]
  choose! U hU hpU hone using hiso
  obtain ⟨s, hs⟩ := (hA.inter_right hc).elim_finite_subcover
    (fun p : ↥(circleSet a ∩ circleSet c) => U p.1) (fun p => hU _ p.2)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpU _ hx⟩
  refine (s.finite_toSet.image Subtype.val).subset fun x hx => ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx)
  exact ⟨p, hp, (hone _ p.2 ⟨hxp, hx⟩).symm⟩

/-- A window shorter than a turn counts an angle at most once. -/
theorem windowCount_mem_Icc {θ₁ θ₂ : ℝ} (h₁ : θ₁ ≤ θ₂) (h₂ : θ₂ < θ₁ + 2 * π) (x : ℝ) :
    HS.windowCount θ₁ θ₂ x ∈ Icc (0 : ℤ) 1 := by
  have hπ := Real.two_pi_pos
  have e : (x - θ₁) / (2 * π) = (x - θ₂) / (2 * π) + (θ₂ - θ₁) / (2 * π) := by
    rw [← add_div]
    ring_nf
  have h0 : 0 ≤ (θ₂ - θ₁) / (2 * π) := div_nonneg (sub_nonneg.2 h₁) hπ.le
  have h1 : (θ₂ - θ₁) / (2 * π) < 1 := (div_lt_one hπ).2 (by linarith)
  have hlo := Int.floor_le_floor (show (x - θ₂) / (2 * π) ≤ (x - θ₁) / (2 * π) by linarith)
  have hhi : ⌊(x - θ₁) / (2 * π)⌋ < ⌊(x - θ₂) / (2 * π)⌋ + 2 := Int.floor_lt.2 (by
    push_cast
    linarith [Int.lt_floor_add_one ((x - θ₂) / (2 * π))])
  simp only [HS.windowCount, mem_Icc]
  omega

/-- A function that jumps by the passages of angles and is seen at the far points: its values
there are those of a function on the regions with small alternating sums at the crossings. -/
theorem exists_small_corners (hfar : HS.IsFarData a c Q K circ lo hi ch q) {D : Set S}
    (hDc : IsClosed D) (hD : Disjoint D K) {f : S → ℤ}
    (hconst : ∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u)
    {s s' : Fin d → ℝ}
    (hjump : ∀ k θ, a k (Circle.exp θ) ∉ D →
      a k (Circle.exp θ) ∉ circleSet c → HasJump f (a k) θ (crossCount θ (s k) (s' k))) :
    ∃ (g : S → ℤ) (v : ↥(circleSet a ∩ circleSet c) → ℤ), EqOn g f Q ∧
      (∀ x ∈ univ \ (circleSet a ∪ circleSet c),
        ∀ y ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x, g y = g x) ∧
      (∀ p, v p ∈ Icc (-1 : ℤ) 1) ∧
      ∀ (p : ↥(circleSet a ∩ circleSet c)) (qq : ZMod 4 → S),
        (∀ j, qq j ∈ cornerSet (ch p.1) j) → ∑ j : ZMod 4, (-1) ^ j.val * g (qq j) = v p := by
  obtain ⟨g, hg, hgc, -⟩ := HS.exists_extension f hfar.meets hfar.off (hfar.join D hD) hconst
  have hgA : ∀ x ∉ circleSet a ∪ circleSet c,
      ∀ y ∈ connectedComponentIn (circleSet a ∪ circleSet c)ᶜ x, g y = g x :=
    fun x hx y hy => hgc x ⟨trivial, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  refine ⟨g, fun p => HS.windowCount (lo p.1) (hi p.1) (s (circ p.1)) -
    HS.windowCount (lo p.1) (hi p.1) (s' (circ p.1)), hg, hgc, fun p => ?_, fun p qq hqq => ?_⟩
  · obtain ⟨hlen, θ, hθ, -⟩ := hfar.window p.1 p.2
    have h1 := windowCount_mem_Icc (hθ.1.trans hθ.2).le hlen (s (circ p.1))
    have h2 := windowCount_mem_Icc (hθ.1.trans hθ.2).le hlen (s' (circ p.1))
    simp only [mem_Icc] at h1 h2 ⊢
    omega
  obtain ⟨hlo, hhi⟩ := hfar.ends p.1 p.2
  obtain ⟨h1, h2⟩ := hfar.passage D hDc hD f hconst p.1 p.2 _ _
    (hjump _ _ (fun h => disjoint_left.1 hD h hhi) (disjoint_left.1 hfar.disjoint hhi))
    (hjump _ _ (fun h => disjoint_left.1 hD h hlo) (disjoint_left.1 hfar.disjoint hlo))
  have hquad : ∀ j, ∀ y ∈ cornerSet (ch p.1) j, g y = g (quadrantPoint (ch p.1) j) := by
    rintro j _ ⟨w, hw, rfl⟩
    exact CornerChart.apply_eq_quadrantPoint hgA (hfar.chart p.1 p.2) hw
  have e : ∀ j, g (qq j) = f (q p.1 j) := fun j => by
    rw [hquad j _ (hqq j), ← hquad j _ (hfar.quarter p.1 p.2 j).1, hg (hfar.quarter p.1 p.2 j).2]
  simp only [e]
  rw [sum_neg_one_pow_val_mul fun j => f (q p.1 j), ← HS.crossCount_sub_crossCount]
  linarith

variable [LocallyConnectedSpace S]

/-- **Non-negative domains are bounded at the far points**, by a number of the picture and of the
multiplicity at the basepoint. -/
theorem exists_far_bound (hfar : HS.IsFarData a c Q K circ lo hi ch q)
    (hA : IsCompact (circleSet a)) (hAc : IsClosed (circleSet a)) (hc : IsClosed (circleSet c))
    {z : Finset S} (hzQ : ↑z ⊆ Q)
    (hzmeet : ∀ x ∈ univ \ (circleSet a ∪ circleSet c), ∃ u ∈ z,
      u ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x)
    {p : S} (hp : p ∈ Q)
    (hzero : ∀ φ, IsPeriodicDomain univ (circleSet a) (circleSet c) {p} φ → ∑ u ∈ z, φ u = 0)
    (N : ℤ) :
    ∃ B : ℤ, ∀ D, IsClosed D → Disjoint D K → ∀ f : S → ℤ,
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u) →
      ∀ s s' : Fin d → ℝ, (∀ k θ, a k (Circle.exp θ) ∉ D → a k (Circle.exp θ) ∉ circleSet c →
        HasJump f (a k) θ (crossCount θ (s k) (s' k))) →
      (∀ u ∈ z, 0 ≤ f u) → f p ≤ N → ∀ x ∈ Q, f x ∈ Icc 0 B := by
  classical
  set T := univ \ (circleSet a ∪ circleSet c) with hT
  have : Finite ↥(circleSet a ∩ circleSet c) := (finite_crossings hfar hA hc).to_subtype
  -- the functions on the regions that are zero at the basepoint, by their alternating sums
  set P : (↥(circleSet a ∩ circleSet c) → ℤ) → (S → ℤ) → Prop := fun v φ =>
    φ p = 0 ∧ (∀ x ∈ T, ∀ y ∈ connectedComponentIn T x, φ y = φ x) ∧
      ∀ r (qq : ZMod 4 → S), (∀ j, qq j ∈ cornerSet (ch r.1) j) →
        ∑ j : ZMod 4, (-1) ^ j.val * φ (qq j) = v r with hP
  set φv : (↥(circleSet a ∩ circleSet c) → ℤ) → S → ℤ := fun v =>
    if h : ∃ φ, P v φ then h.choose else 0 with hφv
  obtain ⟨M, hM⟩ := ((Set.Finite.pi fun _ => Set.finite_Icc (-1 : ℤ) 1).image
    fun v => |∑ u ∈ z, φv v u|).bddAbove
  refine ⟨M + z.card * max N 0, fun D hDc hD f hconst s s' hjump hnn hN x hx => ?_⟩
  obtain ⟨g, v, hg, hgc, hv, hsum⟩ := exists_small_corners hfar hDc hD hconst hjump
  -- every far value is one at a point of `z`
  have hrep : ∀ y ∈ Q, ∃ u ∈ z, f y = f u := fun y hy => by
    obtain ⟨u, hu, huy⟩ := hzmeet y (hfar.off hy)
    exact ⟨u, hu, by rw [← hg hy, ← hgc y (hfar.off hy) u huy, hg (hzQ hu)]⟩
  have hf0 : 0 ≤ f p := by
    obtain ⟨u, hu, he⟩ := hrep p hp
    exact he ▸ hnn u hu
  have halt : ∀ k : ℤ, ∑ j : ZMod 4, (-1) ^ j.val * k = 0 := fun k => by
    rw [sum_neg_one_pow_val_mul fun _ => k]
    ring
  have hex : ∃ φ, P v φ := ⟨fun y => g y - g p, sub_self _,
    fun y hy y' hy' => congrArg (· - g p) (hgc y hy y' hy'), fun r qq hqq => by
      simp only [mul_sub, Finset.sum_sub_distrib, halt, hsum r qq hqq, sub_zero]⟩
  obtain ⟨h0, hc0, hs0⟩ : P v (φv v) := by
    simp only [hφv, dif_pos hex]
    exact hex.choose_spec
  have hper : IsPeriodicDomain univ (circleSet a) (circleSet c) {p}
      (fun y => g y - g p - φv v y) := by
    refine isPeriodicDomain_of_isSplit (isSplit_of_forall_exists hAc hc
      (fun y hy y' hy' => by simp only [hgc y hy y' hy', hc0 y hy y' hy'])
      fun r hr => ⟨ch r, hfar.chart r hr, fun qq hqq => ?_⟩) fun y hy => ?_
    · simp only [mul_sub, Finset.sum_sub_distrib, halt, hsum ⟨r, hr⟩ qq hqq, hs0 ⟨r, hr⟩ qq hqq,
        sub_zero, sub_self]
    · obtain rfl : y = p := hy
      rw [h0, sub_self, sub_zero]
  have hz := hzero _ hper
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hz
  have hgf : ∑ u ∈ z, g u = ∑ u ∈ z, f u := Finset.sum_congr rfl fun u hu => hg (hzQ hu)
  rw [hg hp, hgf] at hz
  obtain ⟨u, hu, hxu⟩ := hrep x hx
  refine ⟨hxu ▸ hnn u hu, ?_⟩
  have hle : f u ≤ ∑ y ∈ z, f y := Finset.single_le_sum hnn hu
  have hv' : |∑ y ∈ z, φv v y| ≤ M := hM ⟨v, fun r _ => hv r, rfl⟩
  have hpN : (z.card : ℤ) * f p ≤ z.card * max N 0 :=
    mul_le_mul_of_nonneg_left (hN.trans (le_max_left _ _)) (Int.natCast_nonneg _)
  linarith [le_abs_self (∑ y ∈ z, φv v y)]

end FloerAnalysis.Surgery

end
