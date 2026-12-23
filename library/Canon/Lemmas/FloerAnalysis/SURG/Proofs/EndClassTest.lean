/-
The only non-negative domain at the top crossings of three families of nearly equal graphs.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.SegmentJumps

/-!
# Windows of three top crossings

In a band about the first circle let the second one be the graph of `g`, the third that of `h`,
and let `u < q < p` be angles at which `g` rises through zero, `h` does and `h` rises through `g`.
Below `g` and above `0` and `h` over `[u, p]` is then a triangle.  On a fibre left of `u` with
`h < g < 0` and on one right of `p` with `0 < g < h` a non-negative triangle domain with these
vertices that is zero above and below has only the jumps of the short edges.  So if this happens
for every circle, and one value is seen at all those ends, such a domain is unique.

## Main definitions

* `FloerAnalysis.Surgery.IsTopWindow`: the two graphs over a window of angles.

## Main results

* `FloerAnalysis.HS.eq_of_hasJump_zero_on`: one value on a preconnected open set without jumps.
* `FloerAnalysis.Surgery.IsTopWindow.passages_eq`: the short edges.
* `FloerAnalysis.Surgery.eq_of_topWindows`: uniqueness.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace HS

/-- **One value without jumps.**  On a preconnected open set a function constant on the regions
of finitely many families that jumps nowhere off the finite set `Z` there has one value. -/
theorem eq_of_hasJump_zero_on {ι : Type*} [Finite ι] {C : ι → Fin d → Circle → S}
    (hC : ∀ i, IsCurveFamily (C i)) {Z : Set S} (hZ : Z.Finite)
    (hCZ : ∀ i i', i ≠ i' → circleSet (C i) ∩ circleSet (C i') ⊆ Z) {g : S → ℤ}
    (hg : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
      ∀ u' ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, g u' = g u)
    {K : Set S} (hKo : IsOpen K) (hK : IsPreconnected K)
    (hjump : ∀ i k θ, C i k (Circle.exp θ) ∈ K → C i k (Circle.exp θ) ∉ Z →
      HasJump g (C i k) θ 0)
    {y y' : S} (hy : y ∈ K) (hyU : y ∉ (⋃ i, circleSet (C i)) ∪ Z) (hy' : y' ∈ K)
    (hy'U : y' ∉ (⋃ i, circleSet (C i)) ∪ Z) : g y = g y' := by
  set U := ⋃ i, circleSet (C i) with hU
  have hclosed : ∀ i, IsClosed (circleSet (C i)) := fun i =>
    isClosed_iUnion_of_finite fun k => (isCompact_range ((hC i).continuous k)).isClosed
  have hUc : IsClosed U := isClosed_iUnion_of_finite hclosed
  have hKZ : IsPreconnected (K \ Z) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
      hKo hK (fun x _ => BoundarylessManifold.isInteriorPoint' x) hZ
  have key : ∀ x ∈ K \ Z, x ∈ closure Uᶜ ∧ ∃ V ∈ 𝓝 x, ∃ l, ∀ z ∈ V ∩ Uᶜ, g z = l := by
    intro x hx
    by_cases hxU : x ∈ U
    swap
    · exact ⟨subset_closure hxU, _, eventually_eq_of_components hUc hg hxU, g x,
        fun z hz => hz.1⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hxi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have hW : IsClosed (Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i')) :=
      hZ.isClosed.union (isClosed_iUnion_of_finite fun i' =>
        isClosed_iUnion_of_finite fun _ => hclosed i')
    have hxW : C i k (Circle.exp θ) ∉ Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i') := by
      rintro (h | h)
      · exact hx.2 h
      · obtain ⟨i', hne, h'⟩ := mem_iUnion₂.1 h
        exact hx.2 (hCZ i i' hne.symm ⟨hxi, h'⟩)
    have hUW : U ⊆ circleSet (C i) ∪ (Z ∪ ⋃ (i' : ι) (_ : i' ≠ i), circleSet (C i')) := by
      intro z hz
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
      by_cases hne : i' = i
      · exact Or.inl (hne ▸ hi')
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i', hne, hi'⟩))
    obtain ⟨hcl, l, hl⟩ := exists_eventually_eq_of_hasJump_zero hUc hg (hC i) hW
      (subset_iUnion (fun i => circleSet (C i)) i) hUW hxW (hjump i k θ hx.1 hx.2)
    exact ⟨hcl, _, hl, l, fun z hz => hz.1 hz.2⟩
  exact eq_of_forall_exists_nhds_eq hKZ (fun x hx => (key x hx).1) (fun x hx => (key x hx).2)
    ⟨⟨hy, fun h => hyU (Or.inr h)⟩, fun h => hyU (Or.inl h)⟩
    ⟨⟨hy', fun h => hy'U (Or.inr h)⟩, fun h => hy'U (Or.inl h)⟩

end HS

namespace Surgery

open Isotopy (IsBand IsStrand IsPositiveAt)

/-- A short path of angles passes nothing beside it. -/
theorem crossCount_eq_zero_of_forall {θ s t : ℝ} (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, Circle.exp x ≠ Circle.exp θ) : crossCount θ s t = 0 := by
  have hp : 0 < 2 * π := by positivity
  set n : ℤ := toIcoDiv hp s θ
  have hmod := toIcoMod_mem_Ico hp s θ
  have he : toIcoMod hp s θ = θ - n * (2 * π) := by rw [toIcoMod, zsmul_eq_mul]
  rw [he] at hmod
  have ht : t < θ - n * (2 * π) := by
    by_contra hle
    exact h _ ⟨hmod.1, not_lt.1 hle⟩ (Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩)
  have hfl : ∀ x, s ≤ x → x ≤ t → ⌊(x - θ) / (2 * π)⌋ = -n - 1 := fun x h1 h2 => by
    rcases eq_or_lt_of_le hmod.1 with heq | hlt
    · exact absurd (Circle.exp_eq_exp.2 ⟨-n, by push_cast; linarith⟩)
        (h s ⟨le_rfl, hst⟩)
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hp]
      push_cast
      nlinarith [hmod.2]
    · rw [div_lt_iff₀ hp]
      push_cast
      nlinarith
  rw [crossCount, hfl t hst le_rfl, hfl s le_rfl hst, sub_self]

/-- In the band `G` about the circle `a k` the circles `b k` and `c k` are the graphs of `g` and
`h`, the only curves over the window from `φ₁` to `φ₂`; they bound a triangle over `[u, p]`, and
at the ends of the window their heights are ordered as on its two sides. -/
structure IsTopWindow (G : ℝ × ℝ → S) (a b c : Fin d → Circle → S) (k : Fin d)
    (u q p φ₁ φ₂ ρ : ℝ) (g h : ℝ → ℝ) : Prop where
  /-- It is a band. -/
  isBand : IsBand G
  /-- It is positive. -/
  positive : IsPositiveAt G 0
  /-- The triangle. -/
  strand : IsStrand u q p g h
  /-- The upper graph is smooth. -/
  smooth_upper : ContDiff ℝ 1 g
  /-- The lower graph is smooth. -/
  smooth_lower : ContDiff ℝ 1 h
  /-- The window starts before the triangle. -/
  lt_left : φ₁ < u
  /-- It ends after it. -/
  lt_right : p < φ₂
  /-- It is shorter than a turn. -/
  turn : φ₂ < φ₁ + 2 * π
  /-- The height of the fibres. -/
  lt_one : ρ < 1
  /-- The triangle is inside that height. -/
  bound : ∀ t ∈ Icc u p, |g t| ≤ ρ ∧ |h t| ≤ ρ
  /-- The order on the left fibre. -/
  left : -ρ < h φ₁ ∧ h φ₁ < g φ₁ ∧ g φ₁ < 0
  /-- The order on the right fibre. -/
  right : 0 < g φ₂ ∧ g φ₂ < h φ₂ ∧ h φ₂ < ρ
  /-- The first circle is the core. -/
  param_a : ∀ t, a k (Circle.exp t) = G (t, 0)
  /-- The second circle is the upper graph. -/
  param_b : ∀ t, |g t| < 1 → b k (Circle.exp t) = G (t, g t)
  /-- The third circle is the lower graph. -/
  param_c : ∀ t, |h t| < 1 → c k (Circle.exp t) = G (t, h t)
  /-- The first family is only the core over the window. -/
  eq_a : ∀ z : ℝ × ℝ, z.1 ∈ Icc φ₁ φ₂ → |z.2| < 1 → G z ∈ circleSet a → z.2 = 0
  /-- The second family is only the upper graph there. -/
  eq_b : ∀ z : ℝ × ℝ, z.1 ∈ Icc φ₁ φ₂ → |z.2| < 1 → G z ∈ circleSet b → z.2 = g z.1
  /-- The third family is only the lower graph there. -/
  eq_c : ∀ z : ℝ × ℝ, z.1 ∈ Icc φ₁ φ₂ → |z.2| < 1 → G z ∈ circleSet c → z.2 = h z.1

/-- The points at which a domain is read: the ends of the two fibres. -/
def windowEnds (G : ℝ × ℝ → S) (φ₁ φ₂ ρ : ℝ) : Set S :=
  {G (φ₁, -ρ), G (φ₁, ρ), G (φ₂, -ρ), G (φ₂, ρ)}

namespace IsTopWindow

variable {G : ℝ × ℝ → S} {a b c : Fin d → Circle → S} {k : Fin d} {u q p φ₁ φ₂ ρ : ℝ}
  {g h : ℝ → ℝ} (W : IsTopWindow G a b c k u q p φ₁ φ₂ ρ g h)

include W

omit [RiemannSurface S] in
/-- The height is positive. -/
theorem rho_pos : 0 < ρ := W.right.1.trans_le (W.right.2.1.le.trans W.right.2.2.le)

omit [RiemannSurface S] in
/-- Over the window the only curves are the core and the two graphs. -/
theorem notMem {z : ℝ × ℝ} (hz : z.1 ∈ Icc φ₁ φ₂) (hs : |z.2| < 1) (h0 : z.2 ≠ 0)
    (hg : z.2 ≠ g z.1) (hh : z.2 ≠ h z.1) :
    G z ∉ circleSet a ∪ circleSet b ∪ circleSet c := by
  rintro ((e | e) | e)
  exacts [h0 (W.eq_a z hz hs e), hg (W.eq_b z hz hs e), hh (W.eq_c z hz hs e)]

omit [RiemannSurface S] in
/-- The ends of the fibres are off the curves. -/
theorem windowEnds_subset :
    windowEnds G φ₁ φ₂ ρ ⊆ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
  have hφ : φ₁ ≤ φ₂ := by linarith [W.lt_left, W.lt_right, W.strand.lt_left, W.strand.lt_right]
  obtain ⟨l1, l2, l3⟩ := W.left
  obtain ⟨r1, r2, r3⟩ := W.right
  have hρ : |ρ| < 1 := by rw [abs_of_pos W.rho_pos]; exact W.lt_one
  have hρ' : |-ρ| < 1 := by rwa [abs_neg]
  have key : ∀ x ∈ windowEnds G φ₁ φ₂ ρ, x ∉ circleSet a ∪ circleSet b ∪ circleSet c := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact W.notMem (z := (φ₁, -ρ)) ⟨le_rfl, hφ⟩ hρ' (by simp [W.rho_pos.ne'])
        (ne_of_lt (l1.trans_le l2.le)) (ne_of_lt l1)
    · exact W.notMem (z := (φ₁, ρ)) ⟨le_rfl, hφ⟩ hρ W.rho_pos.ne'
        (ne_of_gt (by linarith [W.rho_pos])) (ne_of_gt (by linarith [W.rho_pos]))
    · exact W.notMem (z := (φ₂, -ρ)) ⟨hφ, le_rfl⟩ hρ' (by simp [W.rho_pos.ne'])
        (ne_of_lt (l1.trans_le (l2.le.trans (l3.le.trans r1.le))))
            (ne_of_lt (by linarith [W.rho_pos]))
    · exact W.notMem (z := (φ₂, ρ)) ⟨hφ, le_rfl⟩ hρ W.rho_pos.ne' (ne_of_gt (r2.trans_le r3.le))
        (ne_of_gt r3)
  exact fun x hx => ⟨⟨trivial, fun e => key x hx (Or.inl e)⟩, fun e => key x hx (Or.inr e)⟩

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)

include ha hb hc

/-- **The short edges.**  A non-negative triangle domain with vertices at the three crossings that
is zero at the ends of the two fibres passes each of the three circles as the short edges do. -/
theorem passages_eq {f : S → ℤ}
    (hf : ∀ x ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      ∀ y ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) x, f y = f x)
    (hnn : ∀ x ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f x)
    (hends : ∀ x ∈ windowEnds G φ₁ φ₂ ρ, f x = 0) {sa ta sb tb sc tc : ℝ}
    (hsa : Circle.exp sa = Circle.exp u) (hta : Circle.exp ta = Circle.exp q)
    (hsb : Circle.exp sb = Circle.exp p) (htb : Circle.exp tb = Circle.exp u)
    (hsc : Circle.exp sc = Circle.exp q) (htc : Circle.exp tc = Circle.exp p)
    (hja : ∀ θ, a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c →
      HasJump f (a k) θ (crossCount θ sa ta))
    (hjb : ∀ θ, b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c →
      HasJump f (b k) θ (crossCount θ sb tb))
    (hjc : ∀ θ, c k (Circle.exp θ) ∉ circleSet a ∪ circleSet b →
      HasJump f (c k) θ (crossCount θ sc tc)) (θ : ℝ) :
    crossCount θ sa ta = crossCount θ u q ∧ crossCount θ sb tb = crossCount θ p u ∧
      crossCount θ sc tc = crossCount θ q p := by
  classical
  have huq := W.strand.lt_left
  have hqp := W.strand.lt_right
  have hφ : φ₁ ≤ φ₂ := W.lt_left.le.trans ((huq.le.trans hqp.le).trans W.lt_right.le)
  set Cs := circleSet a ∪ circleSet b ∪ circleSet c with hCs
  have hT : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c = Csᶜ := by
    ext x; simp [hCs, not_or, and_assoc]
  rw [hT] at hf hnn
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun i => (isCompact_range (he.continuous i)).isClosed
  have hCc : IsClosed Cs := ((hclosed ha).union (hclosed hb)).union (hclosed hc)
  -- the jump of one circle on a segment of a fibre
  have seg : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → ∀ {Y : Set S}, IsClosed Y →
      Cs ⊆ circleSet e ∪ Y → ∀ {φ : ℝ}, φ ∈ Icc φ₁ φ₂ → ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w →
      (∀ t, |w t| < 1 → e k (Circle.exp t) = G (t, w t)) → G (φ, w φ) ∉ Y → ∀ {n : ℤ},
      (e k (Circle.exp φ) ∉ Y → HasJump f (e k) φ n) → ∀ {r₁ r₂ : ℝ}, -1 < r₁ → r₁ < w φ →
      w φ < r₂ → r₂ < 1 → (∀ r ∈ Icc r₁ r₂, r ≠ w φ → r ≠ 0 ∧ r ≠ g φ ∧ r ≠ h φ) →
      f (G (φ, r₂)) - f (G (φ, r₁)) = n := by
    intro e he Y hY hsub φ hφI w hw hpar hnot n hn r₁ r₂ h1 h1' h2' h2 hoff
    have hwφ : |w φ| < 1 := abs_lt.2 ⟨h1.trans_le h1'.le, h2'.trans_le h2.le⟩
    have hY' : IsClosed (Y ∪ ⋃ (i : Fin d) (_ : i ≠ k), range (e i)) :=
      hY.union (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (he.continuous i)).isClosed)
    refine W.isBand.sub_eq_of_segment W.positive hCc hf he
      ((hw.differentiable one_ne_zero) φ)
      ((hw.continuous.abs.continuousAt.eventually (gt_mem_nhds hwφ)).mono hpar)
      (hn (by rw [hpar φ hwφ]; exact hnot)) hY' ?_ ?_ h1 h1' h2' h2 fun r hr hne => ?_
    · intro x hx
      rcases hsub hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases hik : i = k
        · exact Or.inl (hik ▸ hi)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩))
      · exact Or.inr (Or.inl hx)
    · rintro (e1 | e1)
      · exact hnot e1
      · obtain ⟨i, hik, hi⟩ := mem_iUnion₂.1 e1
        exact disjoint_left.1 (he.disjoint hik) hi ⟨_, hpar φ hwφ⟩
    · obtain ⟨n0, ng, nh⟩ := hoff r hr hne
      exact W.notMem (z := (φ, r)) hφI (abs_lt.2 ⟨h1.trans_le hr.1, hr.2.trans_lt h2⟩) n0 ng nh
  have subA : Cs ⊆ circleSet a ∪ (circleSet b ∪ circleSet c) := by
    rw [hCs, union_assoc]
  have subB : Cs ⊆ circleSet b ∪ (circleSet a ∪ circleSet c) := by
    rw [hCs]; intro x hx; simp only [mem_union] at hx ⊢; tauto
  have subC : Cs ⊆ circleSet c ∪ (circleSet a ∪ circleSet b) := by
    rw [hCs, union_comm]
  obtain ⟨l1, l2, l3⟩ := W.left
  obtain ⟨r1, r2, r3⟩ := W.right
  have hρ0 := W.rho_pos
  have hρ1 := W.lt_one
  have notA : ∀ {φ : ℝ}, φ ∈ Icc φ₁ φ₂ → g φ ≠ 0 → h φ ≠ 0 →
      G (φ, 0) ∉ circleSet b ∪ circleSet c := fun {φ} hI hg hh e => by
    rcases e with e | e
    exacts [hg (W.eq_b (φ, 0) hI (by simp) e).symm, hh (W.eq_c (φ, 0) hI (by simp) e).symm]
  have notB : ∀ {φ : ℝ}, φ ∈ Icc φ₁ φ₂ → |g φ| < 1 → g φ ≠ 0 → g φ ≠ h φ →
      G (φ, g φ) ∉ circleSet a ∪ circleSet c := fun {φ} hI hs hg hgh e => by
    rcases e with e | e
    exacts [hg (W.eq_a (φ, g φ) hI hs e), hgh (W.eq_c (φ, g φ) hI hs e)]
  have notC : ∀ {φ : ℝ}, φ ∈ Icc φ₁ φ₂ → |h φ| < 1 → h φ ≠ 0 → g φ ≠ h φ →
      G (φ, h φ) ∉ circleSet a ∪ circleSet b := fun {φ} hI hs hh hgh e => by
    rcases e with e | e
    exacts [hh (W.eq_a (φ, h φ) hI hs e), hgh (W.eq_b (φ, h φ) hI hs e).symm]
  have nnat : ∀ {φ r : ℝ}, φ ∈ Icc φ₁ φ₂ → |r| < 1 → r ≠ 0 → r ≠ g φ → r ≠ h φ →
      0 ≤ f (G (φ, r)) := fun hI hr n0 ng nh => hnn _ (W.notMem (z := (_, _)) hI hr n0 ng nh)
  -- the left fibre
  have I₁ : φ₁ ∈ Icc φ₁ φ₂ := ⟨le_rfl, hφ⟩
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_between l2
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_between l3
  have sc₁ := seg hc ((hclosed ha).union (hclosed hb)) subC I₁ W.smooth_lower W.param_c
    (notC I₁ (abs_lt.2 ⟨(neg_le_neg hρ1.le).trans_lt l1, by linarith⟩)
        ((hm₁.trans_le (hm₁'.le.trans (hm₂.le.trans hm₂'.le))).ne) (ne_of_gt l2)) (hjc φ₁)
    (r₁ := -ρ) (r₂ := m₁) (neg_lt_neg hρ1) l1 hm₁
        (hm₁'.trans_le (hm₂.le.trans (hm₂'.le.trans zero_le_one)))
    fun r hr _ => ⟨by linarith [hr.2], (hr.2.trans_lt hm₁').ne, by assumption⟩
  have sb₁ := seg hb ((hclosed ha).union (hclosed hc)) subB I₁ W.smooth_upper W.param_b
    (notB I₁ (abs_lt.2 ⟨by linarith, hm₂.trans_le (hm₂'.le.trans zero_le_one)⟩)
        ((hm₂.trans_le hm₂'.le).ne) (ne_of_gt l2))
        (hjb φ₁)
    (r₁ := m₁) (r₂ := m₂) (((neg_le_neg hρ1.le).trans l1.le).trans_lt hm₁) hm₁' hm₂
        (hm₂'.trans_le zero_le_one)
    fun r hr _ => ⟨(hr.2.trans_lt hm₂').ne, by assumption, (hm₁.trans_le hr.1).ne'⟩
  have sa₁ := seg ha ((hclosed hb).union (hclosed hc)) subA I₁ (w := fun _ => 0) contDiff_const
    (fun t _ => W.param_a t) (notA I₁ ((hm₂.trans_le hm₂'.le).ne)
        ((hm₁.trans_le (hm₁'.le.trans (hm₂.le.trans hm₂'.le))).ne)) (hja φ₁)
    (r₁ := m₂) (r₂ := ρ) (by linarith) hm₂' hρ0 hρ1
    fun r hr _ => ⟨by assumption, (hm₂.trans_le hr.1).ne',
        ((hm₁.trans_le (hm₁'.le.trans hm₂.le)).trans_le hr.1).ne'⟩
  have p₁ := nnat I₁ (r := m₁) (abs_lt.2
      ⟨((neg_le_neg hρ1.le).trans l1.le).trans_lt hm₁, hm₁'.trans_le
      (hm₂.le.trans (hm₂'.le.trans zero_le_one))⟩)
      ((hm₁'.trans_le (hm₂.le.trans hm₂'.le)).ne) hm₁'.ne
    hm₁.ne'
  have p₂ := nnat I₁ (r := m₂) (abs_lt.2 ⟨by linarith, hm₂'.trans_le zero_le_one⟩) hm₂'.ne hm₂.ne'
    ((hm₁.trans_le (hm₁'.le.trans hm₂.le)).ne')
  -- the right fibre
  have I₂ : φ₂ ∈ Icc φ₁ φ₂ := ⟨hφ, le_rfl⟩
  obtain ⟨n₁, hn₁, hn₁'⟩ := exists_between r1
  obtain ⟨n₂, hn₂, hn₂'⟩ := exists_between r2
  have sa₂ := seg ha ((hclosed hb).union (hclosed hc)) subA I₂ (w := fun _ => 0) contDiff_const
    (fun t _ => W.param_a t) (notA I₂ ((hn₁.trans_le hn₁'.le).ne')
        ((hn₁.trans_le (hn₁'.le.trans (hn₂.le.trans hn₂'.le))).ne')) (hja φ₂)
    (r₁ := -ρ) (r₂ := n₁) (neg_lt_neg hρ1) (by linarith) hn₁
        (((hn₁'.le.trans (hn₂.le.trans hn₂'.le)).trans r3.le).trans_lt hρ1)
    fun r hr _ => ⟨by assumption, (hr.2.trans_lt hn₁').ne,
        (hr.2.trans_lt (hn₁'.trans_le (hn₂.le.trans hn₂'.le))).ne⟩
  have sb₂ := seg hb ((hclosed ha).union (hclosed hc)) subB I₂ W.smooth_upper W.param_b
    (notB I₂ (abs_lt.2 ⟨by linarith, ((hn₂.le.trans hn₂'.le).trans r3.le).trans_lt hρ1⟩)
        ((hn₁.trans_le hn₁'.le).ne') (ne_of_lt r2))
        (hjb φ₂)
    (r₁ := n₁) (r₂ := n₂) (lt_of_le_of_lt (by norm_num) hn₁) hn₁' hn₂
        ((hn₂'.le.trans r3.le).trans_lt hρ1)
    fun r hr _ => ⟨(hn₁.trans_le hr.1).ne', by assumption, (hr.2.trans_lt hn₂').ne⟩
  have sc₂ := seg hc ((hclosed ha).union (hclosed hb)) subC I₂ W.smooth_lower W.param_c
    (notC I₂ (abs_lt.2 ⟨by linarith, r3.trans_le hρ1.le⟩)
        ((hn₁.trans_le (hn₁'.le.trans (hn₂.le.trans hn₂'.le))).ne') (ne_of_lt r2)) (hjc φ₂)
    (r₁ := n₂) (r₂ := ρ) (((le_trans (by norm_num) hn₁.le).trans hn₁'.le).trans_lt hn₂) hn₂' r3 hρ1
    fun r hr _ => ⟨by linarith [hr.1], (hn₂.trans_le hr.1).ne', by assumption⟩
  have q₁ := nnat I₂ (r := n₁) (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hn₁,
      ((hn₁'.le.trans (hn₂.le.trans hn₂'.le)).trans r3.le).trans_lt hρ1⟩) hn₁.ne' hn₁'.ne
    ((hn₁'.trans_le (hn₂.le.trans hn₂'.le)).ne)
  have q₂ := nnat I₂ (r := n₂) (abs_lt.2 ⟨by linarith, (hn₂'.le.trans r3.le).trans_lt hρ1⟩)
      ((hn₁.trans_le (hn₁'.le.trans hn₂.le)).ne') hn₂.ne'
    hn₂'.ne
  have e₁ := hends (G (φ₁, -ρ)) (by simp [windowEnds])
  have e₂ := hends (G (φ₁, ρ)) (by simp [windowEnds])
  have e₃ := hends (G (φ₂, -ρ)) (by simp [windowEnds])
  have e₄ := hends (G (φ₂, ρ)) (by simp [windowEnds])
  -- the passages agree at the two ends of the window
  have same : ∀ {s t x y : ℝ}, Circle.exp s = Circle.exp x → Circle.exp t = Circle.exp y →
      x ∈ Icc u p → y ∈ Icc u p → crossCount φ₂ s t = crossCount φ₁ s t := by
    intro s t x y hs ht hx hy
    have := HS.crossCount_sub_crossCount φ₁ φ₂ s t
    rw [HS.windowCount_eq_of_exp_eq hs, HS.windowCount_eq_of_exp_eq ht,
      HS.windowCount_eq_one W.turn ⟨W.lt_left.le.trans hx.1, hx.2.trans_lt W.lt_right⟩,
      HS.windowCount_eq_one W.turn ⟨W.lt_left.le.trans hy.1, hy.2.trans_lt W.lt_right⟩]
      at this
    omega
  have mu : u ∈ Icc u p := ⟨le_rfl, huq.le.trans hqp.le⟩
  have mq : q ∈ Icc u p := ⟨huq.le, hqp.le⟩
  have mp : p ∈ Icc u p := ⟨huq.le.trans hqp.le, le_rfl⟩
  rw [same hsa hta mu mq] at sa₂
  rw [same hsb htb mp mu] at sb₂
  rw [same hsc htc mq mp] at sc₂
  have zero : ∀ {x y : ℝ}, x ∈ Icc u p → y ∈ Icc u p → x ≤ y → crossCount φ₁ x y = 0 :=
    fun {x y} hx hy hxy => crossCount_eq_zero_of_forall hxy fun z hz he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have h1 : φ₁ < z := (W.lt_left.trans_le hx.1).trans_le hz.1
      have h2 : z < φ₁ + 2 * π := hz.2.trans_lt (hy.2.trans_lt (W.lt_right.trans_le W.turn.le))
      have h3 : (0 : ℝ) < m := by
        by_contra h0
        nlinarith [Real.pi_pos]
      have h4 : (m : ℝ) < 1 := by
        by_contra h0
        nlinarith [Real.pi_pos]
      have h5 : (0 : ℤ) < m := by exact_mod_cast h3
      have h6 : m < 1 := by exact_mod_cast h4
      omega
  exact ⟨HS.crossCount_eq_of_eq_zero hsa hta (zero mu mq huq.le) (by omega) θ,
    HS.crossCount_eq_of_eq_zero hsb htb
      (by rw [crossCount_swap, zero mu mp (huq.le.trans hqp.le), neg_zero]) (by omega) θ,
    HS.crossCount_eq_of_eq_zero hsc htc (zero mq mp hqp.le) (by omega) θ⟩

end IsTopWindow

variable [PreconnectedSpace S] {a b c : Fin d → Circle → S}
  {G : Fin d → ℝ × ℝ → S} {u q p φ₁ φ₂ ρ : Fin d → ℝ} {g h : Fin d → ℝ → ℝ}

/-- **Uniqueness at the top crossings.**  In every band there is a window, the ends of the fibres
of the band `μ` are seen from `w`, and those of the others lie with `w` in an open connected set
which only the second circle of `μ` enters, off the short edge.  Then the non-negative triangle
domains with vertices at the crossings that vanish at `w` agree. -/
theorem eq_of_topWindows (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) [CompactSpace S]
    (W : ∀ k, IsTopWindow (G k) a b c k (u k) (q k) (p k) (φ₁ k) (φ₂ k) (ρ k) (g k) (h k))
    (μ : Fin d) {w : S} (hw : w ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c)
    (hμ : windowEnds (G μ) (φ₁ μ) (φ₂ μ) (ρ μ) ⊆
      connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) w)
    {K : Set S} (hKo : IsOpen K) (hK : IsPreconnected K) (hwK : w ∈ K)
    (hKends : ∀ k ≠ μ, windowEnds (G k) (φ₁ k) (φ₂ k) (ρ k) ⊆ K)
    (hKa : ∀ k s, a k s ∉ K) (hKb : ∀ k ≠ μ, ∀ s, b k s ∉ K)
    (hKμ : ∀ t ∈ Icc (u μ) (p μ), b μ (Circle.exp t) ∉ K) (hKc : ∀ k s, c k s ∉ K)
    {f f' : S → ℤ}
    (hf : HS.IsTriangleDomain a b c (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k)))
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k)))
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))) f)
    (hf' : HS.IsTriangleDomain a b c (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k)))
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k)))
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))) f')
    (hfw : f w = 0) (hfw' : f' w = 0)
    (hnn : ∀ x ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f x)
    (hnn' : ∀ x ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f' x) :
    ∀ x ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, f x = f' x := by
  classical
  set T := (univ \ (circleSet a ∪ circleSet b)) \ circleSet c with hT
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hC
  set Z := (circleSet a ∩ circleSet b) ∪ ((circleSet a ∩ circleSet c) ∪
    (circleSet b ∩ circleSet c)) with hZ
  have hZfin : Z.Finite := (finite_curves_inter ha hb hab).union
    ((finite_curves_inter ha hc hac).union (finite_curves_inter hb hc hbc))
  have hCfam : ∀ i, IsCurveFamily (C i) := fun i => by
    fin_cases i <;> simp [hC, ha, hb, hc]
  have hCZ : ∀ i i', i ≠ i' → circleSet (C i) ∩ circleSet (C i') ⊆ Z := by
    intro i i' hne
    fin_cases i <;> fin_cases i' <;> simp [hC, hZ, subset_def] at hne ⊢ <;> tauto
  have hU : (⋃ i, circleSet (C i)) = circleSet a ∪ circleSet b ∪ circleSet c := by
    ext z
    simp [hC, Fin.exists_fin_succ, or_assoc]
  have hTU : T = (⋃ i, circleSet (C i))ᶜ := by
    rw [hU]
    ext z
    simp [hT, not_or, and_assoc]
  have hTZ : ∀ z ∈ T, z ∉ (⋃ i, circleSet (C i)) ∪ Z := fun z hz h => by
    rcases h with h | h | h | h
    · rw [hTU] at hz; exact hz h
    · exact hz.1.2 (Or.inl h.1)
    · exact hz.1.2 (Or.inl h.1)
    · exact hz.1.2 (Or.inr h.1)
  -- the vertices read on the other circles
  have vx : (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k))) =
      SymmetricProductSpace.mk fun k => b k (Circle.exp (u k)) := congrArg _ (funext fun k => by
    have e := (W k).strand.zero_left
    rw [(W k).param_a, (W k).param_b _ (by simp [e]), e])
  have vy : (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k))) =
      SymmetricProductSpace.mk fun k => c k (Circle.exp (p k)) := congrArg _ (funext fun k => by
    have hs := (W k).strand.small (p k) ⟨((W k).strand.lt_left.trans (W k).strand.lt_right).le,
      le_rfl⟩
    rw [(W k).param_b _ hs.1, (W k).param_c _ hs.2, (W k).strand.meet_right])
  have vv : (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))) =
      SymmetricProductSpace.mk fun k => c k (Circle.exp (q k)) := congrArg _ (funext fun k => by
    have e := (W k).strand.zero_middle
    rw [(W k).param_a, (W k).param_c _ (by simp [e]), e])
  -- the jumps of one domain
  have main : ∀ {e : S → ℤ}, HS.IsTriangleDomain a b c
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k)))
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k)))
      (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))) e → e w = 0 →
      (∀ x ∈ T, 0 ≤ e x) → ∀ k θ,
        (a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c →
          HasJump e (a k) θ (crossCount θ (u k) (q k))) ∧
        (b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c →
          HasJump e (b k) θ (crossCount θ (p k) (u k))) ∧
        (c k (Circle.exp θ) ∉ circleSet a ∪ circleSet b →
          HasJump e (c k) θ (crossCount θ (q k) (p k))) := by
    intro e he hew henn
    obtain ⟨sa, ta, hsa, hta, hja⟩ := he.lower
    obtain ⟨sb, tb, hsb, htb, hjb⟩ := he.upper
    obtain ⟨sc, tc, hsc, htc, hjc⟩ := he.third
    rw [vx] at htb
    rw [vv] at hsc
    rw [vy] at htc
    have pass : ∀ k, (∀ x ∈ windowEnds (G k) (φ₁ k) (φ₂ k) (ρ k), e x = 0) → ∀ θ,
        crossCount θ (sa k) (ta k) = crossCount θ (u k) (q k) ∧
          crossCount θ (sb k) (tb k) = crossCount θ (p k) (u k) ∧
            crossCount θ (sc k) (tc k) = crossCount θ (q k) (p k) := fun k hk =>
      (W k).passages_eq ha hb hc he.const henn hk (HS.exp_eq_of_mk_eq ha hsa k)
        (HS.exp_eq_of_mk_eq ha hta k) (HS.exp_eq_of_mk_eq hb hsb k) (HS.exp_eq_of_mk_eq hb htb k)
        (HS.exp_eq_of_mk_eq hc hsc k) (HS.exp_eq_of_mk_eq hc htc k) (hja k) (hjb k) (hjc k)
    have hμ0 : ∀ x ∈ windowEnds (G μ) (φ₁ μ) (φ₂ μ) (ρ μ), e x = 0 := fun x hx =>
      (he.const w hw x (hμ hx)).trans hew
    have hjumpK : ∀ i k θ, C i k (Circle.exp θ) ∈ K → C i k (Circle.exp θ) ∉ Z →
        HasJump e (C i k) θ 0 := by
      intro i k θ hin hnZ
      fin_cases i <;>
        simp only [hC, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val] at hin hnZ ⊢
      · exact absurd hin (hKa _ _)
      · rcases eq_or_ne k μ with rfl | hk
        swap
        · exact absurd hin (hKb k hk _)
        have h : b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c := fun h => hnZ (h.elim
          (fun h => Or.inl ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩)
          (fun h => Or.inr (Or.inr ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)))
        have hj := hjb k θ h
        rwa [(pass k hμ0 θ).2.1, crossCount_swap, crossCount_eq_zero_of_forall
          ((W k).strand.lt_left.trans (W k).strand.lt_right).le
          fun x hx hxe => hKμ x hx (by rw [hxe]; exact hin), neg_zero] at hj
      · exact absurd hin (hKc _ _)
    intro k θ
    have hk0 : ∀ x ∈ windowEnds (G k) (φ₁ k) (φ₂ k) (ρ k), e x = 0 := by
      rcases eq_or_ne k μ with rfl | hk
      · exact hμ0
      · intro x hx
        rw [HS.eq_of_hasJump_zero_on hCfam hZfin hCZ (by rw [← hTU]; exact he.const) hKo hK hjumpK
          (hKends k hk hx) (hTZ x ((W k).windowEnds_subset hx)) hwK (hTZ w hw), hew]
    obtain ⟨e1, e2, e3⟩ := pass k hk0 θ
    exact ⟨fun h => e1 ▸ hja k θ h, fun h => e2 ▸ hjb k θ h, fun h => e3 ▸ hjc k θ h⟩
  have hF := main hf hfw hnn
  have hF' := main hf' hfw' hnn'
  intro x hx
  rw [← sub_eq_zero]
  refine HS.eq_zero_of_hasJump_zero (g := f - f') hCfam hZfin hCZ ?_ ?_ (y₀ := w)
    (by rw [hTU] at hw; exact hw) (fun h => hTZ w hw (Or.inr h)) (by simp [hfw, hfw']) x (hTZ x hx)
  · rw [← hTU]
    intro z hz z' hz'
    simp [hf.const z hz z' hz', hf'.const z hz z' hz']
  · intro i k θ hθ
    fin_cases i <;>
      simp only [hC, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val] at hθ ⊢
    · have h : a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c := fun h => hθ (h.elim
        (fun h => Or.inl ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)
        (fun h => Or.inr (Or.inl ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)))
      simpa using ((hF k θ).1 h).sub ((hF' k θ).1 h)
    · have h : b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c := fun h => hθ (h.elim
        (fun h => Or.inl ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩)
        (fun h => Or.inr (Or.inr ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)))
      simpa using ((hF k θ).2.1 h).sub ((hF' k θ).2.1 h)
    · have h : c k (Circle.exp θ) ∉ circleSet a ∪ circleSet b := fun h => hθ (h.elim
        (fun h => Or.inr (Or.inl ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩))
        (fun h => Or.inr (Or.inr ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩)))
      simpa using ((hF k θ).2.2 h).sub ((hF' k θ).2.2 h)

end Surgery

end FloerAnalysis

end
