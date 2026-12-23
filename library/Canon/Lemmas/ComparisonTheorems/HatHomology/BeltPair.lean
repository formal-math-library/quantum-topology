/-
Nonnegative classes next to a belt pair.
-/
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.BP.PairDomain

/-!
# Nonnegative classes next to a belt pair

A belt of a tube is a new lower and a new upper circle of a diagram whose two common points each
lie between two regions with basepoints.  Let a class of the larger diagram have a nonnegative
domain that vanishes at the basepoints.  If it does not move the point on the new circles, it is a
class of the smaller diagram with this point appended.  The upper circle has fingers to further
points, on both sides of each of its two arcs; if the domain vanishes at the further points too,
the class does not move the point on the new circles.  The two common points are joined by a bigon
that passes the new basepoint once.

## Main definitions

* `ComparisonTheorems.HatHomology.IsBeltPair P Z W`: a belt pair next to a basepoint of `W`, with fingers
  to the points of `Z`.

## Main results

* `ComparisonTheorems.HatHomology.exists_domain_eq_of_quarters`: a class without jump across the new
  circles is one of the smaller diagram.
* `ComparisonTheorems.HatHomology.IsBeltPair.exists_domain_eq`: so is a nonnegative class that keeps the
  point on the new circles.
* `ComparisonTheorems.HatHomology.IsBeltPair.eq_of_isDomain`: the point on the new circles stays.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Real

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.BP.PairData

/-! ### The values around a crossing -/

/-- The domain of a class is constant on the regions. -/
theorem eq_on_region_of_isDomain {E : PointedDiagram} {x y : SymmetricProductSpace E.Surface E.d}
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y} {f : E.Surface → ℤ}
    (hf : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f) :
    ∀ z ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ w ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ z, f w = f z :=
  fun _ hz _ hw => hf.eq_of_mem_connectedComponentIn (fun k => (E.isClosed_circles k).1)
    (fun k => (E.isClosed_circles k).2) hz hw

open Classical in
/-- At a crossing the values of the domain of a class in the four quarters have, up to a sign of the
chart, the difference of the two ends as alternating sum. -/
theorem exists_sign_alternatingSum (E : PointedDiagram) {p : E.Surface}
    {c : OpenPartialHomeomorph (univ : Set E.Surface) ℂ}
    (hp : p ∈ circleSet E.lower ∩ circleSet E.upper)
    (hc : IsCrossingChart univ (circleSet E.lower) (circleSet E.upper) p c) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ (x y : SymmetricProductSpace E.Surface E.d)
      (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y)
      (f : E.Surface → ℤ), IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
        CornerChart.alternatingSum f c = σ * ((points x).count p - (points y).count p) := by
  obtain ⟨Ψ, hΨ, -, hax⟩ := exists_straightening_chart E hp univ_mem
  have hΨc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨r, e₁, e₂, hr, -, h₁, h₂, hT⟩ := CornerChart.exists_signs hc hΨc
  refine ⟨e₁ * e₂, by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp,
    fun x y φ f hf => ?_⟩
  have hreg := eq_on_region_of_isDomain hf
  rw [← (hf.hasCorners E.isCurveFamily_lower E.isCurveFamily_upper E.crosses).alternatingSum_eq hreg
    hp one_ne_zero hΨ hax]
  simp only [CornerChart.alternatingSum,
    CornerChart.apply_quadrantPoint_eq hreg hc hΨc hr h₁ h₂ hT]
  exact CornerChart.alternate_quarterFlip h₁ h₂ fun j => f (quadrantPoint (CornerChart.onUniv Ψ) j)

variable {D : PointedDiagram}

/-- A generator of the larger diagram has on the new circles only the appended point. -/
theorem count_points_generator [DecidableEq D.Surface] (P : PairData D) (t : D.Generator)
    {u v : D.Surface} (hv : v ∈ range P.a ∪ range P.b) :
    (points (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))).count v =
      if v = u then 1 else 0 := by
  have h := count_points_appendPoint t.1 u v
  rw [count_points_eq_zero P t hv, zero_add] at h
  convert h

/-! ### Classes without jump across the new circles -/

/-- A common point of the new circles is a crossing of the larger diagram. -/
theorem mem_crossings (P : PairData D) {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) :
    u ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := by
  rw [P.circleSet_lower, P.circleSet_upper]
  exact ⟨Or.inl hu.1, Or.inl hu.2⟩

/-- **A class without jump across the new circles.**  Let a class of the larger diagram keep the
point `u` on the new circles and let its domain have one value `v` in the four quarters at `u`.
Then this is the domain of a class of the smaller diagram. -/
theorem exists_domain_eq_of_quarters (P : PairData D) (hd : 2 ≤ D.d) {t t' : D.Generator}
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b)
    {ψ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u))} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ f)
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) u c) {v : ℤ}
    (hv : ∀ i, f (quadrantPoint c i) = v) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (t : SymmetricProductSpace D.Surface D.d) t') (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧ g u = v ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, f x = g x := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set F : Set D.Surface := circleSet P.addPair.lower ∪ circleSet P.addPair.upper with hF
  have hreg : ∀ z ∉ F, ∀ w ∈ connectedComponentIn Fᶜ z, f w = f z := eq_on_region_of_isDomain hf
  have hm : ∀ {p : D.Surface} {e : OpenPartialHomeomorph (univ : Set D.Surface) ℂ},
      IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p e →
        ∀ i, ∀ q ∈ cornerSet e i, f q = f (quadrantPoint e i) := fun he i q hq =>
    hreg _ (he.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))).2 _
      ((he.isPreconnected_cornerSet i).subset_connectedComponentIn
        (mem_image_of_mem _ (CornerChart.middle_mem_sector i))
        (fun y hy => (he.cornerSet_subset i hy).2) hq)
  -- the domain has one value near the point `u`
  have huO : u ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hu.1
  have hFeq : range P.a ∪ range P.b ∪ old (D := D) = F := P.union_circleSet.symm
  have hnear : ∀ᶠ q in 𝓝 u, q ∈ (range P.a ∪ range P.b ∪ old (D := D))ᶜ → f q = v := by
    obtain ⟨d, hdt, hd0, hdax, hds⟩ := exists_chart_of_isCrossingChart_univ hc
    filter_upwards [d.open_source.mem_nhds (hd0 ▸ d.map_target (by simp [hdt]))] with q hq hqF
    rw [hFeq] at hqF
    have hb : d q ∈ ball (0 : ℂ) 1 := hdt ▸ d.map_source hq
    have hax := hdax (d q) hb
    rw [d.left_inv hq] at hax
    obtain ⟨i, hi⟩ := exists_mem_sector (by simpa using hb) (fun h' => hqF (Or.inr (hax.2.2 h')))
      fun h' => hqF (Or.inl (hax.1.2 h'))
    exact (hm hc i q (hds i ▸ ⟨d q, hi, d.left_inv hq⟩)).trans (hv i)
  -- so it has one value near every point off the old circles
  obtain ⟨hsA, hsB⟩ := P.isSplit_of_sum_eq_zero
    (fun x hx y hy => hreg x hx.2 y (by rwa [← compl_eq_univ_sdiff] at hy))
    fun p hp hp' e he q hq => by
      obtain ⟨σ, -, hσ⟩ := exists_sign_alternatingSum P.addPair hp he
      have h0 := hσ _ _ ψ f hf
      rw [count_points_generator P t hp', count_points_generator P t' hp', sub_self, mul_zero] at h0
      rw [sum_neg_one_pow_val_mul (fun i => f (q i)), hm he 0 _ (hq 0), hm he 1 _ (hq 1),
        hm he 2 _ (hq 2), hm he 3 _ (hq 3)]
      exact h0
  have hev := eventually_const_of_split P.isClosed_range.1 P.isClosed_range.2 isClosed_old
    (isPreconnected_range P.a_isSmoothEmbedding.contMDiff.continuous)
    (isPreconnected_range P.b_isSmoothEmbedding.contMDiff.continuous) hsA hsB P.hasAxisCharts_a
    P.hasAxisCharts_b hu.1 hu.2 ⟨v, hnear⟩
  obtain ⟨g, hgf, hgc⟩ := exists_extend_of_eventually_const (U := Fᶜ) isClosed_old.isOpen_compl
    P.compl_subset_compl_old P.old_compl_subset_closure f fun x hx => by simpa [hFeq] using hev x hx
  have hgu : g u = v := by
    obtain ⟨q, hq, hqF⟩ := mem_closure_iff_nhds.1 (P.old_compl_subset_closure huO) _
      ((hgc u huO).and hnear)
    rw [← hq.1, hgf hqF, hq.2 (by rwa [hFeq])]
  -- the corners at the old crossings stay
  have hgK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g t.1 t'.1 := by
    intro p hp
    have hn : p ∉ range P.a ∪ range P.b := fun h' => h'.elim
      (fun h'' => disjoint_left.1 P.disjoint_new.1 h'' (Or.inl hp.1))
      fun h'' => disjoint_left.1 P.disjoint_new.2 h'' hp.2
    obtain ⟨Ψ, hΨ, hsub, hax⟩ := exists_straightening_chart D hp
      ((P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl.mem_nhds hn)
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hax' : ∀ z ∈ Ψ.source, (z ∈ circleSet P.addPair.lower ↔ (Ψ z).im = 0) ∧
        (z ∈ circleSet P.addPair.upper ↔ (Ψ z).re = 0) := fun z hz => by
      have hz' := hsub hz
      simp only [mem_compl_iff, mem_union, not_or] at hz'
      rw [P.circleSet_lower, P.circleSet_upper]
      simpa [hz'.1, hz'.2] using hax z hz
    have hpF : p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := by
      rw [P.circleSet_lower, P.circleSet_upper]
      exact ⟨Or.inr hp.1, Or.inr hp.2⟩
    have halt := (hf.hasCorners P.addPair.isCurveFamily_lower P.addPair.isCurveFamily_upper
      P.addPair.crosses).alternatingSum_eq hreg hpF one_ne_zero hΨ hax'
    have hne : p ≠ u := fun h' => hn (Or.inl (h' ▸ hu.1))
    rw [count_points_appendPoint, count_points_appendPoint, if_neg hne, add_zero, add_zero] at halt
    have hΨc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax'
    have hval : ∀ i, g (quadrantPoint (CornerChart.onUniv Ψ) i) =
        f (quadrantPoint (CornerChart.onUniv Ψ) i) := fun i =>
      hgf (hΨc.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))).2
    rw [← halt]
    simp only [CornerChart.alternatingSum, hval]
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners hd t t' (f := g)
    (fun z hz w hw => eq_of_mem_connectedComponentIn
      (U' := offCurves (range ∘ D.lower) (range ∘ D.upper)) (fun q hq => hgc q hq) hw) hgK
  exact ⟨φ, g, hφ, hgu, hgc, fun x hx => (hgf hx).symm⟩

/-! ### Belt pairs -/

/-- The new circles form a *belt pair* next to a basepoint of `W`, with fingers to the points of
`Z`: at their common points the region of the new basepoint lies opposite that of an old one in `W`,
and every arc of the upper circle between common points has, on each of its sides, somewhere the
region of a basepoint or of a point of `Z`.  There are two common points, and a bigon from one to
the other holds the new basepoint, but no old one and no point of `Z`. -/
structure IsBeltPair (P : PairData D) (Z W : Set D.Surface) : Prop where
  z_notMem : ∀ z ∈ Z, z ∉ range P.a ∪ range P.b
  quarters : ∀ e ∈ range P.a ∩ range P.b, ∃ c j, D.w j ∈ W ∧
    IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) e c ∧
      cornerSet c 0 ⊆ connectedComponentIn
        (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ P.p ∧
      cornerSet c 2 ⊆ connectedComponentIn
        (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ (D.w j)
  sides : ∀ s t, s < t → P.b (Circle.exp s) ∈ range P.a → P.b (Circle.exp t) ∈ range P.a →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ θ ∈ Ioo s t,
      (∀ j, P.b (Circle.exp θ) ∉ range (P.addPair.lower j)) ∧ ∃ q ∈ range P.addPair.w ∪ Z,
        ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint P.b θ (σ * ε) ∈
          connectedComponentIn (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ q
  bigon : ∃ u v, u ≠ v ∧ range P.a ∩ range P.b = {u, v} ∧ ∃ f : D.Surface → ℤ,
    f P.p = 1 ∧ (∀ m, f (D.w m) = 0) ∧ (∀ z ∈ Z, f z = 0) ∧ ∀ t : D.Generator,
      HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), v)) f 1

variable {P : PairData D} {Z W : Set D.Surface}

/-- At a common point of the new circles the domain of a class has its values at the new basepoint
and at an old one in two opposite quarters. -/
theorem IsBeltPair.exists_chart (h : IsBeltPair P Z W) {u : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) : ∃ c j,
    IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) u c ∧
      ∀ f : D.Surface → ℤ, (∀ z ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper,
        ∀ w ∈ connectedComponentIn (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ z,
          f w = f z) → f (quadrantPoint c 0) = f P.p ∧ f (quadrantPoint c 2) = f (D.w j) := by
  obtain ⟨c, j, -, hc, hp, hj⟩ := h.quarters u hu
  have hm : ∀ i, quadrantPoint c i ∈ cornerSet c i := fun i =>
    mem_image_of_mem _ (CornerChart.middle_mem_sector i)
  exact ⟨c, j, hc, fun f hf =>
    ⟨hf _ (connectedComponentIn_nonempty_iff.1 ⟨_, hp (hm 0)⟩) _ (hp (hm 0)),
      hf _ (connectedComponentIn_nonempty_iff.1 ⟨_, hj (hm 2)⟩) _ (hj (hm 2))⟩⟩

/-- **The class of the smaller diagram.**  A nonnegative class that vanishes at the basepoints and
keeps the point `u` on the new circles has the domain of a class of the smaller diagram, which
vanishes at `u`. -/
theorem IsBeltPair.exists_domain_eq (h : IsBeltPair P Z W) (hd : 2 ≤ D.d) {t t' : D.Generator}
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b)
    {ψ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u))} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ f)
    (h0 : ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, 0 ≤ f x)
    (hw : ∀ m, f (P.addPair.w m) = 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (t : SymmetricProductSpace D.Surface D.d) t') (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧ g u = 0 ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, f x = g x := by
  classical
  obtain ⟨c, j, hc, hval⟩ := h.exists_chart hu
  obtain ⟨hp, hj⟩ := hval f (eq_on_region_of_isDomain hf)
  obtain ⟨σ, -, hσ⟩ := exists_sign_alternatingSum P.addPair (mem_crossings P hu) hc
  have hs := hσ _ _ ψ f hf
  rw [count_points_generator P t (Or.inl hu.1), count_points_generator P t' (Or.inl hu.1), sub_self,
    mul_zero, CornerChart.alternatingSum, hp, hj, show f P.p = 0 from hw 0,
    show f (D.w j) = 0 from hw j.succ] at hs
  have hq : ∀ i, 0 ≤ f (quadrantPoint c i) := fun i =>
    h0 _ (hc.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))).2
  refine exists_domain_eq_of_quarters P hd hu hf hc fun i => ?_
  have := hq 1
  have := hq 3
  rcases quarter_cases i with rfl | rfl | rfl | rfl
  exacts [hp.trans (hw 0), by linarith, hj.trans (hw j.succ), by linarith]

/-- A path of angles passes every angle between its ends. -/
theorem one_le_crossCount {θ s t : ℝ} (h : θ ∈ Ioo s t) : 1 ≤ crossCount θ s t := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h1 : 0 ≤ ⌊(t - θ) / (2 * π)⌋ := Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 h.2.le) hπ.le)
  have h2 : ⌊(s - θ) / (2 * π)⌋ < 0 := Int.floor_lt.2 (by
    simpa using div_neg_of_neg_of_pos (sub_neg.2 h.1) hπ)
  rw [crossCount]
  omega

/-- The point of a tuple on the new upper circle, when the others lie on the old ones. -/
theorem apply_zero_eq_of_mk_eq (P : PairData D) {σ : Fin (D.d + 1) → Circle}
    {t : SymmetricProductSpace D.Surface D.d} (ht : t ∈ torus (range ∘ D.upper)) {v : D.Surface}
    (h : SymmetricProductSpace.mk (fun k => P.addPair.upper k (σ k)) = appendPoint (t, v)) :
    P.b (σ 0) = v := by
  have hmem : P.b (σ 0) ∈ points (appendPoint (t, v)) := by
    rw [← h, points_mk, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨0, rfl⟩
  rw [points_appendPoint, Multiset.mem_cons] at hmem
  refine hmem.resolve_right fun hm => ?_
  obtain ⟨p, hp, rfl⟩ := ht
  rw [points_mk, Multiset.mem_coe, List.mem_ofFn] at hm
  obtain ⟨k, hk⟩ := hm
  exact disjoint_left.1 (P.b_disjoint k) ⟨σ 0, rfl⟩ (hk ▸ hp k)

/-- **The point on the new circles stays** for a nonnegative class that vanishes at the basepoints
and at the points of `Z`. -/
theorem IsBeltPair.eq_of_isDomain (h : IsBeltPair P Z W) {t t' : D.Generator} {u v : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) (hv : v ∈ range P.a ∩ range P.b)
    {ψ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v))} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ f)
    (h0 : ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, 0 ≤ f x)
    (hw : ∀ q ∈ range P.addPair.w ∪ Z, f q = 0) : u = v := by
  classical
  set F := circleSet P.addPair.lower ∪ circleSet P.addPair.upper with hF
  set g : D.Surface → ℤ := Fᶜ.indicator f with hg
  have hgd : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ g :=
    hf.congr fun x hx => (indicator_of_mem (s := Fᶜ) hx f).symm
  have hg0 : ∀ x, 0 ≤ g x := fun x => indicator_apply_nonneg fun hx => h0 x hx
  have hgw : ∀ q ∈ range P.addPair.w ∪ Z, ∀ x ∈ connectedComponentIn Fᶜ q, g x = 0 := by
    intro q hq x hx
    rw [hg, indicator_of_mem (connectedComponentIn_subset _ _ hx)]
    exact (eq_on_region_of_isDomain hf q (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩) x hx).trans
      (hw q hq)
  obtain ⟨-, -, s, s', -, -, hs, hs', -, hjump⟩ := exists_boundary_jumps
    P.addPair.isCurveFamily_lower P.addPair.isCurveFamily_upper hgd
  have hsv : P.b (Circle.exp (s 0)) = v := apply_zero_eq_of_mk_eq P t'.2.2 hs
  have hsu : P.b (Circle.exp (s' 0)) = u := apply_zero_eq_of_mk_eq P t.2.2 hs'
  have hne : ∀ {θ : ℝ} {σ : ℝ} {q : D.Surface},
      (∀ j, P.b (Circle.exp θ) ∉ range (P.addPair.lower j)) → q ∈ range P.addPair.w ∪ Z →
      (∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint P.b θ (σ * ε) ∈ connectedComponentIn Fᶜ q) →
      (σ = 1 → crossCount θ (s 0) (s' 0) ≤ 0) ∧ (σ = -1 → 0 ≤ crossCount θ (s 0) (s' 0)) := by
    intro θ σ q hθ hq hσ
    obtain ⟨ε, hε, hε'⟩ := ((hjump 0 θ hθ).and hσ).exists
    have hz := hgw q hq _ hε'
    constructor
    · rintro rfl
      rw [one_mul] at hz
      have := hg0 (sidePoint P.b θ (-ε))
      rw [show P.addPair.upper 0 = P.b from rfl, hz] at hε
      omega
    · rintro rfl
      rw [neg_one_mul] at hz
      have := hg0 (sidePoint P.b θ ε)
      rw [show P.addPair.upper 0 = P.b from rfl, hz] at hε
      omega
  rcases lt_trichotomy (s 0) (s' 0) with hlt | heq | hlt
  · obtain ⟨θ, hθ, hoff, q, hq, hσ⟩ := h.sides _ _ hlt (hsv ▸ hv.1) (hsu ▸ hu.1) 1 (Or.inl rfl)
    have h1 := (hne hoff hq hσ).1 rfl
    have h2 := one_le_crossCount hθ
    omega
  · rw [← hsv, ← hsu, heq]
  · obtain ⟨θ, hθ, hoff, q, hq, hσ⟩ := h.sides _ _ hlt (hsu ▸ hu.1) (hsv ▸ hv.1) (-1) (Or.inr rfl)
    have h1 := (hne hoff hq hσ).2 rfl
    have h2 := one_le_crossCount hθ
    rw [crossCount_swap] at h1
    omega

end ComparisonTheorems.HatHomology
