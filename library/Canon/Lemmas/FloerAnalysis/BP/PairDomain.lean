/-
The domains of classes in a finger model.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairClass
import Canon.Lemmas.FloerAnalysis.BP.PairPeriodic
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# Domains in a finger model

Let a diagram have two or more circles in each family.  In a finger model the domain of a class
between generators with the same new point `u` and one multiplicity at the new basepoint and at
the old one next to it has alternating sum zero at the crossings on the new circles, so less a
multiple of the finger domain it extends to a function on the regions of the smaller diagram with
the corners of the two old generators, which is the domain of a class.

## Main results

* `FloerAnalysis.BP.PairData.IsFinger.exists_domain_eq`: the domains.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

open Classical in
/-- A point is among the points of an appended tuple as often as among the old ones, once more if
it is the new point. -/
theorem count_points_appendPoint {S : Type*} [TopologicalSpace S] {d : ℕ}
    (x : SymmetricProductSpace S d) (e p : S) :
    (SymmetricProductSpace.points (appendPoint (x, e))).count p =
      (SymmetricProductSpace.points x).count p + if p = e then 1 else 0 := by
  rw [points_appendPoint, Multiset.count_cons]

/-- The domain of a class takes one value near every point off the circles. -/
theorem eventually_domain_eq (D : PointedDiagram) {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {g : D.Surface → ℤ}
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) :
    ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ w in 𝓝 z, g w = g z := fun _ hz =>
  hg.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hz

namespace PairData

variable {D : PointedDiagram} {P : PairData D} {H V : Set D.Surface} {j : Fin D.k}

/-- A function constant near the points off the old circles has at the new basepoint and at the
old one next to it its value at a common point of the new circles. -/
theorem IsFinger.apply_eq (h : P.IsFinger H V j) {e : D.Surface}
    (he : e ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) : g P.p = g e ∧ g (D.w j) = g e := by
  obtain ⟨c, hc, h0, -, h2, -⟩ := h.quarters e he
  obtain ⟨d, hdt, hd0, -, hds⟩ := exists_chart_of_isCrossingChart_univ hc
  have hsub := P.compl_subset_compl_old
  have heO : e ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 he.1
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 ((d.continuousAt_symm
    (by simp [hdt] : (0 : ℂ) ∈ d.target)).preimage_mem_nhds (hd0.symm ▸ hg e heO))
  have key : ∀ (i : ZMod 4) (x : D.Surface), cornerSet c i ⊆ connectedComponentIn
      (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ x → g x = g e := by
    intro i x hx
    obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball i hr
    have hzc : d.symm z ∈ cornerSet c i := hds i ▸ mem_image_of_mem _ hz
    have h' := eq_of_mem_connectedComponentIn
      (U' := (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ)
      (fun y hy => hg y (hsub hy)) (hx hzc)
    have h'' : g (d.symm z) = g (d.symm 0) := hrv hzr
    rw [← h', h'', hd0]
  exact ⟨key 0 P.p h0, key 2 (D.w j) h2⟩

open Classical in
/-- A generator has no points on the new circles. -/
theorem count_points_eq_zero (P : PairData D) (t : D.Generator) {p : D.Surface}
    (hp : p ∈ range P.a ∪ range P.b) : (SymmetricProductSpace.points t.1).count p = 0 := by
  refine Multiset.count_eq_zero.2 fun hmem => ?_
  obtain ⟨⟨s, hs, hst⟩, s', hs', hst'⟩ := t.2
  have hL : p ∈ circleSet D.lower := by
    rw [← hst, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨k, rfl⟩ := hmem
    exact mem_iUnion.2 ⟨k, hs k⟩
  have hU : p ∈ circleSet D.upper := by
    rw [← hst', SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨k, rfl⟩ := hmem
    exact mem_iUnion.2 ⟨k, hs' k⟩
  exact hp.elim (fun h => disjoint_left.1 P.disjoint_new.1 h (Or.inl hL))
    fun h => disjoint_left.1 P.disjoint_new.2 h hU

/-- **Domains in a finger model.**  With at least two circles in each family of the smaller diagram, a
class between generators with the same new point and one multiplicity `c` at the new basepoint
and at the old one next to it has the domain of a class of the smaller diagram, of multiplicity
`c` at that point, plus a multiple of the finger domain. -/
theorem IsFinger.exists_domain_eq (h : P.IsFinger H V j) (hd : 2 ≤ D.d)
    (t t' : D.Generator) (u : ↥(range P.a ∩ range P.b))
    {ψ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (u : D.Surface)))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), (u : D.Surface)))}
    {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ f) {c : ℤ}
    (hp : f P.p = c) (hj : f (D.w j) = c) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (t : SymmetricProductSpace D.Surface D.d) t') (g : D.Surface → ℤ) (m : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧ g u = c ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper),
          f x = g x + m * fingerDomain H V x := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set F : Set D.Surface := circleSet P.addPair.lower ∪ circleSet P.addPair.upper with hF
  have hreg : ∀ z ∉ F, ∀ w ∈ connectedComponentIn Fᶜ z, f w = f z := fun z hz w hw =>
    hf.eq_of_mem_connectedComponentIn (fun k => (P.addPair.isClosed_circles k).1)
      (fun k => (P.addPair.isClosed_circles k).2) hz hw
  have hK := hf.hasCorners P.addPair.isCurveFamily_lower P.addPair.isCurveFamily_upper
    P.addPair.crosses
  -- on the new circles the two ends have the same points
  have hsum : ∀ p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper,
      p ∈ range P.a ∪ range P.b →
        ∀ e, IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p e →
          ∀ q : ZMod 4 → D.Surface, (∀ i, q i ∈ cornerSet e i) →
            ∑ i : ZMod 4, (-1) ^ i.val * (f (q i) - c) = 0 := fun p hp hp' e he q hq => by
    obtain ⟨Ψ, hΨ, hax, halt⟩ := hK p hp
    rw [count_points_appendPoint, count_points_appendPoint, count_points_eq_zero P t hp',
      count_points_eq_zero P t' hp', sub_self] at halt
    have hΨc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have he0 : CornerChart.alternatingSum f e = 0 := by
      rcases CornerChart.alternatingSum_eq_or_neg hreg he hΨc with h' | h' <;> simp [h', halt]
    have hq' : ∀ i, f (q i) = f (quadrantPoint e i) := fun i =>
      hreg _ (he.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))).2 _
        ((he.isPreconnected_cornerSet i).subset_connectedComponentIn
          (mem_image_of_mem _ (CornerChart.middle_mem_sector i))
          (fun y hy => (he.cornerSet_subset i hy).2) (hq i))
    simp only [CornerChart.alternatingSum] at he0
    rw [sum_neg_one_pow_val_mul (fun i => f (q i) - c), hq', hq', hq', hq']
    linarith
  obtain ⟨m, g, hgu, hgc, hgeq⟩ := h.exists_extend_add_fingerDomain u.2 (φ := fun x => f x - c)
    (fun x hx y hy => by rw [hreg x hx.2 y (by rwa [← compl_eq_univ_sdiff] at hy)]) hsum
    (by simp [hp]) (by simp [hj])
  set G : D.Surface → ℤ := fun x => g x + c with hG
  have hGc : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, G y = G x := fun x hx =>
    (hgc x hx).mono fun y hy => by simp [hG, hy]
  -- near an old crossing the finger domain is constant
  have hGK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) G t.1 t'.1 := by
    intro p hp
    have hn : p ∉ range P.a ∪ range P.b := fun h' => h'.elim
      (fun h'' => disjoint_left.1 P.disjoint_new.1 h'' (Or.inl hp.1))
      fun h'' => disjoint_left.1 P.disjoint_new.2 h'' hp.2
    obtain ⟨Ψ, hΨ, hsub, hax⟩ := exists_straightening_chart D hp
      (Filter.inter_mem ((P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl.mem_nhds hn)
        (h.eventually_fingerDomain hn))
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hax' : ∀ z ∈ Ψ.source, (z ∈ circleSet P.addPair.lower ↔ (Ψ z).im = 0) ∧
        (z ∈ circleSet P.addPair.upper ↔ (Ψ z).re = 0) := fun z hz => by
      have hz' := (hsub hz).1
      simp only [mem_compl_iff, mem_union, not_or] at hz'
      rw [P.circleSet_lower, P.circleSet_upper]
      simpa [hz'.1, hz'.2] using hax z hz
    have hpF : p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := by
      rw [P.circleSet_lower, P.circleSet_upper]
      exact ⟨Or.inr hp.1, Or.inr hp.2⟩
    have halt := hK.alternatingSum_eq hreg hpF one_ne_zero hΨ hax'
    have hne : p ≠ u := fun h' => hn (Or.inl (h' ▸ u.2.1))
    rw [count_points_appendPoint, count_points_appendPoint, if_neg hne, add_zero, add_zero] at halt
    have hΨc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax'
    have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv Ψ) i) =
        G (quadrantPoint (CornerChart.onUniv Ψ) i) + m * fingerDomain H V p := fun i => by
      have hi := hΨc.cornerSet_subset i (mem_image_of_mem _ (CornerChart.middle_mem_sector i))
      have hs : quadrantPoint (CornerChart.onUniv Ψ) i ∈ Ψ.source := by
        rw [quadrantPoint, CornerChart.onUniv_symm_apply]
        exact Ψ.map_target (hΨ.target_eq ▸
          mem_ball_zero_iff.2 ((mem_sector_iff i _).1 (CornerChart.middle_mem_sector i)).1)
      have := hgeq (quadrantPoint (CornerChart.onUniv Ψ) i) hi.2
      have hfd : fingerDomain H V (quadrantPoint (CornerChart.onUniv Ψ) i) =
          fingerDomain H V p := (hsub hs).2
      rw [← hfd]
      simp only [hG]
      linarith
    rw [← halt]
    simp only [CornerChart.alternatingSum, hval]
    ring
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners hd t t' (f := G)
    (fun z hz w hw => eq_of_mem_connectedComponentIn
      (U' := offCurves (range ∘ D.lower) (range ∘ D.upper)) (fun q hq => hGc q hq) hw) hGK
  refine ⟨φ, G, m, hφ, by simp [hG, hgu], hGc, fun x hx => ?_⟩
  have := hgeq x hx
  simp only [hG]
  linarith

end PairData

end FloerAnalysis.BP
