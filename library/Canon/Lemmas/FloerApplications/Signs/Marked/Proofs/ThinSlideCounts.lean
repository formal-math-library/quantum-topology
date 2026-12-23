/-
Lemmas only: one triangle from each generator to its translate on a marked thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.NearCounts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlideMaps
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinTriangles
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList

/-!
# The counts of marked thin slides

The crossings of a generator, their translates and the rising zeros bound small regions off both
kinds of points.  A multi-periodic domain that is not negative outside them is zero, as the further
points of a rigid marking are a witness.  So a rigid triangle from the generator to its translate
has the multiplicities of the product of the small triangles, and near the complex structure there
is exactly one (Ozsváth and Szabó, Section 9.2).

## Main results

* `FarFloer.Signs.hasThinSlideCounts`: the counts.
-/

open Set Function Filter Topology Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **The counts of thin slides.** -/
theorem hasThinSlideCounts : HasThinSlideCounts := by
  intro D z B a ha hcore hx hR haA hcor
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨U, hU, hev⟩ := exists_thinTriangles (withCircles ha hcore hx).isCurveFamily_lower
    ha.isSmoothEmbedding (withCircles ha hcore hx).isCurveFamily_upper hx haA hcor
  obtain ⟨ν₁, hν₁, hν⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  refine ⟨U, hU, fun Q Kw circ lo hi ch q _ => ⟨ν₁, hν₁, fun ν hν' => ?_⟩⟩
  filter_upwards [hν hν'] with η ⟨_, htop, hdata⟩ T T' H hc hac hbc h3 hRc hadm Δ
  let M := moveTriple ha hcore hc hx hbc hac h3
  let θ : M.Generator 1 2 := ⟨SymmetricProductSpace.mk (thinTop B ν η),
    ⟨_, fun l => (htop l).1, rfl⟩, _, fun l => (htop l).2, rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  refine ⟨θ, hasNearTriangleCounts_of_eventually Δ fun x v ⟨r, hr, hrx, hrv⟩ => ?_⟩
  -- the crossings are on the circles before the slide by a permutation
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin D.d), ∀ k, r k ∈ range (B.coreCurve (τ k)) := by
    obtain ⟨p, hp, he⟩ := x.2.2
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p r).1 (he.trans hrx.symm)
    exact ⟨τ, fun k => hp (τ k)⟩
  obtain ⟨Kr, E, Φ, Ψ, χ, hreg, hdisj, hsecond, hthird, hvert, hKK, huniq⟩ :=
    hdata Kw circ lo hi U T T' H (fun _ _ => Subset.rfl) r τ fun k => ⟨hr k, hτ k⟩
  have hEc : IsClosed (⋃ k, Kr k) := isClosed_iUnion_of_finite fun k => by
    rw [← (hreg k).region.image_eq]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hband : ∀ p ∈ range D.w ∪ ↑z, p ∉ ⋃ k, Kr k := fun p hp h =>
    (mem_iUnion.1 h).elim fun k hk => disjoint_left.1 (hKK k) hk hp
  have hoffw : ∀ p ∈ range D.w ∪ ↑z, p ∉ ⋃ i, circleSet (M.curve i) := by
    rintro p hp hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases hp with ⟨m, rfl⟩ | hp
    · exact M.w_notMem m i hi
    · fin_cases i
      exacts [hR.notMem_circleSet hp (Or.inl hi), hR.notMem_circleSet hp (Or.inr hi),
        hRc.notMem_circleSet hp (Or.inr hi)]
  -- the test points
  set P := {p : D.Surface | p ∉ (⋃ i, circleSet (M.curve i)) ∪ ⋃ k, Kr k}
  have hzP : range D.w ∪ ↑z ⊆ P := fun p hp h => h.elim (hoffw p hp) (hband p hp)
  have hwP : range M.w ⊆ P := fun p hp => hzP (Or.inl hp)
  have hdense : (⋃ k, Kr k)ᶜ ⊆ closure P := fun p hp => mem_closure_iff.2 fun O hO hpO => by
    obtain ⟨w, hw, hw'⟩ := M.dense_compl_curves.inter_open_nonempty _
      (hO.inter hEc.isOpen_compl) ⟨p, hpO, hp⟩
    exact ⟨w, hw.1, fun h => h.elim hw' hw.2⟩
  have hoff : ∀ p ∈ P, p ∉ circleSet (M.curve 0) ∪ circleSet (M.curve 1) ∪ circleSet (M.curve 2) :=
    fun p hp h => hp (Or.inl (by rcases h with (h | h) | h <;> exact mem_iUnion.2 ⟨_, h⟩))
  have hPK : ∀ p ∈ P, ∀ k, p ∉ Kr k := fun p hp k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  have hxΨ : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I) := by
    rw [← hrx, funext fun k => (hvert k).1]
  have hvΨ : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I := by
    rw [← hrv, funext fun k => (hvert k).2.1]
    rfl
  have hyΨ : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) := by
    rw [funext fun k => (hvert k).2.2]
    exact (SymmetricProductSpace.mk_eq_mk_iff (thinTop B ν η) fun k => thinTop B ν η (τ k)).2
      ⟨τ, rfl⟩
  obtain ⟨u₀, hu₀, -, -, hmult, -⟩ := exists_translateTriangle (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) τ hreg hdisj
    (fun k p hp h => h.imp (fun h => hsecond k ⟨h, hp⟩) fun h => hthird k ⟨h, hp⟩)
    hxΨ hyΨ hvΨ hdense hoff hPK
  have hw₀ : IsWFreeTriangle M.w (Quot.mk _ ⟨u₀, hu₀⟩ :
      TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
        (torus (range ∘ M.curve 2)) x.1 θ.1 v.1) := fun m n =>
    ⟨fun h => (existsUnique_isTriangleMultiplicity
      (fun k hk => M.w_notMem m 0 (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => M.w_notMem m 1 (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => M.w_notMem m 2 (mem_iUnion.2 ⟨k, hk⟩)) _).unique h
        (hmult _ (hwP ⟨m, rfl⟩)), fun h => h ▸ hmult _ (hwP ⟨m, rfl⟩)⟩
  -- no other domain is non-negative outside the regions
  obtain ⟨p₀, hp₀⟩ := M.dense_compl_curves.nonempty
  obtain ⟨m₀, -⟩ := (M.component 0 p₀ fun h => hp₀ (mem_iUnion.2 ⟨0, h⟩)).exists
  have hzero : ∀ φ, M.IsMultiPeriodicDomain φ →
      (∀ p ∈ (⋃ k, Kr k)ᶜ, p ∉ (⋃ i, ⋃ c, range (M.curve i c)) → 0 ≤ φ p) →
      ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), φ p = 0 := fun φ hφ hpos p hp =>
    huniq (range D.w) z ⟨_, mem_range_self m₀⟩ subset_union_left subset_union_right
      (isCircleWitness_of_isRigid hR) (fun i _ hm => M.exists_isCrossingChart i hm) h3
      M.dense_compl_curves φ hφ (fun q hq hqK => hpos q hqK hq) p hp
  refine ⟨P, hzP, fun p hp => ⟨fun h => hoff p hp (Or.inl (Or.inl h)),
    fun h => hoff p hp (Or.inl (Or.inr h)), fun h => hoff p hp (Or.inr h)⟩,
    fun {Jab Jbc Jac K} hfam => ?_, fun J hJ hlim L hL hLlim => ?_⟩
  · ext u
    constructor
    · rintro ⟨ψ, hψ, hμ, hu⟩
      exact ⟨ψ, fun p hp => isTriangleMultiplicity_of_mem_moduli Δ (i := 0) (j := 1) (l := 2)
        (x := x) (y := θ) (v := v) (by decide) (by decide) (by decide) hw₀ (O := (⋃ k, Kr k)ᶜ)
        (fun q hq hq' => hmult q fun h => h.elim hq' hq) hzero hfam hψ hu
        (fun h => hp (Or.inl h)) (hmult p hp), hμ, hu⟩
    · rintro ⟨ψ, hψ, hμ, hu⟩
      exact ⟨ψ, fun m n => ⟨fun h => (existsUnique_isTriangleMultiplicity
        (fun k hk => M.w_notMem m 0 (mem_iUnion.2 ⟨k, hk⟩))
        (fun k hk => M.w_notMem m 1 (mem_iUnion.2 ⟨k, hk⟩))
        (fun k hk => M.w_notMem m 2 (mem_iUnion.2 ⟨k, hk⟩)) _).unique h
          (hψ _ (hwP ⟨m, rfl⟩)), fun h => h ▸ hψ _ (hwP ⟨m, rfl⟩)⟩, hμ, hu⟩
  · exact eventually_ncard_regionTriangle Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) (p := 4) (by norm_num) (by norm_num) hadm τ hreg hdisj hsecond hthird hxΨ hyΨ
      hvΨ hwP hdense hoff hPK hJ hlim hL hLlim

end FarFloer.Signs

end
