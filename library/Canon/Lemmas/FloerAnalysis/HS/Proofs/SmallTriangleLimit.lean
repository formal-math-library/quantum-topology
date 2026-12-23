/-
The triangles near the product of disjoint small triangles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Mathlib.Analysis.Complex.AbsMax

/-!
# The limit at small triangles

A point on the circle of a triangular region is no interior point of it, so on disjoint regions
bounded by three families every region of two of the families reaches outside, as each region has
an edge on the third one.  Hence, when the triangles of `Sym^d(j)` in the classes of multiplicity
zero outside the regions are one triangle, those of families tending to `Sym^d(j)` are eventually
near it and in its class.

## Main results

* `FloerAnalysis.IsTriangleRegion.notMem_interior`: the circle is the frontier.
* `FloerAnalysis.meetsEveryRegion_of_dense`: regions reaching outside meet a dense set there.
* `FloerAnalysis.MultiAnalyticData.meetsEveryRegion_smallTriangles`: the three pairs.
* `FloerAnalysis.MultiAnalyticData.eventually_near_triangle`: near the one triangle.
* `FloerAnalysis.MultiAnalyticData.eventually_odd_triangles_of_bound`: odd counts from those near
  it.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A point of a region that goes to the circle is no interior point of the region. -/
theorem IsTriangleRegion.notMem_interior [RiemannSurface S] {K A B : Set S} {Φ : S → ℂ}
    {Ψ : ℂ → S} (h : IsTriangleRegion K A B Φ Ψ) {p : S} (hnorm : ‖Φ p‖ = 1) :
    p ∉ interior K := by
  intro hp
  set e := chartAt ℂ p
  have hep : e.symm (e p) = p := e.left_inv (mem_chart_source ℂ p)
  have hnhds : ∀ᶠ y in 𝓝 (e p), y ∈ e.target ∧ e.symm y ∈ interior K := by
    refine (e.open_target.eventually_mem (e.map_source (mem_chart_source ℂ p))).and ?_
    refine (e.continuousAt_symm (e.map_source (mem_chart_source ℂ p))).eventually_mem ?_
    rw [hep]
    exact isOpen_interior.mem_nhds hp
  have hd : ∀ᶠ y in 𝓝 (e p), DifferentiableAt ℂ (Φ ∘ e.symm) y := hnhds.mono fun y hy =>
    mdifferentiableAt_iff_differentiableAt.1
      ((h.mdifferentiable _ hy.2).comp y (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hy.1))
  have hm : IsLocalMax (norm ∘ (Φ ∘ e.symm)) (e p) := hnhds.mono fun y hy => by
    simpa [hep, hnorm] using mem_closedBall_zero_iff.1 (h.mapsTo (interior_subset hy.2))
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have hsame : ∀ᶠ y in 𝓝 (e p), y = e p := (hnhds.and hconst).mono fun y ⟨hy, hΦ⟩ => by
    rw [Function.comp_apply, Function.comp_apply, hep] at hΦ
    rw [← e.right_inv hy.1, ← h.left_inv _ (interior_subset hy.2), hΦ,
      h.left_inv _ (interior_subset hp)]
  obtain ⟨y, hy, hne⟩ :=
    ((hsame.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {e p}ᶜ))).exists
  exact hne hy

variable {d : ℕ} {a b : Fin d → Set S}

/-- If every region of the pair reaches out of `L`, a dense set there meets every region. -/
theorem meetsEveryRegion_of_dense (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {L D₀ : Set S} (hL : IsClosed L) (hD : Lᶜ ⊆ closure D₀)
    (hesc : ∀ p ∈ L, p ∉ ⋃ k, a k ∪ b k → ¬ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p ⊆ L) :
    MeetsEveryRegion a b D₀ := by
  intro p hp
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set U := connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl.connectedComponentIn
  obtain ⟨q, hqU, hqL⟩ : ∃ q ∈ U, q ∉ L := by
    by_contra hno
    push Not at hno
    exact hesc p (hno p (mem_connectedComponentIn hp)) hp hno
  obtain ⟨z, hz, hzD⟩ := mem_closure_iff.1 (hD hqL) _ (hUo.inter hL.isOpen_compl) ⟨hqU, hqL⟩
  exact ⟨z, hzD, hz.1⟩

/-- On disjoint triangular regions whose boundary has the curves of the pair, with a boundary
point off them on each, a dense set outside meets every region of the pair. -/
theorem meetsEveryRegion_of_triangleRegions [RiemannSurface S] {K : Fin d → Set S} {A B : Set S}
    {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
    (hR : ∀ k, IsTriangleRegion (K k) A B (Φ k) (Ψ k)) (hKc : ∀ k, IsClosed (K k))
    (hdisj : Pairwise (Function.onFun Disjoint K)) (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) (hsub : ∀ k, a k ∪ b k ⊆ A ∪ B)
    (hedge : ∀ k, ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ k z ∉ ⋃ j, a j ∪ b j) {D₀ : Set S}
    (hD : (⋃ k, K k)ᶜ ⊆ closure D₀) : MeetsEveryRegion a b D₀ := by
  classical
  refine meetsEveryRegion_of_dense ha hb (isClosed_iUnion_of_finite hKc) hD fun p hpL hp hU => ?_
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hCo : IsOpen (⋃ k, a k ∪ b k)ᶜ :=
    (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  set U := connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p
  -- interior points of the union are interior to their region
  have hint : ∀ k q, q ∈ U → q ∈ K k → q ∈ interior (K k) := fun k q hqU hq =>
    mem_interior.2 ⟨U ∩ (⋃ j ∈ ({k}ᶜ : Set (Fin d)), K j)ᶜ, fun s hs => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hU hs.1)
      by_cases hjk : j = k
      · exact hjk ▸ hj
      · exact absurd (mem_iUnion₂.2 ⟨j, hjk, hj⟩) hs.2,
      hCo.connectedComponentIn.inter
        ((Set.toFinite _).isClosed_biUnion fun j _ => hKc j).isOpen_compl,
      hqU, fun h => by
        obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hdisj hj) hqj hq⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hpL
  have hball : Φ k p ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne
    (mem_closedBall_zero_iff.1 ((hR k).mapsTo hk))
    fun h => (hR k).notMem_interior h (hint k p (mem_connectedComponentIn hp) hk))
  have hoff : MapsTo (Ψ k) (ball 0 1) (⋃ k, a k ∪ b k)ᶜ := fun z hz hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have hzb := ball_subset_closedBall hz
    have h1 : ‖z‖ = 1 := (hsub j hj).elim
      (fun h => by simpa [(hR k).right_inv z hzb] using
        ((hR k).side_right _ ((hR k).inv_mapsTo hzb) h).1)
      (fun h => by simpa [(hR k).right_inv z hzb] using
        ((hR k).side_left _ ((hR k).inv_mapsTo hzb) h).1)
    exact (mem_ball_zero_iff.1 hz).ne h1
  have hUsup : Ψ k '' ball 0 1 ⊆ U :=
    ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      ((hR k).inv_continuousOn.mono ball_subset_closedBall)).subset_connectedComponentIn
      ⟨_, hball, (hR k).left_inv p hk⟩ (image_subset_iff.2 hoff)
  obtain ⟨z, hz, hzoff⟩ := hedge k
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hcl : Ψ k z ∈ closure U := by
    refine closure_mono hUsup ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hzb
    exact ((hR k).inv_continuousOn.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
      ⟨z, hzb, rfl⟩
  obtain ⟨s, hs, hsU⟩ := mem_closure_iff.1 hcl _ hCo.connectedComponentIn
    (mem_connectedComponentIn hzoff)
  have hzU : Ψ k z ∈ U := by
    have e := (connectedComponentIn_eq hs).trans (connectedComponentIn_eq hsU).symm
    show Ψ k z ∈ connectedComponentIn _ p
    rw [← e]
    exact mem_connectedComponentIn hzoff
  exact (hR k).notMem_interior (by rw [(hR k).right_inv z hzb]; exact hz)
    (hint k _ hzU ((hR k).inv_mapsTo hzb))

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {K : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ} {Ψ : Fin D.d → ℂ → D.Surface}

/-- **The three pairs.**  Outside disjoint regions bounded by three families a dense set meets
every region of each pair of them. -/
theorem meetsEveryRegion_smallTriangles (hjl : j ≠ l)
    (hR : ∀ k, IsTriangleRegion (K k) (⋃ m, range (D.curve i m))
      ((⋃ m, range (D.curve j m)) ∪ ⋃ m, range (D.curve l m)) (Φ k) (Ψ k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    (hb : ∀ k, ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ k z ∈ ⋃ m, range (D.curve j m))
    (hc : ∀ k, ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ k z ∈ ⋃ m, range (D.curve l m))
    {D₀ : Set D.Surface} (hD : (⋃ k, K k)ᶜ ⊆ closure D₀) :
    MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) D₀ ∧
      MeetsEveryRegion (range ∘ D.curve j) (range ∘ D.curve l) D₀ ∧
      MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) D₀ := by
  have hcl : ∀ a m, IsClosed ((range ∘ D.curve a) m) := fun a m =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous m)).isClosed
  have hKc : ∀ k, IsClosed (K k) := fun k =>
    ((hR k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).inv_continuousOn).isClosed
  set A := ⋃ m, range (D.curve i m)
  set B := (⋃ m, range (D.curve j m)) ∪ ⋃ m, range (D.curve l m)
  have hsub : ∀ a m, a = i ∨ a = j ∨ a = l → (range ∘ D.curve a) m ⊆ A ∪ B := by
    rintro a m (rfl | rfl | rfl) p hp
    exacts [Or.inl (mem_iUnion.2 ⟨m, hp⟩), Or.inr (Or.inl (mem_iUnion.2 ⟨m, hp⟩)),
      Or.inr (Or.inr (mem_iUnion.2 ⟨m, hp⟩))]
  have hmem : ∀ {a₁ a₂ : Fin N} {p}, p ∈ ⋃ m, (range ∘ D.curve a₁) m ∪ (range ∘ D.curve a₂) m →
      p ∈ (⋃ m, range (D.curve a₁ m)) ∨ p ∈ ⋃ m, range (D.curve a₂ m) := fun h => by
    obtain ⟨m, hm | hm⟩ := mem_iUnion.1 h
    exacts [Or.inl (mem_iUnion.2 ⟨m, hm⟩), Or.inr (mem_iUnion.2 ⟨m, hm⟩)]
  -- the open edge on one of the last two families, outside the other one
  have hedge : ∀ k, ∀ a : Fin N, a = j ∨ a = l → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ σ * z.im →
        Ψ k z ∈ ⋃ m, range (D.curve (if a = j then l else j) m)) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ k z ∉ ⋃ m, (range ∘ D.curve i) m ∪ (range ∘ D.curve a) m := by
    intro k a ha σ hσ hon
    set f : ℝ → ℂ := fun t => ⟨-Real.sqrt (1 - t ^ 2), σ * t⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hf : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ = 1 ∧ (f t).re < 0 ∧ 0 ≤ σ * (f t).im := fun t ht => by
      have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨?_, neg_lt_zero.2 (Real.sqrt_pos.2 h1), ?_⟩
      · have hs := Real.mul_self_sqrt h1.le
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        linear_combination hs + t * t * hσσ
      · show 0 ≤ σ * (σ * t)
        rw [← mul_assoc, hσσ, one_mul]
        exact ht.1.le
    have hfin : ((⋃ m, range (D.curve a m)) ∩
        ⋃ m, range (D.curve (if a = j then l else j) m)).Finite := by
      refine D.finite_inter ?_
      rcases ha with rfl | rfl
      · simp [hjl]
      · simp [Ne.symm hjl]
    have hcb : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ closedBall (0 : ℂ) 1 := fun t ht =>
      mem_closedBall_zero_iff.2 (hf t ht).1.le
    have hinj : InjOn (fun t => Ψ k (f t)) (Ioo 0 1) := fun t ht t' ht' h => by
      have h' := congrArg Complex.im (((hR k).right_inv _ (hcb t ht)).symm.trans
        ((congrArg (Φ k) h).trans ((hR k).right_inv _ (hcb t' ht'))))
      simpa [f, show σ ≠ 0 from fun h0 => by simp [h0] at hσσ] using h'
    obtain ⟨t, ht, htj⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, Ψ k (f t) ∉ ⋃ m, range (D.curve a m) := by
      by_contra hall
      push Not at hall
      refine ((Ioo_infinite zero_lt_one).image hinj) (hfin.subset ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hall t ht, hon _ (hf t ht).1 (hf t ht).2.1.le (hf t ht).2.2⟩
    refine ⟨f t, (hf t ht).1, fun h => (hmem h).elim (fun h => ?_) htj⟩
    have h' := ((hR k).side_right _ ((hR k).inv_mapsTo (hcb t ht)) h).2
    rw [(hR k).right_inv _ (hcb t ht)] at h'
    exact absurd h' (hf t ht).2.1.not_ge
  refine ⟨meetsEveryRegion_of_triangleRegions hR hKc hdisj (hcl i) (hcl j)
      (fun m => union_subset (hsub i m (by simp)) (hsub j m (by simp)))
      (fun k => hedge k j (Or.inl rfl) 1 (Or.inl rfl) fun z h1 h2 h3 => ?_) hD,
    meetsEveryRegion_of_triangleRegions hR hKc hdisj (hcl j) (hcl l)
      (fun m => union_subset (hsub j m (by simp)) (hsub l m (by simp)))
      (fun k => ⟨1, by simp, fun h => ?_⟩) hD,
    meetsEveryRegion_of_triangleRegions hR hKc hdisj (hcl i) (hcl l)
      (fun m => union_subset (hsub i m (by simp)) (hsub l m (by simp)))
      (fun k => hedge k l (Or.inr rfl) (-1) (Or.inr rfl) fun z h1 h2 h3 => ?_) hD⟩
  · rw [if_pos rfl]
    exact hc k z h1 h2 (by linarith)
  · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h' := ((hR k).side_left _ ((hR k).inv_mapsTo h1) (hmem h)).2
    rw [(hR k).right_inv _ h1] at h'
    simp at h'
    linarith
  · rw [if_neg (Ne.symm hjl)]
    exact hb k z h1 h2 (by linarith)

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {D₀ : Set D.Surface} {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : ℕ → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ in
/-- **Near the one triangle.**  When the triangles of the complex structure in the classes of
multiplicity zero at `D₀` are `u₀` alone, those of families that tend to it are eventually in
every neighbourhood of `u₀` and in its class. -/
theorem eventually_near_triangle (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
      q ∉ range (D.curve l k))
    (hpos₁ : D.HasPositiveDiscsAt D₀ x) (hpos₂ : D.HasPositiveDiscsAt D₀ y)
    (hpos₃ : D.HasPositiveDiscsAt D₀ v)
    (hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ))
    (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
    (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ n in atTop, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c, u ∈ U ∧ c = Quot.mk _ ⟨u₀, h₀⟩ := by
  obtain ⟨O, hOU, hO, hu₀⟩ := mem_nhds_iff.1 hU
  refine (Δ.eventually_mem_near_complexStructure hij hjl hil hw hoff hpos₁ hpos₂ hpos₃ hbd hO
    (P := fun c => c = Quot.mk _ ⟨u₀, h₀⟩) (fun c hc W hW => ?_) hJ hfam hF).mono
    fun n hn c hc u hu => ⟨hOU (hn c hc u hu).1, (hn c hc u hu).2⟩
  obtain rfl : W = u₀ := huniq.le ⟨c, hc, hW⟩
  obtain ⟨h, e, -⟩ := hW
  exact ⟨hu₀, e.symm⟩

include Δ in
/-- **Odd counts from the triangles near the one triangle.**  If the class of `u₀` has index zero
and eventually an odd number of triangles in some neighbourhood of it, then eventually the
triangles of index zero in the classes of multiplicity zero at `D₀` are odd in number, provided
that the non-negative ones of these classes are bounded at the marked points and the discs with an
end at a vertex are seen at `D₀`. -/
theorem eventually_odd_triangles_of_bound (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
      q ∉ range (D.curve l k))
    (hpos₁ : D.HasPositiveDiscsAt D₀ x) (hpos₂ : D.HasPositiveDiscsAt D₀ y)
    (hpos₃ : D.HasPositiveDiscsAt D₀ v)
    (hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ))
    (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
    (hzero : ∀ q ∈ D₀, IsTriangleMultiplicity q (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v) 0)
    (hindex : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v) 0)
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
    (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u₀)
    (hodd : ∀ᶠ n in atTop, Odd {u ∈ U | u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n)
      (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v)}.ncard) :
    ∀ᶠ n in atTop, Odd {u | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard := by
  filter_upwards [hodd, Δ.eventually_near_triangle h₀ hij hjl hil hw hoff hpos₁ hpos₂ hpos₃
    hbd huniq hJ hfam hF hU] with n hn hnear
  convert hn using 3
  ext u
  refine ⟨fun ⟨c, hc, _, hu⟩ => ?_, fun ⟨_, hu⟩ => ⟨_, hzero, fun μ => ?_, hu⟩⟩
  · obtain ⟨hmem, rfl⟩ := hnear c hc u hu
    exact ⟨hmem, hu⟩
  · refine ⟨fun hμ => ?_, fun hμ => hμ ▸ hindex⟩
    exact (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl)
      (D.transverse i l hil) _).unique hμ hindex

end MultiAnalyticData

end FloerAnalysis
