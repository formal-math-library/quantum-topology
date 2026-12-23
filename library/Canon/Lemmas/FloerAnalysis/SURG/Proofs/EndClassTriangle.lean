/-
The triangle at the tops of one step of the winding.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandDirections
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.TranslateList
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassWindows
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# The triangle at the tops of a step

Over windows of three crossings the regions between the core and the two graphs are disjoint
triangles, one in each band.  Their product is a class of index zero at the tops with multiplicity
zero off the regions, and for the complex structure it holds the only triangle of the classes that
vanish there.  As the non-negative domain at the tops that avoids `w` is unique, this class is the
list of the domains there, so odd counts make the coefficient of the product of the tops at the top
one.

## Main definitions

* `FloerAnalysis.Surgery.topRegion`: the regions of the windows.

## Main results

* `FloerAnalysis.Surgery.exists_topRegions`: the regions.
* `FloerAnalysis.Surgery.exists_topTriangle`: the triangle.
* `FloerAnalysis.Surgery.exists_nhds_forall_coefficient`: a coefficient from a list of one domain.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_stepTriangle`: the tops of a step.
-/

noncomputable section

open Set Metric Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Topology Real TensorProduct

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsStrand IsEdgeTurns strandRegion strandSide strandFloor wave)

section Windows

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {G : Fin d → ℝ × ℝ → S} {a b c : Fin d → Circle → S} {u q p φ₁ φ₂ ρ : Fin d → ℝ}
  {g h : Fin d → ℝ → ℝ}

/-- The regions of the windows. -/
def topRegion (G : Fin d → ℝ × ℝ → S) (u q p : Fin d → ℝ) (g h : Fin d → ℝ → ℝ) : Set S :=
  ⋃ k, strandRegion (G k) (u k) (q k) (p k) (g k) (h k)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The regions lie over the intervals of their triangles, no higher than the upper graphs. -/
theorem exists_of_mem_topRegion
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t) {x : S} (hx : x ∈ topRegion G u q p g h) :
    ∃ k, ∃ z : ℝ × ℝ, z.1 ∈ Icc (u k) (p k) ∧ |z.2| ≤ |g k z.1| ∧ G k z = x := by
  obtain ⟨k, z, ⟨hz, h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
  refine ⟨k, z, hz, ?_, rfl⟩
  have h0 : 0 ≤ strandFloor (q k) (h k) z.1 := by
    unfold strandFloor
    split_ifs with hzq
    exacts [le_rfl, (hpos k z.1 ⟨not_le.1 hzq, hz.2⟩).le]
  rw [abs_of_nonneg (h0.trans h1)]
  exact h2.trans (le_abs_self _)

/-- **The regions of the windows**: disjoint triangles, each in a chart in which its sides, on
the circles of one index, turn as straight sides. -/
theorem exists_topRegions [PreconnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c)
    (hbc : Crosses b c)
    (W : ∀ k, IsTopWindow (G k) a b c k (u k) (q k) (p k) (φ₁ k) (φ₂ k) (ρ k) (g k) (h k))
    (hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j)
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t) :
    ∃ (Φ : Fin d → S → ℂ) (Ψ : Fin d → ℂ → S) (χ : Fin d → OpenPartialHomeomorph S ℂ)
      (σa σb σc : Fin d → ℝ → Circle) (La Lb Lc : Fin d → ℝ → ℝ),
      (∀ k, IsTriangleRegion (strandRegion (G k) (u k) (q k) (p k) (g k) (h k)) (circleSet a)
        (circleSet b ∪ circleSet c) (Φ k) (Ψ k)) ∧
      Pairwise (onFun Disjoint fun k => strandRegion (G k) (u k) (q k) (p k) (g k) (h k)) ∧
      (∀ k, χ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) ∧
      (∀ k, strandRegion (G k) (u k) (q k) (p k) (g k) (h k) ⊆ (χ k).source) ∧
      (∀ k, IsEdgeTurns (χ k) (Ψ k) (a k) (b k) (c k) (σa k) (σb k) (σc k) (La k) (Lb k) (Lc k)) ∧
      (∀ k (z : ℂ), ‖z‖ = 1 → 0 ≤ z.re → Ψ k z ∈ range (a k)) ∧
      (∀ k (z : ℂ), ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ k z ∈ range (b k)) ∧
      (∀ k (z : ℂ), ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ k z ∈ range (c k)) ∧
      (∀ k, a k (Circle.exp (u k)) = Ψ k (-I)) ∧ (∀ k, b k (Circle.exp (p k)) = Ψ k (-1)) ∧
      ∀ k, a k (Circle.exp (q k)) = Ψ k I := by
  classical
  have hwin : ∀ k, ∀ t ∈ Icc (u k) (p k), t ∈ Icc (φ₁ k) (φ₂ k) := fun k t ht =>
    ⟨(W k).lt_left.le.trans ht.1, ht.2.trans (W k).lt_right.le⟩
  have hex : ∀ k, ∃ (Φ : S → ℂ) (Ψ : ℂ → S),
      IsTriangleRegion (strandRegion (G k) (u k) (q k) (p k) (g k) (h k)) (circleSet a)
        (circleSet b ∪ circleSet c) Φ Ψ ∧
      Ψ (-I) = G k (u k, 0) ∧ Ψ I = G k (q k, 0) ∧ Ψ (-1) = G k (p k, g k (p k)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ strandSide (G k) (u k) (q k)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im →
        Ψ z ∈ (fun t => G k (t, h k t)) '' Icc (q k) (p k)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
        Ψ z ∈ (fun t => G k (t, g k t)) '' Icc (u k) (p k) := fun k => by
    have hs := (W k).strand
    obtain ⟨Φ, Ψ, hR, hrest⟩ := (W k).isBand.exists_strandTriangle hs (W k).positive
      (t₀ := (u k + q k) / 2) ⟨by linarith [hs.lt_left], by linarith [hs.lt_left]⟩
      ((W k).smooth_upper.differentiable one_ne_zero _)
      (fun z hz hz' => (W k).eq_b z (hwin k _ hz) hz')
      (fun z hz hz' => (W k).eq_c z (hwin k _ hz) hz')
    refine ⟨Φ, Ψ, { hR with side_right := fun x hx hxa => ?_ }, hrest⟩
    refine hR.side_right x hx ?_
    obtain ⟨⟨t, y⟩, hz, rfl⟩ := id hx
    obtain rfl : y = 0 := (W k).eq_a (t, y) (hwin k _ hz.1) (hs.mem_strip hz) hxa
    refine ⟨t, ⟨hz.1.1, not_lt.1 fun hlt => ?_⟩, rfl⟩
    have h1 := hz.2.1
    simp only [strandFloor, hlt.not_ge, if_false] at h1
    exact (hpos k t ⟨hlt, hz.1.2⟩).not_ge h1
  choose Φ Ψ hR hx hv hy hsa hsc hsb using hex
  choose φ hφ hsrc σa σb σc La Lb Lc he using fun k =>
    (W k).isBand.exists_edgeTurns (W k).positive (W k).strand (W k).smooth_upper
      (W k).smooth_lower ha hb hc hab hbc hac (i := k) (j := k) (l := k)
      (fun t => ⟨_, (W k).param_a t⟩) (fun t ht => ⟨_, (W k).param_b t ht⟩)
      (fun t ht => ⟨_, (W k).param_c t ht⟩) (hR k).inv_continuousOn (hx k) (hv k) (hy k) (hsa k)
      (hsc k) (hsb k)
  have hdR : Pairwise (onFun Disjoint fun k => strandRegion (G k) (u k) (q k) (p k) (g k) (h k)) := fun i j hij => disjoint_left.2 fun x hi hj => by
    obtain ⟨z, hz, rfl⟩ := hi
    obtain ⟨z', hz', e⟩ := hj
    exact hij (hdisj i j z z' ((W i).strand.mem_strip hz) ((W j).strand.mem_strip hz') e.symm)
  refine ⟨Φ, Ψ, φ, σa, σb, σc, La, Lb, Lc, hR, hdR, hφ, hsrc, he, fun k z h1 h2 => ?_,
    fun k z h1 h2 h3 => ?_, fun k z h1 h2 h3 => ?_, fun k => ((W k).param_a _).trans (hx k).symm,
    fun k => ((W k).param_b _ ((W k).strand.small _
      ⟨((W k).strand.lt_left.trans (W k).strand.lt_right).le, le_rfl⟩).1).trans (hy k).symm,
    fun k => ((W k).param_a _).trans (hv k).symm⟩
  · obtain ⟨t, -, e⟩ := hsa k z h1 h2
    exact ⟨_, ((W k).param_a t).trans e⟩
  · obtain ⟨t, ht, e⟩ := hsb k z h1 h2 h3
    exact ⟨_, ((W k).param_b t ((W k).strand.small t ht).1).trans e⟩
  · obtain ⟨t, ht, e⟩ := hsc k z h1 h2 h3
    exact ⟨_, ((W k).param_c t ((W k).strand.small t
      ⟨(W k).strand.lt_left.le.trans ht.1, ht.2⟩).2).trans e⟩

/-- **The triangle of the windows.**  It has index zero and multiplicity zero off the regions, and
is the only triangle for the complex structure in the classes that vanish on a set dense there. -/
theorem exists_topTriangle [Nonempty S] [PreconnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c)
    (hbc : Crosses b c)
    (W : ∀ k, IsTopWindow (G k) a b c k (u k) (q k) (p k) (φ₁ k) (φ₂ k) (ρ k) (g k) (h k))
    (hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j)
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t) :
    IsClosed (topRegion G u q p g h) ∧
    ∃ (ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k)))
        (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k)))
        (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))))
      (u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0 ∧
      u₀ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ ∧
      (∀ x ∉ topRegion G u q p g h, IsTriangleMultiplicity x ψ₀ 0) ∧
      ∀ P : Set S, (topRegion G u q p g h)ᶜ ⊆ closure P → Disjoint P (topRegion G u q p g h) →
        (∀ x ∈ P, x ∉ circleSet a ∧ x ∉ circleSet b ∧ x ∉ circleSet c) →
        {w | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
            (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k)))
            (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k)))
            (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))),
          (∀ x ∈ P, IsTriangleMultiplicity x ψ 0) ∧
            w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀} := by
  obtain ⟨Φ, Ψ, χ, σa, σb, σc, La, Lb, Lc, hR, hdR, hχ, hsrc, he, hsa, hsb, hsc, hx, hy, hv⟩ :=
    exists_topRegions ha hb hc hab hac hbc W hdisj hpos
  have hXc : IsClosed (topRegion G u q p g h) := isClosed_iUnion_of_finite fun k =>
    ((hR k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).inv_continuousOn).isClosed
  have sA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ a) :=
    fun z h1 h2 => ⟨_, fun k => hsa k z h1 h2, rfl⟩
  have sB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ b) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsb k z h1 h2 h3, rfl⟩
  have sC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im →
      (SymmetricProductSpace.mk fun k => Ψ k z) ∈ torus (range ∘ c) :=
    fun z h1 h2 h3 => ⟨_, fun k => hsc k z h1 h2 h3, rfl⟩
  have vx : (SymmetricProductSpace.mk fun k => a k (Circle.exp (u k))) =
      SymmetricProductSpace.mk fun k => Ψ k (-I) := congrArg _ (funext hx)
  have vy : (SymmetricProductSpace.mk fun k => b k (Circle.exp (p k))) =
      SymmetricProductSpace.mk fun k => Ψ k (-1) := congrArg _ (funext hy)
  have vv : (SymmetricProductSpace.mk fun k => a k (Circle.exp (q k))) =
      SymmetricProductSpace.mk fun k => Ψ k I := congrArg _ (funext hv)
  obtain ⟨u₀, hW, hu₀, hmem, hmult⟩ := exists_smallTriangle sA sB sC vx vy vv hR
  refine ⟨hXc, Quot.mk _ ⟨u₀, hW⟩, u₀, isTriangleIndex_of_edgeTurns hR hdR hu₀ hW hχ hsrc ha hb hc
    he, hmem, fun x hx' => hmult x fun k hk => hx' (mem_iUnion.2 ⟨k, hk⟩), fun P hP hPX hoff => ?_⟩
  have hPK : ∀ x ∈ P, ∀ k, x ∉ strandRegion (G k) (u k) (q k) (p k) (g k) (h k) :=
    fun x hx' k hk => disjoint_left.1 hPX hx' (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨w, hw, huniq⟩ := setOf_smallTriangle_eq (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) hR sA sB sC vx vy vv hdR hP (fun x hx' => (hoff x hx').1)
    (fun x hx' => (hoff x hx').2.1) (fun x hx' => (hoff x hx').2.2) hPK
  rw [show u₀ = w from ContinuousMap.ext fun z => (hu₀ z).trans (hw z).symm]
  exact huniq

end Windows

variable {N : ℕ} {M : MultiDiagram N}

/-- **One domain.**  A class that holds a triangle for the complex structure and vanishes on `D`,
when the non-negative domains at its vertices that avoid the basepoints agree, lists them. -/
theorem hasDomainList_of_unique {i j l : Fin N} {x y v : SymmetricProductSpace M.Surface M.d}
    {ψ₀ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀)
    {D : Set M.Surface} (hwD : range M.w ⊆ D)
    (hoff : ∀ p ∈ D,
      p ∉ circleSet (M.curve i) ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet (M.curve l))
    (hψ₀ : ∀ p ∈ D, IsTriangleMultiplicity p ψ₀ 0)
    (huniq : ∀ f f' : M.Surface → ℤ,
      HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l) x y v f →
      HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l) x y v f' →
      (∀ p ∈ range M.w, f p = 0) → (∀ p ∈ range M.w, f' p = 0) →
      (∀ p ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        0 ≤ f p) →
      (∀ p ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        0 ≤ f' p) →
      ∀ p ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        f p = f' p) :
    HasDomainList M i j l x y v (fun _ : Unit => D) fun _ _ => 0 := by
  obtain ⟨f₀, hf₀, hnn₀, hm₀⟩ := HS.exists_nonneg_isTriangleDomain (B := univ) (V := univ)
    (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) (M.isCurveFamily_curve l)
    isOpen_univ (subset_univ _) (fun _ _ _ _ _ => rfl)
    (fun p hp => ⟨p, mem_connectedComponentIn hp, trivial⟩) hu₀
  have hzero : ∀ p ∈ D, f₀ p = 0 := fun p hp =>
    ((hm₀ p (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2 0).1 (hψ₀ p hp)).symm
  refine ⟨fun _ => hwD, fun _ => hoff, fun g hg hgw hnn _ _ _ _ => ⟨(), fun _ p hp => ?_⟩,
    fun _ _ _ => rfl, fun k k' hne => absurd (Subsingleton.elim k k') hne⟩
  rw [huniq g f₀ hg hf₀ hgw (fun q hq => hzero q (hwD hq)) hnn hnn₀ p
    ⟨⟨trivial, fun e => e.elim (hoff p hp).1 (hoff p hp).2.1⟩, (hoff p hp).2.2⟩, hzero p hp]

/-- **A coefficient from one domain.**  With the odd count for a list of one domain, for paths
near the complex structure every generic set holds a family for which the coefficient of the
product of the two generators at the third is one. -/
theorem exists_nhds_forall_coefficient (Δ : MultiAnalyticData M) {i j l : Fin N} (hil : i ≠ l)
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l} {D : Set M.Surface}
    (hlist : HasDomainList M i j l x.1 y.1 v.1 (fun _ : Unit => D) fun _ _ => 0)
    (hodd : HasOddCountAt Δ i j l x.1 y.1 v.1 D) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
            (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v = 1 := by
  classical
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_parity Δ (ι := Unit) (fun _ => x.1) (fun _ => y.1)
    (fun _ => v.1) (κ := fun _ => Unit) (D := fun _ _ => D) (f := fun _ _ _ => 0)
    (fun _ => hlist) (fun _ _ => hodd)
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨K, hK, hcard⟩ := h J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP
  refine ⟨K, hK, ?_⟩
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  have : Fintype (M.Generator i l) := Fintype.ofFinite _
  simp only [triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finset.sum_eq_single v
    (fun w _ hw => Finsupp.single_eq_of_ne hw.symm) (fun hv => absurd (Finset.mem_univ v) hv),
    Finsupp.single_eq_same, hcard ()]
  simp

namespace WindingFrame.IsLongitudeBand

/-- **The tops of a step.**  In a multi-diagram with the winding family, the one moved by a turn
with its dip and the wave, the three tops span a class of index zero whose regions miss `w`.  It
lists the domains there, and odd counts on a set dense off the regions give, for paths near the
complex structure and in every generic set, coefficient one at the top. -/
theorem exists_stepTriangle {F : WindingFrame M.Surface M.d} {κ : ℝ} {L : ℝ × ℝ → M.Surface}
    (hL : F.IsLongitudeBand κ L) (a b : ℕ) {e ψ c η A φ ρ : ℝ} (he : |e| ≤ 1 / 128)
    (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo 0 ρ) (hA : A ∈ Ioo 0 ρ) (hρ : ρ < 1)
    (hρ₀ : ρ ≤ windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hρ₁ : ρ ≤ 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hφ : |φ| < 1 / 4) (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2)
    (hηs : η ≤ 1 - stepTurns (-(11 / 32))) {i j l : Fin N} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hi : M.curve i = F.winding a (b + 1))
    (hj : M.curve j = F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
    (hl : M.curve l =
      F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ)))
    (hw : ∀ m, M.w m = F.wPoint) :
    ∃ (u p φ₁ φ₂ : Fin M.d → ℝ) (g : Fin M.d → ℝ → ℝ),
      (∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (M.curve i) (M.curve j) (M.curve l) k (u k)
        φ (p k) (φ₁ k) (φ₂ k) ρ (g k) (wave (A * Real.cos φ, -(A * Real.sin φ)))) ∧
      ∃ (θ : M.Generator i j) (θ' : M.Generator j l) (θ'' : M.Generator i l) (X : Set M.Surface)
        (ψ₀ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
          (torus (range ∘ M.curve l)) θ.1 θ'.1 θ''.1)
        (u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)),
        θ.1 = SymmetricProductSpace.mk (fun k => M.curve i k (Circle.exp (u k))) ∧
        θ'.1 = SymmetricProductSpace.mk (fun k => M.curve j k (Circle.exp (p k))) ∧
        θ''.1 = SymmetricProductSpace.mk (fun k => M.curve i k (Circle.exp φ)) ∧
        X = topRegion (F.windingBand L a (b + 1)) u (fun _ => φ) p g
          (fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) ∧
        IsClosed X ∧ Disjoint X (range M.w) ∧ IsWFreeTriangle M.w ψ₀ ∧
        IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ₀ 0 ∧
        u₀ ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ ∧
        (∀ x ∉ X, IsTriangleMultiplicity x ψ₀ 0) ∧
        ∀ P : Set M.Surface, range M.w ⊆ P → Disjoint P X → Xᶜ ⊆ closure P →
          (∀ x ∈ P, x ∉ circleSet (M.curve i) ∧ x ∉ circleSet (M.curve j) ∧
            x ∉ circleSet (M.curve l)) →
          {w | ∃ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
              (torus (range ∘ M.curve l)) θ.1 θ'.1 θ''.1,
            (∀ x ∈ P, IsTriangleMultiplicity x ψ 0) ∧
              w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀} ∧
          ∀ Δ : MultiAnalyticData M, HasOddCountAt Δ i j l θ.1 θ'.1 θ''.1 P →
            ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
              ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
                IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
                IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
                IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
                ∀ Q, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
                    (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
                  ∃ K, Q K ∧ triangleMap (range ∘ M.curve i) (range ∘ M.curve j)
                    (range ∘ M.curve l) M.w K (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1)
                      θ'' = 1 := by
  have : PreconnectedSpace M.Surface := F.isOfType.connectedSpace.toPreconnectedSpace
  have hab := (M.pair i j hij).crosses
  have hac := (M.pair i l hil).crosses
  have hbc := (M.pair j l hjl).crosses
  obtain ⟨u, p, φ₁, φ₂, g, hW, hwT, hoffw, hgp, huniq⟩ :=
    hL.exists_unique_topDomain a b he hc hη hA hρ hρ₀ hρ₁ hφ hψ hψ' hηs (hi ▸ hj ▸ hab)
      (hi ▸ hl ▸ hac) (hj ▸ hl ▸ hbc)
  rw [← hi, ← hj, ← hl] at hW hwT huniq
  have hdisj := hL.windingBand_disjoint (a := a) (b := b + 1)
  set h := wave (A * Real.cos φ, -(A * Real.sin φ))
  obtain ⟨hXc, ψ₀, u₀, hind, hu₀, hmult, hone⟩ := exists_topTriangle
    (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) hab hac hbc hW
    hdisj (fun k => (hgp k).2)
  set X := topRegion (F.windingBand L a (b + 1)) u (fun _ => φ) p g (fun _ => h)
  have hXw : Disjoint X (range M.w) := disjoint_left.2 fun x hx hxw => by
    obtain ⟨m, rfl⟩ := hxw
    obtain ⟨k, z, hz, hzg, e⟩ := exists_of_mem_topRegion (fun k => (hgp k).2) hx
    exact hoffw k z ((hzg.trans ((hgp k).1 z.1 hz)).trans (le_max_right _ _)) (e.trans (hw m))
  have hz : ∀ k, u k ∈ Icc (u k) (p k) ∧ p k ∈ Icc (u k) (p k) := fun k =>
    ⟨⟨le_rfl, ((hW k).strand.lt_left.trans (hW k).strand.lt_right).le⟩,
      ((hW k).strand.lt_left.trans (hW k).strand.lt_right).le, le_rfl⟩
  let θ : M.Generator i j := ⟨SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)),
    ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp (u k), by
      have e := (hW k).strand.zero_left
      rw [(hW k).param_a, (hW k).param_b _ (by simp [e]), e]⟩, rfl⟩⟩
  let θ' : M.Generator j l := ⟨SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)),
    ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp (p k), by
      have hs := (hW k).strand.small _ (hz k).2
      rw [(hW k).param_b _ hs.1, (hW k).param_c _ hs.2, (hW k).strand.meet_right]⟩, rfl⟩⟩
  let θ'' : M.Generator i l := ⟨SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp φ),
    ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp φ, by
      have e := (hW k).strand.zero_middle
      rw [(hW k).param_a, (hW k).param_c _ (by simp [e]), e]⟩, rfl⟩⟩
  have hwX : ∀ m, M.w m ∉ X := fun m hm => disjoint_left.1 hXw hm (mem_range_self m)
  refine ⟨u, p, φ₁, φ₂, g, hW, θ, θ', θ'', X, ψ₀, u₀, rfl, rfl, rfl, rfl, hXc, hXw,
    fun m n => ⟨fun hn => ?_, fun e => e ▸ hmult _ (hwX m)⟩, hind, hu₀, hmult,
    fun P hwP hPX hdense hoff => ⟨hone P hdense hPX hoff, fun Δ hodd =>
      exists_nhds_forall_coefficient Δ hil (hasDomainList_of_unique hu₀ hwP hoff
        (fun x hx => hmult x (disjoint_left.1 hPX hx)) fun f f' hf hf' h0 h0' hn hn' => ?_) hodd⟩⟩
  · exact isTriangleMultiplicity_unique (fun k => ⟨fun e => M.w_notMem m i (mem_iUnion.2 ⟨k, e⟩),
      fun e => M.w_notMem m j (mem_iUnion.2 ⟨k, e⟩), fun e => M.w_notMem m l (mem_iUnion.2 ⟨k, e⟩)⟩)
      hn (hmult _ (hwX m))
  · obtain ⟨m₀, -⟩ := M.component i F.wPoint fun e => hwT.1.2 (Or.inl e)
    exact huniq rfl hf hf' (hw m₀ ▸ h0 _ (mem_range_self m₀))
      (hw m₀ ▸ h0' _ (mem_range_self m₀)) hn hn'

end WindingFrame.IsLongitudeBand

end FloerAnalysis.Surgery

end
