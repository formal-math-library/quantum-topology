/-
A multi-periodic domain seen at the far points of a coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit

/-!
# Multi-periodic domains at far points

A function that splits along a family of circles and another set jumps across each circle by one
number, also past the crossings with the set.  So if the other families of a multi-diagram miss
the compact set of far data of an auxiliary picture, the jumps at the two ends of each window are
equal, and a multi-periodic domain agrees at the far points with a periodic domain of the
auxiliary picture.

## Main results

* `FloerAnalysis.Surgery.exists_hasJump_of_isSplit`: one jump along a circle.
* `FloerAnalysis.Surgery.exists_periodicDomain_eqOn`: the periodic domain of the picture.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- A continuous integer-valued function on an open set is locally constant there. -/
theorem eventually_eq_of_continuousOn {X : Type*} [TopologicalSpace X] {f : X → ℤ} {W : Set X}
    (hW : IsOpen W) (hf : ContinuousOn f W) {y : X} (hy : y ∈ W) : ∀ᶠ z in 𝓝 y, f z = f y :=
  (hf.continuousAt (hW.mem_nhds hy)).preimage_mem_nhds
    ((isOpen_discrete {f y}).mem_nhds rfl)

/-- **One jump along a circle.**  A function that splits along a family of circles and a closed
set with finitely many common points has one jump along each circle off the set. -/
theorem exists_hasJump_of_isSplit {a : Fin d → Circle → S} (ha : IsCurveFamily a) {B : Set S}
    (hBc : IsClosed B) (hfin : (circleSet a ∩ B).Finite) {φ : S → ℤ}
    (hφ : IsSplit (circleSet a) B φ) (k : Fin d) :
    ∃ N : ℤ, ∀ θ, a k (Circle.exp θ) ∉ B → HasJump φ (a k) θ N := by
  classical
  set O : Set S := (⋃ j ∈ {j | j ≠ k}, range (a j))ᶜ with hO
  have hOo : IsOpen O := ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (ha.continuous j)).isClosed).isOpen_compl
  have hmemO : ∀ s, a k s ∈ O := fun s hm => by
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (ha.disjoint (Ne.symm hj)) (mem_range_self s) hm
  have hnot : ∀ y ∈ O, y ∉ range (a k) → y ∉ circleSet a := fun y hy hyk hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j k with rfl | hne
    · exact hyk hj
    · exact hy (mem_biUnion hne hj)
  -- near every angle
  have hloc : ∀ θ₀ : ℝ, ∃ n : ℤ, ∀ᶠ θ in 𝓝 θ₀,
      a k (Circle.exp θ) ∉ B → HasJump φ (a k) θ n := by
    intro θ₀
    obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ (a k (Circle.exp θ₀))
    have hAc : IsClosed (circleSet a) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed
    obtain ⟨L, R, hLR⟩ := exists_sides (ha.injective k) (ha.contMDiff k) (ha.velocity_ne_zero k)
      (mem_chart_source ℂ (a k (Circle.exp θ₀))) (f := f) (by
        filter_upwards [(hU.inter hOo).mem_nhds ⟨hpU, hmemO _⟩] with y hy hyk
        exact eventually_eq_of_continuousOn (hU.sdiff hAc) hf ⟨hy.1, hnot y hy.2 hyk⟩)
    refine ⟨L - R, ?_⟩
    filter_upwards [hLR, ((ha.contMDiff k).continuous.continuousAt (x := θ₀)).preimage_mem_nhds
      ((hU.inter hOo).mem_nhds ⟨hpU, hmemO _⟩)] with θ hθ hθU hθB
    obtain ⟨hs, hσ⟩ := hθ
    set c := a k
    have h0 : sidePoint c θ 0 = c (Circle.exp θ) := by
      simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
      exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    have hcont : ContinuousAt (sidePoint c θ) 0 := by
      rw [ContinuousAt, h0]
      exact tendsto_sidePoint c θ
    have hpos : 0 < ((starRingEnd ℂ) (coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ)) *
        (Complex.I * coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ))).im := by
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (coordVelocity_ne_zero (ha.velocity_ne_zero k _) hs)
    have hW : IsOpen ((U ∩ O) \ B) := (hU.inter hOo).sdiff hBc
    have hgW : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ (U ∩ O) \ B ∧ g y = g (c (Circle.exp θ)) :=
      (hW.eventually_mem ⟨hθU, hθB⟩).and (eventually_eq_of_continuousOn (hU.sdiff hBc) hg
        ⟨hθU.1, hθB⟩)
    have htp : Tendsto (sidePoint c θ) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
      (tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds
    have htn : Tendsto (fun ε => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
      (tendsto_sidePoint c θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
    filter_upwards [hσ _ h0 hcont _ (hasDerivAt_chartAt_sidePoint hs) hpos,
      htp.eventually hgW, htn.eventually hgW] with ε hε h₁ h₂
    obtain ⟨hp, hn, hL, hR⟩ := hε
    have hsum : ∀ {y}, y ∈ (U ∩ O) \ B → y ∉ range c → φ y = f y + g y := fun hy hyc =>
      hfg _ ⟨hy.1.1, fun h => h.elim (hnot _ hy.1.2 hyc) hy.2⟩
    rw [hsum h₁.1 hp, hsum h₂.1 hn, hL, hR, h₁.2, h₂.2]
    ring
  -- the number does not depend on the angle
  choose n hn using hloc
  have hdense : Dense {θ : ℝ | a k (Circle.exp θ) ∉ B} := by
    have hc : {θ : ℝ | a k (Circle.exp θ) ∈ B}.Countable := by
      refine ((hfin.countable).biUnion (t := fun p _ => {θ : ℝ | a k (Circle.exp θ) = p})
        fun p _ => ?_).mono fun θ hθ => mem_iUnion₂.2
          ⟨_, ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, hθ⟩, rfl⟩
      rcases eq_empty_or_nonempty {θ : ℝ | a k (Circle.exp θ) = p} with he | ⟨θ₁, h₁⟩
      · exact he ▸ countable_empty
      · refine (countable_range fun m : ℤ => θ₁ + m * (2 * Real.pi)).mono fun θ hθ => ?_
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective k
          ((show a k (Circle.exp θ) = p from hθ).trans (show a k (Circle.exp θ₁) = p from h₁).symm))
        exact ⟨m, hm.symm⟩
    have := hc.dense_compl ℝ
    rwa [compl_ofPred] at this
  have hconst : IsLocallyConstant n := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun θ₀ => ?_
    filter_upwards [eventually_eventually_nhds.2 (hn θ₀)] with θ₁ h₁
    obtain ⟨θ, ⟨ha', hb'⟩, hθ⟩ := mem_closure_iff_nhds.1 (hdense θ₁) _ (h₁.and (hn θ₁))
    exact (hb' hθ).unique (ha' hθ)
  exact ⟨n 0, fun θ hθ => hconst.apply_eq_of_preconnectedSpace θ 0 ▸ (hn θ).self_of_nhds hθ⟩

variable {n : ℕ} {M : MultiDiagram n} {e : ℕ} {c : Fin e → Circle → M.Surface}
  {Q K : Set M.Surface} {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {φ : M.Surface → ℤ}

/-- **The periodic domain of the picture.**  When the other families miss the compact set of far
data of a picture with a far basepoint, a multi-periodic domain agrees at the far points with a
periodic domain of the picture. -/
theorem exists_periodicDomain_eqOn (a₀ : Fin n)
    (hfar : HS.IsFarData (M.curve a₀) c Q K circ lo hi ch q)
    (hmiss : ∀ i, i ≠ a₀ → Disjoint (circleSet (M.curve i)) K) {b : Set M.Surface}
    (hb : b ⊆ Q) (hbw : b ⊆ range M.w) (hφ : M.IsMultiPeriodicDomain φ) :
    ∃ φ', IsPeriodicDomain univ (circleSet (M.curve a₀)) (circleSet c) b φ' ∧ EqOn φ' φ Q := by
  have : LocallyConnectedSpace M.Surface := ChartedSpace.locallyConnectedSpace ℂ M.Surface
  set A := circleSet (M.curve a₀) with hA
  set B : Set M.Surface := ⋃ j ∈ {j : Fin n | j ≠ a₀}, ⋃ k, range (M.curve j k) with hB
  have hBc : IsClosed B :=
    (Set.toFinite _).isClosed_biUnion fun l _ => isClosed_familySet M.isCurveFamily_curve l
  have hBK : Disjoint B K := by
    simp only [hB, Set.disjoint_iUnion_left]
    exact fun i hi k => (hmiss i hi).mono_left (subset_iUnion (fun k => range (M.curve i k)) k)
  have hfin : (A ∩ B).Finite := by
    rw [hB, inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun l hl => M.finite_inter (Ne.symm hl)
  have hconst : ∀ u ∈ (univ \ (A ∪ circleSet c)) \ B,
      ∀ v ∈ connectedComponentIn ((univ \ (A ∪ circleSet c)) \ B) u, φ v = φ u := by
    have hsub : (univ \ (A ∪ circleSet c)) \ B ⊆ univ \ (A ∪ B) := fun w hw =>
      ⟨trivial, fun h => h.elim (fun h => hw.1.2 (Or.inl h)) hw.2⟩
    exact fun u hu v hv => (hφ a₀).1 u (hsub hu) v (connectedComponentIn_mono u hsub hv)
  obtain ⟨g, hg, hgc, -⟩ := HS.exists_extension φ hfar.meets hfar.off (hfar.join B hBK) hconst
  refine ⟨g, ⟨hgc, fun y hy => ?_, fun p hp cp hcp qq hqq => ?_⟩, hg⟩
  · rw [hg (hb hy)]
    exact (hφ a₀).2.1 y (hbw hy)
  -- the two ends of the window
  obtain ⟨N, hN⟩ := exists_hasJump_of_isSplit (M.isCurveFamily_curve a₀) hBc hfin (hφ.isSplit a₀)
    (circ p)
  obtain ⟨hlo, hhi⟩ := hfar.ends p hp
  obtain ⟨h1, h2⟩ := hfar.passage B hBc hBK φ hconst p hp N N
    (hN _ (disjoint_right.1 hBK hhi)) (hN _ (disjoint_right.1 hBK hlo))
  have hgA : ∀ x ∉ A ∪ circleSet c, ∀ y ∈ connectedComponentIn (A ∪ circleSet c)ᶜ x, g y = g x :=
    fun x hx y hy => hgc x ⟨trivial, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  have hquad : ∀ {d : OpenPartialHomeomorph (univ : Set M.Surface) ℂ},
      IsCrossingChart univ A (circleSet c) p d → ∀ j, ∀ y ∈ cornerSet d j,
        g y = g (quadrantPoint d j) := by
    rintro d hd j _ ⟨w, hw, rfl⟩
    exact CornerChart.apply_eq_quadrantPoint hgA hd hw
  have hval : ∀ j, g (quadrantPoint (ch p) j) = φ (q p j) := fun j => by
    rw [← hquad (hfar.chart p hp) j _ (hfar.quarter p hp j).1, hg (hfar.quarter p hp j).2]
  have hsum : CornerChart.alternatingSum g cp = 0 := by
    have h0 : CornerChart.alternatingSum g (ch p) = 0 := by
      simp only [CornerChart.alternatingSum, hval]
      linarith
    rcases CornerChart.alternatingSum_eq_or_neg hgA hcp (hfar.chart p hp) with h | h <;>
      rw [h, h0]
    rw [neg_zero]
  simp only [CornerChart.alternatingSum] at hsum
  have e : ∀ j, g (qq j) = g (quadrantPoint cp j) := fun j => hquad hcp j _ (hqq j)
  simp only [e]
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  linarith

end FloerAnalysis.Surgery

end
