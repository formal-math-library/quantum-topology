/-
The regions on the two sides of an upper circle of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# Both sides of an upper circle

A region of a pointed diagram that comes near to a point of an upper circle off the lower circles
lies on one of the two sides of the circle there.  The points just left of an upper circle all lie
in one component of the surface without the upper circles, and so do those just right of it.  So
two regions that come near to an upper circle and are separated by the upper circles lie on
different sides of it.

## Main results

* `ComparisonTheorems.HatHomology.exists_side_of_mem_closure`: a region lies on one of the sides.
* `ComparisonTheorems.HatHomology.exists_side_of_ne`: two separated regions lie on different sides.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ComplexConjugate

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis

section Curve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Near every angle a function that is locally constant off a simple regular closed curve has one
value just left of the curve and one just right of it. -/
theorem exists_eventually_sides {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {f : S → ℤ}
    (hf : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ n : ℤ, ∀ᶠ a in 𝓝 θ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (sidePoint c a (σ * ε)) = n := by
  obtain ⟨L, R, h⟩ := exists_sides hinj hc hv (mem_chart_source ℂ (c (Circle.exp θ))) hf
  have h' : ∀ᶠ a in 𝓝 θ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      f (sidePoint c a ε) = L ∧ f (sidePoint c a (-ε)) = R := by
    filter_upwards [h] with a ha
    have h0 : sidePoint c a 0 = c (Circle.exp a) := by
      simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
      exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    refine (ha.2 (sidePoint c a) h0 (by rw [ContinuousAt, h0]; exact tendsto_sidePoint c a) _
      (hasDerivAt_chartAt_sidePoint ha.1) ?_).mono fun ε hε => hε.2.2
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hv _) ha.1)
  rcases hσ with rfl | rfl
  · exact ⟨L, h'.mono fun a ha => ha.mono fun ε hε => by rw [one_mul]; exact hε.1⟩
  · exact ⟨R, h'.mono fun a ha => ha.mono fun ε hε => by rw [neg_one_mul]; exact hε.2⟩

/-- A function that is locally constant off a simple regular closed curve has one value just left of
the curve all along it, and one just right of it. -/
theorem exists_forall_side {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {f : S → ℤ}
    (hf : ∀ s, ∀ᶠ y in 𝓝 (c s), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ n : ℤ, ∀ θ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (sidePoint c θ (σ * ε)) = n := by
  choose n hn using fun θ : ℝ => exists_eventually_sides hinj hc hv (hf (Circle.exp θ)) hσ
  have hloc : IsLocallyConstant n := (IsLocallyConstant.iff_eventually_eq n).2 fun θ => by
    filter_upwards [hn θ] with a ha
    obtain ⟨ε, h1, h2⟩ := ((hn a).self_of_nhds.and ha).exists
    exact h1.symm.trans h2
  exact ⟨n 0, fun θ => hloc.apply_eq_of_preconnectedSpace 0 θ ▸ (hn θ).self_of_nhds⟩

end Curve

variable (D : PointedDiagram)

/-- The indicator of a component of an open set is locally constant on it. -/
theorem eventually_indicator_eq {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    {U : Set S} (hU : IsOpen U) (q : S) {x : S} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (connectedComponentIn U q).indicator (1 : S → ℤ) y =
      (connectedComponentIn U q).indicator (1 : S → ℤ) x := by
  filter_upwards [hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
  by_cases h : x ∈ connectedComponentIn U q
  · rw [indicator_of_mem h, indicator_of_mem (connectedComponentIn_eq h ▸ hy)]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ?_]
    rw [connectedComponentIn_eq h', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx

/-- **A region near a point of an upper circle** off the lower circles lies on one of the sides of
the circle there. -/
theorem exists_side_of_mem_closure {j : Fin D.d} {θ : ℝ} {q : D.Surface}
    (hoff : ∀ i, D.upper j (Circle.exp θ) ∉ range (D.lower i))
    (hcl : D.upper j (Circle.exp θ) ∈
      closure (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint (D.upper j) θ (σ * ε) ∈
      connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hu := D.isCurveFamily_upper
  have hl := D.isCurveFamily_lower
  have hF : offCurves (range ∘ D.upper) (range ∘ D.lower) =
      (circleSet D.lower ∪ circleSet D.upper)ᶜ := by
    rw [offCurves_swap]
    rfl
  have hFo : IsOpen (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
    ((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).isOpen_compl
  set T := connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q
  set f : D.Surface → ℤ := T.indicator 1 with hfdef
  have hf : ∀ p ∈ offCurves (range ∘ D.upper) (range ∘ D.lower), ∀ᶠ z in 𝓝 p, f z = f p :=
    fun p hp => eventually_indicator_eq hFo q (hF ▸ hp)
  have hval : ∀ x, f x = 1 ↔ x ∈ T := fun x => by
    by_cases h : x ∈ T <;> simp [hfdef, h]
  have hval' : ∀ x, f x ≠ 1 → f x = 0 := fun x h =>
    indicator_of_notMem (fun h' => h ((hval x).2 h')) _
  by_contra! hno
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (sidePoint (D.upper j) θ (σ * ε)) = 0 := fun σ hσ => by
    have hne : ∀ᶠ y in 𝓝 (D.upper j (Circle.exp θ)), y ∉ range (D.upper j) →
        ∀ᶠ z in 𝓝 y, f z = f y := by
      have hO : IsClosed ((⋃ i, range (D.lower i)) ∪ ⋃ k : {k // k ≠ j}, range (D.upper k)) :=
        (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
          (isClosed_iUnion_of_finite fun k => (D.isClosed_circles _).2)
      filter_upwards [hO.isOpen_compl.mem_nhds fun h => h.elim
        (fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact hoff i hi)
        (fun h => by
          obtain ⟨⟨k, hk⟩, hkx⟩ := mem_iUnion.1 h
          exact Set.disjoint_left.1 (D.upper_disjoint hk) hkx ⟨_, rfl⟩)] with y hy hyj
      refine hf y fun h => h.elim (fun h => ?_) fun h => hy (Or.inl h)
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k j with rfl | hkj
      · exact hyj hk
      · exact hy (Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩))
    obtain ⟨n, hn⟩ := exists_eventually_sides (hu.injective j) (hu.contMDiff j)
      (hu.velocity_ne_zero j) hne hσ
    have hn' := hn.self_of_nhds
    rcases eq_or_ne n 1 with rfl | h1
    · exact absurd (hn'.mono fun ε hε => (hval _).1 hε) (not_eventually.2 (hno σ hσ))
    · exact hn'.mono fun ε hε => hval' _ (hε ▸ h1)
  have h1 := hside 1 (Or.inl rfl)
  have h2 := hside (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h1 h2
  have hjump : HasJump f (D.upper j) θ 0 := by
    filter_upwards [h1, h2] with ε e1 e2
    rw [e1, e2, sub_self]
  obtain ⟨c, hc, -⟩ := exists_hasValueNear_of_mem_lower hu hl hf j θ hoff hjump
  obtain ⟨y, hyT, hy⟩ := mem_closure_iff_frequently.1 hcl |>.and_eventually hc |>.exists
  have hc1 : c = 1 := (hy (hF ▸ connectedComponentIn_subset _ _ hyT)).symm.trans ((hval y).2 hyT)
  obtain ⟨ε, e1, e2, e3⟩ := (h1.and ((Stab.eventually_sidePoint_mem_offCurves hu hl hoff).and
    (((tendsto_sidePoint (D.upper j) θ).mono_left nhdsWithin_le_nhds).eventually hc))).exists
  rw [e3 e2.1, hc1] at e1
  exact one_ne_zero e1

/-- **Two regions near an upper circle that the upper circles separate** lie on different sides of
it. -/
theorem exists_side_of_ne {j : Fin D.d} {θ θ' : ℝ} {q q' : D.Surface}
    (hoff : ∀ i, D.upper j (Circle.exp θ) ∉ range (D.lower i))
    (hoff' : ∀ i, D.upper j (Circle.exp θ') ∉ range (D.lower i))
    (hcl : D.upper j (Circle.exp θ) ∈
      closure (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q))
    (hcl' : D.upper j (Circle.exp θ') ∈
      closure (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q'))
    (hne : q' ∉ connectedComponentIn (circleSet D.upper)ᶜ q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint (D.upper j) θ (σ * ε) ∈
        connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q) ∨
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint (D.upper j) θ' (σ * ε) ∈
        connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ q' := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨τ, hτ, h⟩ := exists_side_of_mem_closure D hoff hcl
  obtain ⟨τ', hτ', h'⟩ := exists_side_of_mem_closure D hoff' hcl'
  by_cases hστ : σ = τ
  · exact Or.inl (hστ ▸ h)
  by_cases hστ' : σ = τ'
  · exact Or.inr (hστ' ▸ h')
  -- otherwise both regions lie on the other side
  obtain rfl : τ = τ' := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;>
      simp_all
  exfalso
  have hU : IsOpen (circleSet D.upper)ᶜ :=
    (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2).isOpen_compl
  have hsub : (circleSet D.lower ∪ circleSet D.upper)ᶜ ⊆ (circleSet D.upper)ᶜ :=
    compl_subset_compl.2 subset_union_right
  set T := connectedComponentIn (circleSet D.upper)ᶜ q
  have hu := D.isCurveFamily_upper
  obtain ⟨n, hn⟩ := exists_forall_side (hu.injective j) (hu.contMDiff j) (hu.velocity_ne_zero j)
    (f := T.indicator 1) (fun s => by
      have hO : IsClosed (⋃ k : {k // k ≠ j}, range (D.upper k)) :=
        isClosed_iUnion_of_finite fun k => (D.isClosed_circles _).2
      filter_upwards [hO.isOpen_compl.mem_nhds fun h => by
        obtain ⟨⟨k, hk⟩, hkx⟩ := mem_iUnion.1 h
        exact Set.disjoint_left.1 (D.upper_disjoint hk) hkx ⟨_, rfl⟩] with y hy hyj
      refine eventually_indicator_eq hU q fun h => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k j with rfl | hkj
      · exact hyj hk
      · exact hy (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩)) hτ
  obtain ⟨ε, e1, e2⟩ := (h.and (hn θ)).exists
  obtain ⟨ε', e1', e2'⟩ := (h'.and (hn θ')).exists
  have h1 := connectedComponentIn_mono q hsub e1
  rw [indicator_of_mem h1] at e2
  have h2 : sidePoint (D.upper j) θ' (τ * ε') ∈ T := by
    by_contra h
    rw [indicator_of_notMem h, ← e2] at e2'
    exact zero_ne_one e2'
  refine hne ?_
  have h3 := connectedComponentIn_mono q' hsub e1'
  rw [show T = connectedComponentIn (circleSet D.upper)ᶜ q from rfl, connectedComponentIn_eq h2,
    ← connectedComponentIn_eq h3]
  exact mem_connectedComponentIn (hsub (connectedComponentIn_nonempty_iff.1 ⟨_, e1'⟩))

end ComparisonTheorems.HatHomology
