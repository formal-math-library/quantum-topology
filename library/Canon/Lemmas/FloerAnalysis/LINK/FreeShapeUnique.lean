/-
A disc of the shape of a disc of the diagram is determined by it.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeConfined
import Canon.Lemmas.FloerAnalysis.LINK.FreeLift

/-!
# One disc of the shape

Two discs of the shape of the same disc and quotient have the same inner coordinates and the same
products off the poles, so the same values there, and by continuity everywhere.

## Main results

* `FloerAnalysis.Link.IsFreeShape.eq_of_projection`: two discs of one shape are equal.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

omit [RiemannSurface X] in
/-- Tuples of the second region with one projection and one inner coordinate are equal. -/
theorem eq_of_inner_projection (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y y' : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ innerRegion c ρ) (hy' : y' ∈ innerRegion c ρ)
    (hπ : freeProjection c β ρ y = freeProjection c β ρ y')
    (hv : innerValue c ρ y = innerValue c ρ y') : y = y' := by
  rw [freeProjection_of_inner hρ' h1 h0 hy, freeProjection_of_inner hρ' h1 h0 hy'] at hπ
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  rw [← Θ.right_inv hy.1, ← Θ.right_inv hy'.1]
  exact congrArg Θ (Prod.ext hπ ((c.coord 0).injOn (mem_prod.1 hy.2).2.1 (mem_prod.1 hy'.2).2.1 hv))

end Coordinates

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t C : ℝ} {a : Bool} {F : Finset ℂ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x : Fin (2 * F.card) → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}

variable (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (htC : 12 * C * t ≤ 1)
  (hB : IsDiscBound S O a τ η F x v C) (hF : ↑F ⊆ quadrant)
  (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
  (hu : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u)
  (hu' : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u')

include hM htC hB hF hN hu hu'

/-- Off the poles the values are equal. -/
theorem IsFreeShape.eq_of_projection_at {q : ℝ × ℝ} (hq : q ∈ strip) (hqF : quadrantTime q ∉ F) :
    stripForm u q = stripForm u' q := by
  classical
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, -, -, -, f5, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  set c := S.coord
  set ρ := t ^ 10
  have hsmall : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))},
      IsFreeShape c β ρ (t ^ 40) a τ x v u → stripForm u q ∈ pairRegion c β ρ →
      16 * (1 / t ^ 11 * ρ + 1) * ‖(discValues c 1 (stripForm u q)).prod‖ < ρ ^ 2 := by
    intro u hu hy
    exact lift_small hM.pos hM.lt_half htC
      (hu.norm_prod_le hM hB hF hN hq hy)
  have hπ : freeProjection c β ρ (stripForm u q) = freeProjection c β ρ (stripForm u' q) :=
    (hu.projection q hq).trans (hu'.projection q hq).symm
  have hN0 : freePoly (innerWeight a τ) x (quadrantTime q) ≠ 0 :=
    fun h0 => hqF ((hN _ (quadrantTime_mem hq).1).1 h0)
  by_cases hp : stripForm u q ∈ pairRegion c β ρ ∨ stripForm u' q ∈ pairRegion c β ρ
  · -- both have two points in the disc
    wlog hy : stripForm u q ∈ pairRegion c β ρ generalizing u u'
    · exact (this hu' hu hπ.symm hp.symm (hp.resolve_left hy)).symm
    obtain ⟨p₁, p₂, r, -, -, -, hr, hZ, hw, hπy, hv⟩ :=
      exists_cons_of_mem_pairRegion f5 hM.beta_mem hM.beta_zero hy
    have hy' : stripForm u' q ∈ pairRegion c β ρ := (hu'.mem q hq).elim id fun hin =>
      mem_pairRegion_of_inner hρ' hM.beta_one hM.beta_zero hin (hπ ▸ hπy) hw hr
    refine eq_of_pair_lift hρ f5 hM.contDiff_beta hM.beta_one hM.beta_zero hM.beta_mem hM.deriv_beta
      hy hy' hπ ?_ (hsmall hu hy)
    obtain ⟨-, w, hwm, hw1, hws⟩ := pairRegion_sum f5 hM.beta_mem hM.beta_zero hy'
    rw [← hπ, hπy] at hwm
    have hww := (Multiset.mem_cons.1 hwm).resolve_right fun h =>
      hr w h (subset_closure (coordDisc_mono c one_le_two hw1))
    rw [hu.prod_eq hq hy hN0, hu'.prod_eq hq hy' hN0, ← hws, hww, (c.coord 0).right_inv hZ, hv]
  · -- both have one point near the centre
    push Not at hp
    have hin := (hu.mem q hq).resolve_left hp.1
    have hin' := (hu'.mem q hq).resolve_left hp.2
    refine eq_of_inner_projection hρ' hM.beta_one hM.beta_zero hin hin' hπ ?_
    have hval : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))},
        IsFreeShape c β ρ (t ^ 40) a τ x v u → stripForm u q ∈ innerRegion c ρ →
        innerValue c ρ (stripForm u q) =
          (t ^ 40 : ℝ) * innerQuotient a τ x (quadrantTime q) := fun hu hy =>
      hu.inner q hq hy _ (Stab.snd_splitChart_symm_spec _ _ _ hy.1).1 hy.2.2
    rw [hval hu hin, hval hu' hin']

/-- **One disc of a shape.**  Two discs of the shape of one disc and quotient are equal. -/
theorem IsFreeShape.eq_of_projection : u = u' := by
  have key : ∀ q ∈ strip, stripForm u q = stripForm u' q := by
    intro q hq
    by_cases hqF : quadrantTime q ∈ F
    swap
    · exact hu.eq_of_projection_at hM htC hB hF hN hu' hq hqF
    -- nearby times of the same line are off `F`
    set g : ℝ → ℝ × ℝ := fun e => (q.1, q.2 + e)
    have hg : ∀ e, g e ∈ strip := fun e => ⟨hq.1, mem_univ _⟩
    have hgc : Tendsto g (𝓝[≠] 0) (𝓝[strip] q) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous g).tendsto' 0 q (by simp [g])).mono_left
        nhdsWithin_le_nhds, Eventually.of_forall hg⟩
    have hoff : ∀ᶠ e in 𝓝[≠] (0 : ℝ), quadrantTime (g e) ∉ F := by
      have hinj : Function.Injective fun e => quadrantTime (g e) := fun e e' h => by
        have h' := congrArg norm h
        simp only [norm_quadrantTime, g, Real.exp_eq_exp] at h'
        linarith [mul_left_cancel₀ (by positivity : (π / 2 : ℝ) ≠ 0) h']
      have hfin : ((fun e => quadrantTime (g e)) ⁻¹' ↑F \ {0}).Finite :=
        (F.finite_toSet.preimage hinj.injOn).subset sdiff_subset
      filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (by simp)),
        self_mem_nhdsWithin] with e he he0
      exact fun hmem => he ⟨hmem, he0⟩
    refine tendsto_nhds_unique
      (((StripDisc.continuousOn_stripForm u) q hq).tendsto.comp hgc)
      ((((StripDisc.continuousOn_stripForm u') q hq).tendsto.comp hgc).congr'
        (hoff.mono fun e he => (hu.eq_of_projection_at hM htC hB hF hN hu' (hg e) he).symm))
  refine ContinuousMap.ext (congrFun (StripPath.denseRange_stripPoint.equalizer u.continuous
    u'.continuous (funext fun q => ?_)))
  simp only [Function.comp_apply]
  refine (StripPath.stripArc_eq_stripForm u q.1 q.2).trans ?_
  exact (key _ ⟨q.2.2, mem_univ _⟩).trans (StripPath.stripArc_eq_stripForm u' q.1 q.2).symm

end FloerAnalysis.Link

end
