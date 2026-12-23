/-
The index of a loop at a generator with periodic classes of all jumps, for any number of pairs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.PeriodicIndex
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree

/-!
# Loops at a generator with all periodic classes, for any number of basepoints

If periodic classes of index zero at a generator, zero at the basepoints, take all jumps across
the lower circles, then the domain of a loop at it is one of theirs and a function constant on the
pieces off the upper circles.  The index of the latter is twice the sum of its values at the
basepoints, so a loop has twice the sum of its multiplicities as index, and classes from a
generator of top degree give a Maslov grading in which it is on top.

## Main results

* `FloerAnalysis.Link.maslovIndex_loop_of_jumps`: the index of a loop.
* `FloerAnalysis.Link.exists_grading_of_isTopOfDegree`: the grading of top degree.
-/

noncomputable section

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

namespace FloerAnalysis.Link

variable {D : PointedDiagram}

/-- **The index of a loop**: twice the sum of its multiplicities at the basepoints, when classes
of index zero, zero at the basepoints, take all jumps across the lower circles. -/
theorem maslovIndex_loop_of_jumps {θ : D.Generator}
    (hjumps : ∀ n : Fin D.d → ℤ, ∃ (π : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 θ.1) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) π g ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) π 0 ∧ (∀ i, g (D.w i) = 0) ∧
      ∀ k t, (∀ j, D.lower k (Circle.exp t) ∉ range (D.upper j)) →
        HasJump g (D.lower k) t (n k))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 θ.1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    μ = 2 * ∑ m, f (D.w m) := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ := exists_boundary_jumps ha hb hf
  have he : ∀ k, Circle.exp (t k) = Circle.exp (s k) :=
    congrFun ((isClosedEmbedding_mk_curves ha).injective (ht.trans hs.symm))
  choose N hN using fun k => Circle.exp_eq_exp.1 (he k)
  obtain ⟨π, g, hg, hπ, hgw, hgjump⟩ := hjumps N
  set U : Set D.Surface := (circleSet D.upper)ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite hb.isClosed_range).isOpen_compl
  have hsub : offCurves (range ∘ D.lower) (range ∘ D.upper) ⊆ U := fun x hx h => hx (Or.inr h)
  have hloc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ᶠ z in 𝓝 p, (f - g) z = (f - g) p := fun p hp => by
    filter_upwards [hf.eventually_eq ha hb hp, hg.eventually_eq ha hb hp] with z h₁ h₂
    rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂]
  have hzero : ∀ k φ, (∀ j, D.lower k (Circle.exp φ) ∉ range (D.upper j)) →
      HasJump (f - g) (D.lower k) φ 0 := fun k φ hoff => by
    have h := (hjump k φ hoff).sub (hgjump k φ hoff)
    rw [hN k, DomainDetermines.crossCount_add_int_mul, sub_self] at h
    exact h
  have hnear : ∀ x ∈ U, ∃ c, HasValueNear D.lower D.upper (f - g) x c := by
    intro x hx
    by_cases hxo : x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)
    · exact ⟨(f - g) x, (hloc x hxo).mono fun z hz _ => hz, subset_closure hxo⟩
    rcases not_not.1 hxo with h | h
    swap
    · exact absurd h hx
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    have hoff : ∀ j, D.lower i (Circle.exp a) ∉ range (D.upper j) := fun j hj =>
      hx (mem_iUnion.2 ⟨j, hj⟩)
    exact exists_hasValueNear_of_mem_lower ha hb hloc i a hoff (hzero i a hoff)
  choose! c hc using hnear
  have hcont : ContinuousOn c U := fun x hx =>
    (continuousAt_const (y := c x)).congr (by
      filter_upwards [(hc x hx).1.eventually_nhds, hUo.mem_nhds hx] with y hy hyU
      obtain ⟨z, hz, hzo⟩ := mem_closure_iff_nhds.1 (hc y hyU).2 _ (inter_mem hy (hc y hyU).1)
      exact (hz.1 hzo).symm.trans (hz.2 hzo)) |>.continuousWithinAt
  have hval : ∀ z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), c z = (f - g) z := fun z hz =>
    ((hc z (hsub hz)).1.self_of_nhds hz).symm
  have hreg : ∀ u ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ v ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ u,
        (f - g) v = (f - g) u := fun u hu v hv => by
    rw [Pi.sub_apply, Pi.sub_apply, hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles
      i).1) (fun i => (D.isClosed_circles i).2) hu hv, hg.eq_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hu hv]
  have h := index_of_potentials hreg (r := 1) (a := fun _ => 0) (c := fun q => -(c q : ℝ))
    one_ne_zero (fun T _ _ p _ q _ => rfl)
    (fun T hT hTU p hp q hq => by rw [hT.constant (hcont.mono hTU) hp hq])
    (fun q hq => by rw [one_mul, zero_sub, neg_neg, hval q hq]) θ θ
  rw [← maslovIndex_sub_eq_measures hg hf hπ hμ, Int.cast_zero, sub_zero] at h
  simp only [Pi.sub_apply, hgw, sub_zero] at h
  exact_mod_cast h

/-- **The grading of top degree**, for any number of basepoints: with periodic classes of all jumps
at `θ` of top degree its pair has a Maslov grading in which `θ` is of greatest degree. -/
theorem exists_grading_of_isTopOfDegree {Q : MultiDiagram 4} {θ : Q.Generator 1 2}
    (hθ : HS.HasPrescribedJumps Q θ) (htop : MinusMoves.IsTopOfDegree Q θ) :
    ∃ M : Q.Generator 1 2 → ℤ,
      (∀ (x y : Q.Generator 1 2) (φ : WhitneyClass (torus (range ∘ Q.curve 1))
          (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ) (nw : Fin Q.k → ℤ),
        IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ Q.curve 1) (range ∘ Q.curve 2) (Q.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) ∧ ∀ y, M y ≤ M θ := by
  set D := Q.pair 1 2 (by decide) with hD
  choose ψ ν hν hfree hnonneg using htop
  have hw : ∀ i, Q.w i ∈ offCurves (range ∘ Q.curve 1) (range ∘ Q.curve 2) := D.w_notMem
  refine ⟨fun y => -ν y, fun x y φ μ nw hμ hn => ?_, fun y => ?_⟩
  · obtain ⟨χ, -, -, hdom, hχ⟩ :=
      exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses θ.2 y.2 (ψ y)
    obtain ⟨fx, hfx⟩ := exists_isDomain (ψ x)
    obtain ⟨fy, hfy⟩ := exists_isDomain (ψ y)
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h := maslovIndex_loop_of_jumps (D := D) hθ.1
      ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses θ.2 y.2 θ.2
        ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          θ.2 x.2 y.2 (hν x) hμ _).2 rfl) (hχ _ (hν y)) _).2 rfl)
      (isDomain_juxtapose θ.2 y.2 θ.2 (isDomain_juxtapose θ.2 x.2 y.2 hfx hf) (hdom fy hfy))
    have e : ∀ i, (fx + f + -fy) (Q.w i) = nw i := fun i => by
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [← (hfx _ (hw i) 0).1 ((hfree x i 0).2 rfl), ← (hfy _ (hw i) 0).1 ((hfree y i 0).2 rfl),
        ← (hf _ (hw i) _).1 (hn i)]
      ring
    change (-ν x) - (-ν y) = maslovDifference μ nw
    have e' : ∑ m, (fx + f + -fy) (D.w m) = ∑ i, nw i := Finset.sum_congr rfl fun i _ => e i
    rw [e'] at h
    simp only [maslovDifference]
    linarith
  · obtain ⟨fθ, hfθ⟩ := exists_isDomain (ψ θ)
    have h := maslovIndex_loop_of_jumps (D := D) hθ.1 (hν θ) hfθ
    have e : ∑ m, fθ (D.w m) = 0 :=
      Finset.sum_eq_zero fun i _ => ((hfθ _ (hw i) 0).1 ((hfree θ i 0).2 rfl)).symm
    rw [e] at h
    have := hnonneg y
    show -ν y ≤ -ν θ
    omega

end FloerAnalysis.Link

end
