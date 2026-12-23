/-
Classes at a generator of a balanced diagram whose domains are even.
-/
import Canon.Lemmas.FloerApplications.Sutured.Proofs.DomainHalving
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer

/-!
# Halving the domains of loops of classes on a balanced diagram

Half an even domain of a class from a generator to itself jumps like the domain of a class. No
component of the surface of a balanced diagram is compact, so the two are equal if the half vanishes
outside a compact set.

## Main results

* `FarFloer.eq_zero_of_forall_hasJump_zero`: functions without jumps.
* `FarFloer.exists_isDomain_half`: half an even domain is the domain of a class.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Sutured
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FarFloer

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A function without jumps that vanishes outside a compact set vanishes off the curves, on a
surface without compact components. -/
theorem eq_zero_of_forall_hasJump_zero (hnc : ∀ p : S, ¬ IsCompact (connectedComponent p))
    {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (h0a : ∀ i θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ 0)
    (h0b : ∀ j θ, (∀ i, b j (Circle.exp θ) ∉ range (a i)) → HasJump f (b j) θ 0)
    {L : Set S} (hL : IsCompact L)
    (hzero : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), p ∉ L → f p = 0)
    {p : S} (hp : p ∈ offCurves (range ∘ a) (range ∘ b)) : f p = 0 := by
  choose c hc using exists_hasValueNear ha hb hab hf h0a h0b
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hc x).1.eventually_nhds] with y hy
    obtain ⟨z, hz, hzo⟩ := mem_closure_iff_nhds.1 (hc y).2 _ (inter_mem hy (hc y).1)
    exact (hz.2 hzo).symm.trans (hz.1 hzo)
  obtain ⟨y, hy, hyL⟩ := not_subset.1 fun h : connectedComponent p ⊆ L =>
    hnc p (hL.of_isClosed_subset isClosed_connectedComponent h)
  obtain ⟨z, ⟨hz, hzL⟩, hzo⟩ := mem_closure_iff_nhds.1 (hc y).2 _
    (inter_mem (hc y).1 (hL.isClosed.isOpen_compl.mem_nhds hyL))
  rw [(hc p).1.self_of_nhds hp,
    hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hy,
    ← hz hzo, hzero z hzo hzL]

end Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- **Half an even domain of a class at a generator** is the domain of a class at it, when it
vanishes outside a compact set. -/
theorem exists_isDomain_half [Nonempty D.Surface] {x : D.SymProduct}
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x} {H : D.Surface → ℤ}
    (hdom : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun q => 2 * H q)
    {K : Set D.Surface} (hK : IsCompact K)
    (hHK : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), q ∉ K → H q = 0) :
    ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ H := by
  have := D.secondCountableTopology_surface
  have : T2Space D.Surface := D.t2Space_surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  obtain ⟨v, hv, hjump⟩ := exists_class_half_jumps (e := 0) ha hb D.transverse
    (hdom.congr fun q _ => (add_zero _).symm) hK hHK
  obtain ⟨g, hg⟩ := exists_isDomain (a := range ∘ D.lower) (b := range ∘ D.upper)
    (Quot.mk _ ⟨v, hv⟩)
  obtain ⟨hja, hjb⟩ := hjump g hg
  obtain ⟨L, hL, hLv⟩ := D.exists_compact_points v
  refine ⟨_, hg.congr fun q hq => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_forall_hasJump_zero (f := g - H) D.not_isCompact_connectedComponent ha hb
    D.transverse (fun r hr => ?_) hja hjb (hL.union hK) (fun r hr hrL => ?_) hq
  · filter_upwards [hg.eventually_eq ha hb hr, hdom.eventually_eq ha hb hr] with z h1 h2
    simp only [mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h2
    simp [h1, h2]
  · have hzero : g r = 0 := ((hg r hr 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hv
      fun z hz => hrL (Or.inl (hLv z r hz)))).symm
    simp [hzero, hHK r hr fun h => hrL (Or.inr h)]

end FarFloer

end
