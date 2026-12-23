/-
Matched complexes seen from outside a thin band of a move of the upper circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles

/-!
# Matchings and admissibility

A move puts curves `c` into a thin neighbourhood of the circles `b`.  The entries of a matched
complex, discs of `(a, c)` and triangles of `(a, b, c)`, are read at far points: their values add,
at each crossing their alternating sum compares the ends in the window, and inside a region they
differ only by a potential of the two ends, as happens when a band crosses the region.  Along a
cycle the potentials cancel, so the sum of the values is a periodic domain of the admissible
diagram `(a, b)` and vanishes, against the injectivity of the positions.

## Main results

* `FarFloer.Signs.eqOn_zero_of_potential`: values from an end to itself vanish.
* `FarFloer.Signs.not_transGen_self_of_potential`: no cycle.
* `FarFloer.Signs.not_transGen_self_of_windows`: no cycle, read in windows.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] {G : Type*} {d : ℕ} {a b : Fin d → Circle → S}
  {Q w : Set S} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- Non-negative values at far points, zero at the basepoints, equal in each region and with zero
alternating sums, extend to a periodic domain, so they vanish. -/
theorem eqOn_zero_of_potential [LocallyConnectedSpace S]
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet b))
    (hadm : IsAdmissibleDiagram univ a b w) (hwQ : w ⊆ Q)
    (hQT : Q ⊆ univ \ (circleSet a ∪ circleSet b))
    (hQ : ∀ x ∈ univ \ (circleSet a ∪ circleSet b),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∩ Q).Nonempty)
    (hch : ∀ p ∈ circleSet a ∩ circleSet b,
      IsCrossingChart univ (circleSet a) (circleSet b) p (ch p))
    (hq : ∀ p ∈ circleSet a ∩ circleSet b, ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q)
    {f : S → ℤ} (hfw : ∀ v ∈ w, f v = 0) (hfQ : ∀ v ∈ Q, 0 ≤ f v)
    (hreg : ∀ u ∈ Q, ∀ v ∈ Q,
      v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u → f v = f u)
    (hcorner : ∀ p ∈ circleSet a ∩ circleSet b,
      ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) = 0) :
    EqOn f 0 Q := by
  classical
  set T := univ \ (circleSet a ∪ circleSet b) with hT
  let g : Set S → ℤ := fun R => if h : (R ∩ Q).Nonempty then f h.some else 0
  let φ : S → ℤ := fun u => g (connectedComponentIn T u)
  have hval : ∀ u ∈ T, ∃ v ∈ Q, v ∈ connectedComponentIn T u ∧ φ u = f v := fun u hu =>
    ⟨_, (hQ u hu).some_mem.2, (hQ u hu).some_mem.1, dif_pos (hQ u hu)⟩
  have hφQ : ∀ v ∈ Q, φ v = f v := fun v hv => by
    obtain ⟨v', hv', hmem, he⟩ := hval v (hQT hv)
    exact he.trans (hreg v hv v' hv' hmem)
  have hconst : ∀ u ∈ T, ∀ v ∈ connectedComponentIn T u, φ v = φ u := fun u _ v hv =>
    congrArg g (connectedComponentIn_eq hv).symm
  have hper : IsDomainBetween (circleSet a) (circleSet b) w ch (fun (_ : Unit) _ => 0) () () φ := by
    refine ⟨hconst, fun v hv => (hφQ v (hwQ hv)).trans (hfw v hv), fun p hp r hr => ?_⟩
    rw [sub_self, ← hcorner p hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub := (hch p hp).cornerSet_subset j
    have hmem : r j ∈ connectedComponentIn T (q p j) :=
      ((hch p hp).isPreconnected_cornerSet j).subset_connectedComponentIn (hq p hp j).1 hsub (hr j)
    rw [hconst _ (hsub (hq p hp j).1) _ hmem, hφQ _ (hq p hp j).2]
  intro v hv
  rw [Pi.zero_apply, ← hφQ v hv]
  refine hadm φ (hper.isPeriodicDomain hclosed.1 hclosed.2 hch) (fun u hu => ?_) v (hQT hv)
  obtain ⟨v', hv', -, he⟩ := hval u hu
  exact he ▸ hfQ v' hv'

/-- Let each related pair of ends carry values at the far points that are non-negative, vanish at
the basepoints, differ in a region by the potential `ν` of the ends and have their corners at the
crossings.  If the corners tell the ends apart and the diagram is admissible, there is no cycle. -/
theorem not_transGen_self_of_potential [LocallyConnectedSpace S]
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet b))
    (hadm : IsAdmissibleDiagram univ a b w) (hwQ : w ⊆ Q)
    (hQT : Q ⊆ univ \ (circleSet a ∪ circleSet b))
    (hQ : ∀ x ∈ univ \ (circleSet a ∪ circleSet b),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∩ Q).Nonempty)
    (hch : ∀ p ∈ circleSet a ∩ circleSet b,
      IsCrossingChart univ (circleSet a) (circleSet b) p (ch p))
    (hq : ∀ p ∈ circleSet a ∩ circleSet b, ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q)
    {corner ν : G → S → ℤ}
    (hinj : ∀ x y : G, (∀ p ∈ circleSet a ∩ circleSet b, corner x p = corner y p) → x = y)
    {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ f : S → ℤ, (∀ v ∈ w, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (ν x v - ν x u) - (ν y v - ν y u)) ∧
      ∀ p ∈ circleSet a ∩ circleSet b,
        ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) = corner x p - corner y p)
    (x : G) : ¬ Relation.TransGen r x x := by
  intro hx
  have key : ∀ y, Relation.TransGen r x y → ∃ f : S → ℤ,
      (∀ v ∈ w, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (ν x v - ν x u) - (ν y v - ν y u)) ∧
      (∀ p ∈ circleSet a ∩ circleSet b,
        ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) = corner x p - corner y p) ∧
      ∃ v ∈ Q, f v ≠ 0 := by
    intro y hy
    induction hy with
    | single h =>
      obtain ⟨hne, f, hfw, hfQ, hreg, hcor⟩ := hr _ _ h
      refine ⟨f, hfw, hfQ, hreg, hcor, ?_⟩
      by_contra! hzero
      refine hne (hinj _ _ fun p hp => sub_eq_zero.1 ?_)
      rw [← hcor p hp]
      exact Finset.sum_eq_zero fun j _ => by rw [hzero _ (hq p hp j).2, mul_zero]
    | tail _ h ih =>
      obtain ⟨f, hfw, hfQ, hreg, hcor, v, hv, hfv⟩ := ih
      obtain ⟨-, g, hgw, hgQ, hgreg, hgcor⟩ := hr _ _ h
      refine ⟨f + g, fun u hu => by simp [hfw u hu, hgw u hu],
        fun u hu => add_nonneg (hfQ u hu) (hgQ u hu), fun u hu u' hu' hmem => ?_,
        fun p hp => ?_, v, hv, ?_⟩
      · have h1 := hreg u hu u' hu' hmem
        have h2 := hgreg u hu u' hu' hmem
        simp only [Pi.add_apply]
        omega
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hcor p hp, hgcor p hp]
        ring
      · have h1 := hfQ v hv
        have h2 := hgQ v hv
        simp only [Pi.add_apply]
        omega
  obtain ⟨f, hfw, hfQ, hreg, hcor, v, hv, hfv⟩ := key x hx
  refine hfv (eqOn_zero_of_potential hclosed hadm hwQ hQT hQ hch hq hfw hfQ
    (fun u hu u' hu' h => ?_) (fun p hp => by rw [hcor p hp, sub_self]) hv)
  have := hreg u hu u' hu' h
  omega

variable [ChartedSpace ℂ S] [RiemannSurface S] {c : Fin d → Circle → S} {K : Set S}
  {circ : S → Fin d} {lo hi : S → ℝ}

variable {P : Type*} {src tgt pos : P → Fin d → ℝ} {ν : P → S → ℤ}

/-- The ends of the matched pairs sit in the windows as their positions do, which tell the pairs
apart; a relation carried by non-negative values that pass the windows from the source of the
first pair to the target of the second and differ in regions by the potential has no cycle. -/
theorem not_transGen_self_of_windows (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hadm : IsAdmissibleDiagram univ a b w)
    (hsrc : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (src i (circ p)) = windowCount (lo p) (hi p) (pos i (circ p)))
    (htgt : ∀ i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (tgt i (circ p)) = windowCount (lo p) (hi p) (pos i (circ p)))
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (pos i (circ p)) = windowCount (lo p) (hi p) (pos j (circ p))) →
        i = j)
    {r : P → P → Prop}
    (hr : ∀ i j, r i j → i ≠ j ∧ ∃ f A A',
      (∀ k, Circle.exp (A k) = Circle.exp (src i k)) ∧
      (∀ k, Circle.exp (A' k) = Circle.exp (tgt j k)) ∧
      (∀ v ∈ w, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (ν i v - ν i u) - (ν j v - ν j u)) ∧
      HasEdgePassages a b q circ lo hi A A' f)
    (i : P) : ¬ Relation.TransGen r i i := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  refine not_transGen_self_of_potential
    ⟨isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed,
      isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed⟩
    hadm hwQ hfar.off hfar.meets hfar.chart hfar.quarter
    (corner := fun i p => windowCount (lo p) (hi p) (pos i (circ p))) (ν := ν) hinj
    (fun m n hmn => ?_) i
  obtain ⟨hne, f, A, A', hA, hA', hfw, hfQ, hreg, hpass⟩ := hr m n hmn
  refine ⟨hne, f, hfw, hfQ, hreg, fun p hp => ?_⟩
  rw [hpass.sum_eq hp, windowCount_eq_of_exp_eq (hA _), windowCount_eq_of_exp_eq (hA' _),
    hsrc m p hp, htgt n p hp]

end FarFloer.Signs
