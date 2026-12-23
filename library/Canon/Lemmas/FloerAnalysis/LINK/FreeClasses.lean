/-
The classes of the diagram with a small free pair and their indices.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.INV.SphereClasses
import Canon.Lemmas.FloerAnalysis.LINK.FreeDomain
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel

/-!
# Classes next to a small free pair

A class of the diagram with the pair from `(x, a)` to `(y, b)` is given by one of the old diagram
from `x` to `y` and its values in the lens and in one bigon: the two bigons sum to the value
outside and that in the lens and `a - b`, `true` counting one.  Its index is that of the old class
and twice the value in the lens and `a - b`.  With one circle in each family on a torus the domain
of the old class may differ from the old part by a constant.

## Main results

* `FloerAnalysis.Link.exists_class_of_free`: the old class of a class.
* `FloerAnalysis.Link.exists_free_class`: a class for given values.
-/

open Set Metric Filter Function Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

/-- A function with the corners of two generators is, up to a constant, the domain of a class
between them; with two circles in each family, or on a sphere, the constant is zero. -/
theorem exists_class_of_hasCorners {D : PointedDiagram} (x y : D.Generator) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x.1 y.1) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (e : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => g p - e) ∧
        (2 ≤ D.d ∨ D.genus = 0 → e = 0) := by
  have hreg := BP.eq_on_regions hg
  by_cases hd : 2 ≤ D.d
  · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners hd x y
      (fun z hz => hreg z hz) hK
    exact ⟨φ, 0, hφ.congr fun p _ => (sub_zero _).symm, fun _ => rfl⟩
  have hd1 : D.d = 1 := by have := D.d_pos; omega
  by_cases hgen : D.genus = 0
  · have hk : D.k = 2 := by have := D.d_add_one; omega
    set m₀ : Fin D.k := ⟨0, by omega⟩
    set m₁ : Fin D.k := ⟨1, by omega⟩
    have hm : m₁ ≠ m₀ := by simp [m₀, m₁]
    classical
    obtain ⟨p, hp, hpw⟩ := D.exists_isPeriodicDomain_apply_w
      fun m => if m = m₀ then g (D.w m₀) else 0
    have hpK := DomainBoundary.hasCorners_of_isPeriodicDomain D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hp y.1
    have hpreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hp
    obtain ⟨φ₂, hφ₂⟩ := INV.exists_isDomain_of_hasCorners_sphere hd1 hgen y.2 y.2 hpreg hpK
      (m := m₁) (by rw [hpw]; exact if_neg hm)
    have hsub : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper)
        (fun q => g q - p q) x.1 y.1 := by
      intro q hq
      obtain ⟨Ψ, hΨ, hax, halt⟩ := hK q hq
      refine ⟨Ψ, hΨ, hax, ?_⟩
      have h0 := DomainBoundary.alternatingSum_eq_zero hp hq
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
      simp only [CornerChart.alternatingSum] at halt h0 ⊢
      linarith
    obtain ⟨φ₁, hφ₁⟩ := INV.exists_isDomain_of_hasCorners_sphere hd1 hgen x.2 y.2
      (f := fun q => g q - p q)
      (fun z hz w hw => by rw [hreg z hz w hw, hpreg z hz w hw]) hsub (m := m₀)
      (by rw [hpw, if_pos rfl, sub_self])
    exact ⟨_, 0, (isDomain_juxtapose x.2 y.2 y.2 hφ₁ hφ₂).congr fun q _ => by simp,
      fun _ => rfl⟩
  · obtain ⟨φ, e, hφ⟩ := PointedDiagram.exists_isDomain_add_of_hasCorners hd1 x.2 y.2
      (fun z hz => hreg z hz) hK
    exact ⟨φ, -e, hφ.congr fun q _ => by simp, fun h' => (h'.elim hd hgen).elim⟩

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

/-- The domain of an old class is constant near the points off the old circles and has the old
corners. -/
theorem eventually_and_hasCorners_of_isDomain {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {g : D.Surface → ℤ} (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) :
    (∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
      DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x.1 y.1 :=
  ⟨BP.eventually_domain_eq D hg,
    hg.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses⟩

include hτ

/-- **A class for given values.**  An old class, its domain `g` raised by `e`, and values in the
three regions with the sum rule give a class of the diagram with the pair. -/
theorem exists_free_class {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {g : D.Surface → ℤ} (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) (e : ℤ)
    {a b : Bool} {v : Fin 3 → ℤ}
    (hv : v 1 + v 2 = g (c.point 0) + e + v 0 + a.toNat - b.toNat) :
    ∃ φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper))
        (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, b)).1,
      IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ'
        (freeDomain c τ l (fun p => g p + e) v) := by
  obtain ⟨hev, hK⟩ := eventually_and_hasCorners_of_isDomain hg
  have hev' : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y + e = g x + e := fun x hx =>
    (hev x hx).mono fun y hy => by rw [hy]
  have hK' : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper)
      (fun p => g p + e) x.1 y.1 := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, halt⟩ := hK p hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    simp only [CornerChart.alternatingSum] at halt ⊢
    linarith
  refine PointedDiagram.exists_isDomain_of_hasCorners (D := (freePairData hc hdis h).addPair) ?_
    (freeGenerators hc hdis h (x, a)) (freeGenerators hc hdis h (y, b))
    (fun z hz => BP.eq_on_regions (eventually_freeDomain hc hdis h hτ (v := v) hev') z hz)
    (hasCorners_freeDomain hc hdis h hτ hev' hK' hv)
  have := D.d_pos
  show 2 ≤ D.d + 1
  omega

omit hτ in
/-- A class of the diagram with the pair is determined by its domain. -/
theorem eq_of_isDomain_free {x' y' : (freePairData hc hdis h).addPair.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x'.1 y'.1}
    {f f' : D.Surface → ℤ}
    (hf : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ f)
    (hf' : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ' f')
    (hff : EqOn f f' (offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper))) : φ = φ' := by
  refine PointedDiagram.eq_of_isDomain _ ?_ hf (hf'.congr fun p hp => (hff hp).symm)
  rintro ⟨-, hk⟩
  have := DomainDetermines.one_le_k D
  simp only at hk
  omega

/-- The sum of the point measures of a changed function at a generator. -/
theorem pointMeasure_freeDomain {g : D.Surface → ℤ}
    (hg : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) (v : Fin 3 → ℤ)
    (x : D.Generator) (a : Bool) :
    pointMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) (freeDomain c τ l g v)
      (freeGenerators hc hdis h (x, a)).1 =
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) g x.1 + g (c.point 0) +
      ((∑ i, (v i - g (c.point 0)) : ℤ) : ℚ) / 4 := by
  rw [pointMeasure, coe_freeGenerators', points_appendPoint, Multiset.map_cons, Multiset.sum_cons,
    (pointMeasureAt_freeDomain hc hdis h hτ hg v a).1, pointMeasure,
    Multiset.map_congr rfl fun p hp => (pointMeasureAt_freeDomain hc hdis h hτ hg v a).2 p
      ((BP.isCrossing_iff D).1 (D.isCrossing_of_mem_points x hp))]
  ring

/-- **The index.**  A class whose domain is the domain of an old class raised by `e` and changed
in the three regions has the old index, `2 e` for every old basepoint, twice the value in the lens
and `a - b`. -/
theorem isMaslovIndex_free {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {g : D.Surface → ℤ} (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) {e : ℤ}
    {a b : Bool} {v : Fin 3 → ℤ}
    (hv : v 1 + v 2 = g (c.point 0) + e + v 0 + a.toNat - b.toNat)
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper))
      (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, b)).1}
    (hf : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ' (freeDomain c τ l (fun p => g p + e) v))
    {μ μ' : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ' μ') :
    μ' = μ + 2 * e * D.k + 2 * v 0 + a.toNat - b.toNat := by
  set F := freePairData hc hdis h with hF
  obtain ⟨hev, -⟩ := eventually_and_hasCorners_of_isDomain hg
  have hev' : ∀ x ∉ BP.PairData.old (D := D), ∀ᶠ y in 𝓝 x, g y + e = g x + e := fun x hx =>
    (hev x hx).mono fun y hy => by rw [hy]
  -- the old class with the common point appended
  set p : ↥(range F.a ∩ range F.b) := freeCommon hc hdis h a with hp
  have hpe : (p : D.Surface) = freePoint c l (thetaSign a) := by
    show freePoint c l _ = _
    cases a <;> simp [thetaSign]
  have hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (p : D.Surface) φ
      (g (c.point 0)) := by
    have hs := hpe ▸ freePoint_thetaSign_mem hc h hτ a
    exact (hg _ (source_subset_offCurves hdis hs) _).2 (apply_eq_centre hc hdis hev hs).symm
  have hgen : ∀ z : D.Generator, (freeGenerators hc hdis h (z, a)).1 =
      appendPoint ((z : SymmetricProductSpace D.Surface D.d), (p : D.Surface)) := fun z => rfl
  have hψd := F.isDomain_liftClass (e := p) hg
  have hψμ := F.isMaslovIndex_liftClass p x.2 y.2 hμ hn
  -- the class with the domain raised by `e`
  obtain ⟨χ, hχ⟩ := exists_free_class hc hdis h hτ (x := x) (y := y) hg e (a := a) (b := a)
    (v := fun _ => g (c.point 0) + e) (by ring)
  obtain ⟨ν, hν⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    F.addPair.isCurveFamily_lower F.addPair.isCurveFamily_upper F.addPair.crosses χ).exists
  have hsh := PointedDiagram.isMaslovIndex_eq_add F.addPair
    (x := freeGenerators hc hdis h (x, a)) (y := freeGenerators hc hdis h (y, a))
    (f := g) (f' := freeDomain c τ l (fun p => g p + e) fun _ => g (c.point 0) + e)
    (μ := μ + 2 * g (c.point 0)) (φ := F.liftClass p φ) hψμ hν hψd hχ (n := e)
    fun q _ => by simp [freeDomain]
  have e₁ := F.addPair.maslovIndex_eq_measures (freeGenerators hc hdis h (x, a))
    (freeGenerators hc hdis h (y, a)) hν hχ
  have e₂ := F.addPair.maslovIndex_eq_measures (freeGenerators hc hdis h (x, a))
    (freeGenerators hc hdis h (y, b)) hμ' hf
  rw [eulerMeasure_freeDomain hc hdis h hτ hev', pointMeasure_freeDomain hc hdis h hτ hev',
    pointMeasure_freeDomain hc hdis h hτ hev'] at e₁ e₂
  simp only [Fin.sum_univ_three, sub_self, add_zero, Int.cast_zero, zero_div] at e₁ e₂
  have hk : (F.addPair.k : ℤ) = D.k + 1 := by simp
  rw [hk] at hsh
  have hνq : (ν : ℚ) = ((μ + 2 * g (c.point 0) + 2 * e * (D.k + 1) : ℤ) : ℚ) := by rw [hsh]
  have hvq : ((v 1 + v 2 : ℤ) : ℚ) = ((g (c.point 0) + e + v 0 + a.toNat - b.toNat : ℤ) : ℚ) := by
    rw [hv]
  push_cast at e₁ e₂ hνq hvq
  have : (μ' : ℚ) = ((μ + 2 * e * D.k + 2 * v 0 + a.toNat - b.toNat : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **The old class of a class.**  A class of the diagram with the pair between `(x, a)` and
`(y, b)` has the domain of an old class from `x` to `y`, raised by a constant `e`, changed in the
three regions, with the sum rule; the constant is zero unless there is one circle in each family
on a torus. -/
theorem exists_class_of_free {x y : D.Generator} {a b : Bool}
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper))
      (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, b)).1}
    {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ' f) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (g : D.Surface → ℤ) (e : ℤ) (v : Fin 3 → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧
        (2 ≤ D.d ∨ D.genus = 0 → e = 0) ∧
        v 1 + v 2 = g (c.point 0) + e + v 0 + a.toNat - b.toNat ∧
        IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) φ'
          (freeDomain c τ l (fun p => g p + e) v) := by
  classical
  set F := freePairData hc hdis h
  obtain ⟨g, v, hev, hfg⟩ :=
    exists_eq_freeDomain hc hdis h hτ (BP.eventually_domain_eq F.addPair hf)
  have hf' := hf.congr (g := freeDomain c τ l g v) fun p hp => hfg p hp
  obtain ⟨hK, hrel⟩ := hasCorners_of_freeDomain hc hdis h hτ hev
    (hf'.hasCorners F.addPair.isCurveFamily_lower F.addPair.isCurveFamily_upper F.addPair.crosses)
  have hKold : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) g x.1 y.1 := by
    refine hK fun p hp => ?_
    have hne : ∀ s, p ≠ freePoint c l (thetaSign s) := fun s e =>
      notMem_of_mem_source hdis (e ▸ freePoint_thetaSign_mem hc h hτ s) (Or.inl (Or.inl hp.1))
    simp only [coe_freeGenerators', BP.count_points_appendPoint, if_neg (hne _), add_zero]
  obtain ⟨φ, e, hφ, he⟩ := exists_class_of_hasCorners x y hev hKold
  refine ⟨φ, fun p => g p - e, e, v, hφ, he, ?_, ?_⟩
  · rw [count_points_freeGenerators hc hdis h hτ, count_points_freeGenerators hc hdis h hτ] at hrel
    cases a <;> cases b <;> simp at hrel ⊢ <;> omega
  · exact hf'.congr fun p _ => by simp

include hc hdis h hτ in
/-- **The multiplicities of a class of that form**: the old ones raised by `e` off the three
regions, and the values in them. -/
theorem freeDomain_values {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {g : D.Surface → ℤ} (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) (e : ℤ)
    (v : Fin 3 → ℤ) :
    (∀ p ∉ (c.coord 0).source, freeDomain c τ l (fun p => g p + e) v p = g p + e) ∧
    (∀ p ∈ (c.coord 0).source, (∀ i, p ∉ freeRegion c τ l i) →
      freeDomain c τ l (fun p => g p + e) v p = g (c.point 0) + e) ∧
    ∀ i, ∀ p ∈ freeRegion c τ l i, freeDomain c τ l (fun p => g p + e) v p = v i := by
  obtain ⟨hev, -⟩ := eventually_and_hasCorners_of_isDomain hg
  exact ⟨fun p hp => freeDomain_of_notMem fun i hi => hp (freeRegion_subset_source hc h hτ i hi),
    fun p hp hn => by rw [freeDomain_of_notMem hn, apply_eq_centre hc hdis hev hp],
    fun i p hp => freeDomain_of_mem hc hdis h hτ
      (fun x hx => (hev x hx).mono fun y hy => by rw [hy]) hp⟩

end FloerAnalysis.Link

end
