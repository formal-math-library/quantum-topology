/-
Domains of polygons in a multi-diagram and the vertices they have.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.DiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.PolygonDomain
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Domains with prescribed vertices

In a multi-diagram the domain of a class of disks or triangles is constant on the regions, and at
every crossing twice its alternating sum is a linear function of the vertices of the class.  So a
combination of domains whose vertices cancel is multi-periodic as soon as it vanishes at the
basepoints.

## Main results

* `FloerAnalysis.MultiDiagram.IsDomainRelation`: a function with the vertices of a formal
  combination of generators.
* `FloerAnalysis.MultiDiagram.isMultiPeriodicDomain_of_alternating`,
  `FloerAnalysis.MultiDiagram.isMultiPeriodicDomain_sum`: combinations whose vertices cancel.
* `FloerAnalysis.MultiDiagram.exists_discDomain`,
  `FloerAnalysis.MultiDiagram.exists_triangleDomain_of_class`,
  `FloerAnalysis.MultiDiagram.exists_triangleDomain`: the domains of disks and triangles.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set Finsupp
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ}

omit [ChartedSpace ℂ S] in
/-- A polygon map whose vertices lie on the tori of the adjacent families is a polygon. -/
theorem isPolygon_of_isPolygonMap {c : Fin n → Fin d → Circle → S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → Fin n}
    {x : ℕ → SymmetricProductSpace S d} (ht : ∀ e < m, t e ≤ t (e + 1))
    (hcl : t m = t 0 + 2 * π)
    (h : Polygon.IsPolygonMap SymmetricProductSpace.mk m t (fun e => c (f e)) x u)
    (hx : ∀ e < m, ∃ l, l ≠ f e ∧ x e ∈ torus (range ∘ c l))
    (hx' : ∀ e < m, ∃ l, l ≠ f e ∧ x (e + 1) ∈ torus (range ∘ c l)) :
    IsPolygon c u m t f where
  mono := ht
  closed := hcl
  edge e he s hs := h.2 e he s hs
  vertex e he := by rw [h.1 e he.le]; exact hx e he
  vertex' e he := by rw [h.1 (e + 1) he]; exact hx' e he

namespace MultiDiagram

variable (D : MultiDiagram n)

/-- A point off all the circles is off each circle. -/
theorem notMem_circle {p : D.Surface} (hp : p ∉ ⋃ l, familySet D.curve l) (i : Fin n)
    (k : Fin D.d) : p ∉ (range ∘ D.curve i) k :=
  fun h => hp (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, h⟩⟩)

/-- The basepoints are off all the circles. -/
theorem w_notMem_familySet (m : Fin D.k) : D.w m ∉ ⋃ l, familySet D.curve l := fun h => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  exact D.w_notMem m l hl

/-- The weight of a generator of the pair `g.1` at a crossing `p` of the families `i` and `j`. -/
def crossWeight (i j : Fin n) (p : D.Surface)
    (g : Σ q : Fin n × Fin n, D.Generator q.1 q.2) : ℤ :=
  (crossSide i j g.1.2 - crossSide i j g.1.1) * symCount p g.2.1

/-- The function `N` is constant on the regions, vanishes at the basepoints, and twice its
alternating sum at every crossing is the weight there of the combination `r` of generators. -/
structure IsDomainRelation (r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ)
    (N : D.Surface → ℤ) : Prop where
  /-- It is constant on the regions. -/
  continuousOn : ContinuousOn N (⋃ l, familySet D.curve l)ᶜ
  /-- It vanishes at the basepoints. -/
  apply_w : ∀ m, N (D.w m) = 0
  /-- Its alternating sums are given by the vertices. -/
  two_mul_alternating : ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData D.curve i j p κ δ Ψ →
    2 * (N (pencilPoint p κ) - N (pencilPoint p (I * κ)) + N (pencilPoint p (-κ)) -
      N (pencilPoint p (-(I * κ)))) = linearCombination ℤ (D.crossWeight i j p) r

/-- A function constant on the regions that vanishes at the basepoints and has no alternating
sum at any crossing is a multi-periodic domain. -/
theorem isMultiPeriodicDomain_of_alternating {φ : D.Surface → ℤ}
    (hφ : ContinuousOn φ (⋃ l, familySet D.curve l)ᶜ) (hw : ∀ m, φ (D.w m) = 0)
    (halt : ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData D.curve i j p κ δ Ψ →
      φ (pencilPoint p κ) - φ (pencilPoint p (I * κ)) + φ (pencilPoint p (-κ)) -
        φ (pencilPoint p (-(I * κ))) = 0) : D.IsMultiPeriodicDomain φ := fun i =>
  isPeriodicDomain_of_alternating D.isCurveFamily_curve D.transverse
    (fun l₁ l₂ l₃ h₁ h₂ h₃ x hx₁ hx₂ hx₃ => by
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx₁
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx₂
      obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx₃
      exact (D.no_triple_point l₁ l₂ l₃ h₁ h₂ h₃ k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩)
    hφ (by rintro _ ⟨m, rfl⟩; exact hw m) halt i

/-- A combination of domains whose vertices cancel is a multi-periodic domain. -/
theorem isMultiPeriodicDomain_sum {K : Type*}
    {r : K → (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ} {N : K → D.Surface → ℤ}
    (h : ∀ k, D.IsDomainRelation (r k) (N k)) (c : K →₀ ℤ)
    (hc : linearCombination ℤ r c = 0) :
    D.IsMultiPeriodicDomain fun y => ∑ k ∈ c.support, c k * N k y := by
  refine D.isMultiPeriodicDomain_of_alternating
    (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (h k).continuousOn)
    (fun m => Finset.sum_eq_zero fun k _ => by rw [(h k).apply_w, mul_zero])
    fun a b p κ δ Ψ hab hd => ?_
  have e : linearCombination ℤ (D.crossWeight a b p) (linearCombination ℤ r c) =
      ∑ k ∈ c.support, c k * linearCombination ℤ (D.crossWeight a b p) (r k) := by
    rw [linearCombination_apply ℤ c, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hc, map_zero, Finset.sum_congr rfl fun k _ => show c k *
      linearCombination ℤ (D.crossWeight a b p) (r k) = 2 * (c k * (N k (pencilPoint p κ) -
        N k (pencilPoint p (I * κ)) + N k (pencilPoint p (-κ)) -
        N k (pencilPoint p (-(I * κ))))) by
    rw [← (h k).two_mul_alternating a b p κ δ Ψ hab hd]; ring,
    ← Finset.mul_sum] at e
  refine Eq.trans ?_ ((mul_eq_zero.1 e.symm).resolve_left two_ne_zero)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A class of `w`-free disks has a domain with its vertices, which gives its multiplicities. -/
theorem exists_discDomain {i j : Fin n} (hij : i ≠ j) {x y : D.Generator i j}
    (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1)
    (hφ : IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ) :
    ∃ N, D.IsDomainRelation (single ⟨(i, j), x⟩ 1 - single ⟨(i, j), y⟩ 1) N ∧
      ∀ p ∉ ⋃ l, familySet D.curve l, ∀ m,
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) p φ m ↔ m = N p := by
  induction φ using Quot.ind with
  | mk u =>
    have hmap := Polygon.isPolygonMap_of_isWhitneyDisk (q := SymmetricProductSpace.mk) u.2
    have hP : IsPolygon D.curve u.1 2 Polygon.bigonTimes (Polygon.bigonFamilies i j) := by
      refine isPolygon_of_isPolygonMap Polygon.bigonTimes_le Polygon.bigonTimes_two
        (x := Polygon.bigonVertices x.1 y.1) ⟨hmap.1, fun e he => ?_⟩ ?_ ?_
      · match e, he with
        | 0, he => exact hmap.2 0 he
        | 1, he => exact hmap.2 1 he
      · intro e he
        match e, he with
        | 0, _ => exact ⟨j, hij.symm, x.2.2⟩
        | 1, _ => exact ⟨i, hij, y.2.1⟩
      · intro e he
        match e, he with
        | 0, _ => exact ⟨j, hij.symm, y.2.2⟩
        | 1, _ => exact ⟨i, hij, x.2.1⟩
    obtain ⟨N, hNc, hN⟩ := exists_polygonDomain hP
    have hiff : ∀ p ∉ ⋃ l, familySet D.curve l, ∀ m, IsClassMultiplicity (range ∘ D.curve i)
        (range ∘ D.curve j) p (Quot.mk _ u : WhitneyClass _ _ x.1 y.1) m ↔ m = N p := by
      intro p hp m
      have key : ∀ {m}, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) p
          (Quot.mk _ u : WhitneyClass _ _ x.1 y.1) m → m = N p := fun hm =>
        (hasDiscWinding_of_hasClassMultiplicity (D.notMem_circle hp i) (D.notMem_circle hp j)
          u.2 hm).unique SymmetricProductSpace.isQuotientMap_mk.surjective (hN p hp)
      refine ⟨key, fun e => ?_⟩
      obtain ⟨m', hm'⟩ := CLS.exists_hasClassMultiplicity (D.notMem_circle hp i)
        (D.notMem_circle hp j) (Quot.mk _ u : WhitneyClass _ _ x.1 y.1)
      rw [e, ← key hm']
      exact hm'
    refine ⟨N, ⟨hNc, fun m => ((hiff _ (D.w_notMem_familySet m) 0).1 ((hφ m 0).2 rfl)).symm,
      fun a b p κ δ Ψ _ hd => ?_⟩, hiff⟩
    rw [two_mul_alternating_polygonDomain D.isCurveFamily_curve hP hN hd,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      hmap.1 0 (by norm_num), hmap.1 1 (by norm_num), hmap.1 2 le_rfl]
    simp only [Polygon.bigonFamilies, Polygon.bigonVertices, map_sub,
      linearCombination_single, one_smul, crossWeight]
    ring

/-- A class of triangles has a domain, which gives its multiplicities; twice its alternating sums
are given by the vertices. -/
theorem exists_triangleDomain_of_class {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1) :
    ∃ N, ContinuousOn N (⋃ a, familySet D.curve a)ᶜ ∧
      (∀ a b p κ δ Ψ, a ≠ b → IsCrossingData D.curve a b p κ δ Ψ →
        2 * (N (pencilPoint p κ) - N (pencilPoint p (I * κ)) + N (pencilPoint p (-κ)) -
          N (pencilPoint p (-(I * κ)))) = linearCombination ℤ (D.crossWeight a b p)
            (single ⟨(i, j), x⟩ 1 + single ⟨(j, l), y⟩ 1 - single ⟨(i, l), v⟩ 1)) ∧
      ∀ p ∉ ⋃ a, familySet D.curve a, ∀ m, IsTriangleMultiplicity p ψ m ↔ m = N p := by
  induction ψ using Quot.ind with
  | mk u =>
    have hmap := Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk) u.2
    have hP : IsPolygon D.curve u.1 3 Polygon.triangleTimes (Polygon.triangleFamilies i j l) := by
      refine isPolygon_of_isPolygonMap Polygon.triangleTimes_le Polygon.triangleTimes_three
        (x := Polygon.triangleVertices x.1 y.1 v.1) ⟨hmap.1, fun e he => ?_⟩ ?_ ?_
      · match e, he with
        | 0, he => exact hmap.2 0 he
        | 1, he => exact hmap.2 1 he
        | 2, he => exact hmap.2 2 he
      · intro e he
        match e, he with
        | 0, _ => exact ⟨j, hij.symm, x.2.2⟩
        | 1, _ => exact ⟨i, hil, v.2.1⟩
        | 2, _ => exact ⟨l, hjl.symm, y.2.2⟩
      · intro e he
        match e, he with
        | 0, _ => exact ⟨l, hil.symm, v.2.2⟩
        | 1, _ => exact ⟨j, hjl, y.2.1⟩
        | 2, _ => exact ⟨i, hij, x.2.1⟩
    obtain ⟨N, hNc, hN⟩ := exists_polygonDomain hP
    have hiff : ∀ p ∉ ⋃ a, familySet D.curve a, ∀ m, IsTriangleMultiplicity p
        (Quot.mk _ u : TriangleClass _ _ _ x.1 y.1 v.1) m ↔ m = N p := fun p hp m =>
      (isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
        (D.notMem_circle hp l) u.2).trans
        ⟨fun h => h.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hN p hp),
          fun e => e ▸ hN p hp⟩
    refine ⟨N, hNc, fun a b p κ δ Ψ _ hd => ?_, hiff⟩
    rw [two_mul_alternating_polygonDomain D.isCurveFamily_curve hP hN hd,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      hmap.1 0 (by norm_num), hmap.1 1 (by norm_num), hmap.1 2 (by norm_num), hmap.1 3 le_rfl]
    simp only [Polygon.triangleFamilies, Polygon.triangleVertices, map_sub, map_add,
      linearCombination_single, one_smul, crossWeight]
    ring

/-- A class of `w`-free triangles has a domain with its vertices, which gives its
multiplicities. -/
theorem exists_triangleDomain {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1)
    (hψ : IsWFreeTriangle D.w ψ) :
    ∃ N, D.IsDomainRelation
        (single ⟨(i, j), x⟩ 1 + single ⟨(j, l), y⟩ 1 - single ⟨(i, l), v⟩ 1) N ∧
      ∀ p ∉ ⋃ a, familySet D.curve a, ∀ m, IsTriangleMultiplicity p ψ m ↔ m = N p := by
  obtain ⟨N, hNc, halt, hiff⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  exact ⟨N, ⟨hNc, fun m => ((hiff _ (D.w_notMem_familySet m) 0).1 ((hψ m 0).2 rfl)).symm, halt⟩,
    hiff⟩

end MultiDiagram

end FloerAnalysis
