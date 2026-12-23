/-
Spin^c-equivalence of triangles of a pointed triple by domains.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.MultiplicitiesDetermine
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.Naturality.TriangleSpinClass
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# `Spin^c`-equivalence on a pointed triple

With three or more curves in each family a class of triangles is determined by its multiplicities,
so `Spin^c`-equivalent classes are those that splicing disks at the corners gives.  Classes with the
same corners are equivalent exactly when their domains differ by doubly periodic domains and copies
of the surface.

## Main results

* `FloerAnalysis.TriangleSpinClass.mk_eq_mk_iff_splice`: equivalence is splicing.
* `FloerAnalysis.TriangleSpinClass.mk_eq_mk_iff_isPeriodicDomain`: the domains.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v x' y' v' : SymmetricProductSpace S d}

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
private theorem isCurveFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **Equivalence is splicing**: with at least three curves in each family two classes of triangles
are equivalent exactly when one is the other with disks spliced at its corners. -/
theorem mk_eq_mk_iff_splice (hT : IsPointedTriple a b c z) (hd : 3 ≤ d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v') :
    mk ψ = mk ψ' ↔ ∃ φ₁ φ₂ φ₃, ψ' = spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ)) φ₃ := by
  refine ⟨fun h => ?_, fun ⟨φ₁, φ₂, φ₃, h⟩ => h ▸
    (mk_eq_mk_iff _ _).2 ⟨φ₁, φ₂, φ₃, isTriangleSum_splice ψ φ₁ φ₂ φ₃⟩⟩
  obtain ⟨φ₁, φ₂, φ₃, h⟩ := (mk_eq_mk_iff _ _).1 h
  refine ⟨φ₁, φ₂, φ₃, FurtherTheory.eq_of_isTriangleMultiplicity hT.1 (Or.inl hd)
    (isCurveFamily hT.2.1) (isCurveFamily hT.2.2.1) (isCurveFamily hT.2.2.2.1)
    (crosses hT.2.2.2.2.1) (crosses hT.2.2.2.2.2.2.1) (crosses hT.2.2.2.2.2.1)
    fun p hpa hpb hpc => ?_⟩
  have hp : p ∉ ⋃ i, (range ∘ a) i ∪ (range ∘ b) i ∪ (range ∘ c) i := fun h => by
    obtain ⟨i, (h | h) | h⟩ := mem_iUnion.1 h
    exacts [hpa i h, hpb i h, hpc i h]
  obtain ⟨n, n₁, n₂, n₃, hn, h₁, h₂, h₃, hs⟩ := h p hp
  obtain ⟨m, m₁, m₂, m₃, hm, e₁, e₂, e₃, hs'⟩ := isTriangleSum_splice ψ φ₁ φ₂ φ₃ p hp
  obtain rfl := (existsUnique_isTriangleMultiplicity hpa hpb hpc ψ).unique hn hm
  obtain rfl := (CLS.existsUnique_hasClassMultiplicity hpa hpb φ₁).unique h₁ e₁
  obtain rfl := (CLS.existsUnique_hasClassMultiplicity hpb hpc φ₂).unique h₂ e₂
  obtain rfl := (CLS.existsUnique_hasClassMultiplicity hpa hpc φ₃).unique h₃ e₃
  exact ⟨_, hs, hs'⟩

/-- A periodic domain plus a constant is the domain of a class of disks. -/
theorem exists_isDomain_add_const [CompactSpace S] [ConnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hd : 2 ≤ d)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {P : S → ℤ} {B : Set S}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) B P) (k : ℤ) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      IsDomain (range ∘ a) (range ∘ b) φ fun p => P p + k := by
  have h : IsPeriodicDomain univ (circleSet a) (circleSet b) ∅ fun p => P p + k := by
    refine ⟨fun p hp q hq => ?_, fun _ h => absurd h (notMem_empty _), fun p hp c hc q hq => ?_⟩
    · show P q + k = P p + k
      rw [hP.1 p hp q hq]
    · simp only [mul_add, Finset.sum_add_distrib, hP.2.2 p hp c hc q hq, ← Finset.sum_mul]
      rw [show ∑ j : ZMod 4, (-1 : ℤ) ^ j.val = 0 from by decide, zero_mul, add_zero]
  exact exists_isDomain_of_hasCorners ha hb hab hd
    (DomainBoundary.eq_on_regions_of_isPeriodicDomain h)
    (DomainBoundary.hasCorners_of_isPeriodicDomain ha hb hab h x) hx hx

/-- **Equivalence of triangles with the same corners**: their domains differ by a sum of doubly
periodic domains and copies of the surface. -/
theorem mk_eq_mk_iff_isPeriodicDomain (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    mk ψ = mk ψ' ↔ ∃ (P Q R : S → ℤ) (k : ℤ),
      IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P ∧
      IsPeriodicDomain univ (circleSet b) (circleSet c) {z} Q ∧
      IsPeriodicDomain univ (circleSet a) (circleSet c) {z} R ∧
      ∀ p ∈ offTriple a b c, ∃ n, IsTriangleMultiplicity p ψ n ∧
        IsTriangleMultiplicity p ψ' (n + (P p + Q p + R p) + k) := by
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  obtain ⟨-, hA, hB, hC, hab, hac, hbc, -⟩ := hT
  obtain ⟨hx, hy, hv⟩ := corners_mem ψ
  have off : ∀ {p}, p ∈ offTriple a b c → p ∈ offCurves (range ∘ a) (range ∘ b) ∧
      p ∈ offCurves (range ∘ b) (range ∘ c) ∧ p ∈ offCurves (range ∘ a) (range ∘ c) ∧
      p ∉ ⋃ i, (range ∘ a) i ∪ (range ∘ b) i ∪ (range ∘ c) i := fun {p} hp => by
    simp only [offTriple, circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hp
    simp_all [offCurves, curveUnion]
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨φ₁, φ₂, φ₃, h⟩
    obtain ⟨f₁, h₁⟩ := exists_isDomain φ₁
    obtain ⟨f₂, h₂⟩ := exists_isDomain φ₂
    obtain ⟨f₃, h₃⟩ := exists_isDomain φ₃
    refine ⟨fun p => f₁ p - f₁ z, fun p => f₂ p - f₂ z, fun p => f₃ p - f₃ z, f₁ z + f₂ z + f₃ z,
      h₁.isPeriodicDomain_sub_const (isCurveFamily hA).isClosed_range
        (isCurveFamily hB).isClosed_range (by simp),
      h₂.isPeriodicDomain_sub_const (isCurveFamily hB).isClosed_range
        (isCurveFamily hC).isClosed_range (by simp),
      h₃.isPeriodicDomain_sub_const (isCurveFamily hA).isClosed_range
        (isCurveFamily hC).isClosed_range (by simp), fun p hp => ?_⟩
    obtain ⟨o₁, o₂, o₃, hp'⟩ := off hp
    obtain ⟨n, n₁, n₂, n₃, hn, e₁, e₂, e₃, hs⟩ := h p hp'
    rw [(h₁ p o₁ _).1 e₁, (h₂ p o₂ _).1 e₂, (h₃ p o₃ _).1 e₃] at hs
    refine ⟨n, hn, ?_⟩
    rwa [show n + (f₁ p - f₁ z + (f₂ p - f₂ z) + (f₃ p - f₃ z)) + (f₁ z + f₂ z + f₃ z) =
      n + f₁ p + f₂ p + f₃ p by ring]
  · rintro ⟨P, Q, R, k, hP, hQ, hR, h⟩
    obtain ⟨φ₁, h₁⟩ := exists_isDomain_add_const (isCurveFamily hA) (isCurveFamily hB)
      (crosses hab) hd hx hP k
    obtain ⟨φ₂, h₂⟩ := exists_isDomain_add_const (isCurveFamily hB) (isCurveFamily hC)
      (crosses hbc) hd hy hQ 0
    obtain ⟨φ₃, h₃⟩ := exists_isDomain_add_const (isCurveFamily hA) (isCurveFamily hC)
      (crosses hac) hd hv hR 0
    refine ⟨φ₁, φ₂, φ₃, fun p hp => ?_⟩
    have hp' : p ∈ offTriple a b c := by
      simpa [offTriple, circleSet, and_assoc, forall_and] using hp
    obtain ⟨o₁, o₂, o₃, -⟩ := off hp'
    obtain ⟨n, hn, hs⟩ := h p hp'
    refine ⟨n, _, _, _, hn, (h₁ p o₁ _).2 rfl, (h₂ p o₂ _).2 rfl, (h₃ p o₃ _).2 rfl, ?_⟩
    rwa [show n + (P p + k) + (Q p + 0) + (R p + 0) = n + (P p + Q p + R p) + k by ring]

end FloerAnalysis.TriangleSpinClass

end
