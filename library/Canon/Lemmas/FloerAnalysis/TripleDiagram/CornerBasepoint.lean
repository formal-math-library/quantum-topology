/-
Three circles of the torus with the basepoint in a triangle.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleComplement
import Canon.Lemmas.Surface.TorusType

/-!
# Three circles with the basepoint in a triangle

The meridian, the longitude and the antidiagonal of the torus meet each other once, so no two of
them have a doubly periodic domain but zero.  With the basepoint in one of the two triangles, the
three together have a triply periodic domain with the value `0` there, `2` on the other triangle and
`1` on the hexagon; none of these values is negative.

## Main definitions and results

* `FloerAnalysis.CornerBasepoint.isPointedTriple`: the triple-diagram.
* `FloerAnalysis.CornerBasepoint.isTriplyPeriodicDomain`: its triply periodic domain.
* `FloerAnalysis.CornerBasepoint.sum_eq_zero`: the sums of doubly periodic domains are zero.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.CornerBasepoint

open TorusTriple
open ScaledTriangle (curveA curveB curveC circleSets_eq crosses_curves)

/-- The points off the three families. -/
theorem offTriple_eq : offTriple curveA curveB curveC = (⋃ l, range (curve l))ᶜ := by
  simp only [offTriple, Manifold3.circleSet, curveA, curveB, curveC, iUnion_const]
  congr 1
  ext p
  simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  tauto

/-- The basepoint, in a triangle. -/
abbrev corner : AngleTorus := regionPoint 2

theorem corner_mem : corner ∈ offTriple curveA curveB curveC :=
  offTriple_eq ▸ regionSet_subset 2 (regionPoint_mem 2)

/-- The three circles are a triple-diagram with any basepoint off them. -/
theorem isPointedTriple {z : AngleTorus} (hz : z ∈ offTriple curveA curveB curveC) :
    IsPointedTriple curveA curveB curveC z := by
  have hfam : ∀ i, z ∉ Manifold3.circleSet (fun _ : Fin 1 => curve i) →
      IsAttachingFamily (fun _ : Fin 1 => curve i) z := fun i hi =>
    ⟨fun _ => isSmoothEmbedding_curve i, fun j k h => absurd (Subsingleton.elim j k) h, by
      rw [Manifold3.circleSet, iUnion_const]
      exact isPreconnected_compl_range_curve i, hi⟩
  have ht : ∀ {i j}, i ≠ j → IsTransversePair (fun _ : Fin 1 => curve i) fun _ => curve j :=
    fun {i j} h _ _ s t e => by
      have h := sign_ne_zero.2 (crosses_curves h 0 0 s t e)
      unfold crossingSign
      revert h
      generalize SignType.sign ((starRingEnd ℂ) (velocity (curve i) s) *
        velocity (curve j) t).im = σ
      cases σ <;> decide
  refine ⟨Surface.isOfType_torus, hfam 1 fun h => hz (.inl (.inl h)),
    hfam 0 fun h => hz (.inl (.inr h)), hfam 2 fun h => hz (.inr h), ht (by decide),
    ht (by decide), ht (by decide), eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨⟨h₁, h₀⟩, h₂⟩
  simp only [Manifold3.circleSet, curveA, curveB, curveC, iUnion_const] at h₀ h₁ h₂
  exact notMem_range_curve_two h₀ h₁ h₂

/-- **The triply periodic domain**, normalised at any basepoint. -/
theorem isTriplyPeriodicDomain (z : AngleTorus) :
    IsTriplyPeriodicDomain curveA curveB curveC z fun p => domain p - domain z := by
  have hφ : ∀ x ∈ (⋃ l, range (curve l))ᶜ, ∀ y ∈ connectedComponentIn (⋃ l, range (curve l))ᶜ x,
      domain y - domain z = domain x - domain z := fun x _ y hy => by
    rw [domain_eq_of_mem_region hy]
  have hj : ∀ i j, (∀ k, domain (regionPoint (leftRegion i k)) -
      domain (regionPoint (rightRegion i k)) = j) →
        HasCircleJump (fun p => domain p - domain z) (others i) (curve i) j := fun i j h =>
    (jump_iff (φ := fun p => domain p - domain z) hφ i j).2 fun k => by
      rw [sub_sub_sub_cancel_right, h]
  have ho : ∀ (g : Fin 1 → Circle → AngleTorus) T i, otherCircles g T i = T := fun g T i =>
    union_eq_left.2 (iUnion₂_subset fun j h => absurd (Subsingleton.elim j i) h)
  obtain ⟨ea, eb, ec⟩ := circleSets_eq
  refine ⟨fun _ => 1, fun _ => -1, fun _ => -1, by rwa [offTriple_eq], sub_self _, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · rw [ho, ea]
    exact hj 1 1 fun k => domain_jump 1 k
  · rw [ho, eb]
    exact hj 0 (-1) fun k => domain_jump 0 k
  · rw [ho, ec]
    exact hj 2 (-1) fun k => domain_jump 2 k

/-- With the basepoint in the triangle the values of the domain are not negative, and one is
positive. -/
theorem domain_nonneg : (∀ p ∈ offTriple curveA curveB curveC, 0 ≤ domain p - domain corner) ∧
    ∃ p ∈ offTriple curveA curveB curveC, 0 < domain p - domain corner := by
  rw [offTriple_eq, domain_of_mem_regionSet (regionPoint_mem 2)]
  refine ⟨fun p hp => ?_, _, regionSet_subset 1 (regionPoint_mem 1), ?_⟩
  · obtain ⟨r, hr⟩ := exists_mem_regionSet hp
    rw [domain_of_mem_regionSet hr]
    fin_cases r <;> simp
  · rw [domain_of_mem_regionSet (regionPoint_mem 1)]
    simp

/-- **The sums of doubly periodic domains vanish** off the three families. -/
theorem sum_eq_zero {P₁ P₂ P₃ : AngleTorus → ℤ}
    (h₁ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet curveA) (Manifold3.circleSet curveB)
      {corner} P₁)
    (h₂ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet curveB) (Manifold3.circleSet curveC)
      {corner} P₂)
    (h₃ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet curveA) (Manifold3.circleSet curveC)
      {corner} P₃) {p : AngleTorus} (hp : p ∈ offTriple curveA curveB curveC) :
    (P₁ + P₂ + P₃) p = 0 := by
  have key : ∀ {i j}, i ≠ j → ∀ {P : AngleTorus → ℤ},
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet fun _ : Fin 1 => curve i)
        (Manifold3.circleSet fun _ : Fin 1 => curve j) {corner} P → P p = 0 := by
    intro i j hij P hP
    have hs : univ \ ((Manifold3.circleSet fun _ : Fin 1 => curve i) ∪
        Manifold3.circleSet fun _ : Fin 1 => curve j) = (range (curve i) ∪ range (curve j))ᶜ := by
      rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_const, iUnion_const,
        ← compl_eq_univ_sdiff]
    have hm : ∀ q ∈ offTriple curveA curveB curveC, q ∈ (range (curve i) ∪ range (curve j))ᶜ :=
      fun q hq h => by
        rw [offTriple_eq] at hq
        exact hq (h.elim (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)
    exact (hP.1 corner (hs ▸ hm _ corner_mem) p (by
      rw [hs]
      exact (isPreconnected_compl_union hij).subset_connectedComponentIn (hm _ corner_mem)
        subset_rfl (hm p hp))).trans (hP.2.1 _ rfl)
  rw [Pi.add_apply, Pi.add_apply, key (i := 1) (j := 0) (by decide) h₁,
    key (i := 0) (j := 2) (by decide) h₂, key (i := 1) (j := 2) (by decide) h₃]
  rfl

end FloerAnalysis.CornerBasepoint

end
