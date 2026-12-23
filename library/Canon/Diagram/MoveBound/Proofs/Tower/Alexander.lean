/-
The effective Alexander theorem.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Boxes
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Descent
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Upright
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron

/-!
# Triangulated spheres are standard

A triangulated sphere in space is turned upright, rounded at its vertices into a layered sphere,
and that is standard by the descent.  So a homeomorphism of space with a bounded tower of pieces,
which moves only a bounded set, carries it onto the boundary of a tetrahedron.

## Main statements

* `LowDimensionalTopology.Tower.isStandardSphere_triangles`: the theorem.
-/

open Set Metric Diagram Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A set that a homeomorphism with boundedly many pieces carries onto a standard sphere is
standard. -/
theorem IsStandardSphere.of_image {K L : ℕ} {S : Set Space3} {h : Space3 ≃ₜ Space3}
    (hh : HasPieces L h) (hb : Bornology.IsBounded {x | h x ≠ x})
    (hS : IsStandardSphere K (h '' S)) : IsStandardSphere (K * L) S := by
  obtain ⟨g, b, hg, hgb, himg⟩ := hS
  refine ⟨h.trans g, b, hg.comp hh, (hb.union hgb).subset fun x hx => ?_, by
    rw [← himg, ← image_comp]
    rfl⟩
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hx (by rw [Homeomorph.trans_apply, hn.1, hn.2])

/-- The bound of the rounding times that of the descent. -/
theorem rounding_mul_descent_le {t n size V : ℕ} (hn : n ≤ iteratedExp 5 (t + 30))
    (hV : V ≤ 3 * (t + 30)) (hsize : size ≤ (t + 30) ^ 12) :
    iteratedExp 8 (size + 10) * 9 ^ (V * (128 * n + 4) ^ 12) ≤ iteratedExp 24 (t + 30) := by
  set x := t + 30 with hx
  have hx0 : 0 < x := by omega
  have hsmall : ∀ {k a}, 1 ≤ k → a ≤ 3 * x + 128 → a ≤ iteratedExp k x := fun {k a} hk ha => by
    refine ha.trans (le_trans ?_ (iteratedExp_le_iteratedExp hk le_rfl))
    rw [iteratedExp_succ, iteratedExp_zero]
    have key : ∀ y, 30 ≤ y → 3 * y + 128 ≤ 2 ^ y := fun y hy => by
      induction y, hy using Nat.le_induction with
      | base => norm_num
      | succ y _ ih => rw [pow_succ]; omega
    exact key x (by omega)
  have h₁ : 128 * n + 4 ≤ iteratedExp 8 x :=
    iteratedExp_linear_le hx0 (hsmall (by omega) (by omega)) hn (hsmall (by omega) (by omega))
  have h₂ : (128 * n + 4) ^ 12 ≤ iteratedExp 11 x :=
    iteratedExp_pow_le hx0 h₁ (hsmall (by omega) (by omega))
  have h₃ : V * (128 * n + 4) ^ 12 ≤ iteratedExp 13 x :=
    iteratedExp_mul_le hx0 (hsmall (by omega) (by omega)) h₂
  have h₄ : 9 ^ (V * (128 * n + 4) ^ 12) ≤ iteratedExp 16 x :=
    iteratedExp_pow_le hx0 (hsmall (by omega) (by omega)) h₃
  have h₅ : size + 10 ≤ iteratedExp 4 x := by
    refine le_trans ?_ (two_mul_iteratedExp_le 3 hx0)
    have h12 : x ^ 12 ≤ iteratedExp 3 x :=
      iteratedExp_pow_le (k := 0) hx0 le_rfl (by rw [iteratedExp_zero]; omega)
    have := self_le_iteratedExp 3 x
    omega
  have h₆ : iteratedExp 8 (size + 10) ≤ iteratedExp 16 x := by
    refine (iteratedExp_mono_right 8 h₅).trans ?_
    rw [← iteratedExp_add]
    exact iteratedExp_le_iteratedExp (by omega) le_rfl
  exact (iteratedExp_mul_le hx0 h₆ h₄).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)

/-- **A triangulated sphere in space is standard with a bounded tower of pieces.** -/
theorem isStandardSphere_triangles
    (T : Finset (Finset Space3)) (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅) (hc : Canon.TriangleSurface.IsConnected T)
    (hchi : eulerChar T = 2) :
    IsStandardSphere (iteratedExp 24 (T.card + 30)) (⋃ t ∈ T, convexHull ℝ (t : Set Space3)) := by
  classical
  obtain ⟨L, hL⟩ := exists_isometry_injOn_height (vertices T)
  set T' := T.image (Finset.image L) with hT'
  have hr : InjOn L (vertices T : Set Space3) := L.injective.injOn
  have hhull : ∀ u : Set Space3, convexHull ℝ (L '' u) = L '' convexHull ℝ u := fun u =>
    (L.toLinearEquiv.toLinearMap.image_convexHull u).symm
  have hind' : ∀ t ∈ T', AffineIndependent ℝ ((↑) : t → Space3) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    have h := ((hind t ht).map' L.toLinearEquiv.toLinearMap.toAffineMap L.injective).range
    have heq : (↑(t.image L) : Set Space3) =
        range (L.toLinearEquiv.toLinearMap.toAffineMap ∘ ((↑) : t → Space3)) := by
      rw [range_comp, Subtype.range_coe, Finset.coe_image]
      rfl
    rw [← heq] at h
    exact h
  have hint' : ∀ s ∈ T', ∀ t ∈ T', convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t) := by
    intro u hu w hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.coe_image, Finset.coe_image, hhull, hhull, ← image_inter L.injective,
      ← image_inter L.injective, hhull]
    exact image_mono (hint s hs t ht)
  have hU : (⋃ t ∈ T', convexHull ℝ (t : Set Space3)) = L '' ⋃ t ∈ T, convexHull ℝ (t : Set Space3)
      := by
    rw [image_iUnion₂, hT', Finset.set_biUnion_finset_image]
    simp only [Finset.coe_image, hhull]
  have hvert : vertices T' = (vertices T).image L := by
    ext a
    simp only [mem_vertices, hT', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, ha⟩
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
      exact ⟨b, ⟨t, ht, hb'⟩, rfl⟩
    · rintro ⟨b, ⟨t, ht, hb'⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, Finset.mem_image.2 ⟨b, hb', rfl⟩⟩
  have hheight : InjOn (fun x : Space3 => x 2) (vertices T' : Set Space3) := by
    rw [hvert, Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hL hx hy h]
  have hb' : boundary T' = ∅ := by rw [hT', boundary_image hr, hb, Finset.image_empty]
  obtain ⟨D, P, Y, Y', facet, hsize, hP, hdisj, hfar, hY, hbody⟩ :=
    exists_roundedLayering hind' hint' (hS.image hr) hb' (Finset.image_nonempty.2 hc.1) hheight
  obtain ⟨h, hh, hhb, himg⟩ :=
    exists_homeomorph_roundVertices hind' hint' (hS.image hr) hb' hP hdisj hfar hY
  rw [← hbody] at himg
  obtain ⟨e⟩ := nonempty_homeomorph_triangles hind' hint' (hS.image hr) hb' (hc.image hr)
    ((eulerChar_image hr).trans hchi)
  have hD := D.isStandardSphere_fullSpan
    ⟨((Homeomorph.setCongr himg.symm).trans (h.image _).symm).trans e⟩
  refine IsStandardSphere.of_linearIsometry L (hU ▸ ?_)
  refine ((himg ▸ hD).of_image hh hhb).mono ?_
  have hcard : T'.card ≤ T.card := Finset.card_image_le
  refine rounding_mul_descent_le (iteratedExp_mono_right 5 (by omega)) ?_
    (hsize.trans (Nat.pow_le_pow_left (by omega) 12))
  have hV : (vertices T').card ≤ T'.card * 3 := by
    refine le_trans (Finset.card_le_card fun a ha => ?_)
      (Finset.card_biUnion_le_card_mul T' id 3 fun t ht => ((hS.image hr).card_eq t ht).le)
    obtain ⟨t, ht, hat⟩ := mem_vertices.1 ha
    exact Finset.mem_biUnion.2 ⟨t, ht, hat⟩
  omega

end LowDimensionalTopology.Tower
