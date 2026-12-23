/-
The orientation of a manifold given by a cycle.
-/
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.OrientationPush

/-!
# The orientation of a manifold given by a cycle

A cycle of a manifold which represents the local orientation class of some chart at the points
of a dense set does so at every point, so its local classes are an orientation.

## Main results

* `AlgebraicTopology.isOrientation_of_cycle`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}

/-- **The local classes of a cycle are an orientation** if at the points of a dense set they are
orientation classes of charts. -/
theorem isOrientation_of_cycle (hn : n ≠ 0)
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {z : singularChain M n} (hz : singularChainBoundary M n z = 0) {D : Set M} (hD : Dense D)
    (hloc : ∀ x ∈ D, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ IsOrientationCycleAt (⇑e) z x) :
    IsOrientation fun c x => HomologousRel {x}ᶜ z c := by
  intro x
  obtain ⟨e, hx⟩ := hchart x
  obtain ⟨N, hN, hNe, z₀, -, hz₀⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  obtain ⟨k, hk⟩ := (hz₀ x (mem_of_mem_nhds hN)).1.exists_homologousRel_zsmul hn z
    (by rw [hz]; exact zero_mem _)
  set V := interior N ∩ {y | HomologousRel {y}ᶜ z (k • z₀)} with hVdef
  have hV : IsOpen V := isOpen_interior.inter (isOpen_setOf_homologousRel_compl_singleton z _)
  have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.2 hN, hk⟩
  have hVN : ∀ {y}, y ∈ V → y ∈ N := fun hy => interior_subset hy.1
  -- the multiple is a sign
  obtain ⟨y, hyV, hyD⟩ := hD.inter_open_nonempty V hV ⟨x, hxV⟩
  obtain ⟨e', hye', hze'⟩ := hloc y hyD
  set u := chartOrientationSign e' e y
  have h1 := (isOrientationCycleAt_iff_chartOrientationSign_smul hn hye' (hNe (hVN hyV)) z).1 hze'
  have h2 := (((hz₀ y (hVN hyV)).1.homologousRel h1).trans (hyV.2.zsmul (u : ℤ))).sub_zero
  have h3 : (u : ℤ) • k • z₀ - z₀ = ((u : ℤ) * k - 1) • z₀ := by
    rw [sub_smul, one_smul, mul_smul]
  rw [h3] at h2
  have hk1 : (u : ℤ) * k = 1 := by
    have := (hz₀ y (hVN hyV)).1.eq_zero_of_homologousRel_zsmul hn h2
    omega
  -- the chart, reflected for a negative sign
  have hchoice : ∃ e₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e₁.source ∧
      e₁.source ⊆ e.source ∧ ∀ y ∈ V, y ∈ e₁.source → IsOrientationCycleAt (⇑e₁) (k • z₀) y := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans hk1) with rfl | rfl
    · exact ⟨e, hx, subset_rfl, fun y hy _ => by simpa using (hz₀ y (hVN hy)).1⟩
    · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
      refine ⟨e.transHomeomorph R.toHomeomorph, hx, subset_rfl, fun y hy _ =>
        (isOrientationCycleAt_transHomeomorph_iff_neg (e := e) hRR hdet (hNe (hVN hy)) _).2 ?_⟩
      simpa using (hz₀ y (hVN hy)).1
  obtain ⟨e₁, hx₁, -, he₁⟩ := hchoice
  refine ⟨e₁.restrOpen V hV, ⟨hx₁, hxV⟩, fun y hy c => ?_⟩
  have hy' : y ∈ e₁.source ∧ y ∈ V := hy
  have hzy : IsOrientationCycleAt (⇑e₁) z y := (he₁ y hy'.2 hy'.1).of_homologousRel hy'.2.2.symm
  show HomologousRel {y}ᶜ z c ↔ IsOrientationCycleAt (⇑(e₁.restrOpen V hV)) c y
  exact ⟨fun h => hzy.of_homologousRel h, fun h => hzy.homologousRel h⟩

end AlgebraicTopology
