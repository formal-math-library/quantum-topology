/-
The winding about a divisor under a map of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DivisorAvoid

/-!
# Windings under a map of surfaces

A map `f` of surfaces that takes only `q` to `q'` and preserves the orientation at `q` in the
charts at these points gives, with finitely many constant points other than `q'` added, a map of the symmetric
products.  It keeps the winding of a disc about the divisor: after a homotopy relative to the
circle the disc is transverse to the divisor of `q`, and then the image crosses that of `q'` at
the same times with the same signs.  So in a stabilisation the multiplicities can be read after
the torus is collapsed to a point.

## Main results

* `FloerAnalysis.Stab.hasMultiplicity_comp_of_hasFDerivAt`: transverse discs; and
  `FloerAnalysis.Stab.hasMultiplicity_comp` for the identity in the charts.
* `FloerAnalysis.Stab.hasWindingAt_comp_of_hasFDerivAt`, `FloerAnalysis.Stab.hasWindingAt_comp`:
  all discs whose boundary misses the divisor.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d d' : ℕ}

open Classical in
/-- A point is one entry of an ordered tuple exactly when it has count one among its points. -/
theorem existsUnique_entry_iff_count {p : Fin d → S} {q : S} :
    (∃! k, p k = q) ↔ (points (SymmetricProductSpace.mk p)).count q = 1 := by
  rw [points_mk, ← Fin.univ_val_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk, huniq⟩
    exact ⟨k, Finset.ext fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq j h.symm, fun h => h ▸ hk.symm⟩⟩
  · rintro ⟨k, hk⟩
    have h : ∀ j, q = p j ↔ j = k := fun j => by simpa using Finset.ext_iff.1 hk j
    exact ⟨k, ((h k).2 rfl).symm, fun j hj => (h j).1 hj.symm⟩

/-- A point is an entry of a representative exactly when it is a point of the tuple. -/
theorem exists_rep_iff {x : SymmetricProductSpace S d} {a : S} :
    (∃ p, SymmetricProductSpace.mk p = x ∧ ∃ k, p k = a) ↔ a ∈ points x := by
  refine ⟨fun ⟨p, hp, k, hk⟩ => hp ▸ mem_points_mk.2 ⟨k, hk⟩, fun ha => ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact ⟨p, rfl, mem_points_mk.1 ha⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {f : S → S'} {F : C(SymmetricProductSpace S d, SymmetricProductSpace S' d')} {R : Multiset S'}
  (hF : ∀ x, points (F x) = R + (points x).map f) {q : S} {q' : S'} (hR : q' ∉ R)
  (hq : ∀ a, f a = q' ↔ a = q)
include hF hR hq

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] in
/-- The image meets the divisor of `q'` exactly where the tuple meets that of `q`. -/
theorem mem_points_comp_iff (x : SymmetricProductSpace S d) :
    q' ∈ points (F x) ↔ q ∈ points x := by
  simp [hF, hR, hq]

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- **Transverse discs**: the image of a disc of multiplicity `n` at `q` has it at `q'`, when in
the charts at these points the map has a derivative of positive determinant. -/
theorem hasMultiplicity_comp_of_hasFDerivAt (hc : ContinuousAt f q) {φ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ}
    (hφ : HasFDerivAt φ A (chartAt ℂ q q)) (hA : 0 < A.det)
    (hchart : ∀ᶠ a in 𝓝 q, chartAt ℂ q' (f a) = φ (chartAt ℂ q a))
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk q v n) :
    HasMultiplicity SymmetricProductSpace.mk q' (F.comp v) n := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  have hext : ∀ z, diskExtension (F.comp v) z = F (diskExtension v z) := fun z => by
    simp only [diskExtension]
    split_ifs <;> rfl
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, rfl⟩
  · rw [exists_rep_iff, hext, mem_points_comp_iff hF hR hq, ← exists_rep_iff]
    exact hZ z hz
  obtain ⟨hz₁, hone, r, L, hr0, hrc, hev, hL, hε, hdet⟩ := hcr z₀ hz₀
  refine ⟨hz₁, fun p hp => ?_, f ∘ r, A.comp L, by rw [Function.comp_apply, hr0, hq], ?_, ?_, ?_,
    hε, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := mk_surjective (diskExtension v z₀)
    rw [existsUnique_entry_iff_count, hp, hext, hF, Multiset.count_add,
      Multiset.count_eq_zero_of_notMem hR, zero_add, ← hp₀, ← (existsUnique_entry_iff_count).1
        (hone p₀ hp₀), Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.count]
    exact Multiset.countP_congr rfl fun a _ => by
      simpa only [eq_comm] using propext (hq a)
  · exact (hr0.symm ▸ hc).comp hrc
  · filter_upwards [hev] with z hz
    rw [exists_rep_iff, hext, hF]
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem f (exists_rep_iff.1 hz)))
  · have hφ' : HasFDerivAt φ A ((fun z => chartAt ℂ q (r z)) z₀) := by
      simp only [hr0]; exact hφ
    refine (hφ'.comp z₀ hL).congr_of_eventuallyEq ?_
    filter_upwards [(hr0 ▸ hrc.tendsto).eventually hchart] with z hz using hz
  · rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      mul_left_comm]
    exact mul_pos hA hdet

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- Transverse discs, for a map that is the identity in the charts. -/
theorem hasMultiplicity_comp (hc : ContinuousAt f q)
    (hchart : ∀ᶠ a in 𝓝 q, chartAt ℂ q' (f a) = chartAt ℂ q a)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk q v n) :
    HasMultiplicity SymmetricProductSpace.mk q' (F.comp v) n :=
  hasMultiplicity_comp_of_hasFDerivAt hF hR hq hc (hasFDerivAt_id _)
    (by simp [ContinuousLinearMap.det]) (φ := id) hchart h

/-- **The winding is kept**: the image of a disc whose boundary misses the divisor of `q` winds
about that of `q'` as often as the disc about that of `q`. -/
theorem hasWindingAt_comp_of_hasFDerivAt (hc : ContinuousAt f q) {φ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ}
    (hφ : HasFDerivAt φ A (chartAt ℂ q q)) (hA : 0 < A.det)
    (hchart : ∀ᶠ a in 𝓝 q, chartAt ℂ q' (f a) = φ (chartAt ℂ q a))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (u z)) {n : ℤ}
    (hn : HasWindingAt q u n) : HasWindingAt q' (F.comp u) n := by
  classical
  obtain ⟨v, hv, m, hm⟩ := CLS.exists_homotopicRel_hasMultiplicity u hu
  obtain rfl : n = m := (hn.of_homotopicRel hv hu).unique
    (hasDiscWinding_of_hasMultiplicity isQuotientMap_mk mk_fibres hm)
  refine HasWindingAt.of_homotopicRel (hv.comp_continuousMap F).symm (fun z hz hmem => ?_)
    (hasDiscWinding_of_hasMultiplicity isQuotientMap_mk mk_fibres
      (hasMultiplicity_comp_of_hasFDerivAt hF hR hq hc hφ hA hchart hm))
  obtain ⟨H⟩ := hv
  rw [ContinuousMap.comp_apply, mem_points_comp_iff hF hR hq, ← H.fst_eq_snd hz] at hmem
  exact hu z hz hmem

/-- The winding is kept by a map that is the identity in the charts. -/
theorem hasWindingAt_comp (hc : ContinuousAt f q)
    (hchart : ∀ᶠ a in 𝓝 q, chartAt ℂ q' (f a) = chartAt ℂ q a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (u z)) {n : ℤ}
    (hn : HasWindingAt q u n) : HasWindingAt q' (F.comp u) n :=
  hasWindingAt_comp_of_hasFDerivAt hF hR hq hc (hasFDerivAt_id _)
    (by simp [ContinuousLinearMap.det]) (φ := id) hchart hu hn

end FloerAnalysis.Stab
