/-
The genus of the double of a bordered Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Topology.LineOrCircle

/-!
# The genus of the double

The double of a compact bordered Riemann surface consists of two copies of the surface that meet in
circles, so its Euler characteristic is twice that of the surface.  This gives the dimension of its
space of holomorphic forms.

## Main results

* `BareCurves.eulerCharacteristic_boundary`: the boundary has Euler characteristic zero.
* `BareCurves.finrank_holomorphicOneForms_eq`: the genus of the double.
-/

open AlgebraicTopology Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- A compact connected curve is a circle. -/
theorem nonempty_homeomorph_circle (C : Type*) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] : Nonempty (C ≃ₜ Circle) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) C
  refine (OpenArc.nonempty_homeomorph_real_or_circle fun x => ?_).resolve_left fun ⟨e⟩ =>
    not_compactSpace_iff.2 inferInstance e.compactSpace
  let φ := chartAt (EuclideanSpace ℝ (Fin 1)) x
  obtain ⟨r, hr, hφ⟩ := Metric.isOpen_iff.1 φ.open_target _ (mem_chart_target _ x)
  let l : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)
  let b := OpenPartialHomeomorph.univBall (φ x) r
  have hb (v) : b v ∈ φ.target := hφ <| by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source (by simp [b])
  refine ⟨(b.trans φ.symm) ∘ l, ((b.trans φ.symm).isOpenEmbedding
    (eq_univ_of_forall fun v => ⟨by simp [b], hb v⟩)).comp l.toHomeomorph.isOpenEmbedding,
      l.symm 0, by simp [b, φ]⟩

variable {S D : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] [TopologicalSpace D] [ChartedSpace ℂ D]
  [RiemannSurface D] [CompactSpace D]

variable (S) in
/-- The boundary of a compact surface consists of circles, so its Euler characteristic is zero. -/
theorem eulerCharacteristic_boundary :
    (∃ N, IsHomologyFinite ((𝓡∂ 2).boundary S) N) ∧
      eulerCharacteristic ((𝓡∂ 2).boundary S) = 0 := by
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have := Fintype.ofFinite (ConnectedComponents ((𝓡∂ 2).boundary S))
  have hcircle (c : ConnectedComponents ((𝓡∂ 2).boundary S)) :
      Nonempty (Circle × PUnit.{1} ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {c})) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    let U : TopologicalSpace.Opens ((𝓡∂ 2).boundary S) :=
      ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨e⟩ := nonempty_homeomorph_circle U
    exact ⟨(Homeomorph.prodPUnit Circle).trans e.symm⟩
  obtain ⟨h₁, h₂⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  refine ⟨exists_isHomologyFinite_of_compactSpace (𝓡 1) _, ?_⟩
  rw [eulerCharacteristic_eq_sum_components fun c => h₁.of_homeomorph (hcircle c).some]
  exact Finset.sum_eq_zero fun c _ => by
    rw [← eulerCharacteristic_eq_of_homeomorph (hcircle c).some, h₂]

variable (D) in
/-- The Euler characteristic of a compact Riemann surface. -/
theorem eulerCharacteristic_eq_sub_finrank :
    eulerCharacteristic D = 2 * Nat.card (ConnectedComponents D) -
      2 * finrank ℂ (RiemannSurface.holomorphicOneForms D) := by
  have := ChartedSpace.locallyConnectedSpace ℂ D
  have := Fintype.ofFinite (ConnectedComponents D)
  obtain ⟨g, hg, -, hr⟩ := StableMappingClass.Moduli.exists_types_of_components D
  have h (K : ConnectedComponents D) :
      (∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {K}) N) ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {K}) = 2 - 2 * g K - (0 : ℕ) :=
    (hg K).eulerCharacteristic_eq_of_compact
  choose N hN using fun K => (h K).1
  rw [← StableMappingClass.Moduli.two_mul_finrank_holomorphicOneForms,
    finsum_eq_sum_of_fintype] at hr
  rw [eulerCharacteristic_eq_sum_components fun K =>
      (hN K).mono (Finset.le_sup (Finset.mem_univ K)), Finset.sum_congr rfl fun K _ => (h K).2,
    Nat.eq_of_mul_eq_mul_left two_pos hr]
  simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]

variable {τ : D → D} {ι : S → D}

omit [CompactSpace D] in
/-- The double is twice the surface. -/
theorem eulerCharacteristic_eq_two_mul (hτ : IsRealStructure τ) (hι : IsHalf τ ι) :
    eulerCharacteristic D = 2 * eulerCharacteristic S := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  obtain ⟨c, hc, hci, hc0, -⟩ := Manifold.exists_collar_boundary (F := S)
  have hco := hc.isLocalHomeomorph.isOpenEmbedding_of_injective hci
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S
  obtain ⟨⟨N', hN'⟩, h0⟩ := eulerCharacteristic_boundary S
  have hfix (b : (𝓡∂ 2).boundary S) : τ (ι b) = ι b := (hι.mem_boundary_iff b).1 b.2
  have h := eulerCharacteristic_add_of_collars hco hco (j₁ := ι) (j₂ := τ ∘ ι)
    hι.isClosedEmbedding.continuous (hτ.continuous.comp hι.isClosedEmbedding.continuous)
    hι.isClosedEmbedding.injective (hτ.involutive.injective.comp hι.isClosedEmbedding.injective)
    (eq_univ_of_forall fun x => (hι.mem_or_mem x).imp_right fun ⟨s, hs⟩ =>
      ⟨s, (congrArg τ hs).trans (hτ.involutive x)⟩)
    (fun a b => ⟨fun hab => ?_, ?_⟩) hN hN hN'
  · rw [h0, add_zero] at h
    rw [h, two_mul]
  · have hb := hι.apply_eq b ⟨a, hab⟩
    obtain rfl := hι.isClosedEmbedding.injective (hab.trans hb)
    have hca := hc0 ⟨a, (hι.mem_boundary_iff a).2 hb⟩
    exact ⟨_, hca.symm, hca.symm⟩
  · rintro ⟨y, rfl, rfl⟩
    rw [Function.comp_apply, hc0, hfix]

/-- **The genus of the double.** -/
theorem finrank_holomorphicOneForms_eq (hτ : IsRealStructure τ) (hι : IsHalf τ ι) :
    (finrank ℂ (RiemannSurface.holomorphicOneForms D) : ℤ) =
        Nat.card (ConnectedComponents D) - eulerCharacteristic S ∧
      Nat.card (ConnectedComponents D) ≤ 2 * Nat.card (ConnectedComponents S) := by
  constructor
  · have h := eulerCharacteristic_eq_two_mul hτ hι
    rw [eulerCharacteristic_eq_sub_finrank] at h
    omega
  · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    have hc := hι.isClosedEmbedding.continuous
    have hs : Function.Surjective fun p : Bool × ConnectedComponents S =>
        bif p.1 then hc.connectedComponentsMap p.2 else
          (hτ.continuous.comp hc).connectedComponentsMap p.2 := fun K => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨s, rfl⟩ | ⟨s, hs⟩ := hι.mem_or_mem x
      · exact ⟨(true, s), rfl⟩
      · exact ⟨(false, s), congrArg ConnectedComponents.mk ((congrArg τ hs).trans
          (hτ.involutive x))⟩
    have := Nat.card_le_card_of_surjective _ hs
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this

end BareCurves
