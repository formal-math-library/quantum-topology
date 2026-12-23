/-
The indices of periodic classes of a finger system and the defects along classes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.IND.PeriodicMeasures
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.ClassDomains
import Canon.Lemmas.Sutured.NotTaut.DefectMeasure
import Canon.Lemmas.Sutured.NotTaut.PieceEulerMeasure

/-!
# Indices and defects in a finger system

A class of discs of a finger system lives, with the closed pieces and the fingers, in a capping.
There the index formula reads the index of a class from a generator to itself off its combination
of the piece domains, and a piece domain, being periodic, has the same point measure at the two
ends of a class, so the defects agree along classes.  With one circle of each kind there is at
most one piece, whose defect is negative, hence minus two.

## Main results

* `FarFloer.SuturedNotTaut.pointMeasure_extend_dom`: the point measure of a piece domain.
* `FarFloer.SuturedNotTaut.index_eq_sum_pieceIndex`: the index of a periodic class.
* `FarFloer.SuturedNotTaut.defect_eq`: the defects agree along classes.
-/

noncomputable section

open Set Metric
open HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet IsPeriodicDomain)
open scoped Manifold ContDiff

namespace FarFloer.SuturedNotTaut

section Linear

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The point measure is linear in the domain. -/
theorem pointMeasure_sum_mul (a b : Fin d → Set S) {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (g : ι → S → ℤ) (x : SymmetricProductSpace S d) :
    pointMeasure a b (fun p => ∑ i ∈ s, m i * g i p) x =
      ∑ i ∈ s, (m i : ℚ) * pointMeasure a b (g i) x := by
  have hat : ∀ p, pointMeasureAt a b (fun p => ∑ i ∈ s, m i * g i p) p =
      ∑ i ∈ s, (m i : ℚ) * pointMeasureAt a b (g i) p := by
    intro p
    unfold pointMeasureAt
    split_ifs with hp
    · simp only [Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]
    · simp
  unfold pointMeasure
  rw [funext hat, Multiset.sum_map_sum]
  exact Finset.sum_congr rfl fun i _ => Multiset.sum_map_mul_left

end Linear

section Capped

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu) [Nonempty E.Surface]

/-- A capping around the fingers, the pieces and a given compact set. -/
theorem exists_capping_hull {L : Set E.Surface} (hL : IsCompact L) :
    ∃ (K : Set E.Surface) (_ : E.Capping K), F.hull ⊆ K ∧ L ⊆ K := by
  obtain ⟨Cp⟩ := E.exists_capping (F.isCompact_hull.union hL)
  exact ⟨_, Cp, subset_union_left, subset_union_right⟩

variable {K : Set E.Surface} (Cp : E.Capping K)

omit [Nonempty E.Surface] in
include Cp in
/-- A split function is constant on every region. -/
theorem isRegionConstant_of_isSplit {f : Cp.Closed → ℤ}
    (h : IsSplit (circleSet Cp.lower) (circleSet Cp.upper) f) :
    ∀ x ∈ offCurves (range ∘ Cp.lower) (range ∘ Cp.upper),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ Cp.lower) (range ∘ Cp.upper)) x,
        f y = f x := fun _ hx _ hy =>
  eq_of_continuousOn_of_isPreconnected h.continuousOn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hy (mem_connectedComponentIn hx)

omit [Nonempty E.Surface] in
/-- A piece domain is constant on every region. -/
theorem isRegionConstant_dom (D : Fin F.count) :
    ∀ x ∈ offCurves (range ∘ E.lower) (range ∘ E.upper),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ E.lower) (range ∘ E.upper)) x,
        F.dom D y = F.dom D x := fun _ hx _ hy =>
  eq_of_continuousOn_of_isPreconnected (F.isSplit_dom D).continuousOn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hy
    (mem_connectedComponentIn hx)

variable (hK : F.hull ⊆ K)
include hK

omit [Nonempty E.Surface] in
/-- The extension of a piece domain splits along the circles of the capped surface. -/
theorem isSplit_extend_dom (D : Fin F.count) :
    IsSplit (circleSet Cp.lower) (circleSet Cp.upper) (Cp.extend (F.dom D)) := by
  set L : Set E.Surface := closure (F.piece D) ∪ ⋃ C, F.chart C '' closedFingerStrip
  have hLc : IsCompact L :=
    (F.isCompact_closure_piece D).union (isCompact_iUnion F.isCompact_closedStrip)
  have hclP : closure (F.piece D) ⊆ Cp.map.source := fun x hx =>
    Cp.subset_source (hK (Or.inl (Or.inl (mem_iUnion.2 ⟨D, hx⟩))))
  have hLs : L ⊆ Cp.map.source := union_subset hclP (iUnion_subset fun C =>
    (image_mono (closedFingerStrip_subset_squeezeCore.trans squeezeCore_subset)).trans
      (F.image_squeezeBox_subset Cp hK C))
  have hf0 : ∀ x ∉ L, F.dom D x = 0 := fun x hx => by
    rw [F.dom_eq_indicator D fun C h => hx (Or.inr
        (mem_iUnion.2 ⟨C, image_mono fingerStrip_subset h⟩)),
      indicator_of_notMem fun h => hx (Or.inl (subset_closure h))]
  have h := Cp.isSplit_extend (iUnion_subset Cp.lower_mem_source)
    (iUnion_subset Cp.upper_mem_source) hLc hLs hf0 (F.isSplit_dom D)
  have e₁ : circleSet Cp.lower = Cp.map '' circleSet E.lower := by
    simp [circleSet, BalancedDiagram.Capping.lower, range_comp, image_iUnion]
  have e₂ : circleSet Cp.upper = Cp.map '' circleSet E.upper := by
    simp [circleSet, BalancedDiagram.Capping.upper, range_comp, image_iUnion]
  rw [e₁, e₂]
  exact h

omit [Nonempty E.Surface] in
/-- **The point measure of a piece domain** at a generator of the capped surface. -/
theorem pointMeasure_extend_dom (D : Fin F.count) (x : E.Generator) :
    2 * pointMeasure (range ∘ Cp.lower) (range ∘ Cp.upper) (Cp.extend (F.dom D))
        (Cp.generatorEquiv x).1 =
      ((pieceEnds E.lower F.source Pl Pu (F.piece D) + F.defect x.1 D : ℤ) : ℚ) := by
  rw [← F.two_mul_pointMeasure_dom D x.2]
  congr 1
  obtain ⟨q, hq, hqx⟩ := x.2.1
  rw [Cp.coe_generatorEquiv, ← hqx]
  change pointMeasure _ _ _ (SymmetricProductSpace.map Cp.map (SymmetricProductSpace.mk q)) = _
  rw [SymmetricProductSpace.map_mk, IND.pointMeasure_mk, IND.pointMeasure_mk]
  exact Finset.sum_congr rfl fun k _ => Cp.pointMeasureAt_extend (isRegionConstant_dom F D)
    (isRegionConstant_of_isSplit Cp (isSplit_extend_dom F Cp hK D)) (Cp.lower_mem_source k (hq k))

end Capped

section Classes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu) [Nonempty E.Surface]

/-- **The index of a periodic class** is that of its combination of the piece domains. -/
theorem index_eq_sum_pieceIndex {x : E.Generator} {f : E.Surface → ℤ} {μ : ℤ}
    (hf : E.IsClassDomain x x f μ) (m : Fin F.count → ℤ)
    (hm : ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) :
    μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C := by
  obtain ⟨φ, hφ, hμ, -⟩ := hf
  obtain ⟨u, hu, rfl, hμu⟩ := hμ
  obtain ⟨L, hL, huL⟩ := BalancedDiagram.exists_compact_points u
  obtain ⟨K, Cp, hK, hLK⟩ := exists_capping_hull F hL
  obtain ⟨ψ, g, hμ', hg, hgf⟩ := Cp.exists_class_image hu
    (fun z p hp => Cp.subset_source (hLK (huL z p hp))) hμu hφ
  -- the domain on the closed surface
  have hsum : EqOn g (fun q => ∑ C, m C * Cp.extend (F.dom C) q)
      (offCurves (range ∘ Cp.lower) (range ∘ Cp.upper)) := by
    intro q hq
    rw [hgf q hq]
    change Cp.extend f q = ∑ C, m C * Cp.extend (F.dom C) q
    by_cases hqt : q ∈ Cp.map.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ Cp.map.source, Cp.map p = q :=
        ⟨_, Cp.map.map_target hqt, Cp.map.right_inv hqt⟩
      simp only [Cp.extend_map _ hp]
      exact hm p ((Sheet.mem_offCurves_iff Cp.carriesCurves hp).2 hq)
    · simp [Cp.extend_of_notMem _ hqt]
  have hsa : ∀ {c : Fin E.size → Circle → Cp.Closed},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) → ∀ k,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun hc k => by
    have := SmoothEmbedding.isManifold_real Cp.Closed
    exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : Cp.Closed → Cp.Closed)) Topology.IsEmbedding.id contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) (hc k)).1
  have hab : CurveFamily.Crosses Cp.lower Cp.upper := fun i j s t h => Cp.transverse i j s t h
  have ha := Cp.isCurveFamily_lower'
  have hb := Cp.isCurveFamily_upper'
  obtain ⟨σ, Z, sgn, ψ', hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hcorner⟩ :=
    RegionIndex.exists_quarticSection ha hb hab (hsa Cp.lower_isSmoothEmbedding)
      (hsa Cp.upper_isSmoothEmbedding)
  have hZ := IND.zeros_subset_offCurves ha hb hzero hσa hσb
  have hidx := IND.index_eq_sum_of_section ha hb hab hσ hzero hsgn hσa
    (fun k => hψ.comp (hb.continuous k)) hσb hψX (Cp.generatorEquiv x).2 (Cp.generatorEquiv x).2
    hμ' hg
  have hpm := (pointMeasure_congr hsum (Cp.generatorEquiv x).1).trans
    (pointMeasure_sum_mul _ _ Finset.univ m (fun C => Cp.extend (F.dom C)) _)
  have hZsum : ((∑ q ∈ Z, sgn q * g q : ℤ) : ℚ) =
      ∑ C, (m C : ℚ) * ((∑ q ∈ Z, sgn q * Cp.extend (F.dom C) q : ℤ) : ℚ) := by
    rw [Finset.sum_congr rfl fun q hq => congrArg (sgn q * ·) (hsum (hZ hq))]
    simp only [Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun q _ => by ring
  have hdom : ∀ C, ((∑ q ∈ Z, sgn q * Cp.extend (F.dom C) q : ℤ) : ℚ) =
      4 * (AlgebraicTopology.eulerCharacteristic ↥(F.piece C) : ℚ) := fun C => by
    rw [IND.sum_mul_eq_four_mul_eulerMeasure ?_ hZ hcorner,
      F.eulerMeasure_extend_dom Cp hK C]
    rintro R ⟨q, -, rfl⟩ s hs
    rw [regionValue, dif_pos ⟨s, hs⟩]
    exact eq_of_continuousOn_of_isPreconnected (isSplit_extend_dom F Cp hK C).continuousOn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hs
      (Set.Nonempty.some_mem _)
  rw [hpm, hZsum] at hidx
  have key : (μ : ℚ) = ((∑ C, m C * F.pieceIndex (x : E.SymProduct) C : ℤ) : ℚ) := by
    rw [hidx]
    simp only [hdom, Int.cast_sum]
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    have h2 := pointMeasure_extend_dom F Cp hK C x
    rw [FingerSystem.pieceIndex]
    push_cast at h2 ⊢
    linear_combination (m C : ℚ) * h2
  exact_mod_cast key

omit [Nonempty E.Surface] in
/-- With one circle of each kind the defect at a piece is minus two. -/
theorem defect_eq_neg_two (h1 : E.size = 1) {x : E.SymProduct}
    (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper)) (C : Fin F.count) :
    F.defect x C = -2 := by
  classical
  have hC : ∀ D, D = C := fun D => F.arc_injective (Fin.ext (by omega))
  have hsum := F.sum_defect_neg hx
  rw [Fintype.sum_eq_single C fun D hD => absurd (hC D) hD] at hsum
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  have hdef : F.defect (SymmetricProductSpace.mk p) C = ∑ k, F.defectAt C (p k) := by
    rw [FingerSystem.defect, SymmetricProductSpace.points_mk]
    simp [Finset.sum, Function.comp_def]
  have hbound : ∀ q, F.defectAt C q = -2 ∨ 0 ≤ F.defectAt C q := fun q => by
    simp only [FingerSystem.defectAt, indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have h0 : ∀ k : Fin E.size, k = ⟨0, by omega⟩ := fun k => Fin.ext (by omega)
  rw [hdef, Fintype.sum_eq_single (⟨0, by omega⟩ : Fin E.size) fun k hk => absurd (h0 k) hk]
    at hsum ⊢
  exact (hbound _).resolve_right fun h => absurd hsum (not_lt.2 h)

/-- **The defects agree along classes.** -/
theorem defect_eq {x y : E.Generator} {f : E.Surface → ℤ} {μ : ℤ}
    (hf : E.IsClassDomain x y f μ) (D : Fin F.count) :
    F.defect (x : E.SymProduct) D = F.defect (y : E.SymProduct) D := by
  by_cases hd : 2 ≤ E.size
  swap
  · have h1 : E.size = 1 := by have := (F.arc D).isLt; omega
    rw [defect_eq_neg_two F h1 x.2, defect_eq_neg_two F h1 y.2]
  obtain ⟨φ, hφ, hμ, -⟩ := hf
  obtain ⟨u, hu, rfl, hμu⟩ := hμ
  obtain ⟨L, hL, huL⟩ := BalancedDiagram.exists_compact_points u
  obtain ⟨K, Cp, hK, hLK⟩ := exists_capping_hull F hL
  obtain ⟨ψ, -, -, -, -⟩ := Cp.exists_class_image hu
    (fun z p hp => Cp.subset_source (hLK (huL z p hp))) hμu hφ
  have hper : IsPeriodicDomain univ (circleSet Cp.lower) (circleSet Cp.upper) ∅
      (Cp.extend (F.dom D)) :=
    isPeriodicDomain_of_isSplit (isSplit_extend_dom F Cp hK D) fun y hy => absurd hy id
  have hsa : ∀ {c : Fin E.size → Circle → Cp.Closed},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) → ∀ k,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun hc k => by
    have := SmoothEmbedding.isManifold_real Cp.Closed
    exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : Cp.Closed → Cp.Closed)) Topology.IsEmbedding.id contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) (hc k)).1
  have heq := pointMeasure_eq_of_isPeriodicDomain Cp.isCurveFamily_lower' Cp.isCurveFamily_upper'
    (fun i j s t h => Cp.transverse i j s t h) (hsa Cp.lower_isSmoothEmbedding)
    (hsa Cp.upper_isSmoothEmbedding) (Cp.generatorEquiv x).2 (Cp.generatorEquiv y).2 hd ψ hper
  have hx := pointMeasure_extend_dom F Cp hK D x
  rw [heq, pointMeasure_extend_dom F Cp hK D y] at hx
  have hcast : (F.defect (y : E.SymProduct) D : ℚ) = F.defect (x : E.SymProduct) D := by
    push_cast at hx
    linarith
  exact_mod_cast hcast.symm

end Classes

end FarFloer.SuturedNotTaut

end
