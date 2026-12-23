import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition

/-!
# Neighbourhoods compact over compact sets of the base

A set which is compact over the compact subsets of an open set of a finite-dimensional space has,
inside any neighbourhood, a neighbourhood with the same property, and so two nested ones: the
closure over the open set of the smaller one lies in the interior of the larger.  So the members
of a family over the box of times and parameters have the neighbourhoods which smoothing asks.

## Main results

* `CobordismSingularities.Excision.exists_properNhd`
* `CobordismSingularities.Excision.exists_nested_properNhds`
-/

open Set Filter HigherBord
open scoped Topology

namespace CobordismSingularities.Excision

variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : X → Y} {B : Set Y}
  {S W : Set X}

/-- A set compact over compact subsets of an open set has inside a neighbourhood one with the
same property, closed over the open set. -/
theorem exists_properNhd (hf : Continuous f) (hB : IsOpen B) (hSB : S ⊆ f ⁻¹' B)
    (hS : ∀ K ⊆ B, IsCompact K → IsCompact (S ∩ f ⁻¹' K)) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∃ N : Set X, N ⊆ W ∧ S ⊆ interior N ∧ (∀ K ⊆ B, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) ∧
      ∀ x ∈ closure N, f x ∈ B → x ∈ N := by
  classical
  have := FiniteDimensional.proper ℝ Y
  have hbox : ∀ p : B, ∃ r > 0, Metric.closedBall (p : Y) r ⊆ B := fun p ↦
    Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds p.2)
  choose r hr hrB using hbox
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hB (fun p : B ↦ Metric.ball (p : Y) (r p))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  -- a locally finite cover by open sets with compact closures
  let O : B → Set Y := fun p ↦ B ∩ ρ p ⁻¹' Ioi 0
  have hO : ∀ p, IsOpen (O p) := fun p ↦
    (hρ.contDiffOn p).continuousOn.isOpen_inter_preimage hB isOpen_Ioi
  have hOball : ∀ p, closure (O p) ⊆ Metric.closedBall (p : Y) (r p) := fun p ↦
    closure_minimal (fun x hx ↦ by
      obtain ⟨t, M, -, hxM, -, hMU, hy⟩ := hρ.exists_finset x hx.1
      by_cases hp : p ∈ t
      · exact Metric.ball_subset_closedBall (hMU p hp hxM)
      · exact absurd ((hy x hxM).1 p hp) (ne_of_gt hx.2)) Metric.isClosed_closedBall
  have hOc : ∀ p, IsCompact (closure (O p)) := fun p ↦
    (ProperSpace.isCompact_closedBall (p : Y) (r p)).of_isClosed_subset isClosed_closure (hOball p)
  choose M hM hSM hMW using fun p : B ↦ exists_compact_between
    (hS (closure (O p)) ((hOball p).trans (hrB p)) (hOc p)) hW (inter_subset_left.trans hSW)
  let N : Set X := ⋃ p, M p ∩ f ⁻¹' closure (O p)
  have hprop : ∀ K ⊆ B, IsCompact K → IsCompact (N ∩ f ⁻¹' K) := by
    intro K hKB hK
    obtain ⟨P, hP⟩ : ∃ P : Finset B, ∀ y ∈ K, ∀ p ∉ P, y ∉ closure (O p) := by
      refine hK.induction_on ⟨∅, fun _ h ↦ h.elim⟩ (fun _ _ hst ⟨P, hP⟩ ↦
        ⟨P, fun y hy ↦ hP y (hst hy)⟩) (fun _ _ ⟨P, hP⟩ ⟨P', hP'⟩ ↦ ⟨P ∪ P', fun y hy p hp ↦ ?_⟩)
        fun y hy ↦ ?_
      · rw [Finset.notMem_union] at hp
        rcases hy with hy | hy
        exacts [hP y hy p hp.1, hP' y hy p hp.2]
      · obtain ⟨t, U, hU, hyU, -, -, hz⟩ := hρ.exists_finset y (hKB hy)
        refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU), t, fun z hzU p hp hzO ↦ ?_⟩
        obtain ⟨w, hwU, hwO⟩ := mem_closure_iff.1 hzO U hU hzU
        exact absurd ((hz w hwU).1 p hp) (ne_of_gt hwO.2)
    have h : N ∩ f ⁻¹' K = ⋃ p ∈ P, M p ∩ f ⁻¹' (closure (O p) ∩ K) := by
      ext x
      simp only [N, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨⟨p, hpM, hpO⟩, hxK⟩
        exact ⟨p, by_contra fun hp ↦ hP _ hxK p hp hpO, hpM, hpO, hxK⟩
      · rintro ⟨p, -, hpM, hpO, hxK⟩
        exact ⟨⟨p, hpM, hpO⟩, hxK⟩
    rw [h]
    exact P.isCompact_biUnion fun p _ ↦
      (hM p).inter_right ((isClosed_closure.inter hK.isClosed).preimage hf)
  refine ⟨N, iUnion_subset fun p ↦ inter_subset_left.trans (hMW p), fun x hx ↦ ?_, hprop,
    fun x hx hxB ↦ ?_⟩
  · obtain ⟨t, U, -, hxU, -, -, hy⟩ := hρ.exists_finset (f x) (hSB hx)
    obtain ⟨p, -, hp⟩ : ∃ p ∈ t, ρ p (f x) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero ((hy _ hxU).2 ▸ one_ne_zero)
    have hpO : f x ∈ O p := ⟨hSB hx, lt_of_le_of_ne (hρ.nonneg p _) (Ne.symm hp)⟩
    exact mem_interior.2 ⟨interior (M p) ∩ f ⁻¹' O p,
      fun z hz ↦ mem_iUnion.2 ⟨p, interior_subset hz.1, subset_closure hz.2⟩,
      isOpen_interior.inter ((hO p).preimage hf), hSM p ⟨hx, subset_closure hpO⟩, hpO⟩
  · obtain ⟨K, hK, hxK, hKB⟩ := exists_compact_subset hB hxB
    have hcl : x ∈ closure (N ∩ f ⁻¹' K) := mem_closure_iff.2 fun U hU hxU ↦ by
      obtain ⟨z, ⟨hzU, hzK⟩, hzN⟩ := mem_closure_iff.1 hx (U ∩ f ⁻¹' interior K)
        (hU.inter (isOpen_interior.preimage hf)) ⟨hxU, hxK⟩
      exact ⟨z, hzU, hzN, interior_subset (s := K) hzK⟩
    rw [(hprop K hKB hK).isClosed.closure_eq] at hcl
    exact hcl.1

/-- A set compact over compact subsets of an open set has nested neighbourhoods: one compact over
them, inside a given one, and an open one whose closure over the open set is in its interior. -/
theorem exists_nested_properNhds (hf : Continuous f) (hB : IsOpen B) (hSB : S ⊆ f ⁻¹' B)
    (hS : ∀ K ⊆ B, IsCompact K → IsCompact (S ∩ f ⁻¹' K)) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∃ N U : Set X, N ⊆ W ∧ (∀ K ⊆ B, IsCompact K → IsCompact (N ∩ f ⁻¹' K)) ∧ IsOpen U ∧ S ⊆ U ∧
      ∀ x ∈ closure U, f x ∈ B → x ∈ interior N := by
  obtain ⟨N, hNW, hSN, hN, -⟩ := exists_properNhd hf hB hSB hS hW hSW
  obtain ⟨N₁, hN₁N, hSN₁, -, hN₁c⟩ := exists_properNhd hf hB hSB hS isOpen_interior hSN
  exact ⟨N, interior N₁, hNW, hN, isOpen_interior, hSN₁,
    fun x hx hxB ↦ hN₁N (hN₁c x (closure_mono interior_subset hx) hxB)⟩

end CobordismSingularities.Excision
