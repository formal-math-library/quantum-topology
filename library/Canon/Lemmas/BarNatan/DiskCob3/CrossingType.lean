/-
The combinatorial types of the smoothings of a crossing and of the saddles between them.
-/
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.BarNatan.DiskCob3.SaddleEuler
import Canon.Lemmas.BarNatan.DiskCob3.Underlying

/-!
# The types of the smoothings of a crossing

The smoothings of a crossing are curves in the disc, and the cobordisms between them are surfaces in
the cylinder.  Their combinatorial types are the abstract smoothings of a crossing and the abstract
saddles.

## Main results

* `BarNatan.DiskCob3.isReading_crossing`: the smoothings.
* `BarNatan.DiskCob3.underlying_crossing`: the cobordisms.
-/

open Set Metric AlgebraicTopology

noncomputable section

namespace BarNatan.DiskCob3

open Underlying (component closedPieces)

instance (o b : Bool) : IsEmpty (crossingSmoothing o b).Loop := inferInstanceAs (IsEmpty (Fin 0))

/-- The combinatorial types of the smoothings of a crossing. -/
theorem isReading_crossing (o b : Bool) : Reading.IsReading (boundaryPoint 4) (crossing o b).curve
    (crossingSmoothing o b) isEmptyElim := by
  have hpair : ∀ (o b : Bool) (p : Fin 4), ∃ q : Fin 4, (q : ℕ) % 2 = (!(o == b)).toNat ∧
      (p = q ∧ (crossingSmoothing o b).pair p = q - 1 ∨
        p = q - 1 ∧ (crossingSmoothing o b).pair p = q) := by decide
  have h : (crossing o b).curve = ⋃₀ (crossingPicture (o == b)).arcs := by
    rw [sUnion_crossingPicture]
    cases o <;> cases b <;> rfl
  have harc : ∀ q : Fin 4, (q : ℕ) % 2 = (!(o == b)).toNat → ∀ z ∈ turnedArc q,
      turnedArc q ⊆ connectedComponentIn (crossing o b).curve z := fun q hq z hz =>
    (isArc_turnedArc q).isPreconnected.subset_connectedComponentIn hz
      (h ▸ subset_sUnion_of_mem ⟨q, ⟨hq, q.2⟩, rfl⟩)
  refine ⟨isCurve _, fun i => ?_, isEmptyElim, ?_⟩
  · obtain ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair o b i
    · exact harc q hq _ (h1 ▸ (isArc_turnedArc q).right_mem) (h2 ▸ (isArc_turnedArc q).left_mem)
    · exact harc q hq _ (h1 ▸ (isArc_turnedArc q).left_mem) (h2 ▸ (isArc_turnedArc q).right_mem)
  · rw [range_eq_empty]
    refine (eq_empty_iff_forall_notMem.2 ?_).symm
    rintro _ ⟨⟨z, hz, rfl⟩, hd⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hzq⟩ := h.subset hz
    exact disjoint_left.1 hd (harc ⟨q, hq.2⟩ hq.1 z hzq (isArc_turnedArc ⟨q, hq.2⟩).right_mem)
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))

/-- **The cobordisms between the smoothings of a crossing**: the saddle is a disc. -/
theorem underlying_crossing (o b b' : Bool) : underlying (isReading_crossing o b)
    (isReading_crossing o b') (isCobordism_crossing o b b') = BarNatan.crossingCob o b b' := by
  rcases eq_or_ne b b' with rfl | hb
  · rw [BarNatan.crossingCob_self, ← underlying_curtain (isReading_crossing o b)]
    exact underlying_congr _ _ _ _ (homMk_eq_homMk.1 (crossingCob_self o b))
  set C := {p : ℂ × ℝ | p ∈ CylinderCobordism.solidCylinder ∧
    crossingFun (ramp (crossingLevel o b') (crossingLevel o b) p.2) p.1 = 0} with hCdef
  have hC : IsCobordism (crossing o b) (crossing o b') C := isCobordism_crossing o b b'
  have hsad : C = saddle (crossingLevel o b') := by
    have h : crossingLevel o b = -crossingLevel o b' := by
      revert hb
      cases o <;> cases b <;> cases b' <;> simp [crossingLevel]
    rw [hCdef, h]
    rfl
  have ha : crossingLevel o b' ^ 2 = 1 := by
    unfold crossingLevel
    split_ifs <;> norm_num
  have hconn : IsConnected C := by
    obtain ⟨e, -⟩ := isBallPair_saddle ha
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have := e.contractibleSpace
    exact hsad ▸ isConnected_iff_connectedSpace.2 inferInstance
  have hS := isReading_crossing o b
  have hS' := isReading_crossing o b'
  have hcomp : ∀ x, component C (Reading.edge (boundaryPoint 4) (O := crossingSmoothing o b)
      (O' := crossingSmoothing o b') isEmptyElim isEmptyElim x) = C := fun x => by
    have he := Reading.isConnected_edge hS hS' x
    have he' := Reading.edge_subset hS hS' hC.isSurface x
    obtain ⟨p, hp⟩ := he.nonempty
    rw [Underlying.component_eq he.isPreconnected he' hp,
      hconn.isPreconnected.connectedComponentIn (he' hp)]
  have hX : ∀ o b b' : Bool, b ≠ b' → (∀ x y, (BarNatan.crossingCob o b b').rel.r x y) ∧
      ∀ x, (2 : ℤ) - 2 * (BarNatan.crossingCob o b b').genus x - circleCount _ _
        ((BarNatan.crossingCob o b b').cls x) = 1 := by decide
  refine (isUnderlying_underlying _ _ hC).unique ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [hcomp, hcomp]
    exact iff_of_true ((hX o b b' hb).1 x y) rfl
  · rw [hcomp, (hX o b b' hb).2 x, hsad]
    exact (eulerCharacteristic_saddle ha).2
  · have h : closedPieces C = ∅ := eq_empty_iff_forall_notMem.2 fun P hP => by
      obtain ⟨p, hp, rfl⟩ := hP.1
      have h := hconn.isPreconnected.connectedComponentIn hp
      exact Reading.not_component_edge_subset hS hS' hC.isSurface (Sum.inl 0)
        (((hcomp _).trans h.symm).subset.trans hP.2)
    change 0 = _
    simp [h]

end BarNatan.DiskCob3
