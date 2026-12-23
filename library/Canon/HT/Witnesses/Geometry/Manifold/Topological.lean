import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval
import Canon.Geometry.Manifold.Topological


open Set Function Metric Topology
open scoped Topology

namespace HT.Witnesses.Geometry.Manifold.Topological


abbrev UnitSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

theorem unitSphere_exists_homeomorph (n : ℕ) (x : UnitSphere n) :
    ∃ U : Set (UnitSphere n), IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let e := stereographic' n (-x)
  refine ⟨e.source, e.open_source, ?_, ⟨e.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic'_target (-x))).trans (Homeomorph.Set.univ _))⟩⟩
  rw [stereographic'_source]
  simpa using ne_neg_of_mem_unit_sphere ℝ x

theorem isTopologicalManifold_unitSphere (n : ℕ) : IsTopologicalManifold n (UnitSphere n) :=
  ⟨inferInstance, unitSphere_exists_homeomorph n⟩

theorem isClosedManifold_unitSphere (n : ℕ) : IsClosedManifold n (UnitSphere n) := by
  refine ⟨isCompact_iff_compactSpace.1 (isCompact_sphere _ _),
    ⟨inferInstance, inferInstance, fun x => (unitSphere_exists_homeomorph n x).imp
      fun _ hU => ⟨hU.1, hU.2.1, Or.inl hU.2.2⟩⟩, ?_⟩
  ext x
  simp only [manifoldBoundary, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
  exact unitSphere_exists_homeomorph n x

theorem closedS2 : IsClosedManifold 2 (UnitSphere 2) :=
  isClosedManifold_unitSphere 2


private noncomputable def e1Real : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

private theorem false_of_homeomorph_of_min {U : Type*} [TopologicalSpace U]
    (h : U ≃ₜ EuclideanSpace ℝ (Fin 1)) (φ : U → ℝ) (hφ : Continuous φ) (hinj : Injective φ)
    (u₀ : U) (hmin : ∀ u, φ u₀ ≤ φ u) : False := by
  have hg : Continuous fun t => φ (h.symm (e1Real.symm t)) :=
    hφ.comp (h.symm.continuous.comp e1Real.symm.continuous)
  have hgi : Injective fun t => φ (h.symm (e1Real.symm t)) :=
    hinj.comp (h.symm.injective.comp e1Real.symm.injective)
  rcases hg.strictMono_of_inj hgi with hm | hm
  · have h₁ := hm (sub_one_lt (e1Real (h u₀)))
    dsimp only at h₁
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h₁
    linarith [hmin (h.symm (e1Real.symm (e1Real (h u₀) - 1)))]
  · have h₁ := hm (lt_add_one (e1Real (h u₀)))
    dsimp only at h₁
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h₁
    linarith [hmin (h.symm (e1Real.symm (e1Real (h u₀) + 1)))]

private theorem zero_mem_manifoldBoundary :
    (0 : unitInterval) ∈ manifoldBoundary 1 unitInterval := by
  rintro ⟨U, -, hxU, ⟨h⟩⟩
  exact false_of_homeomorph_of_min h (fun u => ((u : unitInterval) : ℝ))
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) ⟨0, hxU⟩ (fun u => unitInterval.nonneg u.1)

private theorem one_mem_manifoldBoundary :
    (1 : unitInterval) ∈ manifoldBoundary 1 unitInterval := by
  rintro ⟨U, -, hxU, ⟨h⟩⟩
  exact false_of_homeomorph_of_min h (fun u => -((u : unitInterval) : ℝ))
    (continuous_subtype_val.comp continuous_subtype_val).neg
    (neg_injective.comp (Subtype.val_injective.comp Subtype.val_injective)) ⟨1, hxU⟩
    (fun u => neg_le_neg (unitInterval.le_one u.1))

private noncomputable def openIntervalHomeomorph :
    {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun u := ⟨2 * (u.1 : ℝ) - 1, by constructor <;> linarith [u.2.1, u.2.2]⟩
  invFun y := ⟨⟨(y + 1) / 2, by constructor <;> linarith [y.2.1, y.2.2]⟩,
    show 0 < ((y : ℝ) + 1) / 2 ∧ ((y : ℝ) + 1) / 2 < 1 by
      constructor <;> linarith [y.2.1, y.2.2]⟩
  left_inv u := Subtype.ext (Subtype.ext (by simp only; ring))
  right_inv y := Subtype.ext (by simp only; ring)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.add continuous_const).div_const _

theorem manifoldBoundary_unitInterval : manifoldBoundary 1 unitInterval = {0, 1} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    have h0 : 0 < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 fun h => hne.1 (Subtype.ext h.symm)
    have h1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => hne.2 (Subtype.ext h)
    exact hx ⟨{u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1},
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const), ⟨h0, h1⟩,
      ⟨(openIntervalHomeomorph.trans (orderIsoIooNegOneOne ℝ).symm.toHomeomorph).trans
        e1Real.symm⟩⟩
  · rintro (rfl | rfl)
    exacts [zero_mem_manifoldBoundary, one_mem_manifoldBoundary]

private theorem boundary_cases (b : manifoldBoundary 1 unitInterval) :
    ((b : unitInterval) : ℝ) = 0 ∨ ((b : unitInterval) : ℝ) = 1 := by
  have hb : (b : unitInterval) ∈ ({0, 1} : Set unitInterval) := by
    rw [← manifoldBoundary_unitInterval]; exact b.2
  rcases hb with hb | hb
  · left; rw [hb]; rfl
  · right; rw [mem_singleton_iff.1 hb]; rfl

private noncomputable def side (x : ℝ) : ℝ := max 0 (min 1 (3 * x - 1))

private noncomputable def depth (x : ℝ) : ℝ := min (3 * x) (3 - 3 * x)

private theorem side_of_lt {x : ℝ} (hx : x < 1 / 3) : side x = 0 := by
  unfold side
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem side_of_gt {x : ℝ} (hx : 2 / 3 < x) : side x = 1 := by
  unfold side
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

private theorem depth_of_lt {x : ℝ} (hx : x < 1 / 3) : depth x = 3 * x := by
  unfold depth
  rw [min_eq_left (by linarith)]

private theorem depth_of_gt {x : ℝ} (hx : 2 / 3 < x) : depth x = 3 - 3 * x := by
  unfold depth
  rw [min_eq_right (by linarith)]

private def collarSet : Set unitInterval := {u | (u : ℝ) < 1 / 3 ∨ 2 / 3 < (u : ℝ)}

private noncomputable def collarHomeomorph :
    collarSet ≃ₜ manifoldBoundary 1 unitInterval × Ico (0 : ℝ) 1 where
  toFun u :=
    (⟨⟨side u.1, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, by
        rw [manifoldBoundary_unitInterval]
        rcases u.2 with h | h
        · left; exact Subtype.ext (side_of_lt h)
        · right; exact Subtype.ext (side_of_gt h)⟩,
      ⟨depth u.1, by
        have h0 := u.1.2.1
        rcases u.2 with h | h
        · rw [depth_of_lt h]; constructor <;> linarith
        · have h1 := u.1.2.2
          rw [depth_of_gt h]; constructor <;> linarith⟩)
  invFun q := ⟨⟨((q.1 : unitInterval) : ℝ) + (1 - 2 * ((q.1 : unitInterval) : ℝ)) * q.2 / 3, by
      have h0 := q.2.2.1
      have h1 := q.2.2.2
      rcases boundary_cases q.1 with h | h <;> rw [h] <;> constructor <;> linarith⟩, by
      have h0 := q.2.2.1
      have h1 := q.2.2.2
      show ((q.1 : unitInterval) : ℝ) + (1 - 2 * ((q.1 : unitInterval) : ℝ)) * q.2 / 3 < 1 / 3 ∨
        2 / 3 < ((q.1 : unitInterval) : ℝ) + (1 - 2 * ((q.1 : unitInterval) : ℝ)) * q.2 / 3
      rcases boundary_cases q.1 with h | h <;> rw [h]
      · left; linarith
      · right; linarith⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    show side u.1 + (1 - 2 * side u.1) * depth u.1 / 3 = u.1
    rcases u.2 with h | h
    · rw [side_of_lt h, depth_of_lt h]; ring
    · rw [side_of_gt h, depth_of_gt h]; ring
  right_inv q := by
    obtain ⟨b, t, ht0, ht1⟩ := q
    rcases boundary_cases b with h | h
    · have hs : (0 : ℝ) + (1 - 2 * 0) * t / 3 < 1 / 3 := by linarith
      refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
      · show side (_ + _) = _
        rw [h, side_of_lt hs]
      · show depth (_ + _) = t
        rw [h, depth_of_lt hs]; ring
    · have hs : 2 / 3 < (1 : ℝ) + (1 - 2 * 1) * t / 3 := by linarith
      refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
      · show side (_ + _) = _
        rw [h, side_of_gt hs]
      · show depth (_ + _) = t
        rw [h, depth_of_gt hs]; ring
  continuous_toFun := by
    have hv : Continuous fun u : collarSet => ((u.1 : unitInterval) : ℝ) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
      (Continuous.subtype_mk ?_ _)
    · exact continuous_const.max (continuous_const.min ((continuous_const.mul hv).sub
        continuous_const))
    · exact (continuous_const.mul hv).min (continuous_const.sub (continuous_const.mul hv))
  continuous_invFun := by
    have hb : Continuous fun q : manifoldBoundary 1 unitInterval × Ico (0 : ℝ) 1 =>
        ((q.1 : unitInterval) : ℝ) :=
      (continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst
    have ht : Continuous fun q : manifoldBoundary 1 unitInterval × Ico (0 : ℝ) 1 =>
        (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact hb.add (((continuous_const.sub (continuous_const.mul hb)).mul ht).div_const _)

noncomputable def collarD1 : CollarNeighborhood 1 unitInterval where
  carrier := collarSet
  isOpen_carrier := (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)
  boundary_subset := by
    rw [manifoldBoundary_unitInterval]
    rintro x (rfl | hx)
    · left; show (0 : ℝ) < 1 / 3; norm_num
    · rw [mem_singleton_iff.1 hx]; right; show (2 / 3 : ℝ) < 1; norm_num
  homeomorph := collarHomeomorph
  mem_boundary_iff x := by
    show _ ↔ depth x.1.1 = 0
    rw [manifoldBoundary_unitInterval, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
    have h0 := x.1.2.1
    have h1 := x.1.2.2
    show (x.1 : ℝ) = 0 ∨ (x.1 : ℝ) = 1 ↔ _
    rcases x.2 with h | h
    · rw [depth_of_lt h]
      constructor
      · rintro (h' | h') <;> [linarith; linarith]
      · intro h'; left; linarith
    · rw [depth_of_gt h]
      constructor
      · rintro (h' | h') <;> [linarith; linarith]
      · intro h'; right; linarith

end HT.Witnesses.Geometry.Manifold.Topological
