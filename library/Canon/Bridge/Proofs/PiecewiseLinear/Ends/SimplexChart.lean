import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel

/-!
# A tetrahedron is a manifold with boundary

The convex hull of four affinely independent points has a piecewise-affine chart at each of its
points: in affine coordinates from a corner of positive weight, the least coordinate and two
differences of coordinates.

* `Canon.Ends.isPLManifoldSet_convexHull`
-/

noncomputable section

open Set Topology

namespace Canon.Ends

/-- The orthant cut by a plane has a chart off the plane. -/
theorem exists_chart_corner :
    ∃ T, IsPLChartOn 3 {z : Fin 3 → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}
      {z : Fin 3 → ℝ | ∑ i, z i < 1} T := by
  let p : Fin 3 → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap
  let T : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z ↦
    ![min (min (z 0) (z 1)) (z 2), z 0 - z 2, z 1 - z 2]
  let S : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦
    let c := y 0 - min (min (y 1) (y 2)) 0
    ![y 1 + c, y 2 + c, c]
  set M : Set (Fin 3 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}
  set V : Set (Fin 3 → ℝ) := {z | ∑ i, z i < 1}
  have hS : Continuous S := by fun_prop
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hST : ∀ z, S (T z) = z := fun z ↦ by
    have h : min (min (z 0) (z 1)) (z 2) - min (min (z 0 - z 2) (z 1 - z 2)) 0 = z 2 := by
      rw [min_sub_sub_right, ← sub_self (z 2), min_sub_sub_right]
      ring
    funext i
    fin_cases i <;> simp [S, T, h]
  have hTS : ∀ y, T (S y) = y := fun y ↦ by
    set c := y 0 - min (min (y 1) (y 2)) 0 with hc
    have h : min (min (y 1 + c) (y 2 + c)) c = y 0 := by
      conv_lhs => arg 2; rw [← zero_add c]
      rw [min_add_add_right, min_add_add_right, hc]
      ring
    funext i
    fin_cases i <;> simp [S, T, ← hc, h]
  refine ⟨T, isPLChartOn_of_leftInvOn (S := S) hV (hV.preimage hS) ?_ hS.continuousOn ?_ ?_
    (fun z _ ↦ hST z) fun y _ ↦ hTS y⟩
  · refine isPiecewiseAffineOn_pi fun j ↦ ?_
    fin_cases j
    · exact (((isPiecewiseAffineOn_continuousAffineMap (p 0) _).min
        (isPiecewiseAffineOn_continuousAffineMap (p 1) _)).min
        (isPiecewiseAffineOn_continuousAffineMap (p 2) _)).congr fun u _ ↦ by simp [T, p]
    · exact (isPiecewiseAffineOn_continuousAffineMap (p 0 - p 2) _).congr fun u _ ↦ by simp [T, p]
    · exact (isPiecewiseAffineOn_continuousAffineMap (p 1 - p 2) _).congr fun u _ ↦ by simp [T, p]
  · refine fun z hz ↦ ⟨show S (T z) ∈ V from (hST z).symm ▸ hz.2, ?_⟩
    simpa [T] using ⟨⟨hz.1.1 0, hz.1.1 1⟩, hz.1.1 2⟩
  · rintro y ⟨hy, hy0⟩
    have hy0 : 0 ≤ min (min (S y 0) (S y 1)) (S y 2) := by
      have := congrFun (hTS y) 0
      simp only [T, Matrix.cons_val_zero] at this
      rw [this]
      exact hy0
    simp only [le_min_iff] at hy0
    exact ⟨⟨fun i ↦ by fin_cases i <;> [exact hy0.1.1; exact hy0.1.2; exact hy0.2], le_of_lt hy⟩,
      hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A tetrahedron is a three-manifold with boundary.** -/
theorem isPLManifoldSet_convexHull {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E))
    (hc : t.card = 4) : IsPLManifoldSet 3 (convexHull ℝ (t : Set E)) := by
  classical
  intro x hx
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨j, hj, hwj⟩ : ∃ j ∈ t, 0 < w j := by
    by_contra h
    push Not at h
    linarith [Finset.sum_nonpos h]
  let e : Fin 3 ≃ t.erase j :=
    (t.erase j).equivFinOfCardEq (by rw [Finset.card_erase_of_mem hj, hc]) |>.symm
  let π : (Fin 3 → ℝ) →ᴬ[ℝ] E :=
    (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).smulRight
      ((e i : E) - j)).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ j
  -- the point with given weights
  have hπ : ∀ u : E → ℝ, ∑ y ∈ t, u y = 1 → π (fun i ↦ u (e i)) = ∑ y ∈ t, u y • y := fun u hu ↦ by
    have hu' : u j = 1 - ∑ i, u (e i) := by
      rw [e.sum_comp (fun y : t.erase j ↦ u y), Finset.sum_coe_sort, eq_sub_iff_add_eq,
        Finset.add_sum_erase t u hj, hu]
    rw [← Finset.add_sum_erase t _ hj, ← Finset.sum_coe_sort (t.erase j), ← Equiv.sum_comp e, hu']
    simp [π, smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul]
    abel
  -- and every parameter has weights
  have hwt : ∀ z : Fin 3 → ℝ, ∃ u : E → ℝ, ∑ y ∈ t, u y = 1 ∧ u j = 1 - ∑ i, z i ∧
      (fun i ↦ u (e i)) = z := fun z ↦ by
    refine ⟨fun y ↦ if h : y ∈ t.erase j then z (e.symm ⟨y, h⟩) else 1 - ∑ i, z i, ?_, ?_, ?_⟩
    · rw [← Finset.add_sum_erase t _ hj, ← Finset.sum_coe_sort (t.erase j), ← Equiv.sum_comp e]
      simp
    · simp
    · funext i
      simp
  have hinj : Function.Injective π := fun z z' h ↦ by
    obtain ⟨u, hu, -, rfl⟩ := hwt z
    obtain ⟨u', hu', -, rfl⟩ := hwt z'
    rw [hπ u hu, hπ u' hu'] at h
    exact funext fun i ↦
      weights_unique ht (hu.trans hu'.symm) h _ (Finset.mem_of_mem_erase (e i).2)
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hinj
  set M : Set (Fin 3 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}
  have hto : ∀ y ∈ convexHull ℝ (t : Set E), r y ∈ M ∧ π (r y) = y := fun y hy ↦ by
    obtain ⟨u, hu0, hu, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [← hπ u hu, hr]
    refine ⟨⟨fun i ↦ hu0 _ (Finset.mem_of_mem_erase (e i).2), ?_⟩, rfl⟩
    rw [e.sum_comp (fun y : t.erase j ↦ u y), Finset.sum_coe_sort]
    linarith [Finset.add_sum_erase t u hj, hu0 j hj]
  have hof : MapsTo π M (convexHull ℝ (t : Set E)) := fun z hz ↦ by
    obtain ⟨u, hu, huj, rfl⟩ := hwt z
    rw [hπ u hu]
    refine Finset.mem_convexHull'.2 ⟨u, fun y hy ↦ ?_, hu, rfl⟩
    rcases eq_or_ne y j with rfl | hne
    · linarith [hz.2]
    · simpa using hz.1 (e.symm ⟨y, Finset.mem_erase.2 ⟨hne, hy⟩⟩)
  obtain ⟨T, hT⟩ := exists_chart_corner
  obtain ⟨U, hU, hUeq⟩ := hT.transfer (W := univ) (W' := univ) (g := r) (h := π) isOpen_univ
    isOpen_univ (isPiecewiseAffineOn_continuousAffineMap r _) π.continuous.continuousOn
    (fun y hy ↦ ⟨(hto y hy.1).1, trivial⟩) (fun z hz ↦ ⟨hof hz.1, trivial⟩)
    (fun y hy ↦ (hto y hy.1).2) fun z _ ↦ hr z
  refine ⟨U, _, hU, (hUeq.symm.subset ⟨⟨hx, trivial⟩, ?_⟩).2⟩
  show ∑ i, r x i < 1
  rw [← hwx, ← hπ w hw1, hr, e.sum_comp (fun y : t.erase j ↦ w y), Finset.sum_coe_sort]
  linarith [Finset.add_sum_erase t w hj]

end Canon.Ends
