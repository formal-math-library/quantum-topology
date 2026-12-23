/-
Points of a complex of tetrahedra with a Euclidean neighbourhood are on no free triangle.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellMaps
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Interior points of a polyhedron

Near a point inside a triangle of a single tetrahedron the polyhedron is that tetrahedron, whose
coordinates at the triangle sum to at most one.  By invariance of domain such a point has no
neighbourhood homeomorphic to an open set of space, and neither have the points near it.

## Main results

* `EquivariantSphere.mem_interiorPart_of_mem_source`
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} {T : Set (Finset V)}

/-- A point of the polyhedron with a chart in space lies on no triangle of a single tetrahedron. -/
theorem mem_interiorPart_of_mem_source (hcard : ∀ s ∈ T, s.card = 4) {p : polyhedron T}
    {e : OpenPartialHomeomorph (polyhedron T) E3} (hp : p ∈ e.source) :
    (p : V → ℝ) ∈ interiorPart T := by
  classical
  refine ⟨p.2, fun F hF hone hpF => ?_⟩
  obtain ⟨s, hs⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨hsT, hFs⟩ := hs.ge (mem_singleton s)
  -- a point inside the triangle and in the chart
  obtain ⟨q, hq, hqF, hqpos⟩ : ∃ q : polyhedron T, q ∈ e.source ∧ (q : V → ℝ) ∈ cell F ∧
      ∀ v ∈ F, (q : V → ℝ) v ≠ 0 := by
    let γ : ℝ → V → ℝ := fun t => (1 - t) • (p : V → ℝ) + t • centre F
    have hγF : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cell F := fun t ht => by
      refine ⟨fun v hv => by simp [γ, hpF.1 v hv, centre, hv], fun v => ?_, ?_⟩
      · refine add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hpF.2.1 v)) (mul_nonneg ht.1 ?_)
        by_cases hv : v ∈ F <;> simp [centre, hv]
      · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hpF.2.2]
        rw [Finset.sum_congr rfl fun v hv => show centre F v = (F.card : ℝ)⁻¹ from
          Set.indicator_of_mem (Finset.mem_coe.2 hv) _]
        rw [Finset.sum_const, hF]
        norm_num
    let γ' : Icc (0 : ℝ) 1 → polyhedron T := fun t =>
      ⟨γ t, mem_iUnion₂.2 ⟨s, hsT, cell_mono hFs (hγF t t.2)⟩⟩
    have hγ' : Continuous γ' := Continuous.subtype_mk (by fun_prop) _
    have h0 : γ' ⟨0, left_mem_Icc.2 zero_le_one⟩ = p := Subtype.ext (by simp [γ', γ])
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (e.open_source.preimage hγ')
      ⟨0, left_mem_Icc.2 zero_le_one⟩ (show γ' _ ∈ e.source from h0.symm ▸ hp)
    set t := min 1 (r / 2) with ht
    have ht0 : 0 < t := lt_min one_pos (half_pos hr)
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, min_le_left _ _⟩
    refine ⟨γ' ⟨t, htI⟩, hsub ?_, hγF t htI, fun v hv => ne_of_gt ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |t - 0| < r
      rw [sub_zero, abs_of_pos ht0]
      linarith [min_le_right 1 (r / 2)]
    · show 0 < γ t v
      refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 htI.2) (hpF.2.1 v))
        (mul_pos ht0 ?_)
      simp [centre, hv, hF]
  -- near that point the polyhedron is the tetrahedron
  set U : Set (polyhedron T) := e.source ∩ {w | ∀ v ∈ F, (w : V → ℝ) v ≠ 0} with hU
  have hUo : IsOpen U := by
    refine e.open_source.inter ?_
    rw [show {w : polyhedron T | ∀ v ∈ F, (w : V → ℝ) v ≠ 0} =
      ⋂ v ∈ F, {w : polyhedron T | (w : V → ℝ) v ≠ 0} by ext w; simp]
    exact isOpen_biInter_finset fun v _ =>
      isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hUs : ∀ w ∈ U, (w : V → ℝ) ∈ cell s := fun w hw => by
    obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 w.2
    obtain rfl : t = s := hs.le ⟨ht, fun v hv => by_contra fun h => hw.2 v hv (hwt.1 v h)⟩
    exact hwt
  obtain ⟨d, hd, hdF⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := F) (t := s)
    (by rw [hF, hcard s hsT]; omega)
  have hins : s = insert d F := (Finset.eq_of_subset_of_card_le (Finset.insert_subset hd hFs)
    (by rw [Finset.card_insert_of_notMem hdF, hF, hcard s hsT])).symm
  let σ : Fin 3 ≃ F := (Finset.equivFinOfCardEq hF).symm
  have hsum : ∀ w : V → ℝ, ∑ i, w (σ i) = ∑ v ∈ F, w v := fun w => by
    rw [Equiv.sum_comp σ fun v : F => w v, Finset.sum_coe_sort]
  have htot : ∀ w ∈ U, ∑ i, (w : V → ℝ) (σ i) = 1 - (w : V → ℝ) d := fun w hw => by
    have h := (hUs w hw).2.2
    rw [hins, Finset.sum_insert hdF] at h
    rw [hsum]
    linarith
  let G : E3 → E3 := fun z => WithLp.toLp 2 fun i => ((e.symm z : polyhedron T) : V → ℝ) (σ i)
  have hO : IsOpen (e '' U) := e.isOpen_image_of_subset_source hUo inter_subset_left
  have hG : ContinuousOn G (e '' U) := by
    have hsym : ContinuousOn e.symm (e '' U) := e.continuousOn_invFun.mono
      (image_subset_iff.2 fun w hw => e.map_source hw.1)
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact ((continuous_apply _).comp continuous_subtype_val).comp_continuousOn hsym
  have hinj : InjOn G (e '' U) := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    have hco : ∀ i, (w : V → ℝ) (σ i) = (w' : V → ℝ) (σ i) := fun i => by
      have := congrFun (congrArg WithLp.ofLp h) i
      simpa [G, e.left_inv hw.1, e.left_inv hw'.1] using this
    refine congrArg e (Subtype.ext (funext fun v => ?_))
    by_cases hvs : v ∈ s
    · rw [hins, Finset.mem_insert] at hvs
      rcases hvs with rfl | hvF
      · have h1 := htot w hw
        rw [Finset.sum_congr rfl fun i _ => hco i, htot w' hw'] at h1
        linarith
      · simpa using hco (σ.symm ⟨v, hvF⟩)
    · rw [(hUs w hw).1 v hvs, (hUs w' hw').1 v hvs]
  have hopen := Canon.isOpen_image_of_continuousOn_injOn hO hG hinj
  have hqU : q ∈ U := ⟨hq, hqpos⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem G (mem_image_of_mem e hqU))
  -- the sum of the coordinates is one there and cannot grow
  obtain ⟨_, ⟨w, hw, rfl⟩, hweq⟩ := hball
    (show G (e q) + (r / 2) • PiLp.single 2 (0 : Fin 3) (1 : ℝ) ∈ Metric.ball (G (e q)) r by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_one, mul_one]
      linarith)
  have h1 := congrArg (fun y : E3 => ∑ i, y i) hweq
  simp only [G, e.left_inv hw.1, e.left_inv hq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [htot w hw, hsum, hqF.2.2] at h1
  simp at h1
  linarith [(hUs w hw).2.1 d]

end EquivariantSphere
