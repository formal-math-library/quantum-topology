/-
Stars at the boundary and tilted squares over them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoundarySquare
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoxSquare
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail

/-!
# Stars in frames at the boundary

A star centred in a frame at a boundary point has a ray along each half of the boundary line.  Its
rays, moved by the push, are plane curves of the frame; a tilted square meets them where they are
not yet past its edge, and may be added to the set where they cross the edge once.

## Main results

* `DefectTQFT.Net.IsStar.exists_ray_eq`: a direction met at each radius is that of one ray.
* `DefectTQFT.Net.IsStar.exists_boundary_ray`: the rays along the boundary.
* `DefectTQFT.FRS.BoundaryFrame.meet_square`, `DefectTQFT.FRS.BoundaryFrame.fills_star`.
-/

open Set Metric Filter Topology
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Real

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {G : Set X}
  {D : Disc X} {n : ℕ} {θ : Fin n → ℝ → ℝ}

/-- A direction met by the rays at each positive radius is that of one ray throughout. -/
theorem IsStar.exists_ray_eq (h : IsStar G D θ) {w : Plane}
    (hw : ∀ ρ ∈ Ioc 0 D.radius, ∃ j, dir (θ j ρ) = w) :
    ∃ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) = w := by
  classical
  set S : Fin n → Set ℝ := fun j => {ρ ∈ Icc 0 D.radius | dir (θ j ρ) = w} with hS
  have hSc : ∀ j, IsClosed (S j) := fun j =>
    isClosed_Icc.inter (isClosed_eq (continuous_dir.comp (h.continuous j)) continuous_const)
  have hcov : Icc 0 D.radius ⊆ ⋃ j, S j := by
    refine (closure_Ioc D.radius_pos.ne).ge.trans
      (closure_minimal (fun ρ hρ => ?_) (isClosed_iUnion_of_finite hSc))
    obtain ⟨j, hj⟩ := hw ρ hρ
    exact mem_iUnion.2 ⟨j, Ioc_subset_Icc_self hρ, hj⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (right_mem_Icc.2 D.radius_pos.le))
  refine ⟨j, fun ρ hρ => ?_⟩
  have hsub := ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc) (S j)
    (⋃ i : {i // i ≠ j}, S i) (hSc j) (isClosed_iUnion_of_finite fun i => hSc i)
    (fun ρ hρ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hρ)
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩))
    (eq_empty_of_forall_notMem (by
      rintro x ⟨hx, hxj, hxi⟩
      obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 hxi
      exact hij (h.separated x hx (hi.2.trans hxj.2.symm))))).resolve_right fun hsub => by
    obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 (hsub (right_mem_Icc.2 D.radius_pos.le))
    exact hij (h.separated D.radius (right_mem_Icc.2 D.radius_pos.le) (hi.2.trans hj.2.symm))
  exact (hsub hρ).2

/-- A star centred on the boundary has rays along both halves of the boundary line. -/
theorem IsStar.exists_boundary_ray (h : IsStar G D θ) (hG : (𝓡∂ 2).boundary X ⊆ G)
    (h0 : D.centre 0 = 0) {w : ℝ} (hw : w = 1 ∨ w = -1) :
    ∃ j, ∀ ρ ∈ Icc 0 D.radius, dir (θ j ρ) = !₂[0, w] := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ ρ, dir (lineAngles i ρ) = !₂[0, w] := by
    rcases hw with rfl | rfl
    · exact ⟨0, fun ρ => by ext l; fin_cases l <;> simp [lineAngles]⟩
    · exact ⟨1, fun ρ => by ext l; fin_cases l <;> simp [lineAngles]⟩
  refine h.exists_ray_eq fun ρ hρ => ?_
  have hm : polar D.centre ρ (lineAngles i ρ) ∈ rays D.centre lineAngles D.radius :=
    mem_insert_of_mem _ (mem_iUnion.2 ⟨i, ρ, Ioc_subset_Icc_self hρ, rfl⟩)
  have him : polar D.centre ρ (lineAngles i ρ) ∈ D.coord '' (G ∩ D.carrier) :=
    image_mono (inter_subset_inter_left _ hG) ((exists_star_boundary D h0).image_eq.symm ▸ hm)
  rw [h.image_eq] at him
  obtain ⟨-, k, l, hk⟩ := (polar_mem_rays_iff hρ.1).1 him
  exact ⟨k, (dir_eq_dir_iff.2 ⟨l, hk⟩).trans (hi ρ)⟩

end DefectTQFT.Net

namespace DefectTQFT.FRS

open Net (Plane Disc dir polar)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {c : BoundaryCollar X} {o : Manifold.Orientation (𝓡∂ 2) X} {q : X}

theorem abs_dir_le (t : ℝ) (i : Fin 2) : |dir t i| ≤ 1 := by
  fin_cases i
  exacts [Real.abs_cos_le_one t, Real.abs_sin_le_one t]

namespace BoundaryFrame

variable (F : BoundaryFrame c o q)

/-- A vector crosses a side of a tilted square as its height grows or falls. -/
theorem leavesSide {K L : ℝ} (hL : 0 < L) {top : Bool} {w : Plane}
    (hw : 0 < outward top * (F.sign * w 1 + K * w 0)) :
    LeavesSide (F.base K L) (F.rise L) top w := by
  refine ⟨-(w 0) / (4 * L), outward top * (F.sign * w 1 + K * w 0) / (2 * L), by positivity, ?_⟩
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hs := F.sign_mul_self
  ext i
  fin_cases i <;> simp [base, rise] <;> field_simp
  linear_combination -w 1 * hs - F.sign * (F.sign * w 1 + K * w 0) * ho

/-- The ray of the angle `φ`, moved by the push, in the coordinates of the frame. -/
def pushedRay (φ : ℝ → ℝ) (ρ : ℝ) : Plane := polar F.disc.centre ρ (φ ρ) + !₂[1, 0]

theorem pushedRay_zero (φ : ℝ → ℝ) (ρ : ℝ) : F.pushedRay φ ρ 0 = 1 + ρ * dir (φ ρ) 0 := by
  simp [pushedRay, polar, F.centre_zero, add_comm]

theorem pushedRay_one (φ : ℝ → ℝ) (ρ : ℝ) :
    F.pushedRay φ ρ 1 = F.disc.centre 1 + ρ * dir (φ ρ) 1 := by
  simp [pushedRay, polar]

/-- A ray along the boundary is pushed onto the line of depth `1`. -/
theorem pushedRay_of_line {φ : ℝ → ℝ} {ρ w : ℝ} (h : dir (φ ρ) = !₂[0, w]) :
    F.pushedRay φ ρ = !₂[1, F.disc.centre 1 + ρ * w] := by
  rw [eq_pair (F.pushedRay φ ρ), pushedRay_zero, pushedRay_one, h]
  simp

variable {n : ℕ} {θ : Fin n → ℝ → ℝ} {G : Set X} {r : ℝ} {hr : 0 < r} {hrR : r ≤ F.disc.radius}
  (hS : Net.IsStar G (F.disc.shrink r hr hrR) θ)

include hS

theorem contDiffOn_pushedRay (j : Fin n) : ContDiffOn ℝ ∞ (F.pushedRay (θ j)) (Icc 0 r) :=
  (Net.contDiffOn_polar (hS.smooth j) _).add contDiffOn_const

/-- The push moves the rays to their plane curves. -/
theorem push_rayCurve (j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) :
    c.push ((F.disc.shrink r hr hrR).rayCurve θ j ρ) =
      F.disc.coord.symm (F.pushedRay (θ j) ρ) := by
  have hu : (0 : ℝ) ≤ polar F.disc.centre ρ (θ j ρ) 0 :=
    hS.rays_subset_upper (mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, hρ, rfl⟩))
  have h0 : polar F.disc.centre ρ (θ j ρ) 0 ≤ ρ := by
    simp only [polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F.centre_zero, zero_add]
    exact mul_le_of_le_one_right hρ.1 (abs_le.1 (abs_dir_le _ _)).2
  have h1 : |polar F.disc.centre ρ (θ j ρ) 1 - F.disc.centre 1| ≤ F.disc.radius := by
    simp only [polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg hρ.1]
    exact (mul_le_of_le_one_right hρ.1 (abs_dir_le _ _)).trans (hρ.2.trans hrR)
  show c.push (F.disc.coord.symm (polar F.disc.centre ρ (θ j ρ))) = _
  conv_lhs => rw [eq_pair (polar F.disc.centre ρ (θ j ρ))]
  rw [F.push_eq _ ⟨hu, by linarith [hρ.2, F.radius_le]⟩ _ h1]
  congr 1
  ext i
  fin_cases i <;> simp [pushedRay]

/-- The points of a ray on the boundary. -/
theorem rayCurve_mem_boundary_iff (j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) :
    (F.disc.shrink r hr hrR).rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X ↔
      ρ * dir (θ j ρ) 0 = 0 := by
  rw [show (F.disc.shrink r hr hrR).rayCurve θ j ρ ∈ (𝓡∂ 2).boundary X ↔
      (F.disc.shrink r hr hrR).coord ((F.disc.shrink r hr hrR).rayCurve θ j ρ) 0 = 0 from
    Net.isBoundaryPoint_iff_zero _ (hS.rayCurve_mem hρ).2.1, hS.coord_rayCurve hρ]
  simp [polar, F.centre_zero, Disc.shrink]

/-- The velocity of a moved ray. -/
theorem velocity_rayCurve (j : Fin n) {a : ℝ} (ha : a ∈ Ioo 0 r)
    (hz : F.pushedRay (θ j) a ∈ strip F.disc) (h0 : 0 < F.pushedRay (θ j) a 0) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ (F.disc.shrink r hr hrR).rayCurve θ j) (Icc 0 r) a
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      drawDeriv F.disc.coord.symm (strip F.disc) (F.pushedRay (θ j) a)
        (derivWithin (F.pushedRay (θ j)) (Icc 0 r) a) :=
  F.drawing.mfderivWithin_eq_of_eventually ha (F.contDiffOn_pushedRay hS j) (strip_mem_nhds hz h0)
    (mem_of_superset (Icc_mem_nhds ha.1 ha.2) fun _ hρ => F.push_rayCurve hS j hρ)

variable {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hLr : (3 + 2 * K) * L < r)

include hK hL hLr

/-- A point of the set moved into the square lies on a ray which is there not past the edge. -/
theorem meet_square [T2Space X] {y : X} (hy : y ∈ G)
    (h : c.push y ∈ (F.disc.coord.symm ∘ F.square K L) '' unitSquare) :
    y = q ∨ ∃ j, ∃ ρ ∈ Ioc 0 r, y = (F.disc.shrink r hr hrR).rayCurve θ j ρ ∧
      |F.height K (F.pushedRay (θ j) ρ)| ≤ L := by
  obtain ⟨p, hp, he⟩ := h
  have hd : 1 ≤ F.square K L p 0 := by
    obtain ⟨hm, hx⟩ := F.square_mem_strip hK hL hLr hrR hp
    have h1 : 1 ≤ c.depth (c.push y) := c.range_push.le (mem_range_self y)
    rwa [← he, Function.comp_apply, eq_pair (F.square K L p), F.depth_eq _ hm _
      (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at h1
  obtain ⟨y', hy', hyW, hc⟩ := F.square_moved hK hL hLr hrR hp hd
  obtain rfl : y' = y := c.injective_push (hy'.trans he)
  by_cases hyc : y' = q
  · exact Or.inl hyc
  obtain ⟨j, ρ, hρ, hye⟩ := hS.exists_rayCurve_eq
    ⟨hy, (F.disc.shrink r hr hrR).openPart_subset_carrier hyW⟩
    (fun e => hyc (e.trans F.centrePt_eq))
  refine Or.inr ⟨j, ρ, hρ, hye.symm, ?_⟩
  have hz : F.square K L p = F.pushedRay (θ j) ρ := by
    rw [← hye] at hc
    have h := hS.coord_rayCurve (j := j) (Ioc_subset_Icc_self hρ)
    rw [show (F.disc.shrink r hr hrR).coord ((F.disc.shrink r hr hrR).rayCurve θ j ρ) =
      F.disc.coord ((F.disc.shrink r hr hrR).rayCurve θ j ρ) from rfl, hc] at h
    ext i
    have hi := congrArg (fun z : Plane => z i) h
    fin_cases i <;> simp [pushedRay, Disc.shrink] at hi ⊢ <;> linarith
  rw [← hz]
  exact ((F.mem_square_iff hL).1 (mem_image_of_mem _ hp)).2

/-- **The square over a star may be added**, if each ray is on its edge only once. -/
theorem fills_star [T2Space X] (hG : (𝓡∂ 2).boundary X ⊆ G) (a : Fin n → ℝ)
    (hedge : ∀ j, ∀ ρ ∈ Ioc 0 r, |F.height K (F.pushedRay (θ j) ρ)| ≤ L →
      ¬ (|F.pushedRay (θ j) ρ 0 - 1| < 2 * L ∧ |F.height K (F.pushedRay (θ j) ρ)| < L) →
        ρ = a j) :
    Net.Fills G (c.push ⁻¹' ((F.disc.coord.symm ∘ F.square K L) '' unitSquare)) := by
  set W := F.disc.shrink r hr hrR with hW
  refine F.fills_square hK hL hLr hrR hG
    ((finite_range fun j => polar F.disc.centre (a j) (θ j (a j))).subset ?_)
  rintro z ⟨hz0, hzL, hzh, hne, hzG⟩
  have habs : |z 1 - F.disc.centre 1| ≤ L + K * (2 * L) := by
    have h := abs_sub (F.height K (z + !₂[1, 0])) (K * z 0)
    rw [abs_mul K, abs_of_nonneg hK, abs_of_pos hz0] at h
    have h' : F.height K (z + !₂[1, 0]) - K * z 0 = F.sign * (z 1 - F.disc.centre 1) := by
      simp [height]
    rw [h', abs_mul, F.abs_sign, one_mul] at h
    linarith [mul_le_mul_of_nonneg_left hzL hK]
  have hb : z ∈ closedBall F.disc.centre r := by
    rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left hr.le]
    simp only [PiLp.sub_apply, F.centre_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hz0]
    nlinarith [abs_nonneg (z 1 - F.disc.centre 1)]
  have hT : z ∈ W.coord.target := W.mem_target hb hz0.le
  have hcz : W.coord (F.disc.coord.symm z) = z := W.coord.right_inv hT
  have hyW : F.disc.coord.symm z ∈ W.carrier :=
    ⟨W.coord_source ▸ W.coord.map_target hT, by rw [mem_preimage, hcz]; exact hb⟩
  obtain ⟨j, ρ, hρ, hye⟩ := hS.exists_rayCurve_eq ⟨hzG, hyW⟩ fun e => by
    have := congrArg W.coord e
    rw [hcz, W.coord_centrePt] at this
    rw [this] at hz0
    exact hz0.ne' F.centre_zero
  have hzp : polar F.disc.centre ρ (θ j ρ) = z :=
    (hS.coord_rayCurve (Ioc_subset_Icc_self hρ)).symm.trans ((congrArg W.coord hye).trans hcz)
  have hP : F.pushedRay (θ j) ρ = z + !₂[1, 0] := by rw [pushedRay, hzp]
  have hρa := hedge j ρ hρ (hP ▸ hzh) fun hin => hne (by
    rw [hP] at hin
    simpa [abs_of_pos hz0] using hin)
  exact ⟨j, by simp only [← hρa, hzp]⟩

end BoundaryFrame

end DefectTQFT.FRS

end
