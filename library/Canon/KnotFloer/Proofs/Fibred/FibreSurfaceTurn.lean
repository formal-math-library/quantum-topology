/-
The turning of the sheet of a Seifert surface and of the tube about its boundary.
-/
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Lemmas.FloerApplications.KnotFibred.SheetFlow
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior

/-!
# Turning a sheet

Off a tube about the knot the sheet of a Seifert surface is the level over `1` of a map to the
circle.  A flow turns this map at unit speed near that level and rotates the tube, so it carries
the level onto the nearby ones and keeps the part outside each smaller tube.

## Main results

* `FarFloer.FibredDetection.IsSheetTurning`: the data (auxiliary).
* `FarFloer.FibredDetection.exists_isSheetTurning`: they exist for a surface exterior.
* `FarFloer.FibredDetection.exists_outerSide`: the outside of the tube of radius `3 / 4`.
* `FarFloer.FibredDetection.IsSheetTurning.exists_tangent_vector`: nearby levels are regular, also
  on the boundary of an invariant side.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function

noncomputable section

namespace FarFloer.FibredDetection

/-- A flow `Θ` that turns the map `φ` of the sphere at unit speed near its level over `1` outside
the tube of radius `3 / 4` and rotates the tube `σ` up to radius `3 / 2`, where `φ` is the
meridian angle. -/
structure IsSheetTurning (σ : Circle × ℂ → Canon.SphereThree) (φ : Canon.SphereThree → ℂ)
    (Θ : ℝ → Canon.SphereThree → Canon.SphereThree) (ε : ℝ) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding σ
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ
  contMDiff_map : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)), ‖φ x‖ = 1
  angle : ∀ z w, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (σ (z, w)) = w / (‖w‖ : ℂ)
  pos : 0 < ε
  lt_one : ε < 1
  contMDiff_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Canon.SphereThree => Θ p.1 p.2
  flow_zero : ∀ x, Θ 0 x = x
  flow_add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  rotate : ∀ (t : ℝ) z w, ‖w‖ ≤ 3 / 2 →
    Θ t (σ (z, w)) = σ (z, Complex.exp (t * Complex.I) * w)
  turn : ∀ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)), ‖φ x - 1‖ ≤ ε → ∀ t : ℝ, |t| ≤ ε →
    φ (Θ t x) = Complex.exp (t * Complex.I) * φ x

variable {σ : Circle × ℂ → Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {Θ : ℝ → Canon.SphereThree → Canon.SphereThree} {ε : ℝ}

namespace IsSheetTurning

/-- The flow is continuous in both variables. -/
theorem continuous_flow (h : IsSheetTurning σ φ Θ ε) :
    Continuous fun p : ℝ × Canon.SphereThree => Θ p.1 p.2 :=
  h.contMDiff_flow.continuous

/-- The flow back undoes the flow. -/
theorem flow_neg_apply (h : IsSheetTurning σ φ Θ ε) (t : ℝ) (x : Canon.SphereThree) :
    Θ (-t) (Θ t x) = x := by
  rw [← h.flow_add, neg_add_cancel, h.flow_zero]

/-- The flow undoes the flow back. -/
theorem flow_apply_neg (h : IsSheetTurning σ φ Θ ε) (t : ℝ) (x : Canon.SphereThree) :
    Θ t (Θ (-t) x) = x := by
  rw [← h.flow_add, add_neg_cancel, h.flow_zero]

/-- Each time of the flow is smooth. -/
theorem contMDiff_flow_apply (h : IsSheetTurning σ φ Θ ε) (t : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) :=
  h.contMDiff_flow.comp (contMDiff_const.prodMk contMDiff_id)

/-- A part of the tube that the rotations keep is kept by the flow. -/
theorem flow_mem_image_iff (h : IsSheetTurning σ φ Θ ε) {S : Set ℂ}
    (hS : S ⊆ closedBall 0 (3 / 2)) (hrot : ∀ w ∈ S, ∀ u : ℂ, ‖u‖ = 1 → u * w ∈ S) (t : ℝ)
    (x : Canon.SphereThree) : Θ t x ∈ σ '' (univ ×ˢ S) ↔ x ∈ σ '' (univ ×ˢ S) := by
  have key : ∀ (t : ℝ) (y : Canon.SphereThree),
      y ∈ σ '' (univ ×ˢ S) → Θ t y ∈ σ '' (univ ×ˢ S) := by
    rintro t _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    rw [h.rotate t z w (mem_closedBall_zero_iff.1 (hS hw))]
    exact ⟨_, ⟨trivial, hrot w hw _ (Complex.norm_exp_ofReal_mul_I t)⟩, rfl⟩
  exact ⟨fun hx => h.flow_neg_apply t x ▸ key (-t) _ hx, key t x⟩

/-- The flow keeps an open tube of radius at most `3 / 2`. -/
theorem flow_mem_ball_iff (h : IsSheetTurning σ φ Θ ε) {r : ℝ} (hr : r ≤ 3 / 2) (t : ℝ)
    (x : Canon.SphereThree) :
    Θ t x ∈ σ '' (univ ×ˢ ball (0 : ℂ) r) ↔ x ∈ σ '' (univ ×ˢ ball (0 : ℂ) r) :=
  h.flow_mem_image_iff (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))
    (fun w hw u hu => by
      rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
      exact mem_ball_zero_iff.1 hw) t x

/-- The flow keeps a closed tube of radius at most `3 / 2`. -/
theorem flow_mem_closedBall_iff (h : IsSheetTurning σ φ Θ ε) {r : ℝ} (hr : r ≤ 3 / 2) (t : ℝ)
    (x : Canon.SphereThree) :
    Θ t x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) r) ↔ x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) r) :=
  h.flow_mem_image_iff (closedBall_subset_closedBall hr)
    (fun w hw u hu => by
      rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul]
      exact mem_closedBall_zero_iff.1 hw) t x

/-- The flow turns a nearby level to another one. -/
theorem map_flow (h : IsSheetTurning σ φ Θ ε) {x : Canon.SphereThree}
    (hx : x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4))) {θ t : ℝ}
    (hφ : φ x = Complex.exp (θ * Complex.I)) (hθ : |θ| ≤ ε) (ht : |t| ≤ ε) :
    φ (Θ t x) = Complex.exp ((t + θ : ℝ) * Complex.I) := by
  rw [h.turn x hx ?_ t ht, hφ, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rw [hφ, mul_comm]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)).trans (by rwa [Real.norm_eq_abs])

/-- **Nearby levels are regular on invariant sides.**  On the manifold of a side that the flow
keeps and that misses the tube of radius `3 / 4`, a nearby level has at each point a vector of
non-zero angular speed, tangent to the boundary at a boundary point. -/
theorem exists_tangent_vector (h : IsSheetTurning σ φ Θ ε) {g : Canon.SphereThree → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ g x}]
    (hinv : ∀ r : Canon.SphereThree → {x // 0 ≤ g x}, (∀ x : {x // 0 ≤ g x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ g x})
    (hg : ∀ x, 0 ≤ g x → x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (hflow : ∀ (t : ℝ) x, 0 ≤ g x → 0 ≤ g (Θ t x))
    {G : C({x // 0 ≤ g x}, Circle)} (hG : ∀ x, (G x : ℂ) = φ x)
    (hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ)) {θ : ℝ} (hθ : |θ| ≤ ε)
    (x : {x // 0 ≤ g x}) (hx : G x = Circle.exp θ) :
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) G x X ≠ 0 := by
  classical
  let r : Canon.SphereThree → {x // 0 ≤ g x} := fun y => if hy : 0 ≤ g y then ⟨y, hy⟩ else x
  have hr : ∀ y : {x // 0 ≤ g x}, r y = y := fun y => dif_pos y.2
  let c : ℝ → {x // 0 ≤ g x} := fun t => ⟨Θ t x, hflow t x x.2⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    ((hinv r hr).comp_contMDiff
      (h.contMDiff_flow.comp (contMDiff_id.prodMk contMDiff_const)) fun t => hflow t x x.2).congr
      fun t => (hr ⟨Θ t x, hflow t x x.2⟩).symm
  obtain ⟨X, hX, hX1⟩ := Circle.angularSpeed_of_unit_curve (hGs.of_le (by simp)) (c := c)
    (Subtype.ext (h.flow_zero _)) (hc.mdifferentiableAt (by simp)) <| by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) h.pos] with t ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    apply Circle.ext
    rw [hG, Circle.coe_mul, Circle.coe_exp, hG,
      h.map_flow (hg x x.2) ((hG x).symm.trans (by rw [hx, Circle.coe_exp])) hθ ht,
      ← hG x, hx, Circle.coe_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  exact ⟨X, hX, by rw [hX1]; exact one_ne_zero⟩

end IsSheetTurning

variable {K : Canon.Knot} {F : Canon.SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Canon.Sutured.Piece Canon.SphereThree}

/-- A surface exterior has a turning of its sheet and tube. -/
theorem exists_isSheetTurning (hX : Canon.Sutured.IsSurfaceExterior F τ E φ) :
    ∃ Θ ε, IsSheetTurning (Canon.toSphereThree ∘ τ) φ Θ ε := by
  set σ : Circle × ℂ → Canon.SphereThree := Canon.toSphereThree ∘ τ
  obtain ⟨hT, -⟩ := hX.isSeifertFramedTube
  have hout : ∀ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1), 0 ≤ E.height x := fun x hx =>
    hX.side_eq.superset hx
  set Ω : Set Canon.SphereThree := (σ '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)))ᶜ
  set W : Set Canon.SphereThree := (σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))ᶜ
  have hσi : ∀ z w (S : Set ℂ), σ (z, w) ∈ σ '' (univ ×ˢ S) ↔ w ∈ S := fun z w S => by
    rw [hT.isOpenEmbedding.injective.mem_set_image]
    simp
  have hnorm : ∀ x ∈ Ω, ‖φ x‖ = 1 := fun x hx => by
    by_cases h1 : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h1
      have hw' : 1 / 2 < ‖w‖ := not_le.1 fun hle =>
        hx ((hσi z w _).2 (mem_closedBall_zero_iff.2 hle))
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      show ‖φ (Canon.toSphereThree (τ (z, w)))‖ = 1
      rw [hX.angle_tube z w hw' (by linarith), norm_div, Complex.norm_real, norm_norm,
        div_self (by linarith)]
    · exact hX.isSheet.norm_eq_one x (hout x h1)
  have hWΩ : W ⊆ Ω := compl_subset_compl.2 (image_mono
    (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))))
  have htube : ∀ z w, ‖w‖ < 2 → σ (z, w) ∈ Ω → φ (σ (z, w)) = w / (‖w‖ : ℂ) := fun z w hw hΩ =>
    hX.angle_tube z w (not_le.1 fun hle => hΩ ((hσi z w _).2 (mem_closedBall_zero_iff.2 hle))) hw
  have hreg : ∀ x ∈ W, φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := by
    intro x hxW hx1
    by_cases h1 : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h1
      have hw' : 3 / 4 ≤ ‖w‖ := not_lt.1 fun hlt =>
        hxW ((hσi z w _).2 (mem_ball_zero_iff.2 hlt))
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      have ha : ∀ s : ℝ, φ (σ (z, Complex.exp (s * Complex.I) * w)) =
          Complex.exp (s * Complex.I) * φ (σ (z, w)) := fun s => by
        have hn : ‖Complex.exp (s * Complex.I) * w‖ = ‖w‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        show φ (Canon.toSphereThree (τ _)) = _ * φ (Canon.toSphereThree (τ _))
        rw [hX.angle_tube z _ (by rw [hn]; linarith) (by rw [hn]; linarith),
          hX.angle_tube z w (by linarith) (by linarith), hn, mul_div_assoc]
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
          (fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) 0 :=
        ((hT.isLocalDiffeomorph _).contMDiffAt.comp (0 : ℝ)
          ((contMDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.mul
            contDiff_const).contMDiff) (0 : ℝ))).mdifferentiableAt (by simp)
      intro hd
      have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
        Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
      have hz : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (σ (z, w))
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
        hd ▸ ((him _).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show σ (z, w) = σ (z, Complex.exp ((0 : ℝ) * Complex.I) * w) by simp] at hz
      have hfun : ((fun y => (φ y).im) ∘ fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) =
          Real.sin := funext fun s => by
        rw [Function.comp_apply, ha, hx1, mul_one, Complex.exp_ofReal_mul_I_im]
      have hcomp : HasFDerivAt Real.sin (0 : ℝ →L[ℝ] ℝ) 0 := by
        rw [← hfun]
        exact hasMFDerivAt_iff_hasFDerivAt.1
          ((hz.comp (0 : ℝ) hc.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.zero_comp _))
      have h1 := DFunLike.congr_fun (hcomp.unique (Real.hasDerivAt_sin 0).hasFDerivAt) (1 : ℝ)
      exact zero_ne_one (α := ℝ) (h1.trans (by simp))
    · exact hX.isSheet.regular x (hout x h1) hx1
  obtain ⟨Θ, ε, hε, hs, h0, hadd, hrot, hturn⟩ := exists_sheetFlow hT.isOpenEmbedding
    hT.isLocalDiffeomorph hX.isSheet.contMDiff
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      hT.isOpenEmbedding.continuous).isClosed.isOpen_compl
    hnorm (hT.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact hWΩ hreg htube
  exact ⟨Θ, min ε (1 / 2), hT.isOpenEmbedding, hT.isLocalDiffeomorph, hX.isSheet.contMDiff,
    hnorm, hX.angle_tube, lt_min hε (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hs, h0, hadd, hrot,
    fun x hx hxε t ht => hturn x hx (hxε.trans (min_le_left _ _)) t (ht.trans (min_le_left _ _))⟩

/-- The outside of the tube of radius `3 / 4` of a surface exterior is a compact side. -/
theorem exists_outerSide (hX : Canon.Sutured.IsSurfaceExterior F τ E φ) :
    ∃ g : Canon.SphereThree → ℝ, Canon.Chartwise.IsCompactSide g ∧
      (∀ x, 0 ≤ g x ↔ x ∉ (Canon.toSphereThree ∘ τ) '' (univ ×ˢ ball (0 : ℂ) (3 / 4))) ∧
      ∀ x, g x = 0 ↔ x ∈ (Canon.toSphereThree ∘ τ) '' (univ ×ˢ sphere (0 : ℂ) (3 / 4)) := by
  set σ : Circle × ℂ → Canon.SphereThree := Canon.toSphereThree ∘ τ
  obtain ⟨hT, -⟩ := hX.isSeifertFramedTube
  have hσi : ∀ z w (S : Set ℂ), σ (z, w) ∈ σ '' (univ ×ˢ S) ↔ w ∈ S := fun z w S => by
    rw [hT.isOpenEmbedding.injective.mem_set_image]
    simp
  have hval : ∀ z w, ‖w‖ < 2 → E.height (σ (z, w)) + 7 / 16 = ‖w‖ ^ 2 - 9 / 16 := fun z w hw => by
    show E.height (Canon.toSphereThree (τ (z, w))) + 7 / 16 = _
    rw [hX.height_tube z w hw]
    ring
  have hcases : ∀ x, (∃ z w, ‖w‖ < 2 ∧ σ (z, w) = x) ∨
      x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 2) ∧ 1 ≤ E.height x := fun x => by
    by_cases h : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 2)
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
      exact .inl ⟨z, w, mem_ball_zero_iff.1 hw, rfl⟩
    · exact .inr ⟨h, hX.one_le_height x h⟩
  have hzero : ∀ x, E.height x + 7 / 16 = 0 ↔ x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) (3 / 4)) := by
    intro x
    rcases hcases x with ⟨z, w, hw, rfl⟩ | ⟨h, h1⟩
    · rw [hval z w hw, hσi, mem_sphere_zero_iff_norm]
      constructor <;> intro h <;> nlinarith [norm_nonneg w]
    · exact iff_of_false (by linarith) fun hx => h (image_mono
        (prod_mono subset_rfl (sphere_subset_closedBall.trans (closedBall_subset_ball
          (by norm_num)))) hx)
  refine ⟨fun x => E.height x + 7 / 16, ⟨E.isCompactSide.contMDiff.add contMDiff_const,
    fun x hx => ?_, (isClosed_le continuous_const
      (E.isCompactSide.contMDiff.continuous.add continuous_const)).isCompact⟩,
    fun x => ?_, hzero⟩
  · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := (hzero x).1 hx
    rw [mem_sphere_zero_iff_norm] at hw
    intro hd
    have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => E.height y + 7 / 16 :=
      E.isCompactSide.contMDiff.add contMDiff_const
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => σ (z, (s : ℂ) * w)) 1 :=
      ((hT.isLocalDiffeomorph _).contMDiffAt.comp (1 : ℝ)
        ((contMDiff_const.prodMk (Complex.ofRealCLM.contDiff.mul
          contDiff_const).contMDiff) (1 : ℝ))).mdifferentiableAt (by simp)
    have hz : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => E.height y + 7 / 16) (σ (z, w))
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      hd ▸ ((hgs _).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show σ (z, w) = σ (z, ((1 : ℝ) : ℂ) * w) by simp] at hz
    have hev : ((fun y => E.height y + 7 / 16) ∘ fun s : ℝ => σ (z, (s : ℂ) * w)) =ᶠ[𝓝 1]
        fun s => s ^ 2 * (9 / 16) - 9 / 16 := by
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
        with s hs
      have hn : ‖(s : ℂ) * w‖ = s * (3 / 4) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, hw]
      rw [Function.comp_apply, hval z _ (by rw [hn]; linarith [hs.2]), hn]
      ring
    have hcomp : HasFDerivAt (fun s : ℝ => s ^ 2 * (9 / 16) - 9 / 16) (0 : ℝ →L[ℝ] ℝ) 1 :=
      (hasMFDerivAt_iff_hasFDerivAt.1
        ((hz.comp (1 : ℝ) hc.hasMFDerivAt).congr_mfderiv
          (ContinuousLinearMap.zero_comp _))).congr_of_eventuallyEq hev.symm
    have h1 := DFunLike.congr_fun (hcomp.unique
      (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (9 / 16)).sub_const (9 / 16)).hasFDerivAt) (1 : ℝ)
    simp at h1
  · rcases hcases x with ⟨z, w, hw, rfl⟩ | ⟨h, h1⟩
    · show 0 ≤ E.height (σ (z, w)) + 7 / 16 ↔ _
      rw [hval z w hw, hσi, mem_ball_zero_iff, not_lt]
      constructor <;> intro h <;> nlinarith [norm_nonneg w]
    · exact iff_of_true (by linarith) fun hx => h (image_mono
        (prod_mono subset_rfl (ball_subset_ball (by norm_num))) hx)

end FarFloer.FibredDetection
