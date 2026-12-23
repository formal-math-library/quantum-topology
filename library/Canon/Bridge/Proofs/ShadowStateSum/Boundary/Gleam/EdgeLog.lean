/-
The logarithm comparing the side coordinates at the two ends of an edge.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.TriangleStar
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube

/-!
# Along an edge

At an edge of a triangle the side coordinates of its two ends that vanish on the same two
triangles differ, off these in the star of the edge, by a function with a logarithm: round the
inside of the triangle they follow the normal coordinates, whose ratio has one.

## Main definitions

* `Canon.ShadowRow.edgeDomain`: the star of an edge off two triangles.

## Main results

* `Canon.ShadowRow.IsSetting.exists_edgeLog`: the logarithm.
* `Canon.ShadowRow.IsSetting.exists_edgeConst`: how it differs from that of the triangle.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open faces properly above `e` other than `t` and `r`. -/
def edgeDomain (K : SimplicialComplex ℝ E) (e t r : Finset E) : Set E :=
  openStarDiff K e \ (openFace t ∪ openFace r)

/-- A function on a product of a convex set and a punctured disc with a logarithm round one loop
has one. -/
theorem exists_log_prod_of_loop {S : Set ℂ} (hS : Convex ℝ S) {R : ℝ} (hR : 0 < R)
    {F : ℂ × ℂ → ℂ} (hF : ContinuousOn F (S ×ˢ (ball 0 R \ {0})))
    (hF0 : ∀ z ∈ S ×ˢ (ball (0 : ℂ) R \ {0}), F z ≠ 0) {u : ℂ} (hu : u ∈ S) {d : ℝ} (hd : 0 < d)
    (hdR : d < R) {L : ℂ → ℂ} (hL : ContinuousOn L (sphere 0 d))
    (hLe : ∀ θ ∈ sphere (0 : ℂ) d, Complex.exp (L θ) = F (u, θ)) :
    ∃ l : ℂ × ℂ → ℂ, ContinuousOn l (S ×ˢ (ball 0 R \ {0})) ∧
      ∀ z ∈ S ×ˢ (ball (0 : ℂ) R \ {0}), Complex.exp (l z) = F z := by
  obtain ⟨m, l, hl, hlF⟩ := Complex.exists_zpow_mul_exp hS hR hF hF0
  refine ⟨l, hl, fun z hz => ?_⟩
  let γ : unitInterval → ℂ := fun t => (d : ℂ) * Complex.exp (2 * π * Complex.I * t)
  have hγ : Continuous γ := by fun_prop
  have hγn : ∀ t, γ t ∈ sphere (0 : ℂ) d := fun t => by
    simp [γ, Complex.norm_exp, abs_of_pos hd]
  have hmem : ∀ t, (u, γ t) ∈ S ×ˢ (ball (0 : ℂ) R \ {0}) := fun t => ⟨hu, by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 (hγn t)]; exact hdR,
    ne_zero_of_mem_sphere hd.ne' ⟨_, hγn t⟩⟩
  have e1 := Complex.logChange_zpow_mul_exp (S := S ×ˢ (ball (0 : ℂ) R \ {0}))
    (fun z hz => hz.2.2) hl hlF (γ := fun t => (u, γ t)) (continuous_const.prodMk hγ) hmem
  have e2 : Complex.logChange (fun t => F (u, γ t)) = L (γ 1) - L (γ 0) :=
    Complex.logChange_eq (hL.comp_continuous hγ hγn) fun t => hLe _ (hγn t)
  have hone : Complex.logChange γ = 2 * π * Complex.I := by
    rw [Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hd.ne') (by fun_prop)
      fun t => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  have hloop : γ 1 = γ 0 := by simp [γ, Complex.exp_two_pi_mul_I]
  rw [e2, hloop, sub_self, hone, sub_self, add_zero] at e1
  have hm : m = 0 := by
    exact_mod_cast (mul_eq_zero.1 e1.symm).resolve_right Complex.two_pi_I_ne_zero
  have := hlF z hz
  rw [hm, zpow_zero, one_mul] at this
  exact this.symm

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ κ' : Fin 3} {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ σ' : ℝ} {v w : E} {p : Fin 3 → E}
  {r : Finset E} {x : E}

omit [DecidableEq E] in
/-- The domain shrinks towards the points of the edge. -/
theorem lineMap_mem_edgeDomain {e t : Finset E} {x₁ : E} (ht : t ∈ K.faces) (hr : r ∈ K.faces)
    (hx₁ : x₁ ∈ convexHull ℝ (e : Set E)) (hx : x ∈ edgeDomain K e t r) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) : AffineMap.lineMap x₁ x c ∈ edgeDomain K e t r := by
  obtain ⟨⟨s, hs, hes, hxs⟩, hn⟩ := hx
  have hmem := lineMap_mem_openFace (convexHull_mono (Finset.coe_subset.2 hes.subset) hx₁) hxs hc
  refine ⟨⟨s, hs, hes, hmem⟩, ?_⟩
  rintro (h | h)
  · exact hn (.inl (face_eq_of_mem_openFace hs ht hmem h ▸ hxs))
  · exact hn (.inr (face_eq_of_mem_openFace hs hr hmem h ▸ hxs))

variable (h : IsSetting oW X T K g) (hA : IsCornerFrame X (g v) κ A p)
  (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) (hw : w ∈ range p) (hvw : v ≠ w)

include hA in
/-- On the closed triangle the side coordinate vanishes. -/
theorem IsCornerFrame.sideCoord_eq_zero
    (hx : x ∈ convexHull ℝ ((Finset.univ.image p : Finset E) : Set E)) :
    sideCoord κ σ (cornerCoord A (g v) x) = 0 := by
  obtain ⟨h2, h3, hφ⟩ := hA.inSheet x (by simpa using hx)
  exact sideCoord_eq_zero_iff.2 ⟨by rw [h2, hφ, mul_zero], h3⟩

include hp hv hw hvw

/-- The edge is properly inside the triangle. -/
theorem edge_ssubset : ({v, w} : Finset E) ⊂ (Finset.univ.image p) := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simpa using hv
    · rw [Finset.mem_singleton.1 hu]; simpa using hw
  · have := congrArg Finset.card e
    rw [Finset.card_image_of_injective _ hp.1, Finset.card_pair hvw] at this
    simp at this

/-- The star of the triangle lies in the domain. -/
theorem openStarDiff_subset_edgeDomain (hr : r ∈ K.faces) (hr3 : r.card ≤ 3) :
    openStarDiff K (Finset.univ.image p) ⊆ edgeDomain K {v, w} (Finset.univ.image p) r := by
  rintro x ⟨s, hs, hts, hxs⟩
  refine ⟨⟨s, hs, (edge_ssubset hp hv hw hvw).trans hts, hxs⟩, ?_⟩
  have ht : (Finset.univ.image p) ∈ K.faces := hp.2.1
  have hcard : 3 < s.card := by
    have := Finset.card_lt_card hts
    rwa [Finset.card_image_of_injective _ hp.1] at this
  rintro (hx | hx)
  · exact hts.ne (face_eq_of_mem_openFace hs ht hxs hx).symm
  · rw [← face_eq_of_mem_openFace hs hr hxs hx] at hr3
    omega

variable
  (hzero : ∀ x ∈ openStarDiff K {v, w},
    sideCoord κ σ (cornerCoord A (g v) x) = 0 ↔ x ∈ openFace (Finset.univ.image p) ∪ openFace r)
  (hσ : |σ| = 1)

omit hw hvw in
include h hzero hσ in
/-- In the domain the signed side coordinate has no zeros and is continuous. -/
theorem IsSetting.signedSide_edgeDomain :
    ContinuousOn (signedSide A (g v) κ σ) (edgeDomain K {v, w} (Finset.univ.image p) r) ∧
      ∀ x ∈ edgeDomain K {v, w} (Finset.univ.image p) r, signedSide A (g v) κ σ x ≠ 0 := by
  refine ⟨(h.continuousOn_signedSide (mem_of_mem_range hp hv) A κ σ).mono fun x hx =>
    h.openStarDiff_subset_image (mem_of_mem_range hp hv) (Finset.mem_insert_self v _) hx.1,
    fun x hx => mul_ne_zero ?_ fun e => hx.2 ((hzero x hx.1).1 e)⟩
  exact Complex.ofReal_ne_zero.2 fun e => by simp [e] at hσ

include h hA hzero in
/-- A box about an inner point of the edge lying in the domain. -/
theorem IsSetting.exists_edgeBox {x₁ : E} (hx₁ : x₁ ∈ openFace ({v, w} : Finset E)) :
    ∃ q : ℂ × ℂ → Fin 4 → ℝ, ∃ R > 0, Continuous q ∧
      (∀ y ∈ g v '' Icc (-1) 1, q (LineField.planeCoord (cornerCoord A (g v) y),
        sideCoord κ σ (cornerCoord A (g v) y)) = LineField.cubeCoord (g v) y) ∧
      ∀ z ∈ closedBall (LineField.planeCoord (cornerCoord A (g v) x₁)) (R / 2) ×ˢ
          (ball (0 : ℂ) R \ {0}),
        q z ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g v (q z) ∈ edgeDomain K {v, w} (Finset.univ.image p) r := by
  have hvX := mem_of_mem_range hp hv
  have het := edge_ssubset hp hv hw hvw
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed hp.2.1 het.subset (Finset.insert_nonempty _ _)
  have hx₁t : x₁ ∈ convexHull ℝ ((Finset.univ.image p : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.2 het.subset) (openFace_subset_convexHull _ hx₁)
  set u₁ := LineField.planeCoord (cornerCoord A (g v) x₁)
  let e := LinearMap.equivOfDetNeZero A hA.frame.det_pos.ne'
  let q : ℂ × ℂ → Fin 4 → ℝ := fun z => e.symm (shearPoint κ σ z)
  have hqc : Continuous q := e.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_shearPoint κ σ)
  have hqΘ : ∀ y ∈ g v '' Icc (-1) 1, q (LineField.planeCoord (cornerCoord A (g v) y),
      sideCoord κ σ (cornerCoord A (g v) y)) = LineField.cubeCoord (g v) y := fun y _ => by
    simp only [q, shearPoint_coords]
    exact e.symm_apply_apply _
  have hx₁i : x₁ ∈ g v '' Icc (-1) 1 :=
    h.convexHull_subset_image hvX he (subset_convexHull ℝ _ (by simp))
      (openFace_subset_convexHull _ hx₁)
  have hq0 : q (u₁, 0) = LineField.cubeCoord (g v) x₁ := by
    rw [← hqΘ x₁ hx₁i, hA.sideCoord_eq_zero hx₁t]
  obtain ⟨O, hO, hxO, hOsub⟩ := exists_star_nhds h.isManifold.1 he hx₁
  have hgc : ContinuousOn (g v) (ball 0 1) :=
    (h.isPositiveCube v hvX).1.continuousOn.mono (closedBall_zero_one_eq ▸ ball_subset_closedBall)
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1
    ((hgc.isOpen_inter_preimage isOpen_ball hO).preimage hqc) (u₁, 0)
    ⟨hq0 ▸ h.cubeCoord_mem_ball hvX he (Finset.mem_insert_self v _) hx₁,
      show g v (q (u₁, 0)) ∈ O by rw [hq0, (IsSetting.cubeCoord_spec hx₁i).2]; exact hxO⟩
  refine ⟨q, R, hR, hqc, hqΘ, fun z hz => ?_⟩
  obtain ⟨hb, hzO⟩ := hRV (show z ∈ ball (u₁, (0 : ℂ)) R by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hz.1 (half_lt_self hR), hz.2.1⟩)
  have hzc : q z ∈ Icc (-1 : Fin 4 → ℝ) 1 := closedBall_zero_one_eq ▸ ball_subset_closedBall hb
  refine ⟨hzc, ?_⟩
  obtain ⟨s, hs, hes, hzs⟩ := hOsub _ ⟨h.isSubdivision.space_eq.symm.subset
    (h.image_subset v hvX (mem_image_of_mem _ hzc)), hzO⟩
  have hξ : cornerCoord A (g v) (g v (q z)) = shearPoint κ σ z := by
    rw [cornerCoord, LineField.cubeCoord,
      (h.isPositiveCube v hvX).1.1.leftInvOn_invFunOn hzc]
    exact e.apply_symm_apply _
  have hside : sideCoord κ σ (cornerCoord A (g v) (g v (q z))) ≠ 0 := by
    rw [hξ, sideCoord_shearPoint]
    exact hz.2.2
  have hstar : g v (q z) ∈ openStarDiff K {v, w} := by
    refine ⟨s, hs, Finset.ssubset_iff_subset_ne.2 ⟨hes, fun e' => hside ?_⟩, hzs⟩
    exact hA.sideCoord_eq_zero (convexHull_mono (Finset.coe_subset.2 het.subset)
      (e'.symm ▸ openFace_subset_convexHull s hzs :
        g v (q z) ∈ convexHull ℝ ((({v, w} : Finset E)) : Set E)))
  exact ⟨hstar, fun hm => hside ((hzero _ hstar).2 hm)⟩

include h hA in
/-- A loop round an inner point of the triangle inside such a box. -/
theorem IsSetting.exists_edgeLoop {x₁ : E} (hx₁ : x₁ ∈ openFace ({v, w} : Finset E))
    {q : ℂ × ℂ → Fin 4 → ℝ} {R : ℝ} (hR : 0 < R) (hq : Continuous q)
    (hqΘ : ∀ y ∈ g v '' Icc (-1) 1, q (LineField.planeCoord (cornerCoord A (g v) y),
      sideCoord κ σ (cornerCoord A (g v) y)) = LineField.cubeCoord (g v) y)
    (hbox : ∀ z ∈ closedBall (LineField.planeCoord (cornerCoord A (g v) x₁)) (R / 2) ×ˢ
        (ball (0 : ℂ) R \ {0}),
      q z ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g v (q z) ∈ edgeDomain K {v, w} (Finset.univ.image p) r) :
    ∃ u₂ ∈ closedBall (LineField.planeCoord (cornerCoord A (g v) x₁)) (R / 2), ∃ d > 0, d < R ∧
      ∀ θ ∈ sphere (0 : ℂ) d, g v (q (u₂, θ)) ∈ openStarDiff K (Finset.univ.image p) := by
  have hvX := mem_of_mem_range hp hv
  have ht := hp.2.1
  have hx₁t : x₁ ∈ convexHull ℝ ((Finset.univ.image p : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (edge_ssubset hp hv hw hvw).subset)
      (openFace_subset_convexHull _ hx₁)
  have hvt : v ∈ Finset.univ.image p := by simpa using hv
  have htsub := h.convexHull_subset_image hvX ht (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt))
  set u₁ := LineField.planeCoord (cornerCoord A (g v) x₁)
  obtain ⟨x₀, hx₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht)
  have hc : ContinuousOn (fun c : ℝ =>
      LineField.planeCoord (cornerCoord A (g v) (AffineMap.lineMap x₁ x₀ c))) (Icc 0 1) :=
    continuous_planeCoord.comp_continuousOn
      ((h.continuousOn_cornerCoord hvX A).comp AffineMap.lineMap_continuous.continuousOn
        fun c hc => htsub ((convex_convexHull ℝ _).lineMap_mem hx₁t
          (openFace_subset_convexHull _ hx₀) hc))
  obtain ⟨ε, hε, hεc⟩ := Metric.continuousOn_iff.1 hc 0 (left_mem_Icc.2 zero_le_one) (R / 2)
    (half_pos hR)
  set c := min (ε / 2) 1
  have hc01 : c ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩
  have hcR := (hεc c (Ioc_subset_Icc_self hc01) (by
    rw [Real.dist_0_eq_abs, abs_of_pos hc01.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))).le
  rw [AffineMap.lineMap_apply_zero] at hcR
  set x₂ := AffineMap.lineMap x₁ x₀ c
  have hx₂ : x₂ ∈ openFace (Finset.univ.image p) := lineMap_mem_openFace hx₁t hx₀ hc01
  have hx₂t := openFace_subset_convexHull _ hx₂
  set u₂ := LineField.planeCoord (cornerCoord A (g v) x₂)
  have hq₂ : q (u₂, 0) = LineField.cubeCoord (g v) x₂ := by
    rw [← hqΘ x₂ (htsub hx₂t), hA.sideCoord_eq_zero hx₂t]
  obtain ⟨O, hO, hxO, hOsub⟩ := exists_star_nhds h.isManifold.1 ht hx₂
  have hgc : ContinuousOn (g v) (ball 0 1) :=
    (h.isPositiveCube v hvX).1.continuousOn.mono (closedBall_zero_one_eq ▸ ball_subset_closedBall)
  obtain ⟨S, hS, hSV⟩ := Metric.isOpen_iff.1
    ((hgc.isOpen_inter_preimage isOpen_ball hO).preimage hq) (u₂, 0)
    ⟨hq₂ ▸ h.cubeCoord_mem_ball hvX ht hvt hx₂,
      show g v (q (u₂, 0)) ∈ O by rw [hq₂, (IsSetting.cubeCoord_spec (htsub hx₂t)).2]; exact hxO⟩
  refine ⟨u₂, hcR, min R S / 2, half_pos (lt_min hR hS), ?_, fun θ hθ => ?_⟩
  · exact (half_lt_self (lt_min hR hS)).trans_le (min_le_left _ _)
  have hθn : ‖θ‖ = min R S / 2 := mem_sphere_zero_iff_norm.1 hθ
  have hθ2 : ‖θ‖ < R ∧ ‖θ‖ < S := hθn ▸ lt_min_iff.1 (half_lt_self (lt_min hR hS))
  have hθ0 : θ ≠ 0 := norm_pos_iff.1 (hθn ▸ half_pos (lt_min hR hS))
  obtain ⟨hzc, hzD⟩ := hbox (u₂, θ) ⟨hcR, mem_ball_zero_iff.2 hθ2.1, hθ0⟩
  obtain ⟨-, hzO⟩ := hSV (show (u₂, θ) ∈ ball (u₂, (0 : ℂ)) S by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self, dist_zero_right]
    exact ⟨hS, hθ2.2⟩)
  obtain ⟨s, hs, hts, hzs⟩ := hOsub _ ⟨h.isSubdivision.space_eq.symm.subset
    (h.image_subset v hvX (mem_image_of_mem _ hzc)), hzO⟩
  exact ⟨s, hs, Finset.ssubset_iff_subset_ne.2 ⟨hts, fun e' =>
    hzD.2 (.inl (e' ▸ hzs))⟩, hzs⟩

variable (hA' : IsCornerFrame X (g w) κ' A' p)

  (hzero' : ∀ x ∈ openStarDiff K {v, w},
    sideCoord κ' σ' (cornerCoord A' (g w) x) = 0 ↔ x ∈ openFace (Finset.univ.image p) ∪ openFace r)
  (hσ' : |σ'| = 1)

omit hvw in
include h hA hA' hσ hσ' in
/-- Round the inside of the triangle the two signed side coordinates differ by an exponential. -/
theorem IsSetting.exists_log_signedSide_div [FiniteDimensional ℝ E]
    (hn : ∀ x ∈ openStarDiff K (Finset.univ.image p), signedSide A (g v) κ σ x ≠ 0)
    (hn' : ∀ x ∈ openStarDiff K (Finset.univ.image p), signedSide A' (g w) κ' σ' x ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L (openStarDiff K (Finset.univ.image p)) ∧
      ∀ x ∈ openStarDiff K (Finset.univ.image p),
        Complex.exp (L x) = signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x := by
  obtain ⟨l₀, hl₀, hl₀e⟩ := h.exists_log_cornerNormal hA hA' hp hv hw
  obtain ⟨lv, hlv, hlve, -⟩ := h.exists_log_sideRatio hA hp hv fun x hx =>
    right_ne_zero_of_mul (hn x hx)
  obtain ⟨lw, hlw, hlwe, -⟩ := h.exists_log_sideRatio hA' hp hw fun x hx =>
    right_ne_zero_of_mul (hn' x hx)
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e => by simp [e] at hσ
  have hσ0' : (σ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun e => by simp [e] at hσ'
  refine ⟨fun x => l₀ x + lw x - lv x + Complex.log ((σ' : ℂ) / σ),
    ((hl₀.add hlw).sub hlv).add continuousOn_const, fun x hx => ?_⟩
  simp only [signedSide]
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_add,
    Complex.exp_log (div_ne_zero hσ0' hσ0), hl₀e x hx, hlve x hx, hlwe x hx]
  have := (h.openStarDiff_spec hA hp hv hx).2
  have := (h.openStarDiff_spec hA' hp hw hx).2
  have := right_ne_zero_of_mul (hn x hx)
  field_simp

include h hA hzero hσ hA' hzero' hσ'

/-- **The logarithm along an edge.** -/
theorem IsSetting.exists_edgeLog [FiniteDimensional ℝ E] (hr : r ∈ K.faces) (hr3 : r.card ≤ 3) :
    ∃ Λ : E → ℂ, ContinuousOn Λ (edgeDomain K {v, w} (Finset.univ.image p) r) ∧
      ∀ x ∈ edgeDomain K {v, w} (Finset.univ.image p) r,
        Complex.exp (Λ x) = signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x := by
  set D := edgeDomain K {v, w} (Finset.univ.image p) r
  set F : E → ℂ := fun x => signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x
  have ht : Finset.univ.image p ∈ (restrict K X).faces := hp.2
  have hvX := mem_of_mem_range hp hv
  have hsub := openStarDiff_subset_edgeDomain (K := K) hp hv hw hvw hr hr3
  obtain ⟨hc1, hn1⟩ := h.signedSide_edgeDomain hp hv hzero hσ
  obtain ⟨hc2, hn2⟩ : ContinuousOn (signedSide A' (g w) κ' σ') D ∧
      ∀ x ∈ D, signedSide A' (g w) κ' σ' x ≠ 0 := by
    have := h.signedSide_edgeDomain (κ := κ') (A := A') (w := v) hp hw (r := r)
      (σ := σ') (by rw [Finset.pair_comm]; exact hzero') hσ'
    rwa [Finset.pair_comm] at this
  have hFc : ContinuousOn F D := hc2.div hc1 hn1
  have hF0 : ∀ x ∈ D, F x ≠ 0 := fun x hx => div_ne_zero (hn2 x hx) (hn1 x hx)
  obtain ⟨L₂, hL₂, hL₂e⟩ := h.exists_log_signedSide_div hA hp hv hw hσ hA' hσ'
    (fun x hx => hn1 x (hsub hx)) fun x hx => hn2 x (hsub hx)
  -- a box about an inner point of the edge
  have het := edge_ssubset hp hv hw hvw
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed ht.1 het.subset (Finset.insert_nonempty _ _)
  obtain ⟨x₁, hx₁⟩ := openFace_nonempty (K.nonempty_of_mem_faces he)
  obtain ⟨q, R, hR, hq, hqΘ, hbox⟩ := h.exists_edgeBox hA hp hv hw hvw hzero hx₁
  obtain ⟨u₂, hu₂, d, hd, hdR, hloop⟩ :=
    h.exists_edgeLoop hA hp hv hw hvw hx₁ hR hq hqΘ hbox
  have hgq : ContinuousOn (fun z => g v (q z)) (q ⁻¹' Icc (-1) 1) :=
    (h.isPositiveCube v hvX).1.continuousOn.comp hq.continuousOn fun _ hz => hz
  obtain ⟨l, hl, hlF⟩ := exists_log_prod_of_loop (convex_closedBall _ _) hR
    (F := fun z => F (g v (q z)))
    (hFc.comp (hgq.mono fun z hz => (hbox z hz).1) fun z hz => (hbox z hz).2)
    (fun z hz => hF0 _ (hbox z hz).2) hu₂ hd hdR
    (L := fun θ => L₂ (g v (q (u₂, θ))))
    (hL₂.comp (hgq.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      fun θ hθ => (hbox _ ⟨hu₂, by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hθ]; exact hdR,
        fun e => ne_zero_of_mem_sphere hd.ne' ⟨θ, hθ⟩ (mem_singleton_iff.1 e)⟩).1) hloop)
    fun θ hθ => hL₂e _ (hloop θ hθ)
  -- near the point, and by shrinking everywhere
  let Θ : E → ℂ × ℂ := fun y =>
    (LineField.planeCoord (cornerCoord A (g v) y), sideCoord κ σ (cornerCoord A (g v) y))
  have himg : ∀ y ∈ D, y ∈ g v '' Icc (-1) 1 := fun y hy =>
    h.openStarDiff_subset_image hvX (Finset.mem_insert_self v _) hy.1
  have hx₁i : x₁ ∈ g v '' Icc (-1) 1 :=
    h.convexHull_subset_image hvX he (subset_convexHull ℝ _ (by simp))
      (openFace_subset_convexHull _ hx₁)
  have hΘc : ContinuousOn Θ (g v '' Icc (-1) 1) :=
    ((continuous_planeCoord.comp_continuousOn (h.continuousOn_cornerCoord hvX A)).prodMk
      ((continuous_sideCoord κ σ).comp_continuousOn (h.continuousOn_cornerCoord hvX A)))
  obtain ⟨U, hU, hxU, hUsub⟩ := mem_nhdsWithin.1 ((hΘc x₁ hx₁i).preimage_mem_nhdsWithin
    (prod_mem_nhds (ball_mem_nhds _ (half_pos hR)) (ball_mem_nhds _ hR)))
  have hside₁ : sideCoord κ σ (cornerCoord A (g v) x₁) = 0 :=
    hA.sideCoord_eq_zero (convexHull_mono (Finset.coe_subset.2 het.subset)
      (openFace_subset_convexHull _ hx₁))
  have hΘ : ∀ y ∈ D ∩ U, Θ y ∈ closedBall (LineField.planeCoord (cornerCoord A (g v) x₁)) (R / 2) ×ˢ
      (ball (0 : ℂ) R \ {0}) := fun y hy => by
    obtain ⟨h1, h2⟩ := hUsub ⟨hy.2, himg y hy.1⟩
    rw [hside₁] at h2
    exact ⟨ball_subset_closedBall h1, h2, fun e' => hy.1.2 ((hzero y hy.1.1).1 e')⟩
  have hbd : Bornology.IsBounded D :=
    ((h.isManifold.1.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded).subset fun y hy => by
        obtain ⟨s, hs, -, hys⟩ := hy.1
        exact mem_biUnion hs (openFace_subset_convexHull s hys)
  obtain ⟨Λ, hΛ, hΛe, -⟩ := exists_log_toward (F := F) (l := fun y => l (Θ y)) hbd
    (fun y hy c hc => lineMap_mem_edgeDomain ht.1 hr (openFace_subset_convexHull _ hx₁) hy hc)
    hFc hF0 (hU.mem_nhds hxU)
    (hl.comp (hΘc.mono fun y hy => himg y hy.1) hΘ)
    fun y hy => by
      rw [hlF _ (hΘ y hy), hqΘ y (himg y hy.1), (IsSetting.cubeCoord_spec (himg y hy.1)).2]
  exact ⟨Λ, hΛ, hΛe⟩

/-- **The logarithm of the edge against that of the triangle.** -/
theorem IsSetting.exists_edgeConst [FiniteDimensional ℝ E] (hr : r ∈ K.faces) (hr3 : r.card ≤ 3)
    {Λ l₀ lv lw : E → ℂ} (hΛ : ContinuousOn Λ (edgeDomain K {v, w} (Finset.univ.image p) r))
    (hΛe : ∀ x ∈ edgeDomain K {v, w} (Finset.univ.image p) r,
      Complex.exp (Λ x) = signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x)
    (hl₀ : ContinuousOn l₀ (openStarDiff K (Finset.univ.image p)))
    (hl₀e : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (l₀ x) = cornerNormal A' (g w) x / cornerNormal A (g v) x)
    (hlv : ContinuousOn lv (openStarDiff K (Finset.univ.image p)))
    (hlve : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (lv x) = sideCoord κ σ (cornerCoord A (g v) x) / cornerNormal A (g v) x)
    (hlw : ContinuousOn lw (openStarDiff K (Finset.univ.image p)))
    (hlwe : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (lw x) = sideCoord κ' σ' (cornerCoord A' (g w) x) / cornerNormal A' (g w) x) :
    ∃ c : ℂ, ∀ x ∈ openStarDiff K (Finset.univ.image p), l₀ x + lw x - lv x - Λ x = c := by
  have ht3 : (Finset.univ.image p).card = 3 := by simp [Finset.card_image_of_injective _ hp.1]
  have hsub := openStarDiff_subset_edgeDomain (K := K) hp hv hw hvw hr hr3
  obtain ⟨-, hn1⟩ := h.signedSide_edgeDomain hp hv hzero hσ
  have hn2 : ∀ x ∈ edgeDomain K {v, w} (Finset.univ.image p) r, signedSide A' (g w) κ' σ' x ≠ 0 := by
    intro x hx
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 fun e => by simp [e] at hσ')
      fun e => hx.2 ((hzero' x hx.1).1 e)
  have hd : ∀ x ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (l₀ x + lw x - lv x - Λ x) = (σ : ℂ) / σ' := by
    intro x hx
    have := (h.openStarDiff_spec hA hp hv hx).2
    have := (h.openStarDiff_spec hA' hp hw hx).2
    have := hn1 x (hsub hx)
    have := hn2 x (hsub hx)
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, hl₀e x hx, hlve x hx, hlwe x hx,
      hΛe x (hsub hx)]
    simp only [signedSide, ne_eq, mul_eq_zero, not_or] at *
    obtain ⟨h1, h2⟩ : (σ : ℂ) ≠ 0 ∧ (σ' : ℂ) ≠ 0 := ⟨by tauto, by tauto⟩
    field_simp
    exact div_self (mul_ne_zero (hn2 x (hsub hx)).2 (hn1 x (hsub hx)).2)
  rcases (openStarDiff K (Finset.univ.image p)).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => by simp [h0] at hx⟩
  refine ⟨l₀ x₀ + lw x₀ - lv x₀ - Λ x₀, fun x hx => ?_⟩
  have := Complex.log_sub_log_eq_of_isPreconnected (h.isPreconnected_openStarDiff hp hv ht3)
    (ℓ₁ := fun x => l₀ x + lw x - lv x - Λ x) (ℓ₂ := fun _ => l₀ x₀ + lw x₀ - lv x₀ - Λ x₀)
    (((hl₀.add hlw).sub hlv).sub (hΛ.mono hsub)) continuousOn_const
    (fun y hy => by rw [hd y hy, hd x₀ hx₀]) hx₀ hx
  linear_combination this

end Canon.ShadowRow

end
