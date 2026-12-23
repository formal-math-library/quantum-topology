/-
The rotation of the plane points of an edge along an isotopy of its fibre.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.FibreTurning
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeLog
import Canon.Lemmas.Topology.LogHalfPlanes

/-!
# Rotation along an edge

Along an isotopy of the fibre of an edge that carries halves to halves, the signed side coordinate
at the far end, turned back by the logarithm along the edge, rotates all points in the plane at
the near end by the same angle.

## Main definitions

* `Canon.ShadowRow.edgeRotation`: the angle.

## Main results

* `Canon.ShadowRow.IsSetting.edgeRotation_eq`: it is the same at all points in the plane.
* `Canon.ShadowRow.IsSetting.exists_edgeLog_anchored`: with the logarithm real on a third triangle,
  it vanishes.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The change of the argument of the signed side coordinate at the far end along the track of
`P`, with the imaginary part of the logarithm of the edge at `P`. -/
def edgeRotation (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (G : (Fin 4 → ℝ) → E) (κ : Fin 3) (σ : ℝ)
    (Ψ : ℝ → E → E) (Λ : E → ℂ) (P : E) : ℝ :=
  (Complex.logChange fun τ : unitInterval => signedSide A G κ σ (Ψ τ P)).im + (Λ P).im

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A map that keeps the middle multiplies the last coordinate by a constant. -/
theorem exists_last_mul {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} (hA : ∀ q, A q 3 = 0 ↔ q 3 = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ q, A q 3 = c * q 3 := by
  refine ⟨A (Pi.single 3 1) 3, fun e => by simpa using (hA _).1 e, fun q => ?_⟩
  have h0 : A (q - q 3 • Pi.single 3 1) 3 = 0 := (hA _).2 (by simp)
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h0
  rw [h0, mul_comm]

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {κ κ' : Fin 3}
  {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ σ' : ℝ} {v w : E} {t r : Finset E} {x : E}

/-- In the two halves of a chart a signed side coordinate keeps to opposite half planes. -/
theorem IsSetting.exists_side_signedSide (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hσ : σ ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ b, ∀ x ∈ chartHalf g v b,
      0 ≤ s * sideSign b * (signedSide A (g v) κ σ x).im := by
  obtain ⟨c, hc, hlast⟩ := exists_last_mul hA.last
  refine ⟨σ * c, mul_ne_zero hσ hc, ?_⟩
  rintro b _ ⟨q, ⟨hq, hsign⟩, rfl⟩
  have : (signedSide A (g v) κ σ (g v q)).im = σ * (c * q 3) := by
    simp [signedSide, sideCoord, cornerCoord, LineField.cubeCoord,
      (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn hq, hlast]
  rw [this]
  nlinarith [mul_nonneg (mul_self_nonneg (σ * c)) hsign]

omit [DecidableEq E] in
/-- Off the polyhedron a point is in neither open face of it. -/
theorem notMem_openFace_of_notMem (hXfull : fullSet K X = X) (ht : t ∈ (restrict K X).faces)
    (hx : x ∉ X) : x ∉ openFace t := fun hm =>
  hx (hXfull.subset (mem_biUnion (x := t) ht (openFace_subset_convexHull t hm)))

/-- The fibre of an edge lies in the domain of its logarithm. -/
theorem levelFibre_subset_edgeDomain (hXfull : fullSet K X = X)
    (he : ({v, w} : Finset E) ∈ (restrict K X).faces) (ht : t ∈ (restrict K X).faces)
    (hr : r ∈ (restrict K X).faces) :
    levelFibre K X {v, w} ⊆ edgeDomain K {v, w} t r := fun _ hx =>
  ⟨levelPiece_subset_openStarDiff hXfull he hx.1, fun hm =>
    hm.elim (notMem_openFace_of_notMem hXfull ht (notMem_of_mem_levelSet hXfull hx.1.1))
      (notMem_openFace_of_notMem hXfull hr (notMem_of_mem_levelSet hXfull hx.1.1))⟩

variable (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
  (hA' : IsSheetFrame X (g w) κ' A') (he : ({v, w} : Finset E) ∈ (restrict K X).faces)
  (hvw : v ≠ w) (ht : t ∈ (restrict K X).faces) (hr : r ∈ (restrict K X).faces)
  (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) {Ψ : ℝ → E → E}
  (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ) {Λ : E → ℂ}
  (hΛ : ContinuousOn Λ (edgeDomain K {v, w} t r))
  (hn : ∀ x ∈ edgeDomain K {v, w} t r,
    signedSide A (g v) κ σ x ≠ 0 ∧ signedSide A' (g w) κ' σ' x ≠ 0)
  (hΛe : ∀ x ∈ edgeDomain K {v, w} t r,
    Complex.exp (Λ x) = signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x)

include h hA hA' he hvw ht hr hσ hσ' hΨ hΛ hn hΛe in
/-- **The rotation is the same at all points in the plane.** -/
theorem IsSetting.edgeRotation_eq [FiniteDimensional ℝ E] {P Q : E}
    (hP : P ∈ levelFibre K X {v, w} ∩ (chartHalf g v true ∩ chartHalf g v false))
    (hQ : Q ∈ levelFibre K X {v, w} ∩ (chartHalf g v true ∩ chartHalf g v false)) :
    edgeRotation A' (g w) κ' σ' Ψ Λ Q = edgeRotation A' (g w) κ' σ' Ψ Λ P := by
  have hvX : v ∈ X := he.2 (Finset.mem_insert_self v _)
  have hwX : w ∈ X := he.2 (by simp)
  set C := levelFibre K X {v, w}
  have hCD : C ⊆ edgeDomain K {v, w} t r := levelFibre_subset_edgeDomain h.fullSet_eq he ht hr
  have himg : ∀ {u}, u ∈ X → u ∈ ({v, w} : Finset E) → ∀ x ∈ C, x ∈ g u '' Icc (-1) 1 :=
    fun hu hue x hx => h.openStarDiff_subset_image hu hue (hCD hx).1
  obtain ⟨s₀, hs₀, hhalf₀⟩ := h.exists_side_signedSide hvX hA hσ
  obtain ⟨s₁, hs₁, hhalf₁⟩ := h.exists_side_signedSide hwX hA' hσ'
  obtain ⟨swap, hswap⟩ := hΨ.halves
  have hS : ∀ b, sideSign b ≠ 0 := fun b => by cases b <;> simp [sideSign]
  have hopp : ∀ b, sideSign (!b) = -sideSign b := fun b => by cases b <;> simp [sideSign]
  have hH : ∀ b, IsPreconnected (C ∩ chartHalf g v b) := fun b => by
    obtain ⟨φ, hφc, hφb, -⟩ := exists_halfFibre_ball (b := b) (h.isHalvedAt hvX) he
      (Finset.mem_insert_self v _) (n := 2) (by rw [Finset.card_pair hvw])
    rw [← hφb.image_eq]
    exact (convex_closedBall 0 1).isPreconnected.image φ hφc
  let F₀ : E → ℂ := signedSide A (g v) κ σ
  let F₁ : E → ℂ := fun x => signedSide A' (g w) κ' σ' (Ψ 1 x)
  let ℓ : E → ℂ := fun x =>
    Complex.logChange (fun τ : unitInterval => signedSide A' (g w) κ' σ' (Ψ τ x)) + Λ x
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmaps : ∀ τ ∈ Icc (0 : ℝ) 1, MapsTo (Ψ τ) C C := fun τ hτ => (hΨ.bijOn τ hτ).mapsTo
  have hF₀ : ContinuousOn F₀ C :=
    (h.continuousOn_signedSide hvX A κ σ).mono fun x hx => himg hvX (by simp) x hx
  have hG := (h.continuousOn_signedSide hwX A' κ' σ').mono fun x hx => himg hwX (by simp) x hx
  have hF₁ : ContinuousOn F₁ C := hG.comp
    (hΨ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h1, hx⟩)
    (hmaps 1 h1)
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, signedSide A' (g w) κ' σ' (Ψ τ x) ≠ 0 :=
    fun τ hτ x hx => (hn _ (hCD (hmaps τ hτ hx))).2
  have hℓ : ContinuousOn ℓ C := by
    refine ContinuousOn.add (continuousOn_iff_continuous_domRestrict.2 ?_) (hΛ.mono hCD)
    exact Complex.continuous_logChange
      (G := fun q : unitInterval × C => signedSide A' (g w) κ' σ' (Ψ q.1 q.2))
      (hG.comp_continuous (hΨ.continuousOn.comp_continuous
        (f := fun q : unitInterval × C => ((q.1 : ℝ), (q.2 : E))) (by fun_prop)
        fun q => ⟨q.1.2, q.2.2⟩) fun q => hmaps _ q.1.2 q.2.2)
      fun q => hne _ q.1.2 _ q.2.2
  have he' : ∀ x ∈ C, Complex.exp (ℓ x) * F₀ x = F₁ x := fun x hx => by
    have hc : Continuous fun τ : unitInterval => signedSide A' (g w) κ' σ' (Ψ τ x) :=
      hG.comp_continuous (hΨ.continuousOn.comp_continuous
        (f := fun τ : unitInterval => ((τ : ℝ), x)) (by fun_prop) fun τ => ⟨τ.2, hx⟩)
        fun τ => hmaps _ τ.2 hx
    obtain ⟨L, hL, hLe⟩ := Complex.exists_continuous_log_of_ne_zero hc fun τ => hne _ τ.2 _ hx
    have hv0 := (hn x (hCD hx)).1
    have hw0 := (hn x (hCD hx)).2
    simp only [ℓ, F₀, F₁]
    rw [Complex.exp_add, Complex.logChange_eq hL hLe, Complex.exp_sub, hLe, hLe, hΛe x (hCD hx)]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, hΨ.zero x hx]
    field_simp
  have hi₀ : ∀ b, ∀ x ∈ C ∩ chartHalf g v b, 0 ≤ s₀ * sideSign b * (F₀ x).im :=
    fun b x hx => hhalf₀ b x hx.2
  have hi₁ : ∀ b, ∀ x ∈ C ∩ chartHalf g v b, 0 ≤ s₁ * sideSign (xor b swap) * (F₁ x).im :=
    fun b x hx => hhalf₁ _ _ ((hswap b).subset ⟨x, hx, rfl⟩).2
  have hsub : ∀ x ∈ (C ∩ chartHalf g v true) ∪ (C ∩ chartHalf g v false), x ∈ C :=
    fun x hx => hx.elim And.left And.left
  have key := Complex.im_log_eq_of_half_planes (hH true) (hH false) (hF₀.mono hsub)
    (fun x hx => (hn x (hCD (hsub x hx))).1) (hF₁.mono hsub)
    (fun x hx => hne 1 h1 x (hsub x hx)) (hℓ.mono hsub) (fun x hx => he' x (hsub x hx))
    (s₀ := s₀ * sideSign true) (s₁ := s₁ * sideSign (xor true swap))
    (mul_ne_zero hs₀ (hS true)) (mul_ne_zero hs₁ (hS (xor true swap)))
    (hi₀ true) (hi₁ true)
    (fun x hx => by
      have := hi₀ false x hx
      rw [show sideSign false = -sideSign true from hopp true] at this
      linarith)
    (fun x hx => by
      have := hi₁ false x hx
      rw [show (xor false swap) = !(xor true swap) by cases swap <;> rfl, hopp] at this
      linarith)
    (P := P) (Q := Q) ⟨⟨hP.1, hP.2.1⟩, hP.1, hP.2.2⟩ ⟨⟨hQ.1, hQ.2.1⟩, hQ.1, hQ.2.2⟩
  simpa [edgeRotation, ℓ] using key

variable {r' : Finset E}

/-- Round a triangle at a corner a signed side coordinate without zeros that is positive on it has
a logarithm that is real in the middle of the chart. -/
theorem IsSetting.exists_log_signedSide (h : IsSetting oW X T K g) (hv : v ∈ X)
    (hA : IsSheetFrame X (g v) κ A) (hr' : r' ∈ (restrict K X).faces) (hvr : v ∈ r') {x₁ : E}
    (hx₁ : x₁ ∈ openFace r')
    (hne : ∀ x ∈ openStarDiff K r' ∪ openFace r', signedSide A (g v) κ σ x ≠ 0)
    (hpos : 0 < (signedSide A (g v) κ σ x₁).re) :
    ∃ L : E → ℂ, ContinuousOn L (openStarDiff K r' ∪ openFace r') ∧
      (∀ x ∈ openStarDiff K r' ∪ openFace r', Complex.exp (L x) = signedSide A (g v) κ σ x) ∧
      ∀ x ∈ openStarDiff K r' ∪ openFace r', cornerCoord A (g v) x 3 = 0 → (L x).im = 0 := by
  set S := openStarDiff K r' ∪ openFace r'
  set F := signedSide A (g v) κ σ
  have hx₁S : x₁ ∈ S := .inr hx₁
  have hr't := openFace_subset_convexHull r' hx₁
  have hface : ∀ x ∈ S, ∃ s ∈ K.faces, r' ⊆ s ∧ x ∈ openFace s := fun x hx =>
    hx.elim (fun ⟨s, hs, hrs, hxs⟩ => ⟨s, hs, hrs.subset, hxs⟩)
      fun hx => ⟨r', hr'.1, subset_rfl, hx⟩
  have hseg : ∀ x ∈ S, ∀ c ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x₁ x c ∈ S := by
    intro x hx c hc
    rcases hc.1.eq_or_lt with rfl | hc0
    · simpa using hx₁S
    · exact hx.imp (fun hx => lineMap_mem_openStarDiff hr't hx ⟨hc0, hc.2⟩)
        (fun hx => lineMap_mem_openFace hr't hx ⟨hc0, hc.2⟩)
  have himg : ∀ x ∈ S, x ∈ g v '' Icc (-1) 1 := fun x hx => by
    obtain ⟨s, hs, hrs, hxs⟩ := hface x hx
    exact h.convexHull_subset_image hv hs (subset_convexHull ℝ _ (Finset.mem_coe.2 (hrs hvr)))
      (openFace_subset_convexHull s hxs)
  have h3 : cornerCoord A (g v) x₁ 3 = 0 := by
    obtain ⟨hc, he⟩ := IsSetting.cubeCoord_spec (himg x₁ hx₁S)
    exact (hA.last _).2 (h.eq_zero v hv _ hc
      (he.symm ▸ h.fullSet_eq.subset (mem_biUnion (x := r') hr' hr't)))
  have hstar : StarConvex ℝ x₁ S := fun x hx a b ha hb hab => by
    have := hseg x hx b ⟨hb, by linarith⟩
    rwa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at this
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_log_of_starConvex hstar hx₁S
    ((h.continuousOn_signedSide hv A κ σ).mono himg) hne
  have hF₁ : F x₁ = ((F x₁).re : ℂ) := Complex.ext rfl (by
    simpa using signedSide_im (σ := σ) (κ := κ) h3)
  refine ⟨fun x => L x - L x₁ + Real.log (F x₁).re,
    (hL.sub continuousOn_const).add continuousOn_const, fun x hx => ?_, fun x hx hx3 => ?_⟩
  · rw [Complex.exp_add, Complex.exp_sub, hLe x hx, hLe x₁ hx₁S, ← Complex.ofReal_exp,
      Real.exp_log hpos]
    rw [← hF₁]
    exact (div_mul_cancel₀ _ (hne x₁ hx₁S))
  · have hreal : ∀ c ∈ Icc (0 : ℝ) 1, (F (AffineMap.lineMap x₁ x c)).im = 0 := fun c hc => by
      obtain ⟨s, hs, hrs, hxs⟩ := hface x hx
      refine signedSide_im ?_
      rw [h.cornerCoord_lineMap hv A hs (h.convexHull_subset_image hv hs
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hrs hvr))))
        (convexHull_mono (Finset.coe_subset.2 hrs) hr't) (openFace_subset_convexHull s hxs) hc]
      simp [hx3, h3]
    have := im_log_eq_of_real isPreconnected_Icc
      (hL.comp AffineMap.lineMap_continuous.continuousOn fun c hc => hseg x hx c hc)
      (fun c hc => by rw [Function.comp_apply, hLe _ (hseg x hx c hc)]; exact hreal c hc)
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] at this
    simp [this]

include h hA hA' he hvw ht hr hΛ hn hΛe in
/-- **A third triangle at the edge.**  When both signed side coordinates are positive on it, the
logarithm of the edge can be taken real there, and then the rotation vanishes. -/
theorem IsSetting.exists_edgeLog_anchored [FiniteDimensional ℝ E]
    (hr' : r' ∈ (restrict K X).faces) (hr'3 : r'.card = 3) (her : ({v, w} : Finset E) ⊆ r')
    (hne : r' ≠ t) (hne' : r' ≠ r) (ht3 : t.card ≤ 3) (hr3 : r.card ≤ 3) {x₁ : E}
    (hx₁ : x₁ ∈ openFace r') (hpos : 0 < (signedSide A (g v) κ σ x₁).re)
    (hpos' : 0 < (signedSide A' (g w) κ' σ' x₁).re) :
    ∃ Λ' : E → ℂ, ContinuousOn Λ' (edgeDomain K {v, w} t r) ∧
      (∀ x ∈ edgeDomain K {v, w} t r,
        Complex.exp (Λ' x) = signedSide A' (g w) κ' σ' x / signedSide A (g v) κ σ x) ∧
      (∀ x ∈ openStarDiff K r' ∪ openFace r', cornerCoord A (g v) x 3 = 0 →
        cornerCoord A' (g w) x 3 = 0 → (Λ' x).im = 0) ∧
      ∀ Ψ : ℝ → E → E, IsEdgeIsotopy K X (chartHalf g) v w Ψ →
        ∀ P ∈ levelFibre K X {v, w} ∩ levelPiece K X r' ∩
          (chartHalf g v true ∩ chartHalf g v false),
        edgeRotation A' (g w) κ' σ' Ψ Λ' P = 0 := by
  have hvX : v ∈ X := he.2 (Finset.mem_insert_self v _)
  have hwX : w ∈ X := he.2 (by simp)
  have hvr : v ∈ r' := her (Finset.mem_insert_self v _)
  have hwr : w ∈ r' := her (by simp)
  set S := openStarDiff K r' ∪ openFace r'
  have hess : ({v, w} : Finset E) ⊂ r' := Finset.ssubset_iff_subset_ne.2 ⟨her, fun e => by
    rw [← e, Finset.card_pair hvw] at hr'3; omega⟩
  have hSD : S ⊆ edgeDomain K {v, w} t r := by
    intro x hx
    obtain ⟨s, hs, hrs, hxs⟩ : ∃ s ∈ K.faces, r' ⊆ s ∧ x ∈ openFace s :=
      hx.elim (fun ⟨s, hs, hrs, hxs⟩ => ⟨s, hs, hrs.subset, hxs⟩)
        fun hx => ⟨r', hr'.1, subset_rfl, hx⟩
    refine ⟨⟨s, hs, hess.trans_subset hrs, hxs⟩, ?_⟩
    rintro (hm | hm)
    · obtain rfl := face_eq_of_mem_openFace hs ht.1 hxs hm
      exact hne (Finset.eq_of_subset_of_card_le hrs (hr'3 ▸ ht3))
    · obtain rfl := face_eq_of_mem_openFace hs hr.1 hxs hm
      exact hne' (Finset.eq_of_subset_of_card_le hrs (hr'3 ▸ hr3))
  obtain ⟨L, hL, hLe, hLr⟩ := h.exists_log_signedSide hvX hA hr' hvr hx₁
    (fun x hx => (hn x (hSD hx)).1) hpos
  obtain ⟨L', hL', hLe', hLr'⟩ := h.exists_log_signedSide hwX hA' hr' hwr hx₁
    (fun x hx => (hn x (hSD hx)).2) hpos'
  have hx₁S : x₁ ∈ S := .inr hx₁
  set c := L' x₁ - L x₁ - Λ x₁
  have hS : IsPreconnected S := by
    refine isPreconnected_of_forall x₁ fun y hy => ⟨segment ℝ x₁ y, ?_, left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _, (convex_segment x₁ y).isPreconnected⟩
    rw [segment_eq_image_lineMap]
    rintro _ ⟨c, hc, rfl⟩
    rcases hc.1.eq_or_lt with rfl | hc0
    · simpa using hx₁S
    · exact hy.imp (fun hy => lineMap_mem_openStarDiff (openFace_subset_convexHull r' hx₁) hy
        ⟨hc0, hc.2⟩) (fun hy => lineMap_mem_openFace (openFace_subset_convexHull r' hx₁) hy
        ⟨hc0, hc.2⟩)
  have hΛS : ∀ x ∈ S, Λ x + c = L' x - L x := fun x hx => by
    have := Complex.log_sub_log_eq_of_isPreconnected hS (hL'.sub hL) (hΛ.mono hSD)
      (fun y hy => by rw [Pi.sub_apply, Complex.exp_sub, hLe' y hy, hLe y hy, hΛe y (hSD hy)])
      hx₁S hx
    simp only [Pi.sub_apply] at this
    simp only [c]
    linear_combination -this
  have hc : Complex.exp c = 1 := by
    simp only [c]
    rw [Complex.exp_sub, Complex.exp_sub, hLe' _ hx₁S, hLe _ hx₁S, hΛe _ (hSD hx₁S), div_self]
    exact div_ne_zero (hn _ (hSD hx₁S)).2 (hn _ (hSD hx₁S)).1
  refine ⟨fun x => Λ x + c, hΛ.add continuousOn_const, fun x hx => ?_, fun x hx h3 h3' => ?_,
    fun Ψ hΨ P hP => ?_⟩
  · rw [Complex.exp_add, hc, mul_one, hΛe x hx]
  · simp [hΛS x hx, hLr x hx h3, hLr' x hx h3']
  have hr'F : r' ∈ facesAt K X v 3 := ⟨hr', hvr, hr'3⟩
  have hpiece : ∀ x ∈ levelPiece K X r', x ∈ S := fun x hx =>
    .inl (levelPiece_subset_openStarDiff h.fullSet_eq hr' hx)
  have hΨP : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ P ∈ levelPiece K X r' := fun τ hτ =>
    hΨ.keeps r' hr'F hwr τ hτ ⟨hP.1.1, hP.1.2⟩
  have hcont : Continuous fun τ : unitInterval => L' (Ψ τ P) :=
    hL'.comp_continuous (hΨ.continuousOn.comp_continuous
      (f := fun τ : unitInterval => ((τ : ℝ), P)) (by fun_prop) fun τ => ⟨τ.2, hP.1.1⟩)
      fun τ => hpiece _ (hΨP _ τ.2)
  have h3 : ∀ {u : E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}, u ∈ X → u ∈ r' →
      IsSheetFrame X (g u) κ A → ∀ y ∈ levelPiece K X r',
      y ∈ chartHalf g u true ∩ chartHalf g u false → cornerCoord A (g u) y 3 = 0 :=
    fun hu hur hA y hy hm => (h.mem_middle_iff hu hA (h.openStarDiff_subset_image hu hur
      (levelPiece_subset_openStarDiff h.fullSet_eq hr' hy))).1 hm
  obtain ⟨swap, hswap⟩ := hΨ.halves
  have hmid : Ψ 1 P ∈ chartHalf g w true ∩ chartHalf g w false := by
    have ht' := ((hswap true).subset ⟨P, ⟨hP.1.1, hP.2.1⟩, rfl⟩).2
    have hf' := ((hswap false).subset ⟨P, ⟨hP.1.1, hP.2.2⟩, rfl⟩).2
    cases swap
    exacts [⟨ht', hf'⟩, ⟨hf', ht'⟩]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [edgeRotation, Complex.logChange_eq hcont (fun τ => hLe' _ (hpiece _ (hΨP _ τ.2))),
    hΛS P (hpiece P hP.1.2)]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, hΨ.zero P hP.1.1, Complex.sub_im,
    hLr P (hpiece P hP.1.2) (h3 hvX hvr hA P hP.1.2 hP.2),
    hLr' _ (hpiece _ (hΨP 1 h1)) (h3 hwX hwr hA' _ (hΨP 1 h1) hmid)]
  ring

end Canon.ShadowRow

end
