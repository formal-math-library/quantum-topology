/-
Tubes of a Seifert fibration that are linear in a product over their boundary.
-/
import Canon.Lemmas.Export.Surgery.SeifertProduct
import Canon.Lemmas.Manifold3.SeifertFibred.MatchedTubes
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Linear tubes in a product

Next to a fibre of multiplicity `q` where a section has index `d`, the product over the section
extends to a closed solid torus on whose boundary it reads
`(z, w) ↦ (w ^ q * z ^ (-p), w ^ (-d) * z ^ a)` with `a q - d p = 1`, so that the meridian runs
`q` times around the point of the base and `-d` times along the fibre.

## Main results

* `Export.isPositiveAt_torusMap`: the linear map of the solid torus keeps positivity.
* `Export.exists_productTube`: the tube.
-/

open Set Filter Topology Metric Manifold3
open Jordan (dir)
open scoped Manifold

namespace Export

/-- The norm of a disc map in the form `t / √(1 + t²)`. -/
theorem norm_discMap (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖discMap 0 r z‖ = r * (‖z‖ / √(1 + ‖z‖ ^ 2)) := by
  simp [discMap, abs_of_pos hr, abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- The disc map carries the closed unit disc to the closed disc of radius `r / √2`, and the open
one to the open one. -/
theorem norm_discMap_le_iff (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (‖discMap 0 r z‖ ≤ r / √2 ↔ ‖z‖ ≤ 1) ∧ (‖discMap 0 r z‖ < r / √2 ↔ ‖z‖ < 1) := by
  have h0 := norm_nonneg z
  have h1 : (0 : ℝ) < √(1 + ‖z‖ ^ 2) := by positivity
  rw [norm_discMap z hr, div_eq_mul_inv r, mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr,
    ← one_div, div_le_div_iff₀ h1 (by positivity), div_lt_div_iff₀ h1 (by positivity), one_mul]
  have e1 : (‖z‖ * √2) ^ 2 = 2 * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have e2 : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · rw [← sq_le_sq₀ (by positivity) h1.le, e1, e2]
    constructor <;> intro h <;> nlinarith
  · rw [← sq_lt_sq₀ (by positivity) h1.le, e1, e2]
    constructor <;> intro h <;> nlinarith

/-- On the unit circle the disc map scales by `r / √2`. -/
theorem discMap_coe_circle (u : Circle) (r : ℝ) :
    discMap 0 r (u : ℂ) = ((r / √2 : ℝ) : ℂ) * u := by
  simp [discMap, Circle.norm_coe, one_add_one_eq_two, div_eq_mul_inv]

/-- The image of the closed unit disc under the disc map. -/
theorem image_discMap {r : ℝ} (hr : 0 < r) :
    discMap 0 r '' closedBall 0 1 = closedBall 0 (r / √2) ∧
      discMap 0 r '' ball 0 1 = ball 0 (r / √2) := by
  have hlt : r / √2 < r := div_lt_self hr (Real.one_lt_sqrt_two)
  have hsurj : ∀ y : ℂ, ‖y‖ < r → ∃ z, discMap 0 r z = y := fun y hy => by
    have h : y ∈ range (discMap 0 r) := by
      rw [discMap_eq_univBall 0 hr, ← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) r]
      erw [(OpenPartialHomeomorph.univBall (0 : ℂ) r).toPartialEquiv.image_source_eq_target]
      rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
      exact mem_ball_zero_iff.2 hy
    exact h
  constructor
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
    · exact mem_closedBall_zero_iff.2
        ((norm_discMap_le_iff z hr).1.2 (mem_closedBall_zero_iff.1 hz))
    · obtain ⟨z, rfl⟩ := hsurj y ((mem_closedBall_zero_iff.1 hy).trans_lt hlt)
      exact ⟨z, mem_closedBall_zero_iff.2
        ((norm_discMap_le_iff z hr).1.1 (mem_closedBall_zero_iff.1 hy)), rfl⟩
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
    · exact mem_ball_zero_iff.2 ((norm_discMap_le_iff z hr).2.2 (mem_ball_zero_iff.1 hz))
    · obtain ⟨z, rfl⟩ := hsurj y ((mem_ball_zero_iff.1 hy).trans hlt)
      exact ⟨z, mem_ball_zero_iff.2 ((norm_discMap_le_iff z hr).2.1 (mem_ball_zero_iff.1 hy)), rfl⟩

/-- The disc map has local degree one at every point. -/
theorem isOrientationPreservingAt_discMap {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IsOrientationPreservingAt (discMap 0 r) z := by
  have he := isOpenEmbedding_discMap (0 : ℂ) hr
  refine LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by simp [Complex.finrank_real_complex]) isOpen_univ he.continuous.continuousOn
    he.injective.injOn isPreconnected_univ Subset.rfl (mem_univ 0) (mem_univ z) ?_
  refine isOrientationPreservingAt_of_segment one_pos he.continuous.continuousOn
    fun t ht y hy h => hy.2 ?_
  have hc : 0 < (1 - t) * (r * (√(1 + ‖y‖ ^ 2))⁻¹) + t := by
    have hpos : 0 < r * (√(1 + ‖y‖ ^ 2))⁻¹ := by positivity
    rcases ht.1.eq_or_lt with h' | h'
    · simpa [← h'] using hpos
    · have := mul_nonneg (sub_nonneg.2 ht.2) hpos.le
      linarith
  have h' : (((1 - t) * (r * (√(1 + ‖y‖ ^ 2))⁻¹) + t : ℝ) : ℂ) * y = 0 := by
    rw [← h, discMap_zero]
    simp only [discMap, zero_add, sub_zero, Complex.real_smul]
    push_cast
    ring
  exact (mul_eq_zero.1 h').resolve_left (Complex.ofReal_ne_zero.2 hc.ne')

/-- The direction of a point is the exponential of its argument. -/
theorem dir_eq_exp_arg {z : ℂ} (hz : z ≠ 0) : dir z = Circle.exp z.arg := by
  refine Circle.ext ?_
  rw [Jordan.coe_dir hz, Circle.coe_exp, div_eq_iff (by simpa using hz),
    mul_comm, Complex.norm_mul_exp_arg_mul_I]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

/-- The linear map `(z, w) ↦ (z ^ q w ^ (-p), dir z ^ (-d) w ^ a)` of determinant one keeps
positivity. -/
theorem isPositiveAt_torusMap {ψ : ℂ × Circle → M} {p d a : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hdet : a * q - d * p = 1) (h : IsPositiveAt o ψ (1, 1)) :
    IsPositiveAt o (fun b => ψ (tubeProj p q b, dir b.1 ^ (-d) * b.2 ^ a)) (1, 1) := by
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![(q : ℝ), 0, 0; 0, q, -p; 0, -d, a])
  let L : ℂ × ℝ → ℂ × ℝ := coverCoord ∘ A ∘ coverCoord.symm
  let E : ℂ × ℝ → ℂ × ℝ := Prod.map (fun w => Complex.exp w - 1) id
  let N : ℂ × ℝ → ℂ × ℝ := Prod.map (fun z => Complex.log (1 + z)) id
  have hA : 0 < A.det := by
    show 0 < LinearMap.det (Matrix.toLin' !![(q : ℝ), 0, 0; 0, q, -p; 0, -d, a])
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one]
    have : (a : ℝ) * q - d * p = 1 := by exact_mod_cast hdet
    have h0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    nlinarith
  have hL0 : L 0 = 0 := by simp [L]
  have hLo : IsOrientationPreservingAt L 0 := isOrientationPreservingAt_coord_iff.1
    ((A.isOrientationPreservingAt_of_det_pos hA 0).congr (Eventually.of_forall fun y => by
      simp [L]))
  have hN0 : N 0 = 0 := Prod.ext (by simp [N]) rfl
  have hNo : IsOrientationPreservingAt N 0 := by
    refine IsOrientationPreservingAt.prodMap (g := fun z => Complex.log (1 + z)) (x := 0) ?_
      (isOrientationPreservingAt_id 0)
    have hd : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_add 1).clog (by simp [Complex.one_mem_slitPlane])
    refine Complex.isOrientationPreservingAt_of_hasDerivAt hd one_ne_zero ?_
    filter_upwards [(Complex.isOpen_slitPlane.preimage (continuous_const_add (1 : ℂ))).mem_nhds
      (show (0 : ℂ) ∈ (fun z => 1 + z) ⁻¹' Complex.slitPlane by simp [Complex.one_mem_slitPlane])]
      with z hz
    exact (continuousAt_const.add continuousAt_id).clog hz
  have hEo : IsOrientationPreservingAt E 0 := by
    refine IsOrientationPreservingAt.prodMap (g := fun w => Complex.exp w - 1) (x := 0) ?_
      (isOrientationPreservingAt_id 0)
    refine Complex.isOrientationPreservingAt_of_hasDerivAt (c := 1)
      (by simpa using (Complex.hasDerivAt_exp 0).sub_const 1) one_ne_zero
      (Eventually.of_forall fun w => by fun_prop)
  let Z : ℂ × Circle → ℂ × Circle := fun b => (tubeProj p q b, dir b.1 ^ (-d) * b.2 ^ a)
  have hd1 : dir (1 : ℂ) = 1 := by simpa using Circle.dir_coe 1
  have hZ : Z (1, 1) = (1, 1) := by simp [Z, tubeProj, hd1]
  refine IsPositiveAt.comp_cover (Z := Z) (f := E ∘ L ∘ N) (hZ.symm ▸ h)
    (by simp only [Function.comp_apply, hN0, hL0]; exact Prod.ext (by simp [E]) rfl) ?_ ?_
  · have hne : ∀ᶠ v : ℂ × ℝ in 𝓝 0, 1 + v.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [hne] with v hv
    rw [hZ]
    simp only [Z, coverMap, one_mul, Function.comp_apply, E, L, N, Prod.map_apply', id]
    have e1 : coverCoord (A (coverCoord.symm (Complex.log (1 + v.1), v.2))) =
        ((q : ℂ) * Complex.log (1 + v.1) - p * v.2 * Complex.I,
          -d * (Complex.log (1 + v.1)).im + a * v.2) := by
      have hs : coverCoord.symm (Complex.log (1 + v.1), v.2) =
          ![(Complex.log (1 + v.1)).re, (Complex.log (1 + v.1)).im, v.2] := by
        rw [ContinuousLinearEquiv.symm_apply_eq, coverCoord_apply]
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      rw [hs, coverCoord_apply]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
        (simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)
    rw [e1]
    refine Prod.ext ?_ ?_
    · simp only [add_sub_cancel, tubeProj]
      rw [Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_log hv, ← Circle.exp_intCast_mul,
        Circle.coe_exp, div_eq_mul_inv, ← Complex.exp_neg]
      push_cast
      ring_nf
    · simp only [dir_eq_exp_arg hv, Complex.log_im, Circle.exp_add, ← Circle.exp_intCast_mul]
      push_cast
      rfl
  · refine IsOrientationPreservingAt.comp ?_ (IsOrientationPreservingAt.comp ?_ hNo)
    · simpa [hN0, hL0] using hEo
    · rw [hN0]
      exact hLo

variable {S : SeifertFibration M} {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}

/-- **A linear tube.** -/
theorem exists_productTube [T2Space M] {F : Quotient S.fibres × Circle → M}
    (hFc : ContinuousOn F (R ×ˢ univ)) (hFi : InjOn F (R ×ˢ univ))
    (hFmk : ∀ b ∈ R, ∀ u, S.fibreMk (F (b, u)) = b) (hF1 : ∀ b ∈ R, F (b, 1) = s b)
    {e : ℂ → Quotient S.fibres} (he : IsOpenEmbedding e) (heR : ∀ v ≠ 0, e v ∈ R)
    (hFp : ∀ a : ℂ × Circle, e a.1 ∈ R → IsPositiveAt o (fun a => F (e a.1, a.2)) a)
    {B : Set (Quotient S.fibres)} (hs : S.IsSectionOn univ B s) {d : ℤ}
    (hd : S.HasIndex o s (e 0) d) {p₀ : ℤ} {q : ℕ} {φ₀ : ℂ × Circle → M}
    {j₀ : ℂ → Quotient S.fibres} (h₀ : S.IsTubeChart p₀ q φ₀ j₀) (h0 : j₀ 0 = e 0) :
    ∃ (κ : ℝ) (a p : ℤ) (τ : Circle × closedBall (0 : ℂ) 1 → M), 0 < κ ∧
      a * q - d * p = 1 ∧ IsClosedEmbedding τ ∧
      range τ = S.fibreMk ⁻¹' (e '' closedBall 0 κ) ∧
      (∀ x, ‖(x.2 : ℂ)‖ < 1 → S.fibreMk (τ x) ∈ e '' ball 0 κ) ∧
      ∀ z w : Circle, τ (z, ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩) =
        F (e ((κ : ℂ) * ((w ^ q * z ^ (-p) : Circle) : ℂ)), w ^ (-d) * z ^ a) := by
  obtain ⟨p₁, q₁, φ₁, ρ, hρ, hφ₁, hfib⟩ := S.exists_adapted_tube
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3)) he
  have hD := isOpenEmbedding_discMap (0 : ℂ) hρ
  have h₁ : S.IsTubeChart p₁ q₁ φ₁ (e ∘ discMap 0 ρ) :=
    ⟨hφ₁, he.comp hD, fun a => (hfib a).symm⟩
  obtain rfl : q₁ = q := h₁.multiplicity_eq h₀ (by simp [discMap_zero, h0])
  obtain ⟨p, φ, h, hpos⟩ := h₁.exists_positive o
  set j := e ∘ discMap 0 ρ
  have hj0 : j 0 = e 0 := by simp [j, discMap_zero]
  have hjR : ∀ v ≠ 0, j v ∈ R := fun v hv =>
    heR _ fun h0 => hv (hD.injective (h0.trans (discMap_zero 0 ρ).symm))
  obtain ⟨a, hdet⟩ := h.exists_det_index hpos hs (hj0.symm ▸ hd)
  obtain ⟨δ, c', hδ, hsub, hc', hcs', hci⟩ := h.exists_hasIndex hpos hs univ_mem
  rw [hj0] at hci
  have hw' : Circle.winding (fun v => (c' v).2) 0 δ = d := hci.unique hd
  have hq := h.isTube.ne_zero
  -- the product in the coordinates of the tube
  let L : ℂ × Circle → Circle := fun b => dir b.1 ^ (-d) * b.2 ^ a
  let G : ℂ × Circle → M := fun b => F (j (tubeProj p q₁ b), L b)
  set A : Set (ℂ × Circle) := {b | b.1 ≠ 0}
  have hAo : IsOpen A := isOpen_ne_fun continuous_fst continuous_const
  have hGR : ∀ b ∈ A, j (tubeProj p q₁ b) ∈ R := fun b hb =>
    hjR _ fun h0 => hb ((tubeProj_eq_zero_iff hq).1 h0)
  have hLc : ContinuousOn L A :=
    ((continuous_zpow (-d)).comp_continuousOn (Jordan.continuousOn_dir.comp
      continuous_fst.continuousOn fun b hb => hb)).mul
        ((continuous_zpow a).comp continuous_snd).continuousOn
  have hGc : ContinuousOn G A := hFc.comp
    ((h.isOpenEmbedding.continuous.comp continuous_tubeProj).continuousOn.prodMk hLc)
    fun b hb => ⟨hGR b hb, mem_univ _⟩
  have hLact : ∀ θ, ∀ b ∈ A, L (tubeAct p q₁ θ b) = θ * L b := fun θ b hb => by
    have e1 : dir (tubeAct p q₁ θ b).1 = θ ^ p * dir b.1 := by
      show dir (((θ ^ p : Circle) : ℂ) * b.1) = _
      conv_lhs => rw [← Jordan.norm_mul_dir hb, ← mul_left_comm, ← Circle.coe_mul]
      exact Jordan.dir_ofReal_mul (norm_pos_iff.2 hb) _
    have h1 : θ ^ (p * -d + (q₁ : ℤ) * a) = θ := by
      rw [show p * -d + (q₁ : ℤ) * a = 1 by linear_combination hdet, zpow_one]
    show dir (tubeAct p q₁ θ b).1 ^ (-d) * (θ ^ q₁ * b.2) ^ a = θ * L b
    rw [e1, mul_zpow, mul_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, h1]
  have hGi : InjOn G A := fun b hb b' hb' he' => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hFi ⟨hGR b hb, mem_univ _⟩ ⟨hGR b' hb', mem_univ _⟩ he')
    obtain ⟨θ, rfl⟩ := (tubeProj_eq_iff h.isTube.isCoprime hq).1 (h.isOpenEmbedding.injective h1)
    simp only [hLact θ b hb] at h2
    rw [mul_eq_right.1 h2.symm, tubeAct_one]
  have hGp : ∀ b ∈ A, IsPositiveAt o G b := by
    have hne : j 1 ∈ R := hjR 1 one_ne_zero
    have h1 : IsPositiveAt o (fun b : ℂ × Circle => F (j b.1, b.2)) (1, 1) :=
      IsPositiveAt.comp_cover (ψ := fun b : ℂ × Circle => F (e b.1, b.2))
        (a := ((1 : ℂ), (1 : Circle))) (Z := fun b : ℂ × Circle => (discMap 0 ρ b.1, b.2))
        (f := Prod.map (fun z => discMap 0 ρ (1 + z) - discMap 0 ρ 1) id)
        (hFp (discMap 0 ρ 1, 1) hne) (Prod.ext (by simp) rfl)
        (Eventually.of_forall fun v => by simp [coverMap])
        (IsOrientationPreservingAt.prodMap
          (isOrientationPreservingAt_iff_zero.1 (isOrientationPreservingAt_discMap hρ 1))
          (isOrientationPreservingAt_id (0 : ℝ)))
    have h2 := isPositiveAt_torusMap hq hdet h1
    have hconn : IsPreconnected A := by
      have : A = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set Circle) := by ext; simp [A]
      rw [this]
      exact (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected.prod isPreconnected_univ
    exact fun b hb => (isPositiveAt_iff_of_isPreconnected hAo hGc hGi hconn Subset.rfl
      (show ((1 : ℂ), (1 : Circle)) ∈ A from one_ne_zero) hb).1 h2
  let eφ := h.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ
  let g : M → M := fun x => G (eφ.symm x)
  have hg : ∀ b, g (φ b) = G b := fun b =>
    congrArg G h.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hgφ : g ∘ φ = G := funext hg
  have hmem : MapsTo eφ.symm (φ '' A) A := by
    rintro _ ⟨b, hb, rfl⟩
    rwa [show eφ.symm (φ b) = b from h.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hgc : ContinuousOn g (φ '' A) := by
    refine hGc.comp (eφ.continuousOn_symm.mono ?_) hmem
    rintro _ ⟨b, -, rfl⟩
    simp [eφ]
  have hgi : InjOn g (φ '' A) := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ he'
    rw [hg, hg] at he'
    rw [hGi hb hb' he']
  have hgj : ∀ b : ℂ × Circle, b.1 ≠ 0 → S.fibreMk (g (φ b)) = j (tubeProj p q₁ b) :=
    fun b hb => by rw [hg]; exact hFmk _ (hGR b hb) _
  have hgp : ∀ b : ℂ × Circle, b.1 ≠ 0 → IsPositiveAt o (g ∘ φ) b :=
    fun b hb => by rw [hgφ]; exact hGp b hb
  have hsphere : sphere (0 : ℂ) δ ⊆ closedBall 0 δ \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hδ.ne'⟩
  have hgcc : ∀ v ∈ closedBall (0 : ℂ) δ \ {0}, g (φ (tubeSectionPoint q₁ a d v)) = φ (c' v) :=
    fun v hv => by
    rw [hg]
    simp only [G, tubeProj_tubeSectionPoint hq hdet hv.2]
    rw [(hcs' v (hsub hv)).2, ← hF1 _ (hjR v hv.2)]
    congr 2
    show dir (tubeSectionPoint q₁ a d v).1 ^ (-d) * (dir v ^ d) ^ a = 1
    rw [show dir (tubeSectionPoint q₁ a d v).1 = dir v ^ a from
      Jordan.dir_ofReal_mul (Real.rpow_pos_of_pos (norm_pos_iff.2 hv.2) _) _,
      ← zpow_mul, ← zpow_mul, ← zpow_add, show a * -d + d * a = 0 by ring, zpow_zero]
  have hwind : Circle.winding (fun v => (tubeSectionPoint q₁ a d v).2) 0 δ =
      Circle.winding (fun v => (c' v).2) 0 δ := by
    rw [hw', Circle.winding_eq_degree hδ.le
      ((continuousOn_tubeSectionPoint (q := q₁) (a := a) (c := d)).snd.mono fun v hv => (hsphere hv).2)]
    refine (congrArg Circle.degree (ContinuousMap.ext fun u => ?_ :
      _ = (⟨fun u : Circle => u ^ d, continuous_zpow d⟩ : C(Circle, Circle)))).trans
        (Circle.degree_zpow d)
    simp [tubeSectionPoint, Jordan.dir_ofReal_mul hδ]
  obtain ⟨Φ, hΦp, hΦg, -⟩ := h.exists_extension (g := g) hpos h.isTube hgc hgi hgj hgp hδ
    ((continuousOn_tubeSectionPoint (q := q₁) (a := a) (c := d)).mono fun v hv => hv.2)
    (hc'.mono hsub) (fun v hv => tubeProj_tubeSectionPoint hq hdet hv.2)
    (fun v hv => (hcs' v (hsub hv)).1) hgcc hwind (one_pos : (0 : ℝ) < 1)
  -- the closed tube
  let τ : Circle × closedBall (0 : ℂ) 1 → M := fun x => φ (Φ ((x.2 : ℂ), x.1))
  have hmk : ∀ x, S.fibreMk (τ x) = j (tubeProj p q₁ ((x.2 : ℂ), x.1)) := fun x => by
    show S.fibreMk (φ _) = _
    rw [← h.fibreMk_eq, hΦp]
  obtain ⟨hDc, hDb⟩ := image_discMap hρ
  refine ⟨ρ / √2, a, p, τ, by positivity, hdet, ?_, ?_, fun x hx => ?_, fun z w => ?_⟩
  · exact ((h.isTube.isOpenEmbedding.continuous.comp (Φ.continuous.comp (by fun_prop))
      : Continuous τ)).isClosedEmbedding fun x y hxy => by
        have := Φ.injective (h.isTube.isOpenEmbedding.injective hxy)
        exact Prod.ext (congrArg Prod.snd this :) (Subtype.ext (congrArg Prod.fst this :))
  · refine subset_antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · rw [mem_preimage, hmk, ← hDc, image_image]
      refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [norm_tubeProj]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2.2)
    · rw [mem_preimage, ← hDc, image_image] at hy
      obtain ⟨v, hv, hve⟩ := hy
      obtain ⟨b, hb, hbv⟩ := h.exists_eq (x := y) (v := v) hve.symm
      have hn : ‖(Φ.symm b).1‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 <| by
        rw [← norm_tubeProj (p := p), ← hΦp, Φ.apply_symm_apply, hbv]
        exact mem_closedBall_zero_iff.1 hv
      exact ⟨((Φ.symm b).2, ⟨(Φ.symm b).1, mem_closedBall_zero_iff.2 hn⟩),
        by simp [τ, hb]⟩
  · rw [hmk, ← hDb, image_image]
    refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_tubeProj]
    exact pow_lt_one₀ (norm_nonneg _) hx hq
  · show φ (Φ ((w : ℂ), z)) = _
    rw [hΦg _ (Circle.norm_coe w).ge, hg]
    simp only [G, L, j, Function.comp_apply, tubeProj, ← Circle.coe_pow, ← Circle.coe_mul,
      Circle.dir_coe, discMap_coe_circle]

end Export
