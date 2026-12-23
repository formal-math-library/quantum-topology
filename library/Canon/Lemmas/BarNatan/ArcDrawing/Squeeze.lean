/-
The holes of a picture may be squeezed into a small disc.
-/
import Canon.BarNatan.Bracket.ArcDrawing
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.Manifold.BallStretch

/-!
# Squeezing the holes of a picture

A radial diffeomorphism of the disc that is a homothety on a disc with all the holes, and the
identity near the unit circle, carries a picture of a planar arc diagram to another picture of it,
with its holes near the origin.

## Main results

* `RefinedNotions.ArcPicture.Shows.map`: a homeomorphism carries pictures of a planar arc diagram to
  pictures of it.
* `RefinedNotions.exists_pictureOf_hole_lt`: every planar arc diagram that has a picture has one whose
  holes lie in the disc of radius `1 / 2`.
-/

open Set Metric Function Topology BarNatan CylinderCobordism
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

/-- A homeomorphism carries components to components. -/
theorem image_connectedComponentIn_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (F : Set X) (x : X) :
    e '' connectedComponentIn F x = connectedComponentIn (e '' F) (e x) := by
  by_cases hx : x ∈ F
  · exact e.image_connectedComponentIn hx
  · rw [connectedComponentIn_eq_empty hx, image_empty,
      connectedComponentIn_eq_empty fun h => hx (e.injective.mem_set_image.1 h)]

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- **Homeomorphisms keep what a picture shows.**  Let a homeomorphism of the plane keep the points
of the unit circle and the disc inside it, and carry the holes and the strands of one picture to
those of another one.  Then the second picture shows every planar arc diagram that the first one
shows. -/
theorem ArcPicture.Shows.map {P Q : ArcPicture ks p} {D : PlanarArcCode (Fin d) ks k}
    (h : P.Shows D) (e : ℂ ≃ₜ ℂ) (hc : ∀ z, ‖z‖ = 1 → e z = z)
    (hb : e '' closedBall 0 1 = closedBall 0 1) (hs : e '' P.strands = Q.strands)
    (hh : ∀ i w, ‖w‖ ≤ 2 → e (P.hole i w) = Q.hole i w) : Q.Shows D := by
  have hp : ∀ j, ‖p j‖ = 1 := fun j =>
    mem_sphere_zero_iff_norm.1 (P.strands_inter_sphere.symm.subset (mem_range_self j)).2
  have hpt : ∀ x, e (P.point x) = Q.point x := by
    rintro (j | x)
    · exact hc _ (hp j)
    · exact hh _ _ (by simp [norm_markedPoint])
  have hnext : ∀ ε x, e (P.nextTo ε x) = Q.nextTo ε x := by
    rintro ε (j | x)
    · exact hc (p j * Complex.exp (ε * Complex.I))
        (by rw [norm_mul, hp, Complex.norm_exp_ofReal_mul_I, one_mul])
    · refine hh _ _ ?_
      rw [← Complex.ofReal_neg, norm_mul, Complex.norm_exp_ofReal_mul_I]
      simp [norm_markedPoint]
  have hfield : e '' P.field = Q.field := by
    rw [field, image_sdiff e.injective, hb, image_union, hs, image_iUnion, field]
    congr 3
    refine funext fun i => (image_image _ _ _).trans (image_congr fun w hw => hh i w ?_)
    exact (mem_ball_zero_iff.1 hw).le
  have hcomp : ∀ F : Set ℂ, image e '' (connectedComponentIn F '' F) =
      connectedComponentIn (e '' F) '' (e '' F) := fun F => by
    simp only [image_image, image_connectedComponentIn_eq]
  obtain ⟨⟨h1, h2⟩, C, L, hC, hCr, hL, hLr, hx, hn, hi, hlr⟩ := h
  have hloops : image e '' {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K} =
      {K ∈ connectedComponentIn Q.strands '' Q.strands | ∀ x, Q.point x ∉ K} := by
    rw [← hs, ← hcomp]
    ext K
    simp only [mem_image, mem_ofPred_eq, ← hpt]
    constructor
    · rintro ⟨K, ⟨hK, hK'⟩, rfl⟩
      exact ⟨⟨K, hK, rfl⟩, fun x hx => hK' x (e.injective.mem_set_image.1 hx)⟩
    · rintro ⟨⟨K, hK, rfl⟩, hK'⟩
      exact ⟨K, ⟨hK, fun x hx => hK' x (mem_image_of_mem e hx)⟩, rfl⟩
  refine ⟨⟨fun x y => ?_, ?_⟩, fun r => e '' C r, fun l => e '' L l,
    e.injective.image_injective.comp hC, ?_, e.injective.image_injective.comp hL, ?_, fun x => ?_,
    ?_, fun i => ?_, fun l a => ?_⟩
  · rw [← hs, ← hpt, ← hpt, ← image_connectedComponentIn_eq, e.injective.mem_set_image, h1]
  · rw [← hloops, (e.injective.image_injective.injOn).encard_image, h2]
  · rw [range_comp' (image e) C, hCr, hcomp, hfield]
  · rw [range_comp' (image e) L, hLr, hloops]
  · filter_upwards [hx x] with ε hε
    exact hnext ε x ▸ mem_image_of_mem e hε
  · filter_upwards [hn] with ε hε
    refine ⟨_, hε, hc _ ?_⟩
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  · exact hh i (-2) (by simp) ▸ mem_image_of_mem e (hi i)
  · rw [hlr, ← e.image_closure, image_subset_image_iff e.injective]

/-- A diffeomorphism of the disc that is the identity near the circle carries smooth curves to
smooth curves. -/
theorem isNeatCurve_preimage {T : Set ℂ} (hT : IsNeatCurve T) (R : ℂ ≃ₘ[ℝ] ℂ) {b : ℝ} (hb : b < 1)
    (hR : ∀ z, b ≤ ‖z‖ → R z = z) (hR' : ∀ z, ‖R z‖ ≤ 1 ↔ ‖z‖ ≤ 1) : IsNeatCurve (R ⁻¹' T) := by
  intro z hz
  obtain ⟨U, g, hU, hzU, hg, hv, heq⟩ := hT (R z) hz
  have hgR : ContDiff ℝ ∞ fun q => g (R q) := hg.comp R.contDiff
  refine ⟨R ⁻¹' U, fun q => g (R q), hU.preimage R.continuous, hzU, hgR, fun q hq => ?_, ?_⟩
  · obtain ⟨v, hvq, hne⟩ := hv (R q) hq
    by_cases hq1 : ‖q‖ = 1
    · refine ⟨v, by rwa [hR q (hb.le.trans hq1.ge)] at hvq, ?_⟩
      have h1 : (fun q => g (R q)) =ᶠ[𝓝 q] g := by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt (hb.trans_eq hq1.symm)]
          with x hx
        rw [hR x hx.le]
      rwa [h1.fderiv_eq, ← hR q (hb.le.trans hq1.ge)]
    · refine ⟨fderiv ℝ R.symm (R q) v, fun h => absurd h hq1, ?_⟩
      have h1 : (fun x => g (R (R.symm x))) = g := funext fun x => by rw [R.apply_symm_apply]
      have h2 := (hgR.differentiable (by simp) (R.symm (R q))).hasFDerivAt.comp (R q)
        (R.symm.contDiff.differentiable (by simp) (R q)).hasFDerivAt
      rw [R.symm_apply_apply] at h2
      rw [← h1, show (fun x => g (R (R.symm x))) = (fun q => g (R q)) ∘ R.symm from rfl,
        h2.fderiv] at hne
      exact hne
  · ext q
    have h1 := Set.ext_iff.1 heq (R q)
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, hR', mem_preimage] at h1 ⊢
    exact h1

/-- **Squeezing the holes.**  A planar arc diagram that has a picture has one whose holes lie in the
disc of radius `1 / 2`. -/
theorem exists_pictureOf_hole_lt {D : PlanarArcDiagram (Fin d) ks k} (P : PictureOf D p) :
    ∃ Q : PictureOf D p, ∀ i w, ‖w‖ ≤ 3 → ‖Q.hole i w‖ < 1 / 2 := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨a, ⟨ha, ha1⟩, hPa⟩ := exists_pos_lt_subset_ball one_pos
    (isClosed_iUnion_of_finite fun i => isClosed_closedBall (x := P.center i) (ε := 3 * ‖P.axis i‖))
    (iUnion_subset P.closedBall_subset)
  obtain ⟨b, hab, hb⟩ := exists_between ha1
  obtain ⟨R, -, hR, hRb, hRb', -⟩ := Manifold.exists_radialStretch (E := ℂ) (ε := a / 4)
    (by positivity) (by linarith) hab
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hR4 : ∀ z : ℂ, ‖z‖ ≤ a → R (z / 4) = z := fun z hz => by
    rw [hR _ (by rw [norm_div]; norm_num; linarith), show a / (a / 4) = 4 by field_simp]
    simp [mul_div_cancel₀]
  have hR1 : ∀ z, ‖R z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rcases le_total b ‖z‖ with h | h
    · rw [hRb z h]
    · exact ⟨fun _ => h.trans hb.le, fun _ => (hRb' z h).trans hb.le⟩
  have hball : ∀ (i : Fin d) {r : ℝ}, r ≤ 3 → ∀ z ∈ closedBall (P.center i) (r * ‖P.axis i‖),
      ‖z‖ < a := fun i r hr z hz =>
    mem_ball_zero_iff.1 (hPa (mem_iUnion.2 ⟨i, closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) hz⟩))
  -- the squeezed holes
  have hmem : ∀ (i : Fin d) {r : ℝ}, r ≤ 3 → ∀ x, x ∈ closedBall (P.center i / 4)
      (r * ‖P.axis i / 4‖) ↔ R x ∈ closedBall (P.center i) (r * ‖P.axis i‖) := fun i r hr x => by
    have h1 : x ∈ closedBall (P.center i / 4) (r * ‖P.axis i / 4‖) ↔
        4 * x ∈ closedBall (P.center i) (r * ‖P.axis i‖) := by
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
        show 4 * x - P.center i = 4 * (x - P.center i / 4) by ring, norm_mul, norm_div]
      norm_num
      constructor <;> intro h <;> linarith
    rw [h1]
    constructor
    · intro h
      have h2 := hR4 _ (hball i hr _ h).le
      rw [mul_div_cancel_left₀ _ h4] at h2
      rwa [h2]
    · intro h
      have h2 := R.injective (hR4 _ (hball i hr _ h).le)
      rwa [← h2, mul_div_cancel₀ _ h4]
  have hhole : ∀ i w, ‖w‖ ≤ 3 → R (P.center i / 4 + P.axis i / 4 * w) = P.hole i w := by
    intro i w hw
    rw [← hR4 _ (hball i le_rfl _ ((P.hole_mem_closedBall i).2 hw)).le, ArcPicture.hole]
    congr 1
    ring
  let Q : ArcPicture ks p :=
    { center := fun i => P.center i / 4
      axis := fun i => P.axis i / 4
      strands := R ⁻¹' P.strands
      strictMono_arg := P.strictMono_arg
      axis_ne_zero := fun i => div_ne_zero (P.axis_ne_zero i) h4
      closedBall_subset := fun i x hx => by
        have h1 := hball i le_rfl _ ((hmem i le_rfl x).1 hx)
        have h2 := R.injective (hR4 _ h1.le)
        rw [mem_ball_zero_iff, ← h2, norm_div]
        norm_num
        linarith
      disjoint := fun i j h => disjoint_left.2 fun x hx hx' => disjoint_left.1 (P.disjoint h)
        ((hmem i le_rfl x).1 hx) ((hmem j le_rfl x).1 hx')
      mem_strands_iff := fun i w hw => by
        rw [mem_preimage, hhole i w hw]
        exact P.mem_strands_iff i w hw
      isClosed_strands := P.isClosed_strands.preimage R.continuous
      isNeatCurve := by
        have h1 := isNeatCurve_preimage P.isNeatCurve R hb hRb hR1
        rwa [preimage_sdiff, preimage_iUnion, iUnion_congr fun i =>
          show R ⁻¹' closedBall (P.center i) (2 * ‖P.axis i‖) =
            closedBall (P.center i / 4) (2 * ‖P.axis i / 4‖) from
            Set.ext fun x => (hmem i (by norm_num) x).symm] at h1
      strands_inter_sphere := by
        rw [← P.strands_inter_sphere]
        ext z
        refine and_congr_left fun hz => ?_
        rw [mem_preimage, hRb z (hb.le.trans (mem_sphere_zero_iff_norm.1 hz).ge)] }
  refine ⟨⟨Q, P.shows.map R.symm.toHomeomorph (fun z hz => ?_) ?_ ?_ fun i w hw => ?_⟩,
    fun i w hw => ?_⟩
  · exact R.symm_apply_eq.2 (hRb z (hb.le.trans hz.ge)).symm
  · refine (R.symm.toEquiv.image_eq_preimage_symm _).trans (Set.ext fun z => ?_)
    exact mem_closedBall_zero_iff.trans ((hR1 z).trans mem_closedBall_zero_iff.symm)
  · exact R.symm.toEquiv.image_eq_preimage_symm _
  · exact R.symm_apply_eq.2 (hhole i w (by linarith)).symm
  · have h1 := hball i le_rfl _ ((P.hole_mem_closedBall i).2 hw)
    have h2 : Q.hole i w = P.hole i w / 4 := R.injective ((hhole i w hw).trans (hR4 _ h1.le).symm)
    change ‖Q.hole i w‖ < 1 / 2
    rw [h2, norm_div]
    norm_num
    linarith

end RefinedNotions
