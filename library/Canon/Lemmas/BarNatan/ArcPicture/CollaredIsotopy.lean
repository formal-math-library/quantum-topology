/-
Collared pictures of one planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collared
import Canon.Lemmas.BarNatan.ArcPicture.Direction
import Canon.Lemmas.BarNatan.ArcPicture.Uniqueness
import Canon.Lemmas.Manifold.BallStretch

/-!
# Collared pictures of one diagram

Two pictures with one record are isotopic, and the isotopy can be prescribed in the holes and
outside the disc.  Two collared pictures with one record differ by a homeomorphism of the plane that
is the identity near the outer circle and a similarity near every hole.

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_isIsotopy_eq`
* `BarNatan.ArcPicture.IsNumbering.exists_homeomorph`
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

variable {ι : Type}

namespace HoledDisc

variable (H H' : HoledDisc ι)

/-- The similarity that takes the unit disc to the hole `i`, as a homeomorphism of the plane. -/
def coordHomeo (i : ι) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ _ (H.radius_mul_start_ne_zero i)).trans (Homeomorph.addLeft (H.centre i))

theorem coordHomeo_apply (i : ι) (w : ℂ) : H.coordHomeo i w = H.coord i w := rfl

theorem coordHomeo_image_closedBall (i : ι) {r : ℝ} :
    H.coordHomeo i '' closedBall 0 r = closedBall (H.centre i) (H.radius i * r) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall, coordHomeo_apply, dist_coord]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (H.radius_pos i).le
  · intro hz
    obtain ⟨w, rfl⟩ := (H.coordHomeo i).surjective z
    rw [mem_closedBall, coordHomeo_apply, dist_coord, mul_le_mul_iff_right₀ (H.radius_pos i)] at hz
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)

/-- The holes can be made larger by the factor `1 + δ` in the disc of radius `1 - δ`. -/
structure HasRoom (δ : ℝ) : Prop where
  lt_one : δ < 1
  norm_lt : ∀ i, ‖H.centre i‖ + H.radius i * (1 + δ) < 1 - δ
  dist_lt : ∀ i j, i ≠ j →
    H.radius i * (1 + δ) + H.radius j * (1 + δ) < dist (H.centre i) (H.centre j)

theorem norm_centre_add_radius_lt (i : ι) : ‖H.centre i‖ + H.radius i < 1 := by
  have hr := H.radius_pos i
  obtain ⟨u, hu⟩ : ∃ u : Circle, H.centre i = (‖H.centre i‖ : ℝ) * u :=
    ⟨Circle.exp (H.centre i).arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  have := H.closedBall_subset i (show H.centre i + H.radius i * u ∈ closedBall _ _ by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, Jordan.norm_ofReal_mul_circle hr.le])
  rw [mem_ball_zero_iff] at this
  conv_lhs at this => rw [hu, ← add_mul, ← Complex.ofReal_add]
  rwa [Jordan.norm_ofReal_mul_circle (by positivity)] at this

theorem radius_add_radius_lt {i j : ι} (h : i ≠ j) :
    H.radius i + H.radius j < dist (H.centre i) (H.centre j) :=
  (disjoint_closedBall_closedBall_iff (H.radius_pos i).le (H.radius_pos j).le).1
    (H.pairwise_disjoint h)

theorem eventually_hasRoom [Finite ι] : ∀ᶠ δ in 𝓝[>] (0 : ℝ), H.HasRoom δ := by
  have key : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < g δ := fun hf hg h =>
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ‖H.centre i‖ + H.radius i * (1 + δ) < 1 - δ :=
    eventually_all.2 fun i => key (by fun_prop) (by fun_prop) (by
      simpa using H.norm_centre_add_radius_lt i)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      H.radius i * (1 + δ) + H.radius j * (1 + δ) < dist (H.centre i) (H.centre j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : i = j
      · exact .of_forall fun δ hij => absurd h hij
      · exact (key (by fun_prop) (by fun_prop) (by simpa using H.radius_add_radius_lt h)).mono
          fun _ h _ => h
  filter_upwards [key continuous_id continuous_const (one_pos : (0 : ℝ) < 1), h1, h2]
    with δ h h' h''
  exact ⟨h, h', h''⟩

variable {H} {δ : ℝ}

namespace HasRoom

variable (h : H.HasRoom δ) (hδ : 0 < δ)
include h

theorem norm_coord_lt (i : ι) {w : ℂ} (hw : ‖w‖ ≤ 1 + δ) : ‖H.coord i w‖ < 1 - δ := by
  have h1 := dist_triangle (H.coord i w) (H.centre i) 0
  rw [dist_zero_right, dist_zero_right, H.dist_coord] at h1
  have h2 := mul_le_mul_of_nonneg_left hw (H.radius_pos i).le
  linarith [h.norm_lt i]

theorem eq_of_coord_eq {i j : ι} {w w' : ℂ} (hw : ‖w‖ ≤ 1 + δ) (hw' : ‖w'‖ ≤ 1 + δ)
    (e : H.coord i w = H.coord j w') : i = j := by
  by_contra hij
  have h1 := dist_triangle (H.centre i) (H.coord i w) (H.centre j)
  rw [dist_comm _ (H.coord i w), H.dist_coord, e, H.dist_coord] at h1
  have h2 := mul_le_mul_of_nonneg_left hw (H.radius_pos i).le
  have h3 := mul_le_mul_of_nonneg_left hw' (H.radius_pos j).le
  linarith [h.dist_lt i j hij]

include hδ

/-- A homeomorphism of the plane that moves points along the radii of the circles near them: it
makes the holes larger and the outer circle smaller. -/
theorem exists_expansion [Finite ι] : ∃ v : ℂ ≃ₜ ℂ,
    (∀ z, 1 ≤ ‖z‖ → v z = (1 - δ / 2 : ℝ) * z) ∧
    (∀ i w, ‖w‖ ≤ 1 → v (H.coord i w) = H.coord i ((1 + δ / 2 : ℝ) * w)) ∧
    (∀ z, 1 - δ ≤ ‖z‖ → ∃ t : ℝ, 0 < t ∧ v z = t * z ∧ 1 - δ ≤ ‖(t * z : ℂ)‖) ∧
    (∀ i w, ‖w‖ ≤ 1 + δ → ∃ t : ℝ, 0 < t ∧ v (H.coord i w) = H.coord i (t * w) ∧
      ‖(t * w : ℂ)‖ ≤ 1 + δ) ∧
    ∀ z, ‖z‖ ≤ 1 - δ → (∀ i w, ‖w‖ ≤ 1 + δ → z ≠ H.coord i w) → v z = z := by
  have hδ1 := h.lt_one
  have hκ : 0 < 1 - δ / 2 := by linarith
  have hb : 0 < 1 + δ := by linarith
  have hbC : ((1 + δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  obtain ⟨R, hRc, hR1, hRb, hRb', -⟩ := Manifold.exists_radialStretch (E := ℂ) (ε := 1)
    (a := 1 + δ / 2) (b := 1 + δ) one_pos (by linarith) (by linarith)
  obtain ⟨S, hSc, hS1, hSb, -, hSa⟩ := Manifold.exists_radialStretch (E := ℂ) (ε := 1 - δ)
    (a := (1 - δ) / (1 - δ / 2)) (b := 1) (by linarith)
    (by rw [le_div_iff₀ hκ]; nlinarith) (by rw [div_lt_one hκ]; linarith)
  let T : ℂ ≃ₜ ℂ := S.toHomeomorph.trans
    (Homeomorph.mulLeft₀ ((1 - δ / 2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 hκ.ne'))
  have hT : ∀ z, T z = (1 - δ / 2 : ℝ) * S z := fun z => rfl
  have hT1 : ∀ z, ‖z‖ ≤ 1 - δ → T z = z := fun z hz => by
    have h1 : (1 - δ / 2) * ((1 - δ) / (1 - δ / 2) / (1 - δ)) = 1 := by
      rw [div_right_comm, div_self (sub_pos.2 hδ1).ne', mul_one_div_cancel hκ.ne']
    rw [hT, hS1 z hz, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one,
      one_mul]
  let e (i : ι) : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ hbC).trans (H.coordHomeo i)
  let e' (i : ι) : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ _ hbC).trans (R.toHomeomorph.trans (H.coordHomeo i))
  have he : ∀ i w, e i w = H.coord i ((1 + δ : ℝ) * w) := fun _ _ => rfl
  have he' : ∀ i w, e' i w = H.coord i (R ((1 + δ : ℝ) * w)) := fun _ _ => rfl
  have hn : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖((1 + δ : ℝ) * w : ℂ)‖ ≤ 1 + δ := fun hw => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    exact mul_le_of_le_one_right hb.le hw
  obtain ⟨v, hv, hve⟩ := Jordan.exists_homeomorph_replace T (e := e) (e' := e')
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hww⟩
      exact hij (h.eq_of_coord_eq (hn (mem_closedBall_zero_iff.1 hw))
        (hn (mem_closedBall_zero_iff.1 hw')) hww.symm)))
    fun i t => by
      rw [he, he', hT1 _ (h.norm_coord_lt i (hn t.norm_coe.le)).le, hRb]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hvT : ∀ z, 1 - δ ≤ ‖z‖ → v z = T z := fun z hz => hv z fun hz' => by
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz'
    exact (h.norm_coord_lt i (hn (mem_ball_zero_iff.1 hw).le)).not_ge hz
  have hvR : ∀ i w, ‖w‖ ≤ 1 + δ → v (H.coord i w) = H.coord i (R w) := fun i w hw => by
    have h1 : ((1 + δ : ℝ) : ℂ) * (((1 + δ : ℝ) : ℂ)⁻¹ * w) = w := mul_inv_cancel_left₀ hbC w
    have h2 := hve i (((1 + δ : ℝ) : ℂ)⁻¹ * w) (by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le, inv_mul_le_iff₀ hb]
      linarith)
    rwa [he, he', h1] at h2
  refine ⟨v, fun z hz => ?_, fun i w hw => ?_, fun z hz => ?_, fun i w hw => ?_, fun z hz hz' => ?_⟩
  · rw [hvT z (by linarith), hT, hSb z hz]
  · rw [hvR i w (by linarith), hR1 w hw, div_one, Complex.real_smul]
  · obtain ⟨c, hc, hcz⟩ := hSc z
    refine ⟨(1 - δ / 2) * c, mul_pos hκ hc, ?_, ?_⟩
    · rw [hvT z hz, hT, hcz, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    · have h1 := hSa z hz
      rw [div_le_iff₀ hκ, hcz, norm_smul, Real.norm_of_nonneg hc.le] at h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hκ hc).le]
      linarith
  · obtain ⟨c, hc, hcw⟩ := hRc w
    have h1 := hRb' w hw
    rw [hcw, Complex.real_smul] at h1
    exact ⟨c, hc, by rw [hvR i w hw, hcw, Complex.real_smul], h1⟩
  · rw [hv z fun h1 => ?_, hT1 z hz]
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h1
    exact hz' i _ (hn (mem_ball_zero_iff.1 hw).le) rfl

end HasRoom

theorem mem_surface_iff_coord {z : ℂ} :
    z ∈ H.surface ↔ ‖z‖ ≤ 1 ∧ ∀ i w, ‖w‖ < 1 → H.coord i w ≠ z := by
  have key : ∀ i w, H.coord i w ∈ ball (H.centre i) (H.radius i) ↔ ‖w‖ < 1 := fun i w => by
    rw [mem_ball, dist_coord, mul_lt_iff_lt_one_right (H.radius_pos i)]
  simp only [surface, Set.mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, not_exists]
  refine and_congr_right fun _ => forall_congr' fun i => ⟨?_, fun h hz => ?_⟩
  · rintro h w hw rfl
    exact h ((key i w).2 hw)
  · obtain ⟨w, rfl⟩ := (H.coordHomeo i).surjective z
    exact h w ((key i w).1 hz) rfl

end HoledDisc

namespace ArcPicture

variable {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}

/-- **An isotopy of pictures with one record can be prescribed** in the holes and outside the disc,
if the marked points are carried to the marked points there. -/
theorem IsNumbering.exists_isIsotopy_eq [Fintype ι] [DecidableEq ι] {c : PlanarArcCode ι ks k}
    {L L' : Fin c.toArcDiagram.loops → Set ℂ} {R R' : Fin c.regions → Set ℂ}
    (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R') (h1 : P.start none = 1)
    (h1' : P'.start none = 1) {ψ : Option ι → ℂ ≃ₜ ℂ}
    (hψ : ∀ b, (Homeomorph.refl ℂ).IsotopicB (ψ b))
    (hB : ∀ b, ψ b '' closedBall 0 1 = closedBall 0 1) (hψ1 : ∀ b, ψ b 1 = 1)
    (hm : ∀ b p, ψ b (Circle.exp (P.angle (endOn b p))) = Circle.exp (P'.angle (endOn b p))) :
    ∃ f, P.IsIsotopy P' f ∧ (∀ z, 1 ≤ ‖z‖ → f z = ψ none z) ∧
      (∀ i w, ‖w‖ ≤ 1 → f (P.coord i w) = P'.coord i (ψ (some i) w)) ∧ ∀ l, f '' L l = L' l := by
  choose g hg0 hg hgψ using fun b => exists_orderIso_of_isotopicB (hψ b) (hB b) (hψ1 b)
  have hpoint {Q : ArcPicture ι ks k} (hQ : Q.start none = 1) (θ) :
      Q.point none θ = Circle.exp θ := by simp [HoledDisc.point, hQ]
  obtain ⟨f₀, -, hf₀, hA, hL⟩ := h.exists_isotopy_of_orderIso h' hg0 hg fun b p => by
    have h2 := P.angle_mem_Ico (endOn b p)
    refine P'.injOn_point none ⟨?_, ?_⟩ (P'.angle_mem_Ico _) ?_
    · exact (hg0 b).symm.trans_le ((g b).monotone h2.1)
    · have := hg b 0
      rw [zero_add, hg0, zero_add] at this
      exact ((g b).strictMono h2.2).trans_eq this
    · rw [hpoint h1', hpoint h1', ← hgψ, hm]
  obtain ⟨f₁, h₁, h₁'⟩ := Jordan.exists_homeomorph_replace (Λ := Unit) (ψ none)
    (e := fun _ => Homeomorph.refl ℂ) (e' := fun _ => f₀) Subsingleton.pairwise fun _ t => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
      have := hf₀ none θ
      rw [hpoint h1, hpoint h1'] at this
      exact (hgψ none θ).trans this.symm
  have h₁ (z : ℂ) (hz : 1 ≤ ‖z‖) : f₁ z = ψ none z := h₁ z (by simpa using hz)
  have h₁' (z : ℂ) (hz : ‖z‖ ≤ 1) : f₁ z = f₀ z := h₁' () z hz
  have hn (i w) (hw : ‖w‖ ≤ 1) : ‖P.coord i w‖ < 1 := mem_ball_zero_iff.1
    (P.closedBall_subset i ((P.coord_mem_closedBall i).2 hw))
  obtain ⟨f, h₂, h₂'⟩ := Jordan.exists_homeomorph_replace f₁ (e := P.coordHomeo)
    (e' := fun i => (ψ (some i)).trans (P'.coordHomeo i))
    (by simpa [P.coordHomeo_image_closedBall] using P.pairwise_disjoint) fun i t => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
      have := hf₀ (some i) θ
      rw [P.point_eq_coord, P'.point_eq_coord, ← hgψ] at this
      exact (h₁' _ (hn i _ (Circle.norm_coe _).le).le).trans this
  have hout (z : ℂ) (hz : 1 ≤ ‖z‖) : f z = ψ none z := by
    rw [h₂ z fun hz' => ?_, h₁ z hz]
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz'
    exact (hn i w (mem_ball_zero_iff.1 hw).le).not_ge hz
  have hs (z : ℂ) (hz : z ∈ P.surface) : f z = f₀ z := by
    have hz' := P.mem_surface_iff_coord.1 hz
    rw [h₂ z fun hz₁ => ?_, h₁' z hz'.1]
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz₁
    exact hz'.2 i w (mem_ball_zero_iff.1 hw) rfl
  have hsA {A} (hA : A ∈ P.arcs) : f '' A = f₀ '' A :=
    image_congr fun z hz => hs z (P.sUnion_arcs_subset ⟨A, hA, hz⟩)
  refine ⟨f, ⟨?_, ?_, fun i => ?_, fun b => ?_, ?_⟩, hout, h₂', fun l => ?_⟩
  · have h2 := (Jordan.isotopicB_of_forall_one_le_norm (S := fun _ => .refl ℂ)
      (f := f.trans (ψ none).symm) continuous_snd rfl (fun _ _ => rfl) fun z hz =>
        (ψ none).symm_apply_eq.2 (hout z hz)).trans_homeomorph (hψ none)
    rwa [show (f.trans (ψ none).symm).trans (ψ none) = f from Homeomorph.ext fun z => by simp] at h2
  · have h2 : f '' (closedBall 0 1)ᶜ = ψ none '' (closedBall 0 1)ᶜ :=
      image_congr fun z hz => hout z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
    rwa [image_compl_eq f.bijective, image_compl_eq (ψ none).bijective, hB, compl_inj_iff] at h2
  · have hcell (Q : ArcPicture ι ks k) :
        Q.coordHomeo i '' closedBall 0 1 = closedBall (Q.centre i) (Q.radius i) := by
      rw [Q.coordHomeo_image_closedBall, mul_one]
    rw [← hcell, ← hcell, image_image]
    conv_rhs => rw [← hB (some i), image_image]
    exact image_congr fun w hw => h₂' i w (mem_closedBall_zero_iff.1 hw)
  · rw [hs _ (P.range_circleMap_subset_surface b ⟨_, (P.point_eq b 0).symm⟩), hf₀, hg0]
  · rw [← hA]
    exact image_congr fun A hA => hsA hA
  · rw [← hL, hsA (h.closed_arcs.mapsTo (mem_univ l)).1]

/-- An isotopy of pictures with one record can be prescribed in the holes, if the marked points are
carried to the marked points there. -/
theorem IsNumbering.exists_isIsotopy_coord_eq [Fintype ι] [DecidableEq ι] {c : PlanarArcCode ι ks k}
    {L L' : Fin c.toArcDiagram.loops → Set ℂ} {R R' : Fin c.regions → Set ℂ}
    (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R') (h1 : P.start none = 1)
    (h1' : P'.start none = 1) {ψ : ι → ℂ ≃ₜ ℂ} (hψ : ∀ i, (Homeomorph.refl ℂ).IsotopicB (ψ i))
    (hB : ∀ i, ψ i '' closedBall 0 1 = closedBall 0 1) (hψ1 : ∀ i, ψ i 1 = 1)
    (hm : ∀ i p, ψ i (Circle.exp (P.angle (.inr ⟨i, p⟩))) = Circle.exp (P'.angle (.inr ⟨i, p⟩))) :
    ∃ f, P.IsIsotopy P' f ∧ (∀ i w, ‖w‖ ≤ 1 → f (P.coord i w) = P'.coord i (ψ i w)) ∧
      ∀ l, f '' L l = L' l := by
  obtain ⟨f, hf, -⟩ := h.exists_isotopy h'
  have hpoint {Q : ArcPicture ι ks k} (hQ : Q.start none = 1) (θ) :
      Q.point none θ = Circle.exp θ := by simp [HoledDisc.point, hQ]
  have hf1 : f 1 = 1 := by
    have := hf.2.2.2.1 none
    rwa [hpoint h1, hpoint h1', Circle.exp_zero] at this
  obtain ⟨f', hf', -, hc, hL⟩ := h.exists_isIsotopy_eq h' h1 h1' (ψ := fun b => b.elim f ψ)
    (Option.rec hf.1 hψ) (Option.rec hf.2.1 hB) (Option.rec hf1 hψ1) (Option.rec (fun p => by
      rw [← hpoint h1, ← hpoint h1', ← mark_endOn, ← mark_endOn]
      exact hf.map_mark _) hm)
  exact ⟨f', hf', hc, hL⟩

/-- A connected set of points of the arcs lies on one arc. -/
theorem subset_of_isPreconnected_of_mem_arcs {A K : Set ℂ} (hA : A ∈ P.arcs) (hK : IsPreconnected K)
    (hKA : K ⊆ ⋃₀ P.arcs) {z : ℂ} (hz : z ∈ K) (hzA : z ∈ A) : K ⊆ A := by
  have hd : Disjoint A (⋃₀ (P.arcs \ {A})) :=
    disjoint_sUnion_right.2 fun B hB => P.disjoint_arcs hA hB.1 (Ne.symm hB.2)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK A (⋃₀ (P.arcs \ {A}))
    (isCompact_of_mem_arcs hA).isClosed ?_ (fun w hw => ?_) (by rw [hd.inter_eq, inter_empty])
    ).resolve_right fun h => disjoint_left.1 hd hzA (h hz)
  · rw [sUnion_eq_biUnion]
    exact (P.finite_arcs.subset sdiff_subset).isClosed_biUnion fun B hB =>
      (isCompact_of_mem_arcs hB.1).isClosed
  · obtain ⟨B, hB, hwB⟩ := hKA hw
    by_cases h : B = A
    exacts [.inl (h ▸ hwB), .inr ⟨B, ⟨hB, h⟩, hwB⟩]

/-- In the rings of width `δ` along the circles, which do not meet, the arcs of the picture `P` are
radial. -/
structure HasCollar (P : ArcPicture ι ks k) (δ : ℝ) : Prop extends P.HasRoom δ where
  pos : 0 < δ
  mem_iff : ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 → (z ∈ ⋃₀ P.arcs ↔ z / ‖z‖ ∈ circlePoints k)
  coord_mem_iff : ∀ (i : ι) (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ 1 + δ →
    (P.coord i w ∈ ⋃₀ P.arcs ↔ w / ‖w‖ ∈ circlePoints (ks i))

/-- All sufficiently narrow rings along the circles of a collared picture are collars. -/
theorem IsCollared.eventually_hasCollar [Finite ι] (hP : P.IsCollared) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P.HasCollar δ := by
  obtain ⟨ε, hε, h₁, h₂⟩ := hP.exists_collar
  filter_upwards [P.eventually_hasRoom, nhdsWithin_le_nhds (eventually_le_nhds hε),
    self_mem_nhdsWithin] with δ hR hδ hδ0
  exact ⟨hR, hδ0, fun z hz => h₁ z (by linarith), fun i w hw hw' => h₂ i w hw (by linarith)⟩

/-- The arcs of a picture, prolonged along the radii of the circles. -/
def prolonged (P : ArcPicture ι ks k) : Set ℂ :=
  ⋃₀ P.arcs ∪ {z | 1 ≤ ‖z‖ ∧ z / ‖z‖ ∈ circlePoints k} ∪
    ⋃ i, P.coord i '' {w | ‖w‖ ≤ 1 ∧ w / ‖w‖ ∈ circlePoints (ks i)}

namespace HasCollar

variable {δ : ℝ} (h : P.HasCollar δ)
include h

theorem mem_prolonged_iff_of_le {z : ℂ} (hz : 1 - δ ≤ ‖z‖) :
    z ∈ P.prolonged ↔ z / ‖z‖ ∈ circlePoints k := by
  constructor
  · rintro ((h' | h') | h')
    · exact (h.mem_iff z hz (P.mem_surface_iff_coord.1 (P.sUnion_arcs_subset h')).1).1 h'
    · exact h'.2
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h'
      exact absurd hz (h.norm_coord_lt i (hw.1.trans (by linarith [h.pos]))).not_ge
  · intro h'
    rcases le_total ‖z‖ 1 with hz' | hz'
    · exact .inl (.inl ((h.mem_iff z hz hz').2 h'))
    · exact .inl (.inr ⟨hz', h'⟩)

theorem coord_mem_prolonged_iff {i : ι} {w : ℂ} (hw : ‖w‖ ≤ 1 + δ) :
    P.coord i w ∈ P.prolonged ↔ w / ‖w‖ ∈ circlePoints (ks i) := by
  constructor
  · rintro ((h' | h') | h')
    · refine (h.coord_mem_iff i w (not_lt.1 fun hw' => ?_) hw).1 h'
      exact (P.mem_surface_iff_coord.1 (P.sUnion_arcs_subset h')).2 i w hw' rfl
    · exact absurd h'.1 (by linarith [h.norm_coord_lt i hw, h.pos])
    · obtain ⟨j, w', hw', e⟩ := mem_iUnion.1 h'
      obtain rfl := h.eq_of_coord_eq (hw'.1.trans (by linarith [h.pos])) hw e
      rw [← P.injective_coord _ e]
      exact hw'.2
  · intro h'
    rcases le_total ‖w‖ 1 with hw' | hw'
    · exact .inr (mem_iUnion.2 ⟨i, w, ⟨hw', h'⟩, rfl⟩)
    · exact .inl (.inl ((h.coord_mem_iff i w hw' hw).2 h'))

theorem mem_sUnion_arcs_iff {z : ℂ} : z ∈ ⋃₀ P.arcs ↔ z ∈ P.surface ∧ z ∈ P.prolonged := by
  refine ⟨fun h' => ⟨P.sUnion_arcs_subset h', .inl (.inl h')⟩, ?_⟩
  have hδ := h.pos
  rintro ⟨hz, (h' | h') | h'⟩ <;> rw [P.mem_surface_iff_coord] at hz
  · exact h'
  · exact (h.mem_iff z (by linarith [h'.1]) hz.1).2 h'.2
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h'
    exact (h.coord_mem_iff i w (not_lt.1 fun h => hz.2 i w h rfl)
      (hw.1.trans (by linarith))).2 hw.2

/-- The closed arcs do not meet the collar. -/
theorem notMem_of_isJordanCurve {A : Set ℂ} (hA : A ∈ P.arcs) (hJ : Jordan.IsJordanCurve A) {z : ℂ}
    (hz : z ∈ A) : ‖z‖ ≤ 1 - δ ∧ ∀ i w, ‖w‖ ≤ 1 + δ → z ≠ P.coord i w := by
  have hi := subset_inner_of_isJordanCurve hA hJ
  have hzs := P.mem_surface_iff_coord.1 (P.inner_subset_surface (hi hz))
  have hn : ∀ {w : ℂ} {t : ℝ}, w ≠ 0 → 0 ≤ t → ‖(t * (w / ‖w‖) : ℂ)‖ = t := fun hw ht => by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw), mul_one, Real.norm_of_nonneg ht]
  have hd : ∀ {w : ℂ} {t : ℝ}, w ≠ 0 → 0 < t →
      (t * (w / ‖w‖) : ℂ) / ‖(t * (w / ‖w‖) : ℂ)‖ = w / ‖w‖ := fun hw ht => by
    rw [hn hw ht.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]
  have hw : ∀ {w : ℂ}, w ≠ 0 → (‖w‖ * (w / ‖w‖) : ℂ) = w := fun hw =>
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  constructor
  · by_contra! h1
    have h0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (sub_pos.2 h.lt_one) h1)
    have h2 := (h.mem_iff z h1.le hzs.1).1 ⟨A, hA, hz⟩
    have h3 := subset_of_isPreconnected_of_mem_arcs hA
      (isPreconnected_Icc.image (fun t : ℝ => (t * (z / ‖z‖) : ℂ)) (by fun_prop)) (by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : 0 < t := (norm_pos_iff.2 h0).trans_le ht.1
        exact (h.mem_iff _ (by rw [hn h0 ht0.le]; exact h1.le.trans ht.1)
          (by rw [hn h0 ht0.le]; exact ht.2)).2 (by rwa [hd h0 ht0]))
      ⟨_, left_mem_Icc.2 hzs.1, hw h0⟩ hz ⟨1, right_mem_Icc.2 hzs.1, rfl⟩
    have h4 := mem_ball_zero_iff.1 (hi h3).1
    rw [hn h0 zero_le_one] at h4
    exact lt_irrefl _ h4
  · rintro i w hwδ rfl
    have h1 : 1 ≤ ‖w‖ := not_lt.1 fun h' => hzs.2 i w h' rfl
    have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    have h2 := (h.coord_mem_iff i w h1 hwδ).1 ⟨A, hA, hz⟩
    have h3 := subset_of_isPreconnected_of_mem_arcs hA
      (isPreconnected_Icc.image (fun t : ℝ => P.coord i (t * (w / ‖w‖) : ℂ))
        (by unfold HoledDisc.coord; fun_prop)) (by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : 0 < t := one_pos.trans_le ht.1
        exact (h.coord_mem_iff i _ (by rw [hn h0 ht0.le]; exact ht.1)
          (by rw [hn h0 ht0.le]; exact ht.2.trans hwδ)).2 (by rwa [hd h0 ht0]))
      ⟨_, right_mem_Icc.2 h1, congrArg _ (hw h0)⟩ hz ⟨1, left_mem_Icc.2 h1, rfl⟩
    exact (hi h3).2 (mem_iUnion.2 ⟨i, (P.coord_mem_closedBall i).2 (hn h0 zero_le_one).le⟩)

/-- A homeomorphism of the plane that makes the holes larger and the outer circle smaller and keeps
the prolonged arcs, and the points of the closed arcs. -/
theorem exists_expansion [Finite ι] : ∃ v : ℂ ≃ₜ ℂ,
    (∀ z, 1 ≤ ‖z‖ → v z = (1 - δ / 2 : ℝ) * z) ∧
    (∀ i w, ‖w‖ ≤ 1 → v (P.coord i w) = P.coord i ((1 + δ / 2 : ℝ) * w)) ∧
    (∀ z, v z ∈ P.prolonged ↔ z ∈ P.prolonged) ∧
    ∀ A ∈ P.arcs, Jordan.IsJordanCurve A → ∀ z ∈ A, v z = z := by
  obtain ⟨v, h₁, h₂, h₃, h₄, h₅⟩ := h.toHasRoom.exists_expansion h.pos
  have ht : ∀ {t : ℝ} {z : ℂ}, 0 < t → (t * z : ℂ) / ‖(t * z : ℂ)‖ = z / ‖z‖ := fun {t z} ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ht.ne')]
  refine ⟨v, h₁, h₂, fun z => ?_, fun A hA hJ z hz =>
    (h.notMem_of_isJordanCurve hA hJ hz).elim (h₅ z)⟩
  by_cases hz : 1 - δ ≤ ‖z‖
  · obtain ⟨t, ht0, hvt, hn⟩ := h₃ z hz
    rw [hvt, h.mem_prolonged_iff_of_le hn, h.mem_prolonged_iff_of_le hz, ht ht0]
  by_cases hz' : ∃ i w, ‖w‖ ≤ 1 + δ ∧ z = P.coord i w
  · obtain ⟨i, w, hw, rfl⟩ := hz'
    obtain ⟨t, ht0, hvt, hn⟩ := h₄ i w hw
    rw [hvt, h.coord_mem_prolonged_iff hn, h.coord_mem_prolonged_iff hw, ht ht0]
  · rw [h₅ z (not_le.1 hz).le fun i w hw e => hz' ⟨i, w, hw, e⟩]

end HasCollar

/-- **Two collared pictures with one record** differ by a homeomorphism of the plane that is the
identity near the outer circle and outside it and a similarity near every hole, and that keeps the
numbers of the closed arcs. -/
theorem IsNumbering.exists_homeomorph [Fintype ι] [DecidableEq ι] {c : PlanarArcCode ι ks k}
    {L L' : Fin c.toArcDiagram.loops → Set ℂ} {R R' : Fin c.regions → Set ℂ}
    (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R') (hP : P.IsCollared)
    (hP' : P'.IsCollared) :
    ∃ (g : ℂ ≃ₜ ℂ) (δ : ℝ), 0 < δ ∧ (∀ z, 1 - δ ≤ ‖z‖ → g z = z) ∧
      (∀ i w, ‖w‖ ≤ 1 + δ → g (P.coord i w) = P'.coord i w) ∧ g '' ⋃₀ P.arcs = ⋃₀ P'.arcs ∧
        ∀ l, g '' L l = L' l := by
  obtain ⟨f, hfP, hf, hfi, hfL⟩ := h.exists_isIsotopy_eq h' hP.start_none hP'.start_none
    (ψ := fun _ => .refl ℂ) (fun _ => .refl _) (fun _ => image_id _) (fun _ => rfl) fun b p => by
      rw [hP.angle_eq, hP'.angle_eq]
      rfl
  have hf : ∀ z, 1 ≤ ‖z‖ → f z = z := hf
  have hfi : ∀ i w, ‖w‖ ≤ 1 → f (P.coord i w) = P'.coord i w := hfi
  have hfA : f '' ⋃₀ P.arcs = ⋃₀ P'.arcs := by rw [image_sUnion, hfP.2.2.2.2]
  obtain ⟨δ, hδ, hδ'⟩ := (hP.eventually_hasCollar.and hP'.eventually_hasCollar).exists
  have hδ0 := hδ.pos
  have hδ1 := hδ.lt_one
  obtain ⟨v, hv, hvi, hvX, hvL⟩ := hδ.exists_expansion
  obtain ⟨v', hv', hvi', hvX', hvL'⟩ := hδ'.exists_expansion
  have hfX : ∀ z, f z ∈ P'.prolonged ↔ z ∈ P.prolonged := fun z => by
    have : f '' P.prolonged = P'.prolonged := by
      rw [prolonged, image_union, image_union, image_iUnion, hfA, prolonged]
      congr 2
      · exact (image_congr fun z hz => hf z hz.1).trans (image_id' _)
      · ext1 i
        rw [image_image]
        exact image_congr fun w hw => hfi i w hw.1
    rw [← this, f.injective.mem_set_image]
  set g := v.symm.trans (f.trans v')
  have hg : ∀ y, g (v y) = v' (f y) := fun y => by simp [g]
  have hgX : ∀ z, g z ∈ P'.prolonged ↔ z ∈ P.prolonged := fun z => by
    obtain ⟨y, rfl⟩ := v.surjective z
    rw [hg, hvX', hfX, hvX]
  have hκ : 0 < 1 - δ / 2 := by linarith
  have hκ' : 0 < 1 + δ / 2 := by linarith
  have hg₁ : ∀ z, 1 - δ / 2 ≤ ‖z‖ → g z = z := fun z hz => by
    have h1 : ((1 - δ / 2 : ℝ) : ℂ) * (((1 - δ / 2 : ℝ) : ℂ)⁻¹ * z) = z :=
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hκ.ne') z
    have h2 : 1 ≤ ‖((1 - δ / 2 : ℝ) : ℂ)⁻¹ * z‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ.le, le_inv_mul_iff₀ hκ]
      linarith
    have h3 := hg (((1 - δ / 2 : ℝ) : ℂ)⁻¹ * z)
    rwa [hv _ h2, hf _ h2, hv' _ h2, h1] at h3
  have hg₂ : ∀ i w, ‖w‖ ≤ 1 + δ / 2 → g (P.coord i w) = P'.coord i w := fun i w hw => by
    have h1 : ((1 + δ / 2 : ℝ) : ℂ) * (((1 + δ / 2 : ℝ) : ℂ)⁻¹ * w) = w :=
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hκ'.ne') w
    have h2 : ‖((1 + δ / 2 : ℝ) : ℂ)⁻¹ * w‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ'.le, inv_mul_le_iff₀ hκ']
      linarith
    have h3 := hg (P.coord i (((1 + δ / 2 : ℝ) : ℂ)⁻¹ * w))
    rwa [hvi _ _ h2, hfi _ _ h2, hvi' _ _ h2, h1] at h3
  have hgs : ∀ z, g z ∈ P'.surface ↔ z ∈ P.surface := fun z => by
    rw [P.mem_surface_iff_coord, P'.mem_surface_iff_coord]
    refine and_congr ?_ (forall_congr' fun i => forall_congr' fun w => imp_congr_right fun hw =>
      not_congr ?_)
    · constructor <;> intro hz <;> by_contra! hz'
      · rw [hg₁ z (by linarith)] at hz
        exact hz'.not_ge hz
      · rw [g.injective (hg₁ (g z) (by linarith))] at hz'
        exact hz'.not_ge hz
    · rw [← hg₂ i w (by linarith), g.injective.eq_iff]
  refine ⟨g, δ / 2, half_pos hδ0, hg₁, hg₂, Set.ext fun z => ?_, fun l => ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective z
    rw [g.injective.mem_set_image, hδ.mem_sUnion_arcs_iff, hδ'.mem_sUnion_arcs_iff, hgs, hgX]
  · obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
    obtain ⟨hA', hJ'⟩ := h'.closed_arcs.mapsTo (mem_univ l)
    refine (image_congr fun z hz => ?_).trans (hfL l)
    have h1 := hg z
    rw [hvL _ hA hJ z hz] at h1
    exact h1.trans (hvL' _ hA' hJ' _ (hfL l ▸ mem_image_of_mem f hz))

theorem IsCollared.exists_homeomorph [Fintype ι] [DecidableEq ι] (hP : P.IsCollared)
    (hP' : P'.IsCollared) {c : PlanarArcCode ι ks k} (h : P.IsRecord c) (h' : P'.IsRecord c) :
    ∃ (g : ℂ ≃ₜ ℂ) (δ : ℝ), 0 < δ ∧ (∀ z, 1 - δ ≤ ‖z‖ → g z = z) ∧
      (∀ i w, ‖w‖ ≤ 1 + δ → g (P.coord i w) = P'.coord i w) ∧ g '' ⋃₀ P.arcs = ⋃₀ P'.arcs := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨L', R', h'⟩ := h'
  obtain ⟨g, δ, h1, h2, h3, h4, -⟩ := h.exists_homeomorph h' hP hP'
  exact ⟨g, δ, h1, h2, h3, h4⟩

end ArcPicture

end BarNatan
