import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Approximation

/-!
# Secant maps of complexes of class `C¹`

For fine lattices the secant map of a map strictly differentiable within a face is close to it
with a small Lipschitz constant of the difference; it reproduces a map that is affine on a face; and
a map piecewise affine near a compact set becomes affine on the faces meeting it after subdivision.

## Main results

* `Canon.IsC1Complex.eventually_secantMap_sub_le_chart`
* `Canon.secantMap_eq_of_eqOn_affine`
* `Canon.exists_subdivision_affine_near`
-/

open Set Filter Geometry Metric MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : SimplicialComplex ℝ E} {N : ℕ} {e : Fin N → E}

/-- For fine lattices the secant map of a map strictly differentiable within a face at a point
differs from it nearby in the face by a map with small values and a small Lipschitz constant. -/
theorem StrictWithin.eventually_secantMap_sub_le (he : IsVertexNumbering K e) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) {u : E → F} {A : E →L[ℝ] F} {x₀ : E}
    (hu : StrictWithin u A (convexHull ℝ (s : Set E)) x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ convexHull ℝ (s : Set E) ∩ ball x₀ r,
      ‖secantMap K e n u x - u x‖ ≤ ε ∧
      ∀ y ∈ convexHull ℝ (s : Set E) ∩ ball x₀ r,
        ‖(secantMap K e n u x - u x) - (secantMap K e n u y - u y)‖ ≤ ε * ‖x - y‖ := by
  obtain ⟨C, hC, hCbd⟩ := exists_integral_norm_roundedPoint_sub_le e hK
  obtain ⟨η, hη0, hη⟩ : ∃ η > (0 : ℝ), η * C + η = ε :=
    ⟨ε / (C + 1), by positivity, by field_simp⟩
  obtain ⟨ρ, hρ, hlin⟩ := hu.approx hη0
  refine ⟨ρ / 2, by positivity, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, (∑ i, 2 * ‖e i‖) / n < ρ / 2 ∧
      (‖A‖ + η) * ((∑ i, 2 * ‖e i‖) / n) ≤ ε ∧ 0 < n := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (∑ i, 2 * ‖e i‖)
    refine (h.eventually_lt_const (by positivity)).and (Filter.Eventually.and ?_
      (eventually_gt_atTop 0))
    have h' := h.const_mul (‖A‖ + η)
    rw [mul_zero] at h'
    exact (h'.eventually_lt_const hε).mono fun n hn => hn.le
  refine hsmall.mono fun n ⟨hn1, hn2, hn⟩ x hx => ?_
  have hround : ∀ y ∈ convexHull ℝ (s : Set E) ∩ ball x₀ (ρ / 2), ∀ t ∈ Ico (0 : ℝ) 1,
      roundedPoint K e n y t ∈ convexHull ℝ (s : Set E) ∩ ball x₀ ρ := by
    refine fun y hy t ht => ⟨roundedPoint_mem he hn hs hy.1 ht, ?_⟩
    have h := norm_roundedPoint_sub_le he (t := t) hn (K.convexHull_subset_space hs hy.1)
    have hy' := hy.2
    rw [mem_ball, dist_eq_norm] at hy' ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub (roundedPoint K e n y t) y x₀]
  have hnear : ∀ {y}, y ∈ convexHull ℝ (s : Set E) ∩ ball x₀ (ρ / 2) →
      y ∈ convexHull ℝ (s : Set E) ∩ ball x₀ ρ := fun hy =>
    ⟨hy.1, ball_subset_ball (by linarith) hy.2⟩
  have hxK := K.convexHull_subset_space hs hx.1
  constructor
  · rw [secantMap]
    calc ‖(∫ t in (0 : ℝ)..1, u (roundedPoint K e n x t)) - u x‖
        = ‖∫ t in (0 : ℝ)..1, (u (roundedPoint K e n x t) - u x)‖ := by
          rw [intervalIntegral.integral_sub (intervalIntegrable_comp_roundedPoint he u hxK)
            intervalIntegrable_const, intervalIntegral.integral_const]
          simp
      _ ≤ ε * |1 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
          filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 1))] with t ht1 ht
          rw [uIoc_of_le zero_le_one] at ht
          have ha := hround x hx t ⟨ht.1.le, ht.2.lt_of_ne ht1⟩
          have hd := norm_roundedPoint_sub_le he (t := t) hn hxK
          calc ‖u (roundedPoint K e n x t) - u x‖
              ≤ ‖u (roundedPoint K e n x t) - u x - A (roundedPoint K e n x t - x)‖ +
                  ‖A (roundedPoint K e n x t - x)‖ := norm_le_norm_sub_add _ _
            _ ≤ η * ‖roundedPoint K e n x t - x‖ + ‖A‖ * ‖roundedPoint K e n x t - x‖ :=
                add_le_add (hlin _ ha _ (hnear hx)) (A.le_opNorm _)
            _ ≤ ε := le_trans (by
                  rw [add_comm, ← add_mul]
                  exact mul_le_mul_of_nonneg_left hd (by positivity)) hn2
      _ = ε := by simp
  intro y hy
  have hyK := K.convexHull_subset_space hs hy.1
  let a : ℝ → E := fun t => roundedPoint K e n x t
  let b : ℝ → E := fun t => roundedPoint K e n y t
  have ha : IntervalIntegrable a volume 0 1 := intervalIntegrable_comp_roundedPoint he id hxK
  have hb : IntervalIntegrable b volume 0 1 := intervalIntegrable_comp_roundedPoint he id hyK
  have hua := intervalIntegrable_comp_roundedPoint (n := n) he u hxK
  have hub := intervalIntegrable_comp_roundedPoint (n := n) he u hyK
  have hAab : IntervalIntegrable (fun t => A (a t - b t)) volume 0 1 :=
    ⟨A.integrable_comp (ha.sub hb).1, A.integrable_comp (ha.sub hb).2⟩
  have hmean : ∫ t in (0 : ℝ)..1, A (a t - b t) = A (x - y) := by
    rw [A.intervalIntegral_comp_comm (ha.sub hb), intervalIntegral.integral_sub ha hb,
      integral_roundedPoint he hn hxK, integral_roundedPoint he hn hyK]
  have hkey : (secantMap K e n u x - u x) - (secantMap K e n u y - u y) =
      (∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))) -
        (u x - u y - A (x - y)) := by
    rw [intervalIntegral.integral_sub (hua.sub hub) hAab, intervalIntegral.integral_sub hua hub,
      hmean, secantMap, secantMap]
    abel
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))‖ ≤ η * (C * ‖x - y‖) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (g := fun t => η * ‖a t - b t‖) ?_ ((ha.sub hb).norm.const_mul _)).trans ?_
    · filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 1))] with t ht1 ht
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2.lt_of_ne ht1⟩
      exact hlin _ (hround x hx t ht') _ (hround y hy t ht')
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCbd s hs x hx.1 y hy.1 n hn) hη0.le
  calc ‖∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))‖ + ‖u x - u y - A (x - y)‖
      ≤ η * (C * ‖x - y‖) + η * ‖x - y‖ := add_le_add h1 (hlin _ (hnear hx) _ (hnear hy))
    _ = ε * ‖x - y‖ := by rw [← hη]; ring

/-- The secant map reproduces a map that is affine on a face. -/
theorem secantMap_eq_of_eqOn_affine (he : IsVertexNumbering K e) {s : Finset E} (hs : s ∈ K.faces)
    {u : E → F} {g : E →ᴬ[ℝ] F} (hu : EqOn u g (convexHull ℝ (s : Set E))) {n : ℕ} (hn : 0 < n)
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : secantMap K e n u x = u x := by
  have hxK := K.convexHull_subset_space hs hx
  have hid : IntervalIntegrable (fun t => roundedPoint K e n x t) volume 0 1 :=
    intervalIntegrable_comp_roundedPoint he id hxK
  have hgeq : ∀ y, g y = g.contLinear y + g 0 := fun y => congrFun g.decomp y
  have hcongr : ∫ t in (0 : ℝ)..1, u (roundedPoint K e n x t) =
      ∫ t in (0 : ℝ)..1, (g.contLinear (roundedPoint K e n x t) + g 0) := by
    refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
    rw [uIoo_of_le zero_le_one] at ht
    rw [hu (roundedPoint_mem he hn hs hx (Ioo_subset_Ico_self ht)), hgeq]
  rw [secantMap, hcongr, intervalIntegral.integral_add
    ⟨g.contLinear.integrable_comp hid.1, g.contLinear.integrable_comp hid.2⟩
    intervalIntegrable_const, g.contLinear.intervalIntegral_comp_comm hid,
    integral_roundedPoint he hn hxK, intervalIntegral.integral_const, hu hx, hgeq x]
  simp

omit [FiniteDimensional ℝ E] in
/-- The faces of a finite complex that lie in a set form a finite complex. -/
theorem exists_subcomplex_subset (hK : K.faces.Finite) (U : Set E) :
    ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧ K₁.space ⊆ K.space ∩ U ∧
      ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ U → s ∈ K₁.faces := by
  let K₁ : SimplicialComplex ℝ E :=
    { faces := {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ U}
      isRelLowerSet_faces := fun s hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun t hts ht =>
        ⟨(K.isRelLowerSet_faces hs.1).2 hts ht,
          (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨K₁, hK.subset fun s hs => hs.1, fun x hx => ?_, fun s hs hsU => ⟨hs, hsU⟩⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact ⟨K.convexHull_subset_space hs.1 hxs, hs.2 hxs⟩

omit [CompleteSpace F] in
/-- A map which is piecewise affine on an open part of the space of a finite complex is, after a
subdivision, affine on each face that meets a given compact set of that part. -/
theorem exists_subdivision_affine_near [FiniteDimensional ℝ F] (hK : K.faces.Finite) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : IsPiecewiseAffineOn f (K.space ∩ U)) {Z : Set E}
    (hZ : IsCompact Z) (hZU : Z ⊆ U) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ s ∈ K'.faces, (convexHull ℝ (s : Set E) ∩ Z).Nonempty →
        ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)) ∧
          convexHull ℝ (s : Set E) ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hZ.exists_cthickening_subset_open hU hZU
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK
  obtain ⟨L', hL'⟩ := exists_dist_le_of_isSignFace (isBounded_space hK) (half_pos hδ)
  have hsub₀ : IsSubdivision (signComplex (L₀ ∪ L') K.space) K :=
    isSubdivision_signComplex (fun t ht => (hL₀ t ht).mono Finset.subset_union_left)
      (isBounded_space hK)
  have hK₀ : (signComplex (L₀ ∪ L') K.space).faces.Finite := finite_faces_signComplex _ _
  have hsmall : ∀ s ∈ (signComplex (L₀ ∪ L') K.space).faces,
      ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E), dist x y ≤ δ := by
    intro s hs x hx y hy
    exact (dist_le_of_mem_signComplex (fun y hy z hz => hL' y hy z
      (hz.anti Finset.subset_union_right)) hs hx hy).trans_eq (by ring)
  set K₀ := signComplex (L₀ ∪ L') K.space
  obtain ⟨K₁, hK₁, hsp', hmem⟩ := exists_subcomplex_subset hK₀ U
  have hsp : K₁.space ⊆ K.space ∩ U := hsub₀.space_eq ▸ hsp'
  obtain ⟨L₁, hL₁, haff⟩ := exists_eqOn_of_isSignFace hK₁ (hf.mono hsp)
  obtain ⟨L₂, hL₂⟩ := exists_isSignClosed_convexHull hK₀
  have hsub : IsSubdivision (signComplex (L₁ ∪ L₂) K₀.space) K₀ :=
    isSubdivision_signComplex (fun t ht => (hL₂ t ht).mono Finset.subset_union_right)
      (isBounded_space hK₀)
  refine ⟨_, finite_faces_signComplex (L₁ ∪ L₂) K₀.space,
    ⟨hsub.space_eq.trans hsub₀.space_eq, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    obtain ⟨v, hv, htv⟩ := hsub₀.exists_face t ht
    exact ⟨v, hv, hst.trans (convexHull_min htv (convex_convexHull ℝ _))⟩
  rintro s hs ⟨z, hz, hzZ⟩
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  obtain ⟨t₀, ht₀, htt₀⟩ := SimplicialComplex.mem_space_iff.1 (hs.2.1 t ht).1
  have hin : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t₀ : Set E) := fun w hw =>
    (hL₂ t₀ ht₀).mono Finset.subset_union_right t htt₀ w (htop w hw)
  have ht₀U : convexHull ℝ (t₀ : Set E) ⊆ U := fun w hw =>
    hδU (mem_cthickening_of_dist_le w z δ Z hzZ (hsmall t₀ ht₀ w hw z (hin hz)))
  obtain ⟨g, hg⟩ := haff t (K₁.convexHull_subset_space (hmem t₀ ht₀ ht₀U) htt₀)
  exact ⟨g, fun w hw => hg w ((htop w hw).anti Finset.subset_union_left), hin.trans ht₀U⟩

namespace IsC1Complex

variable {M : Type*} [TopologicalSpace M] {𝔄 : Set (OpenPartialHomeomorph M F)} {h : E → M}

/-- Over a compact part of the domain of a chart, for fine lattices the secant map of the map read
in the chart differs from it by a map with small values, whose increments on a face are small
against those of the map. -/
theorem eventually_secantMap_sub_le_chart (hh : IsC1Complex 𝔄 K h) (he : IsVertexNumbering K e)
    {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄) {Z : Set E} (hZ : IsCompact Z)
    (hZsub : MapsTo h Z φ.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E) ∩ Z,
      ‖secantMap K e n (fun y => φ (h y)) x - φ (h x)‖ ≤ ε ∧
      ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x,
        ‖(secantMap K e n (fun y => φ (h y)) y - φ (h y)) -
            (secantMap K e n (fun y => φ (h y)) x - φ (h x))‖ ≤
          ε * ‖φ (h y) - φ (h x)‖ := by
  rw [eventually_all_finite hh.finite]
  intro s hs
  have hloc : ∀ x₀ : (convexHull ℝ (s : Set E) ∩ Z : Set E), ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ ball (x₀ : E) r,
        ‖secantMap K e n (fun y => φ (h y)) x - φ (h x)‖ ≤ ε ∧
        ∀ y ∈ convexHull ℝ (s : Set E) ∩ ball (x₀ : E) r,
          ‖(secantMap K e n (fun y => φ (h y)) y - φ (h y)) -
              (secantMap K e n (fun y => φ (h y)) x - φ (h x))‖ ≤
            ε * ‖φ (h y) - φ (h x)‖ := by
    rintro ⟨x₀, hx₀, hx₀Z⟩
    obtain ⟨c, hc, r₁, hr₁, hanti⟩ := hh.exists_antilipschitz hφ hs hx₀ (hZsub hx₀Z)
    obtain ⟨A, hA, -⟩ := hh.strict φ hφ s hs x₀ hx₀ (hZsub hx₀Z)
    obtain ⟨r₂, hr₂, hev⟩ :=
      hA.eventually_secantMap_sub_le he hh.finite hs (lt_min hε (mul_pos hε hc))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hev.mono fun n hn x hx => ?_⟩
    have h₁ : ∀ {z}, z ∈ convexHull ℝ (s : Set E) ∩ ball x₀ (min r₁ r₂) →
        z ∈ convexHull ℝ (s : Set E) ∩ ball x₀ r₁ := fun hz =>
      ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
    have h₂ : ∀ {z}, z ∈ convexHull ℝ (s : Set E) ∩ ball x₀ (min r₁ r₂) →
        z ∈ convexHull ℝ (s : Set E) ∩ ball x₀ r₂ := fun hz =>
      ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
    have hn' := hn x (h₂ hx)
    refine ⟨hn'.1.trans (min_le_left _ _), fun y hy => ?_⟩
    rw [norm_sub_rev]
    refine (hn'.2 y (h₂ hy)).trans ?_
    calc min ε (ε * c) * ‖x - y‖ ≤ ε * c * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ ε * ‖φ (h y) - φ (h x)‖ := by
          rw [mul_assoc, norm_sub_rev (φ (h y))]
          exact mul_le_mul_of_nonneg_left (hanti x (h₁ hx) y (h₁ hy)) hε.le
  choose r hr hev using hloc
  obtain ⟨T, hT⟩ := (hZ.inter_left (s.finite_toSet.isClosed_convexHull ℝ)).elim_finite_subcover
    (fun x₀ : (convexHull ℝ (s : Set E) ∩ Z : Set E) => ball (x₀ : E) (r x₀))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  filter_upwards [(eventually_all_finset T).2 fun x₀ _ => hev x₀] with n hn x hx
  obtain ⟨x₀, hx₀, hxb⟩ := mem_iUnion₂.1 (hT hx)
  refine ⟨(hn x₀ hx₀ x ⟨hx.1, hxb⟩).1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxb)] with y hy hyb
  exact (hn x₀ hx₀ x ⟨hx.1, hxb⟩).2 y ⟨hy, hyb⟩

end IsC1Complex

end Canon
