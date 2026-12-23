/-
The product of the two crossing signs of an edge is invariant under homotopy of claspers.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.PlanarSign
import Canon.Lemmas.Clasper.CrossesOnce
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Separation.Lemmas

/-!
# The crossing signs of a surface

Let `γ` be a closed subset of `ℝ × ℂ` which lies over countably many points of the plane, such as a
union of vertical lines, and let `S` be a surface with a planar model: a parametrisation `Φ` by a
region `R` of the plane with connected interior, undone by a smooth map.  Where `S` is crossed by
`γ`, the sign of the crossing is the sign of `planarJacobian Φ`.

## Main results

* `ComplementaryLemmas.Clasper.IsPlanarModel S R Φ Ψ`: the map `Φ` of the region `R`, undone by `Ψ`, is a
  planar model of the surface `S`.
* `ComplementaryLemmas.Clasper.CrossesOnceAt.mem_interior_and_planarJacobian_ne_zero`: a map of a surface
  crosses `γ` in an interior point, and the Jacobian determinant of its projection to the plane is
  not zero there.
* `ComplementaryLemmas.Clasper.IsPlanarModel.mul_pos_iff`: **the product of two crossing signs is
  invariant** under a family of maps of the surface that ends in a diffeomorphism and during which
  two pieces of the surface cross `γ` once.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Manifold ContDiff Topology

/-- The map `Φ` of the region `R` of the plane is a planar model of the surface `S` in `ℝ × ℂ`: it
is a smooth bijection of `R` onto `S`, undone by the map `Ψ`, which is smooth on `S`, and the
interior of `R` is connected. -/
structure IsPlanarModel (S : Set (ℝ × ℂ)) (R : Set ℂ) (Φ : ℂ → ℝ × ℂ) (Ψ : ℝ × ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Φ R
  contDiffOn_inv : ContDiffOn ℝ ∞ Ψ S
  mem : ∀ z ∈ R, Φ z ∈ S ∧ Ψ (Φ z) = z
  mem_inv : ∀ y ∈ S, Ψ y ∈ R ∧ Φ (Ψ y) = y
  isPreconnected : IsPreconnected (interior R)

/-- If a map `f` of the surface `D` crosses once, at the point `x`, a set `γ` that lies over
countably many points of the plane, and `Φ` parametrises `D`, undone by the smooth map `Ψ`, then
`Ψ x` is an interior point of the region `Ψ '' D` of the plane, and the Jacobian determinant of the
projection of `f ∘ Φ` to the plane is not zero at `Ψ x`. -/
theorem CrossesOnceAt.mem_interior_and_planarJacobian_ne_zero {γ D : Set (ℝ × ℂ)}
    (hγ : (Prod.snd '' γ).Countable) {f : ℝ × ℂ → ℝ × ℂ} {x : ℝ × ℂ}
    (h : CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) f D γ x) (hx : x ∈ D) {Φ : ℂ → ℝ × ℂ} {Ψ : ℝ × ℂ → ℂ}
    (hΨ : ContDiffOn ℝ ∞ Ψ D) (hΨΦ : ∀ y ∈ D, Φ (Ψ y) = y)
    (hf : ContDiffOn ℝ ∞ (fun z => f (Φ z)) (Ψ '' D)) :
    Ψ x ∈ interior (Ψ '' D) ∧ planarJacobian (fun z => f (Φ z)) (Ψ x) ≠ 0 := by
  obtain ⟨κ, φ, hκ, hκb, hκγ, hφ, hφ0, hφf⟩ := h.exists_coordinates hx
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have h0' : (0 : ℝ × ℂ) ∈ Metric.ball (0 : ℝ × ℂ) 1 := Metric.mem_ball_self one_pos
  -- the coordinates at the crossing
  have hκd : HasFDerivAt κ (fderiv ℝ κ 0) 0 :=
    (((contMDiffOn_iff_contDiffOn.1 hκ).contDiffAt (Metric.ball_mem_nhds 0 one_pos)).differentiableAt
      (by simp)).hasFDerivAt
  have hκs : Function.Surjective (fderiv ℝ κ 0) := by
    have := (hκb 0 h0').2
    rwa [mfderiv_eq_fderiv] at this
  -- the vertical axis lies over one point of the plane
  have haxis : (fderiv ℝ κ 0 ((1 : ℝ), (0 : ℂ))).2 = 0 := by
    have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, ((t : ℝ), (0 : ℂ)) ∈ Metric.ball (0 : ℝ × ℂ) 1 := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simpa using abs_lt.2 ht
    have hcont : ContinuousOn (fun t : ℝ => (κ (t, 0)).2) (Ioo (-1 : ℝ) 1) :=
      continuous_snd.comp_continuousOn (hκ.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hmem)
    have hsub : ((fun t : ℝ => (κ (t, 0)).2) '' Ioo (-1 : ℝ) 1).Subsingleton := by
      refine hγ.isTotallyDisconnected _ ?_ (isPreconnected_Ioo.image _ hcont)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨κ (t, 0), (hκγ _ (hmem t ht)).2 rfl, rfl⟩
    have hd : HasDerivAt (fun t : ℝ => (κ (t • ((1 : ℝ), (0 : ℂ)))).2)
        (fderiv ℝ κ 0 ((1 : ℝ), (0 : ℂ))).2 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • ((1 : ℝ), (0 : ℂ))) ((1 : ℝ), (0 : ℂ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℂ))
      have h2 : HasFDerivAt κ (fderiv ℝ κ 0) ((0 : ℝ) • ((1 : ℝ), (0 : ℂ))) := by rwa [zero_smul]
      exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h2.comp_hasDerivAt (0 : ℝ) h1)
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (κ (0, 0)).2).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    have e : t • ((1 : ℝ), (0 : ℂ)) = (t, 0) := by simp
    rw [e]
    exact hsub (mem_image_of_mem _ ht) ⟨0, by norm_num, rfl⟩
  -- the parametrisation of the surface by the disc of height zero
  have hA : ContDiffAt ℝ ∞ (fun ζ => Ψ (φ ζ)) 0 :=
    (hΨ.comp (contMDiffOn_iff_contDiffOn.1 hφ) fun ζ hζ => (hφf ζ hζ).1).contDiffAt
      (Metric.ball_mem_nhds 0 one_pos)
  have hAs : HasStrictFDerivAt (fun ζ => Ψ (φ ζ)) (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0) 0 :=
    hA.hasStrictFDerivAt (by simp)
  have hmap : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, Ψ (φ ζ) ∈ Ψ '' D := fun ζ hζ =>
    mem_image_of_mem _ (hφf ζ hζ).1
  have hxD : Ψ x ∈ Ψ '' D := mem_image_of_mem _ hx
  -- the differential of the projection, within the region
  have hcomp : ∀ L : ℂ →L[ℝ] ℂ, HasFDerivWithinAt (fun z => (f (Φ z)).2) L (Ψ '' D) (Ψ x) →
      Function.Surjective (L.comp (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0)) := by
    intro L hL w
    have h1 : HasFDerivAt (fun ζ => (f (Φ (Ψ (φ ζ)))).2)
        (L.comp (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0)) 0 := by
      have h2 : HasFDerivWithinAt (fun z => (f (Φ z)).2) L (Ψ '' D) (Ψ (φ 0)) := by rwa [hφ0]
      exact (h2.comp 0 hAs.hasFDerivAt.hasFDerivWithinAt hmap).hasFDerivAt
        (Metric.ball_mem_nhds 0 one_pos)
    have h3 : HasFDerivAt (fun ζ : ℂ => (κ (0, ζ)).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ κ 0).comp
          (ContinuousLinearMap.inr ℝ ℝ ℂ))) 0 := by
      have h4 : HasFDerivAt (fun ζ : ℂ => ((0 : ℝ), ζ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
        (hasFDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
      exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (0 : ℂ) (hκd.comp (0 : ℂ) h4)
    have h5 : L.comp (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0) = (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        ((fderiv ℝ κ 0).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) := by
      refine h1.unique (h3.congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ
      obtain ⟨hζD, hζf⟩ := hφf ζ hζ
      rw [hΨΦ _ hζD, hζf]
    obtain ⟨v, hv⟩ := hκs ((0 : ℝ), w)
    refine ⟨v.2, ?_⟩
    rw [h5]
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) := by
      refine Prod.ext ?_ ?_ <;> simp
    have h6 : (fderiv ℝ κ 0 v).2 = w := by rw [hv]
    rw [hv', map_add, map_smul] at h6
    simpa [haxis] using h6
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivWithinAt (fun z => (f (Φ z)).2) L (Ψ '' D) (Ψ x) :=
    ⟨_, ((contDiff_snd.comp_contDiffOn hf _ hxD).differentiableWithinAt (by simp)).hasFDerivWithinAt⟩
  have hs := hcomp L hL
  have hint : Ψ x ∈ interior (Ψ '' D) := by
    have hAsurj : Function.Surjective (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0) := by
      have hi : Function.Injective (L.comp (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0) : ℂ →ₗ[ℝ] ℂ) :=
        LinearMap.injective_iff_surjective.2 hs
      have hi' : Function.Injective (fderiv ℝ (fun ζ => Ψ (φ ζ)) 0 : ℂ →ₗ[ℝ] ℂ) :=
        Function.Injective.of_comp (f := L) hi
      exact LinearMap.injective_iff_surjective.1 hi'
    have hn := hAs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hAsurj)
    rw [mem_interior_iff_mem_nhds, ← hφ0, ← hn]
    exact Filter.mem_map.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) hmap)
  refine ⟨hint, ?_⟩
  rw [planarJacobian_eq (hL.hasFDerivAt (mem_interior_iff_mem_nhds.1 hint))]
  exact det_ne_zero_of_surjective (Function.Surjective.of_comp hs)

/-- The product of two nonzero numbers is positive exactly if they have the same sign. -/
theorem mul_pos_iff_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · constructor
    · intro h
      have hb' : b < 0 := neg_of_mul_pos_right h ha.le
      exact ⟨fun h => absurd h ha.not_gt, fun h => absurd h hb'.not_gt⟩
    · exact fun h => mul_pos_of_neg_of_neg ha
        ((lt_or_gt_of_ne hb).resolve_right fun hb' => ha.not_gt (h.2 hb'))
  · rw [mul_pos_iff_of_pos_left ha]
    exact ⟨fun h => ⟨fun _ => h, fun _ => ha⟩, fun h => h.1 ha⟩

/-- If each of two statements compares another statement with one of two equivalent ones, then they
agree exactly if these other statements do. -/
theorem iff_iff_of_iff {a b a' b' d e : Prop} (ha : a ↔ (a' ↔ d)) (hb : b ↔ (b' ↔ e))
    (h : d ↔ e) : (a ↔ b) ↔ (a' ↔ b') := by
  tauto

namespace IsPlanarModel

variable {S S' : Set (ℝ × ℂ)} {R R' : Set ℂ} {Φ Φ' : ℂ → ℝ × ℂ} {Ψ Ψ' : ℝ × ℂ → ℂ}

/-- A piece of the surface corresponds to a part of the region. -/
theorem image_inv_subset (P : IsPlanarModel S R Φ Ψ) {D : Set (ℝ × ℂ)} (hD : D ⊆ S) :
    Ψ '' D ⊆ R := by
  rintro _ ⟨y, hy, rfl⟩
  exact (P.mem_inv y (hD hy)).1

/-- **A diffeomorphism of surfaces in planar models.**  A smooth map `f` of the surface `S` onto
the surface `S'` that is undone by a smooth map is, in planar models of the two surfaces, a map of
regions of the plane; its Jacobian determinant vanishes at no interior point and has the same sign
at any two of them, and an interior point is mapped to an interior point. -/
theorem transition (P : IsPlanarModel S R Φ Ψ) (P' : IsPlanarModel S' R' Φ' Ψ')
    {f g : ℝ × ℂ → ℝ × ℂ} (hf : ContDiffOn ℝ ∞ f S) (hfS : ∀ x ∈ S, f x ∈ S')
    (hg : ContDiffOn ℝ ∞ g S') (hgf : ∀ x ∈ S, g (f x) = x) :
    (∀ z ∈ interior R, Ψ' (f (Φ z)) ∈ interior R' ∧
      (fderiv ℝ (fun w => Ψ' (f (Φ w))) z).det ≠ 0) ∧
      ∀ z ∈ interior R, ∀ w ∈ interior R,
        (0 < (fderiv ℝ (fun w => Ψ' (f (Φ w))) z).det ↔
          0 < (fderiv ℝ (fun w => Ψ' (f (Φ w))) w).det) := by
  have hh : ContDiffOn ℝ ∞ (fun w => Ψ' (f (Φ w))) R :=
    P'.contDiffOn_inv.comp (hf.comp P.contDiffOn fun z hz => (P.mem z hz).1)
      fun z hz => hfS _ (P.mem z hz).1
  have hmap : ∀ z ∈ R, Ψ' (f (Φ z)) ∈ R' := fun z hz =>
    (P'.mem_inv _ (hfS _ (P.mem z hz).1)).1
  -- the inverse map of regions, where it is defined
  have hk : ContDiffOn ℝ ∞ (fun w => Ψ (g (Φ' w))) ((fun w => Ψ' (f (Φ w))) '' R) := by
    refine P.contDiffOn_inv.comp (hg.comp (P'.contDiffOn.mono ?_) ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hmap z hz
    · rintro _ ⟨z, hz, rfl⟩
      exact (P'.mem _ (hmap z hz)).1
    · rintro _ ⟨z, hz, rfl⟩
      show g (Φ' (Ψ' (f (Φ z)))) ∈ S
      rw [(P'.mem_inv _ (hfS _ (P.mem z hz).1)).2, hgf _ (P.mem z hz).1]
      exact (P.mem z hz).1
  have hkh : ∀ z ∈ R, Ψ (g (Φ' (Ψ' (f (Φ z))))) = z := fun z hz => by
    rw [(P'.mem_inv _ (hfS _ (P.mem z hz).1)).2, hgf _ (P.mem z hz).1, (P.mem z hz).2]
  have hmain : ∀ z ∈ interior R, Ψ' (f (Φ z)) ∈ interior R' ∧
      (fderiv ℝ (fun w => Ψ' (f (Φ w))) z).det ≠ 0 := by
    intro z hz
    have hzR := interior_subset hz
    have hzn : R ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
    have hs : HasStrictFDerivAt (fun w => Ψ' (f (Φ w))) (fderiv ℝ (fun w => Ψ' (f (Φ w))) z) z :=
      (hh.contDiffAt hzn).hasStrictFDerivAt (by simp)
    obtain ⟨K, hK⟩ : ∃ K : ℂ →L[ℝ] ℂ, HasFDerivWithinAt (fun w => Ψ (g (Φ' w))) K
        ((fun w => Ψ' (f (Φ w))) '' R) ((fun w => Ψ' (f (Φ w))) z) :=
      ⟨_, ((hk _ (mem_image_of_mem _ hzR)).differentiableWithinAt (by simp)).hasFDerivWithinAt⟩
    have hid : HasFDerivWithinAt ((fun w => Ψ (g (Φ' w))) ∘ fun w => Ψ' (f (Φ w)))
        (K.comp (fderiv ℝ (fun w => Ψ' (f (Φ w))) z)) R z :=
      hK.comp z hs.hasFDerivAt.hasFDerivWithinAt (mapsTo_image _ R)
    have hid' : HasFDerivAt ((fun w => Ψ (g (Φ' w))) ∘ fun w => Ψ' (f (Φ w)))
        (ContinuousLinearMap.id ℝ ℂ) z := by
      refine (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq ?_
      filter_upwards [hzn] with w hw
      exact hkh w hw
    have he : K.comp (fderiv ℝ (fun w => Ψ' (f (Φ w))) z) = ContinuousLinearMap.id ℝ ℂ :=
      (hid.hasFDerivAt hzn).unique hid'
    have hi : Function.Injective (fderiv ℝ (fun w => Ψ' (f (Φ w))) z : ℂ →ₗ[ℝ] ℂ) := by
      intro v w hvw
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) he
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have h3 : fderiv ℝ (fun w => Ψ' (f (Φ w))) z v = fderiv ℝ (fun w => Ψ' (f (Φ w))) z w := hvw
      rw [← h1, ← h2, h3]
    have hsurj := LinearMap.injective_iff_surjective.1 hi
    refine ⟨?_, det_ne_zero_of_surjective hsurj⟩
    have hn := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
    rw [mem_interior_iff_mem_nhds, ← hn]
    exact Filter.mem_map.2 (Filter.mem_of_superset hzn hmap)
  exact ⟨hmain, fun z hz w hw => det_fderiv_pos_iff isOpen_interior P.isPreconnected
    (hh.mono interior_subset) (fun z hz => (hmain z hz).2) hz hw⟩

/-- The sign of a crossing before and after a family of maps `f t` of a surface that starts at the
identity and ends in a diffeomorphism onto the surface `S'`: in planar models, the two Jacobian
determinants of the projections to the plane have the same sign, up to the sign of the Jacobian
determinant of the diffeomorphism. -/
theorem crossing (P : IsPlanarModel S R Φ Ψ) (P' : IsPlanarModel S' R' Φ' Ψ') {γ : Set (ℝ × ℂ)}
    (hγ : IsClosed γ) (hγc : (Prod.snd '' γ).Countable) {f : ℝ → ℝ × ℂ → ℝ × ℂ}
    {g : ℝ × ℂ → ℝ × ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (h0 : ∀ x ∈ S, f 0 x = x) (h1 : ∀ x ∈ S, f 1 x ∈ S') (hg : ContDiffOn ℝ ∞ g S')
    (hgf : ∀ x ∈ S, g (f 1 x) = x) {D : Set (ℝ × ℂ)} (hD : IsCompact D) (hDS : D ⊆ S)
    (hcr : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ D, CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (f t) D γ x)
    {x y : ℝ × ℂ} (hx : x ∈ D ∩ γ) (hy : y ∈ D) (hyγ : f 1 y ∈ γ) :
    planarJacobian Φ (Ψ x) ≠ 0 ∧ planarJacobian Φ' (Ψ' (f 1 y)) ≠ 0 ∧ Ψ y ∈ interior R ∧
      (0 < planarJacobian Φ (Ψ x) ↔ 0 < planarJacobian Φ' (Ψ' (f 1 y)) *
        (fderiv ℝ (fun w => Ψ' (f 1 (Φ w))) (Ψ y)).det) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hKR : Ψ '' D ⊆ R := P.image_inv_subset hDS
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => f p.1 (Φ p.2)) (Icc (0 : ℝ) 1 ×ˢ (Ψ '' D)) := by
    refine hf.comp (contDiff_fst.contDiffOn.prodMk
      (P.contDiffOn.comp contDiff_snd.contDiffOn fun p hp => hKR hp.2)) fun p hp => ⟨hp.1, ?_⟩
    exact (P.mem _ (hKR hp.2)).1
  have hFt : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun z => f t (Φ z)) (Ψ '' D) := fun t ht =>
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩
  have hcr' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ interior (Ψ '' D),
      (∀ w ∈ Ψ '' D, f t (Φ w) ∈ γ ↔ w = z) ∧ planarJacobian (fun z => f t (Φ z)) z ≠ 0 := by
    intro t ht
    obtain ⟨x, hx, hc⟩ := hcr t ht
    obtain ⟨hi, hj⟩ := hc.mem_interior_and_planarJacobian_ne_zero hγc hx
      (P.contDiffOn_inv.mono hDS) (fun y hy => (P.mem_inv y (hDS hy)).2) (hFt t ht)
    refine ⟨Ψ x, hi, ?_, hj⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [(P.mem_inv y (hDS hy)).2, hc.1 y hy]
    constructor
    · rintro rfl
      rfl
    · intro h
      rw [← (P.mem_inv y (hDS hy)).2, h, (P.mem_inv x (hDS hx)).2]
  have hΦx := (P.mem_inv x (hDS hx.1)).2
  have hΦy := (P.mem_inv y (hDS hy)).2
  have hiff := planarJacobian_pos_iff_of_family (hD.image_of_continuousOn
    (P.contDiffOn_inv.continuousOn.mono hDS)) hF hγ hcr' (mem_image_of_mem Ψ hx.1)
    (by rw [hΦx, h0 x (hDS hx.1)]; exact hx.2) (mem_image_of_mem Ψ hy) (by rwa [hΦy])
  -- the crossing at the beginning
  obtain ⟨z, hz, hzu, hz0⟩ := hcr' 0 h01
  have ez : Ψ x = z := (hzu _ (mem_image_of_mem Ψ hx.1)).1 (by
    rw [hΦx, h0 x (hDS hx.1)]; exact hx.2)
  have e0 : planarJacobian (fun z => f 0 (Φ z)) (Ψ x) = planarJacobian Φ (Ψ x) := by
    refine congrArg ContinuousLinearMap.det (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [mem_interior_iff_mem_nhds.1 (ez ▸ hz)] with w hw
    rw [h0 _ (P.mem w (hKR hw)).1]
  -- the crossing at the end
  obtain ⟨w, hw, hwu, hw0⟩ := hcr' 1 h11
  have ew : Ψ y = w := (hwu _ (mem_image_of_mem Ψ hy)).1 (by rwa [hΦy])
  have hyR : Ψ y ∈ interior R := interior_mono hKR (ew ▸ hw)
  have hf1 : ContDiffOn ℝ ∞ (f 1) S :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨h11, hz⟩
  obtain ⟨hi', hdet⟩ := (P.transition P' hf1 h1 hg hgf).1 _ hyR
  rw [hΦy] at hi'
  have hh : DifferentiableAt ℝ (fun w => Ψ' (f 1 (Φ w))) (Ψ y) := by
    refine ((P'.contDiffOn_inv.comp (hf1.comp P.contDiffOn fun z hz => (P.mem z hz).1)
      fun z hz => h1 _ (P.mem z hz).1).contDiffAt
        (mem_interior_iff_mem_nhds.1 hyR)).differentiableAt (by simp)
  have hΦ' : DifferentiableAt ℝ (fun w => (Φ' w).2) (Ψ' (f 1 (Φ (Ψ y)))) := by
    rw [hΦy]
    exact ((contDiff_snd.comp_contDiffOn P'.contDiffOn).contDiffAt
      (mem_interior_iff_mem_nhds.1 hi')).differentiableAt (by simp)
  have e1 : planarJacobian (fun z => f 1 (Φ z)) (Ψ y) = planarJacobian Φ' (Ψ' (f 1 y)) *
      (fderiv ℝ (fun w => Ψ' (f 1 (Φ w))) (Ψ y)).det := by
    have h2 := hΦ'.hasFDerivAt.comp (Ψ y) hh.hasFDerivAt
    have h3 : HasFDerivAt (fun w => (f 1 (Φ w)).2)
        ((fderiv ℝ (fun w => (Φ' w).2) (Ψ' (f 1 (Φ (Ψ y))))).comp
          (fderiv ℝ (fun w => Ψ' (f 1 (Φ w))) (Ψ y))) (Ψ y) := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hyR] with w hw
      show (f 1 (Φ w)).2 = (Φ' (Ψ' (f 1 (Φ w)))).2
      rw [(P'.mem_inv _ (h1 _ (P.mem w hw).1)).2]
    rw [planarJacobian_eq h3, hΦy]
    exact LinearMap.det_comp _ _
  rw [← ez] at hz0
  rw [← ew] at hw0
  rw [e0] at hz0 hiff
  rw [e1] at hw0 hiff
  exact ⟨hz0, left_ne_zero_of_mul hw0, hyR, hiff⟩

/-- **The product of two crossing signs is invariant.**  Let a surface `S` in `ℝ × ℂ` be moved by a
smooth family of maps `f t`, for `t` in `[0, 1]`, which starts at the identity and ends in a
diffeomorphism onto the surface `S'`, and let two compact pieces `D₀` and `D₁` of `S` cross the
closed set `γ`, which lies over countably many points of the plane, transversely in exactly one
point each at every time.  Then the product of the signs of the two crossings, for an orientation
of the surface given by a planar model, is the same for `S` and for `S'`. -/
theorem mul_pos_iff (P : IsPlanarModel S R Φ Ψ) (P' : IsPlanarModel S' R' Φ' Ψ') {γ : Set (ℝ × ℂ)}
    (hγ : IsClosed γ) (hγc : (Prod.snd '' γ).Countable) {f : ℝ → ℝ × ℂ → ℝ × ℂ}
    {g : ℝ × ℂ → ℝ × ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (h0 : ∀ x ∈ S, f 0 x = x) (h1 : ∀ x ∈ S, f 1 x ∈ S') (hg : ContDiffOn ℝ ∞ g S')
    (hgf : ∀ x ∈ S, g (f 1 x) = x) {D₀ D₁ : Set (ℝ × ℂ)} (hD₀ : IsCompact D₀) (hD₀S : D₀ ⊆ S)
    (hD₁ : IsCompact D₁) (hD₁S : D₁ ⊆ S)
    (hcr₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ D₀, CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (f t) D₀ γ x)
    (hcr₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ D₁, CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (f t) D₁ γ x)
    {x₀ x₁ y₀ y₁ : ℝ × ℂ} (hx₀ : x₀ ∈ D₀ ∩ γ) (hx₁ : x₁ ∈ D₁ ∩ γ) (hy₀ : y₀ ∈ f 1 '' D₀ ∩ γ)
    (hy₁ : y₁ ∈ f 1 '' D₁ ∩ γ) :
    0 < planarJacobian Φ (Ψ x₀) * planarJacobian Φ (Ψ x₁) ↔
      0 < planarJacobian Φ' (Ψ' y₀) * planarJacobian Φ' (Ψ' y₁) := by
  obtain ⟨⟨y₀, hy₀, rfl⟩, hy₀γ⟩ := hy₀
  obtain ⟨⟨y₁, hy₁, rfl⟩, hy₁γ⟩ := hy₁
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hf1 : ContDiffOn ℝ ∞ (f 1) S :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨h11, hz⟩
  obtain ⟨a1, a2, a3, a4⟩ := P.crossing P' hγ hγc hf h0 h1 hg hgf hD₀ hD₀S hcr₀ hx₀ hy₀ hy₀γ
  obtain ⟨b1, b2, b3, b4⟩ := P.crossing P' hγ hγc hf h0 h1 hg hgf hD₁ hD₁S hcr₁ hx₁ hy₁ hy₁γ
  have ht := P.transition P' hf1 h1 hg hgf
  have hs := ht.2 _ a3 _ b3
  have d0 := (ht.1 _ a3).2
  have d1 := (ht.1 _ b3).2
  exact (mul_pos_iff_iff a1 b1).trans ((iff_iff_of_iff (a4.trans (mul_pos_iff_iff a2 d0))
    (b4.trans (mul_pos_iff_iff b2 d1)) hs).trans (mul_pos_iff_iff a2 b2).symm)

end IsPlanarModel

end ComplementaryLemmas.Clasper
