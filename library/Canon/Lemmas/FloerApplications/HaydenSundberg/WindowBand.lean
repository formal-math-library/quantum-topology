/-
A band in a window of a link with any number of components.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Transport
import Canon.Lemmas.TopologicalFour.BallSurfaces.BandCurves
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A band in a window

The strands of a link in the window `|x| ≤ 1`, `|y| ≤ 3 / 2` are the two segments `x = ± c` of the
plane `z = 0`, upwards along `x = c` and downwards along `x = -c`.  The surface of the band is
the cylinder over the link outside the square `|x| ≤ c`, `|y| ≤ 3 / 5` and the level surface of
`TopologicalFour.BallSurfaces.bandFun` over it.  Nothing is asked of the components: both
strands may lie on one of them or on two.

## Main results

* `FarFloer.HaydenSundberg.IsBandWindow.exists_isWindowTop`: a link is the top of the band.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open TopologicalFour.BallSurfaces Set Filter
open Knot (saddlePlaneCoord)

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n m : ℕ} {c : ℝ}

/-- Two antiparallel straight strands of the link `L` over the window. -/
structure IsBandWindow (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : ℝ) : Prop where
  /-- The strands are apart. -/
  c_pos : 0 < c
  /-- The strands are in the square. -/
  c_lt : c < 1
  /-- Nothing but the strands is over the window. -/
  window : ∀ x ∈ L.carrier, |x 0| ≤ 1 → |x 1| ≤ 3 / 2 → x 2 = 0 ∧ |x 0| = c
  /-- The strands cross the window. -/
  mem : ∀ x : (EuclideanSpace ℝ (Fin 3)), |x 1| ≤ 3 / 2 → x 2 = 0 → |x 0| = c → x ∈ L.carrier
  /-- The strands run upwards on the right and downwards on the left. -/
  velocity : ∀ i θ, |L i θ 0| ≤ 1 → |L i θ 1| < 3 / 2 →
    ∃ a : ℝ, 0 < a ∧ deriv (L i) θ = a • point 0 (2 * L i θ 0) 0

/-- The points of the band at all times. -/
def windowCarrier (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : ℝ) : Set ((EuclideanSpace ℝ (Fin 3)) × ℝ) :=
  {p | (p.1 ∈ L.carrier ∧ (1 ≤ |p.1 0| ∨ 3 / 5 ≤ |p.1 1|)) ∨
    (p.1 2 = 0 ∧ bandFun c (saddlePlaneCoord p) = 0 ∧ |p.1 1| ≤ 3 / 5)}

/-- The link `L'` is the top of the band of the window of `L`. -/
structure IsWindowTop (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : ℝ) (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    Prop where
  /-- The points. -/
  mem_carrier : ∀ x, x ∈ L'.carrier ↔ (x, (1 : ℝ)) ∈ windowCarrier L c
  /-- The direction outside. -/
  outside : ∀ k s i θ, L' k s = L i θ → (c < |L' k s 0| ∨ 3 / 5 < |L' k s 1|) →
    ∃ a : ℝ, 0 < a ∧ deriv (L' k) s = a • deriv (L i) θ
  /-- The direction inside. -/
  inside : ∀ k s, |L' k s 0| < 1 → |L' k s 1| < 1 →
    ∃ a : ℝ, 0 < a ∧ deriv (L' k) s = a • levelField c (L' k s 0, L' k s 1, 1)

theorem continuous_levelField_one (c : ℝ) :
    Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => levelField c (x 0, x 1, 1) := by
  have hb : ContDiff ℝ ∞ fun q => bandLevel q 1 := by
    simpa [Function.comp_def] using
      contDiff_bandLevel.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
  have hD : Continuous (deriv fun q => bandLevel q 1) := hb.continuous_deriv (by simp)
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
  show Continuous (WithLp.toLp 2 ∘ fun x : (EuclideanSpace ℝ (Fin 3)) =>
    ![c ^ 2 * deriv (fun q => bandLevel q 1) (x 1), 2 * x 0, 0])
  have e0 : Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => c ^ 2 * deriv (fun q => bandLevel q 1)
      (x 1) :=
    continuous_const.mul (hD.comp h1)
  have e1 : Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => 2 * x 0 := continuous_const.mul h0
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> first | assumption | exact continuous_const

/-- Where a link `K` lies in a link `L` over an open set `U`, it follows one component of `L`
near each parameter, with velocities that differ by factors of one sign. -/
theorem exists_eventually_deriv_eq_smul
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hKL : K.carrier ∩ U ⊆ L.carrier)
    {k : Fin m} {u : ℝ} (hu : K k u ∈ U) :
    ∃ (i : Fin n) (σ : ℝ), ∀ᶠ v in 𝓝 u,
      ∃ s a : ℝ, 0 < a ∧ K k v = L i s ∧ deriv (K k) v = (σ * a) • deriv (L i) s := by
  have hsmooth : ContDiff ℝ ∞ fun x => K k (x + u) :=
    (K.contDiff k).comp (contDiff_id.add contDiff_const)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hsmooth.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show K k (0 + u) ∈ U by rwa [zero_add])))
  have himage : (fun x => K k (x + u)) '' Metric.closedBall 0 r ⊆ L.carrier :=
    image_subset_iff.2 fun x hx => hKL ⟨Knot.Link.apply_mem_carrier K k _, hrU hx⟩
  obtain ⟨i, hi⟩ := L.exists_subset_range_of_subset_carrier
    ((convex_closedBall (0 : ℝ) r).isPreconnected.image _ hsmooth.continuous.continuousOn)
    ((Metric.nonempty_closedBall.2 hr.le).image _) himage
  obtain ⟨θ, hθ⟩ := hi (mem_image_of_mem _ (Metric.mem_closedBall_self hr.le))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hi
  obtain ⟨σ, ψ, hσ, -, -, -, hψ, hvel⟩ := Knot.Link.exists_transport hsmooth
    (fun x => by rw [deriv_comp_add_const]; exact K.deriv_ne_zero k _)
    (L.contDiff i) (L.periodic i) (L.deriv_ne_zero i) (fun _ _ h => (L.injective h).2)
    (a := -r) (b := r) (by linarith) hr.le (by linarith) hθ.symm
    fun x hx => hi (mem_image_of_mem _ hx)
  refine ⟨i, σ⁻¹, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  have hx : v - u ∈ Ioo (-r) r := abs_lt.1 (by rwa [← Real.dist_eq])
  obtain ⟨a, ha, hd⟩ := hvel _ hx
  have hσ0 : σ * a ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) ha.ne'
  refine ⟨θ + σ * ψ (v - u), a⁻¹, inv_pos.2 ha,
    by simpa using hψ _ (Ioo_subset_Icc_self hx), ?_⟩
  rw [hd, deriv_comp_add_const, ← mul_inv, inv_smul_smul₀ hσ0, sub_add_cancel]

namespace IsBandWindow

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Over the open square the surface is the level surface. -/
theorem mem_windowCarrier_iff_of_inside (hL : IsBandWindow L c) {p : (EuclideanSpace ℝ (Fin 3)) × ℝ}
    (h0 : |p.1 0| < 1)
    (h1 : |p.1 1| < 1) :
    p ∈ windowCarrier L c ↔ p.1 2 = 0 ∧ bandFun c (saddlePlaneCoord p) = 0 := by
  constructor
  · rintro (⟨hp, h | h⟩ | ⟨h2, hH, -⟩)
    · linarith
    · obtain ⟨h2, hc'⟩ := hL.window _ hp h0.le (by linarith)
      refine ⟨h2, ?_⟩
      show p.1 0 ^ 2 - c ^ 2 * bandLevel (p.1 1) p.2 = 0
      rw [bandLevel_of_le_sq (by nlinarith [sq_abs (p.1 1)]), ← sq_abs (p.1 0), hc']
      ring
    · exact ⟨h2, hH⟩
  · rintro ⟨h2, hH⟩
    rcases le_or_gt |p.1 1| (3 / 5) with h | h
    · exact Or.inr ⟨h2, hH, h⟩
    · exact Or.inl ⟨hL.mem _ (by linarith) h2
        (abs_eq_of_level_eq_one (P := saddlePlaneCoord p) hL.c_pos hH
          (bandLevel_of_le_sq (show 5 / 16 ≤ (p.1 1) ^ 2 by nlinarith [sq_abs (p.1 1)]) p.2)),
        Or.inr h.le⟩

/-- Away from the middle of the square the surface is the cylinder over the link. -/
theorem mem_windowCarrier_iff_of_outside (hL : IsBandWindow L c)
    {p : (EuclideanSpace ℝ (Fin 3)) × ℝ}
    (h : c < |p.1 0| ∨ 3 / 5 < |p.1 1|) : p ∈ windowCarrier L c ↔ p.1 ∈ L.carrier := by
  constructor
  · rintro (⟨hp, -⟩ | ⟨-, hH, h1⟩)
    · exact hp
    · exact absurd h (not_or.2 ⟨not_lt.2 (abs_le_of_bandFun_eq_zero
        (P := saddlePlaneCoord p) hL.c_pos hH), not_lt.2 h1⟩)
  · intro hp
    rcases lt_or_ge |p.1 1| (3 / 5) with h1 | h1
    · refine Or.inl ⟨hp, Or.inl ?_⟩
      by_contra hcon
      obtain ⟨-, hc'⟩ := hL.window _ hp (not_le.1 hcon).le (by linarith)
      rcases h with h | h <;> linarith
    · exact Or.inl ⟨hp, Or.inr h1⟩

/-- Up to the time `1 / 4` the surface is the cylinder over the link. -/
theorem mem_windowCarrier_iff_of_le (hL : IsBandWindow L c) (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : t ≤ 1 / 4) :
    (x, t) ∈ windowCarrier L c ↔ x ∈ L.carrier := by
  rcases lt_or_ge |x 0| 1 with h0 | h0
  · rcases lt_or_ge |x 1| 1 with h1 | h1
    · rw [hL.mem_windowCarrier_iff_of_inside (p := (x, t)) h0 h1]
      constructor
      · rintro ⟨h2, hH⟩
        exact hL.mem _ (by linarith) h2 (abs_eq_of_level_eq_one
          (P := saddlePlaneCoord (x, t)) hL.c_pos hH (bandLevel_of_le _ ht))
      · intro hx
        obtain ⟨h2, hc'⟩ := hL.window x hx h0.le (by linarith)
        refine ⟨h2, ?_⟩
        show x 0 ^ 2 - c ^ 2 * bandLevel (x 1) t = 0
        rw [bandLevel_of_le _ ht, ← sq_abs (x 0), hc']
        ring
    · exact hL.mem_windowCarrier_iff_of_outside (p := (x, t)) (Or.inr (by linarith))
  · exact hL.mem_windowCarrier_iff_of_outside (p := (x, t)) (Or.inl (hL.c_lt.trans_le h0))

/-- The band is compact between the times `0` and `1`. -/
theorem isCompact_windowCarrier_inter (hL : IsBandWindow L c) :
    IsCompact (windowCarrier L c ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  have hcl : IsClosed (windowCarrier L c) := by
    refine IsClosed.union ?_ ?_
    · exact (L.isCompact_carrier.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
          continuous_fst).abs).union (isClosed_le continuous_const
            ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs))
    · exact (isClosed_eq ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst)
        continuous_const).inter ((isClosed_eq ((contDiff_bandFun c).continuous.comp
          saddlePlaneCoord.continuous) continuous_const).inter
            (isClosed_le ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).abs
              continuous_const))
  obtain ⟨R, hR⟩ := L.isCompact_carrier.isBounded.subset_closedBall 0
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R (c + 1))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (hcl.inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))) ?_
  rintro p ⟨hp, ht⟩
  refine ⟨?_, ht⟩
  rcases hp with ⟨hp, -⟩ | ⟨h2, hH, h1⟩
  · exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hp)
  · refine Metric.closedBall_subset_closedBall (le_max_right _ _) (mem_closedBall_zero_iff.2 ?_)
    have h0 := abs_le_of_bandFun_eq_zero (P := saddlePlaneCoord p) hL.c_pos hH
    have hn : ‖p.1‖ ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have e0 : p.1 0 ^ 2 ≤ c ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hL.c_pos])
    nlinarith [norm_nonneg p.1, sq_abs (p.1 1), abs_nonneg (p.1 1), hL.c_pos]

/-- The points of the band at the time `1` form a compact set of smooth curves. -/
theorem isSmoothCurves_top (hL : IsBandWindow L c) :
    BranchedCover.IsSmoothCurves 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {x | (x, (1 : ℝ)) ∈ windowCarrier L c} where
  isCompact := by
    convert (hL.isCompact_windowCarrier_inter.inter_right
      (isClosed_eq continuous_snd continuous_const : IsClosed
          {p : (EuclideanSpace ℝ (Fin 3)) × ℝ | p.2 = 1})).image
      continuous_fst using 1
    ext x
    exact ⟨fun hx => ⟨(x, 1), ⟨⟨hx, by norm_num⟩, rfl⟩, rfl⟩,
      fun ⟨p, ⟨⟨hp, _⟩, (h : p.2 = 1)⟩, hpx⟩ => by rwa [← hpx, mem_ofPred_eq, ← h]⟩
  exists_arc := by
    intro y hy
    have hc := hL.c_pos
    have hp0 := (EuclideanSpace.proj (0 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
    have hp1 := (EuclideanSpace.proj (1 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
    by_cases hout : c < |y 0| ∨ 3 / 5 < |y 1|
    · -- an arc of the link
      obtain ⟨i, θ, hθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff L).1
        ((hL.mem_windowCarrier_iff_of_outside (p := (y, 1)) hout).1 hy)
      set O : Set (EuclideanSpace ℝ (Fin 3)) := {x | c < |x 0| ∨ 3 / 5 < |x 1|}
      have hO : IsOpen O :=
        (isOpen_lt continuous_const hp0.abs).union (isOpen_lt continuous_const hp1.abs)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage (L.contDiff i).continuous) θ
        (show L i θ ∈ O by rw [hθ]; exact hout)
      set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (by linarith) one_pos
      have hδπ : δ ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_gt_three])
      obtain ⟨W, hW, hWim⟩ := L.exists_isOpen_image_cylinderMap i θ hδπ
        (V' := Ioo (θ - δ) (θ + δ) ×ˢ univ) (isOpen_Ioo.prod isOpen_univ) subset_rfl
      have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, θ + δ * t ∈ Ioo (θ - δ) (θ + δ) := fun t ht =>
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hin : ∀ s ∈ Ioo (θ - δ) (θ + δ), L i s ∈ O := fun s hs => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left (r / 2) 1
        constructor <;> linarith [hs.1, hs.2])
      have him : L i '' Ioo (θ - δ) (θ + δ) = L.carrier ∩ {x | (x, (0 : ℝ)) ∈ W} := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hWim.subset ⟨(s, 0), ⟨hs, mem_univ _⟩, rfl⟩
        · intro hx
          obtain ⟨⟨s, t⟩, ⟨hs, -⟩, hst⟩ := hWim.symm.subset
            (show (x, (0 : ℝ)) ∈ {p : (EuclideanSpace ℝ (Fin 3)) × ℝ | p.1 ∈ L.carrier} ∩ W from hx)
          exact ⟨s, hs, congrArg Prod.fst hst⟩
      have hγ : ContDiff ℝ ∞ fun t => L i (θ + δ * t) :=
        (L.contDiff i).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
      refine ⟨{x | (x, (0 : ℝ)) ∈ W} ∩ O, fun t => L i (θ + δ * t),
        (hW.preimage (Continuous.prodMk_left 0)).inter hO,
        ⟨(him.subset ⟨θ, ⟨by linarith, by linarith⟩, hθ⟩).2, hout⟩,
        contMDiff_iff_contDiff.2 hγ, fun t _ h => ?_, fun s hs t ht h => ?_, ?_⟩
      · have hd : HasDerivAt (fun t => L i (θ + δ * t)) (δ • deriv (L i) (θ + δ * t)) t :=
          ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt.scomp t
            (by simpa using ((hasDerivAt_id t).const_mul δ).const_add θ)
        refine smul_ne_zero hδ.ne' (L.deriv_ne_zero i (θ + δ * t)) ?_
        rw [← hd.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h]
        rfl
      · have := (L.eq_of_apply_eq_of_abs_sub_lt h (by
          have h1 := mul_le_mul_of_nonneg_left hs.1 hδ.le
          have h2 := mul_le_mul_of_nonneg_left hs.2 hδ.le
          have h3 := mul_le_mul_of_nonneg_left ht.1 hδ.le
          have h4 := mul_le_mul_of_nonneg_left ht.2 hδ.le
          have h5 : δ ≤ 1 := min_le_right _ _
          rw [abs_lt]
          constructor <;> linarith [Real.pi_gt_three])).2
        exact mul_left_cancel₀ hδ.ne' (add_left_cancel this)
      · ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨h1, h2⟩ := him.subset ⟨_, hmem t ht, rfl⟩
          exact ⟨(hL.mem_windowCarrier_iff_of_outside (p := (L i (θ + δ * t), 1))
            (hin _ (hmem t ht))).2 h1, h2, hin _ (hmem t ht)⟩
        · rintro ⟨hx, hxW, hxO⟩
          obtain ⟨s, hs, rfl⟩ := him.symm.subset
            ⟨(hL.mem_windowCarrier_iff_of_outside (p := (x, 1)) hxO).1 hx, hxW⟩
          refine ⟨(s - θ) / δ, ⟨?_, ?_⟩, ?_⟩
          · rw [lt_div_iff₀ hδ]; linarith [hs.1]
          · rw [div_lt_iff₀ hδ]; linarith [hs.2]
          · show L i (θ + δ * ((s - θ) / δ)) = L i s
            rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]
    · -- a turn
      rw [not_or, not_lt, not_lt] at hout
      have hy0 : |y 0| < 1 := hout.1.trans_lt hL.c_lt
      obtain ⟨h2, hH⟩ := (hL.mem_windowCarrier_iff_of_inside (p := (y, 1)) hy0
        (by linarith [hout.2])).1 hy
      have hy1 : y 1 ≠ 0 := by
        intro h
        have : y 0 ^ 2 - c ^ 2 * bandLevel (y 1) 1 = 0 := hH
        rw [h, bandLevel_of_ge _ (by norm_num)] at this
        have h3 := bandShape_neg (show (0 : ℝ) ^ 2 - 1 / 16 < 0 by norm_num)
        nlinarith [sq_nonneg (y 0), pow_pos hc 2]
      obtain ⟨e, he, hey⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ e * y 1 < 0 := by
        rcases lt_or_gt_of_ne hy1 with h | h
        · exact ⟨1, one_pow 2, by linarith⟩
        · exact ⟨-1, by norm_num, by linarith⟩
      set U : Set (EuclideanSpace ℝ (Fin 3)) := {x | |x 0| < 1 ∧ |x 1| < 3 / 2 ∧ e * x 1 < 0}
      have hU : IsOpen U := (isOpen_lt hp0.abs continuous_const).inter
        ((isOpen_lt hp1.abs continuous_const).inter
          (isOpen_lt (continuous_const.mul hp1) continuous_const))
      have hH2 : ∀ u, |u| < 2 → turnHeight u < 3 / 2 := fun u hu => by
        rcases le_or_gt |u| 1 with h | h
        · linarith [turnHeight_le_of_abs_le_one h]
        · rw [turnHeight_of_sq_ge (by nlinarith [sq_abs u])]
          linarith
      refine ⟨U, fun t => bandTurn c e (2 * t), hU, ⟨hy0, by linarith [hout.2], hey⟩,
        contMDiff_iff_contDiff.2 ((contDiff_bandTurn c e).comp (contDiff_const.mul contDiff_id)),
        fun t _ h => ?_, fun s _ t _ h => ?_, ?_⟩
      · have hd : HasDerivAt (fun t => bandTurn c e (2 * t))
            ((2 : ℝ) • deriv (bandTurn c e) (2 * t)) t :=
          (((contDiff_bandTurn c e).differentiable (by simp)) _).hasDerivAt.scomp t
            (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
        refine smul_ne_zero (two_ne_zero (α := ℝ)) (deriv_bandTurn_ne_zero hc he (2 * t)) ?_
        rw [← hd.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h]
        rfl
      · have he0 : e ≠ 0 := fun h => by rw [h] at he; norm_num at he
        exact mul_left_cancel₀ two_ne_zero (bandTurn_injective hc.ne' he0 h)
      · ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hu : |2 * t| < 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h0 := (abs_bandTurn_zero_le hc he (2 * t)).trans_lt hL.c_lt
          have h1 : |bandTurn c e (2 * t) 1| < 3 / 2 := by
            rw [abs_bandTurn_one he]; exact hH2 _ hu
          have hneg : e * bandTurn c e (2 * t) 1 < 0 := by
            simp only [bandTurn, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [mul_neg, ← mul_assoc, ← sq, he, one_mul]
            linarith [quarter_le_turnHeight (2 * t)]
          refine ⟨?_, h0, h1, hneg⟩
          rcases lt_or_ge |bandTurn c e (2 * t) 1| 1 with h | h
          · exact (hL.mem_windowCarrier_iff_of_inside (p := (bandTurn c e (2 * t), 1)) h0 h).2
              ⟨rfl, bandFun_bandTurn c he _⟩
          · refine (hL.mem_windowCarrier_iff_of_outside (p := (bandTurn c e (2 * t), 1))
              (Or.inr (by linarith))).2 (hL.mem _ h1.le rfl ?_)
            exact abs_eq_of_level_eq_one (P := (bandTurn c e (2 * t) 0, bandTurn c e (2 * t) 1, 1))
              hc (bandFun_bandTurn c he _) (bandLevel_of_le_sq (by
                show (5 : ℝ) / 16 ≤ bandTurn c e (2 * t) 1 ^ 2
                nlinarith [sq_abs (bandTurn c e (2 * t) 1)]) _)
        · rintro ⟨hx, hx0, hx1, hxe⟩
          have habs : |x 1| = -(e * x 1) := by
            rw [← abs_of_neg hxe, abs_mul]
            rcases sq_eq_one_iff.1 he with h | h <;> simp [h]
          rcases le_or_gt |x 1| (3 / 4) with hs | hs
          · obtain ⟨x2, hxH⟩ :=
              (hL.mem_windowCarrier_iff_of_inside (p := (x, 1)) hx0 (by linarith)).1 hx
            obtain ⟨u, hu, hux⟩ := exists_bandTurn_eq hc he x2 hxH (by linarith) (by linarith)
            exact ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
              by show bandTurn c e (2 * (u / 2)) = x; rw [mul_div_cancel₀ _ two_ne_zero, hux]⟩
          · obtain ⟨x2, hxc⟩ := hL.window x ((hL.mem_windowCarrier_iff_of_outside (p := (x, 1))
              (Or.inr (show 3 / 5 < |x 1| by linarith))).1 hx) hx0.le hx1.le
            have key : ∀ u : ℝ, |u| = 4 / 3 * |x 1| → -(e * (c * turnSide u)) = x 0 →
                ∃ t ∈ Ioo (-1 : ℝ) 1, bandTurn c e (2 * t) = x := by
              intro u hu hu0
              have hlt : |u| < 2 := by linarith
              refine ⟨u / 2, ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩, ?_⟩
              rw [mul_div_cancel₀ _ two_ne_zero]
              have hh : turnHeight u = |x 1| := by
                rw [turnHeight_of_sq_ge (by nlinarith [sq_abs u]), hu]
                ring
              ext j
              fin_cases j <;> simp [bandTurn, x2]
              · exact hu0
              · rw [hh, habs]
                linear_combination x 1 * he
            have hge : (1 : ℝ) ≤ 4 / 3 * |x 1| := by linarith
            have hside : turnSide (4 / 3 * |x 1|) = 1 := turnSide_of_one_le hge
            by_cases hx0e : x 0 = -(e * c)
            · exact key (4 / 3 * |x 1|) (abs_of_nonneg (by linarith))
                (by rw [hside, mul_one, hx0e])
            · refine key (-(4 / 3 * |x 1|)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) ?_
              rw [turnSide_neg, hside]
              rcases sq_eq_one_iff.1 he with h | h <;> rcases (abs_eq hc.le).1 hxc with h' | h'
                <;> simp [h, h'] at hx0e ⊢

/-- **The top of a band in a window.** -/
theorem exists_isWindowTop (hL : IsBandWindow L c) :
    ∃ (m : ℕ) (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
        IsWindowTop L c L' := by
  classical
  obtain ⟨m, K, hK⟩ := BranchedCover.exists_link_of_immersion hL.isSmoothCurves_top
    (ρ := id) contMDiff_id fun x => by rw [mfderiv_id]; exact fun a b h => h
  have hmem : ∀ x, x ∈ K.carrier ↔ (x, (1 : ℝ)) ∈ windowCarrier L c := fun x => by rw [hK]; rfl
  have hp0 := (EuclideanSpace.proj (0 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
  have hp1 := (EuclideanSpace.proj (1 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).continuous
  set B : Set (EuclideanSpace ℝ (Fin 3)) := {x | |x 0| ≤ c ∧ |x 1| ≤ 3 / 5}
  have hB : IsClosed B :=
    (isClosed_le hp0.abs continuous_const).inter (isClosed_le hp1.abs continuous_const)
  have hnotB : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ∉ B ↔ c < |x 0| ∨ 3 / 5 < |x 1| := fun {x} => by
    simp only [B, mem_ofPred_eq, not_and_or, not_le]
  have hsub : K.carrier \ B ⊆ L.carrier := fun x hx =>
    (hL.mem_windowCarrier_iff_of_outside (p := (x, 1)) (hnotB.1 hx.2)).1 ((hmem x).1 hx.1)
  obtain ⟨vB, hvB⟩ := L.exists_velocity_field
  set sq : Set (EuclideanSpace ℝ (Fin 3)) := {x | |x 0| < 1 ∧ |x 1| < 1}
  have hsq : IsOpen sq :=
    (isOpen_lt hp0.abs continuous_const).inter (isOpen_lt hp1.abs continuous_const)
  set F : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun x => if x ∈ sq then
      levelField c (x 0, x 1, 1) else vB x
  have hFsq : ∀ x ∈ sq, F x = levelField c (x 0, x 1, 1) := fun x hx => if_pos hx
  -- outside the core the field is along the link
  have hFout : ∀ i θ, L i θ ∉ B → ∃ b : ℝ, 0 < b ∧ F (L i θ) = b • deriv (L i) θ := by
    intro i θ hθ
    by_cases h : L i θ ∈ sq
    · obtain ⟨a, ha, had⟩ := hL.velocity i θ h.1.le (h.2.trans (by norm_num))
      obtain ⟨-, hc'⟩ := hL.window _ (Knot.Link.apply_mem_carrier L i θ) h.1.le
        (by linarith [h.2])
      have h1 : 3 / 5 < |L i θ 1| := (hnotB.1 hθ).resolve_left (not_lt.2 hc'.le)
      refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
      rw [hFsq _ h, levelField_of_lt_abs h1, had, inv_smul_smul₀ ha.ne']
    · exact ⟨1, one_pos, by simp only [F, if_neg h, hvB, one_smul]⟩
  -- the link runs along the field
  have hpar : ∀ k u, ∃ r : ℝ, deriv (K k) u = r • F (K k u) := by
    intro k u
    have hKu := Knot.Link.apply_mem_carrier K k u
    by_cases h : K k u ∈ sq
    · have hev : ∀ᶠ u' in 𝓝 u, K k u' 2 = 0 ∧ bandFun c (K k u' 0, K k u' 1, 1) = 0 := by
        filter_upwards [(K.contDiff k).continuous.continuousAt.eventually (hsq.mem_nhds h)]
          with u' hu'
        exact (hL.mem_windowCarrier_iff_of_inside (p := (K k u', 1)) hu'.1 hu'.2).1
          ((hmem _).1 (Knot.Link.apply_mem_carrier K k u'))
      have hH : bandFun c (K k u 0, K k u 1, 1) = 0 := hev.self_of_nhds.2
      set v := deriv (K k) u with hv
      have hd : ∀ i : Fin 3, HasDerivAt (fun u' => K k u' i) (v i) u := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
          (((K.contDiff k).differentiable (by simp)) u).hasDerivAt
      have hv2 : v 2 = 0 := (hd 2).unique
        ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ h => h.1))
      set P : ℝ × ℝ × ℝ := (K k u 0, K k u 1, 1)
      have hlin : fderiv ℝ (bandFun c) P (v 0, v 1, 0) = 0 :=
        (HasFDerivAt.comp_hasDerivAt (f := fun u' => ((K k u' 0, K k u' 1, 1) : ℝ × ℝ × ℝ)) u
          (((contDiff_bandFun c).differentiable (by simp)) P).hasFDerivAt
          ((hd 0).prodMk ((hd 1).prodMk (hasDerivAt_const u (1 : ℝ))))).unique
          ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ h => h.2))
      have hsplit : ((v 0, v 1, 0) : ℝ × ℝ × ℝ) =
          v 0 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
        simp
      rw [hsplit, map_add, map_smul, map_smul, fderiv_bandFun_fst, fderiv_bandFun_snd,
        smul_eq_mul, smul_eq_mul] at hlin
      set g := 2 * P.1
      set d := c ^ 2 * deriv (fun q => bandLevel q P.2.2) P.2.1
      have hN : 0 < g ^ 2 + d ^ 2 := sq_add_sq_pos hL.c_pos hH fun hN => by
        have h2 : |(1 : ℝ) - 1 / 2| < 1 / 16 := hN.2
        norm_num at h2
      refine ⟨(v 0 * d + v 1 * g) / (g ^ 2 + d ^ 2), ?_⟩
      have hf : levelField c (K k u 0, K k u 1, 1) = point d g 0 := rfl
      rw [hFsq _ h, hf]
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
        smul_eq_mul] <;> simp
      · field_simp
        linear_combination g * hlin
      · field_simp
        linear_combination (-d) * hlin
      · exact hv2
    · have hB' : K k u ∉ B := fun hb => h ⟨hb.1.trans_lt hL.c_lt, by linarith [hb.2]⟩
      obtain ⟨i, σ, hrun⟩ := exists_eventually_deriv_eq_smul L K hB.isOpen_compl hsub hB'
      obtain ⟨s, a, -, he, hd⟩ := hrun.self_of_nhds
      obtain ⟨b, hb, hbF⟩ := hFout i s (he ▸ hB')
      exact ⟨σ * a * b⁻¹, by rw [he, hbF, smul_smul, inv_mul_cancel_right₀ hb.ne', hd]⟩
  -- the direction is locally constant
  set Pos : Fin m → ℝ → Prop := fun k u => 0 < ⟪deriv (K k) u, F (K k u)⟫
  have hne : ∀ k u, ⟪deriv (K k) u, F (K k u)⟫ ≠ 0 := by
    intro k u
    obtain ⟨r, hr⟩ := hpar k u
    have h0 := K.deriv_ne_zero k u
    rw [hr] at h0 ⊢
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (left_ne_zero_of_smul h0)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (right_ne_zero_of_smul h0)))
  have hloc : ∀ k, IsLocallyConstant (Pos k) := by
    intro k
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    by_cases h : K k u ∈ sq
    · have hev : (fun u' => ⟪deriv (K k) u', F (K k u')⟫) =ᶠ[𝓝 u]
          fun u' => ⟪deriv (K k) u', levelField c (K k u' 0, K k u' 1, 1)⟫ := by
        filter_upwards [(K.contDiff k).continuous.continuousAt.eventually (hsq.mem_nhds h)]
          with u' hu'
        rw [hFsq _ hu']
      have hcont : ContinuousAt (fun u' => ⟪deriv (K k) u', F (K k u')⟫) u :=
        (((K.contDiff k).continuous_deriv (by simp)).inner
          ((continuous_levelField_one c).comp (K.contDiff k).continuous)).continuousAt.congr
              hev.symm
      rcases lt_or_gt_of_ne (hne k u) with h1 | h1
      · filter_upwards [hcont.eventually (gt_mem_nhds h1)] with u' hu'
        exact propext (iff_of_false (not_lt.2 hu'.le) (not_lt.2 h1.le))
      · filter_upwards [hcont.eventually (lt_mem_nhds h1)] with u' hu'
        exact propext (iff_of_true hu' h1)
    · have hB' : K k u ∉ B := fun hb => h ⟨hb.1.trans_lt hL.c_lt, by linarith [hb.2]⟩
      obtain ⟨i, σ, hrun⟩ := exists_eventually_deriv_eq_smul L K hB.isOpen_compl hsub hB'
      have hopen : ∀ᶠ u' in 𝓝 u, K k u' ∉ B :=
        (K.contDiff k).continuous.continuousAt.eventually (hB.isOpen_compl.mem_nhds hB')
      have hsign : ∀ u', (∃ s a : ℝ, 0 < a ∧ K k u' = L i s ∧
          deriv (K k) u' = (σ * a) • deriv (L i) s) → K k u' ∉ B → (Pos k u' ↔ 0 < σ) := by
        rintro u' ⟨s, a, ha, he, hd⟩ hout
        obtain ⟨b, hb, hbF⟩ := hFout i s (he ▸ hout)
        have hpos : 0 < a * b * ‖deriv (L i) s‖ ^ 2 :=
          mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.2 (L.deriv_ne_zero i s)) 2)
        show 0 < ⟪deriv (K k) u', F (K k u')⟫ ↔ _
        rw [hd, he, hbF, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          show σ * a * (b * ‖deriv (L i) s‖ ^ 2) = σ * (a * b * ‖deriv (L i) s‖ ^ 2) by ring]
        exact mul_pos_iff_of_pos_right hpos
      filter_upwards [hopen, hrun] with u' h1 h2
      exact propext ((hsign u' h2 h1).trans (hsign u hrun.self_of_nhds hB').symm)
  -- turn round the components that run against the field
  set ε : Fin m → Bool := fun k => !decide (Pos k 0)
  set L' := K.reorient ε
  have hdir : ∀ k s, ∃ a : ℝ, 0 < a ∧ deriv (L' k) s = a • F (L' k s) := by
    intro k s
    have hiff : ∀ u, Pos k u ↔ Pos k 0 := fun u =>
      iff_of_eq ((hloc k).apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _))
    show ∃ a : ℝ, 0 < a ∧ deriv (fun t => K k (Knot.Link.flip (ε k) t)) s =
      a • F (K k (Knot.Link.flip (ε k) s))
    by_cases h : Pos k 0
    · have he : ε k = false := by simp [ε, h]
      obtain ⟨r, hr⟩ := hpar k s
      have hp : Pos k s := (hiff s).2 h
      simp only [Pos, hr, real_inner_smul_left, real_inner_self_eq_norm_sq] at hp
      simp only [he, Knot.Link.flip_false]
      exact ⟨r, pos_of_mul_pos_left hp (sq_nonneg _), hr⟩
    · have he : ε k = true := by simp [ε, h]
      obtain ⟨r, hr⟩ := hpar k (-s)
      have hp : ¬ Pos k (-s) := fun hh => h ((hiff _).1 hh)
      simp only [Pos, hr, real_inner_smul_left, real_inner_self_eq_norm_sq, not_lt] at hp
      simp only [he, Knot.Link.flip_true]
      refine ⟨-r, ?_, by rw [deriv_comp_neg, hr, neg_smul]⟩
      have h0 := K.deriv_ne_zero k (-s)
      rw [hr] at h0
      have h1 := pow_pos (norm_pos_iff.2 (right_ne_zero_of_smul h0)) 2
      rcases lt_or_gt_of_ne (left_ne_zero_of_smul h0) with hr0 | hr0
      · linarith
      · exact absurd hp (not_le.2 (mul_pos hr0 h1))
  refine ⟨m, L', ⟨fun x => ?_, fun k s i θ hθ hout => ?_, fun k s h0 h1 => ?_⟩⟩
  · rw [← hmem, TopologicalFour.BallSurfaces.mem_carrier_iff,
      TopologicalFour.BallSurfaces.mem_carrier_iff]
    constructor
    · rintro ⟨k, t, rfl⟩
      exact ⟨k, _, rfl⟩
    · rintro ⟨k, t, rfl⟩
      exact ⟨k, Knot.Link.flip (ε k) t,
        by show K k (Knot.Link.flip (ε k) (Knot.Link.flip (ε k) t)) = _
           rw [Knot.Link.flip_flip]⟩
  · obtain ⟨a, ha, had⟩ := hdir k s
    obtain ⟨b, hb, hbF⟩ := hFout i θ (hnotB.2 (by rw [← hθ]; exact hout))
    exact ⟨a * b, mul_pos ha hb, by rw [had, hθ, hbF, smul_smul]⟩
  · obtain ⟨a, ha, had⟩ := hdir k s
    exact ⟨a, ha, had.trans (by rw [hFsq _ ⟨h0, h1⟩])⟩

end IsBandWindow

end FarFloer.HaydenSundberg

end
