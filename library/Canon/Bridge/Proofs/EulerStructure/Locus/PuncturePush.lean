/-
A homotopy of frame coefficients off one inner point of a link exterior.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Moving the puncture of a homotopy

Two relative fields of the exterior of a tube in the 3-sphere, given by their coefficients in the
quaternion frame, are homologous when the coefficients are homotopic off one point of the interior.
The exterior is pushed into itself, fixing its boundary, so that any given point is the only
preimage of that point: by an isotopy when the given point is inside, and by a push along the
radii, which is the identity on the punctured boundary, when it is on the boundary.

## Main results

* `SmoothEulerStructure.Locus.isPreconnected_compl_closedTube`
* `SmoothEulerStructure.Locus.homologousOn_of_homotopy_off_point`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold3.IsChargeStructure

noncomputable section

namespace SmoothEulerStructure.Locus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The field with continuous coefficients in the quaternion frame is continuous. -/
theorem continuousOn_quatFrame {Z : Type*} [TopologicalSpace Z] {s : Set Z} {f : Z → S3}
    {a : Z → E3} (hf : ContinuousOn f s) (ha : ContinuousOn a s) :
    ContinuousOn (fun z => (⟨f z, Manifold.quatFrame (f z) (a z)⟩ : TangentBundle (𝓡 3) S3)) s :=
  Manifold.continuous_quatFrame.comp_continuousOn (hf.prodMk ha)

/-- The coefficients of a continuous field are continuous. -/
theorem continuousOn_coeff {s : Set S3} {a : S3 → E3}
    (h : ContinuousOn (fun x => (⟨x, Manifold.quatFrame x (a x)⟩ : TangentBundle (𝓡 3) S3)) s) :
    ContinuousOn a s := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : ContinuousOn (fun x : S3 => Manifold.quatMul (x : EuclideanSpace ℝ (Fin 4)) (a x)) s :=
    ((HigherTangle.continuous_mvfderiv_apply
      (contMDiff_coe_sphere (m := ∞) (n := 3))).comp_continuousOn h).congr fun x _ =>
        (Manifold.mvfderiv_coe_quatFrame x (a x)).symm
  refine ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i : Fin 3 =>
    h1.inner ((Manifold.continuous_quatMul.comp (continuous_subtype_val.prodMk
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))).continuousOn))).congr
        fun x _ => ?_
  ext i
  refine Eq.symm ?_
  show inner ℝ (Manifold.quatMul (x : EuclideanSpace ℝ (Fin 4)) (a x))
    (Manifold.quatMul (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) = a x i
  simp [Manifold.inner_quatMul_quatMul, norm_eq_of_mem_sphere x, EuclideanSpace.inner_single_right]

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)

/-- The complement of the closed solid tori lies in the exterior. -/
theorem compl_closedTube_subset_exterior : T.closedTubeᶜ ⊆ T.exterior :=
  compl_subset_compl.2 (iUnion_mono fun _ =>
    image_mono (prod_mono subset_rfl ball_subset_closedBall))

/-- The complement of the closed solid tori is open. -/
theorem isOpen_compl_closedTube : IsOpen T.closedTubeᶜ :=
  T.isCompact_closedTube.isClosed.isOpen_compl

/-- An inner point of the exterior is off the closed solid tori. -/
theorem notMem_closedTube_of_mem_interior {x : S3} (hx : x ∈ interior T.exterior) :
    x ∉ T.closedTube := by
  intro h
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
  have hw1 : ‖w‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 hw) (T.apply_mem_exterior_iff.1 (interior_subset hx))
  have hcont : Continuous fun c : ℝ => T i (t, (c : ℂ) * w) :=
    (T.continuous i).comp (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const))
  have hev : ∀ᶠ c : ℝ in 𝓝[<] (1 : ℝ), T i (t, (c : ℂ) * w) ∈ interior T.exterior :=
    nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
      ((isOpen_interior (s := T.exterior)).mem_nhds (by simpa using hx)))
  obtain ⟨c, hc, hc0, hc1⟩ := (hev.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds (zero_lt_one' ℝ))).and self_mem_nhdsWithin)).exists
  have := T.apply_mem_exterior_iff.1 (interior_subset hc)
  rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0.le] at this
  exact absurd this (not_le.2 hc1)

/-- **The complement of the closed solid tori is connected.** -/
theorem isPreconnected_compl_closedTube : IsPreconnected T.closedTubeᶜ := by
  have hS : ConnectedSpace S3 :=
    Subtype.connectedSpace (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  have hpS : PathConnectedSpace S3 := by
    have := ChartedSpace.locallyPathConnectedSpace E3 S3
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcompl : IsPathConnected (L.complement : Set S3) := by
    have h := T.isPathConnected_complementOf Finset.univ
    have e : (L.complementOf Finset.univ : Set S3) = L.complement := by
      ext x
      simp [Knot.Link.mem_complementOf, Knot.Link.mem_complement]
    rwa [e] at h
  -- the exteriors of thicker tubes
  have hext : ∀ c : ℝ, ∀ hc : 1 < c, IsPreconnected (T.scale c (by linarith)).exterior := by
    intro c hc
    set V := T.scale c (by linarith)
    have : PathConnectedSpace ↥L.complement := isPathConnected_iff_pathConnectedSpace.1 hcompl
    have hsur : Function.Surjective V.exteriorRetraction := fun x =>
      ⟨V.exteriorInclusion x, V.exteriorRetraction_exteriorInclusion x⟩
    have := hsur.connectedSpace V.exteriorRetraction.continuous
    exact (isConnected_iff_connectedSpace.2 this).isPreconnected
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hsub : ∀ c : ℝ, ∀ hc : 1 < c, (T.scale c (by linarith)).exterior ⊆ T.closedTubeᶜ := by
    intro c hc z hz hzT
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hzT
    refine hz ?_
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have e : T.scale c (by linarith) i (t, (c : ℂ)⁻¹ * w) = T i (t, w) := by
      rw [T.scale_apply, mul_inv_cancel_left₀ hc0]
    rw [← e, (T.scale c (by linarith)).apply_mem_openTube_iff, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc c⁻¹ * ‖w‖ ≤ c⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (by positivity)
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hc
  have hget : ∀ z ∈ T.closedTubeᶜ, ∃ c : ℝ, 1 < c ∧
      ∀ d, 1 < d → d ≤ c → ∀ hd : d ≠ 0, z ∈ (T.scale d hd).exterior := by
    intro z hz
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = z
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw : 1 < ‖w‖ := by
        by_contra hle
        exact hz (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩,
          rfl⟩)
      refine ⟨‖w‖, hw, fun d hd hdc hd' => ?_⟩
      have e : T.scale d hd' i (t, (d : ℂ)⁻¹ * w) = T i (t, w) := by
        rw [T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hd')]
      rw [← e, (T.scale d hd').apply_mem_exterior_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), ← div_eq_inv_mul, one_le_div (by linarith)]
      exact hdc
    · refine ⟨2, one_lt_two, fun d _ _ hd' hmem => ?_⟩
      obtain ⟨i, ⟨t, w⟩, -, e⟩ := mem_iUnion.1 hmem
      exact h ⟨i, (t, (d : ℂ) * w), (T.scale_apply d hd' i t w).symm.trans e⟩
  obtain ⟨c₁, hc₁, h₁⟩ := hget x hx
  obtain ⟨c₂, hc₂, h₂⟩ := hget y hy
  have hc : 1 < min c₁ c₂ := lt_min hc₁ hc₂
  exact ⟨_, hsub _ hc, h₁ _ hc (min_le_left _ _) _, h₂ _ hc (min_le_right _ _) _, hext _ hc⟩

variable {T} {x₀ x : S3} {c c' : S3 → E3} {H : ℝ × S3 → E3}

/-- A push of the exterior which fixes the boundary and moves the puncture to `x` gives a
homotopy of fields off `x`. -/
theorem exists_homotopy_of_push
    (hc : IsRelativeOn (range fun i => collar T i 1) T.exterior
      (fun y => Manifold.quatFrame y (c y)))
    (hc' : IsRelativeOn (range fun i => collar T i 1) T.exterior
      (fun y => Manifold.quatFrame y (c' y)))
    (hH : ContinuousOn H (Icc 0 1 ×ˢ (T.exterior \ {x₀})))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn (range fun i => collar T i 1) (T.exterior \ {x₀})
      (fun y => Manifold.quatFrame y (H (t, y))))
    (h01 : ∀ y ∈ T.exterior \ {x₀}, H (0, y) = c y ∧ H (1, y) = c' y)
    (hx₀ : x₀ ∈ interior T.exterior) {Q : ℝ × S3 → S3}
    (hQ : ContinuousOn Q (Icc 0 1 ×ˢ (T.exterior \ {x})))
    (hQ0 : ∀ y ∈ T.exterior \ {x}, Q (0, y) = y)
    (hQR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {x}, Q (s, y) ∈ T.exterior)
    (hQ1 : ∀ y ∈ T.exterior \ {x}, Q (1, y) ≠ x₀)
    (hQb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {x}, y ∈ T.closedTube → Q (s, y) = y) :
    ∃ F : ℝ → ∀ y : S3, TangentSpace (𝓡 3) y,
      ContinuousOn (fun p : ℝ × S3 => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) S3))
        (Icc 0 1 ×ˢ (T.exterior \ {x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsOutwardOn (range fun i => collar T i 1) (T.exterior \ {x}) (F t)) ∧
      ∀ y ∈ T.exterior \ {x}, F 0 y = Manifold.quatFrame y (c y) ∧
        F 1 y = Manifold.quatFrame y (c' y) := by
  set A := T.exterior \ {x}
  let G : ℝ × S3 → E3 := fun a =>
    if a.1 ≤ 1 / 3 then c (Q (3 * a.1, a.2))
    else if a.1 ≤ 2 / 3 then H (3 * a.1 - 1, Q (1, a.2)) else c' (Q (3 - 3 * a.1, a.2))
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hQ1' : ∀ y ∈ A, Q (1, y) ∈ T.exterior \ {x₀} := fun y hy => ⟨hQR 1 hone y hy, hQ1 y hy⟩
  -- continuity of the three pieces
  have hP : ∀ (d : S3 → E3) (f : ℝ → ℝ) (I : Set ℝ), ContinuousOn d T.exterior → Continuous f →
      MapsTo f I (Icc 0 1) → ContinuousOn (fun a : ℝ × S3 => d (Q (f a.1, a.2))) (I ×ˢ A) :=
    fun d f I hd hf hI => hd.comp
      (hQ.comp ((hf.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun a ha => ⟨hI ha.1, ha.2⟩) fun a ha => hQR _ (hI ha.1) _ ha.2
  have hM : ContinuousOn (fun a : ℝ × S3 => H (3 * a.1 - 1, Q (1, a.2)))
      (Icc (1 / 3) (2 / 3) ×ˢ A) :=
    hH.comp ((Continuous.continuousOn (by fun_prop)).prodMk
      (hQ.comp ((continuous_const.prodMk continuous_snd).continuousOn)
        fun a ha => ⟨hone, ha.2⟩)) fun a ha =>
      ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, hQ1' _ ha.2⟩
  have hG : ContinuousOn G (Icc 0 1 ×ˢ A) := by
    refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
    · have e : a.1 = 1 / 3 :=
        frontier_le_subset_eq (f := fun q : ℝ × S3 => q.1) (g := fun _ => (1 / 3 : ℝ))
          continuous_fst continuous_const ha.2
      rw [if_pos (by linarith), show 3 * a.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by ring]
      exact ((h01 _ (hQ1' _ ha.1.2)).1).symm
    · refine (hP c (fun t => 3 * t) (Icc 0 (1 / 3)) (continuousOn_coeff hc.1) (by fun_prop)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono fun a ha =>
          ⟨⟨ha.1.1.1, ?_⟩, ha.1.2⟩
      exact (isClosed_le continuous_fst continuous_const).closure_subset ha.2
    · refine ContinuousOn.mono (s := Icc (1 / 3) 1 ×ˢ A) ?_ fun a ha => ⟨⟨?_, ha.1.1.2⟩, ha.1.2⟩
      · refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
        · have e : a.1 = 2 / 3 :=
            frontier_le_subset_eq (f := fun q : ℝ × S3 => q.1) (g := fun _ => (2 / 3 : ℝ))
              continuous_fst continuous_const ha.2
          rw [show 3 * a.1 - 1 = 1 by linarith, show 3 - 3 * a.1 = 1 by linarith]
          exact (h01 _ (hQ1' _ ha.1.2)).2
        · exact hM.mono fun a ha => ⟨⟨ha.1.1.1,
            (isClosed_le continuous_fst continuous_const).closure_subset ha.2⟩, ha.1.2⟩
        · refine (hP c' (fun t => 3 - 3 * t) (Icc (2 / 3) 1) (continuousOn_coeff hc'.1)
            (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩).mono
              fun a ha => ⟨⟨?_, ha.1.1.2⟩, ha.1.2⟩
          exact (isClosed_le continuous_const continuous_fst).closure_subset
            (closure_mono (fun q hq => (not_le.1 hq).le) ha.2)
      · exact (isClosed_le continuous_const continuous_fst).closure_subset
          (closure_mono (fun q hq => (not_le.1 hq).le) ha.2)
  refine ⟨fun t y => Manifold.quatFrame y (G (t, y)),
    continuousOn_quatFrame continuous_snd.continuousOn hG, fun t ht => ⟨fun y hy => ?_, ?_⟩,
    fun y hy => ?_⟩
  · show Manifold.quatFrame y (G (t, y)) ≠ 0
    rw [map_ne_zero_iff _ (Manifold.quatFrame y).injective]
    simp only [G]
    split_ifs with h h'
    · exact fun e => hc.2.1 _ (hQR (3 * t) ⟨by linarith [ht.1], by linarith⟩ y hy) (by simp [e])
    · exact fun e => (hout (3 * t - 1) ⟨by linarith, by linarith⟩).1 _ (hQ1' y hy) (by simp [e])
    · exact fun e =>
        hc'.2.1 _ (hQR (3 - 3 * t) ⟨by linarith [ht.2], by linarith⟩ y hy) (by simp [e])
  · intro d hd p hp hmem
    have hT : d p ∈ T.closedTube := by
      obtain ⟨i, rfl⟩ := hd
      refine mem_iUnion.2 ⟨i, _, ⟨mem_univ _, ?_⟩, rfl⟩
      simp [hp, Complex.norm_exp_ofReal_mul_I]
    have hne : d p ≠ x₀ := fun e => notMem_closedTube_of_mem_interior T hx₀ (e ▸ hT)
    simp only [G]
    split_ifs with h h'
    · rw [hQb _ ⟨by linarith [ht.1], by linarith⟩ _ hmem hT]
      exact hc.2.2 d hd p hp hmem.1
    · rw [hQb _ hone _ hmem hT]
      exact (hout _ ⟨by linarith, by linarith⟩).2 d hd p hp ⟨hmem.1, hne⟩
    · rw [hQb _ ⟨by linarith [ht.2], by linarith⟩ _ hmem hT]
      exact hc'.2.2 d hd p hp hmem.1
  · constructor
    · simp only [G, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_zero, hQ0 y hy]
    · simp only [G, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3),
        if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)]
      rw [show (3 : ℝ) - 3 * 1 = 0 by norm_num, hQ0 y hy]

/-- The distance of the direction of a point of the solid torus from that of `q`. -/
def directionDist (q p : ℝ × ℂ) : ℝ :=
  ‖Complex.exp (p.1 * Complex.I) - Complex.exp (q.1 * Complex.I)‖ + ‖p.2 / ‖p.2‖ - q.2‖

/-- The height of the radial push for the point `q` of the torus: `0` on the solid torus, `1 / 8`
outside it on the radius through `q` up to the distance `1 / 8`, `0` from the distance `1 / 4` on,
and between these two values elsewhere. -/
def pushHeight (q p : ℝ × ℂ) : ℝ :=
  1 / 8 * (max 0 (min 1 (2 - 8 * (‖p.2‖ - 1))) *
    max 0 (min 1 ((max 0 (‖p.2‖ - 1) - directionDist q p) /
      (max 0 (‖p.2‖ - 1) + directionDist q p))))

/-- The push along the radii by the fraction `s` of the height. -/
def pushPoint (q : ℝ × ℂ) (h : ℝ × ℂ → ℝ) (s : ℝ) : ℝ × ℂ :=
  (q.1, ((1 + s * h q / ‖q.2‖ : ℝ) : ℂ) * q.2)

theorem norm_pushPoint_snd {p : ℝ × ℂ} {h : ℝ × ℂ → ℝ} {s : ℝ} (hp : p.2 ≠ 0)
    (hh : 0 ≤ s * h p) : ‖(pushPoint p h s).2‖ = ‖p.2‖ + s * h p := by
  have hn : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  rw [pushPoint]
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- A point on a boundary torus is the only one pushed to the point above it. -/
theorem exists_boundary_push (i₁ : Fin n) (t₁ : ℝ) {w₁ : ℂ} (hw₁ : ‖w₁‖ = 1) :
    ∃ Q : ℝ × S3 → S3,
      ContinuousOn Q (Icc 0 1 ×ˢ (T.exterior \ {T i₁ (t₁, w₁)})) ∧
      (∀ y ∈ T.exterior \ {T i₁ (t₁, w₁)}, Q (0, y) = y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {T i₁ (t₁, w₁)}, Q (s, y) ∈ T.exterior) ∧
      (∀ y ∈ T.exterior \ {T i₁ (t₁, w₁)}, Q (1, y) ≠ T i₁ (t₁, ((9 / 8 : ℝ) : ℂ) * w₁)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {T i₁ (t₁, w₁)}, y ∈ T.closedTube →
        Q (s, y) = y := by
  classical
  set x := T i₁ (t₁, w₁)
  set A := T.exterior \ {x} with hAdef
  let h : Fin n → ℝ × ℂ → ℝ := fun i p => if i = i₁ then pushHeight (t₁, w₁) p else 0
  have hnn : ∀ i p, 0 ≤ h i p := fun i p => by
    simp only [h, pushHeight]
    split_ifs <;> positivity
  have hd0 : ∀ p : ℝ × ℂ, 0 ≤ directionDist (t₁, w₁) p := fun p => by
    unfold directionDist
    positivity
  -- on the radius through the point only the point itself has the height of the torus
  have hdir : ∀ p : ℝ × ℂ, directionDist (t₁, w₁) p = 0 →
      Complex.exp (p.1 * Complex.I) = Complex.exp (t₁ * Complex.I) ∧ p.2 / ‖p.2‖ = w₁ :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 hp
      exact ⟨sub_eq_zero.1 (norm_eq_zero.1 h1), sub_eq_zero.1 (norm_eq_zero.1 h2)⟩
  have hper : ∀ (p : ℝ × ℂ), Complex.exp (p.1 * Complex.I) = Complex.exp (t₁ * Complex.I) →
      ∀ z, T i₁ (p.1, z) = T i₁ (t₁, z) := fun p hp z => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hp
    refine (T.apply_eq_iff).2 ⟨rfl, rfl, k, ?_⟩
    have h2 : ((p.1 - t₁ : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  have hone : ∀ p : ℝ × ℂ, ‖p.2‖ = 1 → directionDist (t₁, w₁) p = 0 → T i₁ p = x :=
    fun p hp hd => by
      obtain ⟨h1, h2⟩ := hdir p hd
      rw [hp, Complex.ofReal_one, div_one] at h2
      rw [show p = (p.1, p.2) from rfl, h2, hper p h1]
  -- the push as a map into paths
  let g : Fin n → ℝ × ℂ → C(ℝ, S3) := fun i p =>
    ⟨fun s => T i (pushPoint p (h i) s),
      (T.continuous i).comp (continuous_const.prodMk (by fun_prop))⟩
  have hcont : ∀ i, ContinuousOn (h i) {p | T i p ∈ A ∧ ‖p.2‖ ≤ 3 / 2} := by
    intro i
    by_cases hi : i = i₁
    · subst hi
      simp only [h, ite_true]
      have hv : ContinuousOn (fun p : ℝ × ℂ => directionDist (t₁, w₁) p)
          {p | T i p ∈ A ∧ ‖p.2‖ ≤ 3 / 2} := by
        refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (ContinuousOn.norm ?_)
        refine ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun p hp => ?_).sub continuousOn_const
        have := T.apply_mem_exterior_iff.1 hp.1.1
        exact Complex.ofReal_ne_zero.2 (by linarith)
      refine continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.sup (continuousOn_const.inf ?_)))
      have hr : ContinuousOn (fun p : ℝ × ℂ => max 0 (‖p.2‖ - 1))
          {p | T i p ∈ A ∧ ‖p.2‖ ≤ 3 / 2} := Continuous.continuousOn (by fun_prop)
      refine (hr.sub hv).div (hr.add hv) fun p hp e => ?_
      have h1 : 1 ≤ ‖p.2‖ := T.apply_mem_exterior_iff.1 hp.1.1
      have h2 := hd0 p
      rw [max_eq_right (sub_nonneg.2 h1)] at e
      exact hp.1.2 (hone p (by linarith) (by linarith))
    · simp only [h, if_neg hi]
      exact continuousOn_const
  obtain ⟨f, hf, hfT, hfo⟩ := T.exists_replace (3 / 2) (Y := C(ℝ, S3)) (A := A)
    (f := ContinuousMap.const ℝ) ContinuousMap.continuous_const'.continuousOn g
    (fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      refine (T.continuous i).comp ?_
      have hh := continuousOn_iff_continuous_domRestrict.1 (hcont i)
      refine ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk ?_
      refine Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.add
        ((continuous_snd.mul (hh.comp continuous_fst)).div
          (((continuous_norm.comp continuous_snd).comp continuous_subtype_val).comp continuous_fst)
          fun a => ?_))) ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
      have h1 : 1 ≤ ‖(a.1 : ℝ × ℂ).2‖ := T.apply_mem_exterior_iff.1 a.1.2.1.1
      exact (lt_of_lt_of_le zero_lt_one h1).ne')
    (fun i t z => by
      ext s : 1
      have he : Complex.exp (((t : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp [g, pushPoint, h, pushHeight, directionDist, T.periodic, he])
    (fun i p hp _ => by
      ext s : 1
      have hr : h i p = 0 := by
        simp only [h, pushHeight, hp]
        split_ifs <;> norm_num
      simp [g, pushPoint, hr])
  have hval : ∀ i p, ‖p.2‖ ≤ 3 / 2 → ∀ s, f (T i p) s = T i (pushPoint p (h i) s) := fun i p hp s =>
    congrArg (fun φ : C(ℝ, S3) => φ s) (hfT i p hp)
  have hfix : ∀ y, (∀ i p, ‖p.2‖ ≤ 3 / 2 → T i p ≠ y) → ∀ s, f y s = y := fun y hy s =>
    congrArg (fun φ : C(ℝ, S3) => φ s) (hfo y hy)
  have hcase : ∀ y, (∀ i p, ‖p.2‖ ≤ 3 / 2 → T i p ≠ y) ∨
      ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 3 / 2 ∧ T i p = y := fun y => by
    by_cases hy : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 3 / 2 ∧ T i p = y
    · exact Or.inr hy
    · exact Or.inl fun i p hp e => hy ⟨i, p, hp, e⟩
  refine ⟨fun a => f a.2 a.1, ?_, fun y hy => ?_, fun s hs y hy => ?_, fun y hy => ?_,
    fun s hs y hy hT => ?_⟩
  · exact continuous_eval.comp_continuousOn
      ((hf.comp continuous_snd.continuousOn fun a ha => ha.2).prodMk continuous_fst.continuousOn)
  · rcases hcase y with h' | ⟨i, p, hp, rfl⟩
    · exact hfix y h' 0
    · show f (T i p) 0 = T i p
      rw [hval i p hp]
      simp [pushPoint]
  · rcases hcase y with h' | ⟨i, p, hp, rfl⟩
    · show f y s ∈ T.exterior
      rw [hfix y h']
      exact hy.1
    · show f (T i p) s ∈ T.exterior
      have h1 : 1 ≤ ‖p.2‖ := T.apply_mem_exterior_iff.1 hy.1
      rw [hval i p hp, show pushPoint p (h i) s = (p.1, (pushPoint p (h i) s).2) from rfl,
        T.apply_mem_exterior_iff, norm_pushPoint_snd (norm_pos_iff.1 (by linarith))
          (mul_nonneg hs.1 (hnn i p))]
      linarith [mul_nonneg hs.1 (hnn i p)]
  · rcases hcase y with h' | ⟨i, p, hp, rfl⟩
    · show f y 1 ≠ _
      rw [hfix y h']
      exact fun e => h' i₁ (t₁, ((9 / 8 : ℝ) : ℂ) * w₁)
        (by rw [norm_mul, hw₁, Complex.norm_real]; norm_num) e.symm
    · show f (T i p) 1 ≠ _
      rw [hval i p hp]
      intro e
      obtain ⟨hi, hz, k, hk⟩ := (T.apply_eq_iff).1 e
      subst hi
      have h1 : 1 ≤ ‖p.2‖ := T.apply_mem_exterior_iff.1 hy.1
      have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (by linarith)
      have hn := norm_pushPoint_snd (s := 1) hp0 (by simpa using hnn i p)
      rw [show (pushPoint p (h i) 1).2 = ((9 / 8 : ℝ) : ℂ) * w₁ from hz, norm_mul, hw₁,
        Complex.norm_real, mul_one, one_mul, Real.norm_of_nonneg (by norm_num)] at hn
      have hexp : Complex.exp (p.1 * Complex.I) = Complex.exp (t₁ * Complex.I) := by
        rw [show p.1 = t₁ + k * (2 * Real.pi) by linarith]
        push_cast
        rw [add_mul, Complex.exp_add,
          show (k : ℂ) * (2 * Real.pi) * Complex.I = k * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hdv : p.2 / ‖p.2‖ = w₁ := by
        have e1 : ((1 + h i p / ‖p.2‖ : ℝ) : ℂ) * p.2 = ((9 / 8 : ℝ) : ℂ) * w₁ := by
          rw [← hz]
          simp
        have e2 : 1 + h i p / ‖p.2‖ = 9 / 8 / ‖p.2‖ := by
          rw [hn]
          field_simp
        rw [e2] at e1
        have h98 : ((9 / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num)
        refine mul_left_cancel₀ h98 (Eq.trans ?_ e1)
        push_cast
        ring
      have hd : directionDist (t₁, w₁) p = 0 := by simp [directionDist, hexp, hdv]
      have hne : ‖p.2‖ ≠ 1 := fun e' => hy.2 (hone p e' hd)
      have hpos : 0 < ‖p.2‖ - 1 := by
        rcases lt_or_eq_of_le h1 with h1 | h1
        · linarith
        · exact absurd h1.symm hne
      simp only [h, if_pos rfl, pushHeight, hd, sub_zero, add_zero, max_eq_right hpos.le,
        div_self hpos.ne', min_self, max_eq_right zero_le_one, mul_one] at hn
      rcases le_or_gt (8 * (‖p.2‖ - 1)) 1 with h8 | h8
      · rw [min_eq_left (by linarith), max_eq_right zero_le_one] at hn
        linarith
      · have : 0 ≤ max 0 (min 1 (2 - 8 * (‖p.2‖ - 1))) := le_max_left _ _
        linarith
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hT
    have hw1 : ‖w‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 hw) (T.apply_mem_exterior_iff.1 hy.1)
    show f (T i (t, w)) s = _
    rw [hval i (t, w) (by simp [hw1]; norm_num)]
    have hr : h i (t, w) = 0 := by
      simp only [h]
      split_ifs with hi
      · subst hi
        have hpos : 0 < directionDist (t₁, w₁) (t, w) :=
          lt_of_le_of_ne (hd0 _) fun e => hy.2 (hone _ hw1 e.symm)
        simp [pushHeight, hw1, sub_self, zero_sub, neg_div_self hpos.ne']
      · rfl
    simp [pushPoint, hr]

/-- **Coefficients homotopic off one inner point give homologous fields.** -/
theorem homologousOn_of_homotopy_off_point {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)
    {x₀ : S3} (hx₀ : x₀ ∈ interior T.exterior) {c c' : S3 → E3}
    (hc : IsRelativeOn (range fun i => collar T i 1) T.exterior
      (fun x => Manifold.quatFrame x (c x)))
    (hc' : IsRelativeOn (range fun i => collar T i 1) T.exterior
      (fun x => Manifold.quatFrame x (c' x)))
    (H : ℝ × S3 → E3) (hH : ContinuousOn H (Icc 0 1 ×ˢ (T.exterior \ {x₀})))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn (range fun i => collar T i 1) (T.exterior \ {x₀})
      (fun x => Manifold.quatFrame x (H (t, x))))
    (h01 : ∀ x ∈ T.exterior \ {x₀}, H (0, x) = c x ∧ H (1, x) = c' x) :
    HomologousOn (range fun i => collar T i 1) T.exterior (fun x => Manifold.quatFrame x (c x))
      (fun x => Manifold.quatFrame x (c' x)) := by
  refine ⟨hc, hc', fun x hx => ?_⟩
  suffices key : ∃ Q : ℝ × S3 → S3, ContinuousOn Q (Icc 0 1 ×ˢ (T.exterior \ {x})) ∧
      (∀ y ∈ T.exterior \ {x}, Q (0, y) = y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {x}, Q (s, y) ∈ T.exterior) ∧
      (∀ y ∈ T.exterior \ {x}, Q (1, y) ≠ x₀) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.exterior \ {x}, y ∈ T.closedTube → Q (s, y) = y by
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := key
    obtain ⟨F, hF, hFo, hF01⟩ := exists_homotopy_of_push hc hc' hH hout h01 hx₀ h1 h2 h3 h4 h5
    have hsub : connectedComponentIn T.exterior x \ {x} ⊆ T.exterior \ {x} :=
      sdiff_subset_sdiff_left (connectedComponentIn_subset _ _)
    exact ⟨F, hF.mono (prod_mono subset_rfl hsub),
      fun t ht => ⟨fun y hy => (hFo t ht).1 y (hsub hy),
        fun d hd p hp hy => (hFo t ht).2 d hd p hp (hsub hy)⟩,
      fun y hy => hF01 y (hsub hy)⟩
  -- the isotopy of the inside that carries `a` to `x₀`
  have hmove : ∀ a ∈ T.closedTubeᶜ, ∃ Φ : ℝ → (S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3),
      Continuous (fun p : ℝ × S3 => Φ p.1 p.2) ∧ (∀ y, Φ 0 y = y) ∧ Φ 1 a = x₀ ∧
      (∀ s, ∀ y ∈ T.exterior, Φ s y ∈ T.exterior) ∧ ∀ s, ∀ y ∈ T.closedTube, Φ s y = y := by
    intro a ha
    obtain ⟨g, hg, hga⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3)
      (isOpen_compl_closedTube T) (isPreconnected_compl_closedTube T) ha
      (notMem_closedTube_of_mem_interior T hx₀)
    obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hKU, hKfix⟩ := hg
    have hfix : ∀ s, ∀ y ∈ T.closedTube, Φ s y = y := fun s y hy =>
      hKfix s y fun hK => hKU hK hy
    refine ⟨Φ, hΦ.continuous, hΦ0, by rw [hΦ1]; exact hga, fun s y hy => ?_, hfix⟩
    by_contra hne
    have hT : Φ s y ∈ T.closedTube := by
      by_contra hT
      exact hne (compl_closedTube_subset_exterior T hT)
    have e : y = Φ s y := (Φ s).injective (hfix s _ hT).symm
    exact hne (e ▸ hy)
  by_cases hxT : x ∈ T.closedTube
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
    have hw1 : ‖w‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 hw) (T.apply_mem_exterior_iff.1 hx)
    obtain ⟨P, hP, hP0, hPR, hP1, hPb⟩ := exists_boundary_push (T := T) i t hw1
    have ha : T i (t, ((9 / 8 : ℝ) : ℂ) * w) ∈ T.closedTubeᶜ := by
      intro hmem
      obtain ⟨j, ⟨t', w'⟩, ⟨-, hw'⟩, e⟩ := mem_iUnion.1 hmem
      rw [(T.injective e).2.1, mem_closedBall_zero_iff, norm_mul, hw1, Complex.norm_real] at hw'
      norm_num at hw'
    obtain ⟨Φ, hΦ, hΦ0, hΦa, hΦR, hΦb⟩ := hmove _ ha
    refine ⟨fun a => Φ a.1 (P a), hΦ.comp_continuousOn (continuous_fst.continuousOn.prodMk hP),
      fun y hy => by simp [hΦ0, hP0 y hy], fun s hs y hy => hΦR s _ (hPR s hs y hy),
      fun y hy e => hP1 y hy ((Φ 1).injective (e.trans hΦa.symm)), fun s hs y hy hT => ?_⟩
    simp only [hPb s hs y hy hT]
    exact hΦb s y hT
  · obtain ⟨Φ, hΦ, hΦ0, hΦa, hΦR, hΦb⟩ := hmove x hxT
    exact ⟨fun a => Φ a.1 a.2, hΦ.continuousOn, fun y _ => hΦ0 y,
      fun s _ y hy => hΦR s y hy.1, fun y hy e => hy.2 ((Φ 1).injective (e.trans hΦa.symm)),
      fun s _ y _ hT => hΦb s y hT⟩

end SmoothEulerStructure.Locus

end
