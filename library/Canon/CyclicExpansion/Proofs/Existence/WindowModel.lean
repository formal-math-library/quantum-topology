import Canon.CyclicExpansion.Proofs.Existence.CapSide
import Canon.CyclicExpansion.Proofs.Existence.DiscMove

/-!
# Round discs in bands of a capped side and the shapes of windows

A band of a capped side gives round discs: its angle is read by a bounded stretch. After the disc of
the side is moved onto such a disc, the map back to the surface reads the region outside that disc
and the curve on its circle. Windows are bands composed with triangular changes of coordinates.

## Main results

* `Canon.CurveSystem.CapSide.exists_moved`: the map back after the motion.
* `Canon.isLocalDiffeomorph_shear`: the triangular coordinates.
* `Canon.exists_window_of_band`: a band in such coordinates, mapped back, is a window.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- The angle read on the radius line of a round disc in a band, of absolute value below `2/5`. -/
def bandAngle (u : ℝ) : ℝ := 2 / 5 * boundedStretch 1 u

/-- The angle is smooth. -/
theorem contDiff_bandAngle : ContDiff ℝ ∞ bandAngle :=
  contDiff_const.mul (contDiff_boundedStretch (by norm_num))

/-- The angle increases. -/
theorem strictMono_bandAngle : StrictMono bandAngle :=
  fun _ _ h => mul_lt_mul_of_pos_left (strictMono_boundedStretch (by norm_num) h) (by norm_num)

/-- The derivative of the angle is positive. -/
theorem deriv_bandAngle_pos (u : ℝ) : 0 < deriv bandAngle u := by
  change 0 < deriv (fun x => 2 / 5 * boundedStretch 1 x) u
  rw [deriv_const_mul_field']
  exact mul_pos (by norm_num) (deriv_boundedStretch_pos (by norm_num) u)

/-- The angle is less than `2/5`. -/
theorem abs_bandAngle_lt (u : ℝ) : |bandAngle u| < 2 / 5 := by
  rw [bandAngle, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  nlinarith [abs_boundedStretch_lt (k := 1) (by norm_num) u]

/-- The angle is odd. -/
theorem bandAngle_neg (u : ℝ) : bandAngle (-u) = -bandAngle u := by
  simp [bandAngle, boundedStretch, neg_div]

/-- The angle vanishes at zero. -/
theorem bandAngle_zero : bandAngle 0 = 0 := by simp [bandAngle, boundedStretch]

/-- Triangular coordinates, increasing in each variable, form a local diffeomorphism. -/
theorem isLocalDiffeomorph_shear {f m a : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, deriv f x ≠ 0) (hm : ContDiff ℝ ∞ m) (hm0 : ∀ y, m y ≠ 0) (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ y, deriv a y ≠ 0) (hfi : Injective f) (hai : Injective a) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (f p.1 * m p.2 + c, a p.2)) ∧
      Injective fun p : ℝ × ℝ => (f p.1 * m p.2 + c, a p.2) := by
  set V : ℝ × ℝ → ℝ × ℝ := fun p => (f p.1 * m p.2 + c, a p.2) with hV
  have hs : ContDiff ℝ ∞ V := ((((hf.comp contDiff_fst).mul (hm.comp contDiff_snd)).add
    contDiff_const).prodMk (ha.comp contDiff_snd) :)
  have hinj : Injective V := fun p q h => by
    simp only [hV, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨h1, h2⟩ := h
    have hy := hai h2
    rw [hy, mul_left_inj' (hm0 _)] at h1
    exact Prod.ext (hfi h1) hy
  refine ⟨fun p => isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiff.contMDiffOn
    hinj.injOn (fun q _ => ?_) (mem_univ p), hinj⟩
  have hd : HasFDerivAt V
      (((deriv f q.1 * m q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (f q.1 * deriv m q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (deriv a q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h1 := (hf.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
    have h2 := (hm.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
    have h3 := (ha.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
    refine (((h1.mul h2).add_const c).prodMk h3).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · simp
      ring
    · simp
  rw [mfderiv_eq_fderiv, hd.fderiv]
  have hne : deriv f q.1 * m q.2 ≠ 0 := mul_ne_zero (hf' _) (hm0 _)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((deriv f q.1 * m q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (f q.1 * deriv m q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (deriv a q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ v, L v = (deriv f q.1 * m q.2 * v.1 + f q.1 * deriv m q.2 * v.2,
      deriv a q.2 * v.2) := fun v => rfl
  suffices h : Bijective L from h
  refine ⟨fun u v huv => ?_, fun v => ⟨((v.1 - f q.1 * deriv m q.2 * (v.2 / deriv a q.2)) /
    (deriv f q.1 * m q.2), v.2 / deriv a q.2), ?_⟩⟩
  · rw [hL, hL, Prod.mk.injEq] at huv
    have h2 := mul_left_cancel₀ (ha' _) huv.2
    rw [h2, add_left_inj] at huv
    exact Prod.ext (mul_left_cancel₀ hne huv.1) h2
  · rw [hL]
    refine Prod.ext ?_ (mul_div_cancel₀ _ (ha' _))
    rw [mul_div_cancel₀ _ hne]
    ring

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]

/-- A band read over round discs: the first coordinate is an angle. -/
def bandChart (G : ℝ × ℝ → T) (v : EuclideanSpace ℝ (Fin 2)) : T := G (bandAngle (v 0), v 1)

/-- The chart of a band is an embedded plane. -/
theorem isLocalDiffeomorph_bandChart {G : ℝ × ℝ → T} (hG : IsAnnularBand (𝓡 2) G) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (bandChart G) ∧ Injective (bandChart G) := by
  obtain ⟨hs, hsi⟩ := isLocalDiffeomorph_shear (m := fun _ => 1) (a := id) 0 contDiff_bandAngle
    (fun u => (deriv_bandAngle_pos u).ne') contDiff_const (fun _ => one_ne_zero) contDiff_id
    (fun y => by simp) strictMono_bandAngle.injective injective_id
  let Q : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have heq : bandChart G =
      G ∘ (fun p : ℝ × ℝ => (bandAngle p.1 * (fun _ => (1 : ℝ)) p.2 + 0, id p.2)) ∘ Q :=
    funext fun v => by simp [bandChart, Q]
  refine ⟨fun v => ?_, fun v w h => ?_⟩
  · rw [heq]
    exact (((Q.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓘(ℝ, ℝ × ℝ)) (P := ℝ × ℝ)
      (hs (Q v)))).comp
      (K := 𝓡 2) (P := T) (hG.isLocalDiffeomorph _)
  · obtain ⟨h2, n, hn⟩ := hG.injective_mod _ _ h
    have h1 := abs_lt.1 (abs_bandAngle_lt (v 0))
    have h1' := abs_lt.1 (abs_bandAngle_lt (w 0))
    obtain rfl : n = 0 := by
      have hlt : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
        simp only at hn
        constructor <;> linarith
      have a1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
      have a2 : n < 1 := by exact_mod_cast hlt.2
      omega
    simp only [Int.cast_zero, add_zero] at hn
    ext j
    fin_cases j
    exacts [(strictMono_bandAngle.injective hn).symm, h2]

/-- The circles of the plane in coordinates. -/
theorem mem_sphere_iff_sq {q z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    z ∈ sphere q R ↔ (z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2 = R ^ 2 := by
  rw [mem_sphere, EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hR,
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- A band read in triangular coordinates whose angles stay in an interval of length one, mapped by
an injective local diffeomorphism, is an open embedding. -/
theorem exists_window_of_band {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {G : ℝ × ℝ → T}
    (hG : IsAnnularBand (𝓡 2) G) {V : ℝ × ℝ → ℝ × ℝ}
    (hV : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ V) (hVi : Injective V) {a : ℝ}
    (hVa : ∀ p, (V p).1 ∈ Ioo a (a + 1)) {Θ : T → X} {D : Set T}
    (hΘ : ∀ y ∈ D, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Θ y) (hΘi : InjOn Θ D)
    (hD : ∀ p, G (V p) ∈ D) :
    IsOpenEmbedding (Θ ∘ G ∘ V) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Θ ∘ G ∘ V) := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Θ ∘ G ∘ V) := fun p =>
    ((hV p).comp (K := 𝓡 2) (P := T) (hG.isLocalDiffeomorph _)).comp (K := 𝓡 2) (P := X)
      (hΘ _ (hD p))
  refine ⟨hl.isLocalHomeomorph.isOpenEmbedding_of_injective fun p q h => hVi ?_, hl⟩
  obtain ⟨h2, n, hn⟩ := hG.injective_mod _ _ (hΘi (hD p) (hD q) h)
  obtain rfl : n = 0 := by
    have h1 := hVa p
    have h1' := hVa q
    have hlt : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
      constructor <;> linarith [h1.1, h1.2, h1'.1, h1'.2]
    have a1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
    have a2 : n < 1 := by exact_mod_cast hlt.2
    omega
  exact Prod.ext (by simpa using hn.symm) h2

namespace CurveSystem.CapSide

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X} {P : Set X} {e : Fin C.numCurves → ℝ × ℝ → X} {i : Fin C.numCurves}
  (K : CapSide C P e i)

/-- A point of the region is seen in the side. -/
theorem fromX_mem_side {x : X} (hx : x ∈ P) : K.fromX x ∈ K.side \ {K.disc 0} := by
  obtain ⟨y, hy, rfl⟩ := K.region_subset hx
  have hyd := K.side_subset_dom hy
  obtain ⟨h1, h2⟩ := K.fromX_mem _ ⟨y, hyd, rfl⟩
  rwa [K.injOn_toX h1 hyd h2]

/-- A band of the surface among the points seen is a band of the capped surface. -/
theorem isAnnularBand_fromX_comp {f : ℝ × ℝ → X} (hf : IsAnnularBand (𝓡 2) f)
    (hfd : range f ⊆ K.toX '' K.dom) : IsAnnularBand (𝓡 2) (K.fromX ∘ f) := by
  have hmem : ∀ q, K.fromX (f q) ∈ K.dom ∧ K.toX (K.fromX (f q)) = f q := fun q =>
    K.fromX_mem _ (hfd ⟨q, rfl⟩)
  have hcont : Continuous (K.fromX ∘ f) :=
    K.continuousOn_fromX.comp_continuous hf.contMDiff.continuous fun q => hfd ⟨q, rfl⟩
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K.fromX ∘ f) := fun q =>
    IsLocalDiffeomorphAt.of_comp (g := K.fromX ∘ f) (z := q)
      (K.isLocalDiffeomorphAt_toX _ (hmem q).1) hcont.continuousAt
      (by rw [show K.toX ∘ (K.fromX ∘ f) = f from funext fun q => (hmem q).2]
          exact hf.isLocalDiffeomorph q)
  refine ⟨hl.contMDiff, fun x s => congrArg K.fromX (hf.periodic x s), fun p q h =>
    hf.injective_mod p q ?_, fun q => ((hl q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have := congrArg K.toX h
  rwa [comp_apply, comp_apply, (hmem p).2, (hmem q).2] at this

/-- The map back to the surface after the disc of the side is moved onto a round disc. -/
theorem exists_moved {g : EuclideanSpace ℝ (Fin 2) → K.surface.carrier}
    (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g) (hgi : Injective g) (q : EuclideanSpace ℝ (Fin 2))
    {R r : ℝ} (hR : 0 < R) (hRr : R < r) (hgs : g '' ball q r ⊆ K.side) :
    ∃ (Θ : K.surface.carrier → X) (D : Set K.surface.carrier),
      (∀ y ∈ D, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Θ y) ∧ InjOn Θ D ∧
      K.side \ {g q} ⊆ D ∧
      (∀ y ∈ K.side, y ≠ g q → (Θ y ∈ P ↔ y ∉ g '' closedBall q R) ∧
        (Θ y ∈ C.support ↔ y ∈ g '' sphere q R)) ∧
      ∀ y ∈ K.dom, y ∉ K.side → y ∈ D ∧ Θ y = K.toX y := by
  obtain ⟨Ψ, hfix, hmap, hΨ0, hΨb, hΨs⟩ := exists_moveDisc K.surface.orientation K.isOpen_side
    K.isPreconnected_side K.isLocalDiffeomorph_disc K.injective_disc K.range_disc_subset hg hgi q
    hR hRr hgs
  have hback : ∀ y ∈ K.side, Ψ.symm y ∈ K.side := fun y hy => by_contra fun h => by
    have h' := hfix _ h
    rw [Ψ.apply_symm_apply] at h'
    exact h (h' ▸ hy)
  have hne : ∀ y, y ≠ g q → Ψ.symm y ≠ K.disc 0 := fun y hy h => hy (by
    rw [← hΨ0, ← h, Ψ.apply_symm_apply])
  have himage : ∀ (s : Set K.surface.carrier) y, Ψ.symm y ∈ s ↔ y ∈ Ψ '' s := fun s y =>
    ⟨fun h => ⟨_, h, Ψ.apply_symm_apply y⟩, by rintro ⟨z, hz, rfl⟩; rwa [Ψ.symm_apply_apply]⟩
  refine ⟨K.toX ∘ Ψ.symm, {y | Ψ.symm y ∈ K.dom}, fun y hy => ?_, fun y hy z hz h => ?_,
    fun y hy => K.side_subset_dom ⟨hback y hy.1, hne y hy.2⟩, fun y hy hyq => ⟨?_, ?_⟩,
    fun y hy hys => ?_⟩
  · exact (Ψ.symm.isLocalDiffeomorph y).comp (K := 𝓡 2) (P := X)
      (K.isLocalDiffeomorphAt_toX _ hy)
  · exact Ψ.symm.injective (K.injOn_toX hy hz h)
  · rw [comp_apply, K.mem_region_iff _ (hback y hy) (hne y hyq), ← hΨb, ← himage]
  · rw [comp_apply, K.mem_support_iff _ (hback y hy) (hne y hyq), ← hΨs, ← himage]
  · have h : Ψ.symm y = y := by
      conv_lhs => rw [← hfix y hys]
      exact Ψ.symm_apply_apply y
    exact ⟨by rwa [mem_ofPred_eq, h], by rw [comp_apply, h]⟩

end CurveSystem.CapSide

end Canon

end
