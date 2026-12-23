/-
A Morse function made exactly quadratic near its critical points.
-/
import Canon.Lemmas.Bordism.Torus.SymmetricFormSigns
import Canon.Lemmas.BordismPresentation.Generation.Handle.StdFlow
import Canon.Lemmas.BordismPresentation.Generation.Morse.Existence

/-!
# Quadratic charts at the critical points of a Morse function

Without the Morse lemma: near a non-degenerate critical point the function is replaced, with a
cut-off, by its value plus half its second derivative in a chart.  The remainder is of second
order, so for a small ball no new critical point appears, and a linear change of coordinates
makes the new function `f p + ‖y‖² - ‖x‖²`.

## Main definitions

* `BordismPresentation.HasQuadraticChart I f p k l`: in a chart at `p` with values in `ℝ^k × ℝ^l`
  the function is `f p + ‖y‖² - ‖x‖²`.

## Main results

* `BordismPresentation.exists_quadratic_near`: the modification at one critical point;
  `exists_quadratic_near_le` bounds in addition its order there.
* `BordismPresentation.IsMorseFunctionOn.exists_quadratic`: every Morse function on a bordism can
  be made quadratic at all its critical points without moving them or their values.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation

open Handle (quad sqNorm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Half a non-degenerate symmetric form is `‖y‖² - ‖x‖²` in suitable linear coordinates. -/
theorem exists_equiv_quad {H : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ a b, H a b = H b a)
    (hi : Function.Injective H) :
    ∃ (k l : ℕ) (B : E ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)),
      k + l = Module.finrank ℝ E ∧ ∀ u, (1 / 2) * H u u = quad (B u) := by
  set n := Module.finrank ℝ E with hn
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let H' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    H.bilinearComp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (e : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
  obtain ⟨A, w, hw, hA⟩ := HigherBord.exists_equiv_apply_eq_sum H'
    (fun a b => by simp [H', hs (e a) (e b)]) fun a b hab => e.injective <| hi <| by
      ext c
      obtain ⟨d, rfl⟩ := e.surjective c
      simpa [H'] using DFunLike.congr_fun hab d
  classical
  let P : Fin n → Prop := fun i => w i = -1
  let k := Fintype.card {i // P i}
  let l := Fintype.card {i // ¬P i}
  let σ : Fin k ⊕ Fin l ≃ Fin n :=
    ((Fintype.equivFin {i // P i}).symm.sumCongr (Fintype.equivFin {i // ¬P i}).symm).trans
      (Equiv.sumCompl P)
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) :=
    WithLp.linearEquiv 2 ℝ (Fin n → ℝ) ≪≫ₗ LinearEquiv.funCongrLeft ℝ ℝ σ ≪≫ₗ
      LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) ℝ ℝ ≪≫ₗ
        ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.prodCongr
          (WithLp.linearEquiv 2 ℝ (Fin l → ℝ)).symm)
  refine ⟨k, l, (e.symm.trans A.symm).trans L.toContinuousLinearEquiv, ?_, fun u => ?_⟩
  · have h := Fintype.card_congr σ
    simpa using h
  set v := A.symm (e.symm u) with hv
  have hu : H u u = H' (A v) (A v) := by simp [H', v]
  have h1 : ∀ i, (L v).1 i = v (σ (Sum.inl i)) := fun i => rfl
  have h2 : ∀ i, (L v).2 i = v (σ (Sum.inr i)) := fun i => rfl
  have hneg : ∀ i, w (σ (Sum.inl i)) = -1 := fun i => ((Fintype.equivFin {i // P i}).symm i).2
  have hpos : ∀ i, w (σ (Sum.inr i)) = 1 := fun i =>
    (hw _).resolve_right ((Fintype.equivFin {i // ¬P i}).symm i).2
  rw [hu, hA v, ← σ.sum_comp, Fintype.sum_sum_type]
  show _ = quad (L v)
  simp only [quad, EuclideanSpace.norm_sq_eq, h1, h2, hneg, hpos, Real.norm_eq_abs, sq_abs,
    neg_mul, one_mul, Finset.sum_neg_distrib]
  ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In a chart at `p` with values in `ℝ^k × ℝ^l`, with image `‖x‖² + ‖y‖² < ρ` and `p` at the
origin, the function is `f p + ‖y‖² - ‖x‖²`. -/
def HasQuadraticChart (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) (k l : ℕ) : Prop :=
  ∃ (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) (ρ : ℝ),
    p ∈ χ.source ∧ χ p = 0 ∧ 0 < ρ ∧ χ.target = {z | sqNorm z < ρ} ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) I ∞ χ.symm χ.target ∧
      ∀ z ∈ χ.target, f (χ.symm z) = f p + quad z

omit [FiniteDimensional ℝ E] in
/-- A chart at `p` sending it to the origin can be shrunk to a chart onto `‖x‖² + ‖y‖² < ρ` with
inverse in a given neighbourhood of `p`. -/
theorem exists_shrink {k l : ℕ}
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))} {p : M}
    (hp : p ∈ χ.source) (hp0 : χ p = 0)
    (hχ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) I ∞ χ.symm
      χ.target) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) (ρ : ℝ),
      p ∈ ψ.source ∧ ψ p = 0 ∧ 0 < ρ ∧ ψ.target = {z | sqNorm z < ρ} ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) I ∞ ψ.symm
        ψ.target ∧
      ∀ z ∈ ψ.target, z ∈ χ.target ∧ ψ.symm z = χ.symm z ∧ ψ.symm z ∈ N := by
  have h0 : (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∈ χ.target :=
    hp0 ▸ χ.map_source hp
  have hs0 : χ.symm 0 = p := by rw [← hp0, χ.left_inv hp]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds h0)
    ((χ.continuousAt_symm h0).preimage_mem_nhds (t := N) (hs0.symm ▸ hN)))
  have hcont : Continuous
      (sqNorm : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) → ℝ) := by
    unfold Handle.sqNorm
    fun_prop
  set s : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) := {z | sqNorm z < r ^ 2}
    with hsdef
  have hs : IsOpen s := isOpen_lt hcont continuous_const
  have hsub : s ⊆ ball 0 r := by
    intro z hz
    have hz' : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 := hz
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by nlinarith [norm_nonneg z.1, norm_nonneg z.2])
      (by nlinarith [norm_nonneg z.1, norm_nonneg z.2])
  have h0s : (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ∈ s := by
    simp only [s, Handle.sqNorm, mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, norm_zero]
    simpa using pow_pos hr 2
  refine ⟨(χ.symm.restrOpen s hs).symm, r ^ 2, ?_, ?_, by positivity, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · exact (χ.symm.restrOpen s hs).map_source ⟨h0, h0s⟩ |> fun h => by simpa [hs0] using h
  · exact hp0
  · show χ.target ∩ s = s
    exact inter_eq_right.2 (hsub.trans (hball.trans inter_subset_left))
  · exact hχ.mono fun x hx => hx.1
  · exact hχ'.mono inter_subset_left
  · exact ⟨hz.1, rfl, (hball (hsub hz.2)).2⟩

omit [FiniteDimensional ℝ E] in
/-- A quadratic chart only depends on the germ of the function. -/
theorem HasQuadraticChart.congr {f g : M → ℝ} {p : M} {k l : ℕ}
    (h : HasQuadraticChart I f p k l) (hg : g =ᶠ[𝓝 p] f) : HasQuadraticChart I g p k l := by
  obtain ⟨χ, ρ, hp, hp0, -, -, hsm, hsm', hf⟩ := h
  obtain ⟨ψ, ρ', h1, h2, h3, h4, h5, h6, h7⟩ := exists_shrink hp hp0 hsm hsm' hg
  refine ⟨ψ, ρ', h1, h2, h3, h4, h5, h6, fun z hz => ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := h7 z hz
  rw [show g (ψ.symm z) = f (ψ.symm z) from hz3, hz2, hf z hz1, hg.self_of_nhds]

omit [FiniteDimensional ℝ E] in
/-- Subtracting from a constant exchanges the two factors of a quadratic chart. -/
theorem HasQuadraticChart.const_sub {f : M → ℝ} {p : M} {k l : ℕ}
    (h : HasQuadraticChart I f p k l) (c : ℝ) :
    HasQuadraticChart I (fun x => c - f x) p l k := by
  obtain ⟨χ, ρ, hp, hp0, hρ, ht, hsm, hsm', hf⟩ := h
  let T := Homeomorph.prodComm (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))
  refine ⟨χ.transHomeomorph T, ρ, hp, ?_, hρ, ?_, ?_, ?_, fun z hz => ?_⟩
  · show (χ p).swap = 0
    rw [hp0]
    rfl
  · show T.symm ⁻¹' χ.target = _
    rw [ht]
    ext z
    simp [T, Handle.sqNorm, add_comm]
  · exact ((contDiff_snd.prodMk contDiff_fst).contMDiff).comp_contMDiffOn hsm
  · exact hsm'.comp ((contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn) fun z hz => hz
  · show c - f (χ.symm z.swap) = c - f p + quad z
    rw [hf z.swap hz]
    simp [Handle.quad]
    ring

section Modify

variable [IsManifold I ∞ M] [T2Space M]

/-- **The modification at one critical point, with the order of the change.**  A smooth function
with a non-degenerate critical point `p` can be changed inside a given neighbourhood of `p` which
has no other critical point, by less than `η` and by at most a given multiple of the squared
distance to `p` in the chart, so that it is quadratic in a chart at `p` and has no new critical
point. -/
theorem exists_quadratic_near_le {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : Manifold.IsNondegenerateCriticalPointB I f p) {N : Set M} (hN : IsOpen N) (hpN : p ∈ N)
    (honly : ∀ x ∈ N, Manifold.IsCriticalPoint I f x → x = p) {η : ℝ} (hη : 0 < η) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ (g : M → ℝ) (Z : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ IsClosed Z ∧ Z ⊆ N ∧
      (∀ x ∉ Z, g x = f x) ∧ (∀ x, |g x - f x| < η) ∧
      (∀ x, |g x - f x| ≤ ε₀ * ‖extChartAt I p x - extChartAt I p p‖ ^ 2) ∧ g p = f p ∧
      (∀ x, Manifold.IsCriticalPoint I g x ↔ Manifold.IsCriticalPoint I f x) ∧
      Manifold.IsNondegenerateCriticalPointB I g p ∧
      ∃ k l, k + l = Module.finrank ℝ E ∧ HasQuadraticChart I g p k l := by
  set φ := extChartAt I p with hφ
  set c := φ p with hc
  have hcp : φ.symm c = p := φ.left_inv (mem_extChartAt_source p)
  have hcU : c ∈ interior φ.target := ModelWithCorners.isInteriorPoint_iff.1 hp.1
  set G := f ∘ φ.symm with hG
  have hGs : ContDiffOn ℝ ∞ G (interior φ.target) :=
    Manifold.contDiffOn_comp_extChartAt_symm hf p
  obtain ⟨h0, hinj⟩ := (Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hf p hcU).1
    (by rw [hcp]; exact hp)
  replace h0 : fderiv ℝ G c = 0 := h0
  set Q := fderiv ℝ (fderiv ℝ G) c with hQ
  have hGat : ContDiffAt ℝ ∞ G c := hGs.contDiffAt (isOpen_interior.mem_nhds hcU)
  have hs : ∀ a b, Q a b = Q b a := (hGat.isSymmSndFDerivAt (by simp; decide)).eq
  have hQi : Function.Injective Q := LinearMap.ker_eq_bot.1 <|
    LinearMap.ker_eq_bot'.2 fun u hu => by
      by_contra hne
      obtain ⟨v, hv⟩ := hinj u hne
      exact hv (DFunLike.congr_fun hu v)
  obtain ⟨k, l, B, hkl, hB⟩ := exists_equiv_quad hs hQi
  obtain ⟨K, hK0, hK⟩ := Q.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hQi)
  have hKpos : (0 : ℝ) < K := hK0
  let q : E → ℝ := fun u => (1 / 2) * Q u u
  have hq : ∀ u, HasFDerivAt q (Q u) u := fun u => by
    have h := (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)).const_mul
      (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext b
    simp [hs b u]
    ring
  have hqs : ContDiff ℝ ∞ q := contDiff_const.mul (Q.contDiff.clm_apply contDiff_id)
  let R : E → ℝ := fun y => G c + q (y - c) - G y
  have hRs : ContDiffOn ℝ ∞ R (interior φ.target) :=
    ((contDiff_const.add (hqs.comp (contDiff_id.sub contDiff_const))).contDiffOn).sub hGs
  -- the cut-off and the bound on its derivative
  let b₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C₁, hC₁⟩ := (b₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b₀.contDiff.continuous_fderiv (n := (⊤ : ℕ∞)) (by simp))
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  set ε : ℝ := min (1 / ((K : ℝ) * (2 + 2 * C₁))) ε₀ with hε
  have hε0 : 0 < ε := lt_min (by positivity) hε₀
  have hεK : ε * (1 + 2 * C₁) * K < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (by positivity)) hKpos.le) ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  -- a small ball
  have hev : ∀ᶠ y in 𝓝 c, y ∈ interior φ.target ∧ φ.symm y ∈ N ∧
      ‖fderiv ℝ G y - Q (y - c)‖ ≤ ε * ‖y - c‖ ∧ |R y| < η := by
    have hd : HasFDerivAt (fderiv ℝ G) Q c :=
      ((hGat.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    have h := (hasFDerivAt_iff_isLittleO.1 hd).def hε0
    simp only [h0, sub_zero] at h
    refine (isOpen_interior.eventually_mem hcU).and (Eventually.and ?_ (h.and ?_))
    · exact (continuousAt_extChartAt_symm p).preimage_mem_nhds (t := N)
        (by rw [hcp]; exact hN.mem_nhds hpN)
    · exact ((hRs.continuousOn.continuousAt (isOpen_interior.mem_nhds hcU)).abs.tendsto
        ).eventually_lt_const (by simp [R, q, hη])
  obtain ⟨r₀, hr₀, hball⟩ := eventually_nhds_iff_ball.1 hev
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r < r₀ := ⟨r₀ / 3, by positivity, by linarith⟩
  have hsub : closedBall c (2 * r) ⊆ ball c r₀ := closedBall_subset_ball hr2
  have hGd : ∀ y ∈ ball c r₀, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    ((hGs.differentiableOn (by simp)).differentiableAt
      (isOpen_interior.mem_nhds (hball y hy).1)).hasFDerivAt
  have hqc : ∀ y, HasFDerivAt (fun y => q (y - c)) (Q (y - c)) y := fun y => by
    have h := HasFDerivAt.comp (g := q) y (hq (y - c)) ((hasFDerivAt_id y).sub_const c)
    simpa [Function.comp_def] using h
  have hRd : ∀ y ∈ ball c r₀, HasFDerivAt R (Q (y - c) - fderiv ℝ G y) y := fun y hy =>
    ((hqc y).const_add (G c)).sub (hGd y hy)
  have hRb : ∀ y ∈ closedBall c (2 * r), |R y| ≤ ε * ‖y - c‖ * ‖y - c‖ := by
    intro y hy
    have hss : closedBall c ‖y - c‖ ⊆ ball c r₀ :=
      (closedBall_subset_closedBall (by simpa [dist_eq_norm] using hy)).trans hsub
    have h := (convex_closedBall c ‖y - c‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := R) (C := ε * ‖y - c‖) (fun v hv => (hRd v (hss hv)).hasFDerivWithinAt)
      (fun v hv => by
        rw [norm_sub_rev]
        refine (hball v (hss hv)).2.2.1.trans ?_
        gcongr
        simpa [dist_eq_norm] using hv)
      (mem_closedBall_self (norm_nonneg _)) (y := y) (by simp [dist_eq_norm])
    simpa [R, q, Real.norm_eq_abs] using h
  let β : E → ℝ := fun y => b₀ (r⁻¹ • (y - c))
  have hβs : ContDiff ℝ ∞ β := b₀.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hnorm : ∀ y : E, ‖r⁻¹ • (y - c)‖ = r⁻¹ * ‖y - c‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hβ0 : ∀ y ∉ closedBall c (2 * r), β y = 0 := fun y hy => by
    refine b₀.zero_of_le_dist ?_
    show (2 : ℝ) ≤ dist (r⁻¹ • (y - c)) 0
    rw [dist_zero_right, hnorm, le_inv_mul_iff₀ hr]
    have h := not_le.1 fun h => hy (mem_closedBall.2 h)
    rw [dist_eq_norm] at h
    linarith
  have hβ1 : ∀ y ∈ closedBall c r, β y = 1 := fun y hy => by
    refine b₀.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm, inv_mul_le_iff₀ hr]
    simpa [dist_eq_norm, b₀] using hy
  -- the new function
  classical
  let D : M → ℝ := fun x => if x ∈ φ.source then β (φ x) * R (φ x) else 0
  set Z := φ.symm '' closedBall c (2 * r) with hZ
  have hZt : closedBall c (2 * r) ⊆ interior φ.target := fun y hy => (hball y (hsub hy)).1
  have hZc : IsClosed Z := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono (hZt.trans interior_subset))).isClosed
  have hD0 : ∀ x ∉ Z, D x = 0 := by
    intro x hx
    show ite _ _ _ = _
    split_ifs with hxs
    · rw [hβ0 _ fun h => hx ⟨φ x, h, φ.left_inv hxs⟩, zero_mul]
    · rfl
  set g : M → ℝ := fun x => f x + D x with hg
  set G' : E → ℝ := fun y => G y + β y * R y with hG'
  have hDs : ContMDiff I 𝓘(ℝ, ℝ) ∞ D := by
    intro x
    by_cases hxZ : x ∈ Z
    · obtain ⟨y, hy, rfl⟩ := hxZ
      have hyt : y ∈ φ.target := interior_subset (hZt hy)
      have hsrc : φ.symm y ∈ φ.source := φ.map_target hyt
      have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ((fun z => β z * R z) ∘ φ) (φ.symm y) := by
        refine ContMDiffAt.comp _ ?_ ((contMDiffOn_extChartAt (x := p)).contMDiffAt
          ((chartAt H p).open_source.mem_nhds (by rwa [← extChartAt_source I])))
        rw [φ.right_inv hyt]
        exact (hβs.contDiffAt.mul
          (hRs.contDiffAt (isOpen_interior.mem_nhds (hZt hy)))).contMDiffAt
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source p).mem_nhds hsrc] with z hz
      show ite _ _ _ = _
      rw [if_pos hz]
      rfl
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hZc.isOpen_compl.mem_nhds hxZ] with z hz
      exact hD0 z hz
  have hgs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := hf.add hDs
  have hgoff : ∀ x ∉ Z, g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hZc.isOpen_compl.mem_nhds hx] with z hz
    simp [g, hD0 z hz]
  have hread : ∀ y ∈ interior φ.target, g (φ.symm y) = G' y := fun y hy => by
    have hyt := interior_subset hy
    show f (φ.symm y) + ite _ _ _ = _
    rw [if_pos (φ.map_target hyt), φ.right_inv hyt]
    rfl
  have hG'd : ∀ y ∈ closedBall c (2 * r), HasFDerivAt G'
      (fderiv ℝ G y + (β y • (Q (y - c) - fderiv ℝ G y) + R y • fderiv ℝ β y)) y := fun y hy =>
    (hGd y (hsub hy)).add
      ((hβs.differentiable (by simp) y).hasFDerivAt.mul (hRd y (hsub hy)))
  have hderiv : ∀ y ∈ closedBall c (2 * r),
      fderiv ℝ (g ∘ φ.symm) y =
        fderiv ℝ G y + (β y • (Q (y - c) - fderiv ℝ G y) + R y • fderiv ℝ β y) := fun y hy => by
    rw [(eventuallyEq_of_mem (f := g ∘ φ.symm) (isOpen_interior.mem_nhds (hZt hy))
      (fun z hz => hread z hz)).fderiv_eq, (hG'd y hy).fderiv]
  -- no new critical point
  have hβd : ∀ y, ‖fderiv ℝ β y‖ ≤ C₁ * r⁻¹ := fun y => by
    have h1 : HasFDerivAt β ((fderiv ℝ b₀ (r⁻¹ • (y - c))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
      (b₀.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) _).hasFDerivAt.comp y
        (((hasFDerivAt_id y).sub_const c).const_smul r⁻¹)
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    · exact hC₁ _
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
  have hnocrit : ∀ y ∈ closedBall c (2 * r), fderiv ℝ (g ∘ φ.symm) y = 0 → y = c := by
    intro y hy hzero
    rw [hderiv y hy] at hzero
    by_contra hne
    have hu : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hu2 : ‖y - c‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
    have hQu : Q (y - c) = (1 - β y) • (Q (y - c) - fderiv ℝ G y) - R y • fderiv ℝ β y := by
      ext v
      have h := DFunLike.congr_fun hzero v
      simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul] at h ⊢
      linarith
    have hb : ‖Q (y - c)‖ ≤ ε * (1 + 2 * C₁) * ‖y - c‖ := by
      rw [hQu]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc _ ≤ 1 * (ε * ‖y - c‖) + ε * ‖y - c‖ * ‖y - c‖ * (C₁ * r⁻¹) := by
            refine add_le_add (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
              (mul_le_mul (hRb y hy) (hβd y) (norm_nonneg _) (by positivity))
            · exact abs_le.2 ⟨by linarith [b₀.le_one (x := r⁻¹ • (y - c))],
                by linarith [b₀.nonneg (x := r⁻¹ • (y - c))]⟩
            · rw [norm_sub_rev]
              exact (hball y (hsub hy)).2.2.1
        _ ≤ 1 * (ε * ‖y - c‖) + ε * ‖y - c‖ * (2 * r) * (C₁ * r⁻¹) := by gcongr
        _ = ε * (1 + 2 * C₁) * ‖y - c‖ := by field_simp
    have hlow : ‖y - c‖ ≤ K * ‖Q (y - c)‖ := by
      simpa [dist_eq_norm] using hK.le_mul_dist (y - c) 0
    have h1 : ‖y - c‖ ≤ K * (ε * (1 + 2 * C₁) * ‖y - c‖) :=
      hlow.trans (mul_le_mul_of_nonneg_left hb hKpos.le)
    nlinarith
  have hcball : c ∈ closedBall c (2 * r) := mem_closedBall_self (by positivity)
  have hgp0 : fderiv ℝ (g ∘ φ.symm) c = 0 := by
    rw [hderiv c hcball]
    simp [R, q, h0]
  have hcrit : ∀ x, Manifold.IsCriticalPoint I g x ↔ Manifold.IsCriticalPoint I f x := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨y, hy, rfl⟩ := hx
      constructor
      · intro hgc
        rw [Manifold.isCriticalPoint_extChartAt_symm_iff hgs p (hZt hy)] at hgc
        rw [hnocrit y hy hgc, hcp]
        exact hp.2.1
      · intro hfc
        have hyp := honly _ (hball y (hsub hy)).2.1 hfc
        have hyc : y = c := by rw [hc, ← hyp, φ.right_inv (interior_subset (hZt hy))]
        rw [hyc]
        exact (Manifold.isCriticalPoint_extChartAt_symm_iff hgs p hcU).2 hgp0
    · simpa using Manifold.isCriticalPoint_congr_add_const (I := I) (c := 0)
        ((hgoff x hx).mono fun z hz => by simpa using hz)
  -- the form near `p`
  have hquad : ∀ y ∈ closedBall c r, g (φ.symm y) = f p + q (y - c) := fun y hy => by
    have hy2 : y ∈ closedBall c (2 * r) := closedBall_subset_closedBall (by linarith) hy
    rw [hread y (hZt hy2)]
    show G y + β y * R y = _
    rw [hβ1 y hy, one_mul]
    show G y + (G c + q (y - c) - G y) = _
    rw [show G c = f p by simp [G, hcp]]
    ring
  have hgp : g p = f p := by simpa [hcp, q] using hquad c (mem_closedBall_self hr.le)
  refine ⟨g, Z, hgs, hZc, fun x ⟨y, hy, hyx⟩ => hyx ▸ (hball y (hsub hy)).2.1,
    fun x hx => (hgoff x hx).self_of_nhds, fun x => ?_, fun x => ?_, hgp, hcrit, ?_, k, l, hkl, ?_⟩
  · show |f x + D x - f x| < η
    rw [add_sub_cancel_left]
    by_cases hx : x ∈ Z
    · obtain ⟨y, hy, rfl⟩ := hx
      have hyt := interior_subset (hZt hy)
      show |ite _ _ _| < η
      rw [if_pos (φ.map_target hyt), φ.right_inv hyt, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans_lt (hball y (hsub hy)).2.2.2
      exact abs_le.2 ⟨by linarith [b₀.nonneg (x := r⁻¹ • (y - c))], b₀.le_one⟩
    · rw [hD0 x hx, abs_zero]
      exact hη
  · show |f x + D x - f x| ≤ _
    rw [add_sub_cancel_left]
    by_cases hx : x ∈ Z
    · obtain ⟨y, hy, rfl⟩ := hx
      have hyt := interior_subset (hZt hy)
      rw [φ.right_inv hyt]
      show |ite _ _ _| ≤ _
      rw [if_pos (φ.map_target hyt), φ.right_inv hyt, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((hRb y hy).trans ?_)
      · exact abs_le.2 ⟨by linarith [b₀.nonneg (x := r⁻¹ • (y - c))], b₀.le_one⟩
      · rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    · rw [hD0 x hx, abs_zero]
      positivity
  · rw [← hcp, Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hgs p hcU]
    refine ⟨hgp0, fun u hu => ?_⟩
    have h1 : fderiv ℝ (g ∘ φ.symm) =ᶠ[𝓝 c] fun y => Q (y - c) := by
      filter_upwards [ball_mem_nhds c hr] with y hy
      rw [(eventuallyEq_of_mem (f := g ∘ φ.symm) (isOpen_ball.mem_nhds hy)
        (fun z hz => hquad z (ball_subset_closedBall hz))).fderiv_eq]
      exact ((hqc y).const_add (f p)).fderiv
    obtain ⟨v, hv⟩ := hinj u hu
    refine ⟨v, ?_⟩
    have h2 : HasFDerivAt (fun y => Q (y - c)) Q c :=
      (Q.hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)).congr_fderiv (by ext; simp)
    rwa [h1.fderiv_eq, h2.fderiv]
  · let T : E ≃ₜ EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) :=
      (Homeomorph.subRight c).trans B.toHomeomorph
    let χ₀ := (Manifold.extChartAtSymmPartialDiffeomorph (I := I) p).symm.toOpenPartialHomeomorph
    have hsm : ContMDiffOn I 𝓘(ℝ, E) ∞ χ₀ χ₀.source :=
      (Manifold.extChartAtSymmPartialDiffeomorph (I := I) p).symm.contMDiffOn
    have hsm' : ContMDiffOn 𝓘(ℝ, E) I ∞ χ₀.symm χ₀.target :=
      (Manifold.extChartAtSymmPartialDiffeomorph (I := I) p).contMDiffOn
    have hT : ContDiff ℝ ∞ T := B.contDiff.comp (contDiff_id.sub contDiff_const)
    have hT' : ContDiff ℝ ∞ T.symm := B.symm.contDiff.add contDiff_const
    have hps : p ∈ (χ₀.transHomeomorph T).source :=
      ⟨mem_extChartAt_source p, hcU⟩
    obtain ⟨ψ, ρ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_shrink (I := I) hps
      (show B (φ p - c) = 0 by simp [hc]) (hT.contMDiff.comp_contMDiffOn hsm)
      (hsm'.comp hT'.contMDiff.contMDiffOn fun z hz => hz)
      (show φ.source ∩ φ ⁻¹' ball c r ∈ 𝓝 p from
        ((continuousOn_extChartAt (I := I) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
          isOpen_ball).mem_nhds ⟨mem_extChartAt_source p, mem_ball_self hr⟩)
    refine ⟨ψ, ρ, h1, h2, h3, h4, h5, h6, fun z hz => ?_⟩
    obtain ⟨hz1, hz2, -, hz3⟩ := h7 z hz
    have hzt : T.symm z ∈ φ.target := interior_subset hz1.2
    have hzc : φ (ψ.symm z) = T.symm z := by
      rw [hz2]
      exact φ.right_inv hzt
    rw [mem_preimage, hzc] at hz3
    rw [hgp, hz2]
    show g (φ.symm (T.symm z)) = _
    rw [hquad _ (ball_subset_closedBall hz3)]
    show f p + (1 / 2) * Q (T.symm z - c) (T.symm z - c) = _
    rw [hB, show B (T.symm z - c) = T (T.symm z) from rfl, T.apply_symm_apply]

/-- **The modification at one critical point.**  A smooth function with a non-degenerate critical
point `p` can be changed inside a given neighbourhood of `p` which has no other critical point,
by less than `η`, so that it is quadratic in a chart at `p` and has no new critical point. -/
theorem exists_quadratic_near {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : Manifold.IsNondegenerateCriticalPointB I f p) {N : Set M} (hN : IsOpen N) (hpN : p ∈ N)
    (honly : ∀ x ∈ N, Manifold.IsCriticalPoint I f x → x = p) {η : ℝ} (hη : 0 < η) :
    ∃ (g : M → ℝ) (Z : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ IsClosed Z ∧ Z ⊆ N ∧
      (∀ x ∉ Z, g x = f x) ∧ (∀ x, |g x - f x| < η) ∧ g p = f p ∧
      (∀ x, Manifold.IsCriticalPoint I g x ↔ Manifold.IsCriticalPoint I f x) ∧
      Manifold.IsNondegenerateCriticalPointB I g p ∧
      ∃ k l, k + l = Module.finrank ℝ E ∧ HasQuadraticChart I g p k l :=
  let ⟨g, Z, h₁, h₂, h₃, h₄, h₅, _, h₆⟩ := exists_quadratic_near_le hf hp hN hpN honly hη one_pos
  ⟨g, Z, h₁, h₂, h₃, h₄, h₅, h₆⟩

end Modify

/-- **A Morse function made quadratic.**  A Morse function on a bordism can be changed, without
changing its critical points or critical values, into one which near each of them is
`f p + ‖y‖² - ‖x‖²` in a chart with values in `ℝ^k × ℝ^l`, `k + l = m + 1`. -/
theorem IsMorseFunctionOn.exists_quadratic {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseFunctionOn W f a b) :
    ∃ g : W.carrier → ℝ, IsMorseFunctionOn W g a b ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x ↔
        Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → g x = f x ∧
        ∃ k l, k + l = m + 1 ∧ HasQuadraticChart (𝓡∂ (m + 1)) g x k l := by
  classical
  suffices key : ∀ P : Finset W.carrier,
      (∀ p ∈ P, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f p) →
      ∃ g : W.carrier → ℝ, IsMorseFunctionOn W g a b ∧
        (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x ↔
          Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) ∧
        (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → g x = f x) ∧
        ∀ x ∈ P, ∃ k l, k + l = m + 1 ∧ HasQuadraticChart (𝓡∂ (m + 1)) g x k l by
    obtain ⟨g, hg, hc, hv, hq⟩ := key h.finite_criticalPoints.toFinset (fun p hp => by
      simpa using hp)
    exact ⟨g, hg, hc, fun x hx => ⟨hv x hx, hq x (by simpa using hx)⟩⟩
  intro P
  induction P using Finset.induction_on with
  | empty => exact fun _ => ⟨f, h, fun _ => Iff.rfl, fun _ _ => rfl, by simp⟩
  | insert p P hpP ih =>
    intro hP
    obtain ⟨g, hg, hgc, hgv, hgq⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hpg := (hgc p).2 (hP p (Finset.mem_insert_self _ _))
    have hIoo := hg.mem_Ioo p fun hb => ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
      (I := 𝓡∂ (m + 1)) p).1 (hg.isInteriorPoint hpg)) hb
    obtain ⟨η, hη, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ a + 2 * η < g p ∧ g p < b - 2 * η :=
      ⟨min (g p - a) (b - g p) / 3, by
        have := sub_pos.2 hIoo.1; have := sub_pos.2 hIoo.2; positivity,
        by linarith [min_le_left (g p - a) (b - g p), sub_pos.2 hIoo.1],
        by linarith [min_le_right (g p - a) (b - g p), sub_pos.2 hIoo.2]⟩
    set C := {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x} \ {p} with hC
    have hN : IsOpen (g ⁻¹' Ioo (a + 2 * η) (b - 2 * η) ∩ Cᶜ) :=
      (isOpen_Ioo.preimage hg.contMDiff.continuous).inter
        (hg.finite_criticalPoints.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨g', Z, hg's, hZc, hZN, hoff, hclose, hg'p, hg'c, hg'nd, hq⟩ :=
      exists_quadratic_near hg.contMDiff (hg.nondegenerate p hpg) hN
        ⟨⟨hηa, hηb⟩, fun hc => hc.2 rfl⟩
        (fun x hx hxc => by_contra fun hne => hx.2 ⟨hxc, hne⟩) hη
    have hgerm : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x → x ≠ p → g' =ᶠ[𝓝 x] g := by
      intro x hx hne
      filter_upwards [hZc.isOpen_compl.mem_nhds fun hxZ => (hZN hxZ).2 ⟨hx, hne⟩] with z hz
      exact hoff z hz
    refine ⟨g', ⟨hg's, hg.lt, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩,
      fun x => (hg'c x).trans (hgc x), fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨ε, hε, he⟩ := hg.inCollar
      refine ⟨min ε η, lt_min hε hη, fun q hq => ?_⟩
      have h1 := he q (hq.trans_le (min_le_left _ _))
      rw [hoff _ fun hZ => by linarith [(hZN hZ).1.1, hq.trans_le (min_le_right ε η)], h1]
    · obtain ⟨ε, hε, he⟩ := hg.outCollar
      refine ⟨min ε η, lt_min hε hη, fun q hq => ?_⟩
      have h1 := he q (hq.trans_le (min_le_left _ _))
      rw [hoff _ fun hZ => by linarith [(hZN hZ).1.2, hq.trans_le (min_le_right ε η)], h1]
    · by_cases hxZ : x ∈ Z
      · obtain ⟨h1, h2⟩ := (hZN hxZ).1
        obtain ⟨h3, h4⟩ := abs_lt.1 (hclose x)
        exact ⟨by linarith, by linarith⟩
      · rw [hoff x hxZ]
        exact hg.mem_Ioo x hx
    · by_cases hne : x = p
      · exact hne ▸ hg'nd
      · have hxg := (hg'c x).1 hx
        exact (Manifold.isNondegenerateCriticalPoint_congr_add_const (c := 0)
          (hg.isInteriorPoint hxg) ((hg.contMDiff x).of_le (by decide))
          ((hgerm x hxg hne).mono fun z hz => by simpa using hz)).2 (hg.nondegenerate x hxg)
    · by_cases hne : x = p
      · rw [hne, hg'p, hgv p (hne ▸ hx)]
      · rw [(hgerm x ((hgc x).2 hx) hne).self_of_nhds, hgv x hx]
    · rcases Finset.mem_insert.1 hx with rfl | hxP
      · obtain ⟨k, l, hkl, hch⟩ := hq
        exact ⟨k, l, by simpa using hkl, hch⟩
      · obtain ⟨k, l, hkl, hch⟩ := hgq x hxP
        exact ⟨k, l, hkl, hch.congr (hgerm x ((hgc x).2 (hP x hx)) fun e => hpP (e ▸ hxP))⟩

end BordismPresentation
