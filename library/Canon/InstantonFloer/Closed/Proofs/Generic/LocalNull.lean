/-
Degenerate critical points near a critical point occur for a null set of parameters.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.NullImage
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SupInterpolation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Degenerate critical points near a critical point

Let `α` be critical for `π₀` and let finitely many perturbations pair non-degenerately with the
kernel of the Hessian at `α`.  The critical connections of the perturbations `π + ∑ sᵢ ηᵢ` in the
slice at `α` are Lipschitz functions of the component in the kernel and of the parameters left
free, and at a degenerate one a non-zero linear form kills the increments of the parameters to
first order.  So the parameters with a degenerate one are null.

## Main results

* `FarTopology.InstantonClosed.hessian_snd_eq_zero`: the kernel at a critical point splits.
* `FarTopology.InstantonClosed.exists_abs_inner_increment_le`: two critical points nearby.
* `FarTopology.InstantonClosed.exists_null_degenerate`: the null set.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed Asymptotics
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Differences of connections are connections. -/
theorem isConnection_sub {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) :
    IsConnection (A - B) := by
  simpa [sub_eq_add_neg] using hA.add (hB.smul (-1))

omit [T2Space M] [CompactSpace M] in
/-- The inner product of two fields of forms. -/
theorem inner_formField_formField [CompactSpace M] {b c : Form M} (hb : IsConnection b)
    (hc : IsConnection c) : ⟪formField e b hb, formField e c hc⟫ = l2Inner e b c := by
  rw [inner_formField, toPair_formField]

/-- **The kernel at a critical point splits**: the form part of a pair in the kernel of the
Hessian is itself in the kernel. -/
theorem hessian_snd_eq_zero (π : P.Element) {A : Form M} (hA : A ∈ criticalSet P π) {u : Pair M}
    (hu : IsSmoothPair u) (h : hessian P π A u = 0) : hessian P π A (0, u.2) = 0 := by
  obtain ⟨γ, b⟩ := u
  obtain ⟨hγ, hγre, hb⟩ := hu
  obtain ⟨hAc, hAV⟩ := hA
  have hp : IsSmoothPair (γ, (0 : Form M)) :=
    ⟨hγ, hγre, fun _ => ⟨contMDiff_const, fun _ => by simp⟩⟩
  have hq : IsSmoothPair ((0 : M → ℍ[ℝ]), b) := ⟨contMDiff_const, fun _ => by simp, hb⟩
  set p : Form M := covDeriv e A γ
  have hL : hessian P π A (γ, 0) = (0, p) := by
    have hg : P.gradientDeriv π A 0 = 0 := by
      funext a x
      simp [PerturbationFamily.gradientDeriv]
    have hz : ∀ i (x : M), e.deriv i (0 : M → ℍ[ℝ]) x = 0 := fun i x => deriv_const' e i 0 x
    simp only [hessian, extendedHessian, hg, Prod.mk_add_mk, add_zero]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [covAdjoint, starCovCurl, p, hz, Ring.lie_def]
  have hpc : IsConnection p := by
    have h0 := (isSmoothPair_hessian P π hAc hp).2.2
    rwa [hL] at h0
  have hadd : hessian P π A (γ, b) = (0, p) + hessian P π A (0, b) := by
    rw [← hL, ← hessian_add P π hAc hp hq]
    simp
  rw [hadd] at h
  suffices hp0 : p = 0 by simpa [hp0, Prod.mk_zero_zero] using h
  set Lb := hessianEnd P π hAc (formField e b hb)
  have hLb : toPair Lb = hessian P π A (0, b) := by
    rw [toPair_hessianEnd, toPair_formField]
  have hq' : IsConnection (fun a x => ⁅b a x, γ x⁆) := fun a =>
    ⟨by
      simp only [Ring.lie_def]
      exact (contDiff_mul.comp_contMDiff ((hb a).1.prodMk_space hγ)).sub
        (contDiff_mul.comp_contMDiff (hγ.prodMk_space (hb a).1)),
      fun x => by simp [Ring.lie_def]; ring⟩
  set w := formField e p hpc
  set w' := formField e _ hq'
  obtain ⟨C, hC0, hC⟩ := exists_abs_inner_vectorField_sub_le P
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  set c := C * (1 + ‖π‖) * R * ‖formField e b hb‖
  have hF0 : formField e _ (isConnection_vectorField P π hAc) = 0 :=
    toPair_injective <| by rw [toPair_formField, map_zero, hAV]; rfl
  have hV : ∀ s : ℝ, 0 < s → ∀ z : PairFields e, (toPair z).1 = 0 →
      |⟪formField e _ (isConnection_vectorField P π (hAc.add (hb.smul s))), z⟫ - s * ⟪Lb, z⟫| ≤
        c * ‖z‖ * s ^ 2 := fun s hs z hz => by
    have hsb : ∀ j x, ‖(s • b) j x‖ ≤ s * R := fun j x => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (hbR j x) hs.le
    have hf : formField e (s • b) (hb.smul s) = s • formField e b hb :=
      toPair_injective <| by simp [toPair_formField]
    have h0 := hC π hAc (hb.smul s) (s * R) (by positivity) hsb z hz
    rw [hF0, inner_zero_left, sub_zero, hf, map_smul, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hs.le] at h0
    exact h0.trans_eq (by simp only [c]; ring)
  have horth : ∀ s : ℝ,
      ⟪formField e _ (isConnection_vectorField P π (hAc.add (hb.smul s))), w⟫ +
        s * ⟪formField e _ (isConnection_vectorField P π (hAc.add (hb.smul s))), w'⟫ = 0 :=
    fun s => by
    set V := vectorField P π (A + s • b) with hVdef
    have hVc : IsConnection V := isConnection_vectorField P π (hAc.add (hb.smul s))
    rw [inner_formField_formField, inner_formField_formField,
      ← l2Inner_vectorField_covDeriv P π (hAc.add (hb.smul s)) hγ hγre]
    simp only [l2Inner, ← integral_const_mul, ← hVdef]
    rw [← integral_add (integrable_inner_forms e (fun a => (hVc a).1.continuous)
      fun a => (hpc a).1.continuous) ((integrable_inner_forms e (fun a => (hVc a).1.continuous)
      fun a => (hq' a).1.continuous).const_mul s)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← real_inner_smul_right, ← inner_add_right]
    refine Finset.sum_congr rfl fun a _ => congrArg (⟪V a x, ·⟫) ?_
    simp only [p, covDeriv, Pi.add_apply, Pi.smul_apply, Ring.lie_def, smul_sub, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  set D := c * ‖w‖ + |⟪Lb, w'⟫| + c * ‖w'‖
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ 1 → |⟪Lb, w⟫| ≤ s * D := fun s hs hs1 => by
    have h1 := abs_le.1 (hV s hs w (by simp [w, toPair_formField]))
    have h2 := abs_le.1 (hV s hs w' (by simp [w', toPair_formField]))
    have h3 := horth s
    set X := ⟪formField e _ (isConnection_vectorField P π (hAc.add (hb.smul s))), w⟫
    set Y := ⟪formField e _ (isConnection_vectorField P π (hAc.add (hb.smul s))), w'⟫
    set Z := ⟪Lb, w'⟫
    have hc0 : 0 ≤ c * ‖w'‖ := by positivity
    have hY : |Y| ≤ s * (|Z| + c * ‖w'‖) := abs_le.2 ⟨by
      nlinarith [neg_abs_le Z, mul_le_mul_of_nonneg_left hs1 (mul_nonneg hc0 hs.le)], by
      nlinarith [le_abs_self Z, mul_le_mul_of_nonneg_left hs1 (mul_nonneg hc0 hs.le)]⟩
    have hXabs : |X| ≤ s * (s * (|Z| + c * ‖w'‖)) := by
      rw [show X = -(s * Y) by linarith, abs_neg, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left hY hs.le
    refine le_of_mul_le_mul_left (a := s) ?_ hs
    calc s * |⟪Lb, w⟫| = |X - (X - s * ⟪Lb, w⟫)| := by
          rw [sub_sub_cancel, abs_mul, abs_of_pos hs]
      _ ≤ |X| + |X - s * ⟪Lb, w⟫| := abs_sub _ _
      _ ≤ s * (s * (|Z| + c * ‖w'‖)) + c * ‖w‖ * s ^ 2 :=
          add_le_add hXabs (abs_le.2 ⟨h1.1, h1.2⟩)
      _ = s * (s * D) := by simp only [D, Z]; ring
  have h2 : (hessian P π A (0, b)).2 = -p := by
    have h' := congrArg Prod.snd h
    exact eq_neg_of_add_eq_zero_right h'
  have hpair : ⟪Lb, w⟫ = -‖w‖ ^ 2 := by
    rw [inner_eq_inner_formField_snd Lb (w := w) (by simp [w, toPair_formField]),
      show formField e (toPair Lb).2 (isSmoothPair_toPair Lb).2.2 = -w from
        toPair_injective (by simp [w, toPair_formField, hLb, h2]),
      inner_neg_left, real_inner_self_eq_norm_sq]
  have hzero : ⟪Lb, w⟫ = 0 := by
    refine abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun s => s * D) ?_ ?_)
    · exact ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      exact hsmall s hs.1 hs.2
  have hw : w = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg w, hpair, hzero])
  simpa [w, toPair_formField] using congrArg (fun u => (toPair u).2) hw

/-- **Two critical points nearby**: the Hessian at the first applied to the difference cancels the
change of the perturbation, up to products of small quantities. -/
theorem exists_abs_inner_increment_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π η : P.Element) {A A' : Form M}
    (hA : A ∈ criticalSet P π) (hA' : A' ∈ criticalSet P (π + η)) (R : ℝ), 0 < R →
      (∀ j x, ‖(A' - A) j x‖ ≤ R) → ∀ w : PairFields e, (toPair w).1 = 0 →
        |⟪hessianEnd P π hA.1 (formField e _ (isConnection_sub hA'.1 hA.1)), w⟫ +
            ⟪gradientField P hA.1 η, w⟫| ≤
          C * ((1 + ‖π‖) * R + ‖η‖) * ‖formField e _ (isConnection_sub hA'.1 hA.1)‖ * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_inner_vectorField_sub_le P
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientField_sub_le P
  refine ⟨C + K, by positivity, fun π η A A' hA hA' R hR hbd w hw => ?_⟩
  obtain ⟨hAc, hAV⟩ := hA
  obtain ⟨hA'c, hA'V⟩ := hA'
  set a := A' - A
  have ha : IsConnection a := isConnection_sub hA'c hAc
  have heq : A + a = A' := add_sub_cancel A A'
  have h1 := hC π hAc ha R hR hbd w hw
  have hF0 : formField e _ (isConnection_vectorField P π hAc) = 0 :=
    toPair_injective <| by rw [toPair_formField, map_zero, hAV]; rfl
  have hF1 : formField e _ (isConnection_vectorField P π (hAc.add ha)) =
      -gradientField P hA'c η := toPair_injective <| by
    rw [map_neg, gradientField]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, toPair_formField, heq, Prod.neg_mk, neg_zero]
    refine Prod.ext rfl (eq_neg_of_add_eq_zero_left ?_)
    rw [← hA'V, vectorField, vectorField, gradient_add_element P π η hA'c, add_assoc]
  rw [hF0, hF1, inner_zero_left, sub_zero, inner_neg_left, ← neg_add', abs_neg] at h1
  have h2 : |⟪gradientField P hA'c η, w⟫ - ⟪gradientField P hAc η, w⟫| ≤
      K * ‖η‖ * ‖formField e a ha‖ * ‖w‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hK η hA'c hAc ha) (norm_nonneg _))
  set X := ⟪hessianEnd P π hAc (formField e a ha), w⟫
  set G := ⟪gradientField P hAc η, w⟫
  set G' := ⟪gradientField P hA'c η, w⟫
  change |X + G| ≤ _
  calc |X + G| = |(G' + X) - (G' - G)| := by ring_nf
    _ ≤ |G' + X| + |G' - G| := abs_sub _ _
    _ ≤ C * (1 + ‖π‖) * R * ‖formField e a ha‖ * ‖w‖ + K * ‖η‖ * ‖formField e a ha‖ * ‖w‖ :=
        add_le_add h1 h2
    _ ≤ _ := by
        have : 0 ≤ ‖formField e a ha‖ * ‖w‖ := by positivity
        nlinarith [mul_nonneg (mul_nonneg hK0 (mul_nonneg (by positivity : 0 ≤ 1 + ‖π‖) hR.le)) this,
          mul_nonneg (mul_nonneg hC0 (norm_nonneg η)) this]

/-- The norm of a linear map on a finite-dimensional space bounds it. -/
theorem exists_norm_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖G x‖ ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap G‖, norm_nonneg _,
    (LinearMap.toContinuousLinearMap G).le_opNorm⟩

/-- A linear map on a finite-dimensional inner product space is bounded below orthogonally to its
kernel. -/
theorem exists_norm_le_of_mem_ker_orthogonal {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →ₗ[ℝ] F) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ (LinearMap.ker G)ᗮ, ‖x‖ ≤ B * ‖G x‖ := by
  obtain ⟨B, -, hB⟩ := LinearMap.exists_antilipschitzWith (G.domRestrict (LinearMap.ker G)ᗮ)
    (LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext
      ((Submodule.disjoint_def.1 (LinearMap.ker G).orthogonal_disjoint) _ hx x.2))
  refine ⟨max B 1, le_max_right _ _, fun x hx => (hB.le_mul_norm (map_zero _) ⟨x, hx⟩).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

section Abstract

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W D : Submodule ℝ S} [FiniteDimensional ℝ W]
  {L : End ℝ S} {G₀ : E →ₗ[ℝ] S} {m : ℝ}

/-- A symmetric operator bounded below off a finite-dimensional part of its kernel, with
parameters pairing non-degenerately with that part: the component in it and the parameters left
free are coordinates, and they bound the rest as soon as the equations are nearly solved. -/
theorem exists_coordinates_of_bounded_below (hL : L.IsSymmetric) (hWker : ∀ z ∈ W, L z = 0)
    (hWD : W ≤ D) (hm : 0 < m)
    (hbelow : ∀ u ∈ D, (∀ z ∈ W, ⟪z, u⟫ = 0) → m * ‖u‖ ≤ ‖L u‖)
    (hpair : ∀ z ∈ W, (∀ s, ⟪G₀ s, z⟫ = 0) → z = 0) :
    ∃ (Φ : S × E →ₗ[ℝ] E) (C : ℝ), 0 ≤ C ∧ (∀ u s, ‖Φ (u, s)‖ ≤ C * (‖u‖ + ‖s‖)) ∧
      (∀ u ∈ D, ∀ (s : E) (ε : ℝ), 0 ≤ ε → L u ∈ D →
        (∀ w ∈ D, |⟪L u, w⟫ + ⟪G₀ s, w⟫| ≤ ε * ‖w‖) → ‖u‖ + ‖s‖ ≤ C * (‖Φ (u, s)‖ + ε)) ∧
      ∀ z ∈ D, ∀ ε : ℝ, 0 ≤ ε → ‖L z‖ ≤ ε * ‖z‖ →
        (∀ s, |⟪G₀ s, z⟫| ≤ ε * ‖s‖ * ‖z‖) → ‖z‖ ≤ C * ε * ‖z‖ := by
  set pW : S →L[ℝ] W := W.orthogonalProjectionOnto
  set G : E →ₗ[ℝ] W := (pW : S →ₗ[ℝ] W) ∘ₗ G₀
  have hG : ∀ (x : S) (z : W), ⟪(pW x : S), (z : S)⟫ = ⟪x, (z : S)⟫ := fun x z => by
    have h := W.starProjection_inner_eq_zero x z z.2
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have horth : ∀ u : S, ∀ z ∈ W, ⟪z, u - pW u⟫ = 0 := fun u z hz =>
    Submodule.inner_right_of_mem_orthogonal hz (W.sub_starProjection_mem_orthogonal u)
  have hLr : ∀ u : S, L (u - pW u) = L u := fun u => by
    rw [map_sub, hWker _ (pW u).2, sub_zero]
  have hsurj : Function.Surjective G := by
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro z hz
    refine Subtype.ext (hpair _ z.2 fun s => ?_)
    rw [← hG]
    exact hz _ (LinearMap.mem_range_self G s)
  set T := LinearMap.ker G
  set pT : E →L[ℝ] T := T.orthogonalProjectionOnto
  have hdim : finrank ℝ (W × T) = finrank ℝ E := by
    rw [Module.finrank_prod, ← LinearMap.finrank_range_add_finrank_ker G,
      LinearMap.range_eq_top.2 hsurj, finrank_top]
  set χ : (W × T) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨B, hB1, hB⟩ := exists_norm_le_of_mem_ker_orthogonal G
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_le_mul G₀
  obtain ⟨c₁, hc₁, hχ⟩ := exists_norm_le_mul (χ : (W × T) →ₗ[ℝ] E)
  obtain ⟨c₂, hc₂, hχ'⟩ := exists_norm_le_mul (χ.symm : E →ₗ[ℝ] W × T)
  have hGorth : ∀ s : E, G (s - pT s) = G s := fun s => by
    rw [map_sub, LinearMap.mem_ker.1 (pT s).2, sub_zero]
  set C₁ := (1 + 2 * c₂) * ((1 + Cg) / m + 1) * (2 * B + 1)
  set C₂ := B + Cg * B / m + 1 / m
  refine ⟨(χ : (W × T) →ₗ[ℝ] E) ∘ₗ ((pW : S →ₗ[ℝ] W).prodMap (pT : E →ₗ[ℝ] T)),
    c₁ + C₁ + C₂, by positivity, fun u s => ?_, fun u hu s ε hε hLu h => ?_,
    fun z hz ε hε hLz h => ?_⟩
  · refine (hχ (pW u, pT s)).trans ((mul_le_mul_of_nonneg_left (b := ‖(pW u, pT s)‖)
      (c := ‖u‖ + ‖s‖) ?_ hc₁).trans ?_)
    · rw [Prod.norm_def]
      exact max_le ((W.norm_orthogonalProjectionOnto_apply_le u).trans
        (le_add_of_nonneg_right (norm_nonneg s)))
        ((T.norm_orthogonalProjectionOnto_apply_le s).trans
          (le_add_of_nonneg_left (norm_nonneg u)))
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ C₁ + C₂ := by positivity
      linarith
  · have hGs : ‖G s‖ ≤ ε := by
      have h1 := h _ (hWD (G s).2)
      rw [hL, hWker _ (G s).2, inner_zero_right, zero_add, ← hG] at h1
      rw [show (pW (G₀ s) : S) = (G s : S) from rfl, real_inner_self_eq_norm_sq,
        abs_of_nonneg (sq_nonneg _), sq] at h1
      rcases (norm_nonneg (G s)).eq_or_lt with h0 | h0
      · rw [← h0]; exact hε
      · exact le_of_mul_le_mul_right h1 h0
    set X := ‖χ (pW u, pT s)‖
    change _ ≤ _ * (X + ε)
    have hp : ‖((pW u, pT s) : W × T)‖ ≤ c₂ * X :=
      (congrArg (‖·‖) (χ.symm_apply_apply (pW u, pT s))).ge.trans (hχ' _)
    rw [Prod.norm_def, max_le_iff] at hp
    have hs : ‖s‖ ≤ c₂ * X + B * ε :=
      calc ‖s‖ = ‖(pT s : E) + (s - pT s)‖ := by rw [add_sub_cancel]
        _ ≤ ‖pT s‖ + ‖s - (pT s : E)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hp.2 ((hB _ (T.sub_starProjection_mem_orthogonal s)).trans
          (mul_le_mul_of_nonneg_left ((hGorth s).symm ▸ hGs) (by linarith)))
    have hr : m * ‖u - pW u‖ ≤ ε + Cg * ‖s‖ := by
      have hb := hbelow _ (D.sub_mem hu (hWD (pW u).2)) (horth u)
      rw [hLr] at hb
      refine hb.trans ?_
      have h1 := (abs_le.1 (h (L u) hLu)).2
      rw [real_inner_self_eq_norm_sq] at h1
      have h2 := (abs_le.1 ((abs_real_inner_le_norm (G₀ s) (L u)).trans
        (mul_le_mul_of_nonneg_right (hCg s) (norm_nonneg _)))).1
      rcases (norm_nonneg (L u)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_right (by nlinarith) h0
    have hu' : ‖u‖ ≤ c₂ * X + (ε + Cg * ‖s‖) / m :=
      calc ‖u‖ = ‖(pW u : S) + (u - pW u)‖ := by rw [add_sub_cancel]
        _ ≤ ‖pW u‖ + ‖u - (pW u : S)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hp.1 (by rw [le_div_iff₀ hm]; linarith)
    set q := (1 + Cg) / m
    have hq : 0 ≤ q := by positivity
    have h3 : (ε + Cg * ‖s‖) / m ≤ q * (ε + ‖s‖) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg s]) hm.le
    have hX : 0 ≤ X := norm_nonneg _
    have h4 : ε + ‖s‖ ≤ (1 + 2 * c₂) * (2 * B + 1) * (X + ε) := by
      nlinarith [mul_nonneg hc₂ hX, mul_nonneg hc₂ hε, mul_nonneg (mul_nonneg hc₂ hX)
        (show 0 ≤ B by linarith), mul_nonneg (mul_nonneg hc₂ hε) (show 0 ≤ B by linarith),
        mul_nonneg hX (show 0 ≤ B by linarith)]
    have h5 : c₂ * X + (c₂ * X + B * ε) ≤ (1 + 2 * c₂) * (2 * B + 1) * (X + ε) := by
      nlinarith [mul_nonneg hc₂ hX, mul_nonneg hc₂ hε, mul_nonneg (mul_nonneg hc₂ hX)
        (show 0 ≤ B by linarith), mul_nonneg (mul_nonneg hc₂ hε) (show 0 ≤ B by linarith),
        mul_nonneg hX (show 0 ≤ B by linarith)]
    have h6 : ‖u‖ + ‖s‖ ≤ C₁ * (X + ε) := by
      simp only [C₁]
      nlinarith [mul_le_mul_of_nonneg_left h4 hq]
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ C₂ := by positivity
    linarith
  · set k : W := pW z
    obtain ⟨s₀, hs₀⟩ := hsurj k
    set s := s₀ - (pT s₀ : E)
    have hGs : G s = k := by rw [hGorth, hs₀]
    have hsB : ‖s‖ ≤ B * ‖k‖ := by
      simpa [hGs] using hB s (T.sub_starProjection_mem_orthogonal s₀)
    have hr : ‖z - k‖ ≤ ε * ‖z‖ / m := by
      rw [le_div_iff₀ hm, mul_comm]
      exact (hbelow _ (D.sub_mem hz (hWD k.2)) (horth z)).trans (by rw [hLr]; exact hLz)
    have h1 : ⟪G₀ s, (k : S)⟫ = ‖k‖ ^ 2 := by
      rw [← hG, show (pW (G₀ s) : S) = (G s : S) from rfl, hGs, real_inner_self_eq_norm_sq]
      rfl
    have h2 : ⟪G₀ s, z⟫ = ⟪G₀ s, (k : S)⟫ + ⟪G₀ s, z - k⟫ := by rw [inner_sub_right]; ring
    have h4 := (abs_le.1 ((abs_real_inner_le_norm (G₀ s) (z - k)).trans
      (mul_le_mul_of_nonneg_right (hCg s) (norm_nonneg _)))).1
    have hk2 : ‖k‖ ^ 2 ≤ (B + Cg * B / m) * (ε * ‖z‖) * ‖k‖ :=
      calc ‖k‖ ^ 2 ≤ ε * ‖z‖ * ‖s‖ + Cg * ‖s‖ * ‖z - k‖ := by
            nlinarith [(abs_le.1 (h s)).2]
        _ ≤ ε * ‖z‖ * (B * ‖k‖) + Cg * (B * ‖k‖) * (ε * ‖z‖ / m) := by
            have : 0 ≤ B := by linarith
            gcongr
        _ = _ := by ring
    have hk : ‖k‖ ≤ (B + Cg * B / m) * (ε * ‖z‖) := by
      rcases (norm_nonneg k).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · rw [sq] at hk2; exact le_of_mul_le_mul_right hk2 h0
    calc ‖z‖ = ‖(k : S) + (z - k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖k‖ + ‖z - k‖ := norm_add_le _ _
      _ ≤ (B + Cg * B / m) * (ε * ‖z‖) + ε * ‖z‖ / m := add_le_add hk hr
      _ = C₂ * ε * ‖z‖ := by simp only [C₂]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε) (norm_nonneg _)
          have : 0 ≤ C₁ := by positivity
          linarith

end Abstract

/-- The fields without function. -/
def fieldsWithoutFunction (e : OrientedFrame o) : Submodule ℝ (PairFields e) :=
  LinearMap.ker ((LinearMap.fst ℝ _ _).comp (toPair (e := e)))

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A field is without function when the function of its pair is zero. -/
theorem mem_fieldsWithoutFunction {u : PairFields e} :
    u ∈ fieldsWithoutFunction e ↔ (toPair u).1 = 0 := Iff.rfl

/-- The parameters as perturbations. -/
def parameterMap {N : ℕ} (η : Fin N → P.Element) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] P.Element where
  toFun s := ∑ i, s i • η i
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c s := by simp [mul_smul, Finset.smul_sum]

/-- The coordinates at a critical point: the component in the kernel and the parameters left free
bound a direction as soon as the equations bound what is left. -/
theorem exists_coordinates {α : Form M} (π₀ : P.Element) (hα : α ∈ criticalSet P π₀) {N : ℕ}
    (η : Fin N → P.Element)
    (hspan : ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.gradient (η i) α) b = 0) → b = 0) :
    ∃ (Φ : PairFields e × EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (C : ℝ),
      0 ≤ C ∧ (∀ u s, ‖Φ (u, s)‖ ≤ C * (‖u‖ + ‖s‖)) ∧
      (∀ u ∈ fieldsWithoutFunction e, ∀ (s : EuclideanSpace ℝ (Fin N)) (ε : ℝ), 0 ≤ ε →
        hessianEnd P π₀ hα.1 u ∈ fieldsWithoutFunction e →
        (∀ w ∈ fieldsWithoutFunction e, |⟪hessianEnd P π₀ hα.1 u, w⟫ +
          ⟪gradientField P hα.1 (parameterMap P η s), w⟫| ≤ ε * ‖w‖) →
        ‖u‖ + ‖s‖ ≤ C * (‖Φ (u, s)‖ + ε)) ∧
      ∀ z ∈ fieldsWithoutFunction e, ∀ ε : ℝ, 0 ≤ ε →
        ‖hessianEnd P π₀ hα.1 z‖ ≤ ε * ‖z‖ →
        (∀ s, |⟪gradientField P hα.1 (parameterMap P η s), z⟫| ≤ ε * ‖s‖ * ‖z‖) →
        ‖z‖ ≤ C * ε * ‖z‖ := by
  have hreg := (solvableOperator_hessianEnd P π₀ hα.1).toRegularOperator
  set K := LinearMap.ker (hessianEnd P π₀ hα.1 - (0 : ℝ) • LinearMap.id) with hKdef
  have hmemK : ∀ z, z ∈ K ↔ hessianEnd P π₀ hα.1 z = 0 := fun z => by simp [hKdef]
  have : FiniteDimensional ℝ K := hreg.finiteDimensional_ker_sub 0
  set W := K ⊓ fieldsWithoutFunction e
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨m, hm, hbelow⟩ := hreg.exists_pos_le_norm_sub_orthogonal 0
  have hsnd : ∀ u : PairFields e, u ∈ fieldsWithoutFunction e →
      toPair u = (0, (toPair u).2) := fun u hu => Prod.ext hu rfl
  refine exists_coordinates_of_bounded_below (W := W) (D := fieldsWithoutFunction e)
    (G₀ := gradientField P hα.1 ∘ₗ parameterMap P η) hreg.isSymmetric
    (fun z hz => (hmemK z).1 hz.1) inf_le_right hm (fun u hu h => ?_) fun z hz h => ?_
  · have hu' : u ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      have hb := (isSmoothPair_toPair z).2.2
      have hz0 : hessian P π₀ α (toPair z) = 0 := by
        rw [← toPair_hessianEnd P π₀ hα.1, (hmemK z).1 hz, map_zero]
      have hz' : formField e _ hb ∈ W := ⟨(hmemK _).2 (toPair_injective (by
        rw [map_zero, toPair_hessianEnd, toPair_formField]
        exact hessian_snd_eq_zero P π₀ hα (isSmoothPair_toPair z) hz0)),
        mem_fieldsWithoutFunction.2 (by rw [toPair_formField])⟩
      rw [real_inner_comm, inner_eq_inner_formField_snd z (w := u) hu]
      exact h _ hz'
    simpa using hbelow u hu'
  · have hb := (isSmoothPair_toPair z).2.2
    have hb0 : (toPair z).2 = 0 := by
      refine hspan _ hb ?_ fun i => ?_
      · rw [← hsnd z hz.2, ← toPair_hessianEnd P π₀ hα.1, (hmemK z).1 hz.1, map_zero]
      · have h1 := h (EuclideanSpace.single i 1)
        simpa [parameterMap, gradientField, inner_formField, Pi.single_apply, ite_smul] using h1
    exact toPair_injective (by rw [hsnd z hz.2, hb0, map_zero]; rfl)

/-- Near the centre and for small parameters the Hessian and the gradient are those at the
centre, up to the size of the neighbourhood. -/
theorem exists_near_centre {α : Form M} (π₀ : P.Element) (hα : IsConnection α) {N : ℕ}
    (η : Fin N → P.Element) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (π : P.Element), ‖π - π₀‖ < ε →
      ∀ (s : EuclideanSpace ℝ (Fin N)), ‖s‖ < ε → ∀ {A : Form M} (hA : IsConnection A),
        (∀ j x, ‖(A - α) j x‖ ≤ ε) →
          1 + ‖π + parameterMap P η s‖ ≤ C ∧
          (∀ u : PairFields e, ‖hessianEnd P (π + parameterMap P η s) hA u -
            hessianEnd P π₀ hα u‖ ≤ C * ε * ‖u‖) ∧
          ∀ t w, |⟪gradientField P hA (parameterMap P η t), w⟫ -
            ⟪gradientField P hα (parameterMap P η t), w⟫| ≤ C * ε * ‖t‖ * ‖w‖ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨Kd, hKd0, hKd⟩ := exists_norm_gradientDerivEnd_le_norm P
  obtain ⟨Kg, hKg0, hKg⟩ := exists_norm_gradientField_sub_le P
  obtain ⟨Ch, hCh0, hCh⟩ := exists_norm_hessianEnd_sub_le P π₀
  obtain ⟨Cη, hCη0, hCη⟩ := exists_norm_le_mul (parameterMap P η)
  set Vc := Real.sqrt (3 * (Manifold.frameVolume e.toFun).real univ)
  refine ⟨(2 + ‖π₀‖ + Cη) + (Ch + Kd * (1 + Cη)) + Kg * Cη * Vc, by positivity,
    fun ε hε hε1 π hπ s hs A hA hd => ?_⟩
  set Θ := parameterMap P η
  have hΘπ : ‖π + Θ s - π₀‖ ≤ ε * (1 + Cη) := by
    rw [add_sub_right_comm, mul_add, mul_one, mul_comm ε]
    exact (norm_add_le _ _).trans (add_le_add hπ.le
      ((hCη s).trans (mul_le_mul_of_nonneg_left hs.le hCη0)))
  have h₁ : 0 ≤ Ch + Kd * (1 + Cη) := by positivity
  have h₂ : 0 ≤ Kg * Cη * Vc := by positivity
  refine ⟨?_, fun u => ?_, fun t w => ?_⟩
  · have h1 := (norm_le_insert' (π + Θ s) π₀).trans (add_le_add le_rfl hΘπ)
    have h2 : ε * (1 + Cη) ≤ 1 + Cη := mul_le_of_le_one_left (by positivity) hε1
    linarith
  · have h1 := hCh hα hA ε hε (fun j x => by simpa using hd j x) u
    have h2 := hKd (π + Θ s - π₀) hA u
    rw [← hessianEnd_sub_element P (π + Θ s) π₀ hA u] at h2
    have h3 : Kd * ‖π + Θ s - π₀‖ * ‖u‖ ≤ Kd * (ε * (1 + Cη)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘπ hKd0) (norm_nonneg _)
    calc _ ≤ ‖hessianEnd P (π + Θ s) hA u - hessianEnd P π₀ hA u‖ +
          ‖hessianEnd P π₀ hA u - hessianEnd P π₀ hα u‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ Kd * (ε * (1 + Cη)) * ‖u‖ + Ch * ε * ‖u‖ := add_le_add (h2.trans h3) h1
      _ = (Ch + Kd * (1 + Cη)) * ε * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [norm_nonneg π₀]) hε.le) (norm_nonneg _)
  · rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hKg _ hA hα (isConnection_sub hA hα)).trans ?_
    have hb : ‖formField e _ (isConnection_sub hA hα)‖ ≤ Vc * ε := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq,
        inner_formField_formField]
      exact (le_abs_self _).trans ((abs_l2Inner_le hε.le hd hd).trans_eq (by ring))
    calc Kg * ‖Θ t‖ * ‖formField e _ (isConnection_sub hA hα)‖
        ≤ Kg * (Cη * ‖t‖) * (Vc * ε) := mul_le_mul (mul_le_mul_of_nonneg_left (hCη t) hKg0) hb
          (norm_nonneg _) (by positivity)
      _ = Kg * Cη * Vc * ε * ‖t‖ := by ring
      _ ≤ _ := by gcongr; linarith [norm_nonneg π₀]

/-- A critical connection of the family in the slice at the centre, near it. -/
def IsNearCritical {N : ℕ} (α : Form M) (η : Fin N → P.Element) (π : P.Element) (ε : ℝ)
    (A : Form M) (s : EuclideanSpace ℝ (Fin N)) : Prop :=
  A ∈ criticalSet P (π + parameterMap P η s) ∧ ‖s‖ < ε ∧ covAdjoint e α (A - α) = 0 ∧
    HasCBound e 1 ε (A - α)

/-- **Coordinates on the critical connections near the centre**: two of them differ by no more
than their coordinates, and at a degenerate one the parameters do not kill the kernel. -/
theorem exists_coordinates_nearCritical {α : Form M} (π₀ : P.Element)
    (hα : α ∈ criticalSet P π₀) {N : ℕ} (η : Fin N → P.Element)
    (hspan : ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.gradient (η i) α) b = 0) → b = 0) :
    ∃ (Φ : PairFields e × EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (ε C : ℝ),
      0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧ ∀ π : P.Element, ‖π - π₀‖ < ε →
        (∀ {A A' : Form M} {s s' : EuclideanSpace ℝ (Fin N)} (hA : IsConnection A)
          (hA' : IsConnection A'), IsNearCritical P α η π ε A s →
          IsNearCritical P α η π ε A' s' →
          ‖formField e _ (isConnection_sub hA' hA)‖ + ‖s' - s‖ ≤ C *
            ‖Φ (formField e _ (isConnection_sub hA' hα.1), s') -
              Φ (formField e _ (isConnection_sub hA hα.1), s)‖) ∧
        ∀ {A : Form M} {s : EuclideanSpace ℝ (Fin N)} (hA : IsConnection A),
          IsNearCritical P α η π ε A s → 1 + ‖π + parameterMap P η s‖ ≤ C ∧
          ∀ z ∈ fieldsWithoutFunction e, hessianEnd P (π + parameterMap P η s) hA z = 0 →
            (∀ t, ⟪gradientField P hA (parameterMap P η t), z⟫ = 0) → z = 0 := by
  obtain ⟨Φ, C, hC0, -, hcoord, hkill⟩ := exists_coordinates P π₀ hα η hspan
  obtain ⟨Ci, hCi0, hinc⟩ := exists_abs_inner_increment_le P
  obtain ⟨Cn, hCn0, hn⟩ := exists_near_centre P π₀ hα.1 η
  obtain ⟨Cη, hCη0, hCη⟩ := exists_norm_le_mul (parameterMap P η)
  set C₂ := Ci * (2 * Cn + 2 * Cη) + Cn
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C * C₂ * ε ≤ 1 / 2 := by
    refine ⟨min 1 (1 / (2 * (C * C₂ + 1))), by positivity, min_le_left _ _, ?_⟩
    have h0 : 0 ≤ C * C₂ := by positivity
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h0).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Φ, ε, 2 * C + Cn, hε, hε1, by positivity, fun π hπ => ⟨?_, ?_⟩⟩
  · rintro A A' s s' hA hA' ⟨hc, hs, hsl, hb⟩ ⟨hc', hs', hsl', hb'⟩
    set Θ := parameterMap P η
    set u := formField e _ (isConnection_sub hA' hA)
    have hueq : u = formField e _ (isConnection_sub hA' hα.1) -
        formField e _ (isConnection_sub hA hα.1) := toPair_injective (by
      simp [u, toPair_formField])
    have huD : u ∈ fieldsWithoutFunction e := mem_fieldsWithoutFunction.2 (by
      simp [u, toPair_formField])
    have hL : ∀ {B : Form M} (hB : IsConnection (B - α)), covAdjoint e α (B - α) = 0 →
        hessianEnd P π₀ hα.1 (formField e _ hB) ∈ fieldsWithoutFunction e := fun hB h => by
      rw [mem_fieldsWithoutFunction, toPair_hessianEnd, toPair_formField]
      simp [hessian, extendedHessian, h]
    have hLu : hessianEnd P π₀ hα.1 u ∈ fieldsWithoutFunction e := by
      rw [hueq, map_sub]
      exact Submodule.sub_mem _ (hL _ hsl') (hL _ hsl)
    have hbd : ∀ j x, ‖(A - α) j x‖ ≤ ε := fun j x => norm_le_of_hasCBound hb j x
    have hsup : ∀ j x, ‖(A' - A) j x‖ ≤ 2 * ε := fun j x => by
      have h1 := hbd j x
      have h2 := norm_le_of_hasCBound hb' j x
      simp only [Pi.sub_apply] at h1 h2 ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub _ (α j x) _).trans
        (by rw [norm_sub_rev (α j x)]; linarith)
    have hA'' : A' ∈ criticalSet P (π + Θ s + Θ (s' - s)) := by
      rw [map_sub, add_assoc, add_sub_cancel]
      exact hc'
    obtain ⟨hn1, hn2, hn3⟩ := hn ε hε hε1 π hπ s hs hA hbd
    set X := ‖u‖ + ‖s' - s‖
    have hX0 : 0 ≤ X := by positivity
    have hkey : ∀ w ∈ fieldsWithoutFunction e, |⟪hessianEnd P π₀ hα.1 u, w⟫ +
        ⟪gradientField P hα.1 (Θ (s' - s)), w⟫| ≤ C₂ * ε * X * ‖w‖ := fun w hw => by
      have h1 := hinc (π + Θ s) (Θ (s' - s)) hc hA'' (2 * ε) (by positivity) hsup w hw
      have h2 := (abs_real_inner_le_norm _ w).trans (mul_le_mul_of_nonneg_right
        (hn2 u) (norm_nonneg w))
      rw [inner_sub_left] at h2
      have h3 := hn3 (s' - s) w
      have h4 : Ci * ((1 + ‖π + Θ s‖) * (2 * ε) + ‖Θ (s' - s)‖) * ‖u‖ * ‖w‖ ≤
          Ci * (2 * Cn + 2 * Cη) * ε * ‖u‖ * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          (norm_nonneg _)
        rw [mul_assoc Ci]
        refine mul_le_mul_of_nonneg_left ?_ hCi0
        have h := (hCη (s' - s)).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add hs'.le hs.le)) hCη0)
        nlinarith [hn1]
      obtain ⟨a1, b1⟩ := abs_le.1 (h1.trans h4)
      obtain ⟨a2, b2⟩ := abs_le.1 h2
      obtain ⟨a3, b3⟩ := abs_le.1 h3
      have hX1 : (Ci * (2 * Cn + 2 * Cη) + Cn) * ε * ‖u‖ * ‖w‖ +
          Cn * ε * ‖s' - s‖ * ‖w‖ ≤ C₂ * ε * X * ‖w‖ := by
        have q1 : 0 ≤ Ci * (2 * Cn + 2 * Cη) := by positivity
        have := mul_nonneg (mul_nonneg (mul_nonneg q1 hε.le) (norm_nonneg (s' - s))) (norm_nonneg w)
        simp only [C₂, X]
        linarith
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h := hcoord u huD (s' - s) (C₂ * ε * X) (by positivity) hLu hkey
    rw [show Φ (u, s' - s) = Φ (formField e _ (isConnection_sub hA' hα.1), s') -
        Φ (formField e _ (isConnection_sub hA hα.1), s) by
      rw [← map_sub, Prod.mk_sub_mk, hueq]] at h
    set Y := ‖Φ (formField e _ (isConnection_sub hA' hα.1), s') -
        Φ (formField e _ (isConnection_sub hA hα.1), s)‖
    change X ≤ _
    have hXhalf : C * (C₂ * ε * X) ≤ 1 / 2 * X := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hεC hX0
    have hY : 0 ≤ Cn * Y := mul_nonneg hCn0 (norm_nonneg _)
    linarith
  · rintro A s hA ⟨hc, hs, hsl, hb⟩
    have hbd : ∀ j x, ‖(A - α) j x‖ ≤ ε := fun j x => norm_le_of_hasCBound hb j x
    obtain ⟨hn1, hn2, hn3⟩ := hn ε hε hε1 π hπ s hs hA hbd
    refine ⟨hn1.trans (by linarith), fun z hzD hz0 hc0 => norm_eq_zero.1 ?_⟩
    have hCC : Cn ≤ C₂ := le_add_of_nonneg_left (by positivity)
    have h1 : ‖hessianEnd P π₀ hα.1 z‖ ≤ C₂ * ε * ‖z‖ := by
      have h := hn2 z
      rw [hz0, zero_sub, norm_neg] at h
      exact h.trans (by gcongr)
    have h2 := hkill z hzD (C₂ * ε) (by positivity) h1 fun t => by
      have h := hn3 t z
      rw [hc0, zero_sub, abs_neg] at h
      exact h.trans (by gcongr)
    have h3 : C * (C₂ * ε) * ‖z‖ ≤ 1 / 2 * ‖z‖ :=
      mul_le_mul_of_nonneg_right (by rw [← mul_assoc]; exact hεC) (norm_nonneg _)
    linarith [norm_nonneg z]

omit [T2Space M] in
/-- The supremum of a form with a bound of the derivatives tends to zero with its square mean. -/
theorem exists_norm_pow_six_le_formField [ConnectedSpace M] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a : Form M} (ha : IsConnection a), HasCBound e 1 2 a → ‖formField e a ha‖ ≤ 1 →
      ∀ j x, ‖a j x‖ ^ 6 ≤ C * ‖formField e a ha‖ ^ 2 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨Cs, hCs0, hCs⟩ := exists_norm_pow_six_le e
  refine ⟨Cs * 17, by positivity, fun {a} ha hb h1 j x => ?_⟩
  have hc := hCs (a j) 2 (ha j).1
    (fun i y => norm_deriv_le_of_hasCBound hb le_rfl i j y) x
  set I := ∫ y, ‖a j y‖ ^ 2 ∂Manifold.frameVolume e.toFun
  have hI0 : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hI : I ≤ ‖formField e a ha‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_formField_formField]
    refine integral_mono ((ha j).1.continuous.norm.fun_pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_inner_forms e (fun b => (ha b).1.continuous)
        fun b => (ha b).1.continuous) fun y => ?_
    simp only [real_inner_self_eq_norm_sq]
    exact Finset.single_le_sum (f := fun b => ‖a b y‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hI1 : I ≤ 1 := hI.trans (pow_le_one₀ (norm_nonneg _) h1)
  have hI3 : I ^ 3 ≤ I := pow_le_of_le_one hI0 hI1 (by norm_num)
  calc _ ≤ Cs * (I ^ 3 + 2 ^ 4 * I) := hc
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hCs0

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two forms bounded with one derivative is bounded by the sum. -/
theorem hasCBound_sub {a b : Form M} (ha : IsConnection a) (hb : IsConnection b) {R S : ℝ}
    (haR : HasCBound e 1 R a) (hbS : HasCBound e 1 S b) : HasCBound e 1 (R + S) (a - b) := by
  intro w hw j x
  match w, hw with
  | [], _ =>
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_of_hasCBound haR j x) (norm_le_of_hasCBound hbS j x))
  | [i], _ =>
    have hm : ∀ {B : Form M}, IsConnection B →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (B j) x := fun hB =>
      (hB j).1.mdifferentiableAt (by simp)
    have heq : e.deriv i (a j) x = e.deriv i ((a - b) j) x + e.deriv i (b j) x := by
      rw [← e.deriv_fun_add i (hm (isConnection_sub ha hb)) (hm hb)]
      congr 1
      funext y
      simp
    change ‖e.deriv i ((a - b) j) x‖ ≤ R + S
    rw [eq_sub_of_add_eq heq.symm]
    exact (norm_sub_le _ _).trans (add_le_add (norm_deriv_le_of_hasCBound haR le_rfl i j x)
      (norm_deriv_le_of_hasCBound hbS le_rfl i j x))

variable [ConnectedSpace M]

/-- **Degenerate critical points near a critical point occur for a null set of parameters**, when
the directions pair non-degenerately with the kernel of the Hessian there. -/
theorem exists_null_degenerate {α : Form M} (π₀ : P.Element) (hα : α ∈ criticalSet P π₀) {N : ℕ}
    (η : Fin N → P.Element)
    (hspan : ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.gradient (η i) α) b = 0) → b = 0) :
    ∃ ε > 0, ∀ π : P.Element, ‖π - π₀‖ < ε →
      volume {s : EuclideanSpace ℝ (Fin N) | ∃ A, IsNearCritical P α η π ε A s ∧
        ¬ IsNondegenerate P (π + parameterMap P η s) A} = 0 := by
  obtain ⟨Φ, ε, C, hε, hε1, hC0, hmain⟩ := exists_coordinates_nearCritical P π₀ hα η hspan
  obtain ⟨Ci, hCi0, hinc⟩ := exists_abs_inner_increment_le P
  obtain ⟨Cη, hCη0, hCη⟩ := exists_norm_le_mul (parameterMap P η)
  obtain ⟨Cs, hCs0, hCs⟩ := exists_norm_pow_six_le_formField (e := e)
  refine ⟨ε, hε, fun π hπ => ?_⟩
  obtain ⟨hdist, hker⟩ := hmain π hπ
  set Θ := parameterMap P η
  set Q : Set (EuclideanSpace ℝ (Fin N)) := {q | ∃ s, ∃ A, ∃ hA : IsConnection A,
    IsNearCritical P α η π ε A s ∧ ¬ IsNondegenerate P (π + Θ s) A ∧
      Φ (formField e _ (isConnection_sub hA hα.1), s) = q} with hQ
  classical
  set f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun q => if h : q ∈ Q then h.choose else 0
  have hf : ∀ q ∈ Q, ∃ A, ∃ hA : IsConnection A, IsNearCritical P α η π ε A (f q) ∧
      ¬ IsNondegenerate P (π + Θ (f q)) A ∧
      Φ (formField e _ (isConnection_sub hA hα.1), f q) = q := fun q hq => by
    simp only [f, dif_pos hq]
    exact hq.choose_spec
  refine measure_mono_null (t := f '' Q) ?_ (addHaar_image_eq_zero_of_covector volume
    (C := C.toNNReal) (LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_) fun q hq => ?_)
  · rintro s ⟨A, hn, hnd⟩
    have hA := hn.1.1
    refine ⟨Φ (formField e _ (isConnection_sub hA hα.1), s), ⟨s, A, hA, hn, hnd, rfl⟩, ?_⟩
    obtain ⟨A', hA', hn', -, hq'⟩ := hf _ ⟨s, A, hA, hn, hnd, rfl⟩
    have h := hdist hA hA' hn hn'
    rw [hq', sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h) (norm_nonneg _)))
  · obtain ⟨A, hA, hn, -, hqA⟩ := hf q hq
    obtain ⟨A', hA', hn', -, hqA'⟩ := hf q' hq'
    have h := hdist hA' hA hn' hn
    rw [hqA, hqA'] at h
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  obtain ⟨A, hA, hn, hnd, hqA⟩ := hf q hq
  obtain ⟨hκ, hinj⟩ := hker hA hn
  simp only [IsNondegenerate, not_forall] at hnd
  obtain ⟨u₀, hu₀, hL₀, hne⟩ := hnd
  have hsnd := hessian_snd_eq_zero P _ hn.1 hu₀ hL₀
  have hv0 : u₀.2 ≠ 0 := fun h0 => hne ⟨h0, by
    funext a x
    have h := congrFun (congrFun (congrArg Prod.snd hL₀) a) x
    have hz : ∀ i (y : M), e.deriv i (0 : M → ℍ[ℝ]) y = 0 := fun i y => deriv_const' e i 0 y
    have hg : P.gradientDeriv (π + Θ (f q)) A 0 = 0 := by
      funext b y; simp [PerturbationFamily.gradientDeriv]
    simp only [hessian, extendedHessian, h0, hg] at h
    simpa [starCovCurl, hz, Ring.lie_def] using h⟩
  set z := formField e _ hu₀.2.2
  have hz0 : hessianEnd P (π + Θ (f q)) hA z = 0 := toPair_injective (by
    rw [toPair_hessianEnd, toPair_formField, hsnd, map_zero])
  have hzD : z ∈ fieldsWithoutFunction e :=
    mem_fieldsWithoutFunction.2 (by simp [z, toPair_formField])
  have hzne : z ≠ 0 := fun h => hv0 (by
    simpa [z, toPair_formField] using congrArg (fun w => (toPair w).2) h)
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ∀ t, c t = ⟪gradientField P hA (Θ t), z⟫ :=
    ⟨LinearMap.toContinuousLinearMap (((innerSL ℝ (E := PairFields e) z : PairFields e →L[ℝ] ℝ) :
      PairFields e →ₗ[ℝ] ℝ).comp ((gradientField P hA).comp Θ)), fun t => by
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact real_inner_comm _ _⟩
  refine ⟨c, fun hc0 => hzne (hinj z hzD hz0 fun t => by simp [← hc, hc0]), ?_⟩
  refine IsLittleO.of_bound fun θ hθ => ?_
  set D₀ := Ci * (C + Cη) * C * ‖z‖ + 1
  have hD₀ : 0 < D₀ := by positivity
  set θ' := θ / D₀
  have hθ' : 0 < θ' := by positivity
  have hlim : Tendsto (fun q' => C * ‖q' - q‖) (𝓝[Q] q) (𝓝 0) := by
    refine ((Continuous.tendsto' ?_ q 0 ?_)).mono_left nhdsWithin_le_nhds
    · exact continuous_const.mul (continuous_id.sub continuous_const).norm
    · simp
  have hlim2 : Tendsto (fun q' => Cs * (C * ‖q' - q‖) ^ 2) (𝓝[Q] q) (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul Cs
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_le_const hθ',
    hlim.eventually_le_const one_pos,
    hlim2.eventually_le_const (pow_pos hθ' 6)] with q' hq' h1 h1' h6
  obtain ⟨A', hA', hn', -, hqA'⟩ := hf q' hq'
  have hX := hdist hA hA' hn hn'
  rw [hqA, hqA'] at hX
  have huX : ‖formField e _ (isConnection_sub hA' hA)‖ ≤ C * ‖q' - q‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hX
  have hsX : ‖f q' - f q‖ ≤ C * ‖q' - q‖ := (le_add_of_nonneg_left (norm_nonneg _)).trans hX
  have hCb : HasCBound e 1 2 (A' - A) := fun w hw j x => by
    have h := hasCBound_sub (isConnection_sub hA' hα.1) (isConnection_sub hA hα.1) hn'.2.2.2
      hn.2.2.2 w hw j x
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have hR : ∀ j x, ‖(A' - A) j x‖ ≤ θ' := fun j x => by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hθ'.le ?_
    exact (hCs (isConnection_sub hA' hA) hCb (huX.trans h1') j x).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) huX 2) hCs0).trans h6)
  have hA'' : A' ∈ criticalSet P (π + Θ (f q) + Θ (f q' - f q)) := by
    rw [map_sub, add_assoc, add_sub_cancel]
    exact hn'.1
  have h := hinc (π + Θ (f q)) (Θ (f q' - f q)) hn.1 hA'' θ' hθ' hR z hzD
  rw [(solvableOperator_hessianEnd P _ hn.1.1).isSymmetric, hz0, inner_zero_right, zero_add,
    ← hc] at h
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have hη : ‖Θ (f q' - f q)‖ ≤ Cη * θ' :=
    (hCη _).trans (mul_le_mul_of_nonneg_left (hsX.trans h1) hCη0)
  calc Ci * ((1 + ‖π + Θ (f q)‖) * θ' + ‖Θ (f q' - f q)‖) *
        ‖formField e _ (isConnection_sub hA' hA)‖ * ‖z‖
      ≤ Ci * (C * θ' + Cη * θ') * (C * ‖q' - q‖) * ‖z‖ := by gcongr
    _ = θ' * (Ci * (C + Cη) * C * ‖z‖) * ‖q' - q‖ := by ring
    _ ≤ θ' * D₀ * ‖q' - q‖ := by gcongr; simp [D₀]
    _ = θ * ‖q' - q‖ := by rw [div_mul_cancel₀ θ hD₀.ne']

end FarTopology.InstantonClosed
