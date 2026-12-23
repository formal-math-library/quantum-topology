/-
A box and curves of a chart moved off a closed set of curves.
-/
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Lemmas.Knot.Stereographic

/-!
# Placing a box and curves

A closed box in an oriented parametrised open set of a manifold lies in a parametrised ball.  So
the disc theorem moves it off a closed set that does not fill the connected manifold, and small
pushes then move finitely many closed curves of the parametrised set off this set as well, when
it consists of countably many curves.

## Main results

* `FieldTheoryResults.Orbifold.exists_boxBall`: a ball about a box.
* `FieldTheoryResults.Orbifold.exists_diffeomorph_avoid`: the box and the curves moved off the set.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N}

/-- **A ball about a box.**  An oriented parametrisation of an open set about a closed box gives
one of the whole space onto a subset, whose closed unit ball covers the box. -/
theorem exists_boxBall {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) {lo hi : Fin 3 → ℝ}
    (hlt : ∀ k, lo k < hi k)
    (hbox : {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k) (hi k)} ⊆ W)
        {e : EuclideanSpace ℝ (Fin 3) → N} (hinj : InjOn e W)
    (he : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
        ((Manifold.Orientation.euclidean 3)).PreservesAt o e x) :
    ∃ i : EuclideanSpace ℝ (Fin 3) → N, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Injective i ∧
        ((Manifold.Orientation.euclidean 3)).Preserves o i ∧
      (∀ v, i v ∈ e '' W) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, x k ∈ Icc (lo k) (hi k)) → ∃ v ∈ closedBall
          (0 : EuclideanSpace ℝ (Fin 3)) 1, i v = e x := by
  -- room about the box
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 3),
      (∀ k, x k ∈ Icc (lo k - δ) (hi k + δ)) → x ∈ W := by
    set emb := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hcpt : IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k) (hi k)} := by
      convert (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := lo k) (b := hi k)).image
        emb.continuous using 1
      ext x
      simp only [mem_image, Set.mem_univ_pi, mem_setOf_eq]
      exact ⟨fun hx => ⟨fun k => x k, hx, by simp [emb]⟩,
        fun ⟨y, hy, e⟩ k => e ▸ by simpa [emb] using hy k⟩
    obtain ⟨δ, hδ, hsub⟩ := hcpt.exists_cthickening_subset_open hW hbox
    refine ⟨δ / 3, by positivity, fun x hx => hsub ?_⟩
    set y : EuclideanSpace ℝ (Fin 3) := emb fun k => max (lo k) (min (x k) (hi k)) with hy
    have hyk : ∀ k, y k = max (lo k) (min (x k) (hi k)) := fun k => by simp [hy, emb]
    refine mem_cthickening_of_dist_le x y δ _ (fun k => ?_) ?_
    · rw [hyk]
      exact ⟨le_max_left _ _, max_le (hlt k).le (min_le_right _ _)⟩
    · have hk : ∀ k, |x k - y k| ≤ δ / 3 := fun k => by
        obtain ⟨h1, h2⟩ := hx k
        rw [hyk, abs_le]
        rcases le_total (x k) (hi k) with h | h
        · rw [min_eq_left h]
          rcases le_total (lo k) (x k) with h' | h'
          · rw [max_eq_right h']
            constructor <;> linarith
          · rw [max_eq_left h']
            constructor <;> linarith
        · rw [min_eq_right h, max_eq_right (hlt k).le]
          constructor <;> linarith
      have h2 : ‖x - y‖ ^ 2 ≤ δ ^ 2 := by
        rw [Knot.norm_sq_eq_sum_three]
        obtain ⟨a0, b0⟩ := abs_le.1 (hk 0)
        obtain ⟨a1, b1⟩ := abs_le.1 (hk 1)
        obtain ⟨a2, b2⟩ := abs_le.1 (hk 2)
        simp only [PiLp.sub_apply]
        nlinarith
      rw [dist_eq_norm]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 h2
  -- the squash of space into the widened box
  set c : Fin 3 → ℝ := fun k => (lo k + hi k) / 2
  set A : Fin 3 → ℝ := fun k => ((hi k - lo k) / 2 + δ) * (2 / Real.pi)
  have hA : ∀ k, 0 < A k := fun k =>
    mul_pos (by linarith [hlt k]) (div_pos two_pos Real.pi_pos)
  set s : ℝ := ∑ k, |Real.tan ((hi k - lo k) / 2 / A k)| + 1 with hs
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  set t : ℝ := 3 * s with ht
  have ht0 : 0 < t := by positivity
  let ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k => c k + A k * Real.arctan (t * v k)
  have hρk : ∀ v k, ρ v k = c k + A k * Real.arctan (t * v k) := fun v k => by simp [ρ]
  have hρW : ∀ v, ρ v ∈ W := fun v => hδW _ fun k => by
    rw [hρk]
    have h1 := (Real.arctan_lt_pi_div_two (t * v k)).le
    have h2 := (Real.neg_pi_div_two_lt_arctan (t * v k)).le
    have h3 : A k * (Real.pi / 2) = (hi k - lo k) / 2 + δ := by
      simp only [A]; field_simp
    simp only [c, mem_Icc]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 (hA k).le,
      mul_le_mul_of_nonneg_left h2 (hA k).le]
  have hρs : ContDiff ℝ ∞ ρ :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun k =>
      contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff))))
  have hρi : Injective ρ := fun v v' h => by
    ext k
    have := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x k) h
    simp only [hρk, add_right_inj, mul_eq_mul_left_iff, (hA k).ne', or_false] at this
    exact mul_left_cancel₀ ht0.ne' (Real.arctan_strictMono.injective this)
  have hdet : ∀ v, 0 < LinearMap.det (fderiv ℝ ρ v).toLinearMap := fun v => by
    set d : Fin 3 → ℝ := fun k => A k * ((1 / (1 + (t * v k) ^ 2)) * t)
    have hd : ∀ k, 0 < d k := fun k => mul_pos (hA k) (mul_pos (by positivity) ht0)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := Matrix.toEuclideanCLM
        (𝕜 := ℝ) (Matrix.diagonal d)
    have hD : HasFDerivAt ρ D v := by
      refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun k =>
        HasFDerivAt.hasFDerivWithinAt ?_)
      have h1 : HasDerivAt (fun x => c k + A k * Real.arctan (t * x)) (d k) (v k) := by
        simpa [d] using (((hasDerivAt_id (v k)).const_mul t).arctan.const_mul (A k)).const_add (c k)
      have h2 := h1.comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · ext x
        simp [D, Matrix.mulVec_diagonal]
      · simp [hρk]
    rw [hD.fderiv, show D.toLinearMap = Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal d) from rfl,
      LinearMap.det_toLin, Matrix.det_diagonal]
    exact Finset.prod_pos fun k _ => hd k
  have hρl : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ρ v ∧
      ((Manifold.Orientation.euclidean 3)).PreservesAt (Manifold.Orientation.euclidean 3) ρ v := fun
          v => by
    have hp : ((Manifold.Orientation.euclidean 3)).PreservesAt (Manifold.Orientation.euclidean 3) ρ
        v :=
      Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (lt_of_lt_of_eq (hdet v)
        (Manifold.Orientation.basisFun_det_apply_single (fderiv ℝ ρ v).toLinearMap).symm)
    exact ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hρs.contMDiff.contMDiffAt)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt hp), hp⟩
  refine ⟨e ∘ ρ, fun v => IsLocalDiffeomorphAt.comp (hf := (hρl v).1) (hg := (he _ (hρW v)).1),
    fun v v' h => hρi (hinj (hρW v) (hρW v') h), fun v => (he _ (hρW v)).2.comp (hρl v).2
      ((he _ (hρW v)).1.mdifferentiableAt (by simp)) ((hρl v).1.mdifferentiableAt (by simp)),
    fun v => mem_image_of_mem e (hρW v), fun x hx => ?_⟩
  -- the box is in the image of the ball
  let u : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k => Real.tan
      ((x k - c k) / A k) / t
  have huk : ∀ k, u k = Real.tan ((x k - c k) / A k) / t := fun k => by simp [u]
  have hlim : ∀ k, |(x k - c k) / A k| ≤ (hi k - lo k) / 2 / A k ∧
      (hi k - lo k) / 2 / A k < Real.pi / 2 := fun k => by
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos (hA k)]
      refine div_le_div_of_nonneg_right (abs_le.2 ?_) (hA k).le
      obtain ⟨h1, h2⟩ := hx k
      simp only [c]
      constructor <;> linarith
    · rw [div_lt_iff₀ (hA k)]
      have h3 : Real.pi / 2 * A k = (hi k - lo k) / 2 + δ := by simp only [A]; field_simp
      linarith
  refine ⟨u, ?_, congrArg e ?_⟩
  · have hk : ∀ k, |u k| ≤ 1 / 3 := fun k => by
      obtain ⟨h1, h2⟩ := hlim k
      obtain ⟨h1, h1'⟩ := abs_le.1 h1
      have hmono := Real.strictMonoOn_tan.monotoneOn
      have hw : 0 ≤ (hi k - lo k) / 2 / A k := div_nonneg (by linarith [hlt k]) (hA k).le
      have hle : |Real.tan ((x k - c k) / A k)| ≤ Real.tan ((hi k - lo k) / 2 / A k) := by
        refine abs_le.2 ⟨?_, hmono ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ h1'⟩
        rw [← Real.tan_neg]
        exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      have hle' : |Real.tan ((x k - c k) / A k)| ≤ s := hle.trans ((le_abs_self _).trans
        ((Finset.single_le_sum (fun k _ => abs_nonneg (Real.tan ((hi k - lo k) / 2 / A k)))
          (Finset.mem_univ k)).trans (by rw [hs]; linarith)))
      rw [huk, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      linarith
    rw [mem_closedBall_zero_iff]
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [Knot.norm_sq_eq_sum_three]
    have := hk 0; have := hk 1; have := hk 2
    simp only [abs_le] at *
    nlinarith
  · ext k
    obtain ⟨h1, h2⟩ := hlim k
    obtain ⟨h1, h1'⟩ := abs_le.1 h1
    rw [hρk, huk, mul_div_cancel₀ _ ht0.ne', Real.arctan_tan (by linarith) (by linarith),
      mul_div_cancel₀ _ (hA k).ne', add_sub_cancel]

variable [T2Space N] [ConnectedSpace N]

/-- **A box and curves moved off a closed set of curves.**  An orientation preserving
diffeomorphism of a connected manifold moves a box and finitely many closed curves of an oriented
parametrised open set off a closed set that consists of countably many curves and is not all. -/
theorem exists_diffeomorph_avoid {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    {e : EuclideanSpace ℝ (Fin 3) → N} (hinj : InjOn e V)
    (he : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
        ((Manifold.Orientation.euclidean 3)).PreservesAt o e x)
    (b : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)))
        (hb : ((Manifold.Orientation.euclidean 3)).Preserves (Manifold.Orientation.euclidean 3) b)
            {lo hi : Fin 3 → ℝ}
    (hlt : ∀ k, lo k < hi k) (hbV : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, x k ∈ Icc (lo k) (hi k)) →
        b x ∈ V)
    {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hLV : ∀ c t, L c t ∈ V)
    {ι : Type*} [Countable ι] {Z : Set N} (hZ : IsClosed Z) {γ : ι → ℝ → N}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) (hZγ : Z ⊆ ⋃ i, range (γ i))
    (hne : Zᶜ.Nonempty) :
    ∃ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o Φ ∧ (∀ c t, Φ (e (L c t)) ∉ Z) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, x k ∈ Icc (lo k) (hi k)) → Φ (e (b x)) ∉ Z := by
  classical
  -- the box into a small ball off the set
  have hW : IsOpen (b ⁻¹' V) := hV.preimage b.continuous
  obtain ⟨i, hil, hii, hio, -, hibox⟩ := exists_boxBall (o := o) hW hlt hbV (e := e ∘ b)
    (fun x hx y hy h => b.injective (hinj hx hy h)) fun x hx =>
      ⟨IsLocalDiffeomorphAt.comp (hf := b.isLocalDiffeomorph x) (hg := (he _ hx).1),
        (he _ hx).2.comp (hb x) ((he _ hx).1.mdifferentiableAt (by simp))
          (b.mdifferentiable (by simp) x)⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨τ, hτp, hτo, -⟩ := Manifold.exists_diffeomorph_apply_eq_compactlySupported (I := 𝓡 3)
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ (i 0)) (mem_univ p)
  obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.1
    (hZ.isOpen_compl.preimage (τ.continuous.comp hil.contMDiff.continuous)) 0
    (by simpa [hτp] using hp)
  obtain ⟨j, hjl, hji, hjo, hjZ, -⟩ := exists_boxBall (o := o) (W := ball 0 ε) isOpen_ball
    (lo := fun _ => -(ε / 4)) (hi := fun _ => ε / 4) (fun _ => by linarith)
    (fun x hx => by
      rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [Knot.norm_sq_eq_sum_three]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2])
    (e := τ ∘ i) (fun x _ y _ h => hii (τ.injective h)) fun x _ =>
      ⟨IsLocalDiffeomorphAt.comp (hf := hil x) (hg := τ.isLocalDiffeomorph (i x)),
        (hτo o (i x)).comp (hio x) (τ.mdifferentiable (by simp) _)
          ((hil x).mdifferentiableAt (by simp))⟩
  obtain ⟨Φ₁, hΦ₁o, -, hΦ₁⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hil hii hio
    (fun _ => mem_univ _) hjl hji hjo fun _ => mem_univ _
  -- then the curves
  set box : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ k, x k ∈ Icc (lo k) (hi k)}
  set C : Set N := Φ₁ '' (i '' closedBall 0 1)
  have hCc : IsCompact C :=
    ((isCompact_closedBall _ _).image hil.contMDiff.continuous).image Φ₁.continuous
  have hC : Disjoint C Z := by
    rw [disjoint_left]
    rintro - ⟨-, ⟨v, hv, rfl⟩, rfl⟩
    rw [hΦ₁ v hv]
    obtain ⟨w, hw, e'⟩ := hjZ v
    exact e' ▸ hεZ hw
  suffices key : ∀ S : Finset (Fin m), ∃ Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o Φ ∧
      (∀ c ∈ S, ∀ t, Φ (Φ₁ (e (L c t))) ∉ Z) ∧ ∀ y ∈ C, Φ y ∉ Z by
    obtain ⟨Φ, hΦo, hΦL, hΦC⟩ := key Finset.univ
    refine ⟨Φ₁.trans Φ, (hΦo).comp (hΦ₁o o) (Φ.mdifferentiable (by simp))
      (Φ₁.mdifferentiable (by simp)), fun c t => hΦL c (Finset.mem_univ c) t, fun x hx => ?_⟩
    obtain ⟨v, hv, e'⟩ := hibox x hx
    exact hΦC _ ⟨_, ⟨v, hv, e'⟩, rfl⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 3) N ∞, Manifold.Orientation.preserves_diffeomorph_refl o,
      by simp, fun y hy => hC.notMem_of_mem_left hy⟩
  | @insert c S _ ih =>
    obtain ⟨Φ, hΦo, hΦL, hΦC⟩ := ih
    set q : EuclideanSpace ℝ (Fin 3) → N := fun x => Φ (Φ₁ (e x))
    have hq : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := fun x hx =>
      IsLocalDiffeomorphAt.comp
        (hf := IsLocalDiffeomorphAt.comp (hf := (he x hx).1) (hg := Φ₁.isLocalDiffeomorph (e x)))
        (hg := Φ.isLocalDiffeomorph (Φ₁ (e x)))
    have hqc : ∀ c', IsCompact (q '' range (L c')) := fun c' =>
      ((L.periodic c').compact_of_continuous Real.two_pi_pos.ne'
        (L.contMDiff c').continuous).image_of_continuousOn fun x hx => by
          obtain ⟨t, rfl⟩ := hx
          exact (hq _ (hLV c' t)).contMDiffAt.continuousAt.continuousWithinAt
    obtain ⟨T, hT, hT0, -, hTZ⟩ := Manifold.exists_push_avoid (I := 𝓡 3)
        (P := (EuclideanSpace ℝ (Fin 3))) (by simp) hV hq
      (fun x hx y hy h => hinj hx hy (Φ₁.injective (Φ.injective h)))
      ((L.periodic c).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff c).continuous)
      (range_subset_iff.2 fun t => hLV c t) (σ := L c) (L.contDiff c) subset_rfl hZ (c := γ)
      (D := fun _ => univ) (fun _ => isOpen_univ) (fun i => (hγ i).contMDiffOn)
      (fun y hy => by simpa [image_univ] using hZγ hy.1)
      (K := Φ '' C ∪ ⋃ c' ∈ S, q '' range (L c'))
      ((hCc.image Φ.continuous).union (S.finite_toSet.isCompact_biUnion fun c' _ => hqc c'))
      (disjoint_left.2 fun y hy hyZ => by
        rcases hy with ⟨z, hz, rfl⟩ | hy
        · exact hΦC z hz hyZ
        · obtain ⟨c', hc', -, ⟨t, rfl⟩, rfl⟩ := mem_iUnion₂.1 hy
          exact hΦL c' hc' t hyZ)
    refine ⟨Φ.trans (T 1), (o.preserves_of_diffeomorph_family T hT hT0 1).comp hΦo
      ((T 1).mdifferentiable (by simp)) (Φ.mdifferentiable (by simp)), fun c' hc' t => ?_,
      fun y hy => hTZ _ (Or.inr (Or.inl ⟨y, hy, rfl⟩))⟩
    rcases Finset.mem_insert.1 hc' with rfl | hc'
    · exact hTZ _ (Or.inl ⟨_, mem_range_self t, rfl⟩)
    · exact hTZ _ (Or.inr (Or.inr (mem_iUnion₂.2 ⟨c', hc', _, mem_range_self t, rfl⟩)))

end FieldTheoryResults.Orbifold

end
