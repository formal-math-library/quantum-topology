/-
Putting given end germs of curves in space on two faces of the cube.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Stretch
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink

/-!
# Putting end germs on two faces of the cube

Finitely many curves and squares in space are given with germs of charts at some points, in
which what is covered lies on the half axis pointing up, or down.  An orientation preserving
embedding of space takes the points to the bottom, or the top, face of the cube, vertically, the
rest into the open cube and makes the squares upright.

First germs are straightened and the squares turned about their centres by the disc theorem,
then the squares are shrunk and the curves pushed off the vertical rays below, or above, the
points; last the points are pushed out along the rays.

## Main results

* `CGP.Bridge.exists_facePositioning`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Canon Canon.GraphSplitting
open RibbonGraphB (openCube openSquare level)

namespace CGP.Bridge

variable {κ ι σ : Type*}

/-- What the curves and the squares cover. -/
def covered (γ : σ → ℝ → (EuclideanSpace ℝ (Fin 3))) (f : ι → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)))
    : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ i, γ i '' Icc 0 1) ∪ ⋃ i, f i '' Icc (0 : ℝ × ℝ) 1

/-- What finitely many smooth curves and squares cover is compact. -/
theorem isCompact_covered [Finite ι] [Finite σ] {γ : σ → ℝ → (EuclideanSpace ℝ (Fin 3))}
    {f : ι → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ i, Continuous (γ i)) (hf : ∀ i, Continuous (f i)) : IsCompact (covered γ f) :=
  (isCompact_iUnion fun i => isCompact_Icc.image (hγ i)).union
    (isCompact_iUnion fun i => isCompact_Icc.image (hf i))

/-- An affine map of positive determinant is a positive local diffeomorphism. -/
theorem isLocalDiffeomorphAt_affine (p : (EuclideanSpace ℝ (Fin 3)))
    (A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (hA : 0 < LinearMap.det A.toLinearMap) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun w => p + A w) 0 ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun w => p + A w) 0 := by
  have h : HasFDerivAt (fun w => p + A w) A (0 : (EuclideanSpace ℝ (Fin 3))) :=
      A.hasFDerivAt.const_add p
  have hp : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun w => p + A w) 0 := by
    rw [preservesOrientationAt_iff_det_pos, h.fderiv]
    exact hA
  exact ⟨isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (contDiff_const.add A.contDiff).contMDiff.contMDiffOn (mem_univ _) hp.bijective, hp⟩

/-- The first step: an isotopy of space after which the germs are standard at points of the
first axis, the squares upright and small and nothing but the points on the rays. -/
theorem exists_rayPositioning [Finite κ] [Finite ι] [Finite σ]
    {γ : σ → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) {f : ι → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))}
        (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (himm : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ (f i) p))
    (hinj : InjOn (fun p : ι × (ℝ × ℝ) => f p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1})
    {e : κ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
        (he : ∀ k, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e k) 0)
    (heo : ∀ k, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (e k) 0)
    (heinj : Injective fun k => e k 0) (hef : ∀ k i, e k 0 ∉ f i '' Icc (0 : ℝ × ℝ) 1)
    {s : κ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1)
    (hG : ∀ k, ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin 3))), e k w ∈ covered γ f → w 0 = 0 ∧ w 1 = 0
        ∧ 0 ≤ s k * w 2) :
    ∃ (h : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
        (b : κ → (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), IsCompactlyIsotopicToId (𝓡 3) h ∧ 0 < ρ ∧
      (∀ k, b k 2 = 0) ∧ Injective (fun k => (b k 0, b k 1)) ∧
      (∀ k, h ∘ e k =ᶠ[𝓝 0] fun w => b k + w) ∧
      (∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 0 < fderiv ℝ (h ∘ f i) q (0, 1) 2) ∧
      (∀ k i, Disjoint (ball (b k) ρ) (h '' (f i '' Icc (0 : ℝ × ℝ) 1))) ∧
      (∀ k, ∀ y ∈ h '' covered γ f, y ∈ ball (b k) ρ →
        y 0 = b k 0 ∧ y 1 = b k 1 ∧ 0 ≤ s k * y 2) ∧
      ∀ k, ∀ y ∈ h '' covered γ f, y 0 = b k 0 → y 1 = b k 1 → s k * y 2 ≤ 0 → y = b k := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  set c₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  have hc₀ : c₀ ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [c₀]
  set b : κ → (EuclideanSpace ℝ (Fin 3)) := fun k => !₂[((Fintype.equivFin κ k : ℕ) : ℝ), 0, 0]
  set p : ι → (EuclideanSpace ℝ (Fin 3)) := fun i => !₂[((Fintype.equivFin ι i : ℕ) : ℝ), 1, 0]
  have hbne : ∀ k k', k ≠ k' → 1 ≤ |b k 0 - b k' 0| := fun k k' hkk => by
    have hne : (Fintype.equivFin κ k : ℕ) ≠ Fintype.equivFin κ k' := fun h =>
      hkk ((Fintype.equivFin κ).injective (Fin.ext h))
    simp only [b]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((Fintype.equivFin κ k : ℕ) : ℝ) + 1 ≤ (Fintype.equivFin κ k' : ℕ) := by
        exact_mod_cast h
      rw [abs_sub_comm]
      exact le_abs.2 (Or.inl (by simpa using by linarith))
    · have : ((Fintype.equivFin κ k' : ℕ) : ℝ) + 1 ≤ (Fintype.equivFin κ k : ℕ) := by
        exact_mod_cast h
      exact le_abs.2 (Or.inl (by simpa using by linarith))
  have hbinj : Injective fun k => (b k 0, b k 1) := fun k k' h => by
    by_contra hne
    have := hbne k k' hne
    rw [show b k 0 = b k' 0 from congrArg Prod.fst h, sub_self, abs_zero] at this
    linarith
  have hpb : ∀ i k (y : (EuclideanSpace ℝ (Fin 3))), y ∈ ball (p i) (1 / 2 : ℝ) → y 1 ≠ b k 1 :=
      fun i k y hy h => by
    have h1 := (PiLp.norm_apply_le (y - p i) 1).trans (mem_ball_iff_norm.1 hy).le
    simp [p, b] at h1 h
    rw [h] at h1
    norm_num at h1
  -- the disc theorem
  have hd0 : ∀ i, fderiv ℝ (f i) c₀ (0, 1) ≠ 0 := fun i h => by
    have := himm i c₀ hc₀ (h.trans (map_zero _).symm)
    simp at this
  choose A hA hAup using fun i => RibbonSkein.OtherBridge.exists_det_pos_upwards (hd0 i)
  have hid : (0 : ℝ) < LinearMap.det
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap := by simp
  let j : κ ⊕ ι → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim e fun i w => f i c₀ + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) w
  let j' : κ ⊕ ι → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (fun k w => b k + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) w) fun i w => p
        i + A i w
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 3) (by norm_num)
    (o := standardOrientation 3) (p := euclideanOrientation 3) (j := j) (j' := j')
    (fun x => match x with
      | .inl k => he k
      | .inr i => (isLocalDiffeomorphAt_affine _ _ hid).1)
    (fun x => match x with
      | .inl k => (isLocalDiffeomorphAt_affine _ _ hid).1
      | .inr i => (isLocalDiffeomorphAt_affine _ _ (hA i)).1)
    (fun x => match x with
      | .inl k => heo k
      | .inr i => (isLocalDiffeomorphAt_affine _ _ hid).2)
    (fun x => match x with
      | .inl k => (isLocalDiffeomorphAt_affine _ _ hid).2
      | .inr i => (isLocalDiffeomorphAt_affine _ _ (hA i)).2)
    (by
      rintro (k | i) (k' | i') h <;> simp [j] at h
      · exact congrArg Sum.inl (heinj h)
      · exact absurd ⟨c₀, hc₀, h.symm⟩ (hef k i')
      · exact absurd ⟨c₀, hc₀, h⟩ (hef k' i)
      · exact congrArg Sum.inr (congrArg Prod.fst
          (hinj (x₁ := (i, c₀)) hc₀ (x₂ := (i', c₀)) hc₀ h)))
    (by
      rintro (k | i) (k' | i') h <;> simp [j'] at h
      · refine congrArg Sum.inl (hbinj ?_)
        simp [h]
      · exact absurd (congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h)
          (by simp [b, p])
      · exact absurd (congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h)
          (by simp [b, p])
      · refine congrArg Sum.inr ((Fintype.equivFin ι).injective (Fin.ext ?_))
        have := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
        simpa [p] using this)
  have hgb : ∀ k, g ∘ e k =ᶠ[𝓝 0] fun w => b k + w := fun k => hgerm (Sum.inl k)
  have hgk : ∀ k, g (e k 0) = b k := fun k => by
    simpa using (hgb k).self_of_nhds
  obtain ⟨Φg, hg₁, hg₂, hg₀, hΦg, Cg, hCg, hgC⟩ := id hg
  have hg' : IsIsotopicToIdIn (𝓡 3) univ g :=
    ⟨Φg, hg₁, hg₂, hg₀, hΦg, Cg, hCg, subset_univ _, hgC⟩
  have hgs : ContDiff ℝ ∞ g := hΦg ▸ (Φg 1).contMDiff.contDiff
  have hginj : Injective g := hΦg ▸ (Φg 1).injective
  set f₁ : ι → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun i => g ∘ f i
  have hf₁ : ∀ i, ContDiff ℝ ∞ (f₁ i) := fun i => hgs.comp (hf i)
  have hf₁c : ∀ i, f₁ i c₀ = p i := fun i => by
    show g (f i c₀) = p i
    simpa [j, j'] using (hgerm (Sum.inr i)).self_of_nhds
  have hup : ∀ i, 0 < fderiv ℝ (f₁ i) c₀ (0, 1) 2 := fun i => by
    have hA' : HasFDerivAt (fun w => p i + A i w) (A i) (0 : (EuclideanSpace ℝ (Fin 3))) :=
      (A i).hasFDerivAt.const_add _
    have hj0 : HasFDerivAt
        (fun w : (EuclideanSpace ℝ (Fin 3)) => f i c₀ + ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin 3)) w)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.const_add _
    have hg0 : HasFDerivAt
        (g ∘ fun w : (EuclideanSpace ℝ (Fin 3)) => f i c₀ + ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin 3)) w)
        ((fderiv ℝ g (f i c₀)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) 0 :=
      HasFDerivAt.comp _ (by simpa using (hgs.differentiable (by simp) (f i c₀)).hasFDerivAt) hj0
    have hgA : fderiv ℝ g (f i c₀) = A i := by
      simpa using hg0.unique (hA'.congr_of_eventuallyEq (hgerm (Sum.inr i)))
    rw [show f₁ i = g ∘ f i from rfl, fderiv_comp _ (hgs.differentiable (by simp) _)
      ((hf i).differentiable (by simp) _), ContinuousLinearMap.comp_apply, hgA]
    exact hAup i
  set G₁ := g '' covered γ f
  -- the radius
  have hrad : ∀ k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball (b k) ρ,
      (y ∈ G₁ → y 0 = b k 0 ∧ y 1 = b k 1 ∧ 0 ≤ s k * y 2) ∧
        ∀ i, y ∉ f₁ i '' Icc (0 : ℝ × ℝ) 1 := fun k => by
    have ht : Tendsto (fun y : (EuclideanSpace ℝ (Fin 3)) => y - b k) (𝓝 (b k)) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (b k)
          (f := fun y : (EuclideanSpace ℝ (Fin 3)) => y - b k)
    have hpl : ∀ i, ∀ᶠ y in 𝓝 (b k), y ∉ f₁ i '' Icc (0 : ℝ × ℝ) 1 := fun i =>
      (isCompact_Icc.image (hf₁ i).continuous).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨q, hq, h⟩
        exact hef k i ⟨q, hq, hginj (h.trans (hgk k).symm)⟩)
    have hev : ∀ᶠ y in 𝓝 (b k), (y ∈ G₁ → y 0 = b k 0 ∧ y 1 = b k 1 ∧ 0 ≤ s k * y 2) ∧
        ∀ i, y ∉ f₁ i '' Icc (0 : ℝ × ℝ) 1 := by
      filter_upwards [ht.eventually ((hgb k).and (hG k)), eventually_all.2 hpl] with y hy hy'
      refine ⟨?_, hy'⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hy
      have hx' : e k (g x - b k) = x := hginj (by simpa using h1)
      obtain ⟨e0, e1, e2⟩ := h2 (hx'.symm ▸ hx)
      simp [b] at e0 e1 e2 ⊢
      exact ⟨by linarith, e1, e2⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ y hy
    exact hball y (ball_subset_ball hρ.2.le hy)
  obtain ⟨ρ, hρk, hρmem⟩ := ((eventually_all.2 hrad).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨hρ0, hρ4⟩ := hρmem
  have hbpdist : ∀ (i k) (y : (EuclideanSpace ℝ (Fin 3))), y ∈ closedBall (p i) ρ → y ∉ closedBall
      (b k) ρ :=
    fun i k y h h' => by
      have h1 := (PiLp.norm_apply_le (y - p i) 1).trans (mem_closedBall_iff_norm.1 h)
      have h2 := (PiLp.norm_apply_le (y - b k) 1).trans (mem_closedBall_iff_norm.1 h')
      simp [b, p] at h1 h2
      rw [abs_le] at h1 h2
      linarith [h1.1, h2.2]
  -- shrinking the squares
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      f₁ i (c₀ + μ • (q - c₀)) ∈ ball (p i) (ρ / 2) ∧
        0 < fderiv ℝ (f₁ i) (c₀ + μ • (q - c₀)) (0, 1) 2 := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun q _ => ?_
    have h2 : Tendsto (fun x : ℝ × (ℝ × ℝ) => c₀ + x.1 • (x.2 - c₀)) (𝓝 (0, q)) (𝓝 c₀) := by
      have hc : Continuous fun x : ℝ × (ℝ × ℝ) => c₀ + x.1 • (x.2 - c₀) := by fun_prop
      simpa using hc.tendsto (0, q)
    have hc1 : ∀ᶠ q in 𝓝 c₀, f₁ i q ∈ ball (p i) (ρ / 2) :=
      (hf₁ i).continuous.continuousAt.eventually_mem
        (isOpen_ball.mem_nhds (by rw [hf₁c]; exact mem_ball_self (half_pos hρ0)))
    have hc2 : ∀ᶠ q in 𝓝 c₀, 0 < fderiv ℝ (f₁ i) q (0, 1) 2 :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
        (((hf₁ i).continuous_fderiv (by simp)).clm_apply continuous_const)).continuousAt
        |>.eventually_mem (isOpen_Ioi.mem_nhds (hup i))
    exact h2.eventually (hc1.and hc2)
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  set U₁ : Set (EuclideanSpace ℝ (Fin 3)) := (⋃ k, closedBall (b k) (ρ / 2))ᶜ
  obtain ⟨τ, hτ, hτf⟩ := Canon.Skein.exists_shrink_pieces (n := 3)
      (M := (EuclideanSpace ℝ (Fin 3))) (f := f₁)
    (fun i => (hf₁ i).contMDiff) (K := fun _ => Icc (0 : ℝ × ℝ) 1) (fun _ => isCompact_Icc)
    (fun _ => Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ (convex_Icc _ _).prod (convex_Icc _ _))
    (c := fun _ => c₀)
    (fun _ => mem_interior_iff_mem_nhds.2 (Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ prod_mem_nhds
      (Icc_mem_nhds (by norm_num [c₀]) (by norm_num [c₀]))
      (Icc_mem_nhds (by norm_num [c₀]) (by norm_num [c₀]))))
    (fun i q hq => by
      have hb : Injective (fderiv ℝ g (f i q)) := by
        rw [← mfderiv_eq_fderiv]
        exact (hg.isOrientationPreserving (o := standardOrientation 3) _).bijective.injective
      rw [mfderiv_eq_fderiv, show f₁ i = g ∘ f i from rfl, fderiv_comp _
        (hgs.differentiable (by simp) _) ((hf i).differentiable (by simp) _)]
      exact fun v w h => himm i q hq (hb h))
    (fun x hx y hy h => hinj hx hy (hginj h))
    (U := U₁) (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
    (by
      rintro i _ ⟨q, hq, rfl⟩
      simp only [U₁, mem_compl_iff, mem_iUnion, not_exists]
      exact fun k hk => (hρk k _ (closedBall_subset_ball (by linarith) hk)).2 i ⟨q, hq, rfl⟩)
    hμ0 hμ1
  have hτfix : ∀ k, ∀ y ∈ closedBall (b k) (ρ / 2), τ y = y := fun k y hy =>
    hτ.apply_of_notMem fun h => h (mem_iUnion.2 ⟨k, hy⟩)
  set G₂ := τ '' G₁
  have hG₂ : ∀ k, ∀ y ∈ G₂, y ∈ closedBall (b k) (ρ / 2) →
      y 0 = b k 0 ∧ y 1 = b k 1 ∧ 0 ≤ s k * y 2 := by
    rintro k _ ⟨x, hx, rfl⟩ hy
    have hxx : x = τ x := hτ.bijective.1 (hτfix k _ hy).symm
    rw [← hxx] at hy ⊢
    exact (hρk k x (closedBall_subset_ball (by linarith) hy)).1 hx
  -- pushing the curves off the rays
  set K : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ k, {y | y 0 = b k 0 ∧ y 1 = b k 1 ∧ s k * y 2 ≤ 0}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun k =>
    (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        (isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 2)) continuous_const))
  have hKk : K ⊆ ⋃ k, range fun t : ℝ => b k + t • !₂[0, 0, 1] := by
    intro y hy
    obtain ⟨k, h0, h1, -⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨k, y 2, ?_⟩
    ext l
    fin_cases l <;> simp [h0, h1, b]
  have hkC : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => b k + t •
      (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3))) := fun k =>
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  set γ₂ : σ → ℝ → (EuclideanSpace ℝ (Fin 3)) := fun i => τ ∘ g ∘ γ i
  have hγ₂ : ∀ i, ContDiff ℝ ∞ (γ₂ i) := fun i =>
    hτ.contMDiff.contDiff.comp (hgs.comp (hγ i))
  have hcurves : IsCompact (⋃ i, γ₂ i '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (hγ₂ i).continuous
  set Ob : Set (EuclideanSpace ℝ (Fin 3)) := (⋃ k, ball (b k) (ρ / 4)) ∪ ⋃ i, ball (p i) ρ
  set V : Set (EuclideanSpace ℝ (Fin 3)) :=
      ((⋃ k, closedBall (b k) (ρ / 8)) ∪ ⋃ i, closedBall (p i) (3 * ρ / 4))ᶜ
  set B : Set (EuclideanSpace ℝ (Fin 3)) := (⋃ i, closedBall (p i) ρ) ∪
    ⋃ k, (G₂ ∩ closedBall (b k) (ρ / 4)) \ ball (b k) (ρ / 8)
  have hG₂c : IsCompact G₂ := (((isCompact_covered (fun i => (hγ i).continuous)
    fun i => (hf i).continuous)).image hgs.continuous).image hτ.contMDiff.continuous
  obtain ⟨h₃, hh₃, hd⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves hkC hK hKk
    (γ := γ₂) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => convex_Icc _ _)
    (fun i => (hγ₂ i).contMDiff.contMDiffOn)
    (A := (⋃ i, γ₂ i '' Icc (0 : ℝ) 1) \ Ob)
    (hcurves.diff ((isOpen_iUnion fun _ => isOpen_ball).union
      (isOpen_iUnion fun _ => isOpen_ball)))
    sdiff_subset (B := B)
    ((isCompact_iUnion fun i => isCompact_closedBall _ _).union (isCompact_iUnion fun k =>
      (hG₂c.inter (isCompact_closedBall _ _)).diff isOpen_ball))
    (by
      rw [disjoint_left]
      intro y hy hyK
      obtain ⟨k, h0, h1, h2⟩ := mem_iUnion.1 hyK
      rcases hy with hy | hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact hpb i k y (closedBall_subset_ball (by linarith) hi) h1
      obtain ⟨k', ⟨hy2, hyb⟩, hyn⟩ := mem_iUnion.1 hy
      obtain ⟨e0, e1, e2⟩ := hG₂ k' y hy2 (closedBall_subset_closedBall (by linarith) hyb)
      obtain rfl : k = k' := by
        by_contra hne
        have := hbne k k' hne
        rw [← h0, e0, sub_self, abs_zero] at this
        linarith
      refine hyn (mem_ball.2 ?_)
      have hy2' : y 2 = 0 := by
        rcases hs k with h | h <;> rw [h] at h2 e2 <;> linarith
      rw [show y = b k from by ext l; fin_cases l <;> simp [e0, e1, hy2', b], dist_self]
      linarith)
    (V := V) ((isClosed_iUnion_of_finite fun _ => isClosed_closedBall).union
      (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)).isOpen_compl
    (by
      rintro y ⟨-, hy⟩
      simp only [Ob, V, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy ⊢
      exact ⟨fun k hk => hy.1 k (closedBall_subset_ball (by linarith) hk),
        fun i hi => hy.2 i (closedBall_subset_ball (by linarith) hi)⟩)
  have h₃b : ∀ k, ∀ y ∈ closedBall (b k) (ρ / 8), h₃ y = y := fun k y hy =>
    hh₃.apply_of_notMem fun h => h (Or.inl (mem_iUnion.2 ⟨k, hy⟩))
  have h₃p : ∀ i, ∀ y ∈ closedBall (p i) (3 * ρ / 4), h₃ y = y := fun i y hy =>
    hh₃.apply_of_notMem fun h => h (Or.inr (mem_iUnion.2 ⟨i, hy⟩))
  set h := h₃ ∘ τ ∘ g
  have hiso : IsCompactlyIsotopicToId (𝓡 3) h :=
    ((hh₃.mono (subset_univ _)).comp
      ((hτ.mono (subset_univ _)).comp hg')).isCompactlyIsotopicToId
  have himage : h '' covered γ f = h₃ '' G₂ := by
    simp only [G₂, G₁, image_image]
    rfl
  have hsq : ∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, h (f i q) = f₁ i (c₀ + μ • (q - c₀)) := by
    intro i q hq
    show h₃ (τ (f₁ i q)) = _
    rw [hτf i q hq]
    exact h₃p i _ (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall (hμ i q hq).1))
  refine ⟨h, b, ρ / 8, hiso, by linarith, fun k => by simp [b], hbinj, fun k => ?_,
    fun i q hq => ?_,
    fun k i => ?_, fun k y hy hyb => ?_, fun k y hy h0 h1 h2 => ?_⟩
  · have ht : Tendsto (fun w : (EuclideanSpace ℝ (Fin 3)) => b k + w) (𝓝 0) (𝓝 (b k)) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : (EuclideanSpace ℝ (Fin 3)))
          (f := fun w => b k + w)
    filter_upwards [hgb k, ht.eventually (closedBall_mem_nhds (b k)
      (show 0 < ρ / 8 by linarith))] with w hw hwb
    show h₃ (τ (g (e k w))) = b k + w
    rw [show g (e k w) = b k + w from hw,
      hτfix k _ (closedBall_subset_closedBall (by linarith) hwb), h₃b k _ hwb]
  · set a : ℝ × ℝ → ℝ × ℝ := fun p => c₀ + μ • (p - c₀)
    have had : HasFDerivAt a (μ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (((hasFDerivAt_id q).sub_const c₀).const_smul μ).const_add c₀
    have hf2 : HasFDerivAt (f₁ i ∘ a)
        ((fderiv ℝ (f₁ i) (a q)).comp (μ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
      HasFDerivAt.comp q ((hf₁ i).differentiable (by simp) _).hasFDerivAt had
    obtain ⟨Φh, -, -, -, hΦh, -⟩ := id hiso
    have hhs : ContDiff ℝ ∞ h := hΦh ▸ (Φh 1).contMDiff.contDiff
    have hfd : HasFDerivAt (h ∘ f i) (fderiv ℝ (h ∘ f i) q) q :=
      ((hhs.comp (hf i)).differentiable (by simp) q).hasFDerivAt
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
      rw [← RibbonSkein.OtherBridge.unitSquare_eq]
      exact RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q
        (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
    rw [hu.eq hfd.hasFDerivWithinAt (hf2.hasFDerivWithinAt.congr
      (fun x hx => hsq i x hx) (hsq i q hq))]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos hμ0 (hμ i q hq).2
  · rw [disjoint_left]
    rintro y hy ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hsq i q hq] at hy
    exact hbpdist i k _ (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall (hμ i q hq).1))
      (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
  · rw [himage] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzy : z = h₃ z := hh₃.bijective.1 (h₃b k _ (ball_subset_closedBall hyb)).symm
    rw [← hzy] at hyb ⊢
    exact hG₂ k z hz (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hyb))
  · rw [himage] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hyK : h₃ z ∈ K := mem_iUnion.2 ⟨k, h0, h1, h2⟩
    by_cases hzb : ∃ k', z ∈ ball (b k') (ρ / 8)
    · obtain ⟨k', hk'⟩ := hzb
      rw [h₃b k' z (ball_subset_closedBall hk')] at h0 h1 h2 ⊢
      obtain ⟨e0, e1, e2⟩ := hG₂ k' z hz
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hk'))
      obtain rfl : k = k' := by
        by_contra hne
        have := hbne k k' hne
        rw [← h0, e0, sub_self, abs_zero] at this
        linarith
      have hz2 : z 2 = 0 := by
        rcases hs k with h | h <;> rw [h] at h2 e2 <;> linarith
      ext l
      fin_cases l <;> simp [e0, e1, hz2, b]
    simp only [not_exists] at hzb
    refine absurd hyK (disjoint_left.1 hd (mem_image_of_mem h₃ ?_))
    by_cases hzp : ∃ i, z ∈ closedBall (p i) ρ
    · exact Or.inl (Or.inl (mem_iUnion.2 hzp))
    simp only [not_exists] at hzp
    by_cases hz4 : ∃ k', z ∈ closedBall (b k') (ρ / 4)
    · obtain ⟨k', hk'⟩ := hz4
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨k', ⟨hz, hk'⟩, hzb k'⟩))
    simp only [not_exists] at hz4
    refine Or.inr ⟨?_, ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
      rcases hx with hx | hx
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨i, t, ht, rfl⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
        refine absurd ?_ (hzp i)
        show τ (f₁ i q) ∈ _
        rw [hτf i q hq]
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hμ i q hq).1)
    · rintro (h | h)
      · obtain ⟨k', hk'⟩ := mem_iUnion.1 h
        exact hz4 k' (ball_subset_closedBall hk')
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hzp i (ball_subset_closedBall hi)

/-- End germs go vertically to the faces of the cube by an orientation preserving embedding of
space that takes the rest into the open cube and makes the squares upright. -/
theorem exists_facePositioning [Finite κ] [Finite ι] [Finite σ]
    {γ : σ → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) {f : ι → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))}
        (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (himm : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ (f i) p))
    (hinj : InjOn (fun p : ι × (ℝ × ℝ) => f p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1})
    {e : κ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
        (he : ∀ k, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e k) 0)
    (heo : ∀ k, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (e k) 0)
    (heinj : Injective fun k => e k 0) (hef : ∀ k i, e k 0 ∉ f i '' Icc (0 : ℝ × ℝ) 1)
    {top : κ → Bool}
    (hG : ∀ k, ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin 3))), e k w ∈ covered γ f →
      w 0 = 0 ∧ w 1 = 0 ∧ 0 ≤ (if top k then -1 else 1) * w 2) :
    ∃ (Ψ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (a : κ → ℝ × ℝ) (c : ℝ)
        (U : Set (ℝ × ℝ)) (δ lam : ℝ),
      ContDiff ℝ ∞ Ψ ∧ Injective Ψ ∧
      (∀ x, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) Ψ x) ∧
      (∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 0 < fderiv ℝ (Ψ ∘ f i) q (0, 1) 2) ∧
      Injective a ∧ (∀ k, a k ∈ openSquare) ∧ 0 < c ∧ IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧ 0 < δ ∧
      0 < lam ∧ lam * δ < 1 ∧
      (∀ k, ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) δ,
        Knot.coords3 (Ψ (e k !₂[q.1, q.2, (if top k then -1 else 1) * u])) =
          ((a k).1 + c * q.1, (a k).2 + c * q.2, if top k then 1 - lam * u else lam * u)) ∧
      ∀ x ∈ covered γ f, (∀ k, x ≠ e k 0) → Knot.coords3 (Ψ x) ∈ openCube := by
  classical
  set s : κ → ℝ := fun k => if top k then -1 else 1
  have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by by_cases h : top k = true <;> simp [s, h]
  obtain ⟨h, b, ρ, hiso, hρ, hb, hbinj, hgerm, hup, hsq, haxis, hray⟩ :=
    exists_rayPositioning hγ hf himm hinj he heo heinj hef hs hG
  obtain ⟨Φh, -, -, -, hΦh, -⟩ := id hiso
  have hhs : ContDiff ℝ ∞ h := hΦh ▸ (Φh 1).contMDiff.contDiff
  have hhinj : Injective h := hΦh ▸ (Φh 1).injective
  set G := h '' covered γ f
  have hGc : IsCompact G :=
    (isCompact_covered (fun i => (hγ i).continuous) fun i => (hf i).continuous).image
      hhs.continuous
  set C : Set (EuclideanSpace ℝ (Fin 3)) := G \ ⋃ k, ball (b k) ρ
  obtain ⟨M, hM⟩ := ((hGc.union (finite_range b).isCompact).isBounded).exists_norm_le
  set R : ℝ := |M| + 1
  have hR : 0 < R := by positivity
  have hMR : ∀ y ∈ G ∪ range b, ∀ i : Fin 3, |y i| < R := fun y hy i =>
    ((PiLp.norm_apply_le y i).trans ((hM y hy).trans (le_abs_self M))).trans_lt (lt_add_one _)
  obtain ⟨Φ, U, l, hΦ, hΦinj, hΦpos, ⟨O, hO, hCO, hΦO⟩, hU, h0U, -, -, ⟨η, hη, hlη⟩, hlb,
      hΦray⟩ :=
    exists_stretch hb hbinj hs (C := C) (hGc.diff (isOpen_iUnion fun _ => isOpen_ball))
      (fun k y hy h0 h1 => by
        by_contra hle
        push Not at hle
        have he' := hray k y hy.1 h0 h1 hle
        exact hy.2 (mem_iUnion.2 ⟨k, he' ▸ mem_ball_self hρ⟩))
      hR.le
  -- the scaling into the cube
  set S : Fin 3 → ℝ → ℝ :=
    ![fun x => 1 / 2 + x / (4 * R), fun x => 1 / 2 + x / (4 * R), fun x => (x + R) / (2 * R)]
  have hS : ∀ i, ContDiff ℝ ∞ (S i) := fun i => by
    fin_cases i <;> simp [S] <;> fun_prop
  have hSi : ∀ i, Injective (S i) := fun i x y hxy => by
    fin_cases i <;> simp [S] at hxy <;> field_simp at hxy <;> linarith
  have hSd : ∀ i x, 0 < deriv (S i) x := fun i x => by
    fin_cases i <;> simp [S] <;> positivity
  set Ψ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := coordMap S ∘ Φ ∘ h
  have hΦhpos : ∀ x, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (Φ ∘ h) x := fun x =>
    PreservesOrientationAt.comp (hΦpos _) (hiso.isOrientationPreserving _)
      (hΦ.differentiable (by simp) _).mdifferentiableAt
      (hhs.differentiable (by simp) _).mdifferentiableAt
  -- the germs in a uniform neighbourhood
  have hnear : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w : (EuclideanSpace ℝ (Fin 3)), ‖w‖ ≤ 3 * δ → h
      (e k w) = b k + w :=
    fun k => by
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgerm k)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 4 by positivity)] with δ hδ w hw
      exact hball w (mem_ball_zero_iff.2 (by linarith [hδ.2]))
  obtain ⟨δ, hδk, hδ0, hδ1⟩ :=
    ((eventually_all.2 hnear).and
      (Ioo_mem_nhdsGT (lt_min hη (zero_lt_one (α := ℝ))))).exists
  rw [lt_min_iff] at hδ1
  refine ⟨Ψ, fun k => (S 0 (b k 0), S 1 (b k 1)), 1 / (4 * R), U ∩ ball 0 δ, δ,
    1 / (2 * R), (contDiff_coordMap hS).comp (hΦ.comp hhs),
    (injective_coordMap hSi).comp (hΦinj.comp hhinj), fun x => ?_, fun i q hq => ?_,
    fun k k' hkk => ?_, fun k => ?_, by positivity, hU.inter isOpen_ball,
    ⟨h0U, mem_ball_self hδ0⟩, hδ0, by positivity, ?_, fun k q hq u hu => ?_,
    fun x hx hxe => ?_⟩
  · exact PreservesOrientationAt.comp
      (preservesOrientationAt_coordMap hS fun i => hSd i _) (hΦhpos x)
      ((contDiff_coordMap hS).differentiable (by simp) _).mdifferentiableAt
      ((hΦ.comp hhs).differentiable (by simp) _).mdifferentiableAt
  · have hmem : h (f i q) ∈ C := ⟨⟨_, Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩), rfl⟩, fun hb => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hb
      exact disjoint_left.1 (hsq k i) hk ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩
    have hev : Ψ ∘ f i =ᶠ[𝓝 q] coordMap S ∘ (h ∘ f i) := by
      filter_upwards [(hO.preimage (hhs.comp (hf i)).continuous).mem_nhds (hCO hmem)] with x hx
      simp only [Ψ, comp_apply]
      exact congrArg (coordMap S) (hΦO hx)
    rw [hev.fderiv_eq, fderiv_comp _ ((contDiff_coordMap hS).differentiable (by simp) _)
      ((hhs.comp (hf i)).differentiable (by simp) _), ContinuousLinearMap.comp_apply]
    have hcomp : ∀ (y v : (EuclideanSpace ℝ (Fin 3))), fderiv ℝ (coordMap S) y v 2 = deriv (S 2)
        (y 2) * v 2 := by
      intro y v
      have h1 : HasFDerivAt (fun z => coordMap S z 2)
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ (coordMap S) y)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp y
          ((contDiff_coordMap hS).differentiable (by simp) y).hasFDerivAt
      have h2 : HasFDerivAt (fun z => coordMap S z 2)
          (deriv (S 2) (y 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y :=
        HasDerivAt.comp_hasFDerivAt (f := fun z : (EuclideanSpace ℝ (Fin 3)) => z 2) y
          (((hS 2).differentiable (by simp) _).hasDerivAt)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      simpa using DFunLike.congr_fun (h1.unique h2) v
    rw [hcomp]
    exact mul_pos (hSd 2 _) (hup i q hq)
  · exact hbinj (Prod.ext (hSi 0 (congrArg Prod.fst hkk)) (hSi 1 (congrArg Prod.snd hkk)))
  · have h0 := abs_lt.1 (hMR _ (Or.inr ⟨k, rfl⟩) 0)
    have h1 := abs_lt.1 (hMR _ (Or.inr ⟨k, rfl⟩) 1)
    simp only [openSquare, mem_prod, mem_Ioo, S, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> linarith
  · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith [abs_nonneg M, hδ1.2]
  · set w : (EuclideanSpace ℝ (Fin 3)) := !₂[q.1, q.2, s k * u]
    have hq' : ‖q‖ < δ := mem_ball_zero_iff.1 hq.2
    have hw : ‖w‖ ≤ 3 * δ := by
      have e : w = EuclideanSpace.single 0 q.1 + EuclideanSpace.single 1 q.2 +
          EuclideanSpace.single 2 (s k * u) := by
        ext i
        fin_cases i <;> simp [w]
      rw [e]
      have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
      have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
      have h3 : ‖s k * u‖ ≤ δ := by
        rcases hs k with h | h <;> simp [h, abs_of_nonneg hu.1, hu.2.le]
      refine (norm_add₃_le).trans ?_
      simp only [PiLp.norm_single]
      linarith
    show Knot.coords3 (Ψ (e k w)) = _
    rw [Knot.coords3_apply]
    simp only [Ψ, comp_apply, hδk k w hw, w, hΦray k q hq.1 u,
      hlη u (hu.2.trans hδ1.1).le, coordMap_apply]
    by_cases ht : top k = true <;> simp [ht, s, S, hb k, Prod.ext_iff] <;>
      exact ⟨by ring, by ring, by field_simp <;> ring⟩
  · have hy : h x ∈ G := ⟨x, hx, rfl⟩
    have key : ∃ y : (EuclideanSpace ℝ (Fin 3)), Φ (h x) = y ∧ |y 0| < R ∧ |y 1| < R ∧ |y 2| < R
        := by
      by_cases hb' : h x ∈ ⋃ k, ball (b k) ρ
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hb'
        obtain ⟨e0, e1, e2⟩ := haxis k _ hy hk
        have hne : h x ≠ b k := fun hh => hxe k (hhinj (hh.trans (by
          have := (hgerm k).self_of_nhds
          simpa using this.symm)))
        set u := s k * h x 2
        have hss : s k * s k = 1 := by rcases hs k with h | h <;> simp [h]
        have hxu : h x = b k + !₂[(0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2, s k * u] := by
          ext i
          fin_cases i
          · simp [e0]
          · simp [e1]
          · simp [u, hb k, ← mul_assoc, hss]
        have hu : 0 < u := lt_of_le_of_ne e2 fun h0 => hne (by
          rw [hxu, ← h0]
          ext i
          fin_cases i <;> simp)
        obtain ⟨hle, hlt⟩ := hlb u hu
        have hlt' := hlt hR
        have hu' : u < R := by
          have := abs_lt.1 (hMR _ (Or.inl hy) 2)
          rcases hs k with h | h <;> simp only [u, h] <;> linarith
        refine ⟨_, (congrArg Φ hxu).trans (hΦray k 0 h0U u), ?_, ?_, ?_⟩
        · simpa using hMR _ (Or.inr ⟨k, rfl⟩) 0
        · simpa using hMR _ (Or.inr ⟨k, rfl⟩) 1
        · rw [abs_lt]
          rcases hs k with h | h <;> simp [h, hb k] <;> constructor <;> linarith
      · exact ⟨_, hΦO (hCO ⟨hy, hb'⟩), hMR _ (Or.inl hy) 0, hMR _ (Or.inl hy) 1,
          hMR _ (Or.inl hy) 2⟩
    obtain ⟨y, hΦy, h0, h1, h2⟩ := key
    simp only [Ψ, comp_apply, hΦy, Knot.coords3_apply, coordMap_apply, S]
    rw [abs_lt] at h0 h1 h2
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> linarith

end CGP.Bridge
