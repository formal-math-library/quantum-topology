/-
Frames of two tori that are positive multiples of the velocities of the circles near common points.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FrameHomotopy

/-!
# Diagonal frames

Two families of circles have common points on all pairs of circles with the same index but one.
There are coordinate frames of the two tori that are standard at the common points of the tori and
multiples of the velocities of the circles at the tuples that contain the given common points.

## Main results

* `FarFloer.Signs.exists_diagonalFrames`: the frames.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

section Functions

variable {d : ℕ}

/-- Positive functions on the circle with given values at finitely many points, joined to the
constant one. -/
theorem exists_scaling {P : Set Circle} (hP : P.Finite) {r : Circle → ℝ} (hr : ∀ s ∈ P, 0 < r s) :
    ∃ m : ℝ → Circle → ℝ, (ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 (Circle.exp p.2)) ∧
      (∀ t s, 0 < m t s) ∧ (∀ s, m 0 s = 1) ∧ ∀ s ∈ P, m 1 s = r s := by
  obtain ⟨M, hM, hMd, hM0, hM1⟩ := exists_matrixHomotopy (n := Fin 1) (d := 1)
    (hP.image fun s (_ : Fin 1) => s) (fun σ => Matrix.of fun _ _ => √(r (σ 0))) (by
      rintro _ ⟨s, hs, rfl⟩
      simpa using hr s hs)
  refine ⟨fun t s => M t (fun _ => s) 0 0 ^ 2, ((hM 0 0).comp (contDiff_fst.prodMk
    (contDiff_pi.2 fun _ => contDiff_snd))).pow 2, fun t s => ?_, fun s => by simp [hM0],
    fun s hs => ?_⟩
  · have h := hMd t fun _ => s
    rw [Matrix.det_fin_one] at h
    positivity
  · beta_reduce
    rw [hM1 (fun _ => s) ⟨s, hs, rfl⟩]
    exact Real.sq_sqrt (hr s hs).le

/-- A smooth function on a torus that is zero where all coordinates but one have given values and
one at finitely many other points. -/
theorem exists_torusCutoff {P : Set (Fin d → Circle)} (hP : P.Finite) (i : Fin d)
    (s : Fin d → Circle) : ∃ χ : (Fin d → Circle) → ℝ,
      (ContDiff ℝ ∞ fun φ : Fin d → ℝ => χ fun k => Circle.exp (φ k)) ∧
      (∀ σ, (∀ k, k ≠ i → σ k = s k) → χ σ = 0) ∧
      ∀ σ ∈ P, ¬ (∀ k, k ≠ i → σ k = s k) → χ σ = 1 := by
  set h : (Fin d → Circle) → ℝ := fun σ =>
    ∑ k ∈ Finset.univ.erase i, Complex.normSq ((σ k : ℂ) - s k) with hh
  have h0 : ∀ σ, 0 ≤ h σ := fun σ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hpos : ∀ σ, ¬ (∀ k, k ≠ i → σ k = s k) → 0 < h σ := fun σ hσ => by
    refine lt_of_le_of_ne (h0 σ) fun he => hσ fun k hk => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 he.symm k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    exact Circle.ext (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h1))
  obtain ⟨c, hc, hcP⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    ((Filter.eventually_all_finite hP).2 fun σ _ => (show ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ¬ (∀ k, k ≠ i → σ k = s k) → c ≤ h σ from by
        by_cases hσ : ∀ k, k ≠ i → σ k = s k
        · exact Filter.Eventually.of_forall fun c hc => absurd hσ hc
        · exact ((eventually_le_nhds (hpos σ hσ)).filter_mono nhdsWithin_le_nhds).mono
            fun c hc _ => hc))).exists
  have hc0 : (0 : ℝ) < c := hc
  refine ⟨fun σ => Real.smoothTransition (h σ / c), Real.smoothTransition.contDiff.comp
    (ContDiff.div_const (ContDiff.sum fun k _ => ?_) c), fun σ hσ => ?_, fun σ hσP hσ => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun φ : Fin d → ℝ => ((Circle.exp (φ k) : ℂ) - s k) := by
      simp only [Circle.coe_exp]
      exact (((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)).mul
        contDiff_const).cexp).sub contDiff_const
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h1)).add
      ((Complex.imCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h1))
  · have h1 : h σ = 0 := Finset.sum_eq_zero fun k hk => by
      rw [hσ k (Finset.ne_of_mem_erase hk), sub_self, map_zero]
    simp [h1]
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hc0).2 (hcP σ hσP hσ))

end Functions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {i : Fin d}

/-- The points on the circles of a tuple whose points but for one are on the circles with their
index. -/
theorem apply_torusParam_of_mem (hc : IsCurveFamily c) {P : Fin d → S}
    (hP : ∀ k, k ≠ i → P k ∈ range (c k))
    (hmem : (mk P : SymmetricProductSpace S d) ∈ torus (range ∘ c)) (k : Fin d) :
    c k (torusParam c (mk P) k) = P k := by
  obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hmem
  obtain ⟨π, hπ⟩ := (mk_eq_mk_iff (fun k => c k (σ k)) P).1 hσ
  have h1 : ∀ k, P k = c (π k) (σ (π k)) := congrFun hπ
  have h2 : ∀ k, k ≠ i → π k = k := fun k hk => by
    by_contra h2
    exact disjoint_left.1 (hc.disjoint h2) ⟨_, (h1 k).symm⟩ (hP k hk)
  have h3 : π k = k := by
    rcases eq_or_ne k i with rfl | hk
    · by_contra h3
      exact h3 (π.injective (h2 _ h3))
    · exact h2 k hk
  rw [← hσ, torusParam_apply hc, h1, h3]

/-- The parameters of a common point of the tori that contains given common points of all pairs of
circles but one match. -/
theorem apply_eq_of_mk_eq (hb : IsCurveFamily b) {s t : Fin d → Circle}
    (hst : ∀ k, k ≠ i → a k (s k) = b k (t k)) {σ τ : Fin d → Circle}
    (h : (mk fun k => a k (σ k) : SymmetricProductSpace S d) = mk fun k => b k (τ k))
    (hσ : ∀ k, k ≠ i → σ k = s k) :
    (∀ k, a k (σ k) = b k (τ k)) ∧ ∀ k, k ≠ i → τ k = t k := by
  have h1 := apply_torusParam_of_mem (i := i) hb (P := fun k => a k (σ k))
    (fun k hk => ⟨t k, by rw [hσ k hk, hst k hk]⟩) (h ▸ ⟨_, fun k => mem_range_self (τ k), rfl⟩)
  rw [h, torusParam_apply hb] at h1
  exact ⟨fun k => (h1 k).symm,
    fun k hk => hb.injective k ((h1 k).trans (by rw [hσ k hk, hst k hk]))⟩

/-- **Diagonal frames.** -/
theorem exists_diagonalFrames (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {s t : Fin d → Circle} (hst : ∀ k, k ≠ i → a k (s k) = b k (t k)) :
    ∃ F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧
      (∃ μ : Fin d → Circle → ℝ, ∀ σ, (∀ k, k ≠ i → σ k = s k) → ∀ v,
        F.frameα (SymmetricProductSpace.mk fun k => a k (σ k)) v =
          torusVector SymmetricProductSpace.mk a σ fun k => μ k (σ k) * v k) ∧
      (∀ τ, (∀ k, k ≠ i → τ k = t k) → ∀ v,
        F.frameβ (SymmetricProductSpace.mk fun k => b k (τ k)) v =
          torusVector SymmetricProductSpace.mk b τ v) ∧
      ∀ σ τ : Fin d → Circle, (∀ k, k ≠ i → σ k = s k) → (∀ k, a k (σ k) = b k (τ k)) → ∀ k,
        F.angle (SymmetricProductSpace.mk fun k => a k (σ k)) k =
          Complex.arg (velocity (a k) (σ k) / velocity (b k) (τ k)) := by
  classical
  set I := torus (range ∘ a) ∩ torus (range ∘ b) with hI
  have hfin : I.Finite := finite_generators ha hb hab
  choose ψ A B hψ hA hB hAB using fun x (hx : x ∈ I) => exists_crossing_frame ha hb hab hx
  -- the parameters of the common points match
  have hmatch : ∀ x ∈ I, (∀ k, k ≠ i → torusParam a x k = s k) →
      (∀ k, a k (torusParam a x k) = b k (torusParam b x k)) ∧
        ∀ k, k ≠ i → torusParam b x k = t k := fun x hx h => by
    obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hx.1
    obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus hx.2
    have h1 : torusParam a x = σ := by rw [← hσ, torusParam_apply ha]
    have h2 : torusParam b x = τ := by rw [← hτ, torusParam_apply hb]
    rw [h1] at h ⊢
    rw [h2]
    exact apply_eq_of_mk_eq hb hst (hσ.trans hτ.symm) h
  have hmatch' : ∀ x ∈ I, (∀ k, k ≠ i → torusParam b x k = t k) →
      ∀ k, k ≠ i → torusParam a x k = s k := fun x hx h => by
    obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hx.1
    obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus hx.2
    have h1 : torusParam a x = σ := by rw [← hσ, torusParam_apply ha]
    have h2 : torusParam b x = τ := by rw [← hτ, torusParam_apply hb]
    rw [h2] at h
    rw [h1]
    exact (apply_eq_of_mk_eq ha (fun k hk => (hst k hk).symm) (hτ.trans hσ.symm) h).2
  -- the scaling of the velocities
  let r : Fin d → Circle → ℝ := fun k s =>
    ‖velocity (b k) (invFun (b k) (a k s))‖ / ‖velocity (a k) s‖
  have hr : ∀ k s, 0 < r k s := fun k s =>
    div_pos (norm_pos_iff.2 (hb.velocity_ne_zero k _)) (norm_pos_iff.2 (ha.velocity_ne_zero k s))
  choose m hm hmpos hm0 hm1 using fun k => exists_scaling
    (hfin.image fun x => torusParam a x k) (r := r k) fun s _ => hr k s
  let D : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ := fun u σ =>
    Matrix.diagonal fun k => m k u (σ k)
  have hDd : ∀ u σ, 0 < (D u σ).det := fun u σ => by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun k _ => hmpos k u (σ k)
  have hDs : ∀ k l, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
      D p.1 (fun k => Circle.exp (p.2 k)) k l := fun k l => by
    by_cases h : k = l
    · subst h
      simp only [D, Matrix.diagonal_apply_eq]
      exact (hm k).comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ k).comp contDiff_snd))
    · simp only [D, Matrix.diagonal_apply_ne _ h]
      exact contDiff_const
  -- the matrices away from the given common points
  have hdet : ∀ (N : ∀ x ∈ I, Matrix (Fin d) (Fin d) ℝ), (∀ x hx, 0 < (N x hx).det) →
      ∀ x, 0 < (if hx : x ∈ I then N x hx else 1).det := fun N hN x => by
    split_ifs with hx
    · exact hN x hx
    · simp
  obtain ⟨χa, hχas, hχa0, hχa1⟩ := exists_torusCutoff (hfin.image (torusParam a)) i s
  obtain ⟨χb, hχbs, hχb0, hχb1⟩ := exists_torusCutoff (hfin.image (torusParam b)) i t
  obtain ⟨Na, hNas, hNad, hNa0, hNa1⟩ := exists_matrixHomotopy (hfin.image (torusParam a))
    (fun σ => (D 1 σ)⁻¹ * if hx : (mk fun k => a k (σ k)) ∈ I then A _ hx else 1) fun σ _ => by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_pos (inv_pos.2 (hDd 1 σ)) (hdet A hA _)
  obtain ⟨Nb, hNbs, hNbd, hNb0, hNb1⟩ := exists_matrixHomotopy (hfin.image (torusParam b))
    (fun σ => if hx : (mk fun k => b k (σ k)) ∈ I then B _ hx else 1) fun σ _ => hdet B hB _
  have hcut : ∀ {N : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ} {χ : (Fin d → Circle) → ℝ},
      (∀ k l, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => N p.1 (fun k => Circle.exp (p.2 k)) k l) →
      (ContDiff ℝ ∞ fun φ : Fin d → ℝ => χ fun k => Circle.exp (φ k)) →
      ∀ k l, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => N (p.1 * χ fun k => Circle.exp (p.2 k))
        (fun k => Circle.exp (p.2 k)) k l := fun hN hχ k l =>
    (hN k l).comp ((contDiff_fst.mul (hχ.comp contDiff_snd)).prodMk contDiff_snd)
  let Ma : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ := fun u σ => D u σ * Na (u * χa σ) σ
  let Mb : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ := fun u σ => Nb (u * χb σ) σ
  have hMas : ∀ k l, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
      Ma p.1 (fun k => Circle.exp (p.2 k)) k l := fun k l => by
    simp only [Ma, Matrix.mul_apply]
    exact ContDiff.sum fun j _ => (hDs k j).mul (hcut hNas hχas j l)
  have hMbs := hcut hNbs hχbs
  have hMad : ∀ u σ, (Ma u σ).det ≠ 0 := fun u σ => by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hDd u σ).ne' (hNad _ σ)
  have hMbd : ∀ u σ, (Mb u σ).det ≠ 0 := fun u σ => hNbd _ σ
  have hMa0 : ∀ σ σ', Ma 0 σ = Ma 0 σ' := fun σ σ' => by
    simp only [Ma, D, hm0, zero_mul, hNa0]
  have hMb0 : ∀ σ σ', Mb 0 σ = Mb 0 σ' := fun σ σ' => by simp only [Mb, zero_mul, hNb0]
  have hat : ∀ {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}, (∀ k l, ContDiff ℝ ∞
      fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) k l) → ∀ k l, ContDiff ℝ ∞
        fun φ : Fin d → ℝ => M 1 (fun k => Circle.exp (φ k)) k l := fun hM k l =>
    (hM k l).comp (contDiff_const.prodMk contDiff_id)
  -- the matrices at the given common points and at the others
  have hMa1 : ∀ σ, (∀ k, k ≠ i → σ k = s k) → Ma 1 σ = D 1 σ := fun σ hσ => by
    simp only [Ma, hχa0 σ hσ, mul_zero, hNa0, mul_one]
  have hMb1 : ∀ σ, (∀ k, k ≠ i → σ k = t k) → Mb 1 σ = 1 := fun σ hσ => by
    simp only [Mb, hχb0 σ hσ, mul_zero, hNb0]
  have hMaI : ∀ x hx, ¬ (∀ k, k ≠ i → torusParam a x k = s k) →
      Ma 1 (torusParam a x) = A x hx := fun x hx h => by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx.1
    have h1 : σ ∈ torusParam a '' I := ⟨_, hx, torusParam_apply ha σ⟩
    rw [torusParam_apply ha] at h ⊢
    simp only [Ma, hχa1 σ h1 h, mul_one, hNa1 σ h1, dif_pos hx]
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (hDd 1 σ).ne'.isUnit, one_mul]
  have hMbI : ∀ x hx, ¬ (∀ k, k ≠ i → torusParam b x k = t k) →
      Mb 1 (torusParam b x) = B x hx := fun x hx h => by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx.2
    have h1 : σ ∈ torusParam b '' I := ⟨_, hx, torusParam_apply hb σ⟩
    rw [torusParam_apply hb] at h ⊢
    simp only [Mb, hχb1 σ h1 h, mul_one, hNb1 σ h1, dif_pos hx]
  have h1 : ∀ (c : Fin d → Circle → S) (σ : Fin d → Circle) (w : Fin d → ℝ) (v : Fin d → ℂ),
      torusFrame c σ (Matrix.diagonal w) v =
        torusVector SymmetricProductSpace.mk c σ fun k => w k * v k := fun c σ w v => by
    rw [torusFrame_apply, Matrix.diagonal_map (f := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero]
    exact congrArg _ (funext fun k => Matrix.mulVec_diagonal _ _ _)
  have h2 : ∀ (c : Fin d → Circle → S) (σ : Fin d → Circle) (v : Fin d → ℂ),
      torusFrame c σ 1 v = torusVector SymmetricProductSpace.mk c σ v := fun c σ v => by
    rw [← Matrix.diagonal_one, h1]
    simp
  set f : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun x =>
    torusFrame a (torusParam a x) (Ma 1 (torusParam a x)) with hf
  set g : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun x =>
    torusFrame b (torusParam b x) (Mb 1 (torusParam b x)) with hg
  set φ : SymmetricProductSpace S d → Fin d → ℝ := fun x =>
    if ∀ k, k ≠ i → torusParam a x k = s k then fun k =>
      Complex.arg (velocity (a k) (torusParam a x k) / velocity (b k) (torusParam b x k))
    else if hx : x ∈ I then ψ x hx else 0 with hφ
  have hfσ : ∀ σ, (∀ k, k ≠ i → σ k = s k) → ∀ v,
      f (SymmetricProductSpace.mk fun k => a k (σ k)) v =
        torusVector SymmetricProductSpace.mk a σ fun k => m k 1 (σ k) * v k := by
    intro σ hσ v
    simp only [hf, torusParam_apply ha, hMa1 σ hσ]
    exact h1 a σ _ v
  have hgσ : ∀ σ, (∀ k, k ≠ i → σ k = t k) → ∀ v,
      g (SymmetricProductSpace.mk fun k => b k (σ k)) v =
        torusVector SymmetricProductSpace.mk b σ v := by
    intro σ hσ v
    simp only [hg, torusParam_apply hb, hMb1 σ hσ]
    exact h2 b σ v
  have hφσ : ∀ σ τ : Fin d → Circle, (∀ k, k ≠ i → σ k = s k) → (∀ k, a k (σ k) = b k (τ k)) →
      ∀ k, φ (SymmetricProductSpace.mk fun k => a k (σ k)) k =
        Complex.arg (velocity (a k) (σ k) / velocity (b k) (τ k)) := by
    intro σ τ hσ h k
    have h3 : torusParam b (SymmetricProductSpace.mk fun k => a k (σ k)) = τ := by
      rw [funext h, torusParam_apply hb]
    have h4 := torusParam_apply ha σ
    simp only [hφ, h4, h3, if_pos hσ]
  have hgen : ∀ x ∈ I, IsGeneric (φ x) := fun x hx k n h => by
    by_cases hx' : ∀ k, k ≠ i → torusParam a x k = s k
    · simp only [hφ, if_pos hx'] at h
      refine (Index.im_div_ne_zero (hab k k _ _ ((hmatch x hx hx').1 k))).1 ?_
      rw [← Complex.norm_mul_sin_arg, h, Real.sin_int_mul_pi, mul_zero]
    · simp only [hφ, if_neg hx', dif_pos hx] at h
      exact hψ x hx k n h
  have hrot : ∀ x ∈ I, ∀ v, f x v = g x (TR.endRotation (φ x) 1 v) := fun x hx v => by
    by_cases hx' : ∀ k, k ≠ i → torusParam a x k = s k
    · obtain ⟨hcross, hxb⟩ := hmatch x hx hx'
      simp only [hf, hg, hMa1 _ hx', hMb1 _ hxb]
      refine (h1 a _ _ v).trans (Eq.trans ?_ (h2 b _ _).symm)
      rw [torusVector, torusVector, funext hcross]
      refine congrArg _ (funext fun k => ?_)
      have hφk : φ x k = Complex.arg
          (velocity (a k) (torusParam a x k) / velocity (b k) (torusParam b x k)) := by
        simp only [hφ, if_pos hx']
      set s := torusParam a x k with hs
      set t := torusParam b x k with ht
      have hst : invFun (b k) (a k s) = t := by
        rw [hcross k, leftInverse_invFun (hb.injective k)]
      have h3 : m k 1 s = ‖velocity (b k) t‖ / ‖velocity (a k) s‖ := by
        rw [hm1 k _ ⟨x, hx, rfl⟩, ← hst]
      have ha0 : (‖velocity (a k) s‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha.velocity_ne_zero k s))
      have hb0 := hb.velocity_ne_zero k t
      have h4 := Complex.norm_mul_exp_arg_mul_I (velocity (a k) s / velocity (b k) t)
      have hb1 : (‖velocity (b k) t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb0)
      rw [eq_div_iff hb0, norm_div] at h4
      rw [Complex.ofReal_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hb1] at h4
      simp only [TR.endRotation_apply, h3, hφk, Complex.ofReal_div, Complex.ofReal_one, mul_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff ha0]
      linear_combination -v k * h4
    · simp only [hf, hg, hMaI x hx hx', hMbI x hx fun h => hx' (hmatch' x hx h), hφ, if_neg hx',
        dif_pos hx]
      exact hAB x hx v
  exact ⟨⟨f, g, φ, fun _ _ => bijective_torusFrame ha _ (hMad 1 _),
      fun _ _ => bijective_torusFrame hb _ (hMbd 1 _),
      fun _ hx => image_torusFrame ha has (hMad 1) hx,
      fun _ hx => image_torusFrame hb hbs (hMbd 1) hx,
      fun _ _ hγ hm v => contMDiffOn_torusFrame ha has (hat hMas) hγ hm v,
      fun _ _ hγ hm v => contMDiffOn_torusFrame hb hbs (hat hMbs) hγ hm v, hgen, hrot⟩,
    ⟨extendsLocallyAlong_torusFrame ha has (hat hMas),
      extendsLocallyAlong_torusFrame hb hbs (hat hMbs)⟩,
    isCoordinateFrame_torusFrame ha has hMas hMad hMa0,
    isCoordinateFrame_torusFrame hb hbs hMbs hMbd hMb0, ⟨fun k s => m k 1 s, hfσ⟩, hgσ, hφσ⟩

end FarFloer.Signs

end
