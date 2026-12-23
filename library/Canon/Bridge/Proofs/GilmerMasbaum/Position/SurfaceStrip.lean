/-
Strips about smooth embedded intervals of the standard surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Strips about intervals of the standard surface

A smooth embedded interval of the boundary surface of the rounded handlebody is the axis of a
strip inside any given neighbourhood of it: the interval is continued to a curve of space, pushed
sideways in the tangent planes, retracted along the normal lines of the surface, and the plane is
squeezed into a thin rectangle about the segment.

## Main results

* `Canon.exists_squeeze_segment`: the plane embeds in any neighbourhood of the segment, fixing it.
* `Canon.HandlebodyProfile.exists_strip`.
-/

noncomputable section

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology Matrix

namespace Canon

/-- The plane embeds smoothly into every neighbourhood of the segment `[-1, 1]` of the first axis,
fixing the segment. -/
theorem exists_squeeze_segment {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hsub : ∀ t ∈ Icc (-1 : ℝ) 1, EuclideanSpace.single 0 t ∈ W) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Q ∧ Injective Q ∧ range Q ⊆ W ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Q (EuclideanSpace.single 0 t) = EuclideanSpace.single 0 t := by
  let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => EuclideanSpace.single 0 t
  have ha : Continuous a := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  obtain ⟨ρ, hρ, hρW⟩ := (isCompact_Icc.image ha).exists_thickening_subset_open hW
    (by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht)
  obtain ⟨f, hf, hfd, hfl, hfu⟩ :=
    exists_bounded_squeeze (show (1 : ℝ) < 1 + ρ / 2 by linarith)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  let h : ℝ → ℝ := fun x => -f (-f x)
  have hhd : ∀ x, HasDerivAt h (deriv f (-f x) * deriv f x) x := fun x => by
    have h1 := (hf.differentiable (by simp) x).hasDerivAt.neg
    have := ((hf.differentiable (by simp) (-f x)).hasDerivAt.comp x h1).neg
    exact this.congr_deriv (by ring)
  have hhm : StrictMono h := fun x y hxy => neg_lt_neg (hfm (neg_lt_neg (hfm hxy)))
  have hhb : ∀ x, |h x| < 1 + ρ / 2 := fun x => by
    rw [abs_lt]
    refine ⟨neg_lt_neg (hfu _), ?_⟩
    have hx := hfu x
    rcases le_or_gt (-f x) 1 with hc | hc
    · show -f (-f x) < _
      rw [hfl _ hc]; linarith
    · have h1 := hfm hc
      rw [hfl 1 le_rfl] at h1
      show -f (-f x) < _
      linarith
  let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    !₂[h (p 0), squeezeLine (ρ / 2) (p 1)]
  have hQ : ContDiff ℝ ∞ Q := contDiff_piLp' 2 fun i => by
    have hh : ContDiff ℝ ∞ h := (hf.comp hf.neg).neg
    fin_cases i
    · exact hh.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    · exact (contDiff_squeezeLine _).comp
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hQd : ∀ p, Injective (fderiv ℝ Q p) := fun p => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hc : ∀ i, fderiv ℝ (fun q => Q q i) p v = 0 := fun i => by
      have := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp p
        (hQ.differentiable (by simp) p).hasFDerivAt).fderiv
      refine (DFunLike.congr_fun this v).trans ?_
      simp [hv]
    have h0 : deriv f (-f (p 0)) * deriv f (p 0) * v 0 = 0 := by
      have := ((hhd (p 0)).hasFDerivAt.comp p
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      have h1 := hc 0
      rw [show (fun q => Q q 0) = h ∘ fun q : EuclideanSpace ℝ (Fin 2) => q 0 from rfl] at h1
      rw [← h1]
      erw [this]
      simp [mul_comm]
    have h1 : ρ / 2 * (2 / Real.pi) * (1 / (1 + p 1 ^ 2)) * v 1 = 0 := by
      have := (((Real.hasDerivAt_arctan (p 1)).const_mul
        (ρ / 2 * (2 / Real.pi))).hasFDerivAt.comp p
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      have h1 := hc 1
      rw [show (fun q => Q q 1) = (fun s => ρ / 2 * (2 / Real.pi) * Real.arctan s) ∘
        fun q : EuclideanSpace ℝ (Fin 2) => q 1 from rfl] at h1
      rw [← h1]
      erw [this]
      simp [mul_comm]
    ext i
    fin_cases i
    · simpa [(hfd _).ne'] using h0
    · have : ρ / 2 * (2 / Real.pi) * (1 / (1 + p 1 ^ 2)) ≠ 0 := by positivity
      simpa using (mul_eq_zero.1 h1).resolve_left this
  refine ⟨Q, fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hQ.contMDiff.contMDiffAt) ?_,
    fun p q hpq => ?_, ?_, fun t ht => ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ⟨hQd p, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Q p).toLinearMap)).1 (hQd p)⟩
  · ext i
    fin_cases i
    · exact hhm.injective (by simpa [Q] using congrArg (· 0) hpq)
    · exact (strictMono_squeezeLine hρ2).injective (by simpa [Q] using congrArg (· 1) hpq)
  · rintro _ ⟨p, rfl⟩
    refine hρW (mem_thickening_iff.2
      ⟨a (max (-1) (min 1 (h (p 0)))), ⟨_, ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have h0 := abs_lt.1 (hhb (p 0))
    have h1 := abs_lt.1 (abs_squeezeLine_lt hρ2 (p 1))
    have hm : |h (p 0) - max (-1) (min 1 (h (p 0)))| < ρ / 2 := by
      rw [abs_lt]
      rcases le_total 1 (h (p 0)) with hc | hc
      · rw [min_eq_left hc, max_eq_right (by norm_num)]
        constructor <;> linarith
      · rw [min_eq_right hc]
        rcases le_total (-1 : ℝ) (h (p 0)) with hd | hd
        · rw [max_eq_right hd]
          constructor <;> linarith
        · rw [max_eq_left hd]
          constructor <;> linarith
    rw [EuclideanSpace.dist_eq]
    refine (Real.sqrt_lt' hρ).2 ?_
    simp only [Fin.sum_univ_two, Q, a]
    simp [Real.dist_eq, sq_abs]
    nlinarith [sq_abs (h (p 0) - max (-1) (min 1 (h (p 0)))), abs_lt.1 hm]
  · have h1 : f t = t := hfl t ht.2
    have h2 : h t = t := by simp [h, h1, hfl (-t) (by linarith [ht.1])]
    ext i
    fin_cases i <;> simp [Q, h2, squeezeLine_zero]

namespace HandlebodyProfile

open RegularFunction StandardCollar

variable {g : ℕ}

/-- **A strip about an interval.**  A smooth embedded interval of the standard surface is the axis
of an injective local diffeomorphism of the plane into any given neighbourhood of it. -/
theorem exists_strip {γ : ℝ → Surface g}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (hv : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (hi : InjOn γ (Icc (-1) 1)) {U : Set (Surface g)} (hU : IsOpen U)
    (hγU : MapsTo γ (Icc (-1) 1) U) :
    ∃ E : EuclideanSpace ℝ (Fin 2) → Surface g, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E ∧
      Injective E ∧ range E ⊆ U ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, E (EuclideanSpace.single 0 t) = γ t := by
  obtain ⟨c, hc, hcγ⟩ := exists_contDiff_eqOn_Icc (u := fun t => incl (γ t)) (by norm_num)
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_incl.comp_contMDiffOn hγ))
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn
  have hvel : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ w : EuclideanSpace ℝ (Fin 2),
      w ≠ 0 ∧ deriv c t = differential (𝓡 2) (𝓡 3) incl (γ t) w := fun t ht => by
    refine ⟨mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t (1 : ℝ), fun h => hv t ht ?_, ?_⟩
    · exact ContinuousLinearMap.ext_ring h
    · have e := mfderiv_comp_mfderivWithin t (contMDiff_incl.mdifferentiableAt (n := ∞) (by simp))
        ((hγ t ht).mdifferentiableWithinAt (by simp)) (hI t ht)
        (g := (incl : Surface g → EuclideanSpace ℝ (Fin 3)))
      have e1 : derivWithin c (Icc (-1) 1) t = deriv c t :=
        ((hc.differentiable (by simp)) t).derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
      rw [← e1, derivWithin_congr hcγ (hcγ ht), ← fderivWithin_derivWithin,
        ← mfderivWithin_eq_fderivWithin]
      exact DFunLike.congr_fun e 1
  let ν : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    WithLp.toLp 2 ((gradient g (c t)).ofLp ⨯₃ (deriv c t).ofLp)
  have hν : ContDiff ℝ ∞ ν := by
    have hd : ContDiff ℝ ∞ (deriv c) := hc.deriv'
    have hp : ∀ i, ContDiff ℝ ∞ fun t => gradient g (c t) i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp
        ((contDiff_gradient g).comp hc)
    have hq : ∀ i, ContDiff ℝ ∞ fun t => deriv c t i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp hd
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [ν, cross_apply] <;>
      exact ((hp _).mul (hq _)).sub ((hp _).mul (hq _))
  have hindep : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a b k : ℝ,
      a • deriv c t + b • ν t = k • gradient g (c t) → a = 0 ∧ b = 0 := fun t ht a b k h => by
    obtain ⟨w, hw0, hw⟩ := hvel t ht
    have hG : gradient g (c t) ≠ 0 := by rw [hcγ ht]; exact gradient_ne_zero g (γ t)
    have hD : deriv c t ≠ 0 := hw ▸ fun e => hw0
      ((injective_iff_map_eq_zero _).1 (injective_differential_incl (γ t)) _ e)
    have hGD : ∀ α β : ℝ, α • gradient g (c t) + β • deriv c t = 0 → α = 0 ∧ β = 0 := fun α β e => by
      have e' := congrArg (fderiv ℝ (rounded g) (c t)) e
      rw [map_add, map_smul, map_smul, fderiv_gradient, hw, map_zero] at e'
      erw [hcγ ht, fderiv_rounded_differential_incl] at e'
      simp [gradient_ne_zero] at e'
      subst e'
      exact ⟨rfl, by simpa [hD] using e⟩
    have hν0 : (gradient g (c t)).ofLp ⨯₃ (deriv c t).ofLp ≠ 0 := by
      rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
      exact fun α β e => hGD α β (WithLp.ofLp_injective 2 (by simpa using e))
    have h' := congrArg
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        ((gradient g (c t)).ofLp ⨯₃ (deriv c t).ofLp) ⬝ᵥ v.ofLp) h
    simp only [ν, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at h'
    rw [dotProduct_comm _ (deriv c t).ofLp, dotProduct_comm _ (gradient g (c t)).ofLp,
      dot_cross_self, dot_self_cross, mul_zero, mul_zero, zero_add] at h'
    obtain rfl : b = 0 :=
      (mul_eq_zero.1 h').resolve_right fun e => hν0 (dotProduct_self_eq_zero.1 e)
    refine ⟨((hGD (-k) a (by rw [neg_smul, ← h]; simp)).2), rfl⟩
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun p => c (p 0) + p 1 • ν (p 0)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (hc.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).add
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.smul
        (hν.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff))
  obtain ⟨hwpos, hwinj, hwbij, -⟩ := width_spec g
  let G : EuclideanSpace ℝ (Fin 3) → Surface g × ℝ := invFunOn (normalMap g) (band g)
  have hG := fun y (hy : y ∈ band g) => map_nhds_and_contMDiffAt_invFunOn (isOpen_band g)
    (contMDiff_normalMap g).contMDiffOn hwinj hy (hwbij y hy)
  have hGl : ∀ y ∈ band g, G (normalMap g y) = y := hwinj.leftInvOn_invFunOn
  let T : EuclideanSpace ℝ (Fin 2) → Surface g := fun p => (G (Φ p)).1
  have hbase : ∀ t ∈ Icc (-1 : ℝ) 1, ((γ t, (0 : ℝ)) : Surface g × ℝ) ∈ band g ∧
      Φ (EuclideanSpace.single 0 t) = normalMap g (γ t, 0) := fun t ht =>
    ⟨⟨mem_univ _, by constructor <;> linarith⟩, by simp [Φ, normalMap, hcγ ht]⟩
  have hTt : ∀ t ∈ Icc (-1 : ℝ) 1, T (EuclideanSpace.single 0 t) = γ t := fun t ht => by
    simp only [T, (hbase t ht).2, hGl _ (hbase t ht).1]
  have hloc : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ T (EuclideanSpace.single 0 t) := fun t ht => by
    obtain ⟨hyb, hy⟩ := hbase t ht
    set p := EuclideanSpace.single (0 : Fin 2) t
    have hN : normalMap g '' band g ∈ 𝓝 (Φ p) := by
      rw [hy, ← (hG _ hyb).1]
      exact image_mem_map ((isOpen_band g).mem_nhds hyb)
    have hev : ∀ᶠ q in 𝓝 p, Φ q ∈ normalMap g '' band g :=
      hΦ.continuous.continuousAt hN
    have hsm : ∀ᶠ q in 𝓝 p,
        ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ (G ∘ Φ) q := by
      filter_upwards [hev] with q ⟨y, hyq, e⟩
      exact ContMDiffAt.comp q (e ▸ (hG y hyq).2) hΦ.contMDiff.contMDiffAt
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (hsm.mono fun q hq => contMDiffAt_fst.comp q hq) ?_
    have hGΦ : (G ∘ Φ) p = (γ t, (0 : ℝ)) := by rw [comp_apply, hy]; exact hGl _ hyb
    have hd := hsm.self_of_nhds.mdifferentiableAt (by simp)
    have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) T p) := by
      refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv => ?_
      have e1 : mfderiv (𝓡 2) (𝓡 2) T p v =
          (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (G ∘ Φ) p v).1 := by
        erw [mfderiv_comp_apply p mdifferentiableAt_fst hd, mfderiv_fst]
        rfl
      have e2 : fderiv ℝ Φ p v = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (γ t, (0 : ℝ))
          (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (G ∘ Φ) p v) := by
        have he : Φ =ᶠ[𝓝 p] normalMap g ∘ (G ∘ Φ) := by
          filter_upwards [hev] with q ⟨y, hyq, e⟩
          simp only [comp_apply, ← e, hGl y hyq]
        rw [← mfderiv_eq_fderiv, he.mfderiv_eq]
        erw [mfderiv_comp_apply p ((contMDiff_normalMap g).mdifferentiableAt (by simp)) hd]
        rw [hGΦ]
      have e3 : fderiv ℝ Φ p v = v 0 • deriv c t + v 1 • ν t := by
        have h0 := (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := p)
        have h1 := (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := p)
        have := (((hc.differentiable (by simp) (p 0)).hasDerivAt.hasFDerivAt.comp p h0).add
          (h1.smul ((hν.differentiable (by simp) (p 0)).hasFDerivAt.comp p h0))).fderiv
        refine (DFunLike.congr_fun this v).trans ?_
        simp [p]
      generalize mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (G ∘ Φ) p v = z at e1 e2
      have hz : z.1 = 0 := e1.symm.trans hv
      have hl : (fun s => normalMap g (γ t, s)) =
          fun s => incl (γ t) + s • gradient g (incl (γ t)) := rfl
      erw [mfderiv_prod_eq_add_apply ((contMDiff_normalMap g).mdifferentiableAt (by simp)), hz,
        map_zero, zero_add, hl, mfderiv_eq_fderiv, ((hasDerivAt_id (0 : ℝ)).smul_const
          (gradient g (incl (γ t))) |>.const_add (incl (γ t))).hasFDerivAt.fderiv] at e2
      have e4 : v 0 • deriv c t + v 1 • ν t = z.2 • gradient g (c t) := by
        rw [← e3, e2, hcγ ht]; simp; rfl
      obtain ⟨h0, h1⟩ := hindep t ht _ _ _ e4
      refine (PiLp.ext fun i => ?_ : v = (0 : EuclideanSpace ℝ (Fin 2)))
      fin_cases i <;> [exact h0; exact h1]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((show EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 2) (𝓡 2) T p)).toLinearMap)).1 hinj⟩
  let L := {p | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ T p}
  have hL : IsOpen L := isOpen_iff_mem_nhds.2 fun p ⟨φ, hp, hφ⟩ =>
    mem_of_superset (φ.open_source.mem_nhds hp) fun q hq => ⟨φ, hq, hφ⟩
  let K := (fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t) '' Icc (-1) 1
  have hK : IsCompact K := by
    refine isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  have hKL : K ⊆ L := by rintro _ ⟨t, ht, rfl⟩; exact hloc t ht
  have hKi : InjOn T K := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    rw [hTt t ht, hTt s hs] at h
    rw [hi ht hs h]
  obtain ⟨W, hW, hKW, hWi⟩ := hKi.exists_isOpen_superset hK
    (fun p hp => (hKL hp).contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨φ, hp', hφ⟩ := hKL hp
      exact ⟨_, φ.open_source.mem_nhds hp', φ.injOn.congr fun q hq => (hφ hq).symm⟩
  have hTL : ContinuousOn T L := fun p hp =>
    (IsLocalDiffeomorphAt.contMDiffAt hp).continuousAt.continuousWithinAt
  obtain ⟨Q, hQ, hQi, hQW, hQt⟩ := exists_squeeze_segment
    (hW.inter (hTL.isOpen_inter_preimage hL hU)) fun t ht =>
      ⟨hKW ⟨t, ht, rfl⟩, hloc t ht, by rw [mem_preimage, hTt t ht]; exact hγU ht⟩
  refine ⟨T ∘ Q, fun p => (hQ p).comp (g := T) (hg := (hQW (mem_range_self p)).2.1),
    fun p q h => hQi (hWi (hQW (mem_range_self p)).1 (hQW (mem_range_self q)).1 h), ?_,
    fun t ht => by rw [comp_apply, hQt t ht, hTt t ht]⟩
  rintro _ ⟨p, rfl⟩
  exact (hQW (mem_range_self p)).2.2

end HandlebodyProfile

end Canon
