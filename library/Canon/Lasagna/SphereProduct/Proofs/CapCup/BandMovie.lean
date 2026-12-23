/-
Cobordisms of links that move in the band of a solid torus.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.BandPairs
import Canon.Lasagna.SphereProduct.Proofs.Exchange.SaddleExists

/-!
# Movies in a band

Links that move in the band of one solid torus of a tube, with standing parallels of the other
components, are the levels of a function of the time, the angle and the distance from a line of the
band.  If the function is regular at its zeros, they are the levels of a link cobordism.

## Main definitions and results

* `Lasagna.IsBandMovie`: the functions.
* `Lasagna.bandMovie`: the equations of the movie in the tube.
* `Lasagna.IsBandMovie.exists_linkCobordism`: the cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open FurtherProofs.LasagnaAlgebra (mirrorCobordism mem_mirrorCobordism mirrorMap_mirrorMap)

noncomputable section

namespace Lasagna

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **A movie in a band**: a smooth function of the time, the angle and the place, with regular
zeros over a bounded set of places, at rest near and beyond the times `0` and `1`. -/
structure IsBandMovie (g : ℝ × ℝ × ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- It has the period of the circle. -/
  periodic : ∀ t θ y, g (t, θ + 2 * Real.pi, y) = g (t, θ, y)
  /-- Its zeros are bounded. -/
  bounded : ∃ C, ∀ t θ y, g (t, θ, y) = 0 → |y| ≤ C
  /-- Its zeros are regular. -/
  regular : ∀ p, g p = 0 → fderiv ℝ g p ≠ 0
  /-- It is at rest near and beyond the ends. -/
  rest : ∃ δ > 0, ∀ p t, (t ≤ δ → g (t, p) = g (0, p)) ∧ (1 - δ ≤ t → g (t, p) = g (1, p))

variable {n : ℕ} {q : Fin n → ℕ} {j : Fin n} {c : ℝ} {g : ℝ × ℝ × ℝ → ℝ}

/-- The equations of a movie about the line `c` of the band of the `j`-th solid torus, with standing
parallels of the other components. -/
def bandMovie (q : Fin n → ℕ) (j : Fin n) (c : ℝ) (g : ℝ × ℝ × ℝ → ℝ) (i : Fin n)
    (p : ℝ × ℝ × ℂ) : ℂ :=
  if i = j then ⟨g (p.1, p.2.1, p.2.2.re - c), p.2.2.im⟩ else placePolynomial (q i) p.2.2

/-- The standing parallels are those of the movie of a double cover. -/
theorem bandMovie_of_ne {i : Fin n} (hi : i ≠ j) : bandMovie q j c g i = coverMovie q j 0 i :=
  funext fun _ => (if_neg hi).trans (if_neg hi).symm

/-- The differential of the equation in the band. -/
theorem hasFDerivAt_bandMovie (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ × ℂ) :
    ∃ D : ℝ × ℝ × ℂ →L[ℝ] ℂ, HasFDerivAt (bandMovie q j c g j) D p ∧ ∀ u, D u =
      ⟨fderiv ℝ g (p.1, p.2.1, p.2.2.re - c) (u.1, u.2.1, u.2.2.re), u.2.2.im⟩ := by
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℂ => p.2.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd
  have h := ((hg.differentiable (by simp) (p.1, p.2.1, p.2.2.re - c)).hasFDerivAt).comp p
    (hasFDerivAt_fst.prodMk (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd).prodMk
      ((Complex.reCLM.hasFDerivAt.comp p hz).sub_const c)))
  have h' := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p
    (h.prodMk (Complex.imCLM.hasFDerivAt.comp p hz))
  exact ⟨_, h'.congr_of_eventuallyEq (Eventually.of_forall fun p => if_pos rfl), fun u => rfl⟩

/-- **The equations are a movie.** -/
theorem IsBandMovie.isTubeMovie (hg : IsBandMovie g) (q : Fin n → ℕ) (j : Fin n) (c : ℝ) :
    Knot.IsTubeMovie (bandMovie q j c g) where
  contDiff i := by
    by_cases hi : i = j
    · simp only [funext fun p => show bandMovie q j c g i p = _ from if_pos hi]
      have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2 := contDiff_snd.comp contDiff_snd
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        ((hg.contDiff.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
          ((Complex.reCLM.contDiff.comp hz).sub contDiff_const)))).prodMk
            (Complex.imCLM.contDiff.comp hz))
    · simp only [funext fun p => show bandMovie q j c g i p = _ from if_neg hi]
      unfold placePolynomial
      exact contDiff_prod fun x _ => (contDiff_snd.comp contDiff_snd).sub contDiff_const
  periodic i t θ z := by simp [bandMovie, hg.periodic]
  bounded := by
    obtain ⟨C, hC⟩ := hg.bounded
    refine ⟨|C| + |c| + 1, fun i t θ z h => ?_⟩
    by_cases hi : i = j
    · have e : (⟨g (t, θ, z.re - c), z.im⟩ : ℂ) = 0 := (if_pos hi).symm.trans h
      have h₁ := hC t θ _ (congrArg Complex.re e)
      have h₂ : z.im = 0 := congrArg Complex.im e
      have h₃ := Complex.norm_le_abs_re_add_abs_im z
      rw [h₂, abs_zero, add_zero] at h₃
      have h₄ := abs_sub_abs_le_abs_sub z.re c
      linarith [le_abs_self C]
    · obtain ⟨x, -, e⟩ := placePolynomial_eq_zero.1 ((if_neg hi).symm.trans h)
      have h₁ : copyRadius x ≤ 1 := by
        unfold copyRadius
        rw [div_le_one (by positivity)]
        linarith
      have e' : z = (copyRadius x : ℂ) := e
      rw [e', Complex.norm_real, Real.norm_of_nonneg (Strand.copyRadius_pos x).le]
      linarith [abs_nonneg C, abs_nonneg c]
  regular i p hp w := by
    by_cases hi : i = j
    · subst hi
      obtain ⟨D, hD, hDu⟩ := hasFDerivAt_bandMovie (q := q) (j := i) (c := c) hg.contDiff p
      have e : (⟨g (p.1, p.2.1, p.2.2.re - c), p.2.2.im⟩ : ℂ) = 0 := (if_pos rfl).symm.trans hp
      obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ g (p.1, p.2.1, p.2.2.re - c) u ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hg.regular _ (congrArg Complex.re e) (ContinuousLinearMap.ext hn)
      set a := w.re / fderiv ℝ g (p.1, p.2.1, p.2.2.re - c) u
      refine ⟨(a * u.1, a * u.2.1, ⟨a * u.2.2, w.im⟩), ?_⟩
      rw [hD.fderiv, hDu]
      refine Complex.ext ?_ rfl
      show fderiv ℝ g (p.1, p.2.1, p.2.2.re - c) (a • u) = w.re
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
    · rw [bandMovie_of_ne hi] at hp ⊢
      obtain ⟨κ, hκ, D, hD, hDu⟩ := hasFDerivAt_standing hi hp
      rw [hD.fderiv]
      exact ⟨(0, 0, w / κ), (hDu _).trans (mul_div_cancel₀ w hκ)⟩
  rest := by
    obtain ⟨δ, hδ, hrest⟩ := hg.rest
    refine ⟨δ, hδ, fun i p t => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [bandMovie, (hrest (p.1, p.2.re - c) t).1 h]
    · simp only [bandMovie, (hrest (p.1, p.2.re - c) t).2 h]

/-- The differential of the equation in the band at one time. -/
theorem fderiv_bandMovie (hg : IsBandMovie g) (t : ℝ) (p u : ℝ × ℂ) :
    fderiv ℝ (fun p => bandMovie q j c g j (t, p)) p u =
      ⟨fderiv ℝ g (t, p.1, p.2.re - c) (0, u.1, u.2.re), u.2.im⟩ := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_bandMovie (q := q) (j := j) (c := c) hg.contDiff (t, p)
  have h := hD.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  rw [show fderiv ℝ (fun p => bandMovie q j c g j (t, p)) p = _ from h.fderiv]
  exact hDu _

/-- The differential of a level in a chart of the band. -/
theorem fderiv_bandLevel (hg : ContDiff ℝ ∞ g) (t θ κ : ℝ) (w u : ℂ) :
    fderiv ℝ (fun w : ℂ => g (t, θ + 2 * Real.arctan (κ * w.re), w.im)) w u =
      fderiv ℝ g (t, θ + 2 * Real.arctan (κ * w.re), w.im)
        (0, 2 * (1 / (1 + (κ * w.re) ^ 2) * (κ * u.re)), u.im) := by
  have hre := Complex.reCLM.hasFDerivAt (x := w)
  have h := ((hg.differentiable (by simp) (t, θ + 2 * Real.arctan (κ * w.re),
    w.im)).hasFDerivAt).comp w ((hasFDerivAt_const t w).prodMk
      (((((Real.hasDerivAt_arctan (κ * w.re)).comp_hasFDerivAt w
        (hre.const_mul κ)).const_mul 2).const_add θ).prodMk (Complex.imCLM.hasFDerivAt (x := w))))
  rw [show fderiv ℝ (fun w : ℂ => g (t, θ + 2 * Real.arctan (κ * w.re), w.im)) w = _ from h.fderiv]
  rfl

/-- The direction of a level of the plane in the band. -/
theorem discDet_pos {x y κ : ℝ} (hκ : 0 < κ) {u : ℂ} (h₀ : x * (κ * u.re) + y * u.im = 0)
    (h₁ : 0 < y * u.re - x * (κ * u.im)) {a b : ℝ × ℂ} (ha : x * a.1 + y * a.2.re = 1)
    (ha' : a.2.im = 0) (hb : b.2.im = 1) : 0 < Knot.discDet (κ * u.re, ⟨u.im, 0⟩) a b := by
  have e : Knot.discDet (κ * u.re, ⟨u.im, 0⟩) a b * (κ ^ 2 * x ^ 2 + y ^ 2) =
      κ * (y * u.re - x * (κ * u.im)) := by
    simp only [Knot.discDet, ha', hb]
    linear_combination (κ ^ 2 * x * a.2.re - y * a.1) * h₀ +
      (κ * y * u.re - κ ^ 2 * x * u.im) * ha
  refine pos_of_mul_pos_left (b := κ ^ 2 * x ^ 2 + y ^ 2) ?_ (by positivity)
  rw [e]
  exact mul_pos hκ h₁

variable {L : Knot.Link (𝓡 3) E3 n} {T : Knot.Tube L} {m : ℕ} {M : Knot.Link (𝓡 3) E3 m}
  {K : SphereLink}

theorem lt_update_iff {i : Fin n} {x : ℕ} : x < Function.update q j 0 i ↔ i ≠ j ∧ x < q i := by
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simp [hi]

/-- The direction of a link along zeros may be found at one coordinate of each point. -/
theorem isZeroLink_of_exists {f : Fin n → ℝ × ℂ → ℂ}
    (hf : ∀ i θ z, f i (θ + 2 * Real.pi, z) = f i (θ, z)) (hM : M.carrier = T.zeroSet f)
    (h : ∀ k s, ∃ i p v, T i p = M k s ∧ fderiv ℝ (T i) p v = deriv (M k) s ∧ ∀ a b,
      fderiv ℝ (f i) p a = 1 → fderiv ℝ (f i) p b = Complex.I → 0 < Knot.discDet v a b) :
    T.IsZeroLink f M := by
  refine ⟨hM, fun k s i p hp v a b hv ha hb => ?_⟩
  obtain ⟨i', p', v', hp', hv', hpos⟩ := h k s
  have e := hp'.trans hp.symm
  obtain ⟨rfl, -⟩ := T.injective (show T i' (p'.1, p'.2) = T i (p.1, p.2) from e)
  obtain rfl : v' = v := (T.bijective_fderiv i' p').1
    (hv'.trans (hv.symm.trans (by rw [T.fderiv_apply_eq_of_apply_eq e])))
  have hd : fderiv ℝ (f i') p' = fderiv ℝ (f i') p :=
    T.apply_eq_of_apply_eq (f := fderiv ℝ (f i')) (fun θ z => by
      have hs : (fun x : ℝ × ℂ => f i' (x + (2 * Real.pi, 0))) = f i' := funext fun x => by
        rw [← hf i' x.1 x.2]
        congr 1
        exact Prod.ext rfl (add_zero _)
      conv_rhs => rw [← hs, fderiv_comp_add_right]
      congr 1
      exact Prod.ext rfl (add_zero _).symm) e
  exact hpos a b (hd ▸ ha) (hd ▸ hb)

/-- A point of the band in a chart and in the tube of space. -/
theorem tangentMap_bandChart (T : Knot.Tube L) (j : Fin n) {θ κ : ℝ} (w u : ℂ) :
    tangentMap 𝓘(ℝ, LevelSheet.Slice) (𝓡 3) (bandChart T.toSphere j θ κ c)
      (⟨(w, (0 : ℝ)), (u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, LevelSheet.Slice) LevelSheet.Slice) =
        spaceVec (T j (bandPoint θ κ c (w, 0)))
          (fderiv ℝ (T j) (bandPoint θ κ c (w, 0))
            (2 * (1 / (1 + (κ * w.re) ^ 2) * (κ * u.re)), ⟨u.im, 0⟩)) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h := mfderiv_comp_apply (bandPoint θ κ c (w, 0))
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp) (T j (bandPoint θ κ c (w, 0))))
    ((T.contDiff_apply j).contMDiff.mdifferentiable (by simp) _)
    (fderiv ℝ (bandPoint θ κ c) (w, 0) (u, 0))
  rw [mfderiv_eq_fderiv, fderiv_bandPoint] at h
  refine (mfderiv_bandChart T.toSphere j (w, 0) (u, 0)).trans ?_
  rw [fderiv_bandPoint]
  exact h

/-- The strands of a cable of parallels along the components. -/
theorem exists_of_mem_cable {q : Fin n → ℕ} {v : TangentBundle (𝓡 3) S3}
    (hv : v ∈ (cable T.toSphere (q, 0)).tangents) : ∃ i, ∃ x < q i, ∃ θ a : ℝ, 0 < a ∧
      v = spaceVec (T i (θ, (copyRadius x : ℂ)))
        (fderiv ℝ (T i) (θ, (copyRadius x : ℂ)) (a, 0)) := by
  obtain ⟨⟨i, x | x⟩, t, a, ha, rfl⟩ := hv
  · have hγ : HasDerivAt (fun t => T i (1 * t, ((copyRadius x : ℝ) : ℂ)))
        (fderiv ℝ (T i) (1 * t, ((copyRadius x : ℝ) : ℂ)) (1, 0)) t := by
      have h₁ : HasDerivAt (fun t : ℝ => ((1 * t, ((copyRadius x : ℝ) : ℂ)) : ℝ × ℂ)) (1, 0) t := by
        have h := (hasDerivAt_id t).const_mul (1 : ℝ)
        rw [mul_one] at h
        exact h.prodMk (hasDerivAt_const t _)
      exact ((T.contDiff_apply i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₁
    refine ⟨i, x, x.2, 1 * t, a, ha, (velocity_stereoInv_comp hγ.differentiableAt a).trans ?_⟩
    rw [hγ.deriv, ← map_smul]
    simp
  · exact x.elim0

/-- **Links that run along the levels of a movie in a band.** -/
theorem IsBandMovie.isZeroLink (hg : IsBandMovie g) {t : ℝ}
    (hM : K.tangents = GlTwo.RoundLink.tangents ⟨m, M.toSphere⟩)
    (hlev : ∀ x z, ∃ θ κ, 0 < κ ∧ T.toSphere j (x, z) ∈ range (bandChart T.toSphere j θ κ c) ∧
      K.IsPlanarLevel (bandChart T.toSphere j θ κ c) univ
        fun w => g (t, θ + 2 * Real.arctan (κ * w.re), w.im))
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range (T.toSphere j) →
      (v ∈ K.tangents ↔ v ∈ (cable T.toSphere (Function.update q j 0, 0)).tangents)) :
    T.IsZeroLink (fun i p => bandMovie q j c g i (t, p)) M := by
  have hF := hg.isTubeMovie q j c
  have hKM : ∀ x, Knot.stereoInv x ∈ K.carrier ↔ x ∈ M.carrier := fun x => by
    rw [carrier_eq_of_tangents hM, Knot.stereoInv_injective.mem_set_image]
  have hadd : ∀ (p : ℝ × ℝ × ℝ) (x y : ℝ),
      fderiv ℝ g p (0, x, y) = fderiv ℝ g p (0, 1, 0) * x + fderiv ℝ g p (0, 0, 1) * y :=
    fun p x y => by
    rw [mul_comm, mul_comm (fderiv ℝ g p (0, 0, 1)), ← smul_eq_mul, ← smul_eq_mul, ← map_smul,
      ← map_smul, ← map_add]
    simp
  refine isZeroLink_of_exists (fun i θ z => hF.periodic i t θ z) ?_ fun k s => ?_
  · ext x
    rw [← hKM]
    constructor
    · rintro ⟨v, hv, hvx⟩
      by_cases h : v.proj ∈ range (T.toSphere j)
      · obtain ⟨⟨u, z⟩, e⟩ := h
        obtain ⟨θ, κ, -, ⟨⟨w, y⟩, hw⟩, hl⟩ := hlev u z
        have hp := hw.trans (e.trans hvx)
        obtain ⟨h₁, h₂⟩ := (hl.mem_carrier (w, y) (mem_univ _)).1 (hp ▸ ⟨v, hv, hvx⟩)
        exact ⟨j, bandPoint θ κ c (w, y), (if_pos rfl).trans (Complex.ext (by
          simpa [bandPoint] using h₂) h₁), Knot.stereoInv_injective hp⟩
      · obtain ⟨i, x', hx', θ, a, -, rfl⟩ := exists_of_mem_cable ((hoff v h).1 hv)
        exact ⟨i, (θ, copyRadius x'), (if_neg (lt_update_iff.1 hx').1).trans
          (placePolynomial_eq_zero.2 ⟨x', (lt_update_iff.1 hx').2, rfl⟩),
            Knot.stereoInv_injective hvx⟩
    · rintro ⟨i, p, h0, rfl⟩
      by_cases hi : i = j
      · subst hi
        obtain ⟨θ, κ, -, ⟨⟨w, y⟩, hw⟩, hl⟩ := hlev p.1 p.2
        have h₁ : bandMovie q i c g i (t, bandPoint θ κ c (w, y)) = 0 :=
          (T.apply_eq_of_apply_eq (f := fun p => bandMovie q i c g i (t, p)) (hF.periodic i t)
            (Knot.stereoInv_injective hw)).trans h0
        have h₂ := (if_pos rfl).symm.trans h₁
        rw [show Knot.stereoInv (T i p) = _ from hw.symm]
        exact (hl.mem_carrier (w, y) (mem_univ _)).2
          ⟨congrArg Complex.im h₂, by simpa [bandPoint] using congrArg Complex.re h₂⟩
      · obtain ⟨x, hx, e⟩ := placePolynomial_eq_zero.1 ((if_neg hi).symm.trans h0)
        obtain ⟨v, hv, hvx⟩ : Knot.stereoInv (T i p) ∈
            (cable T.toSphere (Function.update q j 0, 0)).carrier := by
          refine (mem_cable_carrier_iff _ _).2
            ⟨⟨i, .inl ⟨x, lt_update_iff.2 ⟨hi, hx⟩⟩⟩, p.1, ?_⟩
          rw [strandCurve_along]
          exact congrArg (fun z => Knot.stereoInv (T i (p.1, z))) e
        refine ⟨v, (hoff v ?_).2 hv, hvx⟩
        rintro ⟨p', e'⟩
        exact hi (T.injective (show T j (p'.1, p'.2) = T i (p.1, p.2) from
          Knot.stereoInv_injective (e'.trans hvx))).1.symm
  · have hV : spaceVec (M k s) (deriv (M k) s) ∈ K.tangents := by
      rw [hM]
      refine ⟨k, s, 1, one_pos, ?_⟩
      rw [← one_smul ℝ (deriv (M k) s)]
      exact (velocity_stereoInv_comp ((M.contDiff k).differentiable (by simp) s) 1).symm
    by_cases h : Knot.stereoInv (M k s) ∈ range (T.toSphere j)
    · obtain ⟨⟨u, z⟩, e⟩ := h
      obtain ⟨θ, κ, hκ, ⟨p, hp⟩, hl⟩ := hlev u z
      obtain ⟨w, u, -, -, h₁, h₂, h₃⟩ :=
        (hl.mem_tangents _ ⟨p, mem_univ _, hp.trans e⟩).1 hV
      rw [tangentMap_bandChart] at h₃
      obtain ⟨h₃, h₄⟩ := spaceVec_injective h₃
      refine ⟨j, _, _, h₃.symm, h₄.symm, fun a b ha hb => ?_⟩
      rw [fderiv_bandMovie hg] at ha hb
      rw [fderiv_bandLevel hg.contDiff, hadd] at h₁ h₂
      have e : 2 * (1 / (1 + (κ * w.re) ^ 2) * (κ * u.re)) =
          2 * (1 / (1 + (κ * w.re) ^ 2) * κ) * u.re := by ring
      rw [e] at h₁ ⊢
      have hp' : (t, (bandPoint θ κ c (w, 0)).1, (bandPoint θ κ c (w, 0)).2.re - c) =
          (t, θ + 2 * Real.arctan (κ * w.re), w.im) := by simp [bandPoint]
      rw [hp', hadd] at ha
      refine discDet_pos (by positivity) h₁ (h₂.trans_eq ?_) (congrArg Complex.re ha)
        (congrArg Complex.im ha) (congrArg Complex.im hb)
      rw [Complex.I_mul_re, Complex.I_mul_im]
      ring
    · obtain ⟨i, x, hx, θ, a, ha, e⟩ := exists_of_mem_cable ((hoff _ h).1 hV)
      obtain ⟨hi, hx⟩ := lt_update_iff.1 hx
      obtain ⟨e₁, e₂⟩ := spaceVec_injective e
      refine ⟨i, _, _, e₁.symm, e₂.symm, fun u v hu hv => ?_⟩
      have h0 : coverMovie q j 0 i (t, θ, (copyRadius x : ℂ)) = 0 :=
        (if_neg hi).trans (placePolynomial_eq_zero.2 ⟨x, hx, rfl⟩)
      obtain ⟨κ, hκ, D, hD, hDu⟩ := hasFDerivAt_standing hi h0
      have hf : ∀ u, fderiv ℝ (fun p => bandMovie q j c g i (t, p)) (θ, (copyRadius x : ℂ)) u =
          0 * (u.1 : ℂ) + κ * u.2 := fun u => by
        rw [bandMovie_of_ne hi, zero_mul, zero_add]
        have h := hD.comp (θ, (copyRadius x : ℂ))
          ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))
        rw [show fderiv ℝ (fun p => coverMovie q j 0 i (t, p)) (θ, (copyRadius x : ℂ)) = _ from
          h.fderiv]
        exact hDu _
      rw [hf] at hu hv
      have h₁ := normSq_mul_discDet (v := (a, 0)) (by simp) hu hv
      exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 hκ)).1 (h₁.symm ▸ ha)

/-- The points of a movie in a band at one time. -/
theorem mem_zeroSet_bandMovie {t : ℝ} {x : E3} :
    x ∈ T.zeroSet (fun i p => bandMovie q j c g i (t, p)) ↔
      Knot.stereoInv x ∈ (cable T.toSphere (Function.update q j 0, 0)).carrier ∨
        ∃ θ y : ℝ, Knot.stereoInv x = T.toSphere j (θ, (c + y : ℝ)) ∧ g (t, θ, y) = 0 := by
  constructor
  · rintro ⟨i, p, h0, rfl⟩
    by_cases hi : i = j
    · subst hi
      have h := (if_pos rfl).symm.trans h0
      have h₁ : p.2 = (c + (p.2.re - c) : ℝ) := Complex.ext (by simp)
        (by simpa using congrArg Complex.im h)
      exact Or.inr ⟨p.1, p.2.re - c, congrArg (fun z => Knot.stereoInv (T i (p.1, z))) h₁,
        congrArg Complex.re h⟩
    · obtain ⟨x, hx, e⟩ := placePolynomial_eq_zero.1 ((if_neg hi).symm.trans h0)
      refine Or.inl ((mem_cable_carrier_iff _ _).2
        ⟨⟨i, .inl ⟨x, lt_update_iff.2 ⟨hi, hx⟩⟩⟩, p.1, ?_⟩)
      rw [strandCurve_along]
      exact congrArg (fun z => Knot.stereoInv (T i (p.1, z))) e
  · rintro (h | ⟨θ, y, e, h⟩)
    · obtain ⟨⟨i, x | x⟩, θ, e⟩ := (mem_cable_carrier_iff _ _).1 h
      · obtain ⟨hi, hx⟩ := lt_update_iff.1 x.2
        rw [strandCurve_along] at e
        exact ⟨i, (θ, (copyRadius x : ℂ)), (if_neg hi).trans
          (placePolynomial_eq_zero.2 ⟨x, hx, rfl⟩), (Knot.stereoInv_injective e).symm⟩
      · exact x.elim0
    · exact ⟨j, (θ, (c + y : ℝ)), (if_pos rfl).trans (Complex.ext (by simpa using h) (by simp)),
        (Knot.stereoInv_injective e).symm⟩

/-- **The cobordism of a movie in a band** between the mirror images of links along its ends. -/
theorem IsBandMovie.exists_linkCobordism (hg : IsBandMovie g) {X : Knot.Link (𝓡 3) E3 m} {m' : ℕ}
    {Y : Knot.Link (𝓡 3) E3 m'}
    (hX : T.IsZeroLink (fun i p => bandMovie q j c g i (0, p)) X.mirror)
    (hY : T.IsZeroLink (fun i p => bandMovie q j c g i (1, p)) Y.mirror) :
    ∃ S : Knot.LinkCobordism X Y, ∀ x t, (x, t) ∈ S.carrier ↔
      Knot.stereoInv (Knot.mirrorMap x) ∈
          (cable T.toSphere (Function.update q j 0, 0)).carrier ∨
        ∃ θ y : ℝ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere j (θ, (c + y : ℝ)) ∧
          g (t, θ, y) = 0 := by
  obtain ⟨S, hS⟩ := (hg.isTubeMovie q j c).exists_linkCobordism T hX hY
  have key : ∀ {A : Knot.Link (𝓡 3) E3 m} {B : Knot.Link (𝓡 3) E3 m'} (_ : A = X) (_ : B = Y)
      (S : Knot.LinkCobordism A B), ∃ S' : Knot.LinkCobordism X Y, S'.carrier = S.carrier := by
    rintro _ _ rfl rfl S
    exact ⟨S, rfl⟩
  obtain ⟨S', hS'⟩ := key (FurtherProofs.LasagnaAlgebra.mirror_mirror X)
    (FurtherProofs.LasagnaAlgebra.mirror_mirror Y) (mirrorCobordism S)
  exact ⟨S', fun x t => by rw [hS', mem_mirrorCobordism, hS, mem_zeroSet_bandMovie]⟩

end Lasagna

end
