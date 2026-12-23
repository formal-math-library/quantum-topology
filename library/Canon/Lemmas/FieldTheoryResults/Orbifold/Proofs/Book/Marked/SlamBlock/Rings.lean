/-
The solid tori about the holes of a rectangle.
-/
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock.Planar

/-!
# Rings about the holes

The solid tori about the holes `0, …, g - 1` of a rectangle in the plane `x₁ = 0` of space: a
disc coordinate `w` gives the radius `H (w.re + κ w.im)` in the oval of the hole and the height
`h · arctan w.im`.

## Main definitions

* `FieldTheoryResults.Orbifold.slotEquiv`: space as the plane `x₁ = 0` times the line.
* `FieldTheoryResults.Orbifold.ringMap`: the solid torus about a hole.

## Main results

* `FieldTheoryResults.Orbifold.exists_ringTube`: the solid tori are a tube of their cores, positive in the
  sphere.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Complex (I)
open Knot (Link Tube)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Space as the plane `x₁ = 0`, with the complex coordinate `x₀ + i x₂`, times the line. -/
def slotEquiv : (ℂ × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.2, p.1.im]
      invFun := fun x => (⟨x 0, x 2⟩, x 1)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The point with the plane coordinate `p.1` at the height `p.2`. -/
theorem slotEquiv_apply (p : ℂ × ℝ) : slotEquiv p = !₂[p.1.re, p.2, p.1.im] := rfl

/-- The plane coordinate and the height of a point. -/
theorem slotEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 3)) : slotEquiv.symm x = (⟨x 0, x 2⟩, x 1)
    := rfl

/-- The solid torus about the hole `k`. -/
def ringMap (η h : ℝ) (H κ : ℝ → ℝ) (k : ℂ) (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  slotEquiv (ovalChart η k ((H (x.2.re + κ x.2.im) : ℂ) * Complex.exp (x.1 * I)),
    h * Real.arctan x.2.im)

variable {η h : ℝ} {H κ : ℝ → ℝ} {k : ℂ}

/-- The solid torus is a smooth map. -/
theorem contDiff_ringMap (hH : ContDiff ℝ ∞ H) (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (ringMap η h H κ k) := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact slotEquiv.contDiff.comp ((contDiff_ovalChart.comp
    ((Complex.ofRealCLM.contDiff.comp (hH.comp (hre.add (hκ.comp him)))).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)).prodMk
    (contDiff_const.mul (Real.contDiff_arctan.comp him)))

/-- The differential of the solid torus. -/
theorem fderiv_ringMap_apply (hH : ContDiff ℝ ∞ H) (hκ : ContDiff ℝ ∞ κ) (x v : ℝ × ℂ) :
    fderiv ℝ (ringMap η h H κ k) x v =
      slotEquiv (fderiv ℝ (ovalChart η k)
          ((H (x.2.re + κ x.2.im) : ℂ) * Complex.exp (x.1 * I))
          ((((deriv H (x.2.re + κ x.2.im) * (v.2.re + deriv κ x.2.im * v.2.im) : ℝ) : ℂ) +
            (H (x.2.re + κ x.2.im) : ℂ) * (v.1 : ℂ) * I) * Complex.exp (x.1 * I)),
        h * ((1 / (1 + x.2.im ^ 2)) * v.2.im)) := by
  set line : ℝ → ℝ × ℂ := fun t => x + t • v with hline
  have hl : HasDerivAt line v 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t => (line t).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t => (line t).2.re) v.2.re 0 :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hl
  have h3 : HasDerivAt (fun t => (line t).2.im) v.2.im 0 :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt 0 hl
  have e0 : line 0 = x := by simp [hline]
  have hκd : HasDerivAt (fun t => κ (line t).2.im) (deriv κ x.2.im * v.2.im) 0 :=
    ((hκ.differentiable (by simp)) x.2.im).hasDerivAt.comp_of_eq 0 h3 (by rw [e0])
  have hHd : HasDerivAt (fun t => H ((line t).2.re + κ (line t).2.im))
      (deriv H (x.2.re + κ x.2.im) * (v.2.re + deriv κ x.2.im * v.2.im)) 0 :=
    ((hH.differentiable (by simp)) _).hasDerivAt.comp_of_eq 0 (h2.add hκd)
      (by simp only [e0])
  have hu := hHd.ofReal_comp.mul ((h1.ofReal_comp.mul_const I).cexp)
  have hc := ((contDiff_ovalChart (η := η) (k := k)).differentiable (by simp)
    ((H (x.2.re + κ x.2.im) : ℂ) * Complex.exp (x.1 * I))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu
      (by simp [e0])
  have ha := (h3.arctan).const_mul h
  have hD := (slotEquiv : (ℂ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt 0
      (hc.prodMk ha)
  have hF : HasFDerivAt (ringMap η h H κ k) (fderiv ℝ (ringMap η h H κ k) x) (line 0) := by
    rw [e0]
    exact ((contDiff_ringMap hH hκ).differentiable (by simp) x).hasFDerivAt
  refine ((hF.comp_hasDerivAt 0 hl).unique hD).trans ?_
  simp only [e0]
  refine congrArg slotEquiv (Prod.ext (congrArg _ ?_) rfl)
  ring_nf

/-- The differential of the solid torus is injective. -/
theorem fderiv_ringMap_injective (hη : |η| < 1 / 2) (hh : h ≠ 0) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, 0 < H x) (hH' : ∀ x, 0 < deriv H x) (hκ : ContDiff ℝ ∞ κ) (x : ℝ × ℂ) :
    Injective (fderiv ℝ (ringMap η h H κ k) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_ringMap_apply hH hκ, map_eq_zero_iff _ slotEquiv.injective, Prod.mk_eq_zero] at hv
  obtain ⟨hz, hs⟩ := hv
  rw [map_eq_zero_iff _ (bijective_fderiv_ovalChart hη _).1] at hz
  have hz' := (mul_eq_zero.1 hz).resolve_right (Complex.exp_ne_zero _)
  have him : v.2.im = 0 := by
    have h1 : 1 / (1 + x.2.im ^ 2) ≠ 0 := by positivity
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left hh)).resolve_left h1)
  have hre := congrArg Complex.re hz'
  have hi := congrArg Complex.im hz'
  simp [him, (hH' _).ne'] at hre
  simp [(hH0 _).ne'] at hi
  exact Prod.ext hi (Complex.ext hre him)

/-- The solid tori about different holes are disjoint and each is embedded. -/
theorem ringMap_injective (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hh : h ≠ 0) (hH0 : ∀ x, 0 < H x)
    (hH' : ∀ x, 0 < deriv H x) {i j : ℕ} {s t : ℝ} {w w' : ℂ}
    (e : ringMap η h H κ i (s, w) = ringMap η h H κ j (t, w')) :
    i = j ∧ w = w' ∧ ∃ l : ℤ, s - t = l * (2 * Real.pi) := by
  obtain ⟨hz, hs⟩ := Prod.ext_iff.1 (slotEquiv.injective e)
  obtain ⟨rfl, hu⟩ := ovalChart_injective hη₀ hη hz
  have him : w.im = w'.im := Real.arctan_injective (mul_left_cancel₀ hh hs)
  have hn := congrArg (fun z : ℂ => ‖z‖) hu
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
    Real.norm_of_nonneg (hH0 _).le] at hn
  have hre := (strictMono_of_deriv_pos hH').injective hn
  rw [him] at hre
  have hw : w = w' := Complex.ext (add_right_cancel hre) him
  subst hw
  obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hH0 _).ne') hu)
  refine ⟨rfl, rfl, l, ?_⟩
  have h' := congrArg Complex.im hl
  simp at h'
  linarith

/-- The determinant of the differential at the core is positive. -/
theorem det_ringMap_pos (hη : |η| < 1 / 2) (hh : 0 < h) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, 0 < H x) (hH' : ∀ x, 0 < deriv H x) (hκ : ContDiff ℝ ∞ κ) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      fderiv ℝ (ringMap η h H κ k) (0, 0) (Manifold3.realComplexBasis i) := by
  set r : ℝ := H (κ 0)
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ (ovalChart η k) (r : ℂ)
  have hA : 0 < (A 1).re * (A I).im - (A 1).im * (A I).re := by
    have := det_fderiv_ovalChart_pos (k := k) hη (r : ℂ)
    rwa [Manifold.det_eq_complexCross] at this
  have es : ∀ c : ℝ, A (c : ℂ) = c • A 1 := fun c => by
    rw [← map_smul]
    simp
  have esI : ∀ c : ℝ, A ((c : ℂ) * I) = c • A I := fun c => by
    rw [← map_smul]
    simp
  have e : ∀ v : ℝ × ℂ, fderiv ℝ (ringMap η h H κ k) (0, 0) v =
      slotEquiv ((deriv H (κ 0) * (v.2.re + deriv κ 0 * v.2.im)) • A 1 + (r * v.1) • A I,
        h * v.2.im) := fun v => by
    rw [fderiv_ringMap_apply hH hκ]
    simp only [Complex.zero_re, Complex.zero_im, zero_add, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
    rw [← es, ← esI, ← map_add, show (1 : ℝ) / (1 + 0 ^ 2) = 1 by norm_num, one_mul]
    push_cast
    rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, e, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, slotEquiv_apply]
  simp
  have hp : 0 < r * deriv H (κ 0) * h := mul_pos (mul_pos (hH0 _) (hH' _)) hh
  nlinarith [mul_pos hp hA]

/-- **The solid tori about the holes.**  They are a tube of their cores, positive in the
sphere. -/
theorem exists_ringTube (g : ℕ) (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hh : 0 < h)
    (hH : ContDiff ℝ ∞ H) (hH0 : ∀ x, 0 < H x) (hH' : ∀ x, 0 < deriv H x)
    (hκ : ContDiff ℝ ∞ κ) :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) g) (T : Tube L),
      (∀ i x, T i x = ringMap η h H κ ((i : ℕ) : ℂ) x) ∧
        T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
  have hη' : |η| < 1 / 2 := abs_lt.2 ⟨by linarith, hη⟩
  have hs : ∀ k : ℂ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ringMap η h H κ k) := fun k => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_ringMap hH hκ).contMDiff
  have hinj : ∀ (k : ℂ) (p : ℝ × ℂ),
      Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (ringMap η h H κ k) p) := fun k p => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact fderiv_ringMap_injective hη' hh.ne' hH hH0 hH' hκ p
  have hper : ∀ (k : ℂ) t w, ringMap η h H κ k (t + 2 * Real.pi, w) = ringMap η h H κ k (t, w) :=
    fun k t w => by
      simp only [ringMap]
      congr 4
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) g :=
    { toFun := fun i t => ringMap η h H κ (i : ℕ) (t, 0)
      contMDiff' := fun i =>
        Knot.Tube.contMDiff_comp_curve (hs _) contDiff_id contDiff_const
      periodic' := fun i t => hper _ t 0
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hs _) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hinj _ _)
      injective' := fun i j s t e => by
        obtain ⟨hij, -, hk⟩ := ringMap_injective hη₀ hη hh.ne' hH0 hH' e
        exact ⟨Fin.ext hij, hk⟩ }
  let T : Tube L :=
    { toFun := fun i => ringMap η h H κ (i : ℕ)
      contMDiff' := fun i => hs _
      periodic' := fun i => hper _
      mfderiv_injective' := fun i => hinj _
      injective' := fun i j s t w w' e => by
        obtain ⟨hij, hw, hk⟩ := ringMap_injective hη₀ hη hh.ne' hH0 hH' e
        exact ⟨Fin.ext hij, hw, hk⟩
      core' := fun i t => rfl }
  refine ⟨L, T, fun i x => rfl, Knot.Tube.preservesOrientation_toSphere T fun i => ⟨(0, 0), ?_⟩⟩
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq
    (Module.Basis.orientation_reindex _ _).symm ?_
  have key := det_ringMap_pos (k := ((i : ℕ) : ℂ)) hη' hh hH hH0 hH' hκ
  have e : (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ((0, 0) : ℝ × ℂ)
      (Manifold3.realComplexBasis j)) = fun j =>
        fderiv ℝ (ringMap η h H κ ((i : ℕ) : ℂ)) (0, 0) (Manifold3.realComplexBasis j) := by
    funext j
    rw [mfderiv_eq_fderiv]
    rfl
  exact e ▸ key

end FieldTheoryResults.Orbifold

end
