/-
The flat 3-torus as a quotient of the model space of the star charts of a clasper by a lattice.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Bordism.FlatTorusCircleProduct

/-!
# The 3-torus as a quotient of the model space

The model space `ℝ × ℂ` of the star charts covers the flat torus `ℝ³ / ℤ³` by the linear map
which sends the lattice spanned by `(16, 0)`, `(0, 28πi)` and `(0, 28πi · e^{4πi/3})` to `ℤ³`.
The planar part of the lattice is hexagonal, so it is invariant under the rotations of the slots
of a node; the periods `28π` and `16` are those of the unrolled leaves of the Y-clasper of the
torus (`Clasper.TorusY.unroll`, `Clasper.TorusY.leafV`).

## Main definitions and results

* `Clasper.TorusY.period a b c`: the lattice vector `(16 a, (b + c e^{4πi/3}) · 28πi)`.
* `Clasper.TorusY.toTorus`: the covering `ℝ × ℂ → ℝ³ / ℤ³`.
* `Clasper.TorusY.latticeCoord`: the linear coordinates of `ℝ × ℂ` in which the lattice is `ℤ³`.
* `Clasper.TorusY.toTorus_eq_toTorus_iff`: two points have the same image exactly when they
  differ by a lattice vector.
* `Clasper.TorusY.contMDiff_toTorus`, `Clasper.TorusY.preserves_toTorus`,
  `Clasper.TorusY.bijective_mfderiv_toTorus`, `Clasper.TorusY.isOpenMap_toTorus`: the covering is
  a smooth orientation-preserving open local diffeomorphism.
* `Clasper.TorusY.exists_lift_toTorus`: real lifts of circle-valued functions on the torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TorusY

/-- The lattice vector `(16 a, (b + c e^{4πi/3}) · 28πi)` of the model space. -/
def period (a b c : ℤ) : ℝ × ℂ :=
  (16 * a, ((b : ℂ) + c * slotDir 2) * (28 * Real.pi * Complex.I))

/-- The covering of the flat 3-torus by the model space `ℝ × ℂ`: the linear coordinates in which
the lattice of periods is `ℤ³`, reduced modulo one. -/
def toTorus (p : ℝ × ℂ) : Manifold.FlatTorus 3 :=
  Manifold.FlatTorus.proj !₂[p.1 / 16, p.2.re / (14 * Real.pi * Real.sqrt 3),
    (p.2.im + p.2.re / Real.sqrt 3) / (28 * Real.pi)]

/-- The height of a lattice vector. -/
theorem period_fst (a b c : ℤ) : (period a b c).1 = 16 * a := rfl

/-- The direction of the third slot. -/
theorem slotDir_two : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  simpa using slotDir_eq_cases 2

/-- The real part of the planar component of a lattice vector. -/
theorem period_snd_re (a b c : ℤ) :
    (period a b c).2.re = 14 * Real.pi * Real.sqrt 3 * c := by
  simp only [period, slotDir_two, Complex.mul_re, Complex.add_re, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The imaginary part of the planar component of a lattice vector. -/
theorem period_snd_im (a b c : ℤ) : (period a b c).2.im = 28 * Real.pi * b - 14 * Real.pi * c := by
  simp only [period, slotDir_two, Complex.mul_re, Complex.add_re, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The real part of the planar component of a lattice vector rotated by `e^{-2πik/3}`: the
lattice is invariant under the rotations of the slots. -/
theorem conj_slotDir_mul_period_snd_re (k : Fin 3) (a b c : ℤ) :
    ((starRingEnd ℂ) (slotDir k) * (period a b c).2).re =
      14 * Real.pi * Real.sqrt 3 * ![(c : ℝ), (b : ℝ) - c, -(b : ℝ)] k := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, period_snd_re, period_snd_im,
    slotDir_eq_cases]
  fin_cases k
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- The lattice vector with all coefficients `0` is zero. -/
theorem period_zero : period 0 0 0 = 0 := by
  simp [period]

/-- Lattice vectors add coefficient by coefficient. -/
theorem period_add (a b c a' b' c' : ℤ) :
    period (a + a') (b + b') (c + c') = period a b c + period a' b' c' := by
  simp only [period, Prod.mk_add_mk]
  push_cast
  congr 1 <;> ring

/-- The negative of a lattice vector is the lattice vector with the negated coefficients. -/
theorem period_neg (a b c : ℤ) : period (-a) (-b) (-c) = -period a b c := by
  simp only [period, Prod.neg_mk]
  push_cast
  congr 1 <;> ring

/-- A lattice vector whose planar component is shorter than `28π` has no planar component. -/
theorem eq_zero_of_norm_period_snd_lt {a b c : ℤ} (h : ‖(period a b c).2‖ < 28 * Real.pi) :
    b = 0 ∧ c = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hπ : 0 < 28 * Real.pi := by positivity
  have hsq : ‖(period a b c).2‖ ^ 2 < (28 * Real.pi) ^ 2 :=
    pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply, period_snd_re, period_snd_im] at hsq
  have hlt : ((b : ℝ) ^ 2 - b * c + c ^ 2) * (28 * Real.pi) ^ 2 < 1 * (28 * Real.pi) ^ 2 := by
    nlinarith [h3]
  have hlt' : (b : ℝ) ^ 2 - b * c + c ^ 2 < 1 := lt_of_mul_lt_mul_right hlt (by positivity)
  have hint : b ^ 2 - b * c + c ^ 2 < 1 := by exact_mod_cast hlt'
  have hc2 : c ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * b - c)]
  have hc : c = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hc2 (sq_nonneg c))
  subst hc
  have hb2 : b ^ 2 ≤ 0 := by nlinarith
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hb2 (sq_nonneg b)), rfl⟩

/-- The linear coordinates of the model space in which the lattice of periods is `ℤ³`. -/
def latticeCoord : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 / 16, p.2.re / (14 * Real.pi * Real.sqrt 3),
        (p.2.im + p.2.re / Real.sqrt 3) / (28 * Real.pi)]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp <;> ring
      invFun := fun v => (16 * v 0,
        ⟨14 * Real.pi * Real.sqrt 3 * v 1, 28 * Real.pi * v 2 - 14 * Real.pi * v 1⟩)
      left_inv := fun p => by
        have h3 : Real.sqrt 3 ≠ 0 := by positivity
        have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp
          ring
        · simp
          field_simp
        · simp
          field_simp
          ring
      right_inv := fun v => by
        have h3 : Real.sqrt 3 ≠ 0 := by positivity
        have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
        ext i
        fin_cases i
        · simp
        · simp
        · simp
          field_simp
          ring }

/-- The three lattice coordinates of a point. -/
theorem latticeCoord_apply (p : ℝ × ℂ) :
    latticeCoord p = !₂[p.1 / 16, p.2.re / (14 * Real.pi * Real.sqrt 3),
      (p.2.im + p.2.re / Real.sqrt 3) / (28 * Real.pi)] :=
  rfl

/-- The covering is the lattice coordinates followed by the reduction modulo one. -/
theorem toTorus_eq_proj (p : ℝ × ℂ) : toTorus p = Manifold.FlatTorus.proj (latticeCoord p) :=
  rfl

/-- The lattice coordinates of a lattice vector are integers. -/
theorem latticeCoord_period (a b c : ℤ) :
    latticeCoord (period a b c) = !₂[(a : ℝ), (c : ℝ), (b : ℝ)] := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [latticeCoord_apply, period_snd_re, period_snd_im, period_fst]
  ext i
  fin_cases i
  · show 16 * (a : ℝ) / 16 = a
    ring
  · show 14 * Real.pi * Real.sqrt 3 * c / (14 * Real.pi * Real.sqrt 3) = c
    field_simp
  · show (28 * Real.pi * b - 14 * Real.pi * c + 14 * Real.pi * Real.sqrt 3 * c / Real.sqrt 3) /
      (28 * Real.pi) = b
    field_simp
    ring

/-- Two points of the model space have the same image in the torus exactly when they differ by
a lattice vector. -/
theorem toTorus_eq_toTorus_iff {p p' : ℝ × ℂ} :
    toTorus p = toTorus p' ↔ ∃ a b c : ℤ, p' = p + period a b c := by
  rw [toTorus_eq_proj, toTorus_eq_proj, Manifold.FlatTorus.proj_eq_proj_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨c, hc⟩ := h 1
    obtain ⟨b, hb⟩ := h 2
    refine ⟨a, b, c, latticeCoord.injective ?_⟩
    rw [map_add, latticeCoord_period]
    ext i
    fin_cases i
    · simpa using eq_add_of_sub_eq' ha
    · simpa using eq_add_of_sub_eq' hc
    · simpa using eq_add_of_sub_eq' hb
  · rintro ⟨a, b, c, rfl⟩ i
    rw [map_add, latticeCoord_period]
    fin_cases i
    · exact ⟨a, by simp⟩
    · exact ⟨c, by simp⟩
    · exact ⟨b, by simp⟩

/-- The covering is invariant under the translations by the lattice vectors. -/
theorem toTorus_add_period (p : ℝ × ℂ) (a b c : ℤ) : toTorus (p + period a b c) = toTorus p :=
  (toTorus_eq_toTorus_iff.2 ⟨a, b, c, rfl⟩).symm

/-- Two points with the same image whose heights differ by less than `16` and whose planar
components differ by less than `28π` are equal. -/
theorem eq_of_toTorus_eq {p p' : ℝ × ℂ} (h : toTorus p = toTorus p') (h1 : |p'.1 - p.1| < 16)
    (h2 : ‖p'.2 - p.2‖ < 28 * Real.pi) : p = p' := by
  obtain ⟨a, b, c, rfl⟩ := toTorus_eq_toTorus_iff.1 h
  have ha : a = 0 := by
    rw [Prod.fst_add, add_sub_cancel_left, period_fst, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h1
    have h1' : |(a : ℝ)| < 1 := by linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1')
  rw [Prod.snd_add, add_sub_cancel_left] at h2
  obtain ⟨hb, hc⟩ := eq_zero_of_norm_period_snd_lt h2
  rw [ha, hb, hc, period_zero, add_zero]

/-- The covering of the flat 3-torus by the model space is smooth. -/
theorem contMDiff_toTorus : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ toTorus :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp latticeCoord.contDiff.contMDiff

/-- The covering of the flat 3-torus by the model space is continuous. -/
theorem continuous_toTorus : Continuous toTorus :=
  Manifold.FlatTorus.continuous_proj.comp latticeCoord.continuous

/-- The covering of the flat 3-torus by the model space is surjective. -/
theorem surjective_toTorus : Function.Surjective toTorus :=
  Manifold.FlatTorus.proj_surjective.comp latticeCoord.surjective

/-- The covering of the flat 3-torus by the model space is an open map. -/
theorem isOpenMap_toTorus : IsOpenMap toTorus :=
  Manifold.FlatTorus.isOpenMap_proj.comp latticeCoord.isOpenMap

/-- The differential of the covering is the linear map of the lattice coordinates. -/
theorem mfderiv_toTorus (p : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toTorus p =
      (latticeCoord : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (Manifold.FlatTorus.proj (d := 3)) (latticeCoord p) :=
    (Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) latticeCoord p :=
    (latticeCoord.contDiff.contMDiff (n := 1) p).mdifferentiableAt one_ne_zero
  have h : toTorus = Manifold.FlatTorus.proj ∘ latticeCoord := rfl
  rw [h, mfderiv_comp p h1 h2, Manifold.FlatTorus.mfderiv_proj, mfderiv_eq_fderiv,
    ContinuousLinearEquiv.fderiv]
  exact ContinuousLinearMap.id_comp _

/-- The differential of the covering is bijective at every point. -/
theorem bijective_mfderiv_toTorus (p : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) toTorus p) := by
  rw [mfderiv_toTorus]
  exact latticeCoord.bijective

/-- The lattice coordinates preserve orientation, from the standard orientation of `ℝ × ℂ` to
that of Euclidean space. -/
theorem preserves_latticeCoord :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) latticeCoord := by
  intro x
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · have h : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) latticeCoord x
        (Manifold3.realComplexBasis i)) = fun i => latticeCoord (Manifold3.realComplexBasis i) := by
      funext i
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      rfl
    have h0 : (0 : ℝ) < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun i => latticeCoord (Manifold3.realComplexBasis i) := by
      rw [Module.Basis.det_apply, Matrix.det_fin_three]
      simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
        Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, latticeCoord_apply]
      simp
      positivity
    exact h ▸ h0

/-- The covering preserves orientation, from the standard orientation of `ℝ × ℂ` (the height
followed by the counterclockwise orientation of the plane) to that of the flat torus. -/
theorem preserves_toTorus :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.FlatTorus.orientation 3) toTorus := fun x =>
  Manifold.Orientation.PreservesAt.comp (Manifold.FlatTorus.preserves_proj 3 _)
    (preserves_latticeCoord x)
    ((Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
    ((latticeCoord.contDiff.contMDiff (n := 1) x).mdifferentiableAt one_ne_zero)

/-- The first coordinate of the image of a point in the torus is its height divided by `16`. -/
theorem toTorus_apply_zero (p : ℝ × ℂ) :
    toTorus p 0 = ((p.1 / 16 : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- Every continuous circle-valued function on the torus has a continuous real lift on the model
space, and the lift changes under the translation by a lattice vector by an integer multiple of
`2π` which depends on the lattice vector only. -/
theorem exists_lift_toTorus (A : C(Manifold.FlatTorus 3, Circle)) :
    ∃ (L : C(ℝ × ℂ, ℝ)) (k : ℤ → ℤ → ℤ → ℤ), (∀ p, Circle.exp (L p) = A (toTorus p)) ∧
      ∀ p a b c, L (p + period a b c) = L p + 2 * Real.pi * k a b c := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (A (toTorus 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (A.comp ⟨toTorus, continuous_toTorus⟩) 0 θ₀ hθ₀
  have hL' : ∀ p, Circle.exp (L p) = A (toTorus p) := fun p => congrFun hL p
  have key : ∀ a b c : ℤ, ∃ m : ℤ, ∀ p, L (p + period a b c) = L p + 2 * Real.pi * m := by
    intro a b c
    have h0 : Circle.exp (L (0 + period a b c)) = Circle.exp (L 0) := by
      rw [hL', hL', toTorus_add_period]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
    refine ⟨m, fun p => ?_⟩
    have hfun : (fun p => L (p + period a b c)) = fun p => L p + m * (2 * Real.pi) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 hm
      funext p
      change Circle.exp (L (p + period a b c)) = Circle.exp (L p + m * (2 * Real.pi))
      rw [hL', toTorus_add_period, ← hL']
      exact (Circle.exp_eq_exp.2 ⟨m, rfl⟩).symm
    rw [congrFun hfun p, mul_comm]
  choose k hk using key
  exact ⟨L, k, hL', fun p a b c => hk a b c p⟩

end Clasper.TorusY
