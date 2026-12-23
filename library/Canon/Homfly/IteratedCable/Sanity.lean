/-
Tests for the cabling maps and the evaluation at the unknot.
-/
import Canon.Homfly.IteratedCable
import Canon.Homfly.SolidTorusSkein.Sanity
import Canon.Homfly.TorusSkein.Sanity
import Canon.Lemmas.FurtherTheory.Homfly.TwoStrandCable
import Canon.Lemmas.FurtherTheory.IteratedCable.InvertedDeformation
import Canon.Lemmas.Homfly.FramedSkein.CableLinking
import Canon.Lemmas.Homfly.FramedSkein.UnknotEvaluation
import Canon.Lemmas.SkeinStructure.Deformation.Assembly
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue
import Canon.SymmetricFunction.Macdonald.Sanity
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# Tests for `Homfly.IteratedCable`

* A cabling map fixes the empty link and depends on the slope alone: `(1, 0)` gives the identity,
  `(0, 1)` takes the core to `δ` and `(1, k)` takes it to `v ^ k` times itself.
* A cabling map is the inclusion of the thickened cable, so composed with an evaluation it is an
  evaluation at the cable; the cable of slope `(m, n)` of the unknot has the framing `-m n`, and
  at `(v, s) = (-i, i)` its value is `i ^ (-m n)`.
* An evaluation takes the empty link to `1` and the core to `δ`.
* When `s ^ 2 ≠ 1`, as for parameters of the source, there is exactly one evaluation; at
  `(v, s) = (3, 2)` it takes the core to `-16 / 9`, and one exists at `(-i, i)`.  When
  `s ^ 2 = 1` there is none.
* The inclusion of the cable winds `m` times along the core and `n` times round the meridian;
  the cabling maps of a list of slopes compose to the inclusion of the iterated cable in space;
  the cables `(2, n)` have the coloured values, and `(2, 3)` that of the trefoil of negative
  crossings.
* An evaluation takes the power sum `P_k` to `(v^(-k) - v^k) / (s^k - s^(-k))`, and the closed
  idempotents of the two diagrams of two cells to their hook-content products.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein Braid Braid.ClosedBraid

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The lemma of the cabling maps: the map induced by the inclusion of the cable is decoration of
the curve of the slope in the skein of the boundary torus followed by its action on the empty
link. -/
theorem cableMap_eq_boundaryAction (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : AnnulusAlgebra v s) :
    cableMap v s γ x = boundaryAction v s (TorusAlgebra.decorate _ _ _ γ x) 1 :=
  rfl

/-- A cabling map takes a link to its image in the neighbourhood of the cable. -/
theorem cableMap_mk (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    cableMap v s γ (FramedSkein.mk _ _ _ _ b hb) =
      FramedSkein.mk _ _ _ _ (fun i p => cableInclusion γ (b i p))
        (hb.comp_of_preserves (contMDiff_cableInclusion γ) (injective_cableInclusion γ)
          (preserves_cableInclusion γ)) := by
  refine Eq.trans ?_ (FramedSkein.map_mk (o := thickenedOrientation annulusOrientation)
    (o' := thickenedOrientation annulusOrientation) _ _ _ (contMDiff_cableInclusion γ)
    (injective_cableInclusion γ) (preserves_cableInclusion γ) b hb)
  exact FurtherTheory.boundaryAction_decorate_one_eq_map v s γ _

/-- A cabling map takes the empty link to the empty link. -/
theorem cableMap_one (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : cableMap v s γ 1 = 1 := by
  have h : TorusAlgebra.decorate (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) γ 1 = 1 :=
    (TorusAlgebra.decorate_mk _ _ _ γ Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
      (FramedSkein.mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
        fun i => i.elim0))
  show boundaryAction v s (TorusAlgebra.decorate _ _ _ γ 1) 1 = 1
  rw [h, boundaryAction_one]
  rfl

/-- The slope `(1, 0)` is the framing of the solid torus: its cabling map is the identity. -/
theorem cableMap_slope_one_zero (x : AnnulusAlgebra v s) : cableMap v s 1 x = x :=
  (boundaryAction_decorate_longitude v s x 1).trans (mul_one x)

/-- The slope `(0, 1)` is the meridian: the core goes to `δ` times the empty link. -/
theorem cableMap_meridian :
    cableMap v s (⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) (powerSum v s 1) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) :=
  boundaryAction_meridian v s

/-- The slope `(1, k)` takes the core to `v ^ k` times itself. -/
theorem cableMap_twist (k : ℤ) :
    cableMap v s (⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) (powerSum v s 1) =
      ((v ^ k : Kˣ) : K) • powerSum v s 1 :=
  boundaryAction_twist v s k

/-- A cabling map depends on the slope alone. -/
theorem cableMap_eq_of_firstColumn {γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0) : cableMap v s γ = cableMap v s γ' :=
  LinearMap.ext fun x => congrArg (fun y => boundaryAction v s y 1)
    (TorusAlgebra.decorate_eq_of_firstColumn _ _ _ h₀ h₁ x)

/-- The band around the origin of the horizontal plane with the radii `R`. -/
def roundBand (R : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R p.2 * Real.cos (2 * Real.pi * p.1), R p.2 * Real.sin (2 * Real.pi * p.1), 0]

/-- A band with positive radii of non-vanishing derivative is an embedded annulus. -/
theorem isBandFamily_roundBand {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < R t) (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv R t < 0) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun _ : Fin 1 => roundBand R := by
  have hs : ContDiff ℝ ∞ (roundBand R) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [roundBand] <;> fun_prop
  have hanti : StrictAntiOn R (Set.Icc (-1 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hR.continuous.continuousOn fun t ht =>
      hd t (interior_subset ht)
  refine ⟨fun _ => hs.contMDiff, fun _ x t => ?_, fun _ x t ht => ?_,
    fun i j x t x' t' ht ht' h => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · simp [roundBand, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨w₁, w₂⟩ := w
    have key := hasDerivAt_apply_line_of_fderiv_eq_zero (hs.differentiable (by simp) (x, t)) hw
    have hr : HasDerivAt (fun τ : ℝ => R (t + τ * w₂)) (deriv R t * w₂) 0 := by
      have h0 : HasDerivAt (fun τ : ℝ => t + τ * w₂) w₂ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w₂).const_add t
      have h := ((hR.differentiable (by simp) (t + 0 * w₂)).hasDerivAt).comp (0 : ℝ) h0
      simpa only [zero_mul, add_zero, Function.comp_def] using h
    have hθ : HasDerivAt (fun τ : ℝ => 2 * Real.pi * (x + τ * w₁)) (2 * Real.pi * w₁) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w₁).const_add x).const_mul (2 * Real.pi)
    have e0 := (key 0).unique (by simpa [roundBand] using hr.fun_mul hθ.cos)
    have e1 := (key 1).unique (by simpa [roundBand] using hr.fun_mul hθ.sin)
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have ha : deriv R t * w₂ = 0 := by
      linear_combination (-Real.cos (2 * Real.pi * x)) * e0 -
        Real.sin (2 * Real.pi * x) * e1 - (deriv R t * w₂) * hsc
    have hb : R t * (2 * Real.pi * w₁) = 0 := by
      linear_combination Real.sin (2 * Real.pi * x) * e0 -
        Real.cos (2 * Real.pi * x) * e1 - (R t * (2 * Real.pi * w₁)) * hsc
    have h2 : w₂ = 0 := (mul_eq_zero.1 ha).resolve_left (hd t (abs_le.1 ht)).ne
    have h1 : w₁ = 0 := by
      simpa [(hpos t (abs_le.1 ht)).ne', Real.pi_ne_zero] using hb
    rw [h1, h2]
    rfl
  · have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
    simp [roundBand] at e0 e1
    have hp := hpos t (abs_le.1 ht)
    have hp' := hpos t' (abs_le.1 ht')
    have hsq : R t ^ 2 = R t' ^ 2 := by
      linear_combination (R t * Real.cos (2 * Real.pi * x) + R t' * Real.cos (2 * Real.pi * x')) *
          e0 + (R t * Real.sin (2 * Real.pi * x) + R t' * Real.sin (2 * Real.pi * x')) * e1 -
        (R t ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * x) +
        (R t' ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * x')
    have hRR : R t = R t' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
      · exact h'
      · linarith
    have htt := hanti.injOn (abs_le.1 ht) (abs_le.1 ht') hRR
    refine ⟨htt, ?_⟩
    subst htt
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hp.ne' e0) (mul_left_cancel₀ hp.ne' e1))
    refine ⟨-k, ?_⟩
    push_cast
    nlinarith [mul_left_cancel₀ Real.two_pi_pos.ne'
      (show 2 * Real.pi * (x - x') = 2 * Real.pi * k by linarith)]

/-- In space the core of the thickened annulus is the flat trivial circle. -/
theorem map_closure_nil_eq_delta {R : Type*} [CommRing R] (a z δ : R) :
    FramedSkein.map a z δ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
        (closure a z δ ([] : List (Fin (1 - 1) × Bool))) =
      δ • FramedSkein.mk (Manifold.Orientation.euclidean 3) a z δ Fin.elim0
        (IsBandFamily.of_fin_zero _) := by
  obtain ⟨hb, hO⟩ := FramedSkein.mk_flat_circle a z δ
  obtain ⟨hc, hcore⟩ := closure_nil_eq_core a z δ
  rw [hcore, FramedSkein.map_mk, ← hO]
  refine FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u _ => roundBand fun t => (1 - u) * Real.exp (1 - t / 8) + u * (3 / 2 - t / 2),
      Equiv.refl _, fun _ => -1, fun i => ?_, fun u hu => ?_, fun _ => by norm_num, ?_,
      fun i x t => ?_⟩))
  · refine ContDiff.contMDiff ?_
    rw [contDiff_piLp]
    intro j
    fin_cases j <;> simp [roundBand] <;> fun_prop
  · have hd : ∀ t, HasDerivAt (fun t => (1 - u) * Real.exp (1 - t / 8) + u * (3 / 2 - t / 2))
        ((1 - u) * (Real.exp (1 - t / 8) * (-(1 / 8))) + u * (-(1 / 2))) t := fun t =>
      ((((hasDerivAt_id t).div_const 8).const_sub 1).exp.const_mul (1 - u)).add
        ((((hasDerivAt_id t).div_const 2).const_sub (3 / 2)).const_mul u)
    refine isBandFamily_roundBand (by fun_prop) (fun t ht => ?_) fun t ht => ?_
    · nlinarith [Real.exp_pos (1 - t / 8), ht.1, ht.2, hu.1, hu.2,
        Real.add_one_le_exp (1 - t / 8)]
    · rw [(hd t).deriv]
      nlinarith [Real.add_one_le_exp (1 - t / 8), ht.1, ht.2, hu.1, hu.2]
  · funext i p
    ext j
    fin_cases j <;> simp only [roundBand, unknotTube, coreBand, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> simp <;> ring_nf <;> simp
  · have key : Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (circleBand id) (Fin.natAdd 0 (0 : Fin 1)) (x, -1 * t) =
          roundBand (fun t => (1 - 1) * Real.exp (1 - t / 8) + 1 * (3 / 2 - t / 2)) (x, t) := by
      rw [Fin.append_right]
      ext j
      fin_cases j <;> simp [roundBand, circleBand, flatRing] <;> ring_nf <;> simp
    have hi : (Equiv.refl _ i : Fin 1) = Fin.natAdd 0 (0 : Fin 1) := Subsingleton.elim _ _
    show _ = Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (circleBand id) (Equiv.refl _ i : Fin 1) (x, -1 * t)
    rw [hi, key]

/-- The cabling formula: composed with the evaluation at the unknot, a cabling map is the
evaluation at the cable, by the composite of the inclusions in space. -/
theorem exists_apply_cableMap {ev : AnnulusAlgebra v s →ₗ[K] K} (h : IsUnknotEvaluation v s ev) :
    ∃ e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
      ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ hb,
        ev (cableMap v s γ (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) =
          e (FramedSkein.mk _ _ _ _ (cableBand γ) hb) := by
  obtain ⟨-, e, he, rfl⟩ := h
  refine ⟨e, he, fun γ => ?_⟩
  obtain ⟨hb, hmk⟩ := exists_map_cable_core_eq_mk (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) γ
  refine ⟨hb, ?_⟩
  rw [cableMap_eq_boundaryAction, boundaryAction_eq_collarAction]
  exact congrArg e hmk

/-- At `(v, s) = (-i, i)` the parameters are those of the source, as `s ^ 2 = -1`. -/
theorem sq_ne_one_I : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
  norm_num

/-- The cable of slope `(m, n)` of the unknot has the framing `-m n`: at `(v, s) = (-i, i)`, where
the evaluation is `i` to the power of the linking number, it has the value `i ^ (-m n)`. -/
theorem apply_cableMap_core_I (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ ev, IsUnknotEvaluation (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) ev →
      ev (cableMap (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero)
        γ (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) =
        Complex.I ^ (-(γ 0 0 * γ 1 0)) := by
  obtain ⟨h1, h2, h3⟩ := parameters_at_I (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) (by simp)
  obtain ⟨e, he⟩ : ∃ e : StandardSkein (Manifold.Orientation.euclidean 3)
      (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero) →ₗ[ℂ] ℂ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
          e (FramedSkein.mk _ _ _ _ b hb) = Complex.I ^ k := by
    unfold StandardSkein
    rw [h3, h2, h1]
    exact FramedSkein.exists_linking_functional
  intro ev hev
  have h0 : IsUnknotEvaluation (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.mk0 Complex.I Complex.I_ne_zero) (e.comp (FramedSkein.map _ _ _ contMDiff_unknotTube
        injective_unknotTube preserves_unknotTube)) :=
    ⟨sq_ne_one_I, e, (he 0 _ _ 0 (by simp [totalLinkingIntegral])).trans (zpow_zero _), rfl⟩
  obtain ⟨hb, h⟩ := exists_map_cable_core_eq_mk
    (↑(-Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ)⁻¹ : ℂ)
    (((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) -
      ↑(Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ)⁻¹)
    (((↑(-Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ)⁻¹ : ℂ) -
      ↑(-Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ)) /
      (((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) -
        ↑(Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ)⁻¹)) γ
  rw [hev.eq h0, cableMap_eq_boundaryAction, boundaryAction_eq_collarAction]
  exact (congrArg e h).trans (he _ _ hb _ (totalLinkingIntegral_cableBand _))

/-- The slopes `(2, 1)` and `(1, 1)` are told apart in the source's regime: the values are `-1`
and `-i`. -/
theorem apply_cableMap_core_I_values (ev : AnnulusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.mk0 Complex.I Complex.I_ne_zero) →ₗ[ℂ] ℂ)
    (h : IsUnknotEvaluation (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.mk0 Complex.I Complex.I_ne_zero) ev) :
    ev (cableMap (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero)
        (⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) = -1 ∧
      ev (cableMap (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero)
        (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) = -Complex.I := by
  refine ⟨(apply_cableMap_core_I _ ev h).trans ?_, (apply_cableMap_core_I _ ev h).trans ?_⟩ <;>
    simp

variable {v s}

/-- An evaluation takes the empty link to `1`. -/
theorem apply_one_of_isUnknotEvaluation {ev : AnnulusAlgebra v s →ₗ[K] K}
    (h : IsUnknotEvaluation v s ev) : ev 1 = 1 := by
  obtain ⟨-, e, he, rfl⟩ := h
  refine (congrArg e ?_).trans he
  exact (FramedSkein.map_mk _ _ _ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
    Fin.elim0 (IsBandFamily.of_fin_zero _)).trans (FramedSkein.mk_congr _ _ _ _
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- An evaluation takes the core, a 0-framed unknot, to `δ`. -/
theorem apply_core_of_isUnknotEvaluation {ev : AnnulusAlgebra v s →ₗ[K] K}
    (h : IsUnknotEvaluation v s ev) :
    ev (closure _ _ _ ([] : List (Fin (1 - 1) × Bool))) =
      ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) := by
  obtain ⟨-, e, he, rfl⟩ := h
  rw [LinearMap.comp_apply, map_closure_nil_eq_delta, map_smul, he, smul_eq_mul, mul_one]

/-- The zero map is no evaluation. -/
theorem not_isUnknotEvaluation_zero : ¬ IsUnknotEvaluation v s 0 := fun h =>
  zero_ne_one (apply_one_of_isUnknotEvaluation h)

/-- Away from `s ^ 2 = 1`, where `δ` is defined, there is exactly one evaluation. -/
theorem existsUnique_isUnknotEvaluation_of_sq_ne_one (hs : (s : K) ^ 2 ≠ 1) :
    ∃! ev, IsUnknotEvaluation v s ev :=
  existsUnique_isUnknotEvaluation hs

/-- At the generic parameters `(v, s) = (3, 2)` over `ℚ` there is exactly one evaluation, and it
takes the core to `(1/3 - 3) / (2 - 1/2) = -16/9`. -/
theorem existsUnique_isUnknotEvaluation_three_two :
    (∃! ev, IsUnknotEvaluation (Units.mk0 (3 : ℚ) (by norm_num))
      (Units.mk0 (2 : ℚ) (by norm_num)) ev) ∧
    ∀ ev : AnnulusAlgebra (Units.mk0 (3 : ℚ) (by norm_num)) (Units.mk0 (2 : ℚ) (by norm_num))
        →ₗ[ℚ] ℚ, IsUnknotEvaluation (Units.mk0 (3 : ℚ) (by norm_num))
      (Units.mk0 (2 : ℚ) (by norm_num)) ev →
        ev (closure _ _ _ ([] : List (Fin (1 - 1) × Bool))) = -16 / 9 :=
  ⟨existsUnique_isUnknotEvaluation (by norm_num), fun ev h =>
    (apply_core_of_isUnknotEvaluation h).trans (by norm_num)⟩

/-- Where `s ^ 2 = 1`, outside the source's ring, there is no evaluation. -/
theorem not_isUnknotEvaluation_of_sq_eq_one (hs : (s : K) ^ 2 = 1)
    (ev : AnnulusAlgebra v s →ₗ[K] K) : ¬ IsUnknotEvaluation v s ev :=
  fun h => h.1 hs

/-- At `(v, s) = (-i, i)` there is an evaluation, and it takes the core to `1`. -/
theorem exists_isUnknotEvaluation_I :
    ∃ ev, IsUnknotEvaluation (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) ev ∧
      ev (closure _ _ _ ([] : List (Fin (1 - 1) × Bool))) = 1 := by
  obtain ⟨h1, h2, h3⟩ := parameters_at_I (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) (by simp)
  obtain ⟨e, he⟩ : ∃ e : StandardSkein (Manifold.Orientation.euclidean 3)
      (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero) →ₗ[ℂ] ℂ,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 := by
    unfold StandardSkein
    rw [h3, h2, h1]
    obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_functional
    exact ⟨Ψ, (hΨ 0 _ _ 0 (by simp [totalLinkingIntegral])).trans (zpow_zero _)⟩
  exact ⟨_, ⟨sq_ne_one_I, e, he, rfl⟩,
    (apply_core_of_isUnknotEvaluation ⟨sq_ne_one_I, e, he, rfl⟩).trans h3⟩

/-- An evaluation takes the power sum `P_k` to `(v^(-k) - v^k) / (s^k - s^(-k))`, where the
source's parameters are: no power of `s` is `1` and `v ^ 2 ≠ 1`. -/
theorem apply_powerSum_of_isUnknotEvaluation (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (hv : (v : K) ^ 2 ≠ 1) {ev : AnnulusAlgebra v s →ₗ[K] K} (h : IsUnknotEvaluation v s ev)
    {k : ℕ} (hk : 0 < k) :
    ev (powerSum v s k) = ((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k) := by
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun e => h.1 (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 e]
    exact s.mul_inv)
  exact SkeinStructure.UnknotEvaluation.apply_powerSum_of_skeinTrace hs hv
    ((SkeinStructure.UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv).2 ev h) hk

open SymmetricFunction SymmetricFunction.MacdonaldSanity in
/-- For independent parameters the closed idempotents of the diagrams `(2)` and `(1, 1)` have as
values the products over the cells of `(v⁻¹ s^c - v s^(-c)) / (s^h - s^(-h))`, `c` the content
and `h` the hook length. -/
theorem apply_idempotentClosure_two {F : Type} [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (s v : Fˣ)
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1))
    {ev : AnnulusAlgebra v s →ₗ[F] F} (h : IsUnknotEvaluation v s ev) :
    (∀ Q, IsIdempotentClosure v s row Q →
        ev Q = ((↑v⁻¹ : F) - v) * ((↑v⁻¹ : F) * s - v * ↑s⁻¹) /
          (((s : F) - ↑s⁻¹) * ((s : F) ^ 2 - (↑s⁻¹ : F) ^ 2))) ∧
      ∀ Q, IsIdempotentClosure v s column Q →
        ev Q = ((↑v⁻¹ : F) - v) * ((↑v⁻¹ : F) * ↑s⁻¹ - v * s) /
          (((s : F) - ↑s⁻¹) * ((s : F) ^ 2 - (↑s⁻¹ : F) ^ 2)) := by
  have : CharZero F := SkeinStructure.charZero_of_algebra_mvPolynomial F
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Fˣ) ≠ 1 := fun n hn =>
    SkeinStructure.zpow_parameter_ne_one hs hn
  have hv2 : (v : F) ^ 2 ≠ 1 := fun e => by
    have e' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_two, pow_two] using e)
    exact two_ne_zero ((SkeinStructure.zpow_mul_zpow_eq_one_iff hs hv).1 e').2
  obtain ⟨τ, hτ, htr, hblock⟩ :=
    SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  have hst := (SkeinStructure.exists_subfield_transcendental_parameters hs hv).1
  have key : ∀ (μ : YoungDiagram) Q, IsIdempotentClosure v s μ Q →
      ev Q = (((v * s)⁻¹ ^ μ.card : Fˣ) : F) *
        principalSpecialization ((s : F) ^ 2)⁻¹ ((v : F) ^ 2) (schur F μ) := fun μ Q hQ => by
    rw [SkeinStructure.isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)]
    exact SkeinStructure.Deformation.eval_symmetric hsne h
      (fun k hk => apply_powerSum_of_isUnknotEvaluation hsne hv2 h hk) ι
      (fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hschur hst k hk)
      (isWeightedHomogeneous_schur F μ)
  have hp : ∀ k : ℕ, 0 < k → (s : F) ^ k ≠ 1 := fun k hk e =>
    hsne k (by omega) (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, e, Units.val_one]))
  have h1 : 1 - ((s : F) ^ 2)⁻¹ ≠ 0 :=
    sub_ne_zero.2 fun e => hp 2 two_pos (inv_eq_one.1 e.symm)
  have h2 : 1 - ((s : F) ^ 2)⁻¹ ^ 2 ≠ 0 := sub_ne_zero.2 fun e => hp 4 (by norm_num) (by
    rw [← inv_eq_one, show (s : F) ^ 4 = ((s : F) ^ 2) ^ 2 by ring, ← inv_pow, e.symm])
  obtain ⟨hr, hc⟩ := principalSpecialization_schur_two ((s : F) ^ 2)⁻¹ ((v : F) ^ 2) h1 h2
  have hs2 : (s : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp 2 two_pos)
  have hs4 : (s : F) ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hp 4 (by norm_num))
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩ <;>
    rw [key _ Q hQ]
  · rw [hr, show row.card = 2 from by decide]
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul]
    field_simp
  · rw [hc, show column.card = 2 from by decide]
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul]
    field_simp

/-- The core of the cable is the curve winding `m` times along the core of the solid torus and
`n` times round its meridian, at the distance `e ^ 2` from the core. -/
theorem cableInclusion_core (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (θ : ℝ) :
    cableInclusion γ ((Circle.exp θ, 0), 0) =
      ((Circle.exp (γ 0 0 * θ), Real.exp 2 * Real.cos (γ 1 0 * θ)),
        -(Real.exp 2 * Real.sin (γ 1 0 * θ))) := by
  simp [cableInclusion, Collar.outer, Collar.lift, TorusPlacement.slopeEmbedding,
    TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus, ← Circle.exp_intCast_mul,
    Lens.shell_exp, one_add_one_eq_two]

/-- The cabling formula for iterated cables: the evaluation at the unknot of the composed cabling
maps is the value in space of the decorating link moved into the neighbourhood of the iterated
cable. -/
theorem exists_apply_foldr_cableMap {ev : AnnulusAlgebra v s →ₗ[K] K}
    (h : IsUnknotEvaluation v s ev) :
    ∃ e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[K] K,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
      ∀ (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (n : ℕ)
        (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b), ∃ hb',
        ev (γs.foldr (fun γ F => cableMap v s γ F) (FramedSkein.mk _ _ _ _ b hb)) =
          e (FramedSkein.mk _ _ _ _
            (fun i p => unknotTube (γs.foldr (fun γ x => cableInclusion γ x) (b i p))) hb') := by
  obtain ⟨-, e, he, rfl⟩ := h
  refine ⟨e, he, fun γs n b hb => ?_⟩
  have key : ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), ∃ hb',
      γs.foldr (fun γ F => cableMap v s γ F) (FramedSkein.mk _ _ _ _ b hb) =
        FramedSkein.mk _ _ _ _
          (fun i p => γs.foldr (fun γ x => cableInclusion γ x) (b i p)) hb' := by
    intro γs
    induction γs with
    | nil => exact ⟨hb, rfl⟩
    | cons γ γs ih =>
      obtain ⟨hb', h'⟩ := ih
      exact ⟨hb'.comp_of_preserves (contMDiff_cableInclusion γ) (injective_cableInclusion γ)
        (preserves_cableInclusion γ), (congrArg (cableMap v s γ) h').trans (cableMap_mk v s γ _ hb')⟩
  obtain ⟨hb', h'⟩ := key γs
  refine ⟨hb'.comp_of_preserves contMDiff_unknotTube injective_unknotTube preserves_unknotTube, ?_⟩
  rw [LinearMap.comp_apply, h']
  erw [FramedSkein.map_mk]

open SymmetricFunction SymmetricFunction.MacdonaldSanity in
/-- The cable of slope `(2, 3)` of the unknot is the trefoil of negative crossings with the
framing `-6`, and that of slope `(2, -3)` the other trefoil with the framing `6`: the values are
`δ (v⁴ (s² + s⁻²) - v²)` and `δ (v⁻⁴ (s² + s⁻²) - v⁻²)`. -/
theorem apply_cableMap_trefoils {F : Type} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (s v : Fˣ)
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1))
    {ev : AnnulusAlgebra v s →ₗ[F] F} (h : IsUnknotEvaluation v s ev) :
    ev (cableMap v s (⟨!![2, 1; 3, 2], by simp [Matrix.det_fin_two]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) (closure _ _ _ (n := 1) [])) =
        ((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹) *
          ((v : F) ^ 4 * ((s : F) ^ 2 + (↑s⁻¹ : F) ^ 2) - (v : F) ^ 2) ∧
      ev (cableMap v s (⟨!![2, 1; -3, -1], by simp [Matrix.det_fin_two]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) (closure _ _ _ (n := 1) [])) =
        ((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹) *
          ((↑v⁻¹ : F) ^ 4 * ((s : F) ^ 2 + (↑s⁻¹ : F) ^ 2) - (↑v⁻¹ : F) ^ 2) := by
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Fˣ) ≠ 1 := fun n hn =>
    SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  obtain ⟨hrow, hcol⟩ := apply_idempotentClosure_two s v hs hv h
  have key := fun (j : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) h₀ h₁ =>
    (congrArg ev ((cableMap_eq_boundaryAction v s γ _).trans
      (FurtherTheory.boundaryAction_slope_two hs hv j γ h₀ h₁ _ _ (hschur row)
        (hschur column))))
  have hp : ∀ k : ℕ, k ≠ 0 → (s : F) ^ k - 1 ≠ 0 := fun k hk e =>
    hsne k (Int.natCast_ne_zero.2 hk) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, sub_eq_zero.1 e, Units.val_one]))
  have h1 := hp 2 two_ne_zero
  have h2 := hp 4 four_ne_zero
  have hs0 := s.ne_zero
  have hv0 := v.ne_zero
  refine ⟨(key 1 _ rfl rfl).trans ?_, (key (-2) _ rfl rfl).trans ?_⟩ <;>
  · rw [map_smul, map_sub, map_smul, map_smul, hrow _ (hschur row), hcol _ (hschur column)]
    simp only [smul_eq_mul]
    norm_num [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    rw [show (s : F) - (s : F)⁻¹ = ((s : F) ^ 2 - 1) / s by field_simp,
      show (s : F) ^ 2 - ((s : F) ^ 2)⁻¹ = ((s : F) ^ 4 - 1) / (s : F) ^ 2 by field_simp]
    field_simp
    ring

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra in
/-- The other sign of the meridian is the change to inverse parameters: where the representation,
the rays and `ε` are taken at `σ⁻¹`, `σ̄⁻¹`, `w⁻¹`, the deformation along the slopes `(m, n)` takes
at `σ = σ̄ = s` the values of the cables along the slopes `(m, -n)`, up to a monomial. -/
theorem exists_deformation_cable_neg {R L : Type} [Field R] [Field L]
    [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
    [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]
    (s v : Rˣ) (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    (σ σ' w : Lˣ) (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
    (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))
    (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2)) :
    let q : L := ((σ⁻¹ : Lˣ) : L) ^ 2
    let t : L := ((σ'⁻¹ : Lˣ) : L) ^ 2
    let c : ℕ → L := fun k => ((σ⁻¹ : Lˣ) : L)⁻¹ ^ k - ((σ⁻¹ : Lˣ) : L) ^ k
    let atS : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 0, X 1]
    ∀ ρ, IsMacdonaldRepresentation q t ρ → ∀ ev, IsUnknotEvaluation v s ev →
    ∀ xs : List {x : ℤ × ℤ // x ≠ 0},
      (∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1) →
      ∀ d : ℕ, ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
        ∀ φ : {x : ℤ × ℤ // x ≠ 0} → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
          (∀ x ∈ xs, IsRayMap c x (φ x)) → ∃ P D : MvPolynomial (Fin 3) ℚ, atS D ≠ 0 ∧
          principalSpecialization t⁻¹ (((w⁻¹ : Lˣ) : L) ^ 2)
              (xs.foldr (fun x G => ρ (φ x G) 1) (schur L μ)) * algebraMap _ L D =
            algebraMap _ L P ∧
          ∀ Q, IsIdempotentClosure v s μ Q →
          ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
            γs.map (fun γ => (γ 0 0, -γ 1 0)) = xs.map Subtype.val →
            ((s ^ a * v ^ b : Rˣ) : R) * (algebraMap _ R (atS P) / algebraMap _ R (atS D)) =
              ev (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  intro q t c atS ρ hρ ev hev xs hxs d
  have : CharZero R := SkeinStructure.charZero_of_algebra_mvPolynomial R
  have : CharZero L := charZero_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin 3) ℚ) L).comp (algebraMap ℚ (MvPolynomial (Fin 3) ℚ)))
    (RingHom.injective _)
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn =>
    SkeinStructure.zpow_parameter_ne_one hs hn
  have hv2 : (v : R) ^ 2 ≠ 1 := fun h => by
    have h' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_two, pow_two] using h)
    exact two_ne_zero ((SkeinStructure.zpow_mul_zpow_eq_one_iff hs hv).1 h').2
  obtain ⟨τ, hτ, htr, hblock⟩ :=
    SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  obtain ⟨T, -, -, hT, hbr⟩ := SkeinStructure.TorusLoops.exists_bracketFamily_torus (v := v) hsne
  obtain ⟨a, b, h⟩ := FurtherTheory.IteratedCable.exists_monomial_eval_standard σ σ' hσ hσ' s v w
    hs hv hw ι (fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hschur
      (SkeinStructure.exists_subfield_transcendental_parameters hs hv).1 k hk) hschur T hT hbr hρ
    hev (fun k hk => apply_powerSum_of_isUnknotEvaluation hsne hv2 hev hk) xs hxs d
  refine ⟨a, b, fun μ hμ φ hφ => ?_⟩
  obtain ⟨P, D, hD, hPD, hval⟩ := h μ hμ φ hφ
  refine ⟨P, D, hD, hPD, fun Q hQ γs hγs => hval Q hQ γs ?_⟩
  have h' := congrArg (List.map FurtherTheory.IteratedCable.reflect) hγs
  simp only [List.map_map] at h'
  simpa [Function.comp_def, FurtherTheory.IteratedCable.reflect] using h'

end Homfly.FramedAnnulus

end
