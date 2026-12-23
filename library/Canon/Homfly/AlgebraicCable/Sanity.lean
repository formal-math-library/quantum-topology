/-
Tests for the cabling maps of the algebraic cables.
-/
import Canon.Homfly.AlgebraicCable
import Canon.Homfly.IteratedCable.Sanity
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Core
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Iterated
import Canon.Lemmas.Homfly.FramedSkein.Cables.Freeness
import Canon.Lemmas.Homfly.FramedSkein.Cables.OffAxis

/-!
# Tests for `Homfly.AlgebraicCable`

* The cable of slope `(m, n)` winds `m` times along the core and `n` times round it, from the
  annulus upwards; its map takes a link to the image in the neighbourhood of the cable.
* The cabling lemma: the map is decoration of the curve in the skein of the boundary torus followed
  by gluing, `(0, 1)` being the core and `(1, 0)` the meridian of linking number `+1`; in the
  twisted action, where `(0, 1)` is the other meridian, the slope is `(m, -n)`.
* The slope `(1, 0)` gives the identity, `(0, 1)` takes the core to `δ`, `(1, k)` takes it to
  `v ^ (-k)` times itself, and `(m, 1)` to `v⁻¹` times the closed braid `A_m` with positive
  crossings.
* In space the cable of slope `(m, n)` of the 0-framed unknot has the framing `m n`, and `(2, 3)` is
  the trefoil with positive crossings; the maps of a list of slopes compose to the inclusion of the
  neighbourhood of the iterated cable.
-/

noncomputable section

namespace FurtherTheory

open scoped Manifold ContDiff
open Skein Braid Braid.ClosedBraid Homfly Homfly.FramedAnnulus

variable {F : Type*} [Field F] (v s : Fˣ)

/-- The core of the cable runs at the distance `1` from the core of the solid torus, `m` times along
it and `n` times round it, from the annulus upwards. -/
theorem algebraicCableInclusion_core (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (θ : ℝ) :
    algebraicCableInclusion γ ((Circle.exp θ, 0), 0) =
      ((Circle.exp (γ 0 0 * θ), Real.cos (γ 1 0 * θ)), Real.sin (γ 1 0 * θ)) := by
  have h : algebraicCableInclusion γ ((Circle.exp θ, 0), 0) =
      ((Circle.exp (γ 0 0 * θ), (Circle.exp (γ 1 0 * θ) : ℂ).re),
        (Circle.exp (γ 1 0 * θ) : ℂ).im) := by
    simp [algebraicCableInclusion, AlgebraicCable.tube, TorusPlacement.slopeEmbedding,
      TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus, ← Circle.exp_intCast_mul]
  rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A cabling map takes a link to its image in the neighbourhood of the cable. -/
theorem algebraicCableMap_mk (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    ∃ hb', algebraicCableMap v s γ (FramedSkein.mk _ _ _ _ b hb) =
      FramedSkein.mk _ _ _ _ (fun i p => algebraicCableInclusion γ (b i p)) hb' :=
  ⟨_, FramedSkein.map_mk (o := thickenedOrientation annulusOrientation)
    (o' := thickenedOrientation annulusOrientation) _ _ _
    (AlgebraicCable.contMDiff_tube_slopeEmbedding γ)
    (AlgebraicCable.injective_tube_slopeEmbedding γ)
    (AlgebraicCable.preserves_tube_slopeEmbedding γ) b hb⟩

/-- The map of the cable of slope `(m, n)` is the cabling map of slope `(m, -n)` for the meridian
of linking number `-1`. -/
theorem algebraicCableMap_eq_cableMap {γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = -γ 1 0) :
    algebraicCableMap v s γ = cableMap v s γ' :=
  LinearMap.ext (algebraicCableMap_eq_boundaryAction v s h₀ h₁)

/-- The cabling lemma: the map is decoration of the curve of the cable in the skein of the boundary
torus, followed by its action on the empty link.  Here the boundary is parametrised with the core
along `(0, 1)` and the meridian of linking number `+1` along `(1, 0)`. -/
theorem algebraicCableMap_eq_coreAction {γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 1 0) (h₁ : γ' 1 0 = γ 0 0) (x : AnnulusAlgebra v s) :
    algebraicCableMap v s γ x = coreAction v s (TorusAlgebra.decorate _ _ _ γ' x) 1 :=
  AlgebraicCable.map_tube_eq_coreAction γ v s h₀ h₁ x

/-- The map depends on the slope alone. -/
theorem algebraicCableMap_eq_of_firstColumn {γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0) :
    algebraicCableMap v s γ = algebraicCableMap v s γ' := by
  rw [algebraicCableMap_eq_cableMap v s (γ := γ) (γ' := AlgebraicCable.conjugate γ) rfl rfl,
    algebraicCableMap_eq_cableMap v s (γ := γ') (γ' := AlgebraicCable.conjugate γ) h₀.symm
      (congrArg Neg.neg h₁.symm)]

/-- The cable of slope `(1, 0)` is the knot itself: its map is the identity. -/
theorem algebraicCableMap_longitude (x : AnnulusAlgebra v s) : algebraicCableMap v s 1 x = x :=
  (algebraicCableMap_eq_boundaryAction v s (γ' := 1) rfl (by simp) x).trans
    (cableMap_slope_one_zero v s x)

/-- The cable of slope `(0, 1)` is a meridian, which bounds a disc in the neighbourhood. -/
theorem algebraicCableMap_meridian :
    algebraicCableMap v s (⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) (powerSum v s 1) =
      (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) :=
  AlgebraicCable.map_tube_meridian v s rfl rfl

/-- The cable of slope `(1, k)` is the knot with `k` positive turns added to its framing. -/
theorem algebraicCableMap_twist (k : ℤ) :
    algebraicCableMap v s (⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) (powerSum v s 1) =
      ((v⁻¹ ^ k : Fˣ) : F) • powerSum v s 1 :=
  AlgebraicCable.map_tube_twist v s rfl rfl

/-- The cable of slope `(m, 1)` is the closed braid `A_m` with positive crossings, with one positive
turn added to the framing of the annulus. -/
theorem algebraicCableMap_slope_one {m : ℕ} (hm : 0 < m) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h₀ : γ 0 0 = m) (h₁ : γ 1 0 = 1) :
    algebraicCableMap v s γ (powerSum v s 1) = (↑v⁻¹ : F) • windingClosure v s m := by
  rw [powerSum_one, ← curve_pred_eq_windingClosure]
  refine (algebraicCableMap_eq_boundaryAction v s (γ' := Cables.offAxisMatrix m (-1))
    (by simp [Cables.offAxisMatrix, h₀]) (by simp [Cables.offAxisMatrix, h₁]) _).trans ?_
  rw [boundaryAction_eq_collarAction]
  exact (Cables.collarAction_shell_one _ _ _ _).trans
    (Cables.shellMap_decorate_offAxis_neg_one v⁻¹ _ _ hm)

/-- Iterated cables of the 0-framed unknot: the evaluation of the composed maps is the value in
space of the decorating link, moved into the neighbourhood of the iterated cable. -/
theorem exists_apply_foldr_algebraicCableMap {ev : AnnulusAlgebra v s →ₗ[F] F}
    (h : IsUnknotEvaluation v s ev) :
    ∃ e : StandardSkein (Manifold.Orientation.euclidean 3) v s →ₗ[F] F,
      e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 ∧
      ∀ (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (n : ℕ)
        (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b), ∃ hb',
        ev (γs.foldr (fun γ x => algebraicCableMap v s γ x) (FramedSkein.mk _ _ _ _ b hb)) =
          e (FramedSkein.mk _ _ _ _ (fun i p =>
            unknotTube (γs.foldr (fun γ x => algebraicCableInclusion γ x) (b i p))) hb') := by
  obtain ⟨-, e, he, rfl⟩ := h
  refine ⟨e, he, fun γs n b hb => ?_⟩
  have key : ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), ∃ hb',
      γs.foldr (fun γ x => algebraicCableMap v s γ x) (FramedSkein.mk _ _ _ _ b hb) =
        FramedSkein.mk _ _ _ _
          (fun i p => γs.foldr (fun γ x => algebraicCableInclusion γ x) (b i p)) hb' := by
    intro γs
    induction γs with
    | nil => exact ⟨hb, rfl⟩
    | cons γ γs ih =>
      obtain ⟨hb', h'⟩ := ih
      obtain ⟨hb₂, h₂⟩ := algebraicCableMap_mk v s γ _ hb'
      exact ⟨hb₂, (congrArg (algebraicCableMap v s γ) h').trans h₂⟩
  obtain ⟨hb', h'⟩ := key γs
  refine ⟨hb'.comp_of_preserves contMDiff_unknotTube injective_unknotTube preserves_unknotTube, ?_⟩
  rw [LinearMap.comp_apply, h']
  erw [FramedSkein.map_mk]

/-- The cable of slope `(m, n)` of the 0-framed unknot has the framing `m n`: at
`(v, s) = (-i, i)`, where the value of a link is `i` to the power of its linking number, it has the
value `i ^ (m n)`. -/
theorem apply_algebraicCableMap_core_I (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ ev, IsUnknotEvaluation (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) ev →
      ev (algebraicCableMap (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) γ
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) = Complex.I ^ (γ 0 0 * γ 1 0) := by
  intro ev h
  rw [algebraicCableMap_eq_cableMap _ _ (γ := γ) (γ' := AlgebraicCable.conjugate γ) rfl rfl,
    apply_cableMap_core_I _ ev h]
  congr 1
  show -(γ 0 0 * -γ 1 0) = γ 0 0 * γ 1 0
  ring

/-- The cable of slope `(2, 3)` of the 0-framed unknot is the trefoil with positive crossings, an
algebraic knot, with the framing `6`: its value is `δ (v⁻⁴ (s² + s⁻²) - v⁻²)`. -/
theorem apply_algebraicCableMap_trefoil {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] (s v : Kˣ)
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {ev : AnnulusAlgebra v s →ₗ[K] K} (h : IsUnknotEvaluation v s ev) :
    ev (algebraicCableMap v s (⟨!![2, 1; 3, 2], by simp [Matrix.det_fin_two]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) ℤ) (closure _ _ _ (n := 1) [])) =
        ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
          ((↑v⁻¹ : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (↑v⁻¹ : K) ^ 2) := by
  rw [algebraicCableMap_eq_cableMap v s (γ := ⟨!![2, 1; 3, 2], by simp [Matrix.det_fin_two]⟩)
    (γ' := ⟨!![2, 1; -3, -1], by simp [Matrix.det_fin_two]⟩) rfl rfl]
  exact (apply_cableMap_trefoils s v hs hv h).2

end FurtherTheory

end
