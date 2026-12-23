/-
The equation of rectangles of nearby heights with the height as its only parameter.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedParameter
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexParameter

/-!
# The height as a parameter

For one family over rectangles the equation of the rectangles of nearby heights has the height as
its only parameter: it is the equation with a band term of coefficients that depend on a number.
Beyond the band, at an end where the family is a path moved by a small parameter, the
coefficients are those of this path.

## Main definitions

* `FloerAnalysis.heightLead`, `FloerAnalysis.heightZero`: the coefficients.
* `FloerAnalysis.HasEndPath`: the family is a moved path deep at an infinite end.

## Main results

* `FloerAnalysis.rectangleEquation_eq_heightMap`: the equation.
* `FloerAnalysis.HasEndPath.height_coefficients`: the coefficients at the end.
* `FloerAnalysis.IsMovedRectangleFamily.exists_hasEndPath`: moved families have end paths.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The coefficient of `∂ξ/∂t` at the height `h + z.1`, read at the height `h`. -/
def heightLead (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q) : TR.LeadCoeff d ℝ :=
  fun x z => rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x ((0, z.1), z.2)

/-- The term of order zero at the height `h + z.1`, read at the height `h`. -/
def heightZero (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q) : TR.ZeroCoeff d ℝ :=
  fun x z => rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x ((0, z.1), z.2)

section Equation

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

/-- The equation of rectangles is the equation with a band term in the height. -/
theorem rectangleEquation_eq_heightMap
    (z : (EuclideanSpace ℝ (Fin 0) × ℝ) × Punctured.PuncturedSections d hC p) :
    rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) z =
      Punctured.heightMap (heightLead h Φ J) (heightZero h Φ J) (deriv (rectangleBandWeight h))
        (z.1.2, z.2) := by
  obtain ⟨⟨q, t⟩, ξ⟩ := z
  obtain rfl : q = 0 := Subsingleton.elim _ _
  rfl

/-- The derivative of the equation of rectangles in height and section is bijective exactly when
that of the equation with a band term is. -/
theorem bijective_fderiv_heightMap_iff (c : ℝ) (ξ : Punctured.PuncturedSections d hC p) :
    Function.Bijective (fderiv ℝ (Punctured.heightMap (heightLead h Φ J) (heightZero h Φ J)
      (deriv (rectangleBandWeight h))) (c, ξ)) ↔
      Function.Bijective (fderiv ℝ
        (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, c), ξ)) := by
  set e : ((EuclideanSpace ℝ (Fin 0) × ℝ) × Punctured.PuncturedSections d hC p) ≃L[ℝ]
      ℝ × Punctured.PuncturedSections d hC p :=
    ContinuousLinearEquiv.equivOfInverse
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _))
      (((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))
      (fun z => Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl) fun z => rfl
  have hf : (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) =
      (Punctured.heightMap (hC := hC) (p := p) (heightLead h Φ J) (heightZero h Φ J)
        (deriv (rectangleBandWeight h))) ∘ e := funext rectangleEquation_eq_heightMap
  rw [hf, e.comp_right_fderiv, ContinuousLinearMap.coe_comp']
  exact (e.bijective.of_comp_iff _).symm

/-- Coefficients of the nearby heights are coefficients with one parameter. -/
theorem isPuncturedCoeff_height {ρ R : ℝ} {U : Set ℝ}
    (hab : Punctured.IsPuncturedCoeff C ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ U) ρ R
      (rectangleLead h Φ fun _ => J) (rectangleZero h Φ fun _ => J)) :
    Punctured.IsPuncturedCoeff C U ρ R (heightLead h Φ J) (heightZero h Φ J) := by
  have h' := hab.comp_parameter (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ)
  rwa [show ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ ⁻¹'
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ U) = U by ext; simp] at h'

end Equation

/-- At the infinite end `i` (`lower = false`) or `-i`, beyond the time `M`, the family of a height
`h + t` with `t` within `η` of `c` is the path `Jc` at the parameter `σ₁ t e^{-π|·|}`, which is
small, and `σ₁` is bounded and Lipschitz with the constant `L`. -/
structure HasEndPath (lower : Bool)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (h c : ℝ) (Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (η M L : ℝ) (σ₁ : ℝ → ℝ) :
    Prop where
  /-- The neighbourhood of the height is not degenerate. -/
  radius_pos : 0 < η
  /-- The translation is bounded. -/
  bound : ∀ t, |t - c| ≤ η → |σ₁ t| ≤ L
  /-- It is Lipschitz. -/
  lipschitz : ∀ t t', |t - c| ≤ η → |t' - c| ≤ η → |σ₁ t - σ₁ t'| ≤ L * |t - t'|
  /-- The parameter is small deep in the end. -/
  small : ∀ t, |t - c| ≤ η → ∀ q ∈ strip, IsDiscSide lower M q.2 →
    |σ₁ t * Real.exp (-(π * |q.2|))| ≤ 1 / 4
  /-- The family is the moved path there. -/
  path_eq : ∀ t, |t - c| ≤ η → ∀ q ∈ strip, IsDiscSide lower M q.2 →
    J (h + t, trianglePoint q) = Jc (σ₁ t * Real.exp (-(π * |q.2|))) q.1

namespace HasEndPath

variable {lower : Bool} {h c η M L : ℝ} {σ₁ : ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The bound is not negative. -/
theorem bound_nonneg (H : HasEndPath lower J h c Jc η M L σ₁) : 0 ≤ L :=
  (abs_nonneg _).trans (H.bound c (by rw [sub_self, abs_zero]; exact H.radius_pos.le))

/-- Beyond a time the parameter changes slowly with the height. -/
theorem abs_parameter_sub_le (H : HasEndPath lower J h c Jc η M L σ₁) {t t' : ℝ}
    (ht : |t - c| ≤ η) (ht' : |t' - c| ≤ η) {T τ : ℝ} (hτ : T ≤ τ) :
    |σ₁ t * Real.exp (-(π * τ)) - σ₁ t' * Real.exp (-(π * τ))| ≤
      L * Real.exp (-(π * T)) * |t - t'| := by
  rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_right_comm]
  exact mul_le_mul (H.lipschitz t t' ht ht')
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le)))
    (Real.exp_pos _).le (mul_nonneg H.bound_nonneg (abs_nonneg _))

/-- Beyond the band the family at a point of the end is the moved path, whatever the
translation. -/
theorem rectanglePoint_eq (H : HasEndPath lower J h c Jc η M L σ₁) (hh : 0 < h) {t : ℝ}
    (ht : |t - c| ≤ η) {x : ℝ × ℝ} (hx : x ∈ strip) (hband : 3 * h < |x.2|)
    (hside : IsDiscSide lower M x.2) :
    J (rectanglePoint h t x) = Jc (σ₁ t * Real.exp (-(π * |x.2|))) x.1 := by
  have hw : rectangleBandWeight h x.2 = 0 := bandWeight_eq_zero hh
    ((lt_abs.1 hband).symm.imp (fun e => by linarith) le_of_lt)
  have hp : rectanglePoint h t x = (h + t, trianglePoint x) := by
    simp [rectanglePoint, bandPoint, hw]
  rw [hp]
  exact H.path_eq t ht x hx hside

/-- **The coefficients at the end,** beyond the band: those of the moved path. -/
theorem height_coefficients (H : HasEndPath lower J h c Jc η M L σ₁) (hh : 0 < h)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) {t : ℝ} (ht : |t - c| ≤ η) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hband : 3 * h < |x.2|) (hside : IsDiscSide lower M x.2) (v : Fin d → ℂ) :
    heightLead h Φ J x (t, v) =
        TR.chartLead Φ Jc x (σ₁ t * Real.exp (-(π * |x.2|)), v) ∧
      heightZero h Φ J x (t, v) =
        TR.chartZero Φ Jc x (σ₁ t * Real.exp (-(π * |x.2|)), v) := by
  have hd : deriv (rectangleBandWeight h) x.2 = 0 := by
    have hev : rectangleBandWeight h =ᶠ[𝓝 x.2] fun _ => (0 : ℝ) :=
      mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hband)
        fun t (ht : 3 * h < |t|) =>
          bandWeight_eq_zero hh ((lt_abs.1 ht).symm.imp (fun e => by linarith) le_of_lt)
    rw [hev.deriv_eq, deriv_const]
  have hJ := H.rectanglePoint_eq hh ht hx hband hside
  constructor <;>
    simp [heightLead, heightZero, rectangleLead, rectangleZero, TR.chartLead, TR.chartZero,
      GLUB.chartA, GLUB.chartB, GLUB.flatPath, hJ, hd]

/-- The coefficients of the glued family at the end with the disc are those of the path in the
chart family of the disc. -/
theorem glued_coefficients (H : HasEndPath lower J h c Jc η M L σ₁) {ρ R T : ℝ}
    {Ta Tb Tc Td : Set X} {x y z v w : X}
    {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
    (HJ : IsJoinedRectangleVertex lower Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) {t : ℝ}
    (ht : |t - c| ≤ η) {a : ℝ × ℝ} (ha : a ∈ strip) (hband : 3 * h < |a.2|)
    (hside : IsDiscSide lower M a.2) (hR : IsDiscSide lower R a.2) {e : Fin d → ℂ}
    (he : e ∈ ball (0 : Fin d → ℂ) ρ) :
    heightLead h (glueVertex lower T Φ) J a (t, e) =
        TR.chartLead (Φ !lower) Jc (discMove lower T a)
          (σ₁ t * Real.exp (-(π * |a.2|)), e) ∧
      heightZero h (glueVertex lower T Φ) J a (t, e) =
        TR.chartZero (Φ !lower) Jc (discMove lower T a)
          (σ₁ t * Real.exp (-(π * |a.2|)), e) := by
  obtain ⟨h₁, h₂⟩ := HJ.disc_coefficients (T := T)
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) ha hband hR (a := ((0, t), e)) he
  have hJ := H.rectanglePoint_eq HJ.rectangle.height_pos ht ha hband hside
  have hm : (discMove lower T a).1 = a.1 := by simp [discMove]
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩ <;>
    simp [TR.chartLead, TR.chartZero, GLUB.chartA, GLUB.chartB, GLUB.flatPath, hJ, hm]

end HasEndPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {σ : Fin 4 → ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A family with moved coordinates has the moved paths of the two vertices as end paths. -/
theorem IsMovedRectangleFamily.exists_hasEndPath (hJ : IsMovedRectangleFamily V g P σ J)
    {h c : ℝ} (hpos : 0 < h + c) (lower : Bool) :
    ∃ η M L σ₁, 0 < M ∧
      HasEndPath lower J h c (movedPath lower (P (bif lower then 0 else 3))) η M L σ₁ := by
  obtain ⟨η, hη, M, hM, L, hL⟩ := hJ.exists_endParameter hpos lower
  have hmem : ∀ {t}, |t - c| ≤ η → |h + t - (h + c)| ≤ η := fun {t} ht => by
    rwa [add_sub_add_left_eq_sub]
  refine ⟨η, M, L, fun t => σ (bif lower then 0 else 3) (h + t), hM, hη,
    fun t ht => (hL _ (hmem ht)).1, fun t t' ht ht' => ?_,
    fun t ht q hq hd => ((hL _ (hmem ht)).2.2 q hq hd).1,
    fun t ht q hq hd => ((hL _ (hmem ht)).2.2 q hq hd).2⟩
  simpa [add_sub_add_left_eq_sub] using (hL _ (hmem ht)).2.1 _ (hmem ht')

end FloerAnalysis
