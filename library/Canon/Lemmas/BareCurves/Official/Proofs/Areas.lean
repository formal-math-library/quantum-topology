/-
The areas of the curves in the resolved conifold, by winding number and degree.
-/
import Canon.Lemmas.BareCurves.Path.ConeArea
import Canon.Lemmas.BareCurves.Path.FlatLagrangian
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.RiemannSphere
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea

/-!
# The areas of the curves

The symplectic form is the sum of the form of the cone and a small multiple `a` of a form `τ`, which
is the area form of the line near the zero section.  The area of a curve with boundary on the
shifted conormal of a knot is then determined by its winding number and its degree.

## Main results

* `BareCurves.integral_sphere_pos`: the zero section has positive area.
* `BareCurves.IsFlatConormal.exists_area`: the areas of all curves.
-/

open AlgebraicTopology ConifoldTransition ContactCurves.SkeinScheme KnotContact Manifold Set
open SkeinCount
open ConifoldTransition.ResolvedConifoldTest (areaForm areaForm_apply coneForm coneForm_apply)
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open scoped ContDiff Matrix

noncomputable section

namespace BareCurves

attribute [local instance] SphereSurface.charts SphereSurface.surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- The zero section has positive area, if the form is positive on its tangent lines. -/
theorem integral_sphere_pos (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ∀ x ∈ zeroSection, ∀ v : Fin 3 → ℝ,
      x.1 ⬝ᵥ v = 0 → v ≠ 0 → 0 < β x ![(v, 0), (x.1 ⨯₃ v, 0)]) {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hσ : IsRestriction e σ β) {P : OnePoint ℂ → X} (hP : ∀ z, e (P z) = (sphereVector z, 0)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ P ∧
      0 < integral (𝓡∂ 2) (BorderedRiemannSurface.orientation (OnePoint ℂ))
        (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) P σ.toFun) := by
  have hz (z) : e (P z) ∈ zeroSection := hP z ▸ sphereVector_mem z
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ P := fun z => by
    refine contMDiffAt_of_immersion_comp he.contMDiff he.isEmbedding.isInducing
      (he.isImmersion.injective_mfderiv (by simp) _) ?_
    rw [show e ∘ P = fun z => (sphereVector z, 0) from funext hP]
    exact (contMDiff_sphereVector.prodMk_space contMDiff_const) z
  refine ⟨hs, ?_⟩
  have hpos (p : OnePoint ℂ) :
      0 < density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) P σ.toFun) p := by
    have hd := mvfderiv_curveDeriv he.contMDiff hs hz p
    rw [show (fun z => (e (P z)).1) = sphereVector from funext fun z => congrArg Prod.fst (hP z)]
      at hd
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ := mvfderiv (𝓡∂ 2) sphereVector p
    have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [turn]
    have h0 : D (EuclideanSpace.single 0 1) =
        sphereVector p ⨯₃ D (EuclideanSpace.single 1 1) :=
      ht ▸ mvfderiv_sphereVector_turn p _
    have hne : D (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
      have := injective_mvfderiv_sphereVector p (h.trans (map_zero D).symm)
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
    have h6 : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) P σ.toFun) p = β (e (P p))
        ![(D (EuclideanSpace.single 1 1), 0), (D (EuclideanSpace.single 0 1), 0)] := by
      refine Eq.trans (congrArg (σ.toFun (P p)) (funext fun i => ?_)) ((hσ (P p) _ _).trans
        (congrArg₂ (fun v w => β (e (P p)) ![v, w]) (hd _) (hd _)))
      fin_cases i <;> rfl
    have h7 := hβ _ (hz p) (D (EuclideanSpace.single 1 1)) (by
      rw [hP]
      exact dotProduct_mvfderiv contMDiff_sphereVector (fun q => (sphereVector_mem q).1.1) p _) hne
    rw [show (e (P p)).1 = sphereVector p from congrArg Prod.fst (hP p)] at h7
    rwa [h6, h0]
  exact integral_pos_of_nonneg ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero
    σ).1.pullback hs).continuousInCharts (fun p => (hpos p).le) (hpos OnePoint.infty)

/-- The tangent lines of the zero section. -/
theorem mem_resolvedConifoldTangent {x : Coord} (hx : x ∈ zeroSection) {v : Fin 3 → ℝ}
    (hv : x.1 ⬝ᵥ v = 0) : (v, 0) ∈ resolvedConifoldTangent x := by
  refine ⟨hx.1, hv, ?_⟩
  rw [hx.2]
  show _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) + _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0
  rw [Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- The cut form is positive on the tangent lines of the zero section. -/
theorem IsCutArea.apply_pos (hτ : IsCutArea τ F) {a : ℝ} (ha : 0 < a) {x : Coord}
    (hx : x ∈ zeroSection) {v : Fin 3 → ℝ} (hv : x.1 ⬝ᵥ v = 0) (h0 : v ≠ 0) :
    0 < (coneForm + a • τ x) ![(v, 0), (x.1 ⨯₃ v, 0)] := by
  obtain ⟨r, hr, h3⟩ := hτ.eq_areaForm
  have h5 := h3 x hx.1 (by simpa [level, hx.2] using hr) _ (mem_resolvedConifoldTangent hx hv) _
    (mem_resolvedConifoldTangent hx (dot_self_cross x.1 v))
  have h1 : x.1 ⬝ᵥ x.1 = 1 := hx.1.1
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, h5, coneForm_apply,
    areaForm_apply]
  have h8 : 0 < v ⬝ᵥ v := Matrix.dotProduct_self_star_pos_iff.2 h0
  have h9 : 0 < a * (v ⬝ᵥ v) := mul_pos ha h8
  simp only [dotProduct, Fin.sum_univ_three] at h1 hv h9
  refine h9.trans_eq ?_
  simp only [cross_apply, Pi.zero_apply, Complex.zero_re, Complex.zero_im, Matrix.cons_val,
    mul_zero, sub_zero, Finset.sum_const_zero, zero_add, smul_eq_mul]
  linear_combination a * (x.1 0 * v 0 + x.1 1 * v 1 + x.1 2 * v 2) * hv -
    a * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * h1

variable {i : thickening Annulus.region → X} {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space}
  {R h β : ℝ} {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}

/-- **The areas of the curves** are determined by their winding number and their degree. -/
theorem IsFlatConormal.exists_area (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hτ : IsCutArea τ F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) :
    ∃ t₁ t₂ : ℝ, 0 < t₂ ∧ ∀ a > (0 : ℝ), ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
      IsRestriction e σ (fun x => coneForm + a • τ x) → ∀ (u : BareMap (range i)) (A),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun → HasClass (range i) u.toFun A →
          area u σ = (d A).1 * (2 * Real.pi * β) + a * (t₁ * (d A).1 + t₂ * (d A).2) := by
  by_cases hex : ∃ a₀ > (0 : ℝ), ∃ σ₀ : SymplecticForm 𝓘(ℝ, E) X,
    IsRestriction e σ₀ fun x => coneForm + a₀ • τ x
  swap
  · exact ⟨0, 1, one_pos, fun a ha σ hσ => (hex ⟨a, ha, σ, hσ⟩).elim⟩
  obtain ⟨a₀, ha₀, σ₀, hσ₀⟩ := hex
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  obtain ⟨⟨h1, h2, h3⟩, -, h4⟩ := hK.isLagrangianEmbedding hτ hi hσ₀
  obtain ⟨α, hα⟩ := exists_area_conifold σ₀ he hr
    ⟨isImmersion_of_injective_mfderiv (by simp) h2 h3, h1⟩ (funext fun m =>
      ContinuousAlternatingMap.ext fun v => (congrArg (σ₀.toFun (i m)) (funext fun k => by
        fin_cases k <;> rfl)).trans (h4 m (v 0) (v 1)))
  obtain ⟨H, hH⟩ := exists_torusHomotopyEquiv h1
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection he.isEmbedding hr
  obtain ⟨hdx, y, hdy, -, hxy⟩ := hd.exists_basis hH hP
  obtain ⟨hPs, hPa⟩ := integral_sphere_pos he (fun _ hx _ => hτ.apply_pos ha₀ hx) hσ₀ hP
  rw [hα _ _ _ hPs (hasClass_sphere (range i) P)] at hPa
  refine ⟨(α y - 2 * Real.pi * β - (d y).2 * α (relativeSphereClass (range i) P) / 2) / a₀,
    α (relativeSphereClass (range i) P) / 2 / a₀, by positivity, fun a ha σ hσ u A hu hA => ?_⟩
  have h5 := hσ.mul_integral_eq he.contMDiff hσ₀ hu
  rw [hα _ _ _ hu hA, hK.integral_coneForm hφ hd hu hA] at h5
  have h6 : α A = ((d A).2 - (d y).2 * (d A).1) / 2 * α (relativeSphereClass (range i) P) +
      (d A).1 * α y := by
    obtain ⟨k, hk⟩ := hxy A
    have h7 : d A = k.1 • (0, 2) + k.2 • d y := by rw [hk, map_add, map_zsmul, map_zsmul, hdx]
    have h8 : α A = k.1 * α (relativeSphereClass (range i) P) + k.2 * α y := by
      refine (congrArg α hk).trans ?_
      rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      rfl
    have h9 : (d A).1 = k.2 := by simp [h7, hdy]
    have h10 : (d A).2 = k.1 * 2 + k.2 * (d y).2 := by simp [h7]
    rw [h8, h9, h10]
    push_cast
    ring
  rw [h6] at h5
  refine mul_left_cancel₀ ha₀.ne' (h5.trans ?_)
  field_simp
  ring

end BareCurves
