/-
The volume form of the symplectisation and transverse intersections of surfaces.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Manifold.Intersection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The volume form of the symplectisation

The function `volume α x` that gives the signs of intersections is an alternating form, and for a
contact form `α` it is a volume form.  So the sign of a common point of two surfaces is not zero if
and only if their differentials span the tangent space.

## Main results

* `EmbeddedContact.volume_comp`: a linear map multiplies volumes by its determinant.
* `EmbeddedContact.volume_ne_zero_iff`: only dependent vectors have the volume zero.
* `EmbeddedContact.intersectionSign_ne_zero_iff`: signs and transversality.
-/

open Manifold3 Module Function
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']

variable (α) in
/-- The form `ds ∧ α ∧ dα` at a point over `x`. -/
def volumeForm (x : M) : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→L[ℝ] ℝ :=
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight
      (η.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))))

/-- The function `volume α x` is an alternating form. -/
theorem volumeForm_apply (x : M) (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    volumeForm α x w = volume α x w := by
  rw [volumeForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  exact zsmul_eq_mul _ _ |>.trans (by simp; exact Or.inl rfl)

/-- A linear map multiplies volumes by its determinant. -/
theorem volume_comp (x : M)
    (L : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
    (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    volume α x (L ∘ w) = LinearMap.det L * volume α x w := by
  let b : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := finBasisOfFinrankEq ℝ _ (by simp)
  have h : ∀ w, volume α x w = volume α x b * b.det w := fun w => by
    rw [← volumeForm_apply, ← volumeForm_apply]
    exact congrArg (fun f : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => f w)
      ((volumeForm α x).toAlternatingMap.eq_smul_basis_det b)
  rw [h, h w, b.det_comp]
  ring

/-- The volume of three vectors of `M` together with the unit vector of the line. -/
theorem volume_line (x : M) (a b c : EuclideanSpace ℝ (Fin 3)) :
    volume α x ![(1, 0), (0, a), (0, b), (0, c)] = Manifold.wedgeOne (𝓡 3)
      (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x ![a, b, c] := by
  have h : (fun j => ((![(1, 0), (0, a), (0, b), (0, c)] : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
      (Fin.succAbove 0 j)).2) = ![a, b, c] := by
    funext j; fin_cases j <;> rfl
  rw [volume, Fin.sum_univ_succ, h, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · exact (congrArg (· * _) (by simp)).trans (one_mul _)
  · fin_cases j <;> simp

/-- The form `ds ∧ α ∧ dα` of a contact form `α` is a volume form. -/
theorem volume_ne_zero_iff (hα : IsContactForm o α) (x : M)
    {w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} :
    volume α x w ≠ 0 ↔ LinearIndependent ℝ w := by
  obtain ⟨Ω, b, hb, hΩ⟩ := Reeb.exists_wedge hα x
  let v : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := ![(1, 0), (0, b 0), (0, b 1), (0, b 2)]
  have hv : volume α x v = Ω b := by
    have hb3 : (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![b 0, b 1, b 2] := by
      funext j; fin_cases j <;> rfl
    have h1 : ∀ d : EuclideanSpace ℝ (Fin 3), (fun _ => d) = (![d] : Fin 1 → _) := fun d => by
      funext i; fin_cases i; rfl
    rw [volume_line, hb3, hΩ, h1, h1, h1]
    exact Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x (b 0) (b 1) (b 2)
  constructor
  · intro h
    by_contra hw
    rw [← volumeForm_apply] at h
    exact h ((volumeForm α x).toAlternatingMap.map_linearDependent w hw)
  · intro h
    let c : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
      basisOfLinearIndependentOfCardEqFinrank h (by simp)
    have hc : ⇑c = w := by simp [c]
    have h2 := ((volumeForm α x).toAlternatingMap.map_basis_ne_zero_iff c).2 fun h0 => hb.ne' <| by
      rw [← hv, ← volumeForm_apply]
      exact congrArg (fun f : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => f v) h0
    rw [hc] at h2
    rw [← volumeForm_apply]
    exact h2

omit [IsManifold (𝓡 3) ∞ M] in
/-- The function `pairDeriv g z` is the differential of `g`. -/
theorem pairDeriv_eq_mfderiv {g : D → ℝ × M} {z : D}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) (h : ℂ) :
    pairDeriv g z h = (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) h := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (g z').1) z :=
    mdifferentiableAt_fst.comp z hg
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (g z').2) z :=
    mdifferentiableAt_snd.comp z hg
  exact (congrArg (fun f : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => f h) (mfderiv_prodMk h1 h2)).symm

/-- The sign of an intersection is not zero if and only if the intersection is transverse. -/
theorem intersectionSign_ne_zero_iff (hα : IsContactForm o α) {g : D → ℝ × M} {g' : D' → ℝ × M}
    {z : D} {w : D'} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    (hg' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g' w) :
    intersectionSign α g g' z w ≠ 0 ↔
      Surjective (Manifold.sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g g' z w) := by
  let S : ℂ × ℂ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    Manifold.sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g g' z w
  have hS1 : ∀ h : ℂ, pairDeriv g z h = S (h, 0) := fun h => by
    rw [pairDeriv_eq_mfderiv hg]
    exact ((LinearMap.coprod_apply _ _ _).trans
      ((congrArg _ (map_zero _)).trans (add_zero _))).symm
  have hS2 : ∀ h : ℂ, pairDeriv g' w h = S (0, h) := fun h => by
    rw [pairDeriv_eq_mfderiv hg']
    exact ((LinearMap.coprod_apply _ _ _).trans
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))).symm
  let c : Basis (Fin 2 ⊕ Fin 2) ℝ (ℂ × ℂ) := Complex.basisOneI.prod Complex.basisOneI
  have hS : (![pairDeriv g z 1, pairDeriv g z Complex.I, pairDeriv g' w 1,
      pairDeriv g' w Complex.I] : Fin 4 → _) = (S ∘ c) ∘ finSumFinEquiv.symm := by
    rw [hS1, hS1, hS2, hS2, Equiv.eq_comp_symm]
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [c] <;> rfl
  have hr : Submodule.span ℝ (Set.range (S ∘ c)) = LinearMap.range S := by
    rw [Set.range_comp, Submodule.span_image, c.span_eq, Submodule.map_top]
  have hs : ∀ s : SignType, (s : ℤ) ≠ 0 ↔ s ≠ 0 := by decide
  rw [intersectionSign, hS, hs, Ne, sign_eq_zero_iff, ← Ne, volume_ne_zero_iff hα,
    linearIndependent_equiv]
  refine ⟨fun h => LinearMap.range_eq_top.1 (hr ▸ h.span_eq_top_of_card_eq_finrank (by simp)),
    fun h => linearIndependent_of_top_le_span_of_card_eq_finrank
      (hr ▸ (LinearMap.range_eq_top.2 h).ge) (by simp)⟩

end EmbeddedContact
