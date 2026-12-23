import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Twist

/-!
# Translates of a bundle and rescaled restriction maps

Iterating twists by points translates a bundle. Multiplying the restriction maps from the charts by
units on the overlap moves a bundle along the divisor of the coordinate; this commutes with
twisting, so both shift the Euler characteristic by the number of points.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.addPoints`, `removePoints`, `rescale`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {K : Type u} [Field K] [Algebra k K]

/-- The bundle with the restriction maps multiplied by units on the overlap. -/
noncomputable def rescale (L : C.Bundle K) (v w : (K ⊗[k] C.A)ˣ) : C.Bundle K where
  M₀ := L.M₀
  M₁ := L.M₁
  M := L.M
  ι₀ := ((LinearMap.lsmul (K ⊗[k] C.A) L.M (v : K ⊗[k] C.A)).restrictScalars K).comp L.ι₀
  ι₁ := ((LinearMap.lsmul (K ⊗[k] C.A) L.M (w : K ⊗[k] C.A)).restrictScalars K).comp L.ι₁
  map_smul₀ a p := by simp [L.map_smul₀]
  map_smul₁ a p := by simp [L.map_smul₁]
  injective₀ p q h := L.injective₀ (v.isUnit.smul_left_cancel.1 h)
  injective₁ p q h := L.injective₁ (w.isUnit.smul_left_cancel.1 h)
  exists_pow₀ m := by
    obtain ⟨n, p, hp⟩ := L.exists_pow₀ ((↑v⁻¹ : K ⊗[k] C.A) • m)
    exact ⟨n, p, by simp [hp, smul_smul]⟩
  exists_pow₁ m := by
    obtain ⟨n, p, hp⟩ := L.exists_pow₁ ((↑w⁻¹ : K ⊗[k] C.A) • m)
    exact ⟨n, p, by simp [hp, smul_smul]⟩

/-- A morphism between the rescaled bundles. -/
noncomputable def Hom.rescale {L L' : C.Bundle K} (f : Hom L L') (v w : (K ⊗[k] C.A)ˣ) :
    Hom (L.rescale v w) (L'.rescale v w) where
  map₀ := f.map₀
  map₁ := f.map₁
  map := f.map
  map_ι₀ (p : L.M₀) := (f.map.map_smul _ _).trans
    (congrArg ((v : K ⊗[k] C.A) • ·) (f.map_ι₀ p))
  map_ι₁ (p : L.M₁) := (f.map.map_smul _ _).trans
    (congrArg ((w : K ⊗[k] C.A) • ·) (f.map_ι₁ p))

/-- Rescaling carries twists to twists. -/
theorem Hom.IsTwist.rescale {L L' : C.Bundle K} {f : Hom L L'} {e : C.A →ₐ[k] k}
    (h : f.IsTwist e) (v w : (K ⊗[k] C.A)ˣ) : (f.rescale v w).IsTwist e :=
  ⟨h.injective, h.range_map, h.range_map₀, h.range_map₁⟩

variable [IsAlgClosed k]

/-- The translate of a bundle by a list of points. -/
noncomputable def addPoints : C.Bundle K → List (C.A →ₐ[k] k) → C.Bundle K
  | L, [] => L
  | L, e :: E => addPoints (L.addPoint e) E

/-- The translate of a bundle by minus a list of points. -/
noncomputable def removePoints : C.Bundle K → List (C.A →ₐ[k] k) → C.Bundle K
  | L, [] => L
  | L, e :: E => removePoints (L.removePoint e) E

/-- Adding points raises the Euler characteristic by their number, also after rescaling. -/
theorem euler_rescale_addPoints (L : C.Bundle K) (E : List (C.A →ₐ[k] k))
    (v w : (K ⊗[k] C.A)ˣ) :
    ((L.addPoints E).rescale v w).euler = (L.rescale v w).euler + E.length := by
  induction E generalizing L with
  | nil => simp [addPoints]
  | cons e E ih =>
    rw [addPoints, ih, ((L.isTwist_addHom e).rescale v w).euler_eq, List.length_cons]
    push_cast
    ring

/-- Adding points raises the Euler characteristic by their number. -/
theorem euler_addPoints (L : C.Bundle K) (E : List (C.A →ₐ[k] k)) :
    (L.addPoints E).euler = L.euler + E.length := by
  induction E generalizing L with
  | nil => simp [addPoints]
  | cons e E ih =>
    rw [addPoints, ih, (L.isTwist_addHom e).euler_eq, List.length_cons]
    push_cast
    ring

/-- Removing points lowers the Euler characteristic by their number. -/
theorem euler_removePoints (L : C.Bundle K) (E : List (C.A →ₐ[k] k)) :
    (L.removePoints E).euler = L.euler - E.length := by
  induction E generalizing L with
  | nil => simp [removePoints]
  | cons e E ih =>
    rw [removePoints, ih, (L.isTwist_removeHom e).euler_eq, List.length_cons]
    push_cast
    ring

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
