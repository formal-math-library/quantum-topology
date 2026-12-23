/-
Formal functions of restricted fields.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy.Core
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictionParts

/-!
# Formal functions of restricted fields

A formal function pulled back by the restriction of fields takes, on a list of fields, the value of
the function on the list of their restrictions.  So restrictions compose, and the restriction along
the identity changes nothing.

## Main definitions

* `FieldTheoryResults.BVBFV.fieldRestriction`: the restriction of one field.

## Main results

* `FieldTheoryResults.BVBFV.comap_restrictionMap_apply`: **the value on a list of fields.**
* `FieldTheoryResults.BVBFV.comap_restrictionMap_id`, `FieldTheoryResults.BVBFV.comap_restrictionMap_comp`:
  restriction is functorial.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {ι ρ ρ₁ : Type} {aPart : Set N} {a₁ : Set N₁} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ}
  (j : N₁ → N) (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : a₁ = j ⁻¹' aPart)
  (res : ρ → Option ρ₁) (hres : ∀ r r', res r = some r' → deg₁ r' = deg r)
  {R : Type*} [CommRing R] [Algebra ℝ R]

variable (deg deg₁) in
/-- The restriction of one field: a form is pulled back, and a residual coordinate becomes its
partner, if it has one. -/
def fieldRestriction : (compositeSpace n N ι ρ aPart deg).Point →
    Option (compositeSpace n N₁ ι ρ₁ a₁ deg₁).Point
  | ⟨Sum.inl (inA, i, r), t⟩ => (res r).map fun r' => ⟨Sum.inl (inA, i, r'), t⟩
  | ⟨Sum.inr (inA, I, q), α⟩ =>
    some ⟨Sum.inr (inA, I, q), sidePullback j hj (preimage_side ha inA) q α⟩

/-- The components of the restriction on one field. -/
theorem apply_restrictionParts (x : (compositeSpace n N ι ρ aPart deg).Point) :
    (restrictionParts j hj ha res hres).apply x =
      (fieldRestriction deg deg₁ j hj ha res x).toList := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · simp only [GradedMap.apply, restrictionParts, fieldRestriction, List.map_map]
    cases res r <;> rfl
  · rfl

/-- **A formal function of the restricted fields** takes its value on the list of the restrictions,
and is zero if a residual coordinate has none. -/
theorem comap_restrictionMap_apply {F : List (compositeSpace n N₁ ι ρ₁ a₁ deg₁).Point → R}
    (hF : F ∈ formalFunctions _ R) (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    (restrictionMap j hj ha res hres).comap F l =
      ((l.mapM (fieldRestriction deg deg₁ j hj ha res)).map F).getD 0 := by
  rw [comap_restrictionMap j hj ha res hres hF]
  clear hF
  induction l generalizing F with
  | nil => exact comap_nil _ F
  | cons x l ih =>
    rw [comap_cons, List.mapM_cons, apply_restrictionParts]
    simp only [ih]
    cases fieldRestriction deg deg₁ j hj ha res x <;>
      cases l.mapM (fieldRestriction deg deg₁ j hj ha res) <;> simp [insertion]

/-- **Restriction along the identity** changes no formal function. -/
theorem comap_restrictionMap_id {F : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hF : F ∈ formalFunctions _ R) :
    (restrictionMap id contMDiff_id rfl some
      fun _ _ h => congrArg deg (Option.some.inj h).symm).comap F = F := by
  have h : fieldRestriction (n := n) (ι := ι) (aPart := aPart) deg deg id contMDiff_id rfl some =
      some := by
    funext x
    obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · rfl
    · exact congrArg (fun v => some (⟨Sum.inr (inA, I, q), v⟩ :
        (compositeSpace n N ι ρ aPart deg).Point)) (Subtype.ext (Manifold.pullback_id v.1))
  funext l
  rw [comap_restrictionMap_apply _ _ _ _ _ hF, h]
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    refine Eq.trans ?_ (ih (insertion_mem hF x))
    rw [List.mapM_cons]
    cases l.mapM (some : (compositeSpace n N ι ρ aPart deg).Point → _) <;> simp [insertion]

variable {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂] {ρ₂ : Type} {a₂ : Set N₂} {deg₂ : ρ₂ → ℕ}
  (j₂ : N₂ → N₁) (hj₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₂) (ha₂ : a₂ = j₂ ⁻¹' a₁)
  (res₂ : ρ₁ → Option ρ₂) (hres₂ : ∀ r r', res₂ r = some r' → deg₂ r' = deg₁ r)

/-- **Restrictions compose.** -/
theorem comap_restrictionMap_comp {F : List (compositeSpace n N₂ ι ρ₂ a₂ deg₂).Point → R}
    (hF : F ∈ formalFunctions _ R) (ha₃ : a₂ = j ∘ j₂ ⁻¹' aPart)
    (hres₃ : ∀ r r', (res r).bind res₂ = some r' → deg₂ r' = deg r) :
    (restrictionMap j hj ha res hres).comap ((restrictionMap j₂ hj₂ ha₂ res₂ hres₂).comap F) =
      (restrictionMap (j ∘ j₂) (hj.comp hj₂) ha₃ (fun r => (res r).bind res₂) hres₃).comap F := by
  have h (x : (compositeSpace n N ι ρ aPart deg).Point) :
      fieldRestriction deg deg₂ (j ∘ j₂) (hj.comp hj₂) ha₃ (fun r => (res r).bind res₂) x =
        (fieldRestriction deg deg₁ j hj ha res x).bind
          (fieldRestriction deg₁ deg₂ j₂ hj₂ ha₂ res₂) := by
    obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · simp only [fieldRestriction]
      cases res r <;> rfl
    · exact congrArg (fun v => some (⟨Sum.inr (inA, I, q), v⟩ :
        (compositeSpace n N₂ ι ρ₂ a₂ deg₂).Point)) (Subtype.ext (Manifold.pullback_comp
          (hj.mdifferentiable (by simp)) (hj₂.mdifferentiable (by simp)) v.1))
  funext l
  rw [comap_restrictionMap_apply _ _ _ _ _ hF, comap_restrictionMap_apply j hj ha res hres
    (comap_restrictionMap j₂ hj₂ ha₂ res₂ hres₂ hF ▸ comap_mem _ hF)]
  have hl : l.mapM (fieldRestriction deg deg₂ (j ∘ j₂) (hj.comp hj₂) ha₃
        fun r => (res r).bind res₂) = (l.mapM (fieldRestriction deg deg₁ j hj ha res)).bind
        fun k => k.mapM (fieldRestriction deg₁ deg₂ j₂ hj₂ ha₂ res₂) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.mapM_cons, List.mapM_cons, ih, h]
      cases fieldRestriction deg deg₁ j hj ha res x <;>
        cases l.mapM (fieldRestriction deg deg₁ j hj ha res) <;> simp
  rw [hl]
  cases l.mapM (fieldRestriction deg deg₁ j hj ha res)
  · rfl
  · exact comap_restrictionMap_apply j₂ hj₂ ha₂ res₂ hres₂ hF _

end FieldTheoryResults.BVBFV
