/-
Restrictions of the glued fields to the two pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingStokes
import Canon.Lemmas.FieldTheory.BVBFV.Glued.WickSetting
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.DifferentialForm.EmbeddedExtension
import Canon.FieldTheory.BVBFV.GluedState

/-!
# Restriction of glued fields

The boundary of the glued manifold is a union of components of the boundaries of the pieces, so
each glued field is restricted to the pieces in exactly one way, linearly.

## Main definitions and results

* `BVBFV.BoundaryGluing.restrictionMap`: the two restrictions as a map of graded spaces.
* `BVBFV.BoundaryGluing.isFieldRestriction_left_right`: they are restrictions.
* `BVBFV.BoundaryGluing.isFieldRestriction_unique`: there are no others.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The boundary of the glued manifold has invertible differentials into those of the pieces. -/
theorem bijective_mfderiv_outer (z : P.N) :
    Bijective (mfderiv (𝓡 n) (𝓡 n) G.outer z) := by
  have houter := G.outer_spec.1.mdifferentiable (by simp) z
  have hmap : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl)
      (G.outer z) :=
    (G.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)).mdifferentiable (by simp) _
  have hcomp : P.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ G.outer :=
    funext G.outer_spec.2.2.2.1
  have hinj : Injective (mfderiv (𝓡 n) (𝓡 n) G.outer z) := by
    have h := P.incl_spec.2.2 z
    rw [hcomp, mfderiv_comp z hmap houter] at h
    exact Injective.of_comp (f := mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (G.fold ∘ Sum.map P₁.incl P₂.incl) (G.outer z)) h
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (mfderiv (𝓡 n) (𝓡 n) G.outer z).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := T)).1 hinj⟩

/-- The boundary of the glued manifold is closed in those of the pieces. -/
theorem isClosed_range_outer : IsClosed (range G.outer) :=
  (isCompact_range G.outer_spec.1.continuous).isClosed

/-- A point of the seam of the first piece is not on the boundary of the glued manifold. -/
theorem inl_seam₁_notMem_range_outer (s : G.S) : Sum.inl (G.seam₁ s) ∉ range G.outer := by
  rw [G.outer_spec.2.2.1]
  simp

/-- A point of the seam of the second piece is not on the boundary of the glued manifold. -/
theorem inr_seam₂_notMem_range_outer (s : G.S) : Sum.inr (G.seam₂ s) ∉ range G.outer := by
  rw [G.outer_spec.2.2.1]
  simp

/-- A form on the disjoint union is the sum of its restrictions to the summands. -/
theorem sumForm_pullback {q : ℕ}
    (η : (x : P₁.N ⊕ P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    sumForm (pullback (𝓡 n) (𝓡 n) Sum.inl η) (pullback (𝓡 n) (𝓡 n) Sum.inr η) = η := by
  funext x
  rcases x with x | x <;> refine ContinuousAlternatingMap.ext fun v => ?_
  · exact congrArg (η (Sum.inl x)) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
        (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl x)))
  · exact congrArg (η (Sum.inr x)) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
        (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := x)))

/-- The form on the boundaries of the pieces which is a given boundary field of the glued
manifold there and zero on the seam. -/
theorem exists_outerExtension {s : Set P.N} {q : ℕ} (α : formsOn P s q) :
    ∃ η : (x : P₁.N ⊕ P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) η ∧ (∀ y ∉ range G.outer, η y = 0) ∧
        pullback (𝓡 n) (𝓡 n) G.outer η = α.1 :=
  exists_isSmoothForm_pullback_eq_of_injective G.outer_spec.1 G.outer_spec.2.1
    G.bijective_mfderiv_outer G.isClosed_range_outer α.2.1

/-- The extension to the boundaries of the pieces, linearly. -/
def outerExtension (s : Set P.N) (q : ℕ) :
    formsOn P s q →ₗ[ℝ] (x : P₁.N ⊕ P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ where
  toFun α := (G.exists_outerExtension α).choose
  map_add' α β := by
    obtain ⟨-, h₀, h⟩ := (G.exists_outerExtension α).choose_spec
    obtain ⟨-, k₀, k⟩ := (G.exists_outerExtension β).choose_spec
    obtain ⟨-, l₀, l⟩ := (G.exists_outerExtension (α + β)).choose_spec
    refine eq_of_pullback_eq_of_eq_zero (fun z => (G.bijective_mfderiv_outer z).2) l₀
      (fun y hy => by rw [Pi.add_apply, h₀ y hy, k₀ y hy, add_zero]) ?_
    rw [pullback_add, h, k, l]
    rfl
  map_smul' c α := by
    obtain ⟨-, h₀, h⟩ := (G.exists_outerExtension α).choose_spec
    obtain ⟨-, l₀, l⟩ := (G.exists_outerExtension (c • α)).choose_spec
    refine eq_of_pullback_eq_of_eq_zero (fun z => (G.bijective_mfderiv_outer z).2) l₀
      (fun y hy => by rw [RingHom.id_apply, Pi.smul_apply, h₀ y hy, smul_zero]) ?_
    rw [RingHom.id_apply, pullback_smul, h, l]
    rfl

/-- The properties of the extension. -/
theorem outerExtension_spec {s : Set P.N} {q : ℕ} (α : formsOn P s q) :
    IsSmoothForm (𝓡 n) (G.outerExtension s q α) ∧
      (∀ y ∉ range G.outer, G.outerExtension s q α y = 0) ∧
        pullback (𝓡 n) (𝓡 n) G.outer (G.outerExtension s q α) = α.1 :=
  (G.exists_outerExtension α).choose_spec

/-- The extension vanishes over the complement of the set of the field. -/
theorem outerExtension_eq_zero {s : Set P.N} {q : ℕ} (α : formsOn P s q) {y : P₁.N ⊕ P₂.N}
    (hy : ∀ w, G.outer w = y → w ∉ s) : G.outerExtension s q α y = 0 := by
  by_cases hr : y ∈ range G.outer
  · obtain ⟨w, rfl⟩ := hr
    refine ContinuousAlternatingMap.ext fun v => ?_
    choose u hu using fun i => (G.bijective_mfderiv_outer w).2 (v i)
    have h := congrArg (fun a => a u) (congrFun (G.outerExtension_spec α).2.2 w)
    simp only [pullback_apply, show (fun i => mfderiv (𝓡 n) (𝓡 n) G.outer w (u i)) = v from
      funext hu, α.2.2 w (hy w rfl)] at h
    exact h
  · exact (G.outerExtension_spec α).2.1 y hr

/-- The restriction to the first piece of boundary fields. -/
def restrictLeft {s : Set P.N} {s₁ : Set P₁.N}
    (hs : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁) (q : ℕ) :
    formsOn P s q →ₗ[ℝ] formsOn P₁ s₁ q where
  toFun α := ⟨pullback (𝓡 n) (𝓡 n) Sum.inl (G.outerExtension s q α),
    (G.outerExtension_spec α).1.pullback ContMDiff.inl, fun y hy =>
      BoundaryKernel.pullback_eq_zero_apply
        (G.outerExtension_eq_zero α fun w hw hws => hy (hs w y hw hws))⟩
  map_add' α β := Subtype.ext (by
    show pullback _ _ _ (G.outerExtension s q (α + β)) = _
    rw [map_add, pullback_add]
    rfl)
  map_smul' c α := Subtype.ext (by
    show pullback _ _ _ (G.outerExtension s q (c • α)) = _
    rw [map_smul, pullback_smul]
    rfl)

/-- The restriction to the second piece of boundary fields. -/
def restrictRight {s : Set P.N} {s₂ : Set P₂.N}
    (hs : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) (q : ℕ) :
    formsOn P s q →ₗ[ℝ] formsOn P₂ s₂ q where
  toFun α := ⟨pullback (𝓡 n) (𝓡 n) Sum.inr (G.outerExtension s q α),
    (G.outerExtension_spec α).1.pullback ContMDiff.inr, fun y hy =>
      BoundaryKernel.pullback_eq_zero_apply
        (G.outerExtension_eq_zero α fun w hw hws => hy (hs w y hw hws))⟩
  map_add' α β := Subtype.ext (by
    show pullback _ _ _ (G.outerExtension s q (α + β)) = _
    rw [map_add, pullback_add]
    rfl)
  map_smul' c α := Subtype.ext (by
    show pullback _ _ _ (G.outerExtension s q (c • α)) = _
    rw [map_smul, pullback_smul]
    rfl)

/-- The `A`-part goes to the `A`-part of the first piece. -/
theorem outer_aPart_left : ∀ w y, G.outer w = Sum.inl y → w ∈ P.aPart → y ∈ P₁.aPart := by
  intro w y hw hwa
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
  simpa using hwa

/-- The `A`-part goes to the `A`-part of the second piece. -/
theorem outer_aPart_right : ∀ w y, G.outer w = Sum.inr y → w ∈ P.aPart → y ∈ P₂.aPart := by
  intro w y hw hwa
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
  simpa using hwa

/-- The `B`-part goes to the `B`-part of the first piece. -/
theorem outer_bPart_left : ∀ w y, G.outer w = Sum.inl y → w ∈ P.bPart → y ∈ P₁.bPart := by
  intro w y hw hwb hy
  refine hwb ?_
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw]
  simpa using hy

/-- The `B`-part goes to the `B`-part of the second piece. -/
theorem outer_bPart_right : ∀ w y, G.outer w = Sum.inr y → w ∈ P.bPart → y ∈ P₂.bPart := by
  intro w y hw hwb hy
  refine hwb ?_
  rw [G.outer_spec.2.2.2.2, mem_preimage, hw]
  simpa using hy

/-- The restriction of a glued field to the first piece. -/
def leftRestriction : (gluedFields G).Point → (stateFields P₁).Point
  | ⟨Sum.inl ⟨g⟩, v⟩ => ⟨Sum.inl ⟨g⟩, v.1⟩
  | ⟨Sum.inr (Sum.inl q), α⟩ =>
      ⟨Sum.inr (Sum.inl q), G.restrictLeft G.outer_aPart_left q α⟩
  | ⟨Sum.inr (Sum.inr q), β⟩ =>
      ⟨Sum.inr (Sum.inr q), G.restrictLeft G.outer_bPart_left q β⟩

/-- The restriction of a glued field to the second piece. -/
def rightRestriction : (gluedFields G).Point → (stateFields P₂).Point
  | ⟨Sum.inl ⟨g⟩, v⟩ => ⟨Sum.inl ⟨g⟩, v.2⟩
  | ⟨Sum.inr (Sum.inl q), α⟩ =>
      ⟨Sum.inr (Sum.inl q), G.restrictRight G.outer_aPart_right q α⟩
  | ⟨Sum.inr (Sum.inr q), β⟩ =>
      ⟨Sum.inr (Sum.inr q), G.restrictRight G.outer_bPart_right q β⟩

/-- The restrictions keep degrees. -/
theorem degree_leftRestriction : ∀ x : (gluedFields G).Point,
    (stateFields P₁).degree (G.leftRestriction x).1 = (gluedFields G).degree x.1
  | ⟨Sum.inl ⟨_⟩, _⟩ | ⟨Sum.inr (Sum.inl _), _⟩ | ⟨Sum.inr (Sum.inr _), _⟩ => rfl

/-- The restrictions keep degrees. -/
theorem degree_rightRestriction : ∀ x : (gluedFields G).Point,
    (stateFields P₂).degree (G.rightRestriction x).1 = (gluedFields G).degree x.1
  | ⟨Sum.inl ⟨_⟩, _⟩ | ⟨Sum.inr (Sum.inl _), _⟩ | ⟨Sum.inr (Sum.inr _), _⟩ => rfl

/-- The two restrictions as a map of graded spaces. -/
def restrictionMap : GradedMap (gluedFields G) ((stateFields P₁).prod (stateFields P₂)) 0 where
  components
    | Sum.inl ⟨g⟩ => [⟨Sum.inl (Sum.inl ⟨g⟩), LinearMap.fst ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)⟩,
        ⟨Sum.inr (Sum.inl ⟨g⟩), LinearMap.snd ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)⟩]
    | Sum.inr (Sum.inl q) => [⟨Sum.inl (Sum.inr (Sum.inl q)), G.restrictLeft G.outer_aPart_left q⟩,
        ⟨Sum.inr (Sum.inr (Sum.inl q)), G.restrictRight G.outer_aPart_right q⟩]
    | Sum.inr (Sum.inr q) => [⟨Sum.inl (Sum.inr (Sum.inr q)), G.restrictLeft G.outer_bPart_left q⟩,
        ⟨Sum.inr (Sum.inr (Sum.inr q)), G.restrictRight G.outer_bPart_right q⟩]
  degree_eq
    | Sum.inl ⟨_⟩, c, hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact (add_zero _).symm
    | Sum.inr (Sum.inl _), c, hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact (add_zero _).symm
    | Sum.inr (Sum.inr _), c, hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact (add_zero _).symm

/-- The images under the map are the two restrictions. -/
theorem restrictionMap_apply : ∀ x : (gluedFields G).Point, G.restrictionMap.apply x =
    [leftEntry (stateFields P₂) (G.leftRestriction x),
      rightEntry (stateFields P₁) (G.rightRestriction x)]
  | ⟨Sum.inl ⟨_⟩, _⟩ | ⟨Sum.inr (Sum.inl _), _⟩ | ⟨Sum.inr (Sum.inr _), _⟩ => rfl

/-- The restrictions of a boundary field vanish on the seam and give it back. -/
theorem restrict_spec {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {q : ℕ} (α : formsOn P s q) :
    (∀ p, (G.restrictLeft h₁ q α).1 (G.seam₁ p) = 0 ∧
      (G.restrictRight h₂ q α).1 (G.seam₂ p) = 0) ∧
      α.1 = pullback (𝓡 n) (𝓡 n) G.outer
        (sumForm (G.restrictLeft h₁ q α).1 (G.restrictRight h₂ q α).1) := by
  obtain ⟨-, h0, h⟩ := G.outerExtension_spec α
  refine ⟨fun p => ⟨BoundaryKernel.pullback_eq_zero_apply (h0 _ (G.inl_seam₁_notMem_range_outer p)),
    BoundaryKernel.pullback_eq_zero_apply (h0 _ (G.inr_seam₂_notMem_range_outer p))⟩, ?_⟩
  exact h.symm.trans (congrArg _ (sumForm_pullback _).symm)

/-- **The restrictions are restrictions of fields.** -/
theorem isFieldRestriction_left_right : ∀ x : (gluedFields G).Point,
    IsFieldRestriction G x (G.leftRestriction x) (G.rightRestriction x)
  | ⟨Sum.inl ⟨_⟩, _⟩ => ⟨rfl, rfl⟩
  | ⟨Sum.inr (Sum.inl _), α⟩ => ⟨_, _, rfl, rfl, G.restrict_spec _ _ α⟩
  | ⟨Sum.inr (Sum.inr _), β⟩ => ⟨_, _, rfl, rfl, G.restrict_spec _ _ β⟩

/-- Forms on the pieces which vanish on the seam and give back a field are its restrictions. -/
theorem restrict_unique {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {q : ℕ} (α : formsOn P s q)
    (α₁ : formsOn P₁ s₁ q) (α₂ : formsOn P₂ s₂ q)
    (h0 : ∀ p, α₁.1 (G.seam₁ p) = 0 ∧ α₂.1 (G.seam₂ p) = 0)
    (h : α.1 = pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁.1 α₂.1)) :
    α₁ = G.restrictLeft h₁ q α ∧ α₂ = G.restrictRight h₂ q α := by
  have hz : ∀ (β₁ : formsOn P₁ s₁ q) (β₂ : formsOn P₂ s₂ q),
      (∀ p, β₁.1 (G.seam₁ p) = 0 ∧ β₂.1 (G.seam₂ p) = 0) →
        ∀ y ∉ range G.outer, sumForm β₁.1 β₂.1 y = 0 := by
    intro β₁ β₂ hp y hy
    rw [G.outer_spec.2.2.1] at hy
    rcases y with y | y
    · obtain ⟨p, rfl⟩ : y ∈ range G.seam₁ := by simpa using hy
      exact (hp p).1
    · obtain ⟨p, rfl⟩ : y ∈ range G.seam₂ := by simpa using hy
      exact (hp p).2
  obtain ⟨g0, g⟩ := G.restrict_spec h₁ h₂ α
  have he := eq_of_pullback_eq_of_eq_zero (fun z => (G.bijective_mfderiv_outer z).2)
    (hz α₁ α₂ h0) (hz _ _ g0) (h.symm.trans g)
  exact ⟨Subtype.ext (funext fun y => congrFun he (Sum.inl y)),
    Subtype.ext (funext fun y => congrFun he (Sum.inr y))⟩

/-- **Restrictions of fields are unique.** -/
theorem isFieldRestriction_unique : ∀ (x : (gluedFields G).Point)
    (x₁ : (stateFields P₁).Point) (x₂ : (stateFields P₂).Point),
    IsFieldRestriction G x x₁ x₂ → x₁ = G.leftRestriction x ∧ x₂ = G.rightRestriction x
  | ⟨Sum.inl ⟨_⟩, _⟩, _, _, h => h
  | ⟨Sum.inr (Sum.inl q), α⟩, _, _, ⟨α₁, α₂, e₁, e₂, h0, h⟩ => by
    obtain ⟨rfl, rfl⟩ :=
      G.restrict_unique G.outer_aPart_left G.outer_aPart_right α α₁ α₂ h0 h
    exact ⟨e₁, e₂⟩
  | ⟨Sum.inr (Sum.inr q), β⟩, _, _, ⟨β₁, β₂, e₁, e₂, h0, h⟩ => by
    obtain ⟨rfl, rfl⟩ :=
      G.restrict_unique G.outer_bPart_left G.outer_bPart_right β β₁ β₂ h0 h
    exact ⟨e₁, e₂⟩

end BVBFV.BoundaryGluing
