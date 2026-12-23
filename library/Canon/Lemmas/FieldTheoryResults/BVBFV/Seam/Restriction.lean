/-
A pairing along a seam from contractions that are formal in the outer variables.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.PairSum

/-!
# The pairing along a seam from contractions

A variable of the glued state has at most one image on each piece, linearly.  If the contraction
along the seam exists on all outer variables and is formal in those of either piece, its sum over
the divisions of a list is the pairing along the seam.

## Main definitions

* `FieldTheoryResults.BVBFV.restrictVariableLeft`, `FieldTheoryResults.BVBFV.restrictVariableRight`: the images on the
  two pieces.

## Main results

* `FieldTheoryResults.BVBFV.exists_isCompositeSeamPairing_of_contraction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section SingleImage

variable {W W' : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]

omit [Algebra ℝ R] in
/-- A substitution along a map with at most one image of each vector: the value at the images if
all exist, zero otherwise. -/
theorem comap_eq_ite_filterMap (L : GradedMap W W' 0) (r : W.Point → Option W'.Point)
    (hr : ∀ x, L.apply x = (r x).toList) (f : List W'.Point → R) (l : List W.Point) :
    comap L f l = if ∀ x ∈ l, (r x).isSome then f (l.filterMap r) else 0 := by
  induction l generalizing f with
  | nil => simp [comap, GradedMap.choices]
  | cons x l ih =>
    rw [comap_cons, hr]
    cases hx : r x with
    | none => simp [hx]
    | some y => simp [hx, ih, insertion]

end SingleImage

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

section AnyFields

variable {ρ₁ ρ₂ : Type} (deg₁ : ρ₁ → ℕ) (deg₂ : ρ₂ → ℕ) (ι : Type) {s : Set P.N}

/-- The part on the first piece of a variable of the glued manifold, with residual coordinates of
both pieces, as a map of graded spaces.  The fields `𝔸` live on `s` and on `s₁`. -/
def restrictVariableLeft {s₁ : Set P₁.N} (hA : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (hB : ∀ w y, G.outer w = Sum.inl y → w ∈ sᶜ → y ∈ s₁ᶜ) :
    GradedMap (compositeSpace n P.N ι (ρ₁ ⊕ ρ₂) s (Sum.elim deg₁ deg₂))
      (compositeSpace n P₁.N ι ρ₁ s₁ deg₁) 0 where
  components
    | Sum.inl (inA, i, Sum.inl r) => [⟨Sum.inl (inA, i, r), (LinearMap.id : ℝ →ₗ[ℝ] ℝ)⟩]
    | Sum.inl (_, _, Sum.inr _) => []
    | Sum.inr (true, I, q) => [⟨Sum.inr (true, I, q), G.restrictLeft hA q⟩]
    | Sum.inr (false, I, q) => [⟨Sum.inr (false, I, q), G.restrictLeft hB q⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inl _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm
    | Sum.inl (_, _, Sum.inr _), c, hc => by simp at hc
    | Sum.inr (true, _, _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm
    | Sum.inr (false, _, _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm

/-- The part on the second piece. -/
def restrictVariableRight {s₂ : Set P₂.N} (hA : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂)
    (hB : ∀ w y, G.outer w = Sum.inr y → w ∈ sᶜ → y ∈ s₂ᶜ) :
    GradedMap (compositeSpace n P.N ι (ρ₁ ⊕ ρ₂) s (Sum.elim deg₁ deg₂))
      (compositeSpace n P₂.N ι ρ₂ s₂ deg₂) 0 where
  components
    | Sum.inl (_, _, Sum.inl _) => []
    | Sum.inl (inA, i, Sum.inr r) => [⟨Sum.inl (inA, i, r), (LinearMap.id : ℝ →ₗ[ℝ] ℝ)⟩]
    | Sum.inr (true, I, q) => [⟨Sum.inr (true, I, q), G.restrictRight hA q⟩]
    | Sum.inr (false, I, q) => [⟨Sum.inr (false, I, q), G.restrictRight hB q⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inl _), c, hc => by simp at hc
    | Sum.inl (_, _, Sum.inr _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm
    | Sum.inr (true, _, _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm
    | Sum.inr (false, _, _), c, hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact (add_zero _).symm

end AnyFields

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {ι : Type}

variable (c₁ c₂ ι) in
/-- The part on the first piece, for the residual coordinates of given bases. -/
abbrev leftVariable : GradedMap (gluedVariables c₁ c₂ G ι) (c₁.gaugeData.variables ι) 0 :=
  restrictVariableLeft G c₁.gaugeData.deg c₂.gaugeData.deg ι (s₁ := c₁.gaugeData.aPart)
    G.outer_aPart_left G.outer_bPart_left

variable (c₁ c₂ ι) in
/-- The part on the second piece, for the residual coordinates of given bases. -/
abbrev rightVariable : GradedMap (gluedVariables c₁ c₂ G ι) (c₂.gaugeData.variables ι) 0 :=
  restrictVariableRight G c₁.gaugeData.deg c₂.gaugeData.deg ι (s₂ := c₂.gaugeData.aPart)
    G.outer_aPart_right G.outer_bPart_right

/-- A variable has at most one part on each piece. -/
theorem apply_toList : ∀ x : (gluedVariables c₁ c₂ G ι).Point,
    (leftVariable G c₁ c₂ ι).apply x = ((leftVariable G c₁ c₂ ι).apply x).head?.toList ∧
      (rightVariable G c₁ c₂ ι).apply x = ((rightVariable G c₁ c₂ ι).apply x).head?.toList
  | ⟨Sum.inl (_, _, Sum.inl _), _⟩ | ⟨Sum.inl (_, _, Sum.inr _), _⟩
  | ⟨Sum.inr (true, _, _), _⟩ | ⟨Sum.inr (false, _, _), _⟩ => ⟨rfl, rfl⟩

/-- These parts are the restrictions of the variable. -/
theorem isVariableRestriction_variables : ∀ x : (gluedVariables c₁ c₂ G ι).Point,
    IsVariableRestriction G x ((leftVariable G c₁ c₂ ι).apply x).head?
      ((rightVariable G c₁ c₂ ι).apply x).head?
  | ⟨Sum.inl (_, _, Sum.inl _), _⟩ | ⟨Sum.inl (_, _, Sum.inr _), _⟩ => ⟨rfl, rfl⟩
  | ⟨Sum.inr (true, _, _), α⟩ =>
      ⟨_, _, rfl, rfl, G.restrict_spec G.outer_aPart_left G.outer_aPart_right α⟩
  | ⟨Sum.inr (false, _, _), β⟩ =>
      ⟨_, _, rfl, rfl, G.restrict_spec G.outer_bPart_left G.outer_bPart_right β⟩

/-- **A pairing along the seam exists** if the contraction exists on all outer variables and is
formal in those of each piece. -/
theorem exists_isCompositeSeamPairing_of_contraction [Fintype ι]
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    (w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing)
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c)) :
    ∃ F, IsCompositeSeamPairing G f₁ f₂ F := by
  classical
  set r₁ := fun x => ((leftVariable G c₁ c₂ ι).apply x).head?
  set r₂ := fun x => ((rightVariable G c₁ c₂ ι).apply x).head?
  refine ⟨pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) w, pairSum_mem hw, r₁, r₂,
    isVariableRestriction_variables G, fun l => ⟨fun s t => comap (leftVariable G c₁ c₂ ι)
      (fun a => comap (rightVariable G c₁ c₂ ι) (w a) t) s, fun s _ h => ?_, fun s _ h => ?_,
      rfl⟩⟩
  · dsimp only
    rw [comap_eq_ite_filterMap _ r₁ (fun x => (apply_toList G x).1), if_pos h.1,
      comap_eq_ite_filterMap _ r₂ (fun x => (apply_toList G x).2), if_pos h.2]
    exact hc _ _
  · dsimp only
    rw [comap_eq_ite_filterMap _ r₁ (fun x => (apply_toList G x).1)]
    split_ifs with h₁
    · rw [comap_eq_ite_filterMap _ r₂ (fun x => (apply_toList G x).2),
        if_neg fun h₂ => h ⟨h₁, h₂⟩]
    · rfl

end FieldTheoryResults.BVBFV
