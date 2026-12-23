import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

/-!
# Orthogonal spectra with discrete levels

A pointed set, taken at every level with the trivial action of the orthogonal groups, is an
orthogonal spectrum whose structure maps from spheres of positive dimension are trivial. A group
that acts on the pointed set acts on this spectrum.
-/

noncomputable section

open CategoryTheory OnePoint

namespace ComplementaryLemmas.DiscreteSpectrum

variable (S : Type) [TopologicalSpace S] [DiscreteTopology S] (s₀ : S)

/-- The spectrum with the pointed set `S` at every level. -/
def spectrum : OrthogonalSpectrum.{0} where
  X _ := S
  base _ := s₀
  act _ _ x := x
  σ _ m _ _ x v := if m = 0 then v.elim s₀ fun _ => x else s₀
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ m _ _ := by
    by_cases hm : m = 0
    · subst hm
      have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      exact continuous_of_discreteTopology
    · simpa only [if_neg hm] using continuous_const
  σ_base _ m _ _ v := by
    split_ifs
    · induction v using OnePoint.rec <;> rfl
    · rfl
  σ_infty _ _ _ _ _ := ite_self _
  σ_zero _ _ := if_pos rfl
  σ_assoc _ m p _ _ _ _ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;> simp [hm, hp]
  σ_equivariant _ m _ _ _ _ _ _ x v := by
    split_ifs
    · induction v using OnePoint.rec <;> rfl
    · rfl

variable {S s₀}

/-- A map of pointed sets is a morphism of spectra. -/
def hom (φ : S → S) (h : φ s₀ = s₀) : spectrum S s₀ ⟶ spectrum S s₀ where
  f _ := φ
  continuous_f _ := continuous_of_discreteTopology (α := S)
  f_base _ := h
  f_act _ _ _ := rfl
  f_σ _ m _ _ x v := by
    change φ (if m = 0 then v.elim s₀ fun _ => x else s₀) =
      if m = 0 then v.elim s₀ fun _ => φ x else s₀
    split_ifs
    · induction v using OnePoint.rec
      · exact h
      · rfl
    · exact h

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The spectrum of a pointed set with an action of a discrete group that fixes the base point. -/
def ofAction (ρ : G →* Function.End S) (h : ∀ g, ρ g s₀ = s₀) : OrthogonalGSpectrum.{0} G :=
  ⟨⟨spectrum S s₀,
    { toFun g := hom (ρ g) (h g)
      map_one' := by
        simp only [map_one]
        rfl
      map_mul' g g' := by
        simp only [map_mul]
        rfl }⟩, fun _ => continuous_of_discreteTopology (α := G × S)⟩

end ComplementaryLemmas.DiscreteSpectrum
