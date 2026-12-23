import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace GammaSpaceOffRegime

/-- Some pointed lax monoidal `R` has a point that is not absorbing and carries a `D`-spectrum whose
level is not a subsingleton. Witness, off the smash-product regime: over the one-object monoidal
category, `R = ℕ` with product
`max`, unit `0` and point `1` (so `μ(1, 2) = 2 ≠ 1`: the point is not absorbing) carries a
`D`-spectrum with two points at its level: `Bool`, based at `true`, with action
`σ(x, s) = x ∨ (1 ≤ s)`. -/
theorem exists_spectrum_point_not_absorbing :
    ∃ (R : Discrete PUnit.{1} ⥤ Type) (_ : R.LaxMonoidal)
      (r : (Functor.const (Discrete PUnit.{1})).obj (𝟙_ Type) ⟶ R) (s : R.obj ⟨PUnit.unit⟩),
      Functor.LaxMonoidal.μ R ⟨PUnit.unit⟩ ⟨PUnit.unit⟩
          (show R.obj ⟨PUnit.unit⟩ ⊗ R.obj ⟨PUnit.unit⟩ from
            (r.app ⟨PUnit.unit⟩ PUnit.unit, s)) ≠
        r.app (⟨PUnit.unit⟩ ⊗ ⟨PUnit.unit⟩) PUnit.unit ∧
      ∃ M : PointedDiagramSpectrum R r, ¬ Subsingleton (M.X.obj ⟨PUnit.unit⟩) := by
  have key : ∀ (a : Bool) (b c : ℕ),
      ((a || decide (1 ≤ b)) || decide (1 ≤ c)) = (a || decide (1 ≤ max b c)) := by
    intro a b c
    cases a <;> simp
  let R : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj ℕ
  let inst : R.LaxMonoidal :=
    { ε := ↾fun _ => (0 : ℕ)
      μ _ _ := ↾fun p => (max p.1 p.2 : ℕ)
      μ_natural_left _ _ := rfl
      μ_natural_right := fun _ {_ _} _ => rfl
      associativity _ _ _ := by
        ext ⟨⟨a, b⟩, c⟩
        exact max_assoc (α := ℕ) a b c
      left_unitality _ := by
        ext ⟨_, b⟩
        exact (Nat.zero_max (b : ℕ)).symm
      right_unitality _ := by
        ext ⟨a, _⟩
        exact (Nat.max_zero (a : ℕ)).symm }
  refine ⟨R, inst, { app _ := ↾fun _ => (1 : ℕ), naturality _ _ _ := rfl }, (2 : ℕ),
    fun h => (by decide : (2 : ℕ) ≠ 1) h, ?_⟩
  refine ⟨{ X := (Functor.const _).obj Bool
            σ _ _ := ↾fun p => p.1 || decide (@LE.le ℕ _ 1 p.2)
            σ_naturality_left _ _ := rfl
            σ_naturality_right := fun _ {_ _} _ => rfl
            unit _ := by
              ext ⟨a, _⟩
              cases a <;> rfl
            assoc _ _ _ := by
              ext ⟨⟨a, b⟩, c⟩
              exact key a b c
            pt := { app _ := ↾fun _ => true }
            σ_pt_left _ _ := rfl
            σ_pt_right _ _ := by
              ext ⟨a, _⟩
              cases a <;> rfl }, ?_⟩
  exact fun h => Bool.noConfusion (@Subsingleton.elim Bool h true false)

end GammaSpaceOffRegime
