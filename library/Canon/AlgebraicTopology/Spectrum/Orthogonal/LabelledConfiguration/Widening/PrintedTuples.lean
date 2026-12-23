import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration

noncomputable section

namespace OrthogonalConfiguration

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {A : Type*} {a₀ : A}

/-- Every subspace of a configuration is finite-dimensional, for any index type: it lies in the
span of all of them, which is finite-dimensional.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem finiteDimensional_space (E : OrthogonalConfiguration U A a₀) (a : A) :
    FiniteDimensional ℂ (E.space a) :=
  haveI := E.finiteDimensional_iSup
  Submodule.finiteDimensional_of_le (le_iSup E.space a)

open scoped Classical in
/-- For a finite based set `(A, a₀)`, restriction to the non-basepoint elements is a bijection
from configurations onto the printed tuples: families `(E_a)_{a ≠ a₀}` of finite-dimensional,
pairwise orthogonal subspaces of `U`. The inverse puts the zero subspace at `a₀`.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def restrictEquiv [Finite A] : OrthogonalConfiguration U A a₀ ≃
    {s : {a // a ≠ a₀} → Submodule ℂ U //
      (∀ a, FiniteDimensional ℂ (s a)) ∧ Pairwise fun a b => s a ⟂ s b} where
  toFun E := ⟨fun a => E.space a, fun a => E.finiteDimensional_space a,
    fun _ _ h => E.pairwise_isOrtho fun h' => h (Subtype.ext h')⟩
  invFun s :=
    { space := fun a => if h : a = a₀ then ⊥ else s.1 ⟨a, h⟩
      space_basepoint := dif_pos rfl
      pairwise_isOrtho := fun a b hab => by
        dsimp only
        split_ifs with ha hb hb
        · exact Submodule.isOrtho_bot_left
        · exact Submodule.isOrtho_bot_left
        · exact Submodule.isOrtho_bot_right
        · exact s.2.2 fun h => hab (congrArg Subtype.val h)
      finiteDimensional_iSup := by
        have := s.2.1
        refine Submodule.finiteDimensional_of_le (S₂ := ⨆ b, s.1 b) (iSup_le fun a => ?_)
        split_ifs with h
        · exact bot_le
        · exact le_iSup s.1 ⟨a, h⟩ }
  left_inv E := by
    ext1
    funext a
    dsimp only
    split_ifs with h
    · rw [h, E.space_basepoint]
    · rfl
  right_inv s := by
    apply Subtype.ext
    funext a
    exact dif_neg a.2

/-- The tuple of a configuration has, at each non-basepoint `a`, the subspace labelled `a`.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem restrictEquiv_apply [Finite A] (E : OrthogonalConfiguration U A a₀) (a : {a // a ≠ a₀}) :
    (restrictEquiv E).1 a = E.space a :=
  rfl

end OrthogonalConfiguration

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
