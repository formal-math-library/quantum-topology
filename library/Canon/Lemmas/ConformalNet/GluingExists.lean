/-
Existence and uniqueness of the space of a horizontal fusion.
-/
import Canon.Lemmas.ConformalNet.Dual.GluingUnique
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# The space of a horizontal fusion

Over a conformal net any two sectors can be glued, and only in one way: the algebra of the gluing
interval has a standard form, Connes fusions exist over it, and any two of them are identified by a
unitary that matches the operators on both sides.

## Main results

* `ConformalNet.Sector.exists_gluing_unique`
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}

/-- **The space of a horizontal fusion exists and is unique**: two sectors over a conformal net have
a gluing, and it goes to every other one under a unitary that matches the operators `a ⊠ 1` and
`1 ⊠ b`. -/
theorem exists_gluing_unique (hB : B.IsConformal) (H : Sector D₁ E₁) (K : Sector D₂ E₂) :
    ∃ G : Gluing H K, ∀ G' : Gluing H K, ∃ e : G.space ≃ₗᵢ[ℂ] G'.space,
      (∀ a T, G.ActsOnFirst a T → G'.ActsOnFirst a (e.conjStarAlgEquiv T)) ∧
        ∀ b T, G.ActsOnSecond b T → G'.ActsOnSecond b (e.conjStarAlgEquiv T) := by
  have := hB.separable gluingInterval
  let S : StandardForm (B.alg gluingInterval).alg := (nonempty_standardForm _).some
  refine ⟨⟨S, (S.nonempty_relativeTensorProduct _ _).some⟩, fun G' => ?_⟩
  refine (Gluing.exists_transport_both _ G' (.refl ℂ _) (fun _ _ => rfl) (.refl ℂ _)
    fun _ _ => rfl).imp fun e he => ⟨fun a T => he.1 a a T fun _ => rfl,
      fun b T => he.2 b b T fun _ => rfl⟩

end ConformalNet.Sector
