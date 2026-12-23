import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic

/-!
# Spectra with constant levels, for any family of monoids of matrices

The spectrum whose levels are all one based space `(A, a₀)`, with trivial symmetries and trivial
structure maps, and the morphisms of such spectra that based maps induce: small models with
explicit points. Also: morphisms of spectra are determined by their maps of levels, and the
trivial monoids of matrices are locally compact.
-/

open CategoryTheory OnePoint

universe u

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- Morphisms of spectra with the same maps of levels are equal. -/
theorem hom_ext {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  cases h
  rfl

/-- `S⁰ = (ℝ⁰)⁺` is discrete. -/
theorem discreteTopology_sphereZero : DiscreteTopology (OnePoint (Fin 0 → ℝ)) :=
  haveI : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  inferInstance

/-- The trivial monoid of matrices of size `n` is a point, hence locally compact. -/
theorem locallyCompactSpace_bot (n : ℕ) :
    LocallyCompactSpace (⊥ : Submonoid (Matrix (Fin n) (Fin n) ℝ)) :=
  haveI : Subsingleton (⊥ : Submonoid (Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨fun a b => Subtype.ext ((Submonoid.mem_bot.1 a.2).trans (Submonoid.mem_bot.1 b.2).symm)⟩
  haveI : DiscreteTopology (⊥ : Submonoid (Matrix (Fin n) (Fin n) ℝ)) :=
    Subsingleton.discreteTopology
  inferInstance

variable (G)

/-- The spectrum with every level the based space `(A, a₀)`, trivial actions of the monoids of
matrices and trivial structure maps: `σ(x, v) = a₀` for `v` in a sphere of positive dimension,
and `σ(x, 0) = x` for the point `0` of `S⁰`. -/
def constantLevels (A : Type u) [TopologicalSpace A] (a₀ : A) : MatrixGroupSpectrum.{u} ℝ G where
  X _ := A
  base _ := a₀
  act _ _ := id
  σ _ m _ _ x v := if m = 0 then v.elim a₀ fun _ => x else a₀
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      have := discreteTopology_sphereZero
      simp only [if_true]
      refine continuous_prod_of_discrete_right.mpr fun v => ?_
      induction v using OnePoint.rec with
      | infty => exact continuous_const
      | coe a => exact continuous_id
    · simp only [hm, if_false]
      exact continuous_const
  σ_base n m k h v := by
    by_cases hm : m = 0
    · simp only [hm, if_true]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, if_false]
  σ_infty n m k h x := ite_self _
  σ_zero n x := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;> simp [hm, hp]
  σ_equivariant n m k h B B' C hC x v := by
    induction v using OnePoint.rec <;> rfl

/-- The morphism of spectra with constant levels that a based map `g : (A, a₀) → (B, b₀)`
induces: every level is `g`. -/
def constantLevelsMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}
    (g : C(A, B)) (hg : g a₀ = b₀) : constantLevels G A a₀ ⟶ constantLevels G B b₀ :=
  ⟨fun _ => g, fun _ => g.continuous, fun _ => hg, fun _ _ _ => rfl, fun n m k h (x : A) v => by
    change g (if m = 0 then v.elim a₀ fun _ => x else a₀) =
      if m = 0 then v.elim b₀ fun _ => g x else b₀
    by_cases hm : m = 0
    · simp only [hm, if_true]
      induction v using OnePoint.rec with
      | infty => exact hg
      | coe a => rfl
    · simp only [hm, if_false]
      exact hg⟩

end MatrixGroupSpectrum
