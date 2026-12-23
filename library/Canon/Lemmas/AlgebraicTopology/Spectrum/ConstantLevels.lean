import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom
import Canon.Topology.Constructions.SmashProduct

/-!
# Orthogonal spectra with constant levels

The orthogonal spectrum whose levels are all one based space `(A, a₀)`, with trivial structure
maps, and its `G`-actions through actions on `A`: small models with explicit points. Also the
classes `x ∧ a` of `X ∧ A₊` that coincide.
-/

open CategoryTheory OnePoint

universe u

/-- For `x ≠ x₀`, the class `x ∧ a` in `X ∧ A₊` is the class of no other pair. -/
theorem SmashProduct.mk_inl_eq_iff {P : Type*} {A : Type u} {p₀ x y : P} {a : A}
    {c : A ⊕ PUnit.{u + 1}} (hx : x ≠ p₀) :
    SmashProduct.mk p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) x (Sum.inl a) =
      SmashProduct.mk p₀ (Sum.inr PUnit.unit) y c ↔ x = y ∧ Sum.inl a = c := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  let φ : SmashProduct p₀ (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1}) → Prop :=
    Quot.lift (fun q => x = q.1 ∧ Sum.inl a = q.2) fun q q' h => by
      have e (r : P × (A ⊕ PUnit.{u + 1})) (hr : r.1 = p₀ ∨ r.2 = Sum.inr PUnit.unit) :
          (x = r.1 ∧ Sum.inl a = r.2) = False :=
        propext ⟨fun h' => hr.elim (fun h₁ => hx (h'.1.trans h₁))
          fun h₂ => Sum.inl_ne_inr (h'.2.trans h₂), False.elim⟩
      rw [e q h.1, e q' h.2]
  exact cast (congrArg φ h) ⟨rfl, rfl⟩

namespace OrthogonalSpectrum

/-- `S⁰ = (ℝ⁰)⁺` is discrete. -/
theorem discreteTopology_sphereZero : DiscreteTopology (OnePoint (Fin 0 → ℝ)) :=
  haveI : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  inferInstance

/-- The orthogonal spectrum with every level the based space `(A, a₀)`, trivial actions of the
orthogonal groups and trivial structure maps: `σ(x, v) = a₀` for `v` in a sphere of positive
dimension, and `σ(x, 0) = x` for the point `0` of `S⁰`. -/
def constantLevels (A : Type u) [TopologicalSpace A] (a₀ : A) : OrthogonalSpectrum.{u} where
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

end OrthogonalSpectrum

namespace OrthogonalGSpectrum

/-- The orthogonal `G`-spectrum with every level the based `G`-space `(A, a₀)` and trivial
structure maps. -/
def constantLevels (G : Type) [Group G] [TopologicalSpace G] (A : Type u) [TopologicalSpace A]
    [MulAction G A] [ContinuousSMul G A] (a₀ : A) (h₀ : ∀ g : G, g • a₀ = a₀) :
    OrthogonalGSpectrum.{u} G :=
  ⟨{ V := OrthogonalSpectrum.constantLevels A a₀
     ρ :=
      { toFun := fun g => ⟨fun _ (x : A) => g • x, fun _ => continuous_const_smul (T := A) g,
          fun _ => h₀ g, fun _ _ _ => rfl, fun n m k h (x : A) v => by
            change g • (if m = 0 then v.elim a₀ fun _ => x else a₀) =
              if m = 0 then v.elim a₀ fun _ => g • x else a₀
            by_cases hm : m = 0
            · simp only [hm, if_true]
              induction v using OnePoint.rec with
              | infty => exact h₀ g
              | coe a => rfl
            · simp only [hm, if_false]
              exact h₀ g⟩
        map_one' := OrthogonalSpectrum.hom_ext (funext fun _ => funext fun x : A => one_smul G x)
        map_mul' := fun g g' =>
          OrthogonalSpectrum.hom_ext (funext fun _ => funext fun x : A => mul_smul g g' x) } },
    fun _ => continuous_smul (M := G) (X := A)⟩

end OrthogonalGSpectrum
