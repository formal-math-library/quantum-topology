import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.TensorCat.Simples

/-!
# Topological charge: duals, states and charge projections

In an anyon model, described by a C*-fusion category, a simple object is a charge, a morphism
from a simple object `t` to an object `X` is a state of the anyons making up `X` with total
charge `t`, and a projective measurement of the charge of `X` is given by the orthogonal
projections onto its isotypic components.

## Main definitions

* `Anyon.UnitaryDual a`: a dual of a simple object with balanced coevaluations.
* `Anyon.UnitaryDual.dim`: the quantum dimension that such a dual gives.
* `Anyon.stateInner`, `Anyon.stateNormSq`, `Anyon.IsUnitState`: the inner product on
  `Hom(t, X)`, its quadratic form and the unit states.
* `Anyon.chargeProj c X`: the orthogonal projection of `X` onto its `c`-isotypic component.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- A dual of a simple object `a` of a C*-fusion category for the unitary spherical structure: an
object `a*` with coevaluations `coev : 𝟙 ⟶ a ⊗ a*` and `coev' : 𝟙 ⟶ a* ⊗ a` whose adjoints are
the evaluations, `coev'† : a* ⊗ a ⟶ 𝟙` and `coev† : a ⊗ a* ⟶ 𝟙`, such that the zigzag identities
hold and the two loops `coev† ∘ coev` and `coev'† ∘ coev'` agree. The two zigzag identities that
are not fields are the adjoints of the two that are.  It is the dual of the unitary spherical
structure, with the adjoints of its maps, up to a unitary isomorphism
(`Checks.SphericalDual.exists_iso`), and this isomorphism is unique
(`Checks.UnitaryDual.exists_iso`).

Convention: `C` is a C*-fusion category and `a` is simple, so that the two zigzags and the equality of the two loops fix the unitary spherical structure on `a`.

See more: bfn-measurement-only-topological p.4
See more: standard textbooks -/
structure UnitaryDual [IsFusion ℂ C] [IsCStarFusion C] (a : C) [Simple a] where
  /-- The dual object `a*`. -/
  dual : C
  /-- The coevaluation `𝟙 ⟶ a ⊗ a*`. -/
  coev : 𝟙_ C ⟶ a ⊗ dual
  /-- The coevaluation `𝟙 ⟶ a* ⊗ a`. -/
  coev' : 𝟙_ C ⟶ dual ⊗ a
  /-- The zigzag identity on `a`. -/
  zigzag : coev ▷ a ≫ (α_ a dual a).hom ≫ a ◁ dagger coev' = (λ_ a).hom ≫ (ρ_ a).inv
  /-- The zigzag identity on `a*`. -/
  zigzag_dual : dual ◁ coev ≫ (α_ dual a dual).inv ≫ dagger coev' ▷ dual =
    (ρ_ dual).hom ≫ (λ_ dual).inv
  /-- The two loops agree. -/
  balanced : coev ≫ dagger coev = coev' ≫ dagger coev'

/-- The quantum dimension `d_a` given by a unitary dual of a simple object `a`: the real number
`d` with `coev† ∘ coev = d`. It is the Frobenius–Perron dimension of `a`
(`Anyon.UnitaryDual.dim_eq_fpDim`), so it does not depend on the dual. The F-symbol of the page
between a channel `e` of multiplicity one and the vacuum has squared modulus `d_e / d_a²`
(`FurtherTheorems.ForcedMeasurement.norm_fSymbol_sq`).

Convention: the loop is a positive real multiple of the identity of the simple unit, as `C` is a C*-fusion category, and this is that scalar, taken by its real part so as to be a real number.

See more: bfn-measurement-only-topological p.4
See more: standard textbooks -/
noncomputable def UnitaryDual.dim [IsFusion ℂ C] [IsCStarFusion C] {a : C} [Simple a]
    (p : UnitaryDual a) : ℝ :=
  (endScalar ℂ (p.coev ≫ dagger p.coev)).re

/-- The inner product of two states `u`, `v` of `X` with total charge `t`, a simple object: the
scalar `⟨u, v⟩` with `u† ∘ v = ⟨u, v⟩ · id_t`. This equation determines it
(`Anyon.eq_stateInner_iff`). It is conjugate-linear in `u` and linear in `v`.

Convention: it is used for simple `t` alone; for another object `t`, outside the source's domain, the value is the default `0` unless `u† ∘ v` is a multiple of `id_t`.

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
noncomputable def stateInner {t X : C} (u v : t ⟶ X) : ℂ :=
  daggerInner v u

/-- The squared norm `‖v‖² = ⟨v, v⟩` of a state `v`. For simple `t` it is the scalar `v† ∘ v`
(`Anyon.comp_dagger_self_eq_stateNormSq`). For simple `t` it is also the square of the norm of the
Hilbert space of these states (`Published.Links.StateInner.norm_sq_eq_stateNormSq`).

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
noncomputable def stateNormSq {t X : C} (v : t ⟶ X) : ℝ :=
  (stateInner v v).re

/-- A unit state: `⟨v, v⟩ = 1`. For simple `t` this says that `v† ∘ v` is the identity
(`FurtherTheorems.ForcedMeasurement.isUnitState_iff`).

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
def IsUnitState {t X : C} (v : t ⟶ X) : Prop :=
  stateNormSq v = 1

variable [IsFusion ℂ C] [IsCStarFusion C]

/-- The sum of `v ∘ v†` over an orthonormal basis `v` of `Hom(c, X)` fixes the states of charge
`c` and kills those of every other charge. -/
theorem orthonormalSum_spec (c : SimpleClass C) (X : C) :
    (∀ f : c.out ⟶ X, f ≫ (∑ i, dagger ((exists_orthonormal_hom c.out X).choose i) ≫
        (exists_orthonormal_hom c.out X).choose i) = f) ∧
      ∀ d : SimpleClass C, d ≠ c → ∀ f : d.out ⟶ X,
        f ≫ (∑ i, dagger ((exists_orthonormal_hom c.out X).choose i) ≫
          (exists_orthonormal_hom c.out X).choose i) = 0 := by
  refine ⟨fun f => ?_, fun d h f => ?_⟩
  · rw [Preadditive.comp_sum]
    refine Eq.trans ?_ ((exists_orthonormal_hom c.out X).choose_spec.2.1 f)
    exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne h (f ≫ dagger _), Limits.zero_comp]

/-- An endomorphism of `X` fixes the states of charge `c` and kills those of every other
charge. -/
theorem exists_chargeProj (c : SimpleClass C) (X : C) :
    ∃ q : X ⟶ X, (∀ f : c.out ⟶ X, f ≫ q = f) ∧
      ∀ d : SimpleClass C, d ≠ c → ∀ f : d.out ⟶ X, f ≫ q = 0 :=
  ⟨_, orthonormalSum_spec c X⟩

/-- The charge projection `P_c`: the orthogonal projection of `X` onto its `c`-isotypic
component, the sum of all subobjects isomorphic to `c`. It is the endomorphism that fixes every
state of charge `c` and kills every state of each other charge; it is the sum of `v ∘ v†` over an
orthonormal basis `v` of `Hom(c, X)` (`Anyon.chargeProj_eq_sum`). For two anyons `a` and `b` that
fuse to `c` in one way it is `√(d_c / (d_a d_b))` times the trivalent vertex after its adjoint
(`Checks.PairProjection.chargeProj_eq_sqrt_smul`).

Convention: `C` is a C*-fusion category, where exactly one such endomorphism exists (`Anyon.exists_chargeProj`, `Anyon.chargeProj_unique`); it is taken as this one, so no choice remains.

See more: bfn-measurement-only-topological p.2
See more: standard textbooks -/
noncomputable def chargeProj (c : SimpleClass C) (X : C) : X ⟶ X :=
  (exists_chargeProj c X).choose

/-- A state of charge `c` is fixed by the projection onto charge `c`. -/
theorem comp_chargeProj (c : SimpleClass C) {X : C} (f : c.out ⟶ X) :
    f ≫ chargeProj c X = f := by
  exact (exists_chargeProj c X).choose_spec.1 f

/-- A state of another charge is killed by the projection onto charge `c`. -/
theorem comp_chargeProj_of_ne {c d : SimpleClass C} (h : d ≠ c) {X : C} (f : d.out ⟶ X) :
    f ≫ chargeProj c X = 0 := by
  exact (exists_chargeProj c X).choose_spec.2 d h f

/-- The charge projection is the only endomorphism that fixes the states of charge `c` and kills
those of every other charge. -/
theorem chargeProj_unique (c : SimpleClass C) {X : C} (q : X ⟶ X)
    (h₁ : ∀ f : c.out ⟶ X, f ≫ q = f)
    (h₂ : ∀ d : SimpleClass C, d ≠ c → ∀ f : d.out ⟶ X, f ≫ q = 0) : q = chargeProj c X := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun a => ?_
  by_cases h : d.cls a = c
  · obtain rfl := h
    rw [h₁, comp_chargeProj]
  · rw [h₂ _ h, comp_chargeProj_of_ne h]

/-- The charge projection is the sum of `v ∘ v†` over an orthonormal basis `v` of `Hom(c, X)`. -/
theorem chargeProj_eq_sum (c : SimpleClass C) (X : C) :
    chargeProj c X = ∑ i, dagger ((exists_orthonormal_hom c.out X).choose i) ≫
      (exists_orthonormal_hom c.out X).choose i :=
  (chargeProj_unique c _ (orthonormalSum_spec c X).1 (orthonormalSum_spec c X).2).symm

/-- The charge projection is self-adjoint. -/
theorem dagger_chargeProj (c : SimpleClass C) (X : C) :
    dagger (chargeProj c X) = chargeProj c X := by
  rw [chargeProj_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dagger_comp, dagger_dagger]

/-- The charge projection is idempotent. -/
theorem chargeProj_comp_self (c : SimpleClass C) (X : C) :
    chargeProj c X ≫ chargeProj c X = chargeProj c X :=
  chargeProj_unique c _ (fun f => by rw [← Category.assoc, comp_chargeProj, comp_chargeProj])
    fun d h f => by simp [← Category.assoc, comp_chargeProj_of_ne h]

end Anyon
