/-
The algebra of observables as an algebra of convenient vector spaces.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.Lemmas.FieldTheory.AlgebraOfElementsDerivation
import Canon.Lemmas.FieldTheory.BV.Convenient.Mul
import Canon.Lemmas.FieldTheory.BV.Translation.Forms

/-!
# The algebra of observables as an algebra of convenient vector spaces

The values of the prefactorization algebra of observables are convenient vector spaces, with the
pairings with sections as linear forms, and the differentials and products are bounded.

## Main results

* `BVTheory.LInfinityTheory.IsObservablesAlgebra.isConvenientOn`
* `BVTheory.LInfinityTheory.IsObservablesAlgebra.isScalarlyBoundedMap_d`
* `BVTheory.LInfinityTheory.IsObservablesAlgebra.isScalarlyBounded_mul`
-/

open scoped Manifold ContDiff
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory.LInfinityTheory.IsObservablesAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  {T : LInfinityTheory n M} {F : PrefactorizationAlgebra.{u} ℝ M}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e)
include hF

/-- The values are convenient vector spaces. -/
theorem isConvenientOn (U : Opens M) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun φ : {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)} => φ.1)
      univ := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
  exact (isConvenientOn_observableValue U.isOpen p).of_identification (e := e U p)
    (map_add (e U p)) (map_smul (e U p)) (IsAlgebraOfElements.injective hF U p)
    (IsAlgebraOfElements.range_eq hF U p) rfl

/-- The differentials are bounded. -/
theorem isScalarlyBoundedMap_d (U : Opens M) (p q : ℤ) : IsScalarlyBoundedMap
    (fun φ : {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)} => φ.1)
    (fun φ : {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U q a)} => φ.1) univ
      ((F.obj U).d p q) := by
  by_cases hpq : p + 1 = q
  · subst hpq
    exact (T.isScalarlyBoundedMap_ceDifferential U.isOpen).of_identification
      (IsAlgebraOfElements.apply_mem hF U p) (IsAlgebraOfElements.map_d hF U p) rfl rfl
  · rw [(F.obj U).shape p q hpq]
    rintro B - - ⟨φ, hφ⟩
    exact ⟨|φ 0|, by rintro _ ⟨a, -, rfl⟩; exact le_rfl⟩

/-- The products are bounded. -/
theorem isScalarlyBounded_mul {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q))
    (hA : IsScalarlyBounded
      (fun φ : {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)} => φ.1) A)
    (hB : IsScalarlyBounded
      (fun φ : {φ | ∃ s, φ = fun a => observableValue (V : Set M) s (e V q a)} => φ.1) B) :
    IsScalarlyBounded
      (fun φ : {φ | ∃ s, φ = fun a => observableValue (W : Set M) s (e W r a)} => φ.1)
      (image2 (fun a b => F.mul hU hV hd hr a b) A B) := by
  have hb : ∀ (U : Opens M) (hU : U ≤ W) p (A : Set ((F.obj U).X p)),
      IsScalarlyBounded (fun φ : {φ : (F.obj U).X p → ℝ | ∃ s, φ = fun a =>
        observableValue (U : Set M) s (e U p a)} => φ.1) A →
      (∀ O ∈ e U p '' A, IsClassicalObservable (W : Set M) p O) ∧
        IsScalarlyBounded (observableValue (W : Set M)) (e U p '' A) := fun U hU p A hA => by
    have hm : ∀ O ∈ e U p '' A, IsClassicalObservable (U : Set M) p O := by
      rintro _ ⟨a, -, rfl⟩
      exact IsAlgebraOfElements.apply_mem hF U p a
    have h := isScalarlyBoundedMap_id U.isOpen W.isOpen hU (d := p) (e U p '' A) hm
      ((isScalarlyBounded_forms_iff rfl).1 hA)
    rw [image_id] at h
    exact ⟨fun O hO => isClassicalObservable_of_coeff fun k =>
      observableTerms_mono hU ((hm O hO).coeff k), h⟩
  refine (isScalarlyBounded_forms_iff rfl).2 ?_
  have h := isScalarlyBounded_image2_observableMul W.isOpen (hb U hU p A hA).1 (hb V hV q B hB).1
    (hb U hU p A hA).2 (hb V hV q B hB).2
  rw [image2_image_left, image2_image_right] at h
  rwa [image_image2, image2_congr fun a _ b _ => IsAlgebraOfElements.map_mul hF hU hV hd hr a b]

end BVTheory.LInfinityTheory.IsObservablesAlgebra
