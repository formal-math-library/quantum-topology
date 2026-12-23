/-
Linear functors on Wehrli's category of embedded decorated cobordisms.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Presentation

/-!
# Functors on Wehrli's category of embedded decorated cobordisms

Values for the curves and for the decorated cobordisms that respect isotopy, stacking and the three
local relations extend to a functor that is linear over `𝔽₂`.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.Evaluation P D`: such values in a category `D`.
* `ComparisonTheorems.WehrliEmbedded.Evaluation.functor`: the functor.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Evaluation.functor_map_homMk`: it extends the values.
-/

open Set CategoryTheory FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- Values in the linear category `D` for the curves with boundary `P` and for the decorated
cobordisms between them which respect isotopy, stacking and the three local relations. -/
structure Evaluation (P : Set ℂ) (D : Type*) [Category D] [Preadditive D] where
  /-- The value of a curve. -/
  obj : EmbeddedCobEll P → D
  /-- The value of a decorated cobordism. -/
  map {O O' : EmbeddedCobEll P} : DecoratedCobordism P O.curve O'.curve → (obj O ⟶ obj O')
  map_eq_of_isotopic {O O' : EmbeddedCobEll P} {X Y : DecoratedCobordism P O.curve O'.curve} :
    X.Isotopic Y → map X = map Y
  map_id (O : EmbeddedCobEll P) : map (.id O.isSmoothing_curve) = 𝟙 (obj O)
  map_comp {O₁ O₂ O₃ : EmbeddedCobEll P} (X : DecoratedCobordism P O₁.curve O₂.curve)
    (Y : DecoratedCobordism P O₂.curve O₃.curve) : map (X.comp Y) = map X ≫ map Y
  map_eq_zero {O O' : EmbeddedCobEll P} {e : ℂ × ℝ → ℂ × ℝ}
    {X : DecoratedCobordism P O.curve O'.curve} : IsBall e → X.LooksLike e sphere ∅ → map X = 0
  map_eq_of_sphere {O O' : EmbeddedCobEll P} {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}
    {X Y : DecoratedCobordism P O.curve O'.curve} : IsBall e → X.LooksLike e sphere {p} →
      Y.LooksLike e ∅ ∅ → X.AgreeOff Y e → map X = map Y
  map_eq_add {O O' : EmbeddedCobEll P} {e : ℂ × ℝ → ℂ × ℝ} {p q : ℂ × ℝ}
    {X Y Z : DecoratedCobordism P O.curve O'.curve} : IsBall e → 0 < p.2 → q.2 < 0 →
      X.LooksLike e neck ∅ → Y.LooksLike e caps {p} → Z.LooksLike e caps {q} → X.AgreeOff Y e →
        X.AgreeOff Z e → map X = map Y + map Z

namespace Evaluation

variable {P : Set ℂ} {D : Type*} [Category D] [Preadditive D] [Linear (ZMod 2) D]
  (E : Evaluation P D)

/-- The values of morphisms. -/
noncomputable def linearMap (O O' : EmbeddedCobEll P) :
    (O ⟶ O') →ₗ[ZMod 2] (E.obj O ⟶ E.obj O') :=
  (EmbeddedCobEll.existsUnique_linearMap E.map (fun _ _ => E.map_eq_of_isotopic)
    (fun _ _ => E.map_eq_zero) (fun _ _ _ _ => E.map_eq_of_sphere)
    fun _ _ _ _ _ _ => E.map_eq_add).choose

/-- The value of a decorated cobordism. -/
theorem linearMap_homMk {O O' : EmbeddedCobEll P} (X : DecoratedCobordism P O.curve O'.curve) :
    E.linearMap O O' (EmbeddedCobEll.homMk X) = E.map X :=
  (EmbeddedCobEll.existsUnique_linearMap E.map (fun _ _ => E.map_eq_of_isotopic)
    (fun _ _ => E.map_eq_zero) (fun _ _ _ _ => E.map_eq_of_sphere)
    fun _ _ _ _ _ _ => E.map_eq_add).choose_spec.1 X

/-- The values of composites. -/
theorem linearMap_comp {O₁ O₂ O₃ : EmbeddedCobEll P} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃) :
    E.linearMap O₁ O₃ (f ≫ g) = E.linearMap O₁ O₂ f ≫ E.linearMap O₂ O₃ g := by
  induction EmbeddedCobEll.mem_span_homMk f using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨X, rfl⟩ := hf
    induction EmbeddedCobEll.mem_span_homMk g using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨Y, rfl⟩ := hg
      rw [EmbeddedCobEll.homMk_comp, linearMap_homMk, linearMap_homMk, linearMap_homMk, E.map_comp]
    | zero => simp
    | add g h _ _ hg hh => simp only [Preadditive.comp_add, map_add, hg, hh]
    | smul c g _ hg => simp only [Linear.comp_smul, map_smul, hg]
  | zero => simp
  | add f h _ _ hf hh => simp only [Preadditive.add_comp, map_add, hf, hh]
  | smul c f _ hf => simp only [Linear.smul_comp, map_smul, hf]

/-- The functor with the given values. -/
noncomputable def functor : EmbeddedCobEll P ⥤ D where
  obj := E.obj
  map {O O'} f := E.linearMap O O' f
  map_id O := by rw [← EmbeddedCobEll.homMk_id, linearMap_homMk, E.map_id]
  map_comp := E.linearMap_comp

/-- The functor has the given values on decorated cobordisms. -/
theorem functor_map_homMk {O O' : EmbeddedCobEll P} (X : DecoratedCobordism P O.curve O'.curve) :
    E.functor.map (EmbeddedCobEll.homMk X) = E.map X :=
  E.linearMap_homMk X

instance : E.functor.Additive where
  map_add {O O'} := (E.linearMap O O').map_add _ _

instance : E.functor.Linear (ZMod 2) where
  map_smul {O O'} _ _ := (E.linearMap O O').map_smul _ _

end Evaluation

end ComparisonTheorems.WehrliEmbedded
