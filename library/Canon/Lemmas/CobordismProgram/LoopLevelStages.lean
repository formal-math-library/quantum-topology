import Canon.Lemmas.CobordismProgram.LoopLevelMap
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Loop objects: Kan complexes and colimits of sequences

The loop object of a based Kan complex is a Kan complex, and the loop object commutes with
colimits of sequences, the cylinder on a simplex being finite.

## Main results

* `CobordismProgram.LoopLevel.kanComplex`: the loop object of a Kan complex is one.
* `CobordismProgram.LoopLevel.exists_stage`, `CobordismProgram.LoopLevel.exists_stage_eq`: the
  loops of a colimit of a sequence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra Limits HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.LoopLevel

open SSet (loopLift loopEval loopLevel_hom_ext whiskerLeft_boundary_loopEval
  whiskerRight_loopLift_loopEval)

variable {L L' L'' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'}
  {ℓ'' : 𝟙_ SSet.{u} ⟶ L''}

/-- The loop object of a Kan complex is a Kan complex. -/
theorem kanComplex (ℓ : 𝟙_ SSet.{u} ⟶ L) [SSet.KanComplex L] :
    SSet.KanComplex (SSet.SymmetricSpectrum.loopLevel L ℓ) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hh
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨i⟩⟩ := hh
  refine ⟨fun {σ _} _ => ?_⟩
  let ι : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have := HigherCat.fibration_pre_app ι L
  have sq : CommSq (curry ((β_ _ _).hom ≫ (σ ▷ Δ[1]) ≫ loopEval)) Λ[n + 1, i].ι
      ((MonoidalClosed.pre ι).app L) (curry (toUnit ((∂Δ[1] : SSet.{u}) ⊗ Δ[n + 1]) ≫ ℓ)) := by
    refine ⟨uncurry_injective ?_⟩
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, uncurry_curry,
      whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc, boundary_eval, ← Category.assoc,
      ← Category.assoc, comp_toUnit, comp_toUnit]
  have hl := congrArg uncurry sq.fac_left
  have hr := congrArg uncurry sq.fac_right
  rw [uncurry_natural_left, uncurry_curry] at hl
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry] at hr
  have hG : (Δ[n + 1] ◁ (∂Δ[1]).ι) ≫ (β_ _ _).hom ≫ uncurry sq.lift = toUnit _ ≫ ℓ := by
    rw [BraidedCategory.braiding_naturality_right_assoc, hr, ← Category.assoc, comp_toUnit]
  refine ⟨⟨{
    l := loopLift ((β_ _ _).hom ≫ uncurry sq.lift) hG
    fac_left := loopLevel_hom_ext ?_
    fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩
  rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval,
    BraidedCategory.braiding_naturality_left_assoc, hl, SymmetricCategory.symmetry_assoc]

section Colimit

variable {F : ℕ ⥤ SSet.{u}}

/-- Loops in a colimit of a sequence, over a finite simplicial set, are loops in a stage. -/
theorem exists_stage {c : Cocone F} (hc : IsColimit c) (b : ∀ n, 𝟙_ SSet.{u} ⟶ F.obj n)
    (hb : ∀ {m n} (h : m ⟶ n), b m ≫ F.map h = b n) (β : 𝟙_ SSet.{u} ⟶ c.pt)
    (hβ : ∀ n, b n ≫ c.ι.app n = β) {K : SSet.{u}} [K.Finite]
    (x : K ⟶ SSet.SymmetricSpectrum.loopLevel c.pt β) :
    ∃ (n : ℕ) (y : K ⟶ SSet.SymmetricSpectrum.loopLevel (F.obj n) (b n)),
      y ≫ map (c.ι.app n) (hβ n) = x := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := by
    rw [isCardinalFiltered_aleph0_iff]; infer_instance
  obtain ⟨n₀, G₀, hG₀⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc ((x ▷ Δ[1]) ≫ loopEval)
  have h : ((K ◁ (∂Δ[1]).ι) ≫ G₀) ≫ c.ι.app n₀ =
      (toUnit _ ≫ b n₀) ≫ c.ι.app n₀ := by
    rw [Category.assoc, Category.assoc, hG₀, hβ, boundary_eval]
  obtain ⟨m, p, q, hpq⟩ := IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{u} hc _ _ h
  obtain rfl := Subsingleton.elim p q
  refine ⟨m, loopLift (G₀ ≫ F.map p) ?_, loopLevel_hom_ext ?_⟩
  · rw [← Category.assoc, hpq, Category.assoc, hb]
  · rw [comp_map_loopEval, whiskerRight_loopLift_loopEval, Category.assoc, c.w, hG₀]

/-- Loops in a stage which agree in the colimit agree at a later stage. -/
theorem exists_stage_eq {c : Cocone F} (hc : IsColimit c) (b : ∀ n, 𝟙_ SSet.{u} ⟶ F.obj n)
    (hb : ∀ {m n} (h : m ⟶ n), b m ≫ F.map h = b n) (β : 𝟙_ SSet.{u} ⟶ c.pt)
    (hβ : ∀ n, b n ≫ c.ι.app n = β) {K : SSet.{u}} [K.Finite] {n : ℕ}
    (y y' : K ⟶ SSet.SymmetricSpectrum.loopLevel (F.obj n) (b n))
    (h : y ≫ map (c.ι.app n) (hβ n) = y' ≫ map (c.ι.app n) (hβ n)) :
    ∃ (m : ℕ) (p : n ⟶ m), y ≫ map (F.map p) (hb p) = y' ≫ map (F.map p) (hb p) := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := by
    rw [isCardinalFiltered_aleph0_iff]; infer_instance
  have h' := congrArg (fun φ => (φ ▷ Δ[1]) ≫ loopEval) h
  simp only [comp_map_loopEval] at h'
  obtain ⟨m, p, q, hpq⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{u} hc _ _ h'
  obtain rfl := Subsingleton.elim p q
  exact ⟨m, p, loopLevel_hom_ext (by rw [comp_map_loopEval, comp_map_loopEval, hpq])⟩

end Colimit

end CobordismProgram.LoopLevel
