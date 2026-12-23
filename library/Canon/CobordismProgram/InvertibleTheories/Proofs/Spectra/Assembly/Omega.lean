import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Delooping
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance
import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Maps of Ω-spectra with Kan levels

The property that the adjoint structure maps are weak equivalences passes along level
equivalences, strict or coherent, of spectra with Kan levels.  A map of such spectra which is a
weak equivalence at the level `0`, all other levels being connected, is a level equivalence.

## Main results

* `CobordismProgram.isWeakEquivalence_adjointStructureMap_of_coherent`: transfer of the property.
* `CobordismProgram.isWeakEquivalence_app_of_connected`: equivalence from the level `0`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

noncomputable section

namespace CobordismProgram

variable {X Y : SSet.Spectrum.{0}}

/-- The property that the adjoint structure maps are weak equivalences passes along a coherent
map which is a weak equivalence at every level. -/
theorem isWeakEquivalence_adjointStructureMap_of_coherent (hX : ∀ n, SSet.KanComplex (X.X n))
    (hY : ∀ n, SSet.KanComplex (Y.X n))
    (c : CoherentSpectrumMap X Y (Δ[0] : SSet.{0}))
    (hc : ∀ n, IsWeakEquivalence
      (lift (𝟙 (X.X n)) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ c.app n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence (Y.adjointStructureMap n) := by
  let j (m : ℕ) : X.X m ⟶ X.X m ⊗ (Δ[0] : SSet.{0}) :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hbase : X.base (n + 1) ≫ j (n + 1) ≫ c.app (n + 1) = Y.base (n + 1) := by
    have h : X.base (n + 1) ≫ j (n + 1) =
        lift (𝟙 (𝟙_ SSet.{0})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          (X.base (n + 1) ▷ (Δ[0] : SSet.{0})) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j]) ?_
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% h, c.app_base, ← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]
  let G : (X.X n ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y.X (n + 1) :=
    LoopLevel.swapTimes _ ≫ (j n ▷ Δ[1] ▷ Δ[1]) ≫ c.homotopy n
  have hG : ((X.X n ⊗ Δ[1]) ◁ (∂Δ[1]).ι) ≫ G = toUnit _ ≫ Y.base (n + 1) := by
    ext k ⟨⟨x, h⟩, e⟩
    exact congrArg (fun φ => φ.app k ((((j n).app k x), e), h)) (c.homotopy_boundary n)
  have := hX (n + 1)
  have := hY (n + 1)
  have h₁ : IsWeakEquivalence
      (X.adjointStructureMap n ≫ LoopLevel.map (j (n + 1) ≫ c.app (n + 1)) hbase) :=
    (hΩ n).comp (LoopLevel.isWeakEquivalence_map _ _ (hc (n + 1)))
  have e₀ : SSet.ι₀ ≫ loopLift G hG =
      X.adjointStructureMap n ≫ LoopLevel.map (j (n + 1) ≫ c.app (n + 1)) hbase := by
    refine loopLevel_hom_ext ?_
    rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval,
      LoopLevel.comp_map_loopEval, SimplicialStabilisation.adjointStructureMap_eval]
    ext k ⟨x, e⟩
    exact (congrArg (fun φ => φ.app k (((j n).app k x), e)) (c.homotopy_zero n))
  have e₁ : SSet.ι₁ ≫ loopLift G hG = (j n ≫ c.app n) ≫ Y.adjointStructureMap n := by
    refine loopLevel_hom_ext ?_
    rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval, comp_whiskerRight,
      Category.assoc, SimplicialStabilisation.adjointStructureMap_eval]
    ext k ⟨x, e⟩
    exact (congrArg (fun φ => φ.app k (((j n).app k x), e)) (c.homotopy_one n))
  refine (hc n).of_comp_left (h₁.of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy ?_))
  exact {
    h := loopLift G hG
    h₀ := e₀
    h₁ := e₁
    rel := by
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx }

/-- The property that the adjoint structure maps are weak equivalences passes along a level
equivalence. -/
theorem isWeakEquivalence_adjointStructureMap_of_hom (hX : ∀ n, SSet.KanComplex (X.X n))
    (hY : ∀ n, SSet.KanComplex (Y.X n)) (f : X ⟶ Y) (hf : ∀ n, IsWeakEquivalence (f.app n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence (Y.adjointStructureMap n) := by
  have := hX (n + 1)
  have := hY (n + 1)
  refine (hf n).of_comp_left ?_
  rw [SimplicialStabilisation.adjointStructureMap_naturality]
  exact (hΩ n).comp (LoopLevel.isWeakEquivalence_map _ _ (hf (n + 1)))

/-- A map of Ω-spectra with Kan levels, all but the first connected, is a level equivalence if
it is a weak equivalence at the level `0`. -/
theorem isWeakEquivalence_app_of_connected (hX : ∀ n, SSet.KanComplex (X.X n))
    (hY : ∀ n, SSet.KanComplex (Y.X n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n))
    (hΩ' : ∀ n, IsWeakEquivalence (Y.adjointStructureMap n))
    (hX₀ : ∀ n, Subsingleton (SSet.π₀ (X.X (n + 1))))
    (hY₀ : ∀ n, Subsingleton (SSet.π₀ (Y.X (n + 1))))
    (f : X ⟶ Y) (h : IsWeakEquivalence (f.app 0)) : ∀ n, IsWeakEquivalence (f.app n) := fun n =>
  match n with
  | 0 => h
  | n + 1 => by
    have := hX (n + 1)
    have := hY (n + 1)
    have := hX₀ n
    have := hY₀ n
    refine isWeakEquivalence_of_loopLevel_map _ (f.base (n + 1)) ((hΩ n).of_comp_left ?_)
    rw [← SimplicialStabilisation.adjointStructureMap_naturality]
    exact (isWeakEquivalence_app_of_connected hX hY hΩ hΩ' hX₀ hY₀ f h n).comp (hΩ' n)

end CobordismProgram
