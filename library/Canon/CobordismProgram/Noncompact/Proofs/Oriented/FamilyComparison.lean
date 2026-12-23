import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ComponentPairs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellPairs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ReversedPairs
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Comparisons of families of discs

The pairs over the round discs are those of the noncompact part, and weak equivalences onto
chosen components of theories read backwards come from those of the theories.

## Main results

* `CobordismProgram.Oriented.isIso_roundLifts`, `isIso_precomp_oneCell`: the noncompact part.
* `CobordismProgram.Oriented.liftsTo_precomp_back`: components of theories read backwards.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Bundle
open CobordismLow.Local (Index)
open CobordismProgram.Noncompact (LiftsTo liftsTo_comp_iff)
open Canon (componentsSubcomplex componentsLift)
open CartesianMonoidalCategory (lift fst snd)
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

/-- A map which is a weak equivalence onto chosen components after a weak equivalence is one onto
their preimages. -/
theorem liftsTo_preimage {A L L' : SSet.{0}} [SSet.KanComplex L] [SSet.KanComplex L']
    {t : A ⟶ L} {e : L ⟶ L'} (he : Canon.IsWeakEquivalence e) {H : Set (SSet.π₀ L')}
    (h : LiftsTo H (t ≫ e)) : LiftsTo (SSet.mapπ₀ e ⁻¹' H) t := by
  obtain ⟨h, hw⟩ := h
  have h' : ∀ z, SSet.π₀.mk (t.app (op ⦋0⦌) z) ∈ SSet.mapπ₀ e ⁻¹' H := fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk]
    exact h z
  let j : (componentsSubcomplex L (SSet.mapπ₀ e ⁻¹' H) : SSet.{0}) ⟶
      (componentsSubcomplex L' H : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex L (SSet.mapπ₀ e ⁻¹' H)).ι ≫ e) fun z ↦
      (SSet.mapπ₀_mk e _) ▸ Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ e ⁻¹' H) z
  have hj : Canon.IsWeakEquivalence j :=
    Canon.isWeakEquivalence_componentsLift he (fun _ ↦ Iff.rfl) (Canon.componentsLift_ι _ _ _)
  have hlift : componentsLift _ t h' ≫ j = componentsLift H (t ≫ e) h :=
    (cancel_mono (componentsSubcomplex L' H).ι).1 (by
      rw [Category.assoc, Canon.componentsLift_ι]
      exact (congrArg (componentsLift _ t h' ≫ ·) (Canon.componentsLift_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (Canon.componentsLift_ι _ _ _))))
  exact ⟨h', (Canon.IsWeakEquivalence.comp_iff_left hj).1 (hlift.symm ▸ hw)⟩

/-- **Components of theories read backwards**: when restriction along `g` of theories into a
target read backwards is a weak equivalence onto chosen components, so is restriction along `g`
read backwards onto their preimages. -/
theorem liftsTo_precomp_back {U Y : Index 2 ⥤ SSet.{0}} (g : Y ⟶ U) {G : Index 2 ⥤ SSet.{0}}
    (hG : ∀ i, SSet.KanComplex (G.obj i))
    {H : Set (SSet.π₀ (coherentNat Y (backIndex ⋙ G)))}
    (h : LiftsTo H (coherentNat.precomp g (backIndex ⋙ G))) :
    LiftsTo (SSet.mapπ₀ (back Y G) ⁻¹' H)
      (coherentNat.precomp (Functor.whiskerLeft backIndex g) G) := by
  have := Bridge.kanComplex_coherentNat (backIndex ⋙ Y) hG
  have := Bridge.kanComplex_coherentNat Y (G := backIndex ⋙ G) fun _ ↦ hG _
  refine liftsTo_preimage ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_back Y hG)) ?_
  rw [precomp_back, liftsTo_comp_iff
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_back U hG))]
  exact h

section RoundDiscs

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- Forgetting the one cell is invertible. -/
theorem isIso_oneCell {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    IsIso (oneCell A) := by
  refine ⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _,
    CartesianMonoidalCategory.hom_ext _ _ (by simp [oneCell]) ?_⟩
  refine NatTrans.ext (funext fun i ↦ NatTrans.ext (funext fun l ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
  have := NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex (n + 1) i.2
  exact ULift.ext _ _ (this.elim _ _)

/-- **Restriction along the one cell is invertible.** -/
theorem isIso_precomp_oneCell {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (G : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    IsIso (coherentNat.precomp (oneCell A) G) :=
  have := isIso_oneCell A
  CobordismLow.isIso_precomp (oneCell A) G

/-- **The pairs over the round discs are those of the noncompact part.** -/
theorem isIso_roundLifts (hC : IsSymmetricMonoidalComplete C) : IsIso (roundLifts E C hC) := by
  have h := isIso_oneCell (oneDimensional E)
  have : IsIso (fst _ _ : objectsDiagram (oneDimensional E) ⟶
      Functor.uncurry.obj (oneDimensional E)) :=
    have : IsIso (oneCell (oneDimensional E) ≫ (fst _ _ : objectsDiagram (oneDimensional E) ⟶
        Functor.uncurry.obj (oneDimensional E))) := by
      rw [oneCell, CartesianMonoidalCategory.lift_fst]
      infer_instance
    IsIso.of_isIso_comp_left (oneCell (oneDimensional E)) _
  have h₂ := CobordismLow.isIso_precomp (fst _ _ : objectsDiagram (oneDimensional E) ⟶
    Functor.uncurry.obj (oneDimensional E)) (lowIndex ⋙ Functor.uncurry.obj C)
  rw [roundLifts]
  exact @pullback.map_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _) h₂
    (IsIso.id _)

end RoundDiscs

end CobordismProgram.Oriented
