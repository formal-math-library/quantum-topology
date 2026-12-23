import Canon.HigherCat.Gamma
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.CoherentPairs

/-!
# Coherent maps into the value at the two-element set

In a symmetric monoidal higher category a coherent map into the value at `⟨2⟩` of Segal's
category is, up to homotopy, the same as a pair of coherent maps into the value at `⟨1⟩`.

## Main results

* `FurtherTheory.GappedBoundary.exists_segalPair`: every pair lifts.
* `FurtherTheory.GappedBoundary.π₀_eq_of_segalPair`: lifts with homotopic components are
  homotopic.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat

universe u

noncomputable section

namespace FurtherTheory.GappedBoundary

/-- The binary lift of a map to a product over two indices with weakly invertible lift. -/
theorem isWeakEquivalence_lift_of_pi_lift_two {W : SSet.{u}} (F : Fin 2 → SSet.{u})
    (φ : ∀ b, W ⟶ F b) (h : IsWeakEquivalence (Pi.lift φ)) :
    IsWeakEquivalence (lift (φ 0) (φ 1)) := by
  have hiso : IsIso (lift (Pi.π F 0) (Pi.π F 1)) :=
    ⟨Pi.lift fun b => match b with
        | 0 => fst _ _
        | 1 => snd _ _,
      Limits.Pi.hom_ext _ _ fun b => by fin_cases b <;> simp,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  have e : lift (φ 0) (φ 1) = Pi.lift φ ≫ lift (Pi.π F 0) (Pi.π F 1) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso _)

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {S : NUpleSimplicialSpace.{u} n}

/-- The two projections from the value at `⟨2⟩`, as one map to the product. -/
def segalPairMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    C.obj (2 : ℕ) ⟶ C.obj (1 : ℕ) ⊗ C.obj (1 : ℕ) :=
  lift (C.map (SegalGamma.segalMorphism 2 0)) (C.map (SegalGamma.segalMorphism 2 1))

/-- The two projections form a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_segalPairMap (hC : IsSymmetricMonoidal C)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((segalPairMap C).app K) :=
  isWeakEquivalence_lift_of_pi_lift_two (fun _ => (C.obj (1 : ℕ)).obj K)
    (fun β => (C.map (SegalGamma.segalMorphism 2 β)).app K) (hC.2 2 K)

/-- Every pair of coherent maps into the value at `⟨1⟩` lifts to the value at `⟨2⟩`. -/
theorem exists_segalPair (hC : IsSymmetricMonoidal C)
    (kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K))
    (a b : coherentNat S (C.obj (1 : ℕ)) _⦋0⦌) :
    ∃ l : coherentNat S (C.obj (2 : ℕ)) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.postcomp S (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) l) =
        SSet.π₀.mk a ∧
      SSet.π₀.mk ((coherentNat.postcomp S (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) l) =
        SSet.π₀.mk b := by
  obtain ⟨l, h₁, h₂⟩ := (bijective_pair_of_lift (segalPairMap C)
    (isWeakEquivalence_segalPairMap hC) (kC _) (kC _) (kC _) a b).1
  rw [segalPairMap, lift_fst] at h₁
  rw [segalPairMap, lift_snd] at h₂
  exact ⟨l, h₁, h₂⟩

/-- Two coherent maps into the value at `⟨2⟩` with homotopic components are homotopic. -/
theorem π₀_eq_of_segalPair (hC : IsSymmetricMonoidal C)
    (kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K))
    {l l' : coherentNat S (C.obj (2 : ℕ)) _⦋0⦌}
    (h₀ : SSet.π₀.mk ((coherentNat.postcomp S
        (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) l) =
      SSet.π₀.mk ((coherentNat.postcomp S (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) l'))
    (h₁ : SSet.π₀.mk ((coherentNat.postcomp S
        (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) l) =
      SSet.π₀.mk ((coherentNat.postcomp S
        (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) l')) :
    SSet.π₀.mk l = SSet.π₀.mk l' := by
  refine (bijective_pair_of_lift (segalPairMap C) (isWeakEquivalence_segalPairMap hC) (kC _) (kC _)
    (kC _) ((coherentNat.postcomp S (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) l)
    ((coherentNat.postcomp S (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) l)).2 l l' ?_ ?_
  · rw [segalPairMap, lift_fst]
    exact h₀
  · rw [segalPairMap, lift_snd]
    exact h₁

end FurtherTheory.GappedBoundary
