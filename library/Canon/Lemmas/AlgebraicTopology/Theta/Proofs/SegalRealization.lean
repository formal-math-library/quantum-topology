import Canon.AlgebraicTopology.Theta.SegalSheaf
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.SharedLemmasB.Proofs.LevelwiseSegalEquivalences
import Canon.Lemmas.Checks.Proofs.HigherCat.TopologicalSpaces
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph

/-!
# Segal sheaves from presheaves of Kan complexes

A presheaf of Kan complexes on `Θ_n` that carries every Segal covering to a homotopy pullback
square realises to a Segal sheaf of topological spaces. The singular complexes of the realisations
give the presheaf back up to weak equivalence.

## Main results

* `CategoryTheory.Theta.isSegalSheaf_toTop`
* `CategoryTheory.Theta.areWeaklyEquivalent_toTop`
-/

universe u

open CategoryTheory Limits Opposite Simplicial HigherCat HomotopicalAlgebra unitInterval
open Checks.TopologicalSpaces CobordismProgram.Realization DeltaGeneratedQuillen
open scoped SSet.modelCategoryQuillen

namespace CategoryTheory.Theta

/-- A diagram of simplicial sets is weakly equivalent to the singular complexes of its
realisations. -/
theorem areWeaklyEquivalent_toTop {D : Type*} [Category* D] (F : D ⥤ SSet.{u}) :
    CobordismProgram.AreWeaklyEquivalent F (F ⋙ SSet.toTop ⋙ TopCat.toSSet) :=
  .rel _ _ ⟨Functor.whiskerLeft F sSetTopAdj.unit, fun x =>
    isWeakEquivalence_sSetTopAdj_unit (F.obj x)⟩

variable {n : ℕ} {F : (Theta n)ᵒᵖ ⥤ SSet.{u}}

/-- The two ways around a square of `Θ_n` give the same restriction. -/
theorem map_fac (F : (Theta n)ᵒᵖ ⥤ SSet.{u}) (sq : Square (Theta n)) :
    F.map sq.f₂₄.op ≫ F.map sq.f₁₂.op = F.map sq.f₃₄.op ≫ F.map sq.f₁₃.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, sq.fac]

/-- **Realisation of Segal sheaves.** A presheaf of Kan complexes on `Θ_n` that carries every Segal
covering to a homotopy pullback square realises to a Segal sheaf. -/
theorem isSegalSheaf_toTop_of_isWeakEquivalence_lift (hK : ∀ T, SSet.KanComplex (F.obj T))
    (h : ∀ sq : Square (Theta n), IsSegalCovering sq →
      IsWeakEquivalence (hoPullback.lift (map_fac F sq))) :
    IsSegalSheaf (F ⋙ SSet.toTop.{u}) := by
  intro sq hsq
  rw [SharedLemmasB.weakHomotopyEquivalences_toDeltaGenerated_iff]
  let f := SSet.toTop.map (F.map sq.f₁₂.op)
  let g := SSet.toTop.map (F.map sq.f₁₃.op)
  have w : SSet.toTop.map (F.map sq.f₂₄.op) ≫ f = SSet.toTop.map (F.map sq.f₃₄.op) ≫ g :=
    (SSet.toTop.map_comp _ _).symm.trans
      ((congrArg SSet.toTop.map (map_fac F sq)).trans (SSet.toTop.map_comp _ _))
  have w' := (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map w).trans (TopCat.toSSet.map_comp _ _))
  have key : IsWeakEquivalence (TopCat.toSSet.map (fibreProduct.lift f g w)) := by
    have := isIso_comparison f g
    refine (isWeakEquivalence_of_isIso (comparison f g)).of_comp_right ?_
    rw [map_lift_comp_comparison f g w w']
    let η (K : SSet.{u}) : K ⟶ TopCat.toSSet.obj (SSet.toTop.obj K) := sSetTopAdj.unit.app K
    have hη (K : SSet.{u}) : IsWeakEquivalence (η K) := isWeakEquivalence_sSetTopAdj_unit K
    have nat {K L : SSet.{u}} (φ : K ⟶ L) : φ ≫ η L = η K ≫ TopCat.toSSet.map (SSet.toTop.map φ) :=
      sSetTopAdj.unit.naturality φ
    refine (hη (F.obj (op sq.X₄))).of_comp_left ?_
    have e : η (F.obj (op sq.X₄)) ≫ hoPullback.lift w' = hoPullback.lift (map_fac F sq) ≫
        hoPullback.map _ _ _ (nat (F.map sq.f₁₂.op)) (nat (F.map sq.f₁₃.op)) := by
      rw [hoPullback.comp_lift, hoPullback.lift_map]
      congr 1
      · exact (nat _).symm
      · exact (nat _).symm
    rw [e]
    exact (h sq hsq).comp
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hη _) (hη _) (hη _) _ _)
  let e : fibreProduct f g ≃ₜ ContinuousMap.HomotopyPullback f.hom g.hom :=
    { toFun := fun t => ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2⟩
      invFun := fun t => ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isPiBijective_comp (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular _ key)
    e.isWeakHomotopyEquiv

/-- A presheaf of Kan complexes on `Θ_n` realises to a Segal sheaf if it carries every Segal
covering to a square whose corner maps to the pullback by a weak equivalence, one of the other two
maps being a fibration. -/
theorem isSegalSheaf_toTop (hK : ∀ T, SSet.KanComplex (F.obj T))
    (h : ∀ sq : Square (Theta n), IsSegalCovering sq → Fibration (F.map sq.f₁₂.op) ∧
      IsWeakEquivalence (pullback.lift (F.map sq.f₂₄.op) (F.map sq.f₃₄.op) (map_fac F sq))) :
    IsSegalSheaf (F ⋙ SSet.toTop.{u}) := by
  refine isSegalSheaf_toTop_of_isWeakEquivalence_lift hK fun sq hsq => ?_
  obtain ⟨hf, hl⟩ := h sq hsq
  have e := hoPullback.comp_lift (k := pullback.lift _ _ (map_fac F sq))
    (pullback.condition (f := F.map sq.f₁₂.op) (g := F.map sq.f₁₃.op))
  simp only [pullback.lift_fst, pullback.lift_snd] at e
  rw [← e]
  exact hl.comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst (.of_hasPullback _ _))

end CategoryTheory.Theta
