import Canon.CobordismGeneral.Generation.Proofs.Classes.ScaleLabels
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Labels are no information

When the labels form a topological vector space, scaling them down to zero contracts them, so
forgetting them is a homotopy equivalence at every level and hence a local map; and a continuous
change of the labels of a family, made linearly, deforms it without moving members or frames.

## Main results

* `CobordismGeneral.FramedFunctions.isWeakEquivalence_forgetLabels_app`.
* `CobordismGeneral.FramedFunctions.isLocal_forgetLabels`.
* `CobordismGeneral.FramedFunctions.exists_labelDeformation`: the deformation has the members of
  the family.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m : ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [Module ℝ L]
  [ContinuousSMul ℝ L] {k : Fin n → ℕ} {a : SimplexCategory}

/-- Forgetting the labels is a weak equivalence at every level. -/
theorem isWeakEquivalence_forgetLabels_app (d : Local.Index n) :
    IsWeakEquivalence ((forgetLabels n (L := L)).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ ((constLabel (0 : L)).app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := labelHomotopy L d, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · exact SSet.hom_ext fun K ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        scaleLabels_of_zero z _ fun s ↦ edgeParam_ι₀ z s
    · exact SSet.hom_ext fun K ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        scaleLabels_of_one z _ fun s ↦ edgeParam_ι₁ z s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · exact congrArg HomotopyClass.mk
      (congrArg (fun f ↦ f.app d) (constLabel_forgetLabels (0 : L)))

/-- Forgetting the labels is local. -/
theorem isLocal_forgetLabels : Local.IsLocal (forgetLabels n (L := L)) :=
  Local.isLocal_of_levelwise isWeakEquivalence_forgetLabels_app

/-- **Deformations of labels.** A continuous change of the labels gives a deformation through
families with the same members and frames to the family with the changed labels, which keeps
every property over the parameters at which the labels do not change. -/
theorem exists_labelDeformation [ContinuousAdd L] {b : SimplexCategory}
    (x : StructuredFamily (fieldStructure (labelType n L)) m k b) (c : C(x.family.total, L)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType n L)) m k b) (G : Tower.Deformation x y)
      (hy : y.family = x.family), (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      (∀ p (hp : p ∈ y.family.total),
        value y ⟨p, hp⟩ = ((value x ⟨p, hy ▸ hp⟩).1, (value x ⟨p, hy ▸ hp⟩).2 + c ⟨p, hy ▸ hp⟩)) ∧
      ∀ Q S, (∀ p : x.family.total, p.1.2 ∈ S → c p = 0) → (∀ s ∈ S, Q (atParam x s)) →
        G.KeepsOver Q S := by
  let w : C(x.family.total × I, (labelType n L).Value) :=
    ⟨fun p ↦ (((value x p.1).1, (value x p.1).2 + (p.2 : ℝ) • c p.1) :
      (Fin n → Ambient n) × L), by
      have h : Continuous fun p ↦ ((value x p) : (Fin n → Ambient n) × L) :=
        (x.str : TangentField (labelType n L) x.family.total).continuous_value
      exact (h.fst.comp continuous_fst).prodMk ((h.snd.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul (c.continuous.comp continuous_fst)))⟩
  obtain ⟨y, G, hy, hval, hfam⟩ := Tower.exists_valueDeformation w
    (fun p _ ↦ (x.str : TangentField (labelType n L) x.family.total).isAdmissible p)
    (fun p ↦ Prod.ext rfl (by
      change (value x p).2 + (0 : ℝ) • c p = _
      rw [zero_smul, add_zero]))
  refine ⟨y, G, hy, fun s r ↦ (hfam _ _).fst, fun p hp ↦ (hval p hp).trans (Prod.ext rfl ?_),
    fun Q S hc hQ s hs r ↦ ?_⟩
  · change (value x _).2 + (1 : ℝ) • c _ = _
    rw [one_smul]
  obtain ⟨h, hv⟩ := hfam (ContinuousMap.const (Canon.TopologicalSimplex 0) s)
    (ContinuousMap.const _ r)
  have e : G.member s r = atParam x s := by
    refine StructuredFamily.eq_of_value_eq h fun p hp hp' ↦ (hv p hp).trans (Prod.ext rfl ?_)
    change (value x _).2 + (r : ℝ) • c _ = _
    rw [hc _ hs, smul_zero, add_zero]
    rfl
  exact e ▸ hQ s hs

end CobordismGeneral.FramedFunctions
