import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation

/-!
# Deformations of labels

A continuous change of the labels of a family, made linearly, deforms it without moving its
members or frames.  With a deformation by a move before it, this changes times and labels
together.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_labelDeformation`.
-/

open Canon.Bordism Set
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open scoped unitInterval

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- **Deformations of labels.** A continuous change of the labels gives a deformation to the family
with the changed labels and the same frames, which keeps every property over the parameters at
which the labels do not change. -/
theorem exists_labelDeformation (x : StructuredFamily (fieldStructure labelType) m k b)
    (c : C(x.family.total, ℝ × ℝ)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (hy : y.family = x.family),
      (∀ p (hp : p ∈ y.family.total),
        value y ⟨p, hp⟩ = ((value x ⟨p, hy ▸ hp⟩).1, (value x ⟨p, hy ▸ hp⟩).2 + c ⟨p, hy ▸ hp⟩)) ∧
      ∀ Q S, (∀ p : x.family.total, p.1.2 ∈ S → c p = 0) → (∀ s ∈ S, Q (atParam x s)) →
        G.KeepsOver Q S := by
  let w : C(x.family.total × I, labelType.Value) :=
    ⟨fun p ↦ (((value x p.1).1, (value x p.1).2 + (p.2 : ℝ) • c p.1) :
      (Fin 2 → Ambient 2) × (ℝ × ℝ)), by
      have h : Continuous fun p ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
        (x.str : TangentField labelType x.family.total).continuous_value
      exact (h.fst.comp continuous_fst).prodMk ((h.snd.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul (c.continuous.comp continuous_fst)))⟩
  obtain ⟨y, G, hy, hval, hfam⟩ := Tower.exists_valueDeformation w
    (fun p _ ↦ (x.str : TangentField labelType x.family.total).isAdmissible p)
    (fun p ↦ Prod.ext rfl (by
      change (value x p).2 + (0 : ℝ) • c p = _
      rw [zero_smul, add_zero]))
  refine ⟨y, G, hy, fun p hp ↦ (hval p hp).trans (Prod.ext rfl ?_), fun Q S hc hQ s hs r ↦ ?_⟩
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

end CobordismLow.DimensionTwo.Framed
