import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled

/-!
# The patch of a labelled family of one patch

When the placed patches are one patch, this patch parametrises the whole of each of their labelled
families, by pulling back along the map of parameters.

## Main results

* `CobordismLow.Patches.IsPlaced.isPatchOf_labelled`: the patch of the family.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Sites (IsPatchOf)

noncomputable section

namespace CobordismLow.Patches

variable {P : Type*} [TopologicalSpace P] [T2Space P] {m : ℕ} {k : Fin 2 → ℕ}
  {A : Patches P 2 m} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → (Fin 2 → ℝ) × P → ℝ × ℝ} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- One placed patch is a patch of its whole labelled family. -/
theorem IsPlaced.isPatchOf_labelled (i : Fin A.num) (hone : ∀ j, j = i) :
    IsPatchOf (hA.labelled ha g).family.total univ {q | (q.1, g q.2) ∈ A.dom i}
      (fun q ↦ A.param i (q.1, g q.2)) := by
  refine
    { isOpen := (hA.isOpen i).preimage
        (f := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ (q.1, g q.2)) (by fun_prop)
      smooth := ((hA.smooth i).pullback g.continuous).mono fun _ hq ↦ hq
      injOn := fun q hq q' hq' e ↦ ?_
      injective_fibreDeriv := fun q hq ↦ hA.injective_deriv (q := (q.1, g q.2)) hq
      image_eq := Set.ext fun p ↦ ?_ }
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨q₁', q₂'⟩ := q'
    obtain rfl : q₂ = q₂' := e₂
    exact Prod.ext (hA.inj hq hq' e₁).2 rfl
  · rw [univ_inter]
    refine Iff.trans ?_ (hA.mem_total_family_iff g p).symm
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨i, q.1, ?_, ?_⟩ <;> simp only [inclPoint_eq]
      · exact hq
      · rfl
    · rintro ⟨j, u, hu, he⟩
      obtain rfl := hone j
      refine ⟨(u, p.2), hu, ?_⟩
      simp only [inclPoint_eq]
      exact Prod.ext he rfl

end CobordismLow.Patches
