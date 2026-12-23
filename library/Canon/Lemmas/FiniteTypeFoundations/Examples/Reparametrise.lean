/-
Cobordisms with a reparametrised top are stacks on mapping cylinders.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder

/-!
# Stacks with a mapping cylinder

A mapping cylinder stacked on a cobordism reparametrises its top.

## Main results

* `FiniteTypeFoundations.CobordismClass.comp_mappingCylinder_mk`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

namespace Cobordism

variable {φ : standardSurface g ≃ₜ standardSurface g}

/-- Reparametrising the top respects equivalence. -/
theorem Equivalent.reparametrise {M N : Cobordism g f} (h : M.Equivalent N) (hφ : FixesRim φ) :
    (M.reparametrise φ hφ).Equivalent (N.reparametrise φ hφ) := by
  obtain ⟨F, hF, -⟩ := h
  exact equivalent_of_homeomorph F fun p => hF _

/-- A stack whose upper factor has a reparametrised top has a reparametrised top. -/
theorem IsComposite.reparametrise_left {h : ℕ} {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hP : IsComposite M N P) (hφ : FixesRim φ) :
    IsComposite (M.reparametrise φ hφ) N (P.reparametrise φ hφ) := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hs, hs'⟩ := hP
  refine ⟨i, j, hi, hj, hc, fun a b => ?_, fun x => ?_, fun x => ?_, fun p q h0 h1 h2 => ?_,
    fun p q h0 h1 h2 => ?_⟩
  · refine (hm a b).trans (exists_congr fun x => ?_)
    rw [M.reparametrise_bottom φ hφ x]
    exact Iff.rfl
  · rw [P.reparametrise_top φ hφ x, M.reparametrise_top φ hφ x]; exact ht _
  · rw [P.reparametrise_bottom φ hφ x]; exact hb x
  · rw [P.reparametrise_side φ hφ p, M.reparametrise_side φ hφ q]; exact hs p q h0 h1 h2
  · rw [P.reparametrise_side φ hφ p]; exact hs' p q h0 h1 h2

end Cobordism

/-- A mapping cylinder stacked on a cobordism reparametrises its top. -/
theorem CobordismClass.comp_mappingCylinder_mk {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) (N : Cobordism g f) :
    CobordismClass.comp (CobordismClass.mk (Cobordism.mappingCylinder φ hφ)) (CobordismClass.mk N) =
      CobordismClass.mk (N.reparametrise φ hφ) := by
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite (Cobordism.identity g) N
  exact (CobordismClass.comp_mk (hP.reparametrise_left hφ)).trans (Quot.sound
    (Cobordism.Equivalent.reparametrise (Cobordism.equivalent_of_mk_eq
      ((CobordismClass.comp_mk hP).symm.trans (CobordismClass.identity_comp _))) hφ))

end FiniteTypeFoundations
