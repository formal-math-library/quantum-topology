import Canon.Algebra.Module.GradedModule.Filtration.Defs
import Mathlib.Algebra.DirectSum.Module

/-!
# Filtrations of a graded module as families of graded submodules

A filtration of a graded module `A = ⨁ A n`, given by its homogeneous parts, is the same as an
increasing family of graded submodules `F_p A` of `A`, that is, of submodules with
`F_p A = ⨁ (F_p A ∩ A n)`.

## Main results

* `GradedModule.Filtration.exists_equiv_gradedSubmodules`
-/

namespace GradedModule.Filtration

open DirectSum

variable {R : Type*} [Ring R] {Γ : Type*} [DecidableEq Γ] {A : Γ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]

/-- **A filtration is an increasing family of graded submodules** `F_p A` of `⨁ A n`, of which it
consists of the homogeneous parts `F_p A ∩ A n`. -/
theorem exists_equiv_gradedSubmodules :
    ∃ e : Filtration R A ≃ {F : ℤ → Submodule R (⨁ n, A n) // (∀ p, F p ≤ F (p + 1)) ∧
        ∀ p, F p = ⨆ n, F p ⊓ LinearMap.range (lof R Γ A n)},
      ∀ F p n, F.piece p n = ((e F).1 p).comap (lof R Γ A n) := by
  have hsup (G : ∀ n, Submodule R (A n)) (n : Γ) :
      (⨆ m, (G m).map (lof R Γ A m)).comap (lof R Γ A n) = G n := by
    refine le_antisymm (fun a ha => ?_) fun a ha =>
      Submodule.mem_iSup_of_mem n (Submodule.mem_map_of_mem ha)
    have h : (⨆ m, (G m).map (lof R Γ A m)) ≤ (G n).comap (component R Γ A n) :=
      iSup_le fun m => by
        rintro _ ⟨b, hb, rfl⟩
        obtain rfl | hne := eq_or_ne m n
        · simpa using hb
        · simp [component.of, hne]
    simpa using h ha
  have hmap (F : Submodule R (⨁ n, A n)) (n : Γ) :
      (F.comap (lof R Γ A n)).map (lof R Γ A n) = F ⊓ LinearMap.range (lof R Γ A n) := by
    rw [Submodule.map_comap_eq, inf_comm]
  let e : Filtration R A ≃ {F : ℤ → Submodule R (⨁ n, A n) // (∀ p, F p ≤ F (p + 1)) ∧
      ∀ p, F p = ⨆ n, F p ⊓ LinearMap.range (lof R Γ A n)} :=
    { toFun := fun F => ⟨fun p => ⨆ n, (F.piece p n).map (lof R Γ A n),
        fun p => iSup_mono fun n => Submodule.map_mono (F.mono (by omega) n),
        fun p => iSup_congr fun n => by rw [← hmap, hsup]⟩
      invFun := fun F => ⟨fun p n => (F.1 p).comap (lof R Γ A n), monotone_int_of_le_succ
        fun p n => Submodule.comap_mono (F.2.1 p)⟩
      left_inv := fun F => by
        cases F
        simp only [hsup]
      right_inv := fun F => Subtype.ext (funext fun p => by
        simp only [hmap]
        exact (F.2.2 p).symm) }
  exact ⟨e, fun F p n => (hsup (F.piece p) n).symm⟩

end GradedModule.Filtration
