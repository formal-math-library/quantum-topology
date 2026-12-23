import Canon.Algebra.Module.GradedModule.GradedCompletion
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.PowerSeries.Basic


noncomputable section

open DirectSum

universe u v

variable (K : Type u) (A : Type v) [Field K] [AddCommGroup A] [Module K A]

structure DecreasingFiltration where
  toFun : ℕ → Submodule K A
  zero_eq_top : toFun 0 = ⊤
  antitone : Antitone toFun

structure IncreasingFiltration where
  toFun : ℕ → Submodule K A
  monotone : Monotone toFun

variable {K A}

namespace DecreasingFiltration

instance : CoeFun (DecreasingFiltration K A) (fun _ => ℕ → Submodule K A) := ⟨toFun⟩

variable (F : DecreasingFiltration K A)

abbrev gr (i : ℕ) : Type v := F i ⧸ (F (i + 1)).comap (F i).subtype

def IsFiniteType : Prop := ∀ i, Module.Finite K (F.gr i)

def poincareSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k => (Module.finrank K (F.gr k) : ℤ)

def restrictedDualPiece (k : ℕ) : Submodule K (Module.Dual K A) :=
  (F (k + 1)).dualAnnihilator

def restrictedDual : Submodule K (Module.Dual K A) :=
  ⨆ k, F.restrictedDualPiece k

end DecreasingFiltration

namespace IncreasingFiltration

instance : CoeFun (IncreasingFiltration K A) (fun _ => ℕ → Submodule K A) := ⟨toFun⟩

variable (F : IncreasingFiltration K A)

def below : ℕ → Submodule K A
  | 0 => ⊥
  | n + 1 => F n

abbrev gr (i : ℕ) : Type v := F i ⧸ (F.below i).comap (F i).subtype

def IsFiniteType : Prop := ∀ i, Module.Finite K (F.gr i)

def poincareSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k => (Module.finrank K (F.gr k) : ℤ)

end IncreasingFiltration

variable (K A) in
/-- A filtration of the vector space `A` indexed by `0, 1, 2, …`, of either direction. -/
inductive VectorSpaceFiltration : Type v where
  /-- A decreasing filtration, starting at `A`. -/
  | decreasing (F : DecreasingFiltration K A)
  /-- An increasing filtration. -/
  | increasing (F : IncreasingFiltration K A)

namespace VectorSpaceFiltration

/-- The factor of index `i` of a filtration: `F i ⧸ F (i + 1)` if it decreases, and
`F i ⧸ F (i - 1)`, with `0` for the step before `F 0`, if it increases. -/
abbrev gr : VectorSpaceFiltration K A → ℕ → Type v
  | decreasing F, i => F.gr i
  | increasing F, i => F.gr i

instance instAddCommGroupGr :
    ∀ (F : VectorSpaceFiltration K A) (i : ℕ), AddCommGroup (F.gr i)
  | decreasing _, _ => inferInstance
  | increasing _, _ => inferInstance

instance instModuleGr : ∀ (F : VectorSpaceFiltration K A) (i : ℕ), Module K (F.gr i)
  | decreasing _, _ => inferInstance
  | increasing _, _ => inferInstance

/-- The associated graded vector space of a filtered vector space, for a decreasing as for an
increasing filtration: the direct sum over `i ≥ 0` of the factors of the filtration, with the
factor of index `i` as its component of degree `i`, as a module over the ground field.

See more: cdm-vassiliev-book p.476
See more: cdm-vassiliev-book p.477
See more: cdm-vassiliev-book p.476 -/
abbrev AssocGraded (F : VectorSpaceFiltration K A) : ModuleCat.{v} K :=
  ModuleCat.of K (⨁ i, F.gr i)

end VectorSpaceFiltration

namespace DirectSum

variable (𝒜 : ℕ → Submodule K A)

def canonicalIncreasingFiltration : IncreasingFiltration K A where
  toFun k := ⨆ (i) (_ : i ≤ k), 𝒜 i
  monotone _ _ h := iSup₂_mono' fun i hi => ⟨i, hi.trans h, le_rfl⟩

def canonicalDecreasingFiltration [Decomposition 𝒜] : DecreasingFiltration K A where
  toFun k := ⨆ (i) (_ : k ≤ i), 𝒜 i
  zero_eq_top := by
    simpa only [zero_le, iSup_pos] using (Decomposition.isInternal 𝒜).submodule_iSup_eq_top
  antitone _ _ h := iSup₂_mono' fun i hi => ⟨i, h.trans hi, le_rfl⟩

section Completion

def GradedCompletion.of [Decomposition 𝒜] : A →ₗ[K] GradedCompletion 𝒜 :=
  LinearMap.pi (fun i => component K ℕ (fun i => 𝒜 i) i) ∘ₗ (decomposeLinearEquiv 𝒜).toLinearMap

end Completion

end DirectSum
