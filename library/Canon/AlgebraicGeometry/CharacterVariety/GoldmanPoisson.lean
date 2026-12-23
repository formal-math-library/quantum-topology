import Canon.Skein.Link.Basic
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Trace


open Matrix Polynomial CategoryTheory

noncomputable section

namespace FreeLoopModule

variable {G : Type*} [Group G]

def ofUnoriented : (UnorientedConjClasses G →₀ ℤ) →ₗ[ℤ] FreeLoopModule G :=
  Finsupp.linearCombination ℤ fun u : UnorientedConjClasses G => u |> Quot.lift
    (fun w : G => Finsupp.ofSupportFinite
      (({ConjClasses.mk w, ConjClasses.mk w⁻¹} : Set (ConjClasses G)).indicator 1)
      ((Set.toFinite _).subset Set.support_indicator_subset))
    fun w w' h => by
      have h' : (ConjClasses.mk w' = ConjClasses.mk w⁻¹ ∧ ConjClasses.mk w'⁻¹ = ConjClasses.mk w) ∨
          (ConjClasses.mk w' = ConjClasses.mk w ∧
            ConjClasses.mk w'⁻¹ = ConjClasses.mk w⁻¹) := by
        rcases h with rfl | h
        · exact Or.inl ⟨rfl, by rw [inv_inv]⟩
        · have h1 := (ConjClasses.mk_eq_mk_iff_isConj.2 h).symm
          exact Or.inr ⟨h1, congrArg invClass h1⟩
      ext c
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Finsupp.ofSupportFinite_coe, h1, h2, Set.pair_comm]

end FreeLoopModule

namespace Matrix.GeneralLinearGroup

section CurveFunction

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)}

def curveFunction (P : k[X]) (γ : Γ) : characterRing Γ G :=
  aeval (⟨fun ρ => trace ((ρ γ : GL n k) : Matrix n n k), show _ ∧ _ from ⟨by
      have : (fun ρ : Γ →* G => trace ((ρ γ : GL n k) : Matrix n n k)) = ∑ i, repCoord γ i i := by
        ext ρ; simp [trace, repCoord]
      rw [this]
      exact Subalgebra.sum_mem _ fun i _ => Algebra.subset_adjoin ⟨(γ, i, i), rfl⟩,
    fun g ρ => by
      simp only [repConj_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
      rw [trace_mul_cycle, Units.inv_mul, one_mul]⟩⟩ : characterRing Γ G) P

end CurveFunction

section ArcFunction

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] {G : Subgroup (GL n k)}

def arcFunction {C : Type*} [Category C] (g : MvPolynomial (n × n) k) {a b : C} (α : a ⟶ b)
    (ρ : C ⥤ SingleObj G) : k :=
  MvPolynomial.eval (fun ij => (((show G from ρ.map α) : GL n k) : Matrix n n k) ij.1 ij.2) g

end ArcFunction

section Strata

variable {k : Type*} [Field k] [IsAlgClosed k] {Γ : Type*} [Group Γ] {G : Subgroup (GL (Fin 2) k)}

def IsCentralRep (ρ : Γ →* G) : Prop := ρ.range ≤ Subgroup.center G

def IsDiagonalRep (ρ : Γ →* G) : Prop :=
  ¬IsCentralRep ρ ∧ ∃ g : G, ∀ γ,
    (((repConj g ρ γ : G) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).IsDiag

variable (Γ G) in
def characterVarietyStratum : Fin 3 → Set (characterVariety Γ G)
  | 0 => characterVariety.ofRep '' irreducibleLocus Γ G
  | 1 => characterVariety.ofRep '' {ρ | IsDiagonalRep ρ}
  | 2 => characterVariety.ofRep '' {ρ | IsCentralRep ρ}

end Strata

end Matrix.GeneralLinearGroup
