import Mathlib.Algebra.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Quotient.Basic


@[ext]
structure TrivalentGraph (V E : Type*) [DecidableEq V] [Fintype E] where
  ends : E → Sym2 V
  valence_eq_three : ∀ v : V, ∑ e, (ends e).toMultiset.count v = 3

namespace TrivalentGraph

variable {V E : Type*} [DecidableEq V] [Fintype E]

def toSimpleGraph (Γ : TrivalentGraph V E) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => ∃ e, Γ.ends e = s(v, w)

def Connected (Γ : TrivalentGraph V E) : Prop :=
  Γ.toSimpleGraph.Connected

structure Labelling (Γ : TrivalentGraph V E) (k : ℕ) where
  vertexLabel : V ≃ Fin (2 * k)
  edgeLabel : E ≃ Fin (3 * k)

end TrivalentGraph

abbrev LabelledTrivalentGraph (k : ℕ) : Type :=
  {Γ : TrivalentGraph (Fin (2 * k)) (Fin (3 * k)) // Γ.Connected}

abbrev GraphVectorSpace (k : ℕ) : Type :=
  LabelledTrivalentGraph k →₀ ℚ

namespace GraphVectorSpace

variable {k : ℕ}

noncomputable def of (Γ : LabelledTrivalentGraph k) : GraphVectorSpace k :=
  Finsupp.single Γ 1

def IsIHX (I H X : LabelledTrivalentGraph k) : Prop :=
  ∃ (a b : Fin (2 * k)) (e₀ : Fin (3 * k)) (outer : Fin (3 * k) → Sym2 (Fin (2 * k) ⊕ Fin 4)),
    outer e₀ = s(.inl a, .inl b) ∧
    ∑ e, (outer e).toMultiset.count (.inl a) = 1 ∧
    ∑ e, (outer e).toMultiset.count (.inl b) = 1 ∧
    (∀ i, ∑ e, (outer e).toMultiset.count (.inr i) = 1) ∧
    I.1.ends = (fun e => (outer e).map (Sum.elim id ![a, a, b, b])) ∧
    H.1.ends = (fun e => (outer e).map (Sum.elim id ![a, b, a, b])) ∧
    X.1.ends = (fun e => (outer e).map (Sum.elim id ![a, b, b, a]))

noncomputable def ihx (k : ℕ) : Submodule ℚ (GraphVectorSpace k) :=
  Submodule.span ℚ {x | ∃ I H X : LabelledTrivalentGraph k, IsIHX I H X ∧ x = of I + of H + of X}

noncomputable def labelChange (k : ℕ) : Submodule ℚ (GraphVectorSpace k) :=
  Submodule.span ℚ
    ({x | ∃ (Γ Γ' : LabelledTrivalentGraph k) (i j : Fin (3 * k)), i ≠ j ∧
        Γ'.1.ends = Γ.1.ends ∘ Equiv.swap i j ∧ x = of Γ' + of Γ} ∪
      {x | ∃ (Γ Γ'' : LabelledTrivalentGraph k) (v w : Fin (2 * k)), v ≠ w ∧
        Γ''.1.ends = Sym2.map (Equiv.swap v w) ∘ Γ.1.ends ∧ x = of Γ'' - of Γ})

end GraphVectorSpace

abbrev TrivalentDiagramSpace (k : ℕ) : Type :=
  GraphVectorSpace k ⧸ (GraphVectorSpace.ihx k ⊔ GraphVectorSpace.labelChange k)

noncomputable def TrivalentDiagramSpace.mk (k : ℕ) :
    GraphVectorSpace k →ₗ[ℚ] TrivalentDiagramSpace k :=
  Submodule.mkQ _
