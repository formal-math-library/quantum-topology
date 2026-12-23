import Canon.AlgebraicTopology.SteenrodAlgebra.Square
import Mathlib.Data.Finset.Sort


open CategoryTheory Simplicial AlgebraicTopology

namespace HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Square

variable {N : ℕ}

def cutIndex (J : Finset (Fin (N + 1))) (k : Fin (N + 1)) : ℕ :=
  (J.filter fun j => j < k).card

def frontVertices (J : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => Even (cutIndex J k) ∨ k ∈ J

def backVertices (J : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => Odd (cutIndex J k) ∨ k ∈ J

noncomputable def vertexFace (s : Finset (Fin (N + 1))) {p : ℕ} (h : s.card = p + 1) :
    ⦋p⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

noncomputable def cupI (X : TopCat.{0}) (i : ℕ) {p q : ℕ}
    (u : (TopCat.toSSet.obj X) _⦋p⦌ → ZMod 2) (v : (TopCat.toSSet.obj X) _⦋q⦌ → ZMod 2) :
    (TopCat.toSSet.obj X) _⦋N⦌ → ZMod 2 := fun σ =>
  ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (N + 1)) => J.card = i + 1),
    if h : (frontVertices J).card = p + 1 ∧ (backVertices J).card = q + 1 then
      u ((TopCat.toSSet.obj X).map (vertexFace _ h.1).op σ) *
        v ((TopCat.toSSet.obj X).map (vertexFace _ h.2).op σ)
    else 0

theorem cupI_mem_relative (X : TopCat.{0}) (A : Set X) (i : ℕ) {p q : ℕ}
    (u : (TopCat.toSSet.obj X) _⦋p⦌ → ZMod 2) (v : (TopCat.toSSet.obj X) _⦋q⦌ → ZMod 2)
    (hu : u ∈ relativeSingularCochains (ZMod 2) (ZMod 2) X {A} p) :
    cupI (N := N) X i u v ∈ relativeSingularCochains (ZMod 2) (ZMod 2) X {A} N := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left] at hu ⊢
  intro σ hσ
  refine Finset.sum_eq_zero fun J _ => ?_
  split_ifs with h
  · rw [hu _ ?_, zero_mul]
    rintro _ ⟨z, rfl⟩
    rw [TopCat.toSSetObjEquiv_naturality_apply]
    exact hσ ⟨_, rfl⟩
  · rfl

end HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Square
