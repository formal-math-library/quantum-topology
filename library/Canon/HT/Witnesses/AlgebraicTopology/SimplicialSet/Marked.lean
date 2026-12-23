import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.AlgebraicTopology.SimplicialSet.Marked.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace HT.Witnesses.AlgebraicTopology.SimplicialSet.Marked

open SSet.Marked

/-- The face `δ² : Δ¹ ⟶ Δ²` as a map of marked simplicial sets `(Δ¹)♯ ⟶ Δ²` with the face
`0 → 1` marked: it carries the edge `0 → 1` to the marked face. -/
def faceHom : Hom (sharp (Δ[1] : SSet.{u})) face01Marked where
  hom := stdSimplex.map (SimplexCategory.δ 2)
  map_marked e _ := by
    by_cases h : e ∈ (Δ[1] : SSet.{u}).degenerate 1
    · exact Or.inl (degenerate_app_apply h _)
    · exact Or.inr (congrArg _ (eq_edge01_of_not_degenerate e h))

/-- The minimum map `Δ¹ × Δ¹ ⟶ Δ¹`, `(a, b) ↦ min a b`, computed pointwise on simplices. -/
def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app m := ↾fun (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i)
        ((stdSimplex.objEquiv p.2).toOrderHom i),
        fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The constant map `(Δ¹)♯ ⟶ (Δ¹)♯` at the vertex `0`. -/
noncomputable def constZero : sharp (Δ[1] : SSet.{u}) ⟶ sharp Δ[1] :=
  ⟨const (stdSimplex.obj₀Equiv.symm 0), fun _ _ ↦ trivial⟩

/-- The contraction of `(Δ¹)♯` onto its vertex `0`: `(a, t) ↦ min a t` is a homotopy from the
constant map at `0` to the identity (Riehl, CHT, Remark 17.4.3). -/
noncomputable def contract : Homotopy constZero.{u} (𝟙 (sharp Δ[1])) where
  h := ⟨minMap, fun _ _ ↦ trivial⟩
  h₀ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact min_eq_right ((show _ = (0 : Fin 2) from rfl).trans_le (Fin.zero_le _))
  h₁ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact min_eq_left (Fin.le_last (n := 1) _)

end HT.Witnesses.AlgebraicTopology.SimplicialSet.Marked
