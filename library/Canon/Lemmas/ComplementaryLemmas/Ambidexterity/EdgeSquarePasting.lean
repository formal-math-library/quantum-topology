import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.KernelPairMap

/-!
# Composites of pullback squares of edges

The square of an edge with itself is a pullback square, and pullback squares from `f''` to `f'` and
from `f'` to `f` compose to one from `f''` to `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The square of an edge with itself. -/
def EdgeSquare.const {x y : X _⦋0⦌} (f : Edge x y) : EdgeSquare f f (.id x) (.id y) :=
  ⟨f, .compId f, .idComp f⟩

/-- The square of an edge with itself is a pullback square. -/
theorem EdgeSquare.isPullbackSquare_const [Quasicategory X] {x y : X _⦋0⦌} (f : Edge x y) :
    IsPullbackSquare (EdgeSquare.const f).lower (EdgeSquare.const f).upper := by
  have key : ∀ (i : Fin 2) (r : (Δ[1] : SSet.{u}) _⦋2⦌)
      (_ : ∀ l, stdSimplex.asOrderHom r l = i.predAbove l),
      (SSet.yonedaEquiv.symm f.edge).app _ r = X.σ i f.edge := fun i r hr => by
    refine (congrArg _ (?_ : r = (Δ[1] : SSet.{u}).σ i (SSet.yonedaEquiv (𝟙 _)))).trans
      ((σ_naturality_apply _ i (SSet.yonedaEquiv (𝟙 _))).trans
        (congrArg (X.σ i) (SSet.yonedaEquiv.apply_symm_apply f.edge)))
    exact SSet.stdSimplex.ext _ _ fun l => (hr l).trans (by fin_cases i <;> fin_cases l <;> rfl)
  refine (EdgeSquare.IsMap.isPullbackSquare_iff (g := snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    ⟨?_, ?_⟩).2 (isPullbackSquare_snd _)
  · exact (key 1 (chain₂ 0 1 1) (by decide)).trans (Edge.CompStruct.compId_simplex f).symm
  · exact (key 0 (chain₂ 0 0 1) (by decide)).trans (Edge.CompStruct.idComp_simplex f).symm

/-- Pullback squares compose. -/
theorem EdgeSquare.exists_comp [Quasicategory X] {x'' y'' x' y' x y : X _⦋0⦌} {f'' : Edge x'' y''}
    {f' : Edge x' y'} {f : Edge x y} {u' : Edge x'' x'} {v' : Edge y'' y'} {u : Edge x' x}
    {v : Edge y' y}
    {T : EdgeSquare f'' f' u' v'} {S : EdgeSquare f' f u v} (hT : IsPullbackSquare T.lower T.upper)
    (hS : IsPullbackSquare S.lower S.upper) :
    ∃ (u'' : Edge x'' x) (v'' : Edge y'' y) (R : EdgeSquare f'' f u'' v''),
      IsPullbackSquare R.lower R.upper := by
  obtain ⟨z, hz⟩ := T.exists_isMap
  obtain ⟨r, hr⟩ := S.exists_isMap
  have side : ∀ {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y} {u : Edge x' x}
      {v : Edge y' y} {S : EdgeSquare f' f u v} {g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (_ : S.IsMap g),
      g.app _ (unitSquareEdge 0 0 0 1).edge = f'.edge ∧
        g.app _ (unitSquareEdge 1 0 1 1).edge = f.edge := by
    intro x' y' x y f' f u v S g hg
    exact ⟨((unitSquareTriangle 0 1).map g).d₂.symm.trans
        ((congrArg (X.δ 2) hg.1).trans S.lower.d₂),
      ((unitSquareTriangle 1 0).map g).d₀.symm.trans ((congrArg (X.δ 0) hg.2).trans S.upper.d₀)⟩
  obtain ⟨D, hl, hr'⟩ := exists_rectangle z r (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ ((side hz).2.trans ((side hr).1.symm.trans ?_)))
    · refine congrArg (z.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
        fin_cases l <;> rfl
    · refine congrArg (r.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
        fin_cases l <;> rfl)
  let o := stdSimplex.δ 1 ▷ Δ[1] ≫ D
  have ho : IsPullbackMap o := isPullbackMap_outer (hl ▸ hz.isPullbackSquare_iff.1 hT)
    (hr' ▸ hr.isPullbackSquare_iff.1 hS)
  have h₀ : o.app _ (unitSquareEdge 0 0 0 1).edge = f''.edge := by
    refine Eq.trans ?_ (side hz).1
    rw [← hl]
    refine congrArg (D.app _) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have h₁ : o.app _ (unitSquareEdge 1 0 1 1).edge = f.edge := by
    refine Eq.trans ?_ (side hr).2
    rw [← hr']
    refine congrArg (D.app _) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have e₀ := ((unitSquareEdge 0 0 0 1).map o).src_eq.symm.trans
    ((congrArg (X.δ 1) h₀).trans f''.src_eq)
  have e₁ := ((unitSquareEdge 0 0 0 1).map o).tgt_eq.symm.trans
    ((congrArg (X.δ 0) h₀).trans f''.tgt_eq)
  have e₂ := ((unitSquareEdge 1 0 1 1).map o).src_eq.symm.trans
    ((congrArg (X.δ 1) h₁).trans f.src_eq)
  have e₃ := ((unitSquareEdge 1 0 1 1).map o).tgt_eq.symm.trans
    ((congrArg (X.δ 0) h₁).trans f.tgt_eq)
  obtain ⟨R, hR⟩ := exists_edgeSquare (u := ((unitSquareEdge 0 0 1 0).map o).ofEq e₀ e₂)
    (v := ((unitSquareEdge 0 1 1 1).map o).ofEq e₁ e₃) o h₀ h₁ rfl rfl
  exact ⟨_, _, R, hR.isPullbackSquare_iff.2 ho⟩

end ComplementaryLemmas
