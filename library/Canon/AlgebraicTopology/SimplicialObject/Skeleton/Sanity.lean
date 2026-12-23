import Canon.AlgebraicTopology.SimplicialObject.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

universe u

open CategoryTheory Opposite Simplicial SimplexCategory.Truncated SimplicialObject

namespace SkeletonSanity

/-- The map of `0`-truncated simplicial sets `tr₀ Δ[1] ⟶ tr₀ Δ[1]` that exchanges the
two vertices. -/
noncomputable def swap : (SSet.truncation.{u} 0).obj Δ[1] ⟶ (SSet.truncation 0).obj Δ[1] where
  app d := TypeCat.ofHom fun v => SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const _ ⦋1⦌ (Fin.rev ((SSet.stdSimplex.objEquiv v).toOrderHom 0)))
  naturality d d' φ := by
    ext v
    apply SSet.stdSimplex.objEquiv.injective
    have h0 : φ.unop.hom.toOrderHom 0 = 0 :=
      Fin.ext (by have := d.unop.property; simp at this ⊢; omega)
    ext j : 3
    change Fin.rev ((φ.unop.hom ≫ SSet.stdSimplex.objEquiv v).toOrderHom 0) =
      Fin.rev ((SSet.stdSimplex.objEquiv v).toOrderHom 0)
    rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, h0]

/-- No map of simplicial sets `Δ[1] ⟶ Δ[1]` exchanges the two vertices: its `0`-truncation is never
`swap`. -/
theorem not_truncation_map_eq_swap (g : Δ[1] ⟶ Δ[1]) : (SSet.truncation.{u} 0).map g ≠ swap := by
  intro hg
  have h : ∀ v : Δ[1] _⦋0⦌, (g.app _ v) 0 = Fin.rev (v 0) := fun v => by
    have := congr_arg (fun f : (SSet.truncation.{u} 0).obj Δ[1] ⟶ (SSet.truncation 0).obj Δ[1] =>
      f.app (op ⦋0⦌₀) v) hg
    exact congr_arg (fun w : Δ[1] _⦋0⦌ => w 0) this
  let x : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have key : ∀ i : Fin 2, (g.app _ x) i = Fin.rev i := fun i => by
    have := h (Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op x)
    rw [NatTrans.naturality_apply] at this
    exact this
  have hm := SSet.stdSimplex.monotone_apply (g.app _ x) (show (0 : Fin 2) ≤ 1 by decide)
  simp only [key] at hm
  exact absurd hm (by decide)

/-- Characterisation: the counit `skₙ X ⟶ X` of the `n`-skeleton comonad is a bijection on
`k`-simplices for every `k ≤ n`. -/
theorem skComonad_ε_app_isIso_of_le (n k : ℕ) (hk : k ≤ n) (X : SSet.{u}) :
    IsIso (((skComonad n).ε.app X).app (op ⦋k⦌)) := by
  let adj := skAdj (C := Type u) n
  have : IsIso ((truncation n).map (adj.counit.app X)) := by
    rw [IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components X)]
    infer_instance
  exact (inferInstance : IsIso (((truncation n).map (adj.counit.app X)).app (op ⦋k, hk⦌ₙ)))

/-- Non-instance: `sk₀ Δ[1] ⟶ Δ[1]` is not an isomorphism. The `0`-skeleton of `Δ[1]` is its two
vertices, without the edge joining them. -/
theorem skComonad_zero_ε_stdSimplex_one_not_isIso :
    ¬ IsIso ((skComonad (C := Type u) 0).ε.app Δ[1]) := by
  intro hε
  let adj := skAdj (C := Type u) 0
  have hε' : IsIso (adj.counit.app Δ[1]) := hε
  apply not_truncation_map_eq_swap (inv (adj.counit.app Δ[1]) ≫ (adj.homEquiv _ _).symm swap)
  have hu : (truncation 0).map (inv (adj.counit.app Δ[1])) = adj.unit.app _ := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_inv_hom_id (adj.right_triangle_components Δ[1])
  rw [Functor.map_comp, hu]
  exact (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply swap)

/-- Characterisation: the unit `X ⟶ coskₙ X` of the `n`-coskeleton monad is a bijection on
`k`-simplices for every `k ≤ n`. -/
theorem coskMonad_η_app_isIso_of_le (n k : ℕ) (hk : k ≤ n) (X : SSet.{u}) :
    IsIso (((coskMonad n).η.app X).app (op ⦋k⦌)) := by
  let adj := coskAdj (C := Type u) n
  have : IsIso ((truncation n).map (adj.unit.app X)) := by
    rw [IsIso.eq_inv_of_inv_hom_id (adj.left_triangle_components X)]
    infer_instance
  exact (inferInstance : IsIso (((truncation n).map (adj.unit.app X)).app (op ⦋k, hk⦌ₙ)))

/-- Non-instance: `Δ[1] ⟶ cosk₀ Δ[1]` is not an isomorphism. `cosk₀ Δ[1]` has an edge for every
ordered pair of vertices, including the edge from `1` to `0`. -/
theorem coskMonad_zero_η_stdSimplex_one_not_isIso :
    ¬ IsIso ((coskMonad (C := Type u) 0).η.app Δ[1]) := by
  intro hη
  let adj := coskAdj (C := Type u) 0
  have hη' : IsIso (adj.unit.app Δ[1]) := hη
  apply not_truncation_map_eq_swap (adj.homEquiv _ _ swap ≫ inv (adj.unit.app Δ[1]))
  have hc : (truncation 0).map (inv (adj.unit.app Δ[1])) = adj.counit.app _ := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (adj.left_triangle_components Δ[1])
  rw [Functor.map_comp, hc, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

end SkeletonSanity
