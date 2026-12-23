import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The fat slice over a diagram

For a map of simplicial sets `t : Y ⟶ W`, the fat slice `W // t` is the simplicial set whose
`n`-simplices are the maps `Δ[n] ◇ Y ⟶ W` restricting to `t` on `Y`, where `X ◇ Y` is the
pushout `X ⊔_{X × Y × {0}} (X × Y × Δ[1]) ⊔_{X × Y × {1}} Y`.  Such a map amounts to a map
`G : (Δ[n] ⊗ Y) ⊗ Δ[1] ⟶ W` together with a map `v : Δ[n] ⟶ W` such that `G` is
`v ∘ pr_{Δ[n]}` on `Δ[n] × Y × {0}` and `t ∘ pr_Y` on `Δ[n] × Y × {1}`; simplices are stored
in this form.  The fat slice comes with a projection to `W`, sending `(G, v)` to `v`.

For `Y = Δ[0]` and `t` the map of a vertex `x` this is the fat slice of `W` over `x`: its
vertices over a vertex `y` are the edges from `y` to `x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Y W : SSet.{u}}

/-- The fat slice `W // t` of `W` over a diagram `t : Y ⟶ W`.  An `n`-simplex is a pair
`(G, v)` of a map `G : (Δ[n] ⊗ Y) ⊗ Δ[1] ⟶ W` and a map `v : Δ[n] ⟶ W` such that `G`
restricts to `v ∘ pr_{Δ[n]}` over the vertex `0` of `Δ[1]` and to `t ∘ pr_Y` over the vertex
`1`; this is the same as a map out of `Δ[n] ◇ Y` which is `t` on `Y`.  Simplicial operators
act by precomposition on the `Δ[n]` factor.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.160.
See more: Lurie, Kerodon, Definition 4.6.4.1, Remark 4.6.4.9 (tags 01KF, 01KN); Lurie, Higher Topos
Theory, arXiv:math/0608040, 4.2.1 -/
noncomputable def altSliceOver (t : Y ⟶ W) : SSet.{u} where
  obj n := { Gv : ((stdSimplex.obj n.unop ⊗ Y) ⊗ Δ[1] ⟶ W) × (stdSimplex.obj n.unop ⟶ W) //
    ι₀ ≫ Gv.1 = fst _ Y ≫ Gv.2 ∧ ι₁ ≫ Gv.1 = snd _ Y ≫ t }
  map φ := ↾fun Gv ↦ ⟨⟨((stdSimplex.map φ.unop ▷ Y) ▷ Δ[1]) ≫ Gv.1.1,
      stdSimplex.map φ.unop ≫ Gv.1.2⟩, by
    obtain ⟨⟨G, v⟩, h₀, h₁⟩ := Gv
    dsimp at h₀ h₁ ⊢
    constructor
    · rw [ι₀_comp_assoc, h₀]; rfl
    · rw [ι₁_comp_assoc, h₁]; rfl⟩
  map_id n := by
    have h : stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((stdSimplex.map (𝟙 _) ▷ Y) ▷ Δ[1]) ≫ x.1.1 = x.1.1
      rw [h, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
    · change stdSimplex.map (𝟙 _) ≫ x.1.2 = x.1.2
      rw [h, Category.id_comp]
  map_comp f g := by
    have h : stdSimplex.{u}.map (g.unop ≫ f.unop) = stdSimplex.map g.unop ≫ stdSimplex.map f.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((stdSimplex.map (g.unop ≫ f.unop) ▷ Y) ▷ Δ[1]) ≫ x.1.1 =
        ((stdSimplex.map g.unop ▷ Y) ▷ Δ[1]) ≫ ((stdSimplex.map f.unop ▷ Y) ▷ Δ[1]) ≫ x.1.1
      rw [h, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
        Category.assoc]
    · change stdSimplex.map (g.unop ≫ f.unop) ≫ x.1.2 =
        stdSimplex.map g.unop ≫ stdSimplex.map f.unop ≫ x.1.2
      rw [h, Category.assoc]

namespace altSliceOver

/-- The projection from the fat slice over `t` to the ambient simplicial set: a simplex
`(G, v)` with `v : Δ[n] ⟶ W` goes to the `n`-simplex of `W` that `v` classifies. -/
noncomputable def forget (t : Y ⟶ W) : altSliceOver t ⟶ W where
  app n := ↾fun s ↦ yonedaEquiv s.1.2
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change yonedaEquiv (stdSimplex.map φ.unop ≫ s.1.2) = W.map φ (yonedaEquiv s.1.2)
    exact (yonedaEquiv_naturality φ.unop s.1.2).symm

end altSliceOver

end InfinityCat
