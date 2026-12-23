import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The alternative slice under a diagram

For a map of simplicial sets `p : K ⟶ C`, the alternative slice `C^{p/}` is the simplicial
set whose `n`-simplices are the maps `K ◇ Δ[n] ⟶ C` restricting to `p` on `K`, where
`K ◇ L` is the pushout `K ⊔_{K × L × {0}} (K × L × Δ[1]) ⊔_{K × L × {1}} L`.  Such a map
amounts to a map `G : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ C` together with a map `v : Δ[n] ⟶ C` such that
`G` is `p ∘ pr_K` on `K × Δ[n] × {0}` and `v ∘ pr_{Δ[n]}` on `K × Δ[n] × {1}`; simplices
are stored in this form.  The slice comes with a projection to `C`, sending `(G, v)` to `v`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K C : SSet.{u}}

/-- The alternative slice `C^{p/}` of `C` under a diagram `p : K ⟶ C`.  An `n`-simplex is a
pair `(G, v)` of a map `G : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ C` and a map `v : Δ[n] ⟶ C` such that `G`
restricts to `p ∘ pr_K` over the vertex `0` of `Δ[1]` and to `v ∘ pr_{Δ[n]}` over the vertex
`1`; this is the same as a map out of the alternative join `K ◇ Δ[n]` which is `p` on `K`.
Simplicial operators act by precomposition on the `Δ[n]` factor.

See more: lurie-htt p.259 ; lurie-htt p.257 ; ayala-francis-factorization-homology p.8 -/
noncomputable def altSlice (p : K ⟶ C) : SSet.{u} where
  obj n := { Gv : ((K ⊗ stdSimplex.obj n.unop) ⊗ Δ[1] ⟶ C) × (stdSimplex.obj n.unop ⟶ C) //
    ι₀ ≫ Gv.1 = fst K _ ≫ p ∧ ι₁ ≫ Gv.1 = snd K _ ≫ Gv.2 }
  map φ := ↾fun Gv ↦ ⟨⟨((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ Gv.1.1,
      stdSimplex.map φ.unop ≫ Gv.1.2⟩, by
    obtain ⟨⟨G, v⟩, h₀, h₁⟩ := Gv
    dsimp at h₀ h₁ ⊢
    constructor
    · rw [ι₀_comp_assoc, h₀]; rfl
    · rw [ι₁_comp_assoc, h₁]; rfl⟩
  map_id n := by
    have h : stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((K ◁ stdSimplex.map (𝟙 _)) ▷ Δ[1]) ≫ x.1.1 = x.1.1
      rw [h, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
    · change stdSimplex.map (𝟙 _) ≫ x.1.2 = x.1.2
      rw [h, Category.id_comp]
  map_comp f g := by
    have h : stdSimplex.{u}.map (g.unop ≫ f.unop) = stdSimplex.map g.unop ≫ stdSimplex.map f.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((K ◁ stdSimplex.map (g.unop ≫ f.unop)) ▷ Δ[1]) ≫ x.1.1 =
        ((K ◁ stdSimplex.map g.unop) ▷ Δ[1]) ≫ ((K ◁ stdSimplex.map f.unop) ▷ Δ[1]) ≫ x.1.1
      rw [h, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
        Category.assoc]
    · change stdSimplex.map (g.unop ≫ f.unop) ≫ x.1.2 =
        stdSimplex.map g.unop ≫ stdSimplex.map f.unop ≫ x.1.2
      rw [h, Category.assoc]

namespace altSlice

/-- The projection from the slice under `p` to the ambient simplicial set: a simplex `(G, v)`
with `v : Δ[n] ⟶ C` goes to the `n`-simplex of `C` that `v` classifies. -/
noncomputable def forget (p : K ⟶ C) : altSlice p ⟶ C where
  app n := ↾fun s ↦ yonedaEquiv s.1.2
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change yonedaEquiv (stdSimplex.map φ.unop ≫ s.1.2) = C.map φ (yonedaEquiv s.1.2)
    exact (yonedaEquiv_naturality φ.unop s.1.2).symm

end altSlice

end InfinityCat
