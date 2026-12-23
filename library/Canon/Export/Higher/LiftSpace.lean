import Canon.InfinityCat.Cofinal

/-!
# Spaces of lifts

For `p : S ⟶ T` and `q : X ⟶ T` the simplicial set of maps `S ⟶ X` over `T`, and restriction
along a map into `S`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Export

variable {S' S T X : SSet.{u}}

/-- The simplicial set `Map_T(S, X)` of lifts of `p : S ⟶ T` along `q : X ⟶ T`: an `n`-simplex
is a map `S ⊗ Δ[n] ⟶ X` over `T`.  It is the fibre over `p` of `X^S ⟶ T^S`, in particular
its vertices are the maps `h : S ⟶ X` with `h ≫ q = p`.

See more: lurie-htt p.241 -/
noncomputable def liftSpace (p : S ⟶ T) (q : X ⟶ T) : SSet.{u} :=
  InfinityCat.mapOver p q

/-- Restriction `Map_T(S, X) ⟶ Map_T(S', X)` of lifts along `v : S' ⟶ S`, given by
precomposition with `v`.

See more: lurie-htt p.241 -/
noncomputable def liftSpace.restrict (v : S' ⟶ S) (p : S ⟶ T) (q : X ⟶ T) :
    liftSpace p q ⟶ liftSpace (v ≫ p) q where
  app _ := ↾fun h ↦ ⟨(v ▷ _) ≫ h.1, by
    rw [Category.assoc, h.2]; rfl⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (v ▷ _) ≫ (S ◁ SSet.stdSimplex.map φ.unop) ≫ x.1 =
      (S' ◁ SSet.stdSimplex.map φ.unop) ≫ (v ▷ _) ≫ x.1
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]

end Export
