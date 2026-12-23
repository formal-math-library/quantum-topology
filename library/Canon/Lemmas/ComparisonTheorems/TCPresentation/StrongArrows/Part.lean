/-
The part of a Γ-object of composite algebras in rows with constant values at the vertices.
-/
import Canon.HigherCat.RowsAmbient

/-!
# The part with strong values at the vertices

Let `Y` be a functor from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces, such as the
`Γ`-object of composite algebras in the rows of a symmetric monoidal `(∞, 1 + m)`-category.  Its
strong part has the same chains of maps, but only those isomorphisms between two chains which at the
vertices of the chains are isomorphisms of the category itself, with identities in the last `m`
directions.  These are the isomorphisms between algebras in a category of strong arrows.

## Main definitions

* `ComparisonTheorems.TCPresentation.constantPart Y k K`: the simplices of the level `K` of `Y⟨k⟩` that
  are constant in the last `m` directions.
* `ComparisonTheorems.TCPresentation.strongPart Y`: the part of `Y` with such values at the vertices.
* `ComparisonTheorems.TCPresentation.strongPart.inclusion Y`: its inclusion into `Y`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat

namespace ComparisonTheorems.TCPresentation

variable {m n : ℕ} (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))

/-- The simplices of the level `K` of `Y⟨k⟩` that are *constant* in the last `m` directions: they
come from a level whose last `m` entries are `0`. -/
def constantPart (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) :
    ((Y.obj k).obj (op K)).Subcomplex where
  obj Δ := {x | ∃ (K' : Fin (n + 1 + m) → SimplexCategory) (g : K ⟶ K')
    (z : ((Y.obj k).obj (op K')).obj Δ), (dropFunctor (n + 1) m).obj K' = zeroIndex m ∧
      ((Y.obj k).map g.op).app Δ z = x}
  map := by
    rintro Δ Δ' f _ ⟨K', g, z, h, rfl⟩
    exact ⟨K', g, _, h, NatTrans.naturality_apply ((Y.obj k).map g.op) f z⟩

/-- The simplices of the level `K` of `Y⟨k⟩` that are constant in the last `m` directions at all
vertices of the direction before these. -/
def strongPart.level (k : SegalGamma) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    ((Y.obj k).obj K).Subcomplex where
  obj Δ := {y | ∀ (K' : Fin (n + 1 + m) → SimplexCategory) (g : K' ⟶ K.unop),
    (takeFunctor (n + 1) m).obj K' (Fin.last n) = ⦋0⦌ →
      ((Y.obj k).map g.op).app Δ y ∈ (constantPart Y k K').obj Δ}
  map f y hy K' g h := Set.mem_of_eq_of_mem
    (NatTrans.naturality_apply ((Y.obj k).map g.op) f y)
    ((constantPart Y k K').map f (hy K' g h))

/-- The maps of `Y⟨k⟩` between its levels keep the simplices with constant values. -/
theorem strongPart.range_index_le (k : SegalGamma)
    {K K' : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ} (h : K ⟶ K') :
    Subcomplex.range ((strongPart.level Y k K).ι ≫ (Y.obj k).map h) ≤ strongPart.level Y k K' := by
  rintro Δ _ ⟨y, rfl⟩ K'' g e
  refine Set.mem_of_eq_of_mem ?_ (y.2 K'' (g ≫ h.unop) e)
  exact (congrArg (fun α => α.app Δ y.1) ((Y.obj k).map_comp h g.op)).symm

/-- The maps that `Y` assigns to the morphisms of `Γ` keep the simplices with constant values. -/
theorem strongPart.range_gamma_le {k k' : SegalGamma} (ψ : k ⟶ k')
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    Subcomplex.range ((strongPart.level Y k K).ι ≫ (Y.map ψ).app K) ≤ strongPart.level Y k' K := by
  rintro Δ _ ⟨y, rfl⟩ K' g e
  obtain ⟨K'', h, z, h₀, hz⟩ := y.2 K' g e
  refine ⟨K'', h, ((Y.map ψ).app _).app Δ z, h₀, ?_⟩
  refine (congrArg (fun α => α.app Δ z) ((Y.map ψ).naturality h.op)).symm.trans ?_
  refine (congrArg (((Y.map ψ).app _).app Δ) hz).trans ?_
  exact congrArg (fun α => α.app Δ y.1) ((Y.map ψ).naturality g.op)

/-- The *strong part* of `Y`: the functor from `Γ` to `(n + 1 + m)`-uple simplicial spaces whose
simplices at the multi-index `(I, [j], l)` are those of `Y` that are constant in the last `m`
directions at all vertices of `[j]`. -/
def strongPart : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m) where
  obj k :=
    { obj := fun K => (strongPart.level Y k K : SSet.{u})
      map := fun h => Subcomplex.lift _ (strongPart.range_index_le Y k h)
      map_id := fun K => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((Y.obj k).map_id K))
      map_comp := fun h h' => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((Y.obj k).map_comp h h')) }
  map ψ :=
    { app := fun K => Subcomplex.lift _ (strongPart.range_gamma_le Y ψ K)
      naturality := fun K K' h => by
        ext Δ s
        exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((Y.map ψ).naturality h)) }
  map_id k := by
    ext K Δ s
    exact Subtype.ext (congrArg (fun α => (α.app K).app Δ s.1) (Y.map_id k))
  map_comp ψ ψ' := by
    ext K Δ s
    exact Subtype.ext (congrArg (fun α => (α.app K).app Δ s.1) (Y.map_comp ψ ψ'))

/-- The inclusion of the strong part. -/
def strongPart.inclusion : strongPart Y ⟶ Y where
  app k :=
    { app := fun K => (strongPart.level Y k K).ι
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end ComparisonTheorems.TCPresentation
