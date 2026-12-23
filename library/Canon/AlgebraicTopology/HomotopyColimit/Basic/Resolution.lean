import Canon.AlgebraicTopology.HomotopyColimit.Basic

universe w u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial TypeCat

namespace CategoryTheory

namespace CategoryOn

variable {S : Type u}

/-- The simplicial set of morphisms `Ĩ(s, t)` of a simplicial category `Ĩ` with object set `S`
(a simplicial object in `Cat(S)`): in degree `k` it is `Ĩ_k(s, t)`.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered.
Catalogue: ht-def-resolution-of-a-category. -/
def homSSet (I : SimplicialObject (CategoryOn.{w} S)) (s t : S) : SSet.{w} where
  obj k := @Quiver.Hom (I.obj k).Obj _ s t
  map θ := ↾(CategoryOn.Hom.map (I.map θ))
  map_id k := by ext f; rw [I.map_id]; rfl
  map_comp θ θ' := by ext f; rw [I.map_comp]; rfl

/-- The map of morphism simplicial sets `Ĩ(s, t) → J(s, t)` induced by a map of simplicial
categories with object set `S`.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered.
Catalogue: ht-def-resolution-of-a-category. -/
def homSSetMap {I J : SimplicialObject (CategoryOn.{w} S)} (π : I ⟶ J) (s t : S) :
    homSSet I s t ⟶ homSSet J s t where
  app k := ↾(CategoryOn.Hom.map (π.app k))
  naturality _ _ θ := by
    ext f; exact congrArg (fun F : CategoryOn.Hom _ _ ↦ F.map f) (π.naturality θ)

/-- The forgetful functor `Cat(S) ⥤ Cat`: `C ↦ C.Obj`, and a morphism of `Cat(S)` is the
identity-on-objects functor it describes. A simplicial category with object set `S` (a simplicial
object in `Cat(S)`) becomes a simplicial object in `Cat` by composing with it.
See more: Dugger, A primer on homotopy colimits, p. 73, unnumbered.
Catalogue: ht-def-homotopy-colimit-2. -/
def toCat : CategoryOn.{w} S ⥤ Cat.{w, u} where
  obj C := Cat.of C.Obj
  map F := Functor.toCatHom
    { obj := id
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryOn

end CategoryTheory

namespace SSet

/-- A simplicial diagram `X : I → sSet` over a simplicial category `I` with object set `S` (a
simplicial object in `Cat(S)`, Dugger's encoding), encoded by its levelwise categories of
elements: `π_k : E_k → I_k` is a discrete opfibration, with fibre `X(i)_k` over `i`.
See more: Dugger, A primer on homotopy colimits, p. 73, unnumbered.
Catalogue: ht-def-homotopy-colimit-2. -/
structure SimplicialDiagram {S : Type u} (I : SimplicialObject (CategoryOn.{u} S)) where
  /-- The simplicial category of elements `E`, `E_k = ∫_{I_k} X(-)_k`. -/
  elements : SimplicialObject Cat.{u, u}
  /-- The projection `E → I`. -/
  proj : elements ⟶ I ⋙ CategoryOn.toCat
  /-- Each `π_k` is a discrete opfibration: a morphism `π_k(e) ⟶ j` of `I_k` has exactly one lift
  `e ⟶ e'` with `π_k(e') = j`. -/
  lift_unique (k : SimplexCategoryᵒᵖ) (e : elements.obj k) {j : S}
    (f : (proj.app k).toFunctor.obj e ⟶ (show (I.obj k).Obj from j)) :
    ∃! p : Σ e' : elements.obj k, e ⟶ e',
      ∃ h : (proj.app k).toFunctor.obj p.1 = j, (proj.app k).toFunctor.map p.2 ≫ eqToHom h = f

/-- The simplicial replacement `[n] ↦ srep_n`, with outer index the bar degree `n`:
`(srep.obj (op ⦋n⦌)).obj (op ⦋k⦌) = ⊔_{i₀,…,iₙ} I(i₁,i₀)_k × ⋯ × I(iₙ,iₙ₋₁)_k × X(iₙ)_k`, the
`n`-simplices of the nerve of `E_kᵒᵖ` (`E_k` the category of elements in internal degree `k`).
See more: Dugger, A primer on homotopy colimits, p. 73, unnumbered.
Catalogue: ht-def-homotopy-colimit-2. -/
def SimplicialDiagram.simplicialReplacement {S : Type u} {I : SimplicialObject (CategoryOn.{u} S)}
    (X : SimplicialDiagram I) : SimplicialObject SSet.{u} :=
  (X.elements ⋙ Cat.opFunctor ⋙ nerveFunctor).flip

/-- The homotopy colimit of a simplicial diagram: the realization `∫^n srep_n × Δ[n]` of its
simplicial replacement, glued along the bar degree `n`.
See more: Dugger, A primer on homotopy colimits, p. 73, unnumbered.
Catalogue: ht-def-homotopy-colimit-2. -/
noncomputable def SimplicialDiagram.hocolim {S : Type u} {I : SimplicialObject (CategoryOn.{u} S)}
    (X : SimplicialDiagram I) : SSet.{u} :=
  realizationH X.simplicialReplacement

end SSet

/-- A resolution of a small category `I`: a simplicial category `Ĩ` with object set `Ob I` (a
simplicial object in `Cat(Ob I)`) with a map `Ĩ → I` to `I` with discrete hom simplicial sets, each
`Ĩ(i, j) → I(i, j)` a weak equivalence.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered.
Catalogue: ht-def-resolution-of-a-category. -/
structure CategoryTheory.Resolution (I : Type u) [SmallCategory I] where
  /-- The simplicial category `Ĩ`. -/
  cat : SimplicialObject (CategoryOn.{u} I)
  /-- The map `Ĩ → I`. -/
  π : cat ⟶ (SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory I›)
  isWeakEquivalence (i j : I) : SSet.IsWeakEquivalence (CategoryOn.homSSetMap π i j)
