import Canon.HigherFusion.Ribbon.Proofs.ParamElements

/-!
# Elements along maps of diagrams of sets

A map of diagrams of sets on cells carries elements over simplices of parameters to such elements,
and the restriction of a pseudosection along it reads them as the pseudosection reads the images.

## Main definitions

* `HigherFusion.ParamElement.mapAlong`: the image of an element.

## Main results

* `HigherFusion.PseudoSection.edge_precomp`: the isomorphisms between vertices of a restriction.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

variable {P Q : BoxCellᵒᵖ ⥤ Type} {e : BoxCell} (α : Q ⟶ P)

namespace ParamElement

/-- The image of an element. -/
abbrev mapAlong (a : ParamElement e Q) : ParamElement e P :=
  ⟨a.dim, a.param, α.app _ a.element⟩

/-- The image of an arrow of elements. -/
abbrev mapAlongHom {a b : ParamElement e Q} (f : a ⟶ b) : a.mapAlong α ⟶ b.mapAlong α :=
  ⟨f.reparam, f.param_eq, (NatTrans.naturality_apply α _ a.element).symm.trans
    (congrArg (α.app (op (e.param b.param))) f.element_eq)⟩

/-- The vertices of an image are the images of the vertices. -/
theorem mapAlong_vertex (a : ParamElement e Q) (i : Fin (a.dim + 1)) :
    (a.mapAlong α).vertex i = (a.vertex i).mapAlong α :=
  congrArg (fun q => (⟨0, OrderHom.const (Fin 1) (a.param i), q⟩ : ParamElement e P))
    (NatTrans.naturality_apply α _ a.element).symm

end ParamElement

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M))

/-- A restriction reads elements as the pseudosection reads their images. -/
theorem read_precomp {a b : ParamElement e Q} (f : a ⟶ b) :
    ((precomp α).obj φ).read.map f = φ.read.map (ParamElement.mapAlongHom α f) := by
  have key : ∀ (q : Q.obj (op (e.param b.param)))
      (hq : Q.map (paramOp a.param b.param f.reparam f.param_eq).op a.element = q),
      ((precomp α).obj φ).paramHom f.reparam f.param_eq a.element ≫ eqToHom (congrArg _ hq) =
        φ.paramHom f.reparam f.param_eq (α.app _ a.element) ≫
          eqToHom (congrArg (φ.paramVal b.param)
            ((NatTrans.naturality_apply α _ a.element).symm.trans (congrArg (α.app _) hq))) := by
    rintro q rfl
    exact (Category.comp_id _).trans (Category.assoc _ _ _).symm
  exact key _ f.element_eq

/-- A quotient of two arrows with ends named up to equalities. -/
theorem inv_comp_eqToHom {C : Type*} [Category C] {x y z y' z' : C} {s : x ⟶ y} {t : x ⟶ z}
    {s' : x ⟶ y'} {t' : x ⟶ z'} [IsIso s] [IsIso s'] (p : y = y') (q : z = z')
    (hs : s' = s ≫ eqToHom p) (ht : t' = t ≫ eqToHom q) :
    inv s' ≫ t' = eqToHom p.symm ≫ (inv s ≫ t) ≫ eqToHom q := by
  subst p q hs ht
  simp

/-- **The isomorphisms between vertices of a restriction are those of the images.** -/
theorem edge_precomp (a : ParamElement e Q) (i j : Fin (a.dim + 1)) :
    Conjugate (((precomp α).obj φ).edge a i j).hom (φ.edge (a.mapAlong α) i j).hom := by
  have h : ∀ k, ((precomp α).obj φ).read.map (a.vertexHom k) =
      φ.read.map ((a.mapAlong α).vertexHom k) ≫
        eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex α a k)) := fun k => by
    rw [read_precomp, ← eqToHom_map φ.read (ParamElement.mapAlong_vertex α a k),
      ← φ.read.map_comp]
    congr 1
  refine ⟨congrArg φ.read.obj (ParamElement.mapAlong_vertex α a i).symm,
    congrArg φ.read.obj (ParamElement.mapAlong_vertex α a j), ?_⟩
  exact @inv_comp_eqToHom _ _ _ _ _ _ _ (φ.read.map ((a.mapAlong α).vertexHom i))
    (φ.read.map ((a.mapAlong α).vertexHom j)) (((precomp α).obj φ).read.map (a.vertexHom i))
    (((precomp α).obj φ).read.map (a.vertexHom j)) (φ.isIso_read_map _)
    (((precomp α).obj φ).isIso_read_map _)
    (congrArg φ.read.obj (ParamElement.mapAlong_vertex α a i))
    (congrArg φ.read.obj (ParamElement.mapAlong_vertex α a j)) (h i) (h j)

end PseudoSection

end HigherFusion

end
