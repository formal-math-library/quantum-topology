import Canon.HigherCat.SegalHorizontalComposition

/-!
# Tests of the associator of horizontal composition

The associator is given on tetrahedra by their four faces and is determined by this.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

namespace SegalHorizontalCompositionSanity

/-- The components of the isomorphism of two bracketings, for named components of the four
given ones. -/
theorem bracketIso_app {D A B C E F G : Type*} [Category D] [Category A] [Category B]
    [Category C] [Category E] [Category F] [Category G] {P₁ : A × B ⥤ E} {Q₁ : E × C ⥤ G}
    {P₂ : B × C ⥤ F} {Q₂ : A × F ⥤ G} {a : D ⥤ A} {b : D ⥤ B} {c : D ⥤ C} {e : D ⥤ E}
    {f : D ⥤ F} {g : D ⥤ G} (α : e ≅ a.prod' b ⋙ P₁) (β : g ≅ e.prod' c ⋙ Q₁)
    (γ : g ≅ a.prod' f ⋙ Q₂) (δ : f ≅ b.prod' c ⋙ P₂) (q : D)
    {α' : e.obj q ≅ P₁.obj (a.obj q, b.obj q)} {β' : g.obj q ≅ Q₁.obj (e.obj q, c.obj q)}
    {γ' : g.obj q ≅ Q₂.obj (a.obj q, f.obj q)} {δ' : f.obj q ≅ P₂.obj (b.obj q, c.obj q)}
    (hα : α.app q = α') (hβ : β.app q = β') (hγ : γ.app q = γ') (hδ : δ.app q = δ') :
    (bracketIso α β γ δ).hom.app q =
      Q₁.map ((α'.inv, 𝟙 (c.obj q)) : (_, _) ⟶ (_, _)) ≫ β'.inv ≫ γ'.hom ≫
        Q₂.map ((𝟙 (a.obj q), δ'.hom) : (_, _) ⟶ (_, _)) := by
  subst hα hβ hγ hδ
  rfl

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The associator is a natural isomorphism from `(f g) h` to `f (g h)`. -/
theorem associator_app_type {w x y z : X.Obj} (f : ArrowCat X w x) (g : ArrowCat X x y)
    (h : ArrowCat X y z) :
    Nonempty ((horizontalComp hX w y z).obj ((horizontalComp hX w x y).obj (f, g), h) ≅
      (horizontalComp hX w x z).obj (f, (horizontalComp hX x y z).obj (g, h))) :=
  ⟨(associatorNatIso hX w x y z).app ((f, g), h)⟩

/-- At the three edges of a tetrahedron the associator is given by the cells of the four
faces. -/
theorem associator_faces {w x y z : X.Obj} (q : FibreCat X ![w, x, y, z]) :
    (associatorNatIso hX w x y z).hom.app ((X.threeEdges w x y z).obj q) =
      (horizontalComp hX w y z).map
        (((compCell (x := w) (y := x) (z := y) hX
            ((X.triangleFunctor ![w, x, y, z] 0 1 2 (by decide) (by decide)).obj q)
            (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 2 _ _) q)
            (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 2 _ _) q)
            (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 2 _ _) q)).inv,
          𝟙 ((X.edgeFunctor ![w, x, y, z] 2 3 (by decide)).obj q)) : (_, _) ⟶ (_, _)) ≫
      (compCell (x := w) (y := y) (z := z) hX
          ((X.triangleFunctor ![w, x, y, z] 0 2 3 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 2 3 _ _) q)).inv ≫
      (compCell (x := w) (y := x) (z := z) hX
          ((X.triangleFunctor ![w, x, y, z] 0 1 3 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 3 _ _) q)).hom ≫
      (horizontalComp hX w x z).map
        ((𝟙 ((X.edgeFunctor ![w, x, y, z] 0 1 (by decide)).obj q),
          (compCell (x := x) (y := y) (z := z) hX
            ((X.triangleFunctor ![w, x, y, z] 1 2 3 (by decide) (by decide)).obj q)
            (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 1 2 3 _ _) q)
            (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 1 2 3 _ _) q)
            (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 1 2 3 _ _) q)).hom) :
          (_, _) ⟶ (_, _)) := by
  have := isEquivalence_threeEdges hX w x y z
  refine (congrArg (fun η => η.app q) (((Functor.whiskeringLeft _ _ _).obj
    (X.threeEdges w x y z)).map_preimage (tetrahedronIso hX w x y z).hom)).trans ?_
  delta tetrahedronIso
  exact bracketIso_app _ _ _ _ q (cellNatIso_app hX _ _ _ _ q) (cellNatIso_app hX _ _ _ _ q)
    (cellNatIso_app hX _ _ _ _ q) (cellNatIso_app hX _ _ _ _ q)

/-- A natural isomorphism agreeing with the associator on the edges of every tetrahedron is the
associator. -/
theorem associator_unique {w x y z : X.Obj} (α : compLeft hX w x y z ≅ compRight hX w x y z)
    (h : ∀ q : FibreCat X ![w, x, y, z], α.hom.app ((X.threeEdges w x y z).obj q) =
      (associatorNatIso hX w x y z).hom.app ((X.threeEdges w x y z).obj q)) :
    α = associatorNatIso hX w x y z := by
  have := isEquivalence_threeEdges hX w x y z
  exact Iso.ext (((Functor.whiskeringLeft _ _ _).obj (X.threeEdges w x y z)).map_injective
    (NatTrans.ext (funext h)))

end SegalHorizontalCompositionSanity

end HigherCat
