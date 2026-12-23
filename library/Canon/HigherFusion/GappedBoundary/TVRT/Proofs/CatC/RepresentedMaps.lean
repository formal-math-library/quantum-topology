/-
Maps of represented displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cells
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Represented

/-!
# Maps of represented displayed categories

A map between strings with the same vertices gives a displayed functor between the displayed
categories that they represent, in the other direction and the identity over the vertices.

## Main definitions

* `FurtherProofs.CatC.Skeleton.Hom`: maps of strings, given by their edges.
* `FurtherProofs.CatC.Skeleton.representedMap`: the displayed functor.
* `FurtherProofs.CatC.Skeleton.restrictFunctor`: restriction of strings.
-/

open CategoryTheory HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC.Skeleton

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}
  {P P' : Type} [Preorder P] [Preorder P']

/-- Maps of edges over the identities of the vertices. -/
@[ext]
structure Hom (x y : Skeleton Q m P) : Type where
  /-- The maps of edges. -/
  edge : ∀ {i j : P} (h : i ≤ j), x.edge h ⟶ y.edge h
  pt_eq : ∀ i, x.pt i = y.pt i
  edge_refl : ∀ i, edge (le_refl i) = eqToHom ((x.edge_refl i).trans
    ((congrArg one.obj (pt_eq i)).trans (y.edge_refl i).symm))
  map_edge : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (x.triangle h h').map (y.triangle h h') (edge h) (edge h') = edge (h.trans h')

instance : Category (Skeleton Q m P) where
  Hom := Hom
  id x :=
    { edge := fun h => 𝟙 (x.edge h)
      pt_eq := fun _ => rfl
      edge_refl := fun _ => rfl
      map_edge := fun _ _ => Triangle.map_self }
  comp φ ψ :=
    { edge := fun h => φ.edge h ≫ ψ.edge h
      pt_eq := fun i => (φ.pt_eq i).trans (ψ.pt_eq i)
      edge_refl := fun i => by rw [φ.edge_refl, ψ.edge_refl, eqToHom_trans]
      map_edge := fun h h' => by rw [← Triangle.map_comp, φ.map_edge, ψ.map_edge] }

variable (b : ∀ k, Simplices Q 0 k) (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))
  {x y z : Skeleton Q m P}

/-- A map of strings gives a displayed functor in the other direction. -/
def representedMap (φ : x ⟶ y) : y.represented b sc ⟶ x.represented b sc where
  obj {i k r} u := ⟨u.1, u.2.1, u.2.2.trans (congrArg (Images.push r).obj (φ.pt_eq i).symm)⟩
  map {i j h k l r g u w} a := (Images.push g).map (compMap u.1 ((Images.push r).map (φ.edge h))
    (u.2.2.trans (congrArg (Images.push r).obj ((φ.pt_eq i).symm.trans (x.vertex_zero h).symm)))
      (y.vertex_eq_zero h u.2.2)) ≫ a
  map_id {i k r} u := by
    have e := congrArg (Images.push r).map (φ.edge_refl i)
    rw [eqToHom_map] at e
    exact (congrArg (fun t => compMap u.1 t _ _ ≫ unitor _ _ _) e).trans
      (compMap_unitor u.2.2 _ _ _ _ _ _)
  map_comp {i j l h h' k k' k'' r g g' u v w} a b := by
    have e : (x.pushTriangle r h h').map (y.pushTriangle r h h') ((Images.push r).map (φ.edge h))
        ((Images.push r).map (φ.edge h')) = (Images.push r).map (φ.edge (h.trans h')) := by
      have := congrArg (Images.push r).map (φ.map_edge h h')
      rwa [← Triangle.push_map, Triangle.push_ofEq, Triangle.push_ofEq] at this
    have e' := compMap_extend (x.pushTriangle r h h') (x.vertex_eq_zero h (u.2.2.trans
      (congrArg (Images.push r).obj (φ.pt_eq i).symm))) g (y.pushTriangle r h h')
        (y.vertex_eq_zero h u.2.2) _ _ _ e a (x.vertex_eq_zero (r := r ≫ g) h' (v.2.2.trans
          (congrArg (Images.push (r ≫ g)).obj (φ.pt_eq j).symm)))
            (y.vertex_eq_zero (r := r ≫ g) h' v.2.2)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b)
      (((Images.push g').map_comp _ _).symm.trans ((congrArg (Images.push g').map e').trans
        ((Images.push g').map_comp _ _)))).trans (Category.assoc _ _ _))

theorem representedMap_id (x : Skeleton Q m P) : representedMap b sc (𝟙 x) = 𝟙 _ :=
  Displayed.Map.ext rfl (heq_of_eq (by
    funext i j h k l r g u w a
    refine (congrArg (fun t => (Images.push g).map (compMap u.1 t _ _) ≫ a)
      ((Images.push r).map_id (x.edge h))).trans ?_
    refine (congrArg (fun t => (Images.push g).map t ≫ a) (compMap_id _ _)).trans ?_
    exact (congrArg (· ≫ a) ((Images.push g).map_id _)).trans (Category.id_comp a)))

theorem representedMap_comp (φ : x ⟶ y) (ψ : y ⟶ z) :
    representedMap b sc (φ ≫ ψ) = representedMap b sc ψ ≫ representedMap b sc φ :=
  Displayed.Map.ext rfl (heq_of_eq (by
    funext i j h k l r g u w a
    refine (congrArg (fun t => (Images.push g).map (compMap u.1 t _ _) ≫ a)
      ((Images.push r).map_comp (φ.edge h) (ψ.edge h))).trans ?_
    have e := y.vertex_eq_zero h (u.2.2.trans (congrArg (Images.push r).obj (ψ.pt_eq i).symm))
    refine (congrArg (fun t => (Images.push g).map t ≫ a) (compMap_comp _ _ _ _ e _).symm).trans ?_
    exact (congrArg (· ≫ a) ((Images.push g).map_comp _ _)).trans (Category.assoc _ _ _)))

/-- Restriction of maps of strings. -/
def restrictFunctor (f : m ⟶ k) (t : P' →o P) : Skeleton Q m P ⥤ Skeleton Q k P' where
  obj x := x.restrict f t
  map {x y} φ :=
    { edge := fun h => (Images.push f).map (φ.edge (t.monotone h))
      pt_eq := fun i => congrArg (Images.push f).obj (φ.pt_eq (t i))
      edge_refl := fun i => (congrArg (Images.push f).map (φ.edge_refl (t i))).trans
        (eqToHom_map (Images.push f) _)
      map_edge := fun h h' => by
        have := congrArg (Images.push f).map (φ.map_edge (t.monotone h) (t.monotone h'))
        rwa [← Triangle.push_map, Triangle.push_ofEq, Triangle.push_ofEq] at this }
  map_id x := Hom.ext (by
    funext i j h
    exact (Images.push f).map_id _)
  map_comp φ ψ := Hom.ext (by
    funext i j h
    exact (Images.push f).map_comp _ _)

theorem representedMap_restrict (φ : x ⟶ y) (f : m ⟶ k) (t : P' →o P) :
    HEq (representedMap b sc ((restrictFunctor f t).map φ))
      ((Displayed.restrictFunctor f t).map (representedMap b sc φ)) :=
  Displayed.Map.heq_of_heq (y.represented_restrict b sc f t) (x.represented_restrict b sc f t)
    (HEq.rfl) (HEq.rfl)

theorem representedMap_eqToHom (h : x = y) :
    representedMap b sc (eqToHom h) = eqToHom (congrArg (represented · b sc) h.symm) := by
  subst h
  exact representedMap_id b sc x

theorem hom_edge_eqToHom (h : x = y) {i j : P} (h' : i ≤ j) :
    Hom.edge (eqToHom h) h' = eqToHom (congrArg (fun x : Skeleton Q m P => x.edge h') h) := by
  subst h
  rfl

/-- The displayed functors of maps of strings are identities over the vertices. -/
theorem isVertical_representedMap (φ : x ⟶ y) : Displayed.IsVertical (representedMap b sc φ) :=
  fun i => by
    let t : Fin 1 →o P := OrderHom.const (Fin 1) i
    have e : x.restrict (𝟙 m) t = y.restrict (𝟙 m) t := Skeleton.ext
      (funext fun _ => congrArg (Images.push (𝟙 m)).obj (φ.pt_eq i))
      (by
        funext a a' h
        exact congrArg (Images.push (𝟙 m)).obj ((x.edge_refl i).trans
          ((congrArg one.obj (φ.pt_eq i)).trans (y.edge_refl i).symm)))
      (by
        funext a a' a'' h h'
        exact congrArg (Images.push (𝟙 m)).obj ((x.tri_refl i).trans
          ((congrArg _ (φ.pt_eq i)).trans (y.tri_refl i).symm)))
    have e' : (restrictFunctor (𝟙 m) t).map φ = eqToHom e := Hom.ext (by
      funext a a' h
      refine Eq.trans ?_ (hom_edge_eqToHom e h).symm
      exact (congrArg (Images.push (𝟙 m)).map (φ.edge_refl i)).trans (eqToHom_map _ _))
    exact ⟨(y.represented_restrict b sc (𝟙 m) t).symm.trans ((congrArg (represented · b sc)
      e.symm).trans (x.represented_restrict b sc (𝟙 m) t)), eq_of_heq
        ((representedMap_restrict b sc φ (𝟙 m) t).symm.trans ((heq_of_eq ((congrArg
          (representedMap b sc) e').trans (representedMap_eqToHom b sc e))).trans
            (eqToHom_heq _ _ (y.represented_restrict b sc (𝟙 m) t))))⟩

end FurtherProofs.CatC.Skeleton

end
