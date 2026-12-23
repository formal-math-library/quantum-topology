import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.PointTrans

/-!
# Maps of points as transformations of diagrams

The maps of points between two collages on `[N]` are the transformations between the diagrams of the
categories of points over the chains of elements of `[N]`: the functor from the former to the latter
is an equivalence of categories.

## Main definitions

* `ComparisonTheorems.TCPresentation.pointTransFunctor`: the functor.
-/

universe u w

open CategoryTheory Simplicial SSet Canon InfinityCat

namespace ComparisonTheorems.TCPresentation

section

variable {k : Type w} [Field k] {P : Type} [Preorder P]

namespace PointTrans

variable {B B' : Collage k P}

/-- A map of points commutes with the restriction to any equal chain. -/
def restrictToIso (Φ : PointTrans B B') {r q : ℕ} {x : Fin (r + 1) →o P} {y : Fin (q + 1) →o P}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    Φ.functor x ⋙ restrictTo B' t h ≅ restrictTo B t h ⋙ Φ.functor y := by
  subst h
  exact Φ.restrictIso x t

/-- The comparisons with restrictions are compatible with composition. -/
theorem restrictToIso_comp (Φ : PointTrans B B') {r q s : ℕ} {x : Fin (r + 1) →o P}
    {y : Fin (q + 1) →o P} {z : Fin (s + 1) →o P} {t : Fin (q + 1) →o Fin (r + 1)}
    (h : x.comp t = y) {v : Fin (s + 1) →o Fin (q + 1)} (h' : y.comp v = z)
    {u : Fin (s + 1) →o Fin (r + 1)} (e : t.comp v = u) (h'' : x.comp u = z)
    (p : CollagePoint (B.restrict x)) :
    (eqToIso (restrictTo_comp B' h h' e h'')).hom.app ((Φ.functor x).obj p) ≫
        (Φ.restrictToIso u h'').hom.app p =
      (restrictTo B' v h').map ((Φ.restrictToIso t h).hom.app p) ≫
        (Φ.restrictToIso v h').hom.app ((restrictTo B t h).obj p) ≫
          (Φ.functor z).map ((eqToIso (restrictTo_comp B h h' e h'')).hom.app p) := by
  subst h h' e
  exact (Category.id_comp _).trans ((Φ.restrictIso_comp x t v p).trans
    (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))

/-- A morphism of maps of points is compatible with the restriction to any equal chain. -/
theorem Hom.restrictTo_comm {Φ Ψ : PointTrans B B'} (m : Φ ⟶ Ψ) {r q : ℕ} {x : Fin (r + 1) →o P}
    {y : Fin (q + 1) →o P} {t : Fin (q + 1) →o Fin (r + 1)} (h : x.comp t = y)
    (p : CollagePoint (B.restrict x)) :
    (restrictTo B' t h).map ((m.app x).app p) ≫ (Ψ.restrictToIso t h).hom.app p =
      (Φ.restrictToIso t h).hom.app p ≫ (m.app y).app ((restrictTo B t h).obj p) := by
  subst h
  exact m.restrict_comm x t p

end PointTrans

end

variable {k : Type w} [Field k] {N : ℕ} {B B' : Collage k (Fin (N + 1))}

/-- The transformation between the diagrams of points that a map of points is. -/
def pointTransFunctor : PointTrans B B' ⥤ CatTrans (pointDiagram.{u} B) (pointDiagram B') where
  obj Φ :=
    { app := fun s => Φ.functor (chain s)
      naturality := fun e => Φ.restrictToIso (chainMap e) (chain_comp e)
      naturality_comp := fun {_ _ _ e f g} t p =>
        Φ.restrictToIso_comp (chain_comp e) (chain_comp f) (chainMap_comp t) (chain_comp g) p }
  map m :=
    { app := fun s => m.app (chain s)
      naturality := fun e p => m.restrictTo_comm (chain_comp e) p }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pointTransFunctor.{u} (B := B) (B' := B')).Faithful where
  map_injective {_ _} _ _ h := PointTrans.Hom.ext (funext fun _ => funext fun x =>
    congrArg (fun f => CatTrans.Hom.app f (chainVertex x)) h)

instance : (pointTransFunctor.{u} (B := B) (B' := B')).Full where
  map_surjective {Φ Ψ} m := by
    refine ⟨⟨fun x => m.app (chainVertex x), fun x t e => m.naturality (chainEdge x t) e⟩,
      CatTrans.Hom.ext (funext fun s => ?_)⟩
    obtain ⟨r, x, rfl⟩ := exists_chainVertex_eq s
    rfl

/-- An equation without its identities. -/
theorem eq_comp_of_id_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : D} {z : C}
    {a : x ⟶ F.obj z} {b : x ⟶ y} {c : y ⟶ F.obj z} (h : 𝟙 x ≫ a = b ≫ c ≫ F.map (𝟙 z)) :
    a = b ≫ c := by
  simpa using h

/-- The map of points of a transformation between the diagrams of points: its values at the
chains. -/
def ofCatTrans (Ψ : CatTrans (pointDiagram.{u} B) (pointDiagram B')) : PointTrans B B' where
  functor x := Ψ.app (chainVertex x)
  restrictIso x t := Ψ.naturality (chainEdge x t)
  restrictIso_comp x t v e :=
    eq_comp_of_id_comp_eq (Ψ.app _) (Ψ.naturality_comp (chainTriangle x t v) e)

/-- The functor of a transformation at a vertex is that at its chain. -/
theorem app_chainVertex_chain (Ψ : CatTrans (pointDiagram.{u} B) (pointDiagram B'))
    (s : (chainShape.{u} N) _⦋0⦌) : (pointTransFunctor.obj (ofCatTrans Ψ)).app s = Ψ.app s := by
  obtain ⟨r, x, rfl⟩ := exists_chainVertex_eq s
  rfl

/-- A transformation between the diagrams of points is given by its values at the chains. -/
def ofCatTransIso (Ψ : CatTrans (pointDiagram.{u} B) (pointDiagram B')) :
    pointTransFunctor.obj (ofCatTrans Ψ) ≅ Ψ :=
  CatTrans.isoMk (fun s => eqToIso (app_chainVertex_chain Ψ s)) fun {s s'} e a => by
    obtain ⟨r, x, rfl⟩ := exists_chainVertex_eq s
    obtain ⟨q, y, rfl⟩ := exists_chainVertex_eq s'
    obtain ⟨t, rfl, rfl⟩ := exists_chainEdge_eq e
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

end ComparisonTheorems.TCPresentation
