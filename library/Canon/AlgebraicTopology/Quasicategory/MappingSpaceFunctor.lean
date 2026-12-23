/-
The mapping space functor of the ∞-category of spaces.
-/
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The mapping space functor of the ∞-category of spaces

The ∞-category `S` is the simplicial nerve of the simplicial category of Kan complexes, whose
simplicial sets of maps are Kan complexes. The simplicial functor `(A, B) ↦ Map(A, B)` thus
gives a map `Sᵒᵖ × S ⟶ S` of simplicial sets, and so the Yoneda functor `S ⟶ Fun(Sᵒᵖ, S)`.

## Main definitions

* `SSet.kanComplexNerve.mapFunctor`: the map `Sᵒᵖ × S ⟶ S`.
* `SSet.kanComplexNerve.yoneda`: the Yoneda functor `S ⟶ Fun(Sᵒᵖ, S)`.

## See more

* Lurie, Higher Topos Theory, §5.1.3
* Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.1.6
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SimplicialCategory

noncomputable section

namespace SSet

/-- Pre- and postcomposition: `Map(A', A) × Map(B, B') ⟶ Map(Map(A, B), Map(A', B'))`, sending
`(u, v)` to `f ↦ v ∘ f ∘ u`. -/
def conjHom (A A' B B' : SSet.{u}) :
    (sHom A' A) ⊗ (sHom B B') ⟶ sHom (sHom A B) (sHom A' B') where
  app m := ↾fun p =>
    { app := fun k θ => ↾fun f => (((A'.functorHom A).map θ p.1).comp f).comp ((B.functorHom B').map θ p.2)
      naturality := by
        intro k l φ θ
        ext f
        apply Functor.functorHom_ext
        intro Y ψ
        rfl }

namespace kanComplexNerve

/-- The simplicial category of Kan complexes, whose simplicial nerve is `kanComplexNerve`. -/
abbrev KanCat : Type (u + 1) := ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y

/-- The simplicial set `Map(A, B)` of maps between two Kan complexes, as a Kan complex. -/
def mapKan (A B : KanCat.{u}) : KanCat.{u} :=
  ⟨sHom A.obj B.obj, have := B.property; inferInstanceAs (KanComplex ((ihom A.obj).obj B.obj))⟩

variable {J K L : Type u} [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- Two morphisms between parallel paths are equal: the paths form a poset. -/
theorem pathHom_ext {i j : SimplicialThickening J} {p q : i ⟶ j} (f g : p ⟶ q) : f = g :=
  InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- An antitone map sends a path from `i` to `j` to the path of the images, from `r j` to `r i`. -/
def revPath (r : J → K) (hr : Antitone r) (i j : SimplicialThickening J) :
    (i ⟶ j) ⥤ (SimplicialThickening.mk (r j.as) ⟶ SimplicialThickening.mk (r i.as)) where
  obj I := ⟨r '' I.I, Set.mem_image_of_mem r I.right, Set.mem_image_of_mem r I.left,
    by rintro _ ⟨k, hk, rfl⟩; exact hr (I.le_right k hk),
    by rintro _ ⟨k, hk, rfl⟩; exact hr (I.left_le k hk)⟩
  map f := ⟨⟨⟨Set.image_mono f.1.1.1⟩⟩⟩

/-- `revPath` keeps identity paths. -/
theorem revPath_obj_id (r : J → K) (hr : Antitone r) (i : SimplicialThickening J) :
    (revPath r hr i i).obj (𝟙 i) = 𝟙 _ :=
  SimplicialThickening.Path.ext (Set.image_singleton (f := r) (a := i.as))

/-- `revPath` reverses the composition of paths. -/
theorem revPath_obj_comp (r : J → K) (hr : Antitone r) {i j l : SimplicialThickening J}
    (f : i ⟶ j) (g : j ⟶ l) :
    (revPath r hr i l).obj (f ≫ g) = (revPath r hr j l).obj g ≫ (revPath r hr i j).obj f :=
  SimplicialThickening.Path.ext ((Set.image_union r _ _).trans (Set.union_comm _ _))

/-- For an antitone `r : J → K`, a `K`-shaped diagram `a` and a `J`-shaped diagram `b` of Kan
complexes, the `J`-shaped diagram `i ↦ Map(a (r i), b i)`, contravariant in `a` and covariant in
`b`. -/
def mapDiagram (r : J → K) (hr : Antitone r)
    (a : EnrichedFunctor SSet.{u} (SimplicialThickening K) KanCat.{u})
    (b : EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u}) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u} where
  obj i := mapKan (a.obj ⟨r i.as⟩) (b.obj i)
  map i j := lift (nerveMap (revPath r hr i j) ≫ a.map ⟨r j.as⟩ ⟨r i.as⟩) (b.map i j) ≫
    conjHom _ _ _ _
  map_id i := by
    ext m x
    have ha : (a.map ⟨r i.as⟩ ⟨r i.as⟩).app m
        ((nerveMap (revPath r hr i i)).app m ((eId SSet.{u} i).app m x)) =
          (eId SSet.{u} (a.obj ⟨r i.as⟩)).app m x := by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (a.map_id ⟨r i.as⟩) m) x)
      exact congrArg _ (CategoryTheory.Functor.ext (fun _ => revPath_obj_id r hr i)
        (fun _ _ _ => pathHom_ext _ _))
    have hb : (b.map i i).app m ((eId SSet.{u} i).app m x) = (eId SSet.{u} (b.obj i)).app m x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (b.map_id i) m) x
    change (conjHom (a.obj ⟨r i.as⟩).obj (a.obj ⟨r i.as⟩).obj (b.obj i).obj (b.obj i).obj).app m
      ((a.map ⟨r i.as⟩ ⟨r i.as⟩).app m ((nerveMap (revPath r hr i i)).app m
        ((eId SSet.{u} i).app m x)), (b.map i i).app m ((eId SSet.{u} i).app m x)) = _
    rw [ha, hb]
    rfl
  map_comp i j l := by
    ext m ⟨x, y⟩
    have ha : (a.map ⟨r l.as⟩ ⟨r i.as⟩).app m
        ((nerveMap (revPath r hr i l)).app m ((eComp SSet.{u} i j l).app m (x, y))) =
          (eComp SSet.{u} (a.obj ⟨r l.as⟩) (a.obj ⟨r j.as⟩) (a.obj ⟨r i.as⟩)).app m
            ((a.map ⟨r l.as⟩ ⟨r j.as⟩).app m ((nerveMap (revPath r hr j l)).app m y),
              (a.map ⟨r j.as⟩ ⟨r i.as⟩).app m ((nerveMap (revPath r hr i j)).app m x)) := by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (a.map_comp ⟨r l.as⟩ ⟨r j.as⟩ ⟨r i.as⟩) m)
        (show ((⟨r l.as⟩ : SimplicialThickening K) ⟶[SSet.{u}] ⟨r j.as⟩).obj m ×
            ((⟨r j.as⟩ : SimplicialThickening K) ⟶[SSet.{u}] ⟨r i.as⟩).obj m from
          ((nerveMap (revPath r hr j l)).app m y, (nerveMap (revPath r hr i j)).app m x)))
      exact congrArg _ (CategoryTheory.Functor.ext (fun _ => revPath_obj_comp r hr _ _)
        (fun _ _ _ => pathHom_ext _ _))
    have hb : (b.map i l).app m ((eComp SSet.{u} i j l).app m (x, y)) =
        (eComp SSet.{u} (b.obj i) (b.obj j) (b.obj l)).app m
          ((b.map i j).app m x, (b.map j l).app m y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (b.map_comp i j l) m)
        (@Prod.mk ((i ⟶[SSet.{u}] j).obj m) ((j ⟶[SSet.{u}] l).obj m) x y)
    change (conjHom (a.obj ⟨r i.as⟩).obj (a.obj ⟨r l.as⟩).obj (b.obj i).obj (b.obj l).obj).app m
      ((a.map ⟨r l.as⟩ ⟨r i.as⟩).app m ((nerveMap (revPath r hr i l)).app m
        ((eComp SSet.{u} i j l).app m (x, y))), (b.map i l).app m
          ((eComp SSet.{u} i j l).app m (x, y))) = _
    rw [ha, hb]
    rfl

/-- Reindexing `a` along `g` is composing `r` with `g`. -/
theorem mapDiagram_comp_left (r : J → K) (hr : Antitone r) (g : K →o L)
    (a : EnrichedFunctor SSet.{u} (SimplicialThickening L) KanCat.{u})
    (b : EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u}) :
    mapDiagram r hr ((SimplicialThickening.functor g).comp SSet a) b =
      mapDiagram (g ∘ r) (g.monotone.comp_antitone hr) a b := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  ext m x
  refine congrArg (fun z => (conjHom _ _ _ _).app m ((a.map _ _).app m z, (b.map i j).app m x))
    (CategoryTheory.Functor.ext (fun _ => SimplicialThickening.Path.ext
      (Set.image_image g r _)) (fun _ _ _ => pathHom_ext _ _))

/-- Reindexing the diagram of mapping spaces along `f` reindexes `b` and composes `r` with `f`. -/
theorem comp_mapDiagram (r : K → L) (hr : Antitone r) (f : J →o K)
    (a : EnrichedFunctor SSet.{u} (SimplicialThickening L) KanCat.{u})
    (b : EnrichedFunctor SSet.{u} (SimplicialThickening K) KanCat.{u}) :
    (SimplicialThickening.functor f).comp SSet (mapDiagram r hr a b) =
      mapDiagram (r ∘ f) (hr.comp_monotone f.monotone) a
        ((SimplicialThickening.functor f).comp SSet b) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  ext m x
  refine congrArg (fun z => (conjHom _ _ _ _).app m ((a.map _ _).app m z, _))
    (CategoryTheory.Functor.ext (fun _ => SimplicialThickening.Path.ext
      (Set.image_image r f _)) (fun _ _ _ => pathHom_ext _ _))

/-- `mapDiagram` depends on `r` alone, not on the proof that it is antitone. -/
theorem mapDiagram_congr {r r' : J → K} (h : r = r') (hr : Antitone r)
    (a : EnrichedFunctor SSet.{u} (SimplicialThickening K) KanCat.{u})
    (b : EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u}) :
    mapDiagram r hr a b = mapDiagram r' (h ▸ hr) a b := by
  subst h
  rfl

/-- The reversal `k ↦ n - k` of the vertices of an `n`-simplex. -/
def revVertex (n : ℕ) (k : ULift.{u} (Fin (n + 1))) : ULift.{u} (Fin (n + 1)) := ⟨k.down.rev⟩

/-- Reversing the vertices is antitone. -/
theorem antitone_revVertex (n : ℕ) : Antitone (revVertex.{u} n) :=
  fun _ _ h => Fin.rev_le_rev.mpr h

/-- The mapping space functor `Sᵒᵖ × S ⟶ S` of the ∞-category `S` of spaces, induced by the
simplicial functor `(A, B) ↦ Map(A, B)` on Kan complexes. A pair of `n`-simplices `(a, b)` goes
to the diagram `i ↦ Map(a (n - i), b i)`; the index is reversed because `a` is an `n`-simplex of
`Sᵒᵖ`. -/
def mapFunctor : kanComplexNerve.{u}.op ⊗ kanComplexNerve.{u} ⟶ kanComplexNerve.{u} where
  app n := ↾fun p => mapDiagram (revVertex _) (antitone_revVertex _) (opObjEquiv p.1) p.2
  naturality n m f := by
    ext p
    change mapDiagram _ _ ((SimplicialThickening.functor
        (SimplexCategory.rev.map f.unop).toOrderHom.uliftMap).comp SSet (opObjEquiv p.1))
        ((SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet p.2) =
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet
        (mapDiagram _ _ (opObjEquiv p.1) p.2)
    refine (mapDiagram_comp_left _ _ _ _ _).trans
      (Eq.trans ?_ (comp_mapDiagram _ _ _ _ _).symm)
    exact mapDiagram_congr (funext fun k => congrArg ULift.up (by
      change ((f.unop.toOrderHom k.down.rev.rev).rev : Fin _) = (f.unop.toOrderHom k.down).rev
      rw [Fin.rev_rev])) _ _ _

/-- The Yoneda functor `S ⟶ Fun(Sᵒᵖ, S)`, `B ↦ Map(-, B)`: the mapping space functor read as
a functor of `B`. It is the Yoneda embedding of Lurie, Higher Topos Theory §5.1.3, formed with
the simplicial category of Kan complexes, whose mapping spaces are already Kan complexes. -/
def yoneda : kanComplexNerve.{u} ⟶ presheaves kanComplexNerve.{u} :=
  curry mapFunctor

end kanComplexNerve

end SSet
