import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The underlying n-fold Segal space of an n-uple Segal space

An n-uple Segal space is a model of an n-uple category, with `n` kinds of 1-morphisms, whereas
an n-fold Segal space is a model of an n-category. The underlying n-fold Segal space keeps, in
every direction, only the objects that are degenerate in all the later directions. It is built
one direction at a time: for a simplicial object `S` one replaces `S_a` by its homotopy fibre
product, over the `(a + 1)`-fold power of `S_0`, with the `(a + 1)`-fold power of the constant
diagram on the lowest level of `S_0`, and then treats every `S_a` in the same way.

## Main definitions

* `HigherCat.restrictObjects n`: the step in the first direction, with its projection
  `HigherCat.restrictObjectsι n`.
* `HigherCat.underlyingSegal n`: the underlying n-fold Segal space, as a functor.
* `HigherCat.underlyingSegalCounit n`: its natural map to the identity.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The power of a simplicial set `A` by the set of vertices of `⦋a⦌`, as a functor of `a` and
`A`: a simplex of it is a family, indexed by the vertices of `⦋a⦌`, of simplices of `A`, and a
map `⦋a'⦌ ⟶ ⦋a⦌` acts by reindexing. -/
def vertexPower : SimplexCategoryᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u} where
  obj a :=
    { obj := fun A =>
        { obj := fun d => Fin (a.unop.len + 1) → A.obj d
          map := fun θ => ↾fun s v => A.map θ (s v) }
      map := fun α =>
        { app := fun d => ↾fun s v => α.app d (s v)
          naturality := fun d d' θ => by
            refine ConcreteCategory.hom_ext _ _ fun s => funext fun v => ?_
            exact congrArg (fun t => (ConcreteCategory.hom t) (s v)) (α.naturality θ) } }
  map φ := { app := fun A => { app := fun d => ↾fun s v => s (φ.unop.toOrderHom v) } }

/-- The projection of a levelwise homotopy fibre product of diagrams to its first factor. -/
noncomputable def hoPullbackFunctor.fst {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}}
    (f : F ⟶ H) (g : G ⟶ H) : hoPullbackFunctor f g ⟶ F where
  app j := hoPullback.fst (f.app j) (g.app j)
  naturality _ _ φ := hoPullback.map_fst _ _ _ (f.naturality φ).symm (g.naturality φ).symm

variable (n : ℕ)

/-- The simplicial object of vertex powers of an n-uple simplicial space `A`: in degree `a` it
is the levelwise power of `A` by the set of vertices of `⦋a⦌`. -/
def vertexPowers :
    NUpleSimplicialSpace.{u} n ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.whiskeringLeft (Fin n → SimplexCategory)ᵒᵖ SSet.{u} SSet.{u} ⋙
    (Functor.whiskeringLeft SimplexCategoryᵒᵖ (SSet.{u} ⥤ SSet.{u}) _).obj vertexPower

/-- The degeneracy maps from the level `(0, …, 0)` of an n-uple simplicial space `A`, as a map
from the constant diagram on that level to `A`, natural in `A`. -/
def zeroDegeneracies :
    (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n)) ⋙
      Functor.const (Fin n → SimplexCategory)ᵒᵖ ⟶ 𝟭 (NUpleSimplicialSpace.{u} n) where
  app A :=
    { app := fun k => A.map (toZero k.unop).op
      naturality := fun k k' φ => by
        have h : toZero k'.unop = φ.unop ≫ toZero k.unop := hom_zeroIndex_ext _ _
        refine (Category.id_comp _).trans ?_
        rw [h, op_comp, A.map_comp]
        rfl }
  naturality A B α := by
    ext k : 2
    exact (α.naturality (toZero k.unop).op).symm

/-- The vertices of the simplices of a simplicial object `S` in n-uple simplicial spaces: the
map from `S_a` to the power of `S_0` by the set of vertices of `⦋a⦌` whose component at a vertex
`v` is the structure map of `S` along `v : ⦋0⦌ ⟶ ⦋a⦌`; it is natural in `a` and in `S`. -/
def vertexMaps :
    𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⟶
      (evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
        vertexPowers n where
  app S :=
    { app := fun a =>
        { app := fun k =>
            { app := fun d => ↾fun x v =>
                ((S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app k).app d x
              naturality := fun d d' θ => by
                refine ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_
                exact congrArg (fun t => (ConcreteCategory.hom t) x)
                  (((S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app k).naturality θ) }
          naturality := fun k k' ψ => by
            refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
              funext fun v => ?_)
            exact congrArg (fun t => (ConcreteCategory.hom (t.app d)) x)
              ((S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).naturality ψ) }
      naturality := fun a a' φ => by
        refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun d =>
          ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_))
        have h : SimplexCategory.const ⦋0⦌ a'.unop v ≫ φ.unop =
            SimplexCategory.const ⦋0⦌ a.unop (φ.unop.toOrderHom v) :=
          SimplexCategory.const_comp _ _ _
        have h' : S.map φ ≫ S.map (SimplexCategory.const ⦋0⦌ a'.unop v).op =
            S.map (SimplexCategory.const ⦋0⦌ a.unop (φ.unop.toOrderHom v)).op := by
          rw [← S.map_comp, ← h]
          rfl
        exact congrArg (fun t => (ConcreteCategory.hom ((t.app k).app d)) x) h' }
  naturality S S' σ := by
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k => NatTrans.ext
      (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_)))
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app k).app d)) x)
      (σ.naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm

/-- The levels of a simplicial object in n-uple simplicial spaces, as one functor of the
simplicial object, the simplicial degree and the multi-index. -/
abbrev simplicialLevels : (SimplicialObject (NUpleSimplicialSpace.{u} n) × SimplexCategoryᵒᵖ) ×
    (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj (Functor.uncurry.obj (𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} n))))

/-- The step in the first direction, as a functor of a simplicial object `S` in n-uple
simplicial spaces: `S_a` is replaced by the levelwise homotopy fibre product of the vertex map
from `S_a` to the `(a + 1)`-fold power of `S_0` with the `(a + 1)`-fold power of the degeneracy
map from the constant diagram on the level `(0, …, 0)` of `S_0` to `S_0`. A point of the new
`S_a` is a point of the old one whose `a + 1` vertices are, up to chosen paths, degenerate in all
the directions of `S_0`. -/
noncomputable def restrictObjects :
    SimplicialObject (NUpleSimplicialSpace.{u} n) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
    (F := simplicialLevels n)
    (Functor.uncurry.map (Functor.uncurry.map (vertexMaps n)))
    (Functor.uncurry.map (Functor.uncurry.map
      (Functor.whiskerLeft ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n)))))))

/-- The projection from the step in the first direction to the identity: it forgets the chosen
degenerate vertices and the paths. -/
noncomputable def restrictObjectsι : restrictObjects.{u} n ⟶ 𝟭 _ :=
  Functor.curry.map (Functor.curry.map (hoPullbackFunctor.fst _ _) ≫
      (Functor.currying.unitIso.app _).inv) ≫
    (Functor.currying.unitIso.app _).inv

/-- Splitting off the first index, as a functor: an (n+1)-uple simplicial space goes to the
simplicial object `NUpleSimplicialSpace.curry` in n-uple simplicial spaces. -/
def splitFirst :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringLeft _ _ _).obj
    ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op) ⋙ Functor.curry

/-- Putting the simplicial index in front, as a functor: a simplicial object `S` in n-uple
simplicial spaces goes to the (n+1)-uple simplicial space whose level `(a, k_1, …, k_n)` is the
level `(k_1, …, k_n)` of `S_a`. -/
def joinFirst :
    SimplicialObject (NUpleSimplicialSpace.{u} n) ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((Functor.prod' (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0)
        (Functor.pi' fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ)).op ⋙
      (prodOpEquiv SimplexCategory).functor)

/-- The relabelling of a multi-index `k` of length `n + 1` as the multi-index with first entry
`k 0` followed by the later entries of `k`; all its components are identities. -/
def relabelFirst (k : Fin (n + 1) → SimplexCategory) :
    k ⟶ (consFunctor n).obj (k 0, fun j => k j.succ) :=
  fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i

/-- Splitting off the first index and putting it back gives the original space, up to the
relabelling of multi-indices. -/
def splitJoin : splitFirst.{u} n ⋙ joinFirst n ⟶ 𝟭 _ where
  app X :=
    { app := fun k => X.map (relabelFirst n k.unop).op
      naturality := fun k k' φ => by
        have h : ((splitFirst n ⋙ joinFirst n).obj X).map φ =
            X.map ((consFunctor n).map ((φ.unop 0, fun j => φ.unop j.succ) :
              ((k'.unop 0, fun j => k'.unop j.succ) :
                SimplexCategory × (Fin n → SimplexCategory)) ⟶
              (k.unop 0, fun j => k.unop j.succ))).op := by
          dsimp [splitFirst, joinFirst]
          rw [← X.map_comp, ← op_comp, ← Functor.map_comp]
          congr 3
          exact Prod.ext (Category.id_comp _) (Category.comp_id _)
        have key : ((consFunctor n).map ((φ.unop 0, fun j => φ.unop j.succ) :
              ((k'.unop 0, fun j => k'.unop j.succ) :
                SimplexCategory × (Fin n → SimplexCategory)) ⟶
              (k.unop 0, fun j => k.unop j.succ))).op ≫ (relabelFirst n k'.unop).op =
            (relabelFirst n k.unop).op ≫ φ := by
          refine Quiver.Hom.unop_inj (funext fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i
          · exact (Category.id_comp (φ.unop 0)).trans (Category.comp_id (φ.unop 0)).symm
          · exact (Category.id_comp (φ.unop j.succ)).trans
              (Category.comp_id (φ.unop j.succ)).symm
        exact (congrArg (· ≫ X.map (relabelFirst n k'.unop).op) h).trans
          ((X.map_comp _ _).symm.trans ((congrArg X.map key).trans (X.map_comp _ _))) }
  naturality X X' α := by
    ext k : 2
    exact (α.naturality (relabelFirst n k.unop).op).symm

/-- The functor `U_Seg` that sends every n-uple Segal space to the underlying n-fold Segal space.
It is the identity for `n ≤ 1`. An (n+2)-uple Segal space `X` is first regarded as a simplicial
object `S` in (n+1)-uple simplicial spaces, by splitting off the first index. Each `S_a` is
replaced by the homotopy fibre product of `S_a` with the `(a + 1)`-fold power of the constant
diagram on the level `(0, …, 0)` of `S_0`, over the `(a + 1)`-fold power of `S_0`, along the
vertices of `S_a` and the degeneracies of `S_0`: this discards the objects of the first
direction that are not degenerate in all the later directions. Then the same construction is
applied to each of the resulting (n+1)-uple simplicial spaces, and the first index is put back.
The levels of an n-uple Segal space with `n ≥ 1` are Kan complexes, and for Kan complexes the
homotopy fibre products, which are formed with path spaces, are homotopy pullbacks. The same
formula defines the functor on every n-uple simplicial space: on one that is no n-uple Segal
space its value is a default. The levels of the value with first index `0` need not be equal:
when the levels of the input are Kan complexes, they are weakly equivalent to one another, which
is what the n-fold Segal condition asks. The source states that this functor is right adjoint
to the inclusion of the n-fold Segal objects; the definition is the construction alone.

See more: haugseng-higher-morita p.27
Convention: the source's domain is the n-uple Segal spaces, whose levels are Kan complexes: there the path-space fibre products are homotopy pullbacks. On other n-uple simplicial spaces the same formula gives a default value, which need not be a homotopy pullback. The construction, not its universal property. -/
noncomputable def underlyingSegal :
    (n : ℕ) → NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n
  | 0 => 𝟭 _
  | 1 => 𝟭 _
  | n + 2 => splitFirst (n + 1) ⋙ restrictObjects (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj (underlyingSegal (n + 1)) ⋙ joinFirst (n + 1)

/-- The natural map from the underlying n-fold Segal space of an n-uple simplicial space to
that space: at every step it forgets the chosen degenerate vertices and the paths. -/
noncomputable def underlyingSegalCounit :
    (n : ℕ) → (underlyingSegal.{u} n ⟶ 𝟭 _)
  | 0 => 𝟙 _
  | 1 => 𝟙 _
  | n + 2 =>
    Functor.whiskerLeft (splitFirst (n + 1))
      (Functor.whiskerLeft (restrictObjects (n + 1))
        (Functor.whiskerRight
          ((Functor.whiskeringRight _ _ _).map (underlyingSegalCounit (n + 1)))
          (joinFirst (n + 1))) ≫
        Functor.whiskerRight (restrictObjectsι (n + 1)) (joinFirst (n + 1))) ≫
      splitJoin (n + 1)

end HigherCat
