import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.PathChains
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Limits of coherent diagrams of diagrams of simplicial sets

A coherent functor on a category `P` gives a diagram of simplicial sets on `I` for each object
and lets the chains of paths through a chain of arrows of `P` act, compatibly with monotone
maps.  Its limit is the diagram on `I` of the families of maps out of the chains of paths from a
new first object; it is contravariant in `P`.  When `P` has an initial object the limit is
homotopy equivalent to the value there: this is what strictifies coherent diagrams.

## Main definitions

* `CobordismGeneral.CoherentLimits.CoherentFunctor P I`.
* `CobordismGeneral.CoherentLimits.CoherentFunctor.restrict`: restriction along a functor.
* `CobordismGeneral.CoherentLimits.CoherentFunctor.lim`: the limit.
* `CobordismGeneral.CoherentLimits.CoherentFunctor.limRestrict`: its functoriality in `P`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u u₁ v₁ u₂ v₂ u₃ v₃ w w'

namespace CobordismGeneral.CoherentLimits

/-- A coherent functor from `P` to diagrams of simplicial sets on `I`: the values at the objects,
and for every chain of arrows an action of the chains of paths between its vertices, natural in
`I`, unital, associative and compatible with monotone maps of chains. -/
structure CoherentFunctor (P : Type u₁) [Category.{v₁} P] (I : Type w) [Category.{w'} I] where
  /-- The value at an object. -/
  obj : P → I ⥤ SSet.{u}
  /-- The action of the chains of paths through a chain of arrows. -/
  act {m : ℕ} (c : ComposableArrows P m) (i j : Fin (m + 1)) (d : I) :
    chains (Paths i j) ⊗ (obj (c.obj i)).obj d ⟶ (obj (c.obj j)).obj d
  act_natural {m : ℕ} (c : ComposableArrows P m) (i j : Fin (m + 1)) {d d' : I} (f : d ⟶ d') :
    chains (Paths i j) ◁ (obj (c.obj i)).map f ≫ act c i j d' =
      act c i j d ≫ (obj (c.obj j)).map f
  act_refl {m : ℕ} (c : ComposableArrows P m) (i : Fin (m + 1)) (d : I) (q : SimplexCategoryᵒᵖ)
    (a : ((obj (c.obj i)).obj d).obj q) :
    (act c i i d).app q (constChain (Paths.refl i), a) = a
  act_comp {m : ℕ} (c : ComposableArrows P m) (i j l : Fin (m + 1)) (d : I)
    (q : SimplexCategoryᵒᵖ) (p : Fin (q.unop.len + 1) →o Paths i j)
    (p' : Fin (q.unop.len + 1) →o Paths j l) (a : ((obj (c.obj i)).obj d).obj q) :
    (act c j l d).app q (p', (act c i j d).app q (p, a)) =
      (act c i l d).app q (compChain p p', a)
  act_map {m' m : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m)
    (i j : Fin (m' + 1)) (d : I) (q : SimplexCategoryᵒᵖ) (p : Fin (q.unop.len + 1) →o Paths i j)
    (a : ((obj (c.obj (θ i))).obj d).obj q) :
    (act (θ.monotone.functor ⋙ c) i j d).app q (p, a) =
      (act c (θ i) (θ j) d).app q (mapChain θ p, a)

namespace CoherentFunctor

variable {P : Type u₁} [Category.{v₁} P] {Q : Type u₂} [Category.{v₂} Q]
  {R : Type u₃} [Category.{v₃} R] {I : Type w} [Category.{w'} I] (D : CoherentFunctor P I)

/-- The actions on equal chains agree. -/
theorem act_congr {m : ℕ} {c c' : ComposableArrows P m} (h : c' = c) (i j : Fin (m + 1)) (d : I)
    (q : SimplexCategoryᵒᵖ) (p : Fin (q.unop.len + 1) →o Paths i j)
    {a : ((D.obj (c.obj i)).obj d).obj q} {a' : ((D.obj (c'.obj i)).obj d).obj q}
    (ha : HEq a' a) : HEq ((D.act c' i j d).app q (p, a')) ((D.act c i j d).app q (p, a)) := by
  subst h
  rw [eq_of_heq ha]

/-- Restriction of a coherent functor along a functor. -/
def restrict (g : Q ⥤ P) : CoherentFunctor Q I where
  obj x := D.obj (g.obj x)
  act c := D.act (c ⋙ g)
  act_natural c := D.act_natural (c ⋙ g)
  act_refl c := D.act_refl (c ⋙ g)
  act_comp c := D.act_comp (c ⋙ g)
  act_map θ c := D.act_map θ (c ⋙ g)

section Limit

variable {P : Type} [Category.{0} P] {Q : Type} [Category.{0} Q] {R : Type} [Category.{0} R]
  (D : CoherentFunctor P I)

/-- A family of maps out of the chains of paths to the last vertex, with parameters in `K`. -/
abbrev Family (d : I) (K : SSet.{u}) : Type u :=
  ∀ (m : ℕ) (c : ComposableArrows P m),
    chains (ConePaths (Fin.last m)) ⊗ K ⟶ (D.obj (c.obj (Fin.last m))).obj d

/-- A family is compatible when on a path through a monotone map it is the action after the
value on the restricted chain. -/
def IsCompatible {d : I} {K : SSet.{u}} (φ : D.Family d K) : Prop :=
  ∀ (m' m : ℕ) (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m)
    (q : SimplexCategoryᵒᵖ) (x : Fin (q.unop.len + 1) →o ConePaths (Fin.last m'))
    (p : Fin (q.unop.len + 1) →o Paths (θ (Fin.last m')) (Fin.last m)) (u : K.obj q),
    (φ m c).app q (coneCompChain (coneMapChain θ x) p, u) =
      (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
        (p, (φ m' (θ.monotone.functor ⋙ c)).app q (x, u))

/-- Reparametrisation of a family. -/
def reparam {d : I} {K K' : SSet.{u}} (κ : K' ⟶ K) (φ : D.Family d K) : D.Family d K' :=
  fun m c => _ ◁ κ ≫ φ m c

/-- Reparametrisation keeps compatibility. -/
theorem IsCompatible.reparam {d : I} {K K' : SSet.{u}} (κ : K' ⟶ K) {φ : D.Family d K}
    (h : D.IsCompatible φ) : D.IsCompatible (D.reparam κ φ) :=
  fun m' m θ c q x p u => h m' m θ c q x p (κ.app q u)

/-- The value of the limit at an object of `I`. -/
def limObj (d : I) : SSet.{u} where
  obj Δ := {φ : D.Family d (SSet.stdSimplex.obj Δ.unop) // D.IsCompatible φ}
  map f := ↾fun φ => ⟨D.reparam (SSet.stdSimplex.map f.unop) φ.1, φ.2.reparam D _⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun m => funext fun c => ?_)
    change _ ◁ SSet.stdSimplex.map (𝟙 Δ.unop) ≫ φ.1 m c = φ.1 m c
    erw [SSet.stdSimplex.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun m => funext fun c => ?_)
    change _ ◁ SSet.stdSimplex.map (g.unop ≫ f.unop) ≫ φ.1 m c =
      _ ◁ SSet.stdSimplex.map g.unop ≫ _ ◁ SSet.stdSimplex.map f.unop ≫ φ.1 m c
    erw [SSet.stdSimplex.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The limit of a coherent functor, a diagram on `I`. -/
def lim : I ⥤ SSet.{u} where
  obj := D.limObj
  map f :=
    { app := fun _ => ↾fun φ => ⟨fun m c => φ.1 m c ≫ (D.obj (c.obj (Fin.last m))).map f,
        fun m' m θ c q x p u => by
          change ((D.obj _).map f).app q ((φ.1 m c).app q _) = _
          rw [φ.2 m' m θ c q x p u]
          exact (congrArg (fun g => g.app q (p, (φ.1 m' (θ.monotone.functor ⋙ c)).app q (x, u)))
            (D.act_natural c (θ (Fin.last m')) (Fin.last m) f)).symm⟩
      naturality := fun _ _ _ => rfl }
  map_id d := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ =>
      Subtype.ext (funext fun m => funext fun c => ?_))
    change φ.1 m c ≫ (D.obj _).map (𝟙 d) = φ.1 m c
    simp
  map_comp f g := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ =>
      Subtype.ext (funext fun m => funext fun c => ?_))
    change φ.1 m c ≫ (D.obj _).map (f ≫ g) = (φ.1 m c ≫ _) ≫ _
    simp

/-- A functor restricts families. -/
def limRestrict (g : Q ⥤ P) : D.lim ⟶ (D.restrict g).lim where
  app _ :=
    { app := fun _ => ↾fun φ => ⟨fun m c => φ.1 m (c ⋙ g),
        fun m' m θ c => φ.2 m' m θ (c ⋙ g)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end Limit

end CoherentFunctor

end CobordismGeneral.CoherentLimits
