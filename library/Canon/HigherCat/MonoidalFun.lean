import Canon.HigherCat.Core
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.CoherentNat
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The n-uple simplicial space of symmetric monoidal functors

For two functors `A`, `B` from Segal's category `Γ` to n-uple simplicial spaces, this file defines
the n-uple simplicial space `HigherCat.symmMonoidalFun A B`.  Its level at a multi-index `k` is
the simplicial set of homotopy coherent natural transformations, over the product of `Γ` with the
category of multi-indices, from the product of `A` with the walking cell `Θ(k)` of multi-index
`k` to `B`.  When `A` and `B` are symmetric monoidal and the values of `B` are complete n-fold
Segal spaces with Kan levels, it is a model of the (∞,n)-category of symmetric monoidal functors
from `A` to `B`.

The walking cell `Θ(k)` is the n-uple simplicial set represented by `k` in which, over each
object in a direction `i`, the later directions are collapsed; with the represented n-uple
simplicial sets themselves one would get the n-uple simplicial space of functors of n-uple
categories, which is not constant in the directions after a `0`.

The construction behind it is `HigherCat.coherentHom P F G`: for a small category `D` with a
functor `P` to the category of multi-indices and two diagrams `F`, `G` of simplicial sets on `D`,
the n-uple simplicial space whose level at `k` is the simplicial set of homotopy coherent natural
transformations from `d ↦ F(d) × Θ(k)_{P d}` to `G`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.cell n`: the walking cells, discrete n-uple simplicial spaces
  indexed by the multi-indices.
* `HigherCat.coherentHom P F G`: the n-uple simplicial space of coherent transformations, and
  `HigherCat.coherentHom.evalAt P d x`: its evaluation at a vertex `x` of `F(d)`.
* `HigherCat.symmMonoidalFun A B`: the n-uple simplicial space of symmetric monoidal functors.
* `HigherCat.symmMonoidalFun.ofNatTrans`: the object given by a natural transformation.
* `HigherCat.symmMonoidalFun.eval B p`: the evaluation functor at an object `p` of `A⟨1⟩`, a
  homotopy coherent map of n-uple simplicial spaces from `symmMonoidalFun A B` to `B⟨1⟩`.
* `HigherCat.symmMonoidalFun.evalObj B p`: its component on the spaces of objects.
* `HigherCat.symmMonoidalFun.evalAt B k p`: evaluation at a cell `p` of `A⟨1⟩` of any
  multi-index `k`.

The evaluation functor is built from `HigherCat.coherentNat.universal F G`, the universal
homotopy coherent family, whose parameter object is `coherentNat F G` itself, and
`HigherCat.coherentNat.component φ d` is the component at an object `d` of a homotopy coherent
natural transformation `φ`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- The relation that makes a walking cell out of a represented n-uple simplicial set: two
morphisms of multi-indices `f`, `g` from `l` to `k` are related when, for some direction `i`,
they agree in the directions up to `i` and are constant in the direction `i`.  Over an object in
the direction `i`, everything in the later directions is thus collapsed. -/
def NUpleSimplicialSpace.CellRel {n : ℕ} {l k : Fin n → SimplexCategory} (f g : l ⟶ k) : Prop :=
  ∃ i : Fin n, (∀ j, j ≤ i → f j = g j) ∧ ∃ c, f i = (l i).const (k i) c

/-- The relation of the walking cells is kept by composition on the side of the source. -/
theorem NUpleSimplicialSpace.CellRel.comp_left {n : ℕ} {l' l k : Fin n → SimplexCategory}
    (u : l' ⟶ l) {f g : l ⟶ k} (h : NUpleSimplicialSpace.CellRel f g) :
    NUpleSimplicialSpace.CellRel (u ≫ f) (u ≫ g) := by
  obtain ⟨i, hi, c, hc⟩ := h
  exact ⟨i, fun j hj => congrArg (u j ≫ ·) (hi j hj), c, (congrArg (u i ≫ ·) hc).trans rfl⟩

/-- The relation of the walking cells is kept by composition on the side of the target. -/
theorem NUpleSimplicialSpace.CellRel.comp_right {n : ℕ} {l k k' : Fin n → SimplexCategory}
    {f g : l ⟶ k} (h : NUpleSimplicialSpace.CellRel f g) (v : k ⟶ k') :
    NUpleSimplicialSpace.CellRel (f ≫ v) (g ≫ v) := by
  obtain ⟨i, hi, c, hc⟩ := h
  exact ⟨i, fun j hj => congrArg (· ≫ v j) (hi j hj), (v i).toOrderHom c,
    (congrArg (· ≫ v i) hc).trans rfl⟩

/-- The sets of cells of the walking cells: at the multi-indices `k` and `l`, the quotient of the
set of morphisms of multi-indices from `l` to `k` by the relation `CellRel`; morphisms of
multi-indices act by composition on either side. -/
def NUpleSimplicialSpace.cellSet (n : ℕ) :
    (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type where
  obj k :=
    { obj := fun l => Quot (NUpleSimplicialSpace.CellRel (l := l.unop) (k := k))
      map := fun u => ↾Quot.map (fun f => u.unop ≫ f) fun _ _ h => h.comp_left u.unop
      map_id := fun l => by
        ext ⟨f⟩
        exact congrArg (Quot.mk _) (Category.id_comp f)
      map_comp := fun u v => by
        ext ⟨f⟩
        exact congrArg (Quot.mk _) (Category.assoc _ _ f) }
  map v :=
    { app := fun l => ↾Quot.map (fun f => f ≫ v) fun _ _ h => h.comp_right v
      naturality := fun l l' u => by
        ext ⟨f⟩
        exact congrArg (Quot.mk _) (Category.assoc _ f v).symm }
  map_id k := by
    ext l ⟨f⟩
    exact congrArg (Quot.mk _) (Category.comp_id f)
  map_comp v w := by
    ext l ⟨f⟩
    exact congrArg (Quot.mk _) (Category.assoc f v w).symm

/-- The walking cells: the functor sending a multi-index `k` to the discrete n-uple simplicial
space of the walking cell of multi-index `k`, whose level at a multi-index `l` is the constant
simplicial set on the set of morphisms of multi-indices from `l` to `k` modulo the relation
`CellRel`.  It is the n-uple simplicial set represented by `k` in which, over each object in a
direction `i`, the later directions are collapsed: for `k = (k₁, 0, …, 0)` it is the represented
one, the simplex `Δ[k₁]`, and for `k = (1, 1)` it is the free 2-cell between two parallel
arrows. -/
def NUpleSimplicialSpace.cell (n : ℕ) :
    (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n :=
  NUpleSimplicialSpace.cellSet n ⋙ (Functor.whiskeringRight _ _ _).obj
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

section Universal

variable {D : Type} [SmallCategory D]

/-- The universal homotopy coherent family from `F` to `G`: its parameter object is the simplicial
set `coherentNat F G` of homotopy coherent natural transformations itself, and its map on a chain
`σ` sends a simplex `(a, t, φ)` of `F(d₀) × Δ[n] × coherentNat F G` to the value of the map of
the family `φ` on `σ` at `(a, t)` and the generic simplex of the parameter object of `φ`. -/
def coherentNat.universal (F G : D ⥤ SSet.{u}) : CoherentFamily F G (coherentNat F G) :=
  fun n σ =>
    { app := fun q => ↾fun a =>
        (a.2.2.1 n σ).app q ⟨a.1, a.2.1, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩
      naturality := fun q _ f => ConcreteCategory.hom_ext _ _ fun ⟨a, t, φ⟩ =>
        Eq.trans rfl (congrArg
          (fun g => g (⟨a, t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩ :
            (F.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj q.unop).obj q))
          (congrArg ConcreteCategory.hom ((φ.1 n σ).naturality f))) }

/-- The universal family is coherent. -/
theorem coherentNat.universal_isCoherent (F G : D ⥤ SSet.{u}) :
    (coherentNat.universal F G).IsCoherent := by
  intro k n θ σ
  ext q ⟨a, t, φ⟩
  exact congrArg
    (fun g => g (⟨a, t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩ :
      (F.obj σ.left ⊗ Δ[k] ⊗ SSet.stdSimplex.obj q.unop).obj q))
    (congrArg (fun g => ConcreteCategory.hom (g.app q)) (φ.2 k n θ σ))

/-- The component at an object `d` of a homotopy coherent natural transformation `φ` from `F` to
`G`: the map `F(d) ⟶ G(d)` that `φ` assigns to the chain of length zero at `d`. -/
def coherentNat.component {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) (d : D) :
    F.obj d ⟶ G.obj d :=
  lift (𝟙 _) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ φ.1 0 (ComposableArrows.mk₀ d)

/-- Evaluation at a vertex `x` of `F(d)` is the map of the universal family on the chain of
length zero at `d`, restricted to `x`. -/
theorem coherentNat.universal_evalAt {F G : D ⥤ SSet.{u}} (d : D) (x : F.obj d _⦋0⦌) :
    lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
        coherentNat.universal F G 0 (ComposableArrows.mk₀ d) =
      coherentNat.evalAt d x := by
  ext q φ
  rfl

end Universal

section CoherentHom

variable {n : ℕ} {D : Type} [SmallCategory D]

/-- The n-uple simplicial space of homotopy coherent transformations between two diagrams `F`,
`G` of simplicial sets on `D`, along a functor `P` from `D` to multi-indices: its level at a
multi-index `k` is the simplicial set of homotopy coherent natural transformations from the
diagram `d ↦ F(d) × Θ(k)_{P d}` to `G`, where `Θ(k)` is the walking cell of multi-index `k`, and
a morphism of multi-indices `k ⟶ k'` acts through the walking cells. -/
def coherentHom (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (F G : D ⥤ SSet.{u}) :
    NUpleSimplicialSpace.{u} n where
  obj k := coherentNat (F ⊗ (P ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) G
  map f := coherentNat.precomp
    (F ◁ Functor.whiskerLeft P ((NUpleSimplicialSpace.cell.{u} n).map f.unop)) G
  map_id k := by
    rw [unop_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id',
      MonoidalCategory.whiskerLeft_id, coherentNat.precomp_id]
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, coherentNat.precomp_comp]

/-- Evaluation of coherent transformations at an object `d` of `D` and a vertex `x` of `F(d)`,
on the spaces of objects: the map from the level `(0, …, 0)` of `coherentHom P F G` to `G(d)`
that evaluates at `x` paired with the unique cell of multi-index `P d` of the walking cell of
multi-index `(0, …, 0)`, a point. -/
def coherentHom.evalAt (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) {F G : D ⥤ SSet.{u}} (d : D)
    (x : F.obj d _⦋0⦌) : (coherentHom P F G).core ⟶ G.obj d :=
  coherentNat.evalAt (F := F ⊗ (P ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    d ⟨x, ULift.up (Quot.mk _ (toZero (P.obj d).unop))⟩

end CoherentHom

variable {n : ℕ}

/-- The n-uple simplicial space of symmetric monoidal functors between two functors `A`, `B` from
Segal's category `Γ` to n-uple simplicial spaces.  For symmetric monoidal (∞,n)-categories `A`, `B`
its objects are the symmetric monoidal functors from `A` to `B`, up to isomorphism
(`HigherCat.symmMonoidalFun.exists_equiv_monoidalClasses`), and it has the universal property that
characterises the (∞,n)-category of these functors
(`HigherCat.symmMonoidalFun.exists_equiv_monoidalFunctors`): naturally in an (∞,n)-category `E`, the
isomorphism classes of functors from `E` to it are those of the functors from `E × A` to `B` that
are symmetric monoidal in `A`.

Its level at `k` is the simplicial set of homotopy coherent transformations from
`(⟨m⟩, l) ↦ A⟨m⟩_l × Θ(k)_l` to `(⟨m⟩, l) ↦ B⟨m⟩_l`, where `Θ(k)_l` is the set of morphisms of
multi-indices from `l` to `k`, two of them identified when they agree up to a direction in which
they are constant.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: defined for all A, B; the quotient of the morphisms to k is the walking k-cell (the represented object collapsed over objects, as globularity requires); it models the (∞,n)-category of symmetric monoidal functors when A, B are symmetric monoidal and B has values in complete n-fold Segal spaces. -/
def symmMonoidalFun (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.{u} n :=
  coherentHom (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (Functor.uncurry.obj A) (Functor.uncurry.obj B)

/-- The object of `symmMonoidalFun A B` given by a natural transformation `F` from `A` to `B`. -/
def symmMonoidalFun.ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    (symmMonoidalFun A B).Obj :=
  coherentNat.ofNatTrans (fst _ _ ≫ Functor.uncurry.map F)

/-- The vertex at which the evaluation functor at an object `p` of `A⟨1⟩` evaluates the cells of
multi-index `k`: the degenerate cell of `p` of multi-index `k`, paired with the cell of the
identity of `k` of the walking cell. -/
def symmMonoidalFun.evalVertex (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).obj
        (((1 : ℕ), k) : SegalGamma × _)) _⦋0⦌ :=
  ⟨((A.obj (1 : ℕ)).map (toZero k.unop).op).app _ p, ULift.up (Quot.mk _ (𝟙 k.unop))⟩

/-- The vertices at which the evaluation functor evaluates are compatible with the morphisms
of multi-indices: for `f : k ⟶ k'`, composition with `f` in the factor `Θ(k')_l` sends the
vertex of `k'` to the image of the vertex of `k` under the arrow `(⟨1⟩, k) ⟶ (⟨1⟩, k')`. -/
theorem symmMonoidalFun.evalVertex_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    ((Functor.uncurry.obj A ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((NUpleSimplicialSpace.cell.{u} n).map f.unop)).app
          (((1 : ℕ), k') : SegalGamma × _)).app _ (symmMonoidalFun.evalVertex A p k') =
      (((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).map
          ((Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ).map f)).app _)
        (symmMonoidalFun.evalVertex A p k) := by
  refine Prod.ext ?_ ?_
  · have h : (toZero k'.unop).op = (toZero k.unop).op ≫ f :=
      Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    show ((A.obj (1 : ℕ)).map (toZero k'.unop).op).app _ p =
      ((A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app k ≫ (A.obj (1 : ℕ)).map f).app _
        (((A.obj (1 : ℕ)).map (toZero k.unop).op).app _ p)
    rw [h, Functor.map_comp, A.map_id]
    rfl
  · show ULift.up (Quot.mk _ (𝟙 k'.unop ≫ f.unop)) = ULift.up (Quot.mk _ (f.unop ≫ 𝟙 k.unop))
    rw [Category.id_comp, Category.comp_id]

/-- At the multi-index `(0, …, 0)` the vertex is `p` itself, paired with the cell of the unique
morphism to `(0, …, 0)`. -/
theorem symmMonoidalFun.evalVertex_zeroIndex (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) :
    symmMonoidalFun.evalVertex A p (op (zeroIndex n)) =
      ⟨p, ULift.up (Quot.mk _ (toZero (zeroIndex n)))⟩ := by
  have h0 : toZero (zeroIndex n) = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  refine Prod.ext ?_ ?_
  · show ((A.obj (1 : ℕ)).map (toZero (zeroIndex n)).op).app _ p = p
    rw [h0, op_id, CategoryTheory.Functor.map_id]
    rfl
  · exact congrArg (fun f => ULift.up (Quot.mk _ f)) h0.symm

/-- The maps of the evaluation functor at an object `p` of `A⟨1⟩`: on a chain
`k₀ ⟶ ⋯ ⟶ k_m` of multi-indices, the map from the product of the level `k₀` of
`symmMonoidalFun A B` with `Δ[m]` to the level `k_m` of `B⟨1⟩` that evaluates the map of a cell
on the chain `(⟨1⟩, k₀) ⟶ ⋯ ⟶ (⟨1⟩, k_m)` at the degenerate cell of `p` of multi-index `k₀`
paired with the cell of the identity of `k₀`. -/
def symmMonoidalFun.evalFamily {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    CoherentFamily (symmMonoidalFun A B) (B.obj (1 : ℕ)) Δ[0] :=
  fun m σ =>
    lift (SSet.const (symmMonoidalFun.evalVertex A p σ.left))
        (lift (snd _ _ ≫ fst _ _) (fst _ _)) ≫
      coherentNat.universal _ (Functor.uncurry.obj B) m
        (σ ⋙ Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ)

/-- On the arrows `(⟨1⟩, k) ⟶ (⟨1⟩, k')` the diagram of `B` over the product category is the
n-uple simplicial space `B⟨1⟩`. -/
theorem symmMonoidalFun.uncurry_map_sectR (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k') :
    (Functor.uncurry.obj B).map
        ((Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ).map g) =
      (B.obj (1 : ℕ)).map g := by
  show (B.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app k ≫ (B.obj (1 : ℕ)).map g = _
  rw [B.map_id]
  exact Category.id_comp _

/-- The maps of the evaluation functor form a coherent family. -/
theorem symmMonoidalFun.evalFamily_isCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalFamily B p).IsCoherent := by
  intro k m θ σ
  ext q ⟨Z, t, u⟩
  have h := congrArg
    (fun g => g (⟨(SSet.const (symmMonoidalFun.evalVertex A p σ.left)).app q u, t,
      SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩ :
        (_ ⊗ Δ[k] ⊗ SSet.stdSimplex.obj q.unop).obj q))
    (congrArg (fun g => ConcreteCategory.hom (g.app q)) (Z.2 k m θ
      (σ ⋙ Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ)))
  refine Eq.trans ?_ h
  have e1 := symmMonoidalFun.uncurry_map_sectR B
    (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
  have e2 := congrArg (fun g : Δ[0] ⟶ _ => g.app q u)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (symmMonoidalFun.evalVertex_map A p
      (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))).trans (SSet.const_comp _ _).symm))
  exact congrArg₂
    (fun (G' : (B.obj (1 : ℕ)).obj (σ.obj (θ.toOrderHom (Fin.last k))) ⟶
        (B.obj (1 : ℕ)).obj σ.right)
      (v : ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj
          σ.left.unop)).obj (((1 : ℕ), σ.obj (θ.toOrderHom 0)) : SegalGamma × _)).obj q) =>
      G'.app q ((Z.1 k ((nerve _).map θ.op
        (σ ⋙ Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ))).app q
          ⟨v, t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩)) e1.symm e2

/-- The evaluation functor at an object `p` of `A⟨1⟩`: the functor `Z ↦ Z(p)` from the n-uple
simplicial space of symmetric monoidal functors `symmMonoidalFun A B` to `B⟨1⟩`, as a homotopy
coherent map of n-uple simplicial spaces, that is, a homotopy coherent natural transformation
over the category of multi-indices.  Functors from an (∞,n)-category `E` to `symmMonoidalFun A B`
are the functors from `E × A` to `B` that are symmetric monoidal in `A`, and such a functor followed
by the evaluation at `p` is its restriction to `E × {p}`:
`HigherCat.symmMonoidalFun.exists_equiv_eval`.

Convention: p is any object of A⟨1⟩ and A, B are arbitrary, wider than the point of a bordism category; like the cells of the functor category, a functor between (∞,n)-categories is a homotopy coherent natural transformation of n-uple simplicial spaces, a vertex of `coherentNat` over the multi-indices. 

The component of the evaluation at a multi-index `k` sends a cell `Z` of `symmMonoidalFun A B` of
multi-index `k`, a homotopy coherent transformation from `(⟨j⟩, l) ↦ A⟨j⟩_l × Θ(k)_l` to `B`, to the
value of `Z` at the degenerate cell of `p` of multi-index `k` paired with the cell of the identity
of `k`, a cell of `B⟨1⟩` of multi-index `k`; on a chain `k₀ ⟶ ⋯ ⟶ k_m` of multi-indices its map
evaluates the map of `Z` on the chain `(⟨1⟩, k₀) ⟶ ⋯ ⟶ (⟨1⟩, k_m)` in the same way.  For the bordism
category and the point it is the functor `Z ↦ Z(∗)` that the cobordism hypothesis speaks about.  On
isomorphism classes it sends a symmetric monoidal functor `F` to the class of `F(p)`
(`HigherCat.symmMonoidalFun.exists_equiv_evalObj`).

See more: standard textbooks -/
def symmMonoidalFun.eval {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    (coherentNat (symmMonoidalFun A B) (B.obj (1 : ℕ))) _⦋0⦌ :=
  ⟨symmMonoidalFun.evalFamily B p, symmMonoidalFun.evalFamily_isCoherent B p⟩

/-- Evaluation of symmetric monoidal functors at an object `p` of `A⟨1⟩`, as a map of spaces of
objects: the component at the multi-index `(0, …, 0)` of the evaluation functor
`symmMonoidalFun.eval B p`.  On isomorphism classes it sends a symmetric monoidal functor `F` to its
value `F(p)`: `HigherCat.symmMonoidalFun.exists_equiv_evalObj`.  It maps the space of objects of
`symmMonoidalFun A B` to the space of objects of `B⟨1⟩` and sends a homotopy coherent map `Z` of
`Γ`-objects to its value at `p`; it is the effect of the evaluation functor on objects and on the
paths between them.  For a family `g` of symmetric monoidal functors with parameters in a space `K`,
that is, for a functor from `K × A` to `B`, the map `g ≫ evalObj B p` is the restriction of this
functor to `K × {p}`: `HigherCat.symmMonoidalFun.exists_equiv_comp_evalObj`.

See more: standard textbooks
Convention: the space of objects of an n-uple simplicial space is its level (0, …, 0) (`core`), as for n-fold Segal spaces, and the map is defined for all A, B and p; only for complete n-fold Segal spaces is that space the underlying ∞-groupoid. -/
def symmMonoidalFun.evalObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun A B).core ⟶ (B.obj (1 : ℕ)).core :=
  coherentNat.component (symmMonoidalFun.eval B p) (op (zeroIndex n))

/-- On the spaces of objects the evaluation functor is the evaluation of homotopy coherent
transformations at the object `(⟨1⟩, (0, …, 0))` and the vertex `p`. -/
theorem symmMonoidalFun.evalObj_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    symmMonoidalFun.evalObj B p =
      coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
        (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) p := by
  have h := coherentNat.universal_evalAt (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B) (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _)
    (symmMonoidalFun.evalVertex A p (op (zeroIndex n)))
  refine Eq.trans ?_ (h.trans ?_)
  · ext q Z
    rfl
  · rw [symmMonoidalFun.evalVertex_zeroIndex]
    rfl

/-- Evaluation of symmetric monoidal functors at a cell `p` of `A⟨1⟩` of any multi-index `k`:
the map from the space of objects of `symmMonoidalFun A B` to the level `k` of `B⟨1⟩` that sends
a homotopy coherent map `Z` of `Γ`-objects to its value at the vertex `p` of the level `k` of
`A⟨1⟩`.  For a bordism category and the multi-index `(1, …, 1)` it is the value of a field
theory on a bordism of the top dimension. On homotopy classes it sends a symmetric monoidal functor
`F` to the class of `F(p)`, by `HigherCat.symmMonoidalFun.exists_equiv_evalAt`.

See more: lurie-classification-tft-cobordism-hypothesis p.13
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: the cell is a vertex p of the level k of the source, for any multi-index k; the map is defined on the space of objects of the functor space and takes values in the level k of the target; at the multi-index (0, …, 0) it is the evaluation at an object. -/
def symmMonoidalFun.evalAt {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun A B).core ⟶ (B.obj (1 : ℕ)).obj k :=
  coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
    (((1 : ℕ), k) : SegalGamma × _) p

end HigherCat
