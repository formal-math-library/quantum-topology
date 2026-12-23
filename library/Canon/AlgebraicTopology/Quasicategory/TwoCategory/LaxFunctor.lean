import Canon.AlgebraicTopology.Quasicategory.Seq

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory

/-- An (∞,2)-category recorded by `Seq•(S) : Δᵒᵖ → 1-Cat`: `Seq_n(S) = S _⦋n⦌` is a
simplicial space.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
abbrev BisimplicialSpace : Type (u + 1) := SimplicialObject (SimplicialObject TopCat.{u})

namespace SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- A *1-full subcategory*: a set of isomorphism classes of objects and a set of components of
edges containing every invertible edge and closed under composition.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.6, p. 19.
Catalogue: rt-def-1-full-subcategory. -/
structure OneFullSubcategory where
  /-- The objects, as path components of `X₀`. -/
  obj : Set (ZerothHomotopy (X _⦋0⦌))
  /-- The morphisms, as path components of `X₁`. -/
  hom : Set (ZerothHomotopy (X _⦋1⦌))
  mk_mem_of_isInvertible : ∀ f : X _⦋1⦌, X.IsInvertible f → ZerothHomotopy.mk f ∈ hom
  comp_mem : ∀ s : X _⦋2⦌, ZerothHomotopy.mk (X.δ 2 s) ∈ hom →
    ZerothHomotopy.mk (X.δ 0 s) ∈ hom → ZerothHomotopy.mk (X.δ 1 s) ∈ hom

namespace OneFullSubcategory

/-- The 1-full subcategory with all objects and all morphisms.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.6, p. 19.
Catalogue: rt-def-1-full-subcategory. -/
instance : Top X.OneFullSubcategory :=
  ⟨⟨Set.univ, Set.univ, fun _ _ => trivial, fun _ _ _ => trivial⟩⟩

variable {X}

/-- The (∞,1)-category `C'` of a 1-full subcategory: `Seq_n(C')` is the subspace of `n`-simplices
all of whose vertices lie in `C.obj` and all of whose edges `i ≤ j` lie in `C.hom`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.6, p. 19.
Catalogue: rt-def-1-full-subcategory. -/
def toSimplicialObject (C : X.OneFullSubcategory) : SimplicialObject TopCat.{u} where
  obj n := TopCat.of {a : X.obj n //
    (∀ i, ZerothHomotopy.mk (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op a) ∈ C.obj) ∧
      ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
        ZerothHomotopy.mk (X.map (mkOfLe i j h).op a) ∈ C.hom}
  map {n m} θ := TopCat.ofHom ⟨fun a => ⟨X.map θ a.1, fun i => by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp]
      exact a.2.1 (θ.unop.toOrderHom i), fun i j h => by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp]
      have e : θ ≫ (mkOfLe i j h).op = (mkOfLe (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
          (θ.unop.toOrderHom.monotone h)).op :=
        Quiver.Hom.unop_inj
          (Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k <;> rfl)))
      rw [e]
      exact a.2.2 _ _ _⟩, ((X.map θ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id n := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_id n) a.1
  map_comp θ θ' := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_comp θ θ') a.1

/-- The inclusion functor `C' → X` of a 1-full subcategory.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.6, p. 19.
Catalogue: rt-def-1-full-subcategory. -/
def ι (C : X.OneFullSubcategory) : C.toSimplicialObject ⟶ X where
  app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  naturality _ _ _ := rfl

end OneFullSubcategory

end SimplicialObject

namespace BisimplicialSpace

variable (S : BisimplicialSpace.{u})

/-- The objects of `S`: points of `Seq₀(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
abbrev Obj : Type u := (S _⦋0⦌) _⦋0⦌

/-- The column `[n] ↦ Seq_n(S)_k`; at `k = 0` it is `S^{1-Cat}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
abbrev column (k : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{u} := (Functor.flip S).obj k

/-- The underlying (∞,1)-category `S^{1-Cat}`, `Seq_n(S^{1-Cat}) = Seq_n(S)^{Spc}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
abbrev oneCategory : SimplicialObject TopCat.{u} := S.column (op ⦋0⦌)

/-- An object `x` as the degenerate point of `Seq₀(S)_k`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
def deg (k : SimplexCategoryᵒᵖ) (x : S.Obj) : (S.column k) _⦋0⦌ :=
  (S _⦋0⦌).map (SimplexCategory.const k.unop ⦋0⦌ 0).op x

/-- The Hom-category `Maps_S(x, y) = Seq₁(S) ×_{Seq₀(S) × Seq₀(S)} {(x, y)}`: at level `k`,
the homotopy fibre of `(d₁, d₀) : Seq₁(S)_k → Seq₀(S)_k × Seq₀(S)_k` over the
degenerate `(x, y)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.7, p. 438.
Catalogue: rt-def-objects-hom-categories-category. -/
def homCategory (x y : S.Obj) : SimplicialObject TopCat.{u} where
  obj k := (S.column k).maps (S.deg k x) (S.deg k y)
  map {k l} θ :=
    have h (z : S.Obj) : (S _⦋0⦌).map θ (S.deg k z) = S.deg l z := by
      rw [deg, deg, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun g => (S _⦋0⦌).map g z) (Quiver.Hom.unop_inj (eq_const_to_zero _))
    let m := SimplicialObject.mapsMap ((Functor.flip S).map θ) (S.deg k x) (S.deg k y)
    TopCat.ofHom ⟨fun φ =>
        ⟨(m φ).1, (m φ).2.1, (m φ).2.2.trans (congrArg₂ Prod.mk (h x) (h y))⟩,
      (continuous_subtype_val.comp m.continuous).subtype_mk _⟩
  map_id k := by
    refine TopCat.ext fun φ => ?_
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext ?_ ?_) (Prod.ext ?_ rfl))
    · exact ConcreteCategory.congr_hom ((S _⦋0⦌).map_id k) _
    · exact ConcreteCategory.congr_hom ((S _⦋0⦌).map_id k) _
    · exact ConcreteCategory.congr_hom ((S _⦋1⦌).map_id k) _
  map_comp θ θ' := by
    refine TopCat.ext fun φ => ?_
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext ?_ ?_) (Prod.ext ?_ rfl))
    · exact ConcreteCategory.congr_hom ((S _⦋0⦌).map_comp θ θ') _
    · exact ConcreteCategory.congr_hom ((S _⦋0⦌).map_comp θ θ') _
    · exact ConcreteCategory.congr_hom ((S _⦋1⦌).map_comp θ θ') _

/-- The functor `Maps_S(x, y) → Maps_T(F x, F y)` induced by `F : S → T` (GR (2.4)): at level
`k`, the mapping-space map of the column map `[n] ↦ Seq_n(F)_k` at `deg k x`, `deg k y`,
transported along `Seq₀(F)_k (deg k z) = deg k (F z)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3.1, p. 439.
Catalogue: rt-def-fully-faithful-functor. -/
def homCategoryMap {S T : BisimplicialSpace.{u}} (F : S ⟶ T) (x y : S.Obj) :
    S.homCategory x y ⟶
      T.homCategory ((F.app (op ⦋0⦌)).app (op ⦋0⦌) x)
        ((F.app (op ⦋0⦌)).app (op ⦋0⦌) y) where
  app k :=
    have h (z : S.Obj) :
        (F.app (op ⦋0⦌)).app k (S.deg k z) =
          T.deg k ((F.app (op ⦋0⦌)).app (op ⦋0⦌) z) := by
      have e := ConcreteCategory.congr_hom
        ((F.app (op ⦋0⦌)).naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) z
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
      exact e
    let m := SimplicialObject.mapsMap (((flipFunctor _ _ _).map F).app k) (S.deg k x) (S.deg k y)
    TopCat.ofHom ⟨fun φ =>
        ⟨(m φ).1, (m φ).2.1, (m φ).2.2.trans (congrArg₂ Prod.mk (h x) (h y))⟩,
      (continuous_subtype_val.comp m.continuous).subtype_mk _⟩
  naturality k l θ := by
    refine TopCat.ext fun φ => ?_
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext ?_ ?_) (Prod.ext ?_ rfl))
    · exact ConcreteCategory.congr_hom ((F.app (op ⦋0⦌)).naturality θ) _
    · exact ConcreteCategory.congr_hom ((F.app (op ⦋0⦌)).naturality θ) _
    · exact ConcreteCategory.congr_hom ((F.app (op ⦋1⦌)).naturality θ) _

/-- `F : S → T` is *fully faithful* if `Seq₁(S) → Seq₁(T) ×_{Seq₀(T)²} Seq₀(S)²` is
an equivalence: levelwise in `k`, every column map `[n] ↦ Seq_n(F)_k` is fully faithful.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3.1, p. 439.
Catalogue: rt-def-fully-faithful-functor. -/
def IsFullyFaithful {S T : BisimplicialSpace.{u}} (F : S ⟶ T) : Prop :=
  ∀ k, SimplicialObject.IsFullyFaithful (((flipFunctor _ _ _).map F).app k)

/-- The full sub-(∞,2)-category on a set `P` of components of objects: `Seq_n` at level `k` is
the subspace of simplices all of whose vertices (outer `i`, inner `j`) lie in `P`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.8, p. 498.
Catalogue: rt-not-funct-r-c-right-lax-funct-l-c-left-lax-maps-2-cat-r-c-maps-2. -/
def fullSubcategory (P : Set (ZerothHomotopy S.Obj)) : BisimplicialSpace.{u} where
  obj n :=
    { obj k := TopCat.of {a : (S.obj n).obj k //
        ∀ (i : Fin (n.unop.len + 1)) (j : Fin (k.unop.len + 1)),
          ZerothHomotopy.mk ((S _⦋0⦌).map (SimplexCategory.const ⦋0⦌ k.unop j).op
            ((S.map (SimplexCategory.const ⦋0⦌ n.unop i).op).app k a)) ∈ P}
      map {k l} θ := TopCat.ofHom ⟨fun a => ⟨(S.obj n).map θ a.1, fun i j => by
          have e := ConcreteCategory.congr_hom
            ((S.map (SimplexCategory.const ⦋0⦌ n.unop i).op).naturality θ) a.1
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
          rw [e, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact a.2 i (θ.unop.toOrderHom j)⟩,
        (((S.obj n).map θ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      map_id k := by
        ext a
        exact ConcreteCategory.congr_hom ((S.obj n).map_id k) a.1
      map_comp θ θ' := by
        ext a
        exact ConcreteCategory.congr_hom ((S.obj n).map_comp θ θ') a.1 }
  map {n m} θ :=
    { app k := TopCat.ofHom ⟨fun a => ⟨(S.map θ).app k a.1, fun i j => by
          rw [← ConcreteCategory.comp_apply ((S.map θ).app k), ← NatTrans.comp_app,
            ← S.map_comp]
          exact a.2 (θ.unop.toOrderHom i) j⟩,
        (((S.map θ).app k).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      naturality k l φ := by
        ext a
        exact ConcreteCategory.congr_hom ((S.map θ).naturality φ) a.1 }
  map_id n := by
    refine NatTrans.ext (funext fun k => ?_)
    ext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id n) k) a.1
  map_comp θ θ' := by
    refine NatTrans.ext (funext fun k => ?_)
    ext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_comp θ θ') k) a.1

/-- The inclusion functor `S.fullSubcategory P → S`: `Subtype.val` at every bidegree.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.8, p. 498.
Catalogue: rt-not-funct-r-c-right-lax-funct-l-c-left-lax-maps-2-cat-r-c-maps-2. -/
def fullSubcategoryι (P : Set (ZerothHomotopy S.Obj)) : S.fullSubcategory P ⟶ S where
  app _ :=
    { app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

end BisimplicialSpace

end CategoryTheory
