import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.SymmetricMonoidal

/-!
# The Cartesian operad of infinity-categories

The infinity-categories of one universe form a simplicial coloured operad: an operation from
finitely many infinity-categories to another one is a functor out of their product, and the
space of operations is the core of the infinity-category of these functors.  Its category of
operators is a simplicial category over pointed finite sets; the homotopy coherent nerve of the
latter is the operadic nerve, a simplicial set over `N(Fin_*)`.

## Main definitions

* `InfinityCat.piSSet X`: the product of a family of simplicial sets, taken pointwise.
* `InfinityCat.CatFamily`: the simplicial category of operators, whose objects are the finite
  families of infinity-categories.
* `InfinityCat.CatInftyTimes`: the Cartesian operad of infinity-categories, the coherent nerve
  of `InfinityCat.CatFamily`, with `InfinityCat.CatInftyTimes.proj` to `N(Fin_*)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-! ### Products of families of simplicial sets -/

section Pi

variable {ι : Type} (X : ι → SSet.{u})

/-- The product of a family of simplicial sets: a simplex is a family of simplices of the
members, all of the same dimension. -/
def piSSet : SSet.{u} where
  obj d := ∀ i, (X i).obj d
  map g := ↾fun x i => (X i).map g (x i)
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact funext fun i => (X i).map_id_apply d (x i)
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact funext fun i => (X i).map_comp_apply g h (x i)

variable {X}

/-- The projection of the product of a family to a member. -/
def piSSetProj (i : ι) : piSSet X ⟶ X i where
  app _ := ↾fun x => x i

/-- The map to the product of a family with given components. -/
def piSSetLift {A : SSet.{u}} (f : ∀ i, A ⟶ X i) : A ⟶ piSSet X where
  app d := ↾fun a i => (f i).app d a
  naturality d d' g := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    exact funext fun i => NatTrans.naturality_apply (f i) g a

theorem piSSetLift_proj {A : SSet.{u}} (f : ∀ i, A ⟶ X i) (i : ι) :
    piSSetLift f ≫ piSSetProj i = f i :=
  rfl

theorem piSSet_hom_ext {A : SSet.{u}} {f g : A ⟶ piSSet X}
    (h : ∀ i, f ≫ piSSetProj i = g ≫ piSSetProj i) : f = g := by
  ext d a
  exact funext fun i => ConcreteCategory.congr_hom (congr_app (h i) d) a

/-- An edge of a product whose components are invertible is invertible. -/
theorem IsInvertibleEdge.of_pi {p q : (piSSet X) _⦋0⦌} {e : Edge p q}
    (h : ∀ i, IsInvertibleEdge (e.map (piSSetProj i))) : IsInvertibleEdge e := by
  choose g l c d using h
  exact ⟨Edge.mk (fun i => (g i).edge) (funext fun i => (g i).src_eq)
      (funext fun i => (g i).tgt_eq),
    Edge.mk (fun i => (l i).edge) (funext fun i => (l i).src_eq) (funext fun i => (l i).tgt_eq),
    ⟨Edge.CompStruct.mk (fun i => (c i).some.simplex) (funext fun i => (c i).some.d₂)
      (funext fun i => (c i).some.d₀) (funext fun i => (c i).some.d₁)⟩,
    ⟨Edge.CompStruct.mk (fun i => (d i).some.simplex) (funext fun i => (d i).some.d₂)
      (funext fun i => (d i).some.d₀) (funext fun i => (d i).some.d₁)⟩⟩

end Pi

/-! ### The simplicial category of operators -/

/-- The objects of the category of operators of the Cartesian operad: a natural number `n` and
`n` infinity-categories of the universe `u`. -/
def CatFamily : Type (u + 1) :=
  Σ n : ℕ, (Fin n → CatObj.{u})

namespace CatFamily

/-- The number of members of a family. -/
abbrev card (X : CatFamily.{u}) : ℕ :=
  X.1

/-- The simplicial set of the `i`-th member of a family. -/
abbrev member (X : CatFamily.{u}) (i : Fin X.card) : SSet.{u} :=
  (X.2 i).carrier

/-- The composite of two maps of pointed finite sets, recorded as partial maps. -/
abbrev compIndex {l m n : ℕ} (α : Fin l → Option (Fin m)) (β : Fin m → Option (Fin n)) :
    Fin l → Option (Fin n) :=
  fun i => (α i).bind β

/-- The source of the operation with index `j` of a morphism over the map `α` of pointed sets:
the product of the members that `α` sends to `j`. -/
abbrev inputs (X : CatFamily.{u}) {n : ℕ} (α : Fin X.card → Option (Fin n)) (j : Fin n) :
    SSet.{u} :=
  piSSet fun i : {i : Fin X.card // α i = some j} => X.member i.1

/-- The mapping space between two families: a simplex is a map `α` of pointed finite sets
together with, for every member `Y j`, a simplex of the core of the infinity-category of
functors to `Y j` from the product of the members that `α` sends to `j`. -/
noncomputable def mapObj (X Y : CatFamily.{u}) : SSet.{u} where
  obj d := Σ α : Fin X.card → Option (Fin Y.card),
    ∀ j, (core (sHom (X.inputs α j) (Y.member j)) : SSet.{u}).obj d
  map g := ↾fun s => ⟨s.1, fun j =>
    (core (sHom (X.inputs s.1 j) (Y.member j)) : SSet.{u}).map g (s.2 j)⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j =>
      (core (sHom (X.inputs s.1 j) (Y.member j)) : SSet.{u}).map_id_apply d (s.2 j))
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j =>
      (core (sHom (X.inputs s.1 j) (Y.member j)) : SSet.{u}).map_comp_apply g h (s.2 j))

variable {W X Y Z : CatFamily.{u}}

/-- The value of a simplex of a simplicial set of maps on a simplex of the source. -/
abbrev evalSimplex {A B : SSet.{u}} {d : SimplexCategoryᵒᵖ} (s : (sHom A B).obj d)
    (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : A.obj c) : B.obj c :=
  (Functor.HomObj.app s c f) x

theorem mapObj_ext {d : SimplexCategoryᵒᵖ} {s t : (mapObj X Y).obj d} (h : s.1 = t.1)
    (h' : ∀ (j : Fin Y.card) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : (X.inputs t.1 j).obj c),
      evalSimplex (s.2 j).1 c f (fun q => x ⟨q.1, h ▸ q.2⟩) = evalSimplex (t.2 j).1 c f x) :
    s = t := by
  obtain ⟨α, s⟩ := s
  obtain ⟨β, t⟩ := t
  obtain rfl : α = β := h
  refine Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_))
  refine Functor.functorHom_ext fun c f => ?_
  ext x
  exact h' j c f x

/-- The projection from the inputs of a composite with index `k` to the inputs of the first map
with an index `j` that the second sends to `k`. -/
def restrictInputs (X : CatFamily.{u}) {m n : ℕ} (α : Fin X.card → Option (Fin m))
    (β : Fin m → Option (Fin n)) (k : Fin n) (p : {j : Fin m // β j = some k}) :
    X.inputs (compIndex α β) k ⟶ X.inputs α p.1 :=
  piSSetLift fun q => piSSetProj
    (X := fun i : {i : Fin X.card // compIndex α β i = some k} => X.member i.1) ⟨q.1, by
      change (α q.1).bind β = some k
      rw [q.2]
      exact p.2⟩

/-- Simplices of functors out of the products with index `j`, for the `j` that `β` sends to
`k`, together give one out of the product of all members that the composite sends to `k`. -/
noncomputable def gather (X Y : CatFamily.{u}) {n : ℕ} (α : Fin X.card → Option (Fin Y.card))
    (β : Fin Y.card → Option (Fin n)) (k : Fin n) :
    piSSet (fun p : {j : Fin Y.card // β j = some k} => sHom (X.inputs α p.1) (Y.member p.1)) ⟶
      sHom (X.inputs (compIndex α β) k) (Y.inputs β k) where
  app d := ↾fun s =>
    { app := fun c f => ↾fun x p =>
        evalSimplex (s p) c f ((restrictInputs X α β k p).app c x)
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact funext fun p => ConcreteCategory.congr_hom (Functor.HomObj.naturality (s p) g f)
          ((restrictInputs X α β k p).app c x) }
  naturality _ _ _ := rfl

/-- The operation with index `k` of the composite of two simplices of mapping spaces. -/
noncomputable def compSimplex {d : SimplexCategoryᵒᵖ} (s : (mapObj X Y).obj d)
    (t : (mapObj Y Z).obj d) (k : Fin Z.card) :
    (sHom (X.inputs (compIndex s.1 t.1) k) (Z.member k)).obj d :=
  (sHomComp _ _ _).app d ((gather X Y s.1 t.1 k).app d (fun p => (s.2 p.1).1), (t.2 k).1)

theorem compSimplex_mem_core {d : SimplexCategoryᵒᵖ} (s : (mapObj X Y).obj d)
    (t : (mapObj Y Z).obj d) (k : Fin Z.card) :
    compSimplex s t k ∈ (core _).obj d := by
  intro e
  let P := piSSet fun p : {j : Fin Y.card // t.1 j = some k} =>
    sHom (X.inputs s.1 p.1) (Y.member p.1)
  let φ : (P ⊗ sHom (Y.inputs t.1 k) (Z.member k) : SSet.{u}) ⟶
      sHom (X.inputs (compIndex s.1 t.1) k) (Z.member k) :=
    (gather X Y s.1 t.1 k ▷ _) ≫ sHomComp _ _ _
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (P ⊗ sHom (Y.inputs t.1 k) (Z.member k) : SSet.{u}))
      (P.map e.op (fun p => (s.2 p.1).1), (sHom _ _).map e.op (t.2 k).1))
    (IsInvertibleEdge.of_pi fun p => isInvertibleEdge_of_edge_eq rfl ((s.2 p.1).2 e))
    (isInvertibleEdge_of_edge_eq rfl ((t.2 k).2 e))).map φ)
  exact NatTrans.naturality_apply φ e.op
    (show (P ⊗ sHom (Y.inputs t.1 k) (Z.member k) : SSet.{u}).obj d from
      (fun p => (s.2 p.1).1, (t.2 k).1))

/-- The composition of the simplicial category of operators. -/
noncomputable def mapComp (X Y Z : CatFamily.{u}) :
    mapObj X Y ⊗ mapObj Y Z ⟶ mapObj X Z where
  app d := ↾fun st =>
    ⟨compIndex st.1.1 st.2.1, fun k => ⟨compSimplex st.1 st.2 k, compSimplex_mem_core _ _ k⟩⟩
  naturality d d' g := by
    ext ⟨s, t⟩
    exact mapObj_ext rfl fun j c f x => rfl

/-- The operation with index `j` of the identity of a family: the projection. -/
noncomputable def idSimplex (X : CatFamily.{u}) (j : Fin X.card) (d : SimplexCategoryᵒᵖ) :
    (sHom (X.inputs (fun i => some i) j) (X.member j)).obj d :=
  Functor.HomObj.ofNatTrans
    (piSSetProj (X := fun i : {i : Fin X.card // some i = some j} => X.member i.1) ⟨j, rfl⟩)

theorem idSimplex_mem_core (X : CatFamily.{u}) (j : Fin X.card) :
    idSimplex X j (op ⦋0⦌) ∈ (core _).obj (op ⦋0⦌) :=
  (homEquiv' _ _).apply_symm_apply (idSimplex X j (op ⦋0⦌)) ▸ CatObj.homEquiv'_mem_core _

/-- The identities of the simplicial category of operators. -/
noncomputable def mapId (X : CatFamily.{u}) : 𝟙_ SSet.{u} ⟶ mapObj X X :=
  (SSet.unitHomEquiv _).symm ⟨fun i => some i, fun j => ⟨idSimplex X j _, idSimplex_mem_core X j⟩⟩

theorem compIndex_assoc {l m n o : ℕ} (α : Fin l → Option (Fin m)) (β : Fin m → Option (Fin n))
    (γ : Fin n → Option (Fin o)) :
    compIndex (compIndex α β) γ = compIndex α (compIndex β γ) :=
  funext fun i => Option.bind_assoc (α i) β γ

/-- The simplicial sets of morphisms of families, with their composition. -/
noncomputable instance enrichedCategory : EnrichedCategory SSet.{u} CatFamily.{u} where
  Hom := mapObj
  id := mapId
  comp := mapComp
  id_comp X Y := by
    ext d ⟨α, s⟩
    refine mapObj_ext (funext fun i => rfl) fun j c f x => ?_
    rfl
  comp_id X Y := by
    ext d ⟨α, s⟩
    refine mapObj_ext (funext fun i => ?_) fun j c f x => ?_
    · exact Option.bind_fun_some (α i)
    · rfl
  assoc W X Y Z := by
    ext d ⟨r, s, t⟩
    exact mapObj_ext (compIndex_assoc r.1 s.1 t.1) fun j c f x => rfl

/-- The category of operators: a morphism is a vertex of the mapping space, that is a map `α`
of pointed finite sets and a functor to each `Y j` from the product of the members that `α`
sends to `j`. -/
noncomputable instance category : Category.{u} CatFamily.{u} where
  Hom X Y := (mapObj X Y) _⦋0⦌
  id X := (mapId X).app (op ⦋0⦌) PUnit.unit
  comp f g := (mapComp _ _ _).app (op ⦋0⦌) (f, g)
  id_comp {X Y} f := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.id_comp (V := SSet.{u}) X Y) (op ⦋0⦌)) f
  comp_id {X Y} f := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.comp_id (V := SSet.{u}) X Y) (op ⦋0⦌)) f
  assoc {W X Y Z} f g h := by
    exact ConcreteCategory.congr_hom
      (congr_app (EnrichedCategory.assoc (V := SSet.{u}) W X Y Z) (op ⦋0⦌))
      (show (mapObj W X ⊗ (mapObj X Y ⊗ mapObj Y Z) : SSet.{u}).obj (op ⦋0⦌) from (f, g, h))

/-- The mapping spaces make the category of operators a simplicial category. -/
noncomputable instance simplicialCategory : SimplicialCategory CatFamily.{u} where
  toEnrichedCategory := enrichedCategory
  homEquiv {X Y} := (SSet.unitHomEquiv (mapObj X Y)).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).injective rfl
  homEquiv_comp _ _ := (SSet.unitHomEquiv _).injective rfl

/-- The map of pointed finite sets of a morphism of families. -/
abbrev index (f : X ⟶ Y) : Fin X.card → Option (Fin Y.card) :=
  f.1

/-- The operation with index `j` of a morphism of families: a functor to `Y j` from the product
of the members that the map of pointed sets sends to `j`. -/
noncomputable def operation (f : X ⟶ Y) (j : Fin Y.card) :
    X.inputs (index f) j ⟶ Y.member j :=
  (homEquiv' _ _).symm (f.2 j).1

/-- The morphism of families with given map of pointed sets and given operations. -/
noncomputable def homMk (X Y : CatFamily.{u}) (α : Fin X.card → Option (Fin Y.card))
    (f : ∀ j, X.inputs α j ⟶ Y.member j) : X ⟶ Y :=
  ⟨α, fun j => ⟨homEquiv' _ _ (f j), CatObj.homEquiv'_mem_core (f j)⟩⟩

theorem operation_homMk (α : Fin X.card → Option (Fin Y.card))
    (f : ∀ j, X.inputs α j ⟶ Y.member j) (j : Fin Y.card) :
    operation (homMk X Y α f) j = f j :=
  (homEquiv' _ _).symm_apply_apply (f j)

/-- The operations of a composite: the operations of the first map, followed by that of the
second. -/
theorem operation_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card) :
    operation (f ≫ g) k =
      piSSetLift (fun p : {j : Fin Y.card // index g j = some k} =>
        restrictInputs X (index f) (index g) k p ≫ operation f p.1) ≫ operation g k := by
  apply (homEquiv' (X.inputs (compIndex (index f) (index g)) k) (Z.member k)).injective
  have hf : ∀ j, (f.2 j).1 = homEquiv' _ _ (operation f j) :=
    fun j => ((homEquiv' _ _).apply_symm_apply _).symm
  have hg : (g.2 k).1 = homEquiv' _ _ (operation g k) :=
    ((homEquiv' _ _).apply_symm_apply _).symm
  refine ((homEquiv' _ _).apply_symm_apply (compSimplex f g k)).trans ?_
  unfold compSimplex
  rw [hg]
  simp only [hf]
  rfl

/-- The operations of an identity: the projections. -/
theorem operation_id (X : CatFamily.{u}) (j : Fin X.card) :
    operation (𝟙 X) j =
      piSSetProj (X := fun i : {i : Fin X.card // some i = some j} => X.member i.1) ⟨j, rfl⟩ := by
  apply (homEquiv' (X.inputs (fun i => some i) j) (X.member j)).injective
  exact ((homEquiv' _ _).apply_symm_apply _).trans rfl

/-- The functor to pointed finite sets: a family goes to the pointed set of its indices and a
morphism to its map of pointed sets. -/
noncomputable def indexFunctor : CatFamily.{u} ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of X.card
  map f := f.1

theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges indexFunctor.{u} := fun _ _ _ => rfl

end CatFamily

/-- The Cartesian operad of the infinity-categories of the universe `u`: the homotopy coherent
nerve of the simplicial category of finite families of infinity-categories, in which a morphism
from `(X_i)` to `(Y_j)` is a map `α` of pointed finite sets together with, for every `j`, a
functor to `Y_j` from the product of the `X_i` with `α i = j`, and in which the spaces of
morphisms are disjoint unions over `α` of products of cores of infinity-categories of functors.

See more: lurie-ha p.707 ; lurie-ha p.708 ; lurie-ha p.178
Convention: the source's marked simplicial sets are the quasicategories marked at their equivalences, so that a space of functors is the core of the infinity-category of functors; families are indexed by Fin n, and a family with no member is the one object over the pointed set with only the base point. -/
noncomputable def CatInftyTimes : SSet.{u + 1} :=
  SimplicialNerve CatFamily.{u}

/-- The map from the Cartesian operad of infinity-categories to `N(Fin_*)` that keeps the index
sets and the maps between them.

See more: lurie-ha p.707 ; lurie-ha p.708 -/
noncomputable def CatInftyTimes.proj : CatInftyTimes.{u} ⟶ NFin.{u + 1} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp CatFamily.isConstantOnEdges_indexFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality CatFamily.isConstantOnEdges_indexFunctor g.unop S

end InfinityCat
