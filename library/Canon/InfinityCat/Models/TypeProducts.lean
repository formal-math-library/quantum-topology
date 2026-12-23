import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Finite families of types: sets with the cartesian product

The category of types with its cartesian product is a symmetric monoidal category in which the
tensor product is not the coproduct: a commutative algebra is a commutative monoid.  Its
category of operators has the finite families of types as objects; a morphism from
`(X_i)_{i < m}` to `(Y_j)_{j < k}` is a map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩`
together with a map from the product of the `X_i` with `α i = j` to `Y_j`, for every `j`.  The
nerve of this category, with its map to the nerve of pointed finite sets, is used as a target
whose tensor product is neither a coproduct nor thin.

## Main definitions and results

* `InfinityCat.TypeProd`: the category of finite families of types with these morphisms.
* `InfinityCat.TypeProd.index`, `InfinityCat.TypeProd.proj`: the functor to pointed finite sets
  and the map of nerves.
* `InfinityCat.TypeProd.push`, `InfinityCat.TypeProd.toPush`: the pushforward of a family along
  a pointed map, whose members are the products over the fibres, and the morphism to it.
* `InfinityCat.TypeProd.isCoCartesianEdge_of_bijective`: an edge is coCartesian as soon as its
  maps out of the products over the fibres are bijections.
* `InfinityCat.TypeProd.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A finite family of types, as an object of the category of operators of the types with the
cartesian product: a natural number `m` together with types `X 0, …, X (m - 1)`. -/
structure TypeProd : Type 1 where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → Type

namespace TypeProd

/-- A morphism of families of types from `(X_i)_{i < m}` to `(Y_j)_{j < k}` for the cartesian
product: a map `α : Fin m → Option (Fin k)`, a base point preserving map of pointed finite sets
in which `none` is the base point, together with, for every `j`, a map to `Y j` from the
product of the members `X i` with `α i = some j`. -/
structure Hom (X Y : TypeProd) : Type where
  /-- The map of index sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The maps out of the products over the fibres of the map of index sets. -/
  map : ∀ j : Fin Y.card, (∀ i : Fin X.card, index i = some j → X.mem i) → Y.mem j

/-- Two morphisms with the same map of index sets and the same maps out of the products over
its fibres are equal. -/
theorem Hom.ext_of_eq {X Y : TypeProd} {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ j x, f.map j x = g.map j fun i hi => x i (h ▸ hi)) : f = g := by
  obtain ⟨α, φ⟩ := f
  obtain ⟨β, ψ⟩ := g
  obtain rfl : α = β := h
  congr 1
  funext j x
  exact h' j x

/-- The category of finite families of types with the cartesian product.  The identity is the
identity of the index set with the maps that read off the one factor of each product; the
composite of `(α, φ)` and `(β, ψ)` has the composite of `α` and `β` as map of index sets, and
its map to `Z k` applies `ψ` to the values of `φ` on the products over the fibres of `α`. -/
instance category : Category.{0} TypeProd where
  Hom := Hom
  id _ := ⟨some, fun j x => x j rfl⟩
  comp f g := ⟨fun i => (f.index i).bind g.index, fun k x => g.map k fun j hj =>
    f.map j fun i hi => x i (by rw [hi]; exact hj)⟩
  id_comp _ := rfl
  comp_id f := Hom.ext_of_eq (funext fun _ => Option.bind_fun_some _) fun _ _ => rfl
  assoc _ _ _ := Hom.ext_of_eq (funext fun _ => Option.bind_assoc _ _ _) fun _ _ => rfl

/-- Two morphisms of families of types with the same map of index sets and the same maps out
of the products over its fibres are equal. -/
theorem hom_ext {X Y : TypeProd} {f g : X ⟶ Y} (h : f.index = g.index)
    (h' : ∀ j x, f.map j x = g.map j fun i hi => x i (h ▸ hi)) : f = g :=
  Hom.ext_of_eq h h'

/-- The map of index sets of a composite. -/
theorem comp_index {X Y Z : TypeProd} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.card) :
    (f ≫ g).index i = (f.index i).bind g.index :=
  rfl

/-- The maps of a composite out of the products over the fibres. -/
theorem comp_map {X Y Z : TypeProd} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (x : ∀ i, (f ≫ g).index i = some k → X.mem i) :
    (f ≫ g).map k x = g.map k fun j hj => f.map j fun i hi => x i (by
      rw [comp_index, hi]; exact hj) :=
  rfl

/-- The functor from finite families of types to pointed finite sets that sends a family
`(X_i)_{i < m}` to the pointed set `⟨m⟩` and a morphism `(α, φ)` to `α`. -/
def index : TypeProd ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.index

/-- The map from the nerve of the category of finite families of types with the cartesian
product to the nerve of pointed finite sets. -/
def proj : nerve TypeProd ⟶ NFin.{1} :=
  nerveMap index

/-- The pushforward of a family `X` of types along a pointed map `α` from `⟨m⟩` to `⟨k⟩`, for
the cartesian product: its member of index `j` is the product of the `X i` with `α i = j`. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) : TypeProd :=
  ⟨k, fun j => ∀ i, α i = some j → X i⟩

/-- The morphism from a family of types to its pushforward along a pointed map `α`, with
underlying pointed map `α`: its maps are the identities of the products over the fibres. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) :
    (⟨m, X⟩ : TypeProd) ⟶ push α X :=
  ⟨α, fun _ x => x⟩

/-- A morphism `f : X ⟶ Y` of families of types whose maps out of the products over the fibres
are bijections is coCartesian over pointed finite sets in the sense of ordinary category
theory. -/
theorem existsUnique_of_bijective {X Y : TypeProd} (f : X ⟶ Y)
    (hf : ∀ j, Function.Bijective (f.map j)) ⦃Z : TypeProd⦄ (g : X ⟶ Z)
    (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  have key : ∀ i k, g.index i = some k → ∃ j, f.index i = some j ∧ u j = some k :=
    fun i k hi => Option.bind_eq_some_iff.1 ((congrFun hu i).trans hi)
  choose jj hj1 hj2 using key
  let e : ∀ j, (∀ i, f.index i = some j → X.mem i) ≃ Y.mem j := fun j =>
    Equiv.ofBijective (f.map j) (hf j)
  have hjj : ∀ i k (hi : g.index i = some k) j, f.index i = some j → jj i k hi = j :=
    fun i k hi j hj => Option.some.inj ((hj1 i k hi).symm.trans hj)
  refine ⟨⟨u, fun k y => g.map k fun i hi =>
    (e (jj i k hi)).symm (y (jj i k hi) (hj2 i k hi)) i (hj1 i k hi)⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine hom_ext hu fun k x => ?_
    change g.map k _ = g.map k _
    congr 1
    funext i hi
    have h1 : (e (jj i k hi)).symm (f.map (jj i k hi) fun i' hi' => x i' (by
        rw [comp_index, hi']; exact hj2 i k hi)) = fun i' hi' => x i' (by
        rw [comp_index, hi']; exact hj2 i k hi) :=
      (e (jj i k hi)).symm_apply_apply _
    exact congrFun (congrFun h1 i) (hj1 i k hi)
  · rintro h ⟨rfl, hfh⟩
    refine hom_ext rfl fun k y => ?_
    have h1 : ∀ j (hj : h.index j = some k),
        f.map j (fun i hi => (e (jj i k (by rw [← hfh, comp_index, hi]; exact hj))).symm
          (y (jj i k (by rw [← hfh, comp_index, hi]; exact hj)) (hj2 i k _)) i (hj1 i k _)) =
          y j hj := by
      intro j hj
      have h2 : (fun i (hi : f.index i = some j) =>
          (e (jj i k (by rw [← hfh, comp_index, hi]; exact hj))).symm
            (y (jj i k (by rw [← hfh, comp_index, hi]; exact hj)) (hj2 i k _)) i
              (hj1 i k _)) = (e j).symm (y j hj) := by
        funext i hi
        have aux : ∀ (j' : Fin Y.card) (_ : j' = j) (p1 : h.index j' = some k)
            (p2 : f.index i = some j'),
            (e j').symm (y j' p1) i p2 = (e j).symm (y j hj) i hi := by
          rintro j' rfl p1 p2
          rfl
        exact aux _ (hjj i k (by rw [← hfh, comp_index, hi]; exact hj) j hi) _ _
      rw [h2]
      exact (e j).apply_symm_apply _
    have h3 : y = fun j hj => f.map j (fun i hi =>
        (e (jj i k (by rw [← hfh, comp_index, hi]; exact hj))).symm
          (y (jj i k (by rw [← hfh, comp_index, hi]; exact hj)) (hj2 i k _)) i (hj1 i k _)) := by
      funext j hj
      exact (h1 j hj).symm
    subst hfh
    conv_lhs => rw [h3]
    rfl

/-- The edge of a morphism of families of types whose maps out of the products over the fibres
are bijections is coCartesian over the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_of_bijective {X Y : TypeProd} (f : X ⟶ Y)
    (hf : ∀ j, Function.Bijective (f.map j)) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_of_bijective f hf)

/-- The edge of the morphism from a family of types to its pushforward is coCartesian. -/
theorem isCoCartesianEdge_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (toPush α X)) :=
  isCoCartesianEdge_of_bijective _ fun _ => Function.bijective_id

/-- The map from the nerve of finite families of types with the cartesian product to the nerve
of pointed finite sets is a coCartesian fibration: an edge `α` out of the image of a family
lifts to the morphism to the pushforward along `α`. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_toPush _ _⟩
  exact nerveMap_app_mk₁ index (toPush α X.mem)

end TypeProd

end InfinityCat
