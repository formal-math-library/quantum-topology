import Canon.InfinityCat.Models.TypeProductsMonoidal

/-!
# Morphisms of families of types from maps between the whole products

For families of types whose members have a zero, a morphism for the cartesian product can be
given by one map between the products of all members, as long as its component of index `j`
only depends on the coordinates in the fibre over `j`: a point of the product over a fibre is
extended by zero to a point of the whole product.

## Main definitions and results

* `InfinityCat.TypeProd.extend α j x`: the extension by zero of a point of the product over the
  fibre of `α` over `j`.
* `InfinityCat.TypeProd.IsLocal α M`: the component of index `j` of the map `M` between the
  whole products only depends on the coordinates `i` with `α i = j`.
* `InfinityCat.TypeProd.ofTotal α M`: the morphism over `α` given by the map `M`.
* `InfinityCat.TypeProd.ofTotal_comp`: the composite of two such morphisms is given by the
  composite of the maps.
* `InfinityCat.TypeProd.isCoCartesianEdge_ofTotal`: the edge of such a morphism is coCartesian
  when every component of `M` is surjective and determines the coordinates in its fibre.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeProd

variable {m k l : ℕ} {X : Fin m → Type} {Y : Fin k → Type} {Z : Fin l → Type}

/-- The extension by zero of a point of the product of the members `X i` with `α i = j` to a
point of the product of all members. -/
def extend [∀ i, Zero (X i)] (α : Fin m → Option (Fin k)) (j : Fin k)
    (x : ∀ i, α i = some j → X i) (i : Fin m) : X i :=
  if h : α i = some j then x i h else 0

/-- The extension by zero has the given coordinates in the fibre. -/
theorem extend_of_eq [∀ i, Zero (X i)] {α : Fin m → Option (Fin k)} {j : Fin k}
    (x : ∀ i, α i = some j → X i) {i : Fin m} (h : α i = some j) : extend α j x i = x i h :=
  dif_pos h

/-- The extension by zero vanishes outside the fibre. -/
theorem extend_of_ne [∀ i, Zero (X i)] {α : Fin m → Option (Fin k)} {j : Fin k}
    (x : ∀ i, α i = some j → X i) {i : Fin m} (h : α i ≠ some j) : extend α j x i = 0 :=
  dif_neg h

/-- A map `M` from the product of the `X i` to the product of the `Y j` is *local* over the
pointed map `α` when its component of index `j` only depends on the coordinates `i` with
`α i = j`. -/
def IsLocal (α : Fin m → Option (Fin k)) (M : (∀ i, X i) → ∀ j, Y j) : Prop :=
  ∀ j x x', (∀ i, α i = some j → x i = x' i) → M x j = M x' j

/-- The morphism of families of types over the pointed map `α` given by a map `M` between the
products of all members: its map out of the product over the fibre of `j` extends a point by
zero and takes the component of index `j` of its image under `M`. -/
def ofTotal [∀ i, Zero (X i)] (α : Fin m → Option (Fin k)) (M : (∀ i, X i) → ∀ j, Y j) :
    (⟨m, X⟩ : TypeProd) ⟶ ⟨k, Y⟩ :=
  ⟨α, fun j x => M (extend α j x) j⟩

/-- The map of index sets of the morphism given by a map between the whole products. -/
theorem ofTotal_index [∀ i, Zero (X i)] (α : Fin m → Option (Fin k))
    (M : (∀ i, X i) → ∀ j, Y j) : (ofTotal α M).index = α :=
  rfl

/-- The maps out of the products over the fibres of the morphism given by a map between the
whole products. -/
theorem ofTotal_map [∀ i, Zero (X i)] (α : Fin m → Option (Fin k))
    (M : (∀ i, X i) → ∀ j, Y j) (j : Fin k) (x : ∀ i, α i = some j → X i) :
    (ofTotal α M).map j x = M (extend α j x) j :=
  rfl

/-- The identity map between the whole products gives the identity morphism. -/
theorem ofTotal_id [∀ i, Zero (X i)] :
    ofTotal some (fun x : ∀ i, X i => x) = 𝟙 (⟨m, X⟩ : TypeProd) :=
  hom_ext rfl fun _ x => extend_of_eq x rfl

/-- The composite of the morphisms given by two local maps between the whole products is the
morphism given by the composite of the maps. -/
theorem ofTotal_comp [∀ i, Zero (X i)] [∀ j, Zero (Y j)] {α : Fin m → Option (Fin k)}
    {β : Fin k → Option (Fin l)} {M : (∀ i, X i) → ∀ j, Y j} {N : (∀ j, Y j) → ∀ c, Z c}
    (hM : IsLocal α M) (hN : IsLocal β N) :
    ofTotal α M ≫ ofTotal β N = ofTotal (fun i => (α i).bind β) fun x => N (M x) := by
  refine hom_ext rfl fun c x => ?_
  refine hN c _ _ fun j hj => (extend_of_eq _ hj).trans ?_
  refine hM j _ _ fun i hi => (extend_of_eq _ hi).trans ?_
  exact (extend_of_eq (α := fun i => (α i).bind β) x
    ((congrArg (fun o => Option.bind o β) hi).trans hj)).symm

/-- The composite of two local maps between the whole products is local over the composite of
the pointed maps. -/
theorem IsLocal.comp {α : Fin m → Option (Fin k)} {β : Fin k → Option (Fin l)}
    {M : (∀ i, X i) → ∀ j, Y j} {N : (∀ j, Y j) → ∀ c, Z c} (hM : IsLocal α M)
    (hN : IsLocal β N) : IsLocal (fun i => (α i).bind β) fun x => N (M x) :=
  fun c _ _ h => hN c _ _ fun j hj => hM j _ _ fun i hi =>
    h i ((congrArg (fun o => Option.bind o β) hi).trans hj)

/-- The edge of the morphism given by a local map `M` between the whole products is coCartesian
when every component of `M` is surjective and its value determines the coordinates in the
fibre: the component of index `j` is then a bijection from the product over the fibre of
`j`. -/
theorem isCoCartesianEdge_ofTotal [∀ i, Zero (X i)] {α : Fin m → Option (Fin k)}
    {M : (∀ i, X i) → ∀ j, Y j} (hM : IsLocal α M) (hs : ∀ j (y : Y j), ∃ x, M x j = y)
    (hi : ∀ j x x', M x j = M x' j → ∀ i, α i = some j → x i = x' i) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (ofTotal α M)) := by
  refine isCoCartesianEdge_of_bijective _ fun (j : Fin k) => ⟨?_, fun y => ?_⟩
  · intro (x : ∀ i, α i = some j → X i) (x' : ∀ i, α i = some j → X i) h
    funext i hij
    exact ((extend_of_eq x hij).symm.trans (hi j _ _ h i hij)).trans (extend_of_eq x' hij)
  · obtain ⟨z, hz⟩ := hs j y
    exact ⟨fun i _ => z i, (hM j _ _ fun i hij => extend_of_eq _ hij).trans hz⟩

end TypeProd

end InfinityCat
