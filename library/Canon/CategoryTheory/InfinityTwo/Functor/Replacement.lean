/-
The internal hom of two simplicial objects and the replacement of a simplicial object.
-/
import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison

/-!
# The internal hom and the replacement of a simplicial object

For a simplicial object `T` in simplicial sets, whose levels are ∞-categories, the diagrams of a
simplicial set `K` in `T` are the coCartesian sections of `T` over the simplices of `K`. The
diagrams of the shapes `Δ[n]` form the replacement of `T`, which is equivalent to `T`.

## Main definitions

* `AdditionalLemmas.InfinityTwo.internalHom S T`: the internal hom of two simplicial objects.
* `AdditionalLemmas.InfinityTwo.diagrams T K`: the diagrams of shape `K` in `T`.
* `AdditionalLemmas.InfinityTwo.replacement T`: the replacement of `T`.
* `AdditionalLemmas.InfinityTwo.withSpaceOfObjects E`: the part of `E` with a space of objects.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AdditionalLemmas.InfinityTwo

/-- The internal hom of two simplicial objects in simplicial sets, formed in presheaves on
`Δ × Δ`. -/
def internalHom (S T : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  Functor.curry.obj ((ihom (Functor.uncurry.obj S)).obj (Functor.uncurry.obj T))

/-! ### The replacement -/

/-- The nerve of the category of simplices of a simplicial set `K`, over the nerve of `Δᵒᵖ`. -/
def simplicesProj (K : SSet.{u}) :
    nerve K.Elements ⟶ nerve DeltaOp.{u} where
  app _ := ↾fun s => s ⋙ CategoryOfElements.π K ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The map on the nerves of the categories of simplices that a map of simplicial sets induces. -/
abbrev simplicesMap {K L : SSet.{u}} (f : K ⟶ L) : nerve K.Elements ⟶ nerve L.Elements :=
  nerveMap (CategoryOfElements.map f)

theorem simplicesMap_proj {K L : SSet.{u}} (f : K ⟶ L) :
    simplicesMap f ▷ Δ[0] ≫ fst _ Δ[0] ≫ simplicesProj L = fst _ Δ[0] ≫ simplicesProj K :=
  whiskerRight_fst_assoc _ _ _

/-- The ∞-category of diagrams of shape `K` in `T`, as a functor of the simplicial set `K`. A
diagram gives for each `k`-simplex of `K` an object of the level `T_k`, compatibly with the
simplicial operators up to coherent equivalences: it is a coCartesian section of the levels of `T`
over the simplices of `K`. So this is the limit of the levels of `T` over the simplices of `K`. -/
def diagrams (T : SimplicialObject SSet.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj K := InfinityCat.coCartesianSections (totalSpace.proj T) (fst _ Δ[0] ≫ simplicesProj K.unop)
  map f := InfinityCat.coCartesianSectionsRestrictTo _ (simplicesMap f.unop)
    (simplicesMap_proj f.unop)
  map_id K := by
    rw [← cancel_mono (Subcomplex.ι _), InfinityCat.coCartesianSectionsRestrictTo_ι, unop_id,
      show simplicesMap (𝟙 K.unop) = 𝟙 _ from rfl]
    simp
  map_comp _ _ := by
    rw [InfinityCat.coCartesianSectionsRestrictTo_comp]
    rfl

/-- The replacement of `T`: its `n`-th level is the ∞-category of diagrams of shape `Δ[n]` in `T`,
which is equivalent to the `n`-th level of `T`. -/
def replacement (T : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  stdSimplex.op ⋙ diagrams T

/-! ### The part with a space of objects -/

variable (E : SimplicialObject SSet.{u})

/-- The simplices of the level `n` of `E` that have only invertible edges at each of the objects
`0, …, n`. -/
def invertibleAtObjects (n : SimplexCategoryᵒᵖ) : (E.obj n).Subcomplex :=
  ⨅ i : ⦋0⦌ ⟶ n.unop, (E _⦋0⦌).isoCore.preimage (E.map i.op)

variable {E} in
theorem mem_invertibleAtObjects_iff {n U : SimplexCategoryᵒᵖ} (σ : (E.obj n).obj U) :
    σ ∈ (invertibleAtObjects E n).obj U ↔
      ∀ i : ⦋0⦌ ⟶ n.unop, (E.map i.op).app U σ ∈ (E _⦋0⦌).isoCore.obj U := by
  simp [invertibleAtObjects, Subfunctor.iInf_obj]

theorem range_le_invertibleAtObjects {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    Subcomplex.range ((invertibleAtObjects E n).ι ≫ E.map θ) ≤ invertibleAtObjects E m := by
  rintro U _ ⟨σ, rfl⟩
  refine (mem_invertibleAtObjects_iff _).2 fun i => ?_
  have := (mem_invertibleAtObjects_iff _).1 σ.2 (i ≫ θ.unop)
  rw [op_comp, Functor.map_comp] at this
  exact this

/-- The part of `E` with a space of objects: the simplices of `E` that have only invertible edges at
the objects. -/
def withSpaceOfObjects : SimplicialObject SSet.{u} where
  obj n := invertibleAtObjects E n
  map {n _} θ := Subcomplex.lift ((invertibleAtObjects E n).ι ≫ E.map θ)
    (range_le_invertibleAtObjects E θ)
  map_id n := by
    rw [← cancel_mono (invertibleAtObjects E n).ι, Subcomplex.lift_ι, E.map_id]
    rfl
  map_comp {_ _ k} f g := by
    rw [← cancel_mono (invertibleAtObjects E k).ι, Subcomplex.lift_ι, E.map_comp]
    rfl

end AdditionalLemmas.InfinityTwo

end
