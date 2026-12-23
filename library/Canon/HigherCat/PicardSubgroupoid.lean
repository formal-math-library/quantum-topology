import Canon.HigherCat.InvertibleTheory
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The maximal Picard subgroupoid

A symmetric monoidal higher category `C` contains a largest part in which everything is
invertible: the objects with an inverse for the monoidal product, and between them the
morphisms of every dimension that are invertible.  It is written `Cˣ` and comes with its
inclusion into `C`.

In the model of `Canon.HigherCat`, `C` is a functor `A` from Segal's category `Γ` to n-uple
simplicial spaces.  A cell of `A⟨k⟩` contains objects and `j`-morphisms of `A⟨1⟩`: the images,
under the morphisms `⟨k⟩ ⟶ ⟨1⟩` of `Γ`, of its restrictions to the multi-indices `(0, …, 0)` and
`(1, …, 1, 0, …, 0)`.  The cell is kept when all of these are invertible.

## Main definitions

* `HigherCat.picardSubgroupoid A`: the maximal Picard subgroupoid of `A`.
* `HigherCat.picardSubgroupoid.inclusion A`: its inclusion into `A`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The point of the level `i` of `A⟨1⟩` that a morphism `φ : ⟨k⟩ ⟶ ⟨1⟩` of `Γ`, a morphism
`g` of multi-indices from `i` to `m` and a vertex `v` cut out of a simplex `s` of the level `m`
of `A⟨k⟩`: the image under `φ` of the vertex `v` of `s`, restricted along `g`. -/
def picardSubgroupoid.part (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {k : SegalGamma}
    {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : ((A.obj k).obj m).obj Δ) : ((A.obj (1 : ℕ)).obj (op i)) _⦋0⦌ :=
  ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
    (((A.map φ).app m).app (op ⦋0⦌) (((A.obj k).obj m).map v.op s))

/-- The point cut out of a face or degeneracy of a simplex at a vertex is the point cut out of
the simplex at the image of that vertex. -/
theorem picardSubgroupoid.part_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ Δ' : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (f : Δ ⟶ Δ') (v : ⦋0⦌ ⟶ Δ'.unop) (s : ((A.obj k).obj m).obj Δ) :
    picardSubgroupoid.part A φ g v (((A.obj k).obj m).map f s) =
      picardSubgroupoid.part A φ g (v ≫ f.unop) s := by
  unfold picardSubgroupoid.part
  rw [op_comp, Functor.map_comp]
  rfl

/-- The point cut out of the image of a simplex under a map `h` of multi-indices by a morphism
`g` of multi-indices is the point cut out of the simplex by `g` followed by `h`. -/
theorem picardSubgroupoid.part_index (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k : SegalGamma} {m m' : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (h : m ⟶ m')
    (g : i ⟶ m'.unop) (v : ⦋0⦌ ⟶ Δ.unop) (s : ((A.obj k).obj m).obj Δ) :
    picardSubgroupoid.part A φ g v (((A.obj k).map h).app Δ s) =
      picardSubgroupoid.part A φ (g ≫ h.unop) v s := by
  unfold picardSubgroupoid.part
  have h1 : ((A.obj k).obj m').map v.op (((A.obj k).map h).app Δ s) =
      ((A.obj k).map h).app (op ⦋0⦌) (((A.obj k).obj m).map v.op s) :=
    (NatTrans.naturality_apply ((A.obj k).map h) v.op s).symm
  have h2 : ∀ t : ((A.obj k).obj m) _⦋0⦌,
      ((A.map φ).app m').app (op ⦋0⦌) (((A.obj k).map h).app (op ⦋0⦌) t) =
        ((A.obj (1 : ℕ)).map h).app (op ⦋0⦌) (((A.map φ).app m).app (op ⦋0⦌) t) := fun t =>
    congrArg (fun α => α.app (op ⦋0⦌) t) ((A.map φ).naturality h)
  rw [h1, h2, op_comp, Functor.map_comp]
  rfl

/-- The point cut out of the image of a simplex under a morphism `ψ` of `Γ` by a morphism `φ`
of `Γ` is the point cut out of the simplex by `ψ` followed by `φ`. -/
theorem picardSubgroupoid.part_gamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k k' : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ} (ψ : k ⟶ k')
    (φ : @Quiver.Hom SegalGamma _ k' (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : ((A.obj k).obj m).obj Δ) :
    picardSubgroupoid.part A φ g v (((A.map ψ).app m).app Δ s) =
      picardSubgroupoid.part A (ψ ≫ φ) g v s := by
  unfold picardSubgroupoid.part
  have h1 : ((A.obj k').obj m).map v.op (((A.map ψ).app m).app Δ s) =
      ((A.map ψ).app m).app (op ⦋0⦌) (((A.obj k).obj m).map v.op s) :=
    (NatTrans.naturality_apply ((A.map ψ).app m) v.op s).symm
  rw [h1, A.map_comp]
  rfl

/-- The part of the level `m` of `A⟨k⟩` that is kept in the maximal Picard subgroupoid: the
simplices all of whose objects and `j`-morphisms are invertible.  These are cut out of a simplex
by a morphism `⟨k⟩ ⟶ ⟨1⟩` of `Γ`, a vertex of the simplex and a morphism to `m` from the
multi-index `(0, …, 0)`, for an object, or from the multi-index `(1, …, 1, 0, …, 0)` with `j`
entries `1`, for a `j`-morphism with `1 ≤ j ≤ n`. -/
def picardSubgroupoid.level (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : SegalGamma)
    (m : (Fin n → SimplexCategory)ᵒᵖ) : ((A.obj k).obj m).Subcomplex where
  obj Δ := {s | ∀ (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (v : ⦋0⦌ ⟶ Δ.unop),
    (∀ g : zeroIndex n ⟶ m.unop, IsInvertibleObj A (picardSubgroupoid.part A φ g v s)) ∧
      ∀ j : ℕ, 0 < j → j ≤ n → ∀ g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m.unop,
        IsInvertible ((A.obj (1 : ℕ)).cellLine j) (picardSubgroupoid.part A φ g v s)}
  map f s hs φ v := by
    refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
    · rw [picardSubgroupoid.part_map]
      exact (hs φ (v ≫ f.unop)).1 g
    · rw [picardSubgroupoid.part_map]
      exact (hs φ (v ≫ f.unop)).2 j hj hjn g

/-- The maps of `A⟨k⟩` between its levels send kept simplices to kept simplices. -/
theorem picardSubgroupoid.range_index_le (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (k : SegalGamma) {m m' : (Fin n → SimplexCategory)ᵒᵖ} (h : m ⟶ m') :
    SSet.Subcomplex.range ((picardSubgroupoid.level A k m).ι ≫ (A.obj k).map h) ≤
      picardSubgroupoid.level A k m' := by
  rintro Δ _ ⟨s, rfl⟩ φ v
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · exact (congrArg (IsInvertibleObj A) (picardSubgroupoid.part_index A φ h g v s.1)).mpr
      ((s.2 φ v).1 (g ≫ h.unop))
  · exact (congrArg (IsInvertible _) (picardSubgroupoid.part_index A φ h g v s.1)).mpr
      ((s.2 φ v).2 j hj hjn (g ≫ h.unop))

/-- The maps that `A` assigns to the morphisms of `Γ` send kept simplices to kept simplices. -/
theorem picardSubgroupoid.range_gamma_le (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k k' : SegalGamma} (ψ : k ⟶ k') (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((picardSubgroupoid.level A k m).ι ≫ (A.map ψ).app m) ≤
      picardSubgroupoid.level A k' m := by
  rintro Δ _ ⟨s, rfl⟩ φ v
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · exact (congrArg (IsInvertibleObj A) (picardSubgroupoid.part_gamma A ψ φ g v s.1)).mpr
      ((s.2 (ψ ≫ φ) v).1 g)
  · exact (congrArg (IsInvertible _) (picardSubgroupoid.part_gamma A ψ φ g v s.1)).mpr
      ((s.2 (ψ ≫ φ) v).2 j hj hjn g)

/-- The n-uple simplicial space of the kept simplices of `A⟨k⟩`, with the maps of `A⟨k⟩`. -/
def picardSubgroupoid.value (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : SegalGamma) :
    NUpleSimplicialSpace.{u} n where
  obj m := (picardSubgroupoid.level A k m : SSet.{u})
  map h := SSet.Subcomplex.lift _ (picardSubgroupoid.range_index_le A k h)
  map_id m := by
    rw [← cancel_mono (picardSubgroupoid.level A k m).ι, SSet.Subcomplex.lift_ι,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp h h' := by
    rw [← cancel_mono (picardSubgroupoid.level A k _).ι, SSet.Subcomplex.lift_ι,
      Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
      Functor.map_comp, Category.assoc]

/-- The maps between the levels of the kept simplices of `A⟨k⟩` are the restrictions of those
of `A⟨k⟩`. -/
theorem picardSubgroupoid.value_map_ι (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (k : SegalGamma) {m m' : (Fin n → SimplexCategory)ᵒᵖ} (h : m ⟶ m') :
    (picardSubgroupoid.value A k).map h ≫ (picardSubgroupoid.level A k m').ι =
      (picardSubgroupoid.level A k m).ι ≫ (A.obj k).map h :=
  SSet.Subcomplex.lift_ι _ (picardSubgroupoid.range_index_le A k h)

/-- The maximal Picard subgroupoid `Aˣ` of a functor `A` from Segal's category `Γ` to n-uple
simplicial spaces: the functor from `Γ` to n-uple simplicial spaces whose value at `⟨k⟩` has, at
each multi-index, the simplices of `A⟨k⟩` all of whose objects are invertible objects of `A` and
all of whose `j`-morphisms, for `1 ≤ j ≤ n`, are invertible `j`-morphisms of `A⟨1⟩`; the maps
between these levels are those of `A`.  It is what is left of `A` when the objects without an
inverse for the monoidal product and the morphisms of every dimension that are not invertible
are discarded.

See more: freed-hopkins-reflection-positivity-invertible-phases p.34
See more: freed-hopkins-reflection-positivity-invertible-phases p.34
Convention: symmetric monoidal (∞,n)-categories are functors from Γ to n-uple simplicial spaces, and the notion is stated for every such functor; the objects and j-morphisms of a cell of A⟨k⟩ are read in A⟨1⟩ through all the morphisms ⟨k⟩ ⟶ ⟨1⟩ of Γ, so that the kept cells are closed under the maps of A. -/
def picardSubgroupoid (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj k := picardSubgroupoid.value A k
  map ψ :=
    { app := fun m => SSet.Subcomplex.lift _ (picardSubgroupoid.range_gamma_le A ψ m)
      naturality := fun m m' h => by
        ext Δ s
        apply Subtype.ext
        exact congrArg (fun α => α.app Δ s.1) ((A.map ψ).naturality h) }
  map_id k := by
    ext m Δ s
    apply Subtype.ext
    exact congrArg (fun α => (α.app m).app Δ s.1) (A.map_id k)
  map_comp ψ ψ' := by
    ext m Δ s
    apply Subtype.ext
    exact congrArg (fun α => (α.app m).app Δ s.1) (A.map_comp ψ ψ')

/-- The inclusion of the maximal Picard subgroupoid `Aˣ` into `A`: the natural transformation
whose component at `⟨k⟩` is, at every multi-index, the inclusion of the simplicial subset of the
kept simplices of `A⟨k⟩`. -/
def picardSubgroupoid.inclusion (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    picardSubgroupoid A ⟶ A where
  app k :=
    { app := fun m => (picardSubgroupoid.level A k m).ι
      naturality := fun _ _ h => picardSubgroupoid.value_map_ι A k h }
  naturality _ _ ψ := by
    ext m : 2
    exact SSet.Subcomplex.lift_ι _ (picardSubgroupoid.range_gamma_le A ψ m)

end HigherCat
