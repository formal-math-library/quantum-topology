/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVLinear
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus

/-!
# The direct sum of two copies of the object `1` in the 2-category of 2-vector spaces

The objects of the 2-category of 2-vector spaces of Kapranov and Voevodsky over a field `k` are
the natural numbers, and a 1-morphism from `m` to `n` is a linear functor from the
finite-dimensional modules over `kᵐ` to those over `kⁿ`. A module over `kⁿ` is the sum of its
`n` components, the images of the coordinate idempotents. Taking a component and placing a
vector space in a coordinate give coordinate projections `n ⟶ 1` and coordinate inclusions
`1 ⟶ n`, and with them the object `2` is a direct sum of two copies of the object `1`.

## Main definitions and results

* `KV2Vect.coordInclusion`, `KV2Vect.coordProjection`: the coordinate inclusions and
  projections;
* `KV2Vect.coordDirectSum`: an object with two coordinates is a direct sum of two copies of an
  object with one coordinate;
* `KV2Vect.directSumOneOne`: the object `2` is a direct sum of two copies of the object `1`;
* `KV2Vect.finrank_matrix_directSumOneOne_ι`, `KV2Vect.finrank_matrix_directSumOneOne_π`: the
  matrices of its inclusions are the rows `(1 0)` and `(0 1)`, and the matrices of its
  projections are their transposes.
-/

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

open ModuleCat in
/-- Multiplication by a coordinate idempotent is `kⁿ`-linear up to the coordinate. -/
theorem single_smul_smul (X : KV2Vect k) (j : Fin X.rank) (W : X.Carrier)
    (a : Fin X.rank → k) (w : W) :
    (Pi.single j (1 : k) : Fin X.rank → k) • a • w =
      a j • (Pi.single j (1 : k) : Fin X.rank → k) • w := by
  rw [← mul_smul, ← algebraMap_smul (Fin X.rank → k) (a j), ← mul_smul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The product of two coordinate idempotents. -/
theorem single_smul_single_smul (X : KV2Vect k) (i j : Fin X.rank) (W : X.Carrier) (w : W) :
    (Pi.single j (1 : k) : Fin X.rank → k) • (Pi.single i (1 : k) : Fin X.rank → k) • w =
      if i = j then (Pi.single i (1 : k) : Fin X.rank → k) • w else 0 := by
  rw [← mul_smul]
  split_ifs with h
  · subst h
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Pi.single_eq_of_ne hl]
  · have : (Pi.single j (1 : k) : Fin X.rank → k) * Pi.single i (1 : k) = 0 := by
      funext l
      by_cases hl : l = i
      · subst hl; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne hl]
    rw [this, zero_smul]

open ModuleCat in
/-- The `j`-th component of a module over `kⁿ`, as a natural map from the module. -/
def toComponent (X : KV2Vect k) (j : Fin X.rank) :
    𝟭 X.Carrier ⟶ component X j ⋙ inclusion X j where
  app W := FGModuleCat.ofHom
    { toFun := fun w => ⟨(Pi.single j (1 : k) : Fin X.rank → k) • w, ⟨w, rfl⟩⟩
      map_add' := fun v w => Subtype.ext (smul_add _ v w)
      map_smul' := fun a w => Subtype.ext (single_smul_smul X j W a w) }
  naturality W W' f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact Subtype.ext (map_smul f.hom.hom _ w).symm

open ModuleCat in
/-- On the `j`-th component of a module over `kⁿ`, an element of `kⁿ` acts through its `j`-th
coordinate. -/
theorem smul_coe_component (X : KV2Vect k) (j : Fin X.rank) (W : X.Carrier)
    (a : Fin X.rank → k) (v : LinearMap.range (coordIdem X j W)) :
    a • (v : W) = a j • (v : W) := by
  obtain ⟨w, hw⟩ := v.2
  rw [← hw]
  show a • (Pi.single j (1 : k) : Fin X.rank → k) • w =
    a j • (Pi.single j (1 : k) : Fin X.rank → k) • w
  rw [← single_smul_smul, smul_comm]

open ModuleCat in
/-- The inclusion of the `j`-th component of a module over `kⁿ`, as a natural map to the
module. -/
def ofComponent (X : KV2Vect k) (j : Fin X.rank) :
    component X j ⋙ inclusion X j ⟶ 𝟭 X.Carrier where
  app W := FGModuleCat.ofHom
    { toFun := fun v => (v : LinearMap.range (coordIdem X j W)).1
      map_add' := fun _ _ => rfl
      map_smul' := fun a v => (smul_coe_component X j W a v).symm }
  naturality W W' f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    rfl

open ModuleCat in
/-- The inclusion of a component followed by the projection to the same component is the
identity. -/
theorem ofComponent_toComponent (X : KV2Vect k) (j : Fin X.rank) :
    ofComponent X j ≫ toComponent X j = 𝟙 (component X j ⋙ inclusion X j) := by
  ext W v
  obtain ⟨w, hw⟩ := (v : LinearMap.range (coordIdem X j W)).2
  apply Subtype.ext
  show (Pi.single j (1 : k) : Fin X.rank → k) • (v : LinearMap.range (coordIdem X j W)).1 =
    (v : LinearMap.range (coordIdem X j W)).1
  rw [← hw]
  show (Pi.single j (1 : k) : Fin X.rank → k) •
    (Pi.single j (1 : k) : Fin X.rank → k) • w = _
  rw [single_smul_single_smul, if_pos rfl]
  rfl

open ModuleCat in
/-- The inclusion of a component followed by the projection to another component is zero. -/
theorem ofComponent_toComponent_of_ne (X : KV2Vect k) {i j : Fin X.rank} (h : i ≠ j) :
    ofComponent X i ≫ toComponent X j = 0 := by
  ext W v
  obtain ⟨w, hw⟩ := (v : LinearMap.range (coordIdem X i W)).2
  apply Subtype.ext
  show (Pi.single j (1 : k) : Fin X.rank → k) • (v : LinearMap.range (coordIdem X i W)).1 = 0
  rw [← hw]
  show (Pi.single j (1 : k) : Fin X.rank → k) •
    (Pi.single i (1 : k) : Fin X.rank → k) • w = _
  rw [single_smul_single_smul, if_neg h]

open ModuleCat in
/-- A module over `kⁿ` is the sum of its components. -/
theorem sum_toComponent_ofComponent (X : KV2Vect k) :
    ∑ j : Fin X.rank, toComponent X j ≫ ofComponent X j = 𝟙 (𝟭 X.Carrier) := by
  ext W w
  have key : ∀ s : Finset (Fin X.rank),
      (((∑ j ∈ s, toComponent X j ≫ ofComponent X j).app W).hom.hom) w =
        ∑ j ∈ s, (Pi.single j (1 : k) : Fin X.rank → k) • w := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hone : (∑ j : Fin X.rank, (Pi.single j (1 : k) : Fin X.rank → k)) = 1 :=
    Finset.univ_sum_single (1 : Fin X.rank → k)
  refine (key Finset.univ).trans ?_
  rw [← Finset.sum_smul, hone, one_smul]
  rfl

/-- A coordinate idempotent acts on a vector space placed in the `i`-th coordinate as the
identity for the `i`-th idempotent and as zero for the others. -/
theorem single_smul_coordModule (n : ℕ) (i j : Fin n) (V : Type u) [AddCommGroup V] [Module k V]
    (v : CoordModule n i V) :
    (Pi.single j (1 : k) : Fin n → k) • v = if i = j then v else 0 := by
  rw [CoordModule.smul_def]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
    exact one_smul k (show V from v)
  · rw [Pi.single_eq_of_ne h]
    exact zero_smul k (show V from v)

open ModuleCat in
/-- A vector space placed in the `j`-th coordinate is its own `j`-th component. -/
def inclusionComponentIso (X : KV2Vect k) (j : Fin X.rank) :
    inclusion X j ⋙ component X j ≅ 𝟭 (FGModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun V =>
      haveI := finite_carrier X ((inclusion X j).obj V)
      { hom := FGModuleCat.ofHom
          { toFun := fun v =>
              (v : LinearMap.range (coordIdem X j ((inclusion X j).obj V))).1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        inv := FGModuleCat.ofHom
          { toFun := fun v => ⟨(show CoordModule X.rank j V from v),
              ⟨(show CoordModule X.rank j V from v),
                (single_smul_coordModule X.rank j j V _).trans (if_pos rfl)⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        hom_inv_id := by
          ext v
          rfl
        inv_hom_id := by
          ext v
          rfl })
    (fun f => by
      ext v
      rfl)

open ModuleCat in
/-- A vector space placed in the `i`-th coordinate has a zero `j`-th component for `j ≠ i`. -/
theorem isZero_component_inclusion (X : KV2Vect k) {i j : Fin X.rank} (h : i ≠ j)
    (V : FGModuleCat.{u} k) : Limits.IsZero ((component X j).obj ((inclusion X i).obj V)) := by
  have hz : ∀ v : LinearMap.range (coordIdem X j ((inclusion X i).obj V)), v = 0 := fun v => by
    obtain ⟨w, hw⟩ := v.2
    apply Subtype.ext
    rw [← hw]
    exact (single_smul_coordModule X.rank i j V w).trans (if_neg h)
  have hsub : Subsingleton (LinearMap.range (coordIdem X j ((inclusion X i).obj V))) :=
    ⟨fun x y => by rw [hz x, hz y]⟩
  refine ⟨fun N => ⟨⟨0⟩, fun f => ?_⟩, fun N => ⟨⟨0⟩, fun f => ?_⟩⟩
  · ext x
    have hx : x = 0 := hz x
    rw [hx]
    exact (map_zero f.hom.hom).trans (map_zero (0 : _ ⟶ N).hom.hom).symm
  · ext x
    exact hsub.elim _ _

section Coordinates

variable (E : KV2Vect k) (e : Fin E.rank) (X : KV2Vect k)

/-- The `i`-th coordinate inclusion `E ⟶ X` from an object `E` with a chosen coordinate `e`:
the 1-morphism of the functor taking the `e`-th component of a module and placing it in the
`i`-th coordinate. For `E` the object `1` it places a vector space in the `i`-th coordinate. -/
def coordInclusion (i : Fin X.rank) : E ⟶ X :=
  (Hom.mk (component E e ⋙ inclusion X i) : Hom E X)

/-- The `i`-th coordinate projection `X ⟶ E` to an object `E` with a chosen coordinate `e`: the
1-morphism of the functor taking the `i`-th component of a module and placing it in the `e`-th
coordinate. For `E` the object `1` it takes the `i`-th component. -/
def coordProjection (i : Fin X.rank) : X ⟶ E :=
  (Hom.mk (component X i ⋙ inclusion E e) : Hom X E)

variable {E e}

/-- A module over `kⁿ` with only one coordinate is its component. -/
def componentInclusionIso (he : ∀ j : Fin E.rank, j = e) :
    component E e ⋙ inclusion E e ≅ 𝟭 E.Carrier where
  hom := ofComponent E e
  inv := toComponent E e
  hom_inv_id := ofComponent_toComponent E e
  inv_hom_id := (Finset.sum_eq_single e (fun j _ hj => absurd (he j) hj)
    (fun h => absurd (Finset.mem_univ e) h)).symm.trans (sum_toComponent_ofComponent E)

/-- The `i`-th coordinate inclusion followed by the `i`-th coordinate projection is isomorphic
to the identity 1-morphism, when the source has only one coordinate. -/
def coordInclusionProjectionIso (he : ∀ j : Fin E.rank, j = e) (i : Fin X.rank) :
    coordInclusion E e X i ≫ coordProjection E e X i ≅ 𝟙 E :=
  isoMk (Functor.associator (component E e) (inclusion X i) (component X i ⋙ inclusion E e) ≪≫
    Functor.isoWhiskerLeft (component E e)
      ((Functor.associator (inclusion X i) (component X i) (inclusion E e)).symm ≪≫
        Functor.isoWhiskerRight (inclusionComponentIso X i) (inclusion E e) ≪≫
          Functor.leftUnitor (inclusion E e)) ≪≫
    componentInclusionIso he)

variable (E e) in
/-- The `i`-th coordinate inclusion followed by the `j`-th coordinate projection is a zero
1-morphism for `j ≠ i`. -/
theorem isZero_coordInclusion_coordProjection {i j : Fin X.rank} (h : i ≠ j) :
    Limits.IsZero (coordInclusion E e X i ≫ coordProjection E e X j) :=
  isZero_of_forall_isZero_obj _ fun _ =>
    (inclusion E e).map_isZero (isZero_component_inclusion X h _)

end Coordinates

section Sum

variable (E : KV2Vect k) (e : Fin E.rank) (X : KV2Vect k)

/-- The `i`-th coordinate projection followed by the `i`-th coordinate inclusion is the functor
taking a module to its `i`-th component, placed in the `i`-th coordinate. -/
def coordProjectionInclusionIso (i : Fin X.rank) :
    (coordProjection E e X i ≫ coordInclusion E e X i).functor ≅
      component X i ⋙ inclusion X i :=
  Functor.associator (component X i) (inclusion E e) (component E e ⋙ inclusion X i) ≪≫
    Functor.isoWhiskerLeft (component X i)
      ((Functor.associator (inclusion E e) (component E e) (inclusion X i)).symm ≪≫
        Functor.isoWhiskerRight (inclusionComponentIso E e) (inclusion X i) ≪≫
          Functor.leftUnitor (inclusion X i))

/-- The 2-morphism from the identity 1-morphism to the `i`-th coordinate projection followed by
the `i`-th coordinate inclusion: the projection of a module to its `i`-th component. -/
def toSummand (i : Fin X.rank) : 𝟙 X ⟶ coordProjection E e X i ≫ coordInclusion E e X i :=
  (toComponent X i ≫ (coordProjectionInclusionIso E e X i).inv :
    𝟭 X.Carrier ⟶ (coordProjection E e X i ≫ coordInclusion E e X i).functor)

/-- The 2-morphism to the identity 1-morphism from the `i`-th coordinate projection followed by
the `i`-th coordinate inclusion: the inclusion of the `i`-th component of a module. -/
def ofSummand (i : Fin X.rank) : coordProjection E e X i ≫ coordInclusion E e X i ⟶ 𝟙 X :=
  ((coordProjectionInclusionIso E e X i).hom ≫ ofComponent X i :
    (coordProjection E e X i ≫ coordInclusion E e X i).functor ⟶ 𝟭 X.Carrier)

/-- The inclusion of a summand followed by the projection to the same summand is the
identity. -/
theorem ofSummand_toSummand (i : Fin X.rank) :
    ofSummand E e X i ≫ toSummand E e X i = 𝟙 _ := by
  show ((coordProjectionInclusionIso E e X i).hom ≫ ofComponent X i) ≫
    toComponent X i ≫ (coordProjectionInclusionIso E e X i).inv = 𝟙 _
  rw [Category.assoc, ← Category.assoc (ofComponent X i), ofComponent_toComponent,
    Category.id_comp, Iso.hom_inv_id]

/-- The inclusion of a summand followed by the projection to another summand is zero. -/
theorem ofSummand_toSummand_of_ne {i j : Fin X.rank} (h : i ≠ j) :
    ofSummand E e X i ≫ toSummand E e X j = 0 := by
  show ((coordProjectionInclusionIso E e X i).hom ≫ ofComponent X i) ≫
    toComponent X j ≫ (coordProjectionInclusionIso E e X j).inv = 0
  rw [Category.assoc, ← Category.assoc (ofComponent X i), ofComponent_toComponent_of_ne X h,
    Limits.zero_comp, Limits.comp_zero]

/-- The idempotent 2-endomorphism of the identity 1-morphism of `X` given by the `i`-th
coordinate: the projection of a module to its `i`-th component followed by the inclusion of the
component. -/
def componentIdem (i : Fin X.rank) : (𝟙 X : X ⟶ X) ⟶ 𝟙 X :=
  (toComponent X i ≫ ofComponent X i : 𝟭 X.Carrier ⟶ 𝟭 X.Carrier)

/-- The idempotent 2-endomorphisms of the coordinates add up to the identity. -/
theorem sum_componentIdem : ∑ i : Fin X.rank, componentIdem X i = 𝟙 (𝟙 X) :=
  sum_toComponent_ofComponent X

/-- The projection to a summand followed by its inclusion is the idempotent of the
coordinate. -/
theorem toSummand_ofSummand (i : Fin X.rank) :
    toSummand E e X i ≫ ofSummand E e X i = componentIdem X i := by
  show (toComponent X i ≫ (coordProjectionInclusionIso E e X i).inv) ≫
    (coordProjectionInclusionIso E e X i).hom ≫ ofComponent X i =
      toComponent X i ≫ ofComponent X i
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- The bicone exhibiting the identity 1-morphism of an object with two coordinates as a
biproduct of the two composites of a coordinate projection with the coordinate inclusion. -/
def coordBicone {i₀ i₁ : Fin X.rank} (h : i₀ ≠ i₁) :
    Limits.BinaryBicone (coordProjection E e X i₀ ≫ coordInclusion E e X i₀)
      (coordProjection E e X i₁ ≫ coordInclusion E e X i₁) where
  pt := 𝟙 X
  fst := toSummand E e X i₀
  snd := toSummand E e X i₁
  inl := ofSummand E e X i₀
  inr := ofSummand E e X i₁
  inl_fst := ofSummand_toSummand E e X i₀
  inl_snd := ofSummand_toSummand_of_ne E e X h
  inr_fst := ofSummand_toSummand_of_ne E e X h.symm
  inr_snd := ofSummand_toSummand E e X i₁

/-- The bicone of the two coordinates is a biproduct. -/
def coordBiconeIsBilimit {i₀ i₁ : Fin X.rank} (h : i₀ ≠ i₁)
    (hX : ∀ j : Fin X.rank, j = i₀ ∨ j = i₁) : (coordBicone E e X h).IsBilimit :=
  Limits.isBinaryBilimitOfTotal _ (by
    show toSummand E e X i₀ ≫ ofSummand E e X i₀ +
      toSummand E e X i₁ ≫ ofSummand E e X i₁ = 𝟙 _
    rw [toSummand_ofSummand, toSummand_ofSummand]
    refine Eq.trans ?_ (sum_componentIdem X)
    exact (Fintype.sum_eq_add i₀ i₁ h fun x hx => absurd (hX x) (by tauto)).symm)

/-- An object `X` with exactly two coordinates is a direct sum of two copies of an object `E`
with exactly one coordinate: the inclusions are the two coordinate inclusions and the projections
are the two coordinate projections. -/
def coordDirectSum (he : ∀ j : Fin E.rank, j = e) {i₀ i₁ : Fin X.rank} (h : i₀ ≠ i₁)
    (hX : ∀ j : Fin X.rank, j = i₀ ∨ j = i₁) : Bicategory.BinaryDirectSum E E where
  pt := X
  ι₁ := coordInclusion E e X i₀
  ι₂ := coordInclusion E e X i₁
  π₁ := coordProjection E e X i₀
  π₂ := coordProjection E e X i₁
  ιπ₁ := coordInclusionProjectionIso X he i₀
  ιπ₂ := coordInclusionProjectionIso X he i₁
  isZero_ι₁_π₂ := isZero_coordInclusion_coordProjection E e X h
  isZero_ι₂_π₁ := isZero_coordInclusion_coordProjection E e X h.symm
  bicone := coordBicone E e X h
  isBilimit := coordBiconeIsBilimit E e X h hX
  biconeIso := Iso.refl _

end Sum

section Matrix

variable (E : KV2Vect k) (e : Fin E.rank) (X : KV2Vect k)

/-- The dimension of the `j`-th component of a vector space placed in the `i`-th coordinate: the
dimension of the vector space if `i = j`, and `0` otherwise. -/
theorem finrank_component_inclusion (i j : Fin X.rank) (V : FGModuleCat.{u} k) :
    Module.finrank k ((component X j).obj ((inclusion X i).obj V)) =
      if i = j then Module.finrank k V else 0 := by
  split_ifs with h
  · subst h
    exact (FGModuleCat.isoToLinearEquiv ((inclusionComponentIso X i).app V)).finrank_eq
  · have : Subsingleton ((component X j).obj ((inclusion X i).obj V)) :=
      ModuleCat.isZero_iff_subsingleton.1
        ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero
          (isZero_component_inclusion X h V))
    exact Module.finrank_zero_of_subsingleton

/-- The matrix of the `i`-th coordinate inclusion from the object `E` with one coordinate: its
only row has the entry of dimension `1` at `i` and entries of dimension `0` elsewhere. -/
theorem finrank_matrix_coordInclusion (i j : Fin X.rank) :
    Module.finrank k (Hom.matrix (coordInclusion E e X i) e j) = if i = j then 1 else 0 := by
  refine (finrank_component_inclusion X i j _).trans ?_
  rw [finrank_component_simple E e e, if_pos rfl]

/-- The matrix of the `i`-th coordinate projection to the object `E` with one coordinate: its
only column has the entry of dimension `1` at `i` and entries of dimension `0` elsewhere. -/
theorem finrank_matrix_coordProjection (i j : Fin X.rank) :
    Module.finrank k (Hom.matrix (coordProjection E e X i) j e) = if i = j then 1 else 0 := by
  refine (finrank_component_inclusion E e e _).trans ?_
  rw [if_pos rfl, finrank_component_simple X j i]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

end Matrix

/-- The object `2` of the 2-category of 2-vector spaces is a direct sum of two copies of the
object `1`: the inclusions are the two coordinate inclusions, with the matrices `(1 0)` and
`(0 1)`, and the projections are the two coordinate projections. -/
def directSumOneOne : Bicategory.BinaryDirectSum (⟨1⟩ : KV2Vect k) ⟨1⟩ :=
  coordDirectSum (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
    (fun j => Subsingleton.elim (α := Fin 1) j 0) (i₀ := (0 : Fin 2)) (i₁ := (1 : Fin 2))
    (show (0 : Fin 2) ≠ 1 by decide) (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide)

/-- The direct sum of two copies of the object `1` is the object `2`. -/
theorem directSumOneOne_pt : (directSumOneOne (k := k)).pt = ⟨2⟩ := rfl

/-- The matrices of the two inclusions of the direct sum `1 ⊞ 1 = 2` are the rows `(1 0)` and
`(0 1)`: every coordinate of the object `2` has dimension `1` in exactly one of them. -/
theorem finrank_matrix_directSumOneOne_ι (j : Fin 2) :
    Module.finrank k (Hom.matrix (directSumOneOne (k := k)).ι₁ (0 : Fin 1) j) +
      Module.finrank k (Hom.matrix (directSumOneOne (k := k)).ι₂ (0 : Fin 1) j) = 1 := by
  have h₁ := finrank_matrix_coordInclusion (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
    (0 : Fin 2) j
  have h₂ := finrank_matrix_coordInclusion (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
    (1 : Fin 2) j
  exact (congrArg₂ (· + ·) h₁ h₂).trans
    ((show ∀ j : Fin 2, ((if (0 : Fin 2) = j then 1 else 0) +
      (if (1 : Fin 2) = j then 1 else 0) : ℕ) = 1 by decide) j)

/-- The matrices of the two projections of the direct sum `1 ⊞ 1 = 2` are the transposes of the
matrices of the two inclusions. -/
theorem finrank_matrix_directSumOneOne_π (j : Fin 2) :
    Module.finrank k (Hom.matrix (directSumOneOne (k := k)).π₁ j (0 : Fin 1)) =
        Module.finrank k (Hom.matrix (directSumOneOne (k := k)).ι₁ (0 : Fin 1) j) ∧
      Module.finrank k (Hom.matrix (directSumOneOne (k := k)).π₂ j (0 : Fin 1)) =
        Module.finrank k (Hom.matrix (directSumOneOne (k := k)).ι₂ (0 : Fin 1) j) :=
  ⟨(finrank_matrix_coordProjection (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
      (0 : Fin 2) j).trans
      (finrank_matrix_coordInclusion (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
        (0 : Fin 2) j).symm,
    (finrank_matrix_coordProjection (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
      (1 : Fin 2) j).trans
      (finrank_matrix_coordInclusion (⟨1⟩ : KV2Vect k) (0 : Fin 1) (⟨2⟩ : KV2Vect k)
        (1 : Fin 2) j).symm⟩

end KV2Vect
