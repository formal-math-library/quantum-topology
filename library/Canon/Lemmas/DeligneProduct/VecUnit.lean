import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.Deligne

/-!
# Deligne products with the category of vector spaces

Let `T : C × D ⥤ E` exhibit `E` as the Deligne product of two `k`-linear categories
(`TensorCat.IsDeligneProduct`).  The functor is additive in each variable, so it turns direct
sums in either variable into direct sums of `E`, and a direct sum of copies of an object in the
first variable may be moved to the second:
`T (X ⊕ ⋯ ⊕ X, Y) ≅ T (X, Y ⊕ ⋯ ⊕ Y)` (`TensorCat.IsDeligneProduct.nonempty_iso_map_bicone`).

Every finite-dimensional vector space is a direct sum of copies of the line `k`.  Hence, when
the first factor is the category of finite-dimensional vector spaces and the second has finite
direct sums, every object of the product is isomorphic to some `T (k, Y)`
(`TensorCat.IsDeligneProduct.exists_iso_map_unit_fgModuleCat`): the functor `Y ↦ T (k, Y)` is
essentially surjective.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe w v u u₁ u₂ u₃

/-- The images of two composable pairs of morphisms compose to the image of the pair of
composites. -/
private theorem map_mkHom_comp_mkHom {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] {E : Type u₃} [Category.{v} E] (T : C × D ⥤ E) {X X' X'' : C}
    {Y Y' Y'' : D} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    T.map (Prod.mkHom f g) ≫ T.map (Prod.mkHom f' g') = T.map (Prod.mkHom (f ≫ f') (g ≫ g')) :=
  (T.map_comp _ _).symm

namespace IsDeligneProduct

section General

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- A functor exhibiting a Deligne product sends a pair with a zero first member to zero. -/
theorem map_mkHom_zero_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (g : Y ⟶ Y') :
    T.map (Prod.mkHom (0 : X ⟶ X') g) = 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  rw [← he, TensorProduct.zero_tmul, map_zero]

/-- A functor exhibiting a Deligne product sends a pair with a zero second member to zero. -/
theorem map_mkHom_zero_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (f : X ⟶ X') :
    T.map (Prod.mkHom f (0 : Y ⟶ Y')) = 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  rw [← he, TensorProduct.tmul_zero, map_zero]

/-- A functor exhibiting a Deligne product is additive in the first variable. -/
theorem map_mkHom_sum_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ X')) (g : Y ⟶ Y') :
    T.map (Prod.mkHom (∑ i ∈ s, f i) g) = ∑ i ∈ s, T.map (Prod.mkHom (f i) g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  simp only [← he, TensorProduct.sum_tmul, map_sum]

/-- A functor exhibiting a Deligne product is additive in the second variable. -/
theorem map_mkHom_sum_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} {ι : Type*}
    (s : Finset ι) (f : X ⟶ X') (g : ι → (Y ⟶ Y')) :
    T.map (Prod.mkHom f (∑ i ∈ s, g i)) = ∑ i ∈ s, T.map (Prod.mkHom f (g i)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  simp only [← he, TensorProduct.tmul_sum, map_sum]

/-- A functor exhibiting a Deligne product turns a direct sum in the second variable into a
direct sum: if `c` exhibits `c.pt` as the direct sum of a finite family `Y`, then `T (X, c.pt)`
is a direct sum of the objects `T (X, Y j)`. -/
theorem exists_bicone_map_right (h : IsDeligneProduct k T) (X : C) {J : Type*} [Fintype J]
    {Y : J → D} (c : Bicone Y) (hc : c.IsBilimit) :
    ∃ b : Bicone (fun j => T.obj (X, Y j)), Nonempty b.IsBilimit ∧ b.pt = T.obj (X, c.pt) := by
  classical
  let b : Bicone (fun j => T.obj (X, Y j)) :=
    { pt := T.obj (X, c.pt)
      π := fun j => T.map (Prod.mkHom (𝟙 X) (c.π j))
      ι := fun j => T.map (Prod.mkHom (𝟙 X) (c.ι j))
      ι_π := fun j j' => by
        rw [map_mkHom_comp_mkHom, Category.comp_id]
        by_cases hj : j = j'
        · subst hj
          rw [dif_pos rfl, bicone_ι_π_self, eqToHom_refl]
          exact T.map_id (X, Y j)
        · rw [dif_neg hj, bicone_ι_π_ne c hj, h.map_mkHom_zero_right] }
  refine ⟨b, ⟨isBilimitOfTotal b ?_⟩, rfl⟩
  change ∑ j, T.map (Prod.mkHom (𝟙 X) (c.π j)) ≫ T.map (Prod.mkHom (𝟙 X) (c.ι j)) = 𝟙 _
  simp only [map_mkHom_comp_mkHom, Category.comp_id]
  rw [← h.map_mkHom_sum_right, IsBilimit.total hc]
  exact T.map_id (X, c.pt)

/-- A direct sum of copies of one object may be moved from the first variable of a Deligne
product to the second: if `a` exhibits `a.pt` as a direct sum of copies of `X` and `c` exhibits
`c.pt` as a direct sum of as many copies of `Y`, then `T (a.pt, Y) ≅ T (X, c.pt)`. -/
theorem nonempty_iso_map_bicone (h : IsDeligneProduct k T) {J : Type*} [Fintype J] {X : C}
    {Y : D} (a : Bicone (fun _ : J => X)) (ha : a.IsBilimit) (c : Bicone (fun _ : J => Y))
    (hc : c.IsBilimit) : Nonempty (T.obj (a.pt, Y) ≅ T.obj (X, c.pt)) := by
  classical
  refine ⟨⟨∑ j, T.map (Prod.mkHom (a.π j) (c.ι j)), ∑ j, T.map (Prod.mkHom (a.ι j) (c.π j)),
    ?_, ?_⟩⟩
  · rw [Preadditive.sum_comp]
    have key : ∀ j, T.map (Prod.mkHom (a.π j) (c.ι j)) ≫
        ∑ j', T.map (Prod.mkHom (a.ι j') (c.π j')) =
          T.map (Prod.mkHom (a.π j ≫ a.ι j) (𝟙 Y)) := by
      intro j
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [map_mkHom_comp_mkHom, bicone_ι_π_self]
      · intro j' _ hj'
        rw [map_mkHom_comp_mkHom, bicone_ι_π_ne c (Ne.symm hj'), h.map_mkHom_zero_right]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_congr rfl fun j _ => key j, ← h.map_mkHom_sum_left, IsBilimit.total ha]
    exact T.map_id (a.pt, Y)
  · rw [Preadditive.sum_comp]
    have key : ∀ j, T.map (Prod.mkHom (a.ι j) (c.π j)) ≫
        ∑ j', T.map (Prod.mkHom (a.π j') (c.ι j')) =
          T.map (Prod.mkHom (𝟙 X) (c.π j ≫ c.ι j)) := by
      intro j
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [map_mkHom_comp_mkHom, bicone_ι_π_self]
      · intro j' _ hj'
        rw [map_mkHom_comp_mkHom, bicone_ι_π_ne a (Ne.symm hj'), h.map_mkHom_zero_left]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_congr rfl fun j _ => key j, ← h.map_mkHom_sum_right, IsBilimit.total hc]
    exact T.map_id (X, c.pt)

end General

section Vec

variable {k : Type u} [Field k]
  {D : Type u₂} [Category.{u} D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D]
  {E : Type u₃} [Category.{u} E] [Preadditive E] [Linear k E]
  {T : FGModuleCat.{u} k × D ⥤ E}

/-- **A Deligne product with the vector spaces is covered by the second factor.** If `T`
exhibits `E` as the Deligne product of the category of finite-dimensional vector spaces and a
category `D` with finite direct sums, then every object of `E` is isomorphic to `T (k, Y)` for
some object `Y` of `D`. -/
theorem exists_iso_map_unit_fgModuleCat (h : IsDeligneProduct k T) (Z : E) :
    ∃ Y : D, Nonempty (T.obj (𝟙_ (FGModuleCat.{u} k), Y) ≅ Z) := by
  obtain ⟨n, V, Y, b, ⟨hb⟩, ⟨i⟩⟩ := h.exists_biproduct Z
  let Y' : Fin n → D := fun j => ⨁ fun _ : Fin (Module.finrank k (V j)) => Y j
  have hiso : ∀ j, Nonempty (T.obj (V j, Y j) ≅ T.obj (𝟙_ (FGModuleCat.{u} k), Y' j)) :=
    fun j => h.nonempty_iso_map_bicone (fgModuleCatBasisBicone (V j))
      (fgModuleCatBasisBiconeIsBilimit (V j)) (biproduct.bicone _) (biproduct.isBilimit _)
  obtain ⟨b', ⟨hb'⟩, hpt'⟩ := exists_bicone_of_iso (fun j => (hiso j).some) b hb
  obtain ⟨b'', ⟨hb''⟩, hpt''⟩ := h.exists_bicone_map_right (𝟙_ (FGModuleCat.{u} k))
    (biproduct.bicone Y') (biproduct.isBilimit Y')
  exact ⟨⨁ Y', ⟨(eqToIso hpt'').symm ≪≫ hb''.isLimit.conePointUniqueUpToIso hb'.isLimit ≪≫
    eqToIso hpt' ≪≫ i⟩⟩

end Vec

end IsDeligneProduct

end TensorCat
