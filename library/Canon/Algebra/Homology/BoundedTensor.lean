/-
The tensor product of bounded complexes over an additive monoidal category, as a functor on
pairs of objects of the homotopy category.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Canon.Lemmas.CategoryTheory.Limits.FiniteSupportCoproduct
import Canon.Lemmas.Homology.MapBifunctorMap
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Products.Basic

/-!
# The tensor product of bounded complexes

Let `S` be an additive monoidal category whose tensor product is additive in each variable.  The
tensor product of two bounded cochain complexes `M` and `N` over `S` is the complex with
`(M ⊗ N)^n = ⨁_{i + j = n} M^i ⊗ N^j` and with the differential
`d_M ⊗ id + (-1)^i id ⊗ d_N` on the summand `M^i ⊗ N^j`.  It is bounded again, a pair of chain
maps `f` and `g` gives the chain map `f ⊗ g`, and homotopic maps give homotopic maps, so the
construction is a functor `K(S) × K(S) ⥤ K(S)` on the homotopy category `K(S)` of bounded
complexes.

## Main definition

* `BoundedHomotopyCategory.tensor`: the tensor product `K(S) × K(S) ⥤ K(S)`.

The complexes are handled with Mathlib's total complex of the bicomplex `M^i ⊗ N^j`; the rule of
signs is `CochainComplex.koszulShape`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

/-- The rule of signs for the tensor product of two cochain complexes: the summand of bidegree
`(i, j)` has degree `i + j`, the differential of the first factor carries no sign on it, and the
differential of the second factor carries the sign `(-1) ^ i`. -/
@[instance_reducible]
def koszulShape :
    TotalComplexShape (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  π p := p.1 + p.2
  ε₁ _ := 1
  ε₂ p := p.1.negOnePow
  rel₁ h i₂ := by simp only [ComplexShape.up_Rel] at h ⊢; omega
  rel₂ i₁ h := by simp only [ComplexShape.up_Rel] at h ⊢; omega
  ε₂_ε₁ h₁ h₂ := by
    simp only [ComplexShape.up_Rel] at h₁ h₂
    subst h₁ h₂
    simp [Int.negOnePow_succ]

end CochainComplex

namespace BoundedHomotopyCategory

attribute [local instance 2000] CochainComplex.koszulShape

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasFiniteBiproducts S]
  [MonoidalCategory S] [MonoidalPreadditive S]

/-- For two bounded complexes, the direct sums `⨁_{i + j = n} M^i ⊗ N^j` exist: all but finitely
many of the summands are zero objects. -/
theorem hasMapBifunctor (X Y : BoundedHomotopyCategory S) :
    HasMapBifunctor X.obj.as Y.obj.as (curriedTensor S) (ComplexShape.up ℤ) := by
  intro n
  refine hasCoproduct_of_isZero_of_finite _
    {p | ¬ IsZero (X.obj.as.X p.1.1) ∧ ¬ IsZero (Y.obj.as.X p.1.2)} ?_ ?_
  · have hX : {i : ℤ | ¬ IsZero (X.obj.as.X i)}.Finite := X.property
    have hY : {i : ℤ | ¬ IsZero (Y.obj.as.X i)}.Finite := Y.property
    exact Set.Finite.preimage Subtype.val_injective.injOn (hX.prod hY)
  · rintro ⟨⟨i, j⟩, hij⟩ h
    by_cases hi : IsZero (X.obj.as.X i)
    · exact (tensorRight (Y.obj.as.X j)).map_isZero hi
    · have hj : IsZero (Y.obj.as.X j) := by
        by_contra hj
        exact h ⟨hi, hj⟩
      exact (tensorLeft (X.obj.as.X i)).map_isZero hj

attribute [local instance] hasMapBifunctor

/-- The tensor product `M ⊗ N` of two bounded complexes, as a cochain complex: in degree `n` it
is the direct sum of the `M^i ⊗ N^j` with `i + j = n`, and its differential is
`d_M ⊗ id + (-1) ^ i id ⊗ d_N` on the summand `M^i ⊗ N^j`. -/
noncomputable def tensorComplex (X Y : BoundedHomotopyCategory S) : CochainComplex S ℤ :=
  mapBifunctor X.obj.as Y.obj.as (curriedTensor S) (ComplexShape.up ℤ)

/-- The inclusion of the summand `M^i ⊗ N^j` in the term of degree `n = i + j` of the tensor
product `M ⊗ N`. -/
noncomputable def ιTensor (X Y : BoundedHomotopyCategory S) (i j n : ℤ) (h : i + j = n) :
    X.obj.as.X i ⊗ Y.obj.as.X j ⟶ (tensorComplex X Y).X n :=
  ιMapBifunctor X.obj.as Y.obj.as (curriedTensor S) (ComplexShape.up ℤ) i j n h

/-- The tensor product of two bounded complexes is bounded. -/
theorem isBounded_tensorComplex (X Y : BoundedHomotopyCategory S) :
    (tensorComplex X Y).IsBounded := by
  have hX : {i : ℤ | ¬ IsZero (X.obj.as.X i)}.Finite := X.property
  have hY : {i : ℤ | ¬ IsZero (Y.obj.as.X i)}.Finite := Y.property
  refine ((hX.prod hY).image fun p : ℤ × ℤ => p.1 + p.2).subset fun n hn => ?_
  by_contra hn'
  refine hn ?_
  rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun i j h => ?_
  have hij : IsZero ((X.obj.as.X i) ⊗ (Y.obj.as.X j)) := by
    by_cases hi : IsZero (X.obj.as.X i)
    · exact (tensorRight (Y.obj.as.X j)).map_isZero hi
    · have hj : IsZero (Y.obj.as.X j) := by
        by_contra hj
        exact hn' ⟨(i, j), ⟨hi, hj⟩, h⟩
      exact (tensorLeft (X.obj.as.X i)).map_isZero hj
  exact hij.eq_of_src _ _

/-- The tensor product `f ⊗ g` of two chain maps between bounded complexes: on the summand
`M^i ⊗ N^j` it is `f^i ⊗ g^j`. -/
noncomputable def tensorComplexMap {X X' Y Y' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (g : Y.obj.as ⟶ Y'.obj.as) :
    tensorComplex X Y ⟶ tensorComplex X' Y' :=
  mapBifunctorMap f g (curriedTensor S) (ComplexShape.up ℤ)

/-- The tensor product of chain maps on a summand: `(f ⊗ g) ∘ ι = ι ∘ (f^i ⊗ g^j)`. -/
theorem ιTensor_tensorComplexMap {X X' Y Y' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (g : Y.obj.as ⟶ Y'.obj.as) (i j n : ℤ) (h : i + j = n) :
    ιTensor X Y i j n h ≫ (tensorComplexMap f g).f n =
      (f.f i ⊗ₘ g.f j) ≫ ιTensor X' Y' i j n h :=
  (ι_mapBifunctorMap f g (curriedTensor S) (ComplexShape.up ℤ) i j n h).trans
    (by
      simp only [curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, ιTensor]
      exact (Category.assoc _ _ _).symm)

/-- The tensor product of the identity chain maps is the identity. -/
theorem tensorComplexMap_id (X Y : BoundedHomotopyCategory S) :
    tensorComplexMap (X := X) (X' := X) (Y := Y) (Y' := Y) (𝟙 X.obj.as) (𝟙 Y.obj.as) =
      𝟙 (tensorComplex X Y) :=
  mapBifunctorMap_id (curriedTensor S) (ComplexShape.up ℤ) X.obj.as Y.obj.as

/-- The tensor product of chain maps is compatible with composition. -/
theorem tensorComplexMap_comp {X X' X'' Y Y' Y'' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (f' : X'.obj.as ⟶ X''.obj.as)
    (g : Y.obj.as ⟶ Y'.obj.as) (g' : Y'.obj.as ⟶ Y''.obj.as) :
    tensorComplexMap (X := X) (X' := X'') (Y := Y) (Y' := Y'') (f ≫ f') (g ≫ g') =
      tensorComplexMap (X' := X') (Y' := Y') f g ≫ tensorComplexMap f' g' :=
  mapBifunctorMap_comp (curriedTensor S) (ComplexShape.up ℤ) f f' g g'

/-- Homotopic chain maps have homotopic tensor products: the class of `f ⊗ g` in the homotopy
category depends only on the classes of `f` and `g`. -/
theorem quotient_map_tensorComplexMap_eq {X X' Y Y' : BoundedHomotopyCategory S}
    {f f' : X.obj.as ⟶ X'.obj.as} {g g' : Y.obj.as ⟶ Y'.obj.as}
    (hf : (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f =
      (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f')
    (hg : (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map g =
      (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map g') :
    (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (tensorComplexMap f g) =
      (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (tensorComplexMap f' g') :=
  HomotopyCategory.eq_of_homotopy _ _
    ((mapBifunctorMapHomotopy₁ (HomotopyCategory.homotopyOfEq f f' hf) g (curriedTensor S)
      (ComplexShape.up ℤ)).trans
      (mapBifunctorMapHomotopy₂ f' (HomotopyCategory.homotopyOfEq g g' hg) (curriedTensor S)
        (ComplexShape.up ℤ)))

/-- The tensor product `M ⊗ N` of two objects of the homotopy category `K(S)` of bounded
complexes: the class of the tensor product of the two complexes. -/
noncomputable def tensorObj (X Y : BoundedHomotopyCategory S) : BoundedHomotopyCategory S :=
  ⟨(HomotopyCategory.quotient S (ComplexShape.up ℤ)).obj (tensorComplex X Y),
    isBounded_tensorComplex X Y⟩

/-- The tensor product `f ⊗ g` of two morphisms of `K(S)`: the class of the tensor product of
chain maps representing `f` and `g`. -/
noncomputable def tensorHom {X X' Y Y' : BoundedHomotopyCategory S} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map
    (tensorComplexMap f.hom.out g.hom.out))

/-- The tensor product of the classes of two chain maps is the class of their tensor product. -/
theorem tensorHom_homMk_quotient_map {X X' Y Y' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (g : Y.obj.as ⟶ Y'.obj.as) :
    tensorHom (X := X) (X' := X') (Y := Y) (Y' := Y')
        (ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f))
        (ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map g)) =
      ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map
        (tensorComplexMap f g)) := by
  refine ObjectProperty.hom_ext _ ?_
  exact quotient_map_tensorComplexMap_eq (HomotopyCategory.quotient_map_out _)
    (HomotopyCategory.quotient_map_out _)

omit [HasFiniteBiproducts S] [MonoidalCategory S] [MonoidalPreadditive S] in
/-- Every morphism of `K(S)` is the class of a chain map. -/
theorem exists_homMk_quotient_map {X X' : BoundedHomotopyCategory S} (f : X ⟶ X') :
    ∃ φ : X.obj.as ⟶ X'.obj.as,
      f = ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map φ) :=
  ⟨f.hom.out, ObjectProperty.hom_ext _ (HomotopyCategory.quotient_map_out f.hom).symm⟩

/-- The tensor product of two identity morphisms of `K(S)` is the identity. -/
theorem tensorHom_id (X Y : BoundedHomotopyCategory S) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  have hX : 𝟙 X = ObjectProperty.homMk
      ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (𝟙 X.obj.as)) :=
    ObjectProperty.hom_ext _
      ((CategoryTheory.Functor.map_id (HomotopyCategory.quotient S (ComplexShape.up ℤ))
        X.obj.as).symm)
  have hY : 𝟙 Y = ObjectProperty.homMk
      ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (𝟙 Y.obj.as)) :=
    ObjectProperty.hom_ext _
      ((CategoryTheory.Functor.map_id (HomotopyCategory.quotient S (ComplexShape.up ℤ))
        Y.obj.as).symm)
  refine (congrArg₂ tensorHom hX hY).trans ((tensorHom_homMk_quotient_map _ _).trans ?_)
  refine ObjectProperty.hom_ext _ ?_
  exact (congrArg (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map
    (tensorComplexMap_id X Y)).trans (CategoryTheory.Functor.map_id _ _)

/-- The tensor product of morphisms of `K(S)` is compatible with composition. -/
theorem tensorHom_comp {X X' X'' Y Y' Y'' : BoundedHomotopyCategory S} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' := by
  obtain ⟨φ, rfl⟩ := exists_homMk_quotient_map f
  obtain ⟨φ', rfl⟩ := exists_homMk_quotient_map f'
  obtain ⟨ψ, rfl⟩ := exists_homMk_quotient_map g
  obtain ⟨ψ', rfl⟩ := exists_homMk_quotient_map g'
  have hφ : ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map φ) ≫
      ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map φ') =
      (ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (φ ≫ φ')) :
        X ⟶ X'') :=
    ObjectProperty.hom_ext _
      (CategoryTheory.Functor.map_comp (HomotopyCategory.quotient S (ComplexShape.up ℤ))
        φ φ').symm
  have hψ : ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map ψ) ≫
      ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map ψ') =
      (ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map (ψ ≫ ψ')) :
        Y ⟶ Y'') :=
    ObjectProperty.hom_ext _
      (CategoryTheory.Functor.map_comp (HomotopyCategory.quotient S (ComplexShape.up ℤ))
        ψ ψ').symm
  refine (congrArg₂ tensorHom hφ hψ).trans ((tensorHom_homMk_quotient_map _ _).trans ?_)
  refine (ObjectProperty.hom_ext _ ?_).trans (congrArg₂ (· ≫ ·)
    (tensorHom_homMk_quotient_map φ ψ).symm (tensorHom_homMk_quotient_map φ' ψ').symm)
  exact (congrArg (HomotopyCategory.quotient S (ComplexShape.up ℤ)).map
    (tensorComplexMap_comp φ φ' ψ ψ')).trans (CategoryTheory.Functor.map_comp _ _ _)

/-- The **tensor product of bounded complexes** over an additive monoidal category `S` whose
tensor product is additive in each variable, as a functor `K(S) × K(S) ⥤ K(S)` on the homotopy
category `K(S)` of bounded cochain complexes.  It sends a pair of complexes `M`, `N` to the
complex `M ⊗ N` with `(M ⊗ N)^n = ⨁_{i + j = n} M^i ⊗ N^j` and with the differential
`d_M ⊗ id + (-1) ^ i id ⊗ d_N` on the summand `M^i ⊗ N^j`, and the classes of chain maps `f` and
`g` to the class of the chain map `f ⊗ g`, which is `f^i ⊗ g^j` on the summand `M^i ⊗ N^j`.

See more: khovanov-functor-valued-tangles p.21 -/
noncomputable def tensor :
    BoundedHomotopyCategory S × BoundedHomotopyCategory S ⥤ BoundedHomotopyCategory S where
  obj p := tensorObj p.1 p.2
  map f := tensorHom f.1 f.2
  map_id p := tensorHom_id p.1 p.2
  map_comp f g := tensorHom_comp f.1 g.1 f.2 g.2

end BoundedHomotopyCategory
