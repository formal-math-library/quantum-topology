/-
Left adjoints relative to a functor, from Mathlib's partial left adjoints.
-/
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Relative left adjoints

Let `F : D ⥤ C` and `S : E ⥤ C` be functors such that every `S X` lies in the domain of
definition of the partial left adjoint of `F`, that is `Y ↦ (S X ⟶ F Y)` is corepresentable.
Then there is a functor `G : E ⥤ D`, the left adjoint of `F` relative to `S`, with bijections
`(G X ⟶ Y) ≃ (S X ⟶ F Y)` natural in both variables.

* `CategoryTheory.Functor.partialLeftAdjointIsColimitMapCocone`: the partial left adjoint
  turns colimit cocones of `C` that lie in its domain into colimit cocones.
* `CategoryTheory.Functor.relativeLeftAdjoint`, `CategoryTheory.Functor.relativeHomEquiv`.
* `preservesFiniteColimits_relativeLeftAdjoint`, `additive_relativeLeftAdjoint`,
  `relativeLeftAdjoint_map_smul`: the relative left adjoint inherits from `S` the preservation
  of finite colimits, and additivity and linearity when `F` has them too.
-/

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃ w w'

namespace CategoryTheory.Functor

section Colimit

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C)
variable {J : Type w} [Category.{w'} J] {K : J ⥤ F.PartialLeftAdjointSource}

/-- A cocone over the image of a diagram under the partial left adjoint of `F`, transposed
to a cocone in `C` over the diagram itself, with point the image under `F` of the point. -/
noncomputable def partialLeftAdjointTransposeCocone (s : Cocone (K ⋙ F.partialLeftAdjoint)) :
    Cocone (K ⋙ ObjectProperty.ι _) where
  pt := F.obj s.pt
  ι :=
    { app := fun j => F.partialLeftAdjointHomEquiv (X := K.obj j) (s.ι.app j)
      naturality := fun j j' φ => by
        have h : F.partialLeftAdjointMap (K.map φ) ≫ s.ι.app j' = s.ι.app j := s.w φ
        have h2 := F.partialLeftAdjointHomEquiv_map_comp (K.map φ) (s.ι.app j')
        rw [h] at h2
        exact h2.symm.trans (Category.comp_id _).symm }

/-- The partial left adjoint of a functor `F : D ⥤ C` turns a cocone in its domain of
definition that is a colimit cocone in `C` into a colimit cocone of `D`. -/
noncomputable def partialLeftAdjointIsColimitMapCocone (c : Cocone K)
    (hc : IsColimit ((ObjectProperty.ι _).mapCocone c)) :
    IsColimit (F.partialLeftAdjoint.mapCocone c) where
  desc s := (F.partialLeftAdjointHomEquiv (X := c.pt) (Y := s.pt)).symm
    (hc.desc (partialLeftAdjointTransposeCocone F s))
  fac s j := by
    refine (F.partialLeftAdjointHomEquiv (X := K.obj j)).injective ?_
    refine (F.partialLeftAdjointHomEquiv_map_comp (c.ι.app j) _).trans ?_
    refine (congrArg (fun t => (c.ι.app j).hom ≫ t) (Equiv.apply_symm_apply _ _)).trans ?_
    exact hc.fac (partialLeftAdjointTransposeCocone F s) j
  uniq s m hm := by
    refine (F.partialLeftAdjointHomEquiv (X := c.pt)).injective ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    refine hc.hom_ext fun j => ?_
    refine Eq.trans ?_ (hc.fac (partialLeftAdjointTransposeCocone F s) j).symm
    have h := F.partialLeftAdjointHomEquiv_map_comp (c.ι.app j) m
    have h' : F.partialLeftAdjointMap (c.ι.app j) ≫ m = s.ι.app j := hm j
    rw [h'] at h
    exact h.symm

end Colimit

section Relative

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C)
variable {E : Type u₃} [Category.{v₃} E] (S : E ⥤ C)
variable (h : ∀ X : E, F.leftAdjointObjIsDefined (S.obj X))

/-- The left adjoint of `F : D ⥤ C` relative to a functor `S : E ⥤ C` whose values lie in
the domain of definition of the partial left adjoint of `F`: a functor `G : E ⥤ D` with
bijections `(G X ⟶ Y) ≃ (S X ⟶ F Y)` natural in `X` and `Y`. -/
noncomputable def relativeLeftAdjoint : E ⥤ D :=
  ObjectProperty.lift _ S h ⋙ F.partialLeftAdjoint

/-- The bijection `(G X ⟶ Y) ≃ (S X ⟶ F Y)` for the left adjoint `G` of `F` relative to
`S`. -/
noncomputable def relativeHomEquiv (X : E) (Y : D) :
    ((relativeLeftAdjoint F S h).obj X ⟶ Y) ≃ (S.obj X ⟶ F.obj Y) :=
  F.partialLeftAdjointHomEquiv (X := (ObjectProperty.lift _ S h).obj X)

/-- The relative adjunction bijection is natural in the second variable. -/
theorem relativeHomEquiv_comp {X : E} {Y Y' : D} (f : (relativeLeftAdjoint F S h).obj X ⟶ Y)
    (g : Y ⟶ Y') :
    relativeHomEquiv F S h X Y' (f ≫ g) = relativeHomEquiv F S h X Y f ≫ F.map g :=
  F.partialLeftAdjointHomEquiv_comp (X := (ObjectProperty.lift _ S h).obj X) f g

/-- The relative adjunction bijection is natural in the first variable. -/
theorem relativeHomEquiv_map_comp {X X' : E} {Y : D} (f : X ⟶ X')
    (g : (relativeLeftAdjoint F S h).obj X' ⟶ Y) :
    relativeHomEquiv F S h X Y ((relativeLeftAdjoint F S h).map f ≫ g) =
      S.map f ≫ relativeHomEquiv F S h X' Y g :=
  F.partialLeftAdjointHomEquiv_map_comp ((ObjectProperty.lift _ S h).map f) g

/-- The relative adjunction bijection is composition of the image under `F` with the unit. -/
theorem relativeHomEquiv_eq {X : E} {Y : D} (f : (relativeLeftAdjoint F S h).obj X ⟶ Y) :
    relativeHomEquiv F S h X Y f = relativeHomEquiv F S h X _ (𝟙 _) ≫ F.map f := by
  rw [← relativeHomEquiv_comp, Category.id_comp]

/-- The relative left adjoint on morphisms, through the adjunction bijection. -/
theorem relativeHomEquiv_map {X X' : E} (f : X ⟶ X') :
    relativeHomEquiv F S h X _ ((relativeLeftAdjoint F S h).map f) =
      S.map f ≫ relativeHomEquiv F S h X' _ (𝟙 _) := by
  rw [← relativeHomEquiv_map_comp, Category.comp_id]

/-- A relative left adjoint preserves the colimits that the functor `S` preserves. -/
theorem preservesColimit_relativeLeftAdjoint {J : Type w} [Category.{w'} J]
    (K : J ⥤ E) [PreservesColimit K S] : PreservesColimit K (relativeLeftAdjoint F S h) where
  preserves {c} hc := ⟨partialLeftAdjointIsColimitMapCocone F
    ((ObjectProperty.lift _ S h).mapCocone c) (isColimitOfPreserves S hc)⟩

/-- A relative left adjoint preserves finite colimits when the functor `S` does. -/
theorem preservesFiniteColimits_relativeLeftAdjoint [PreservesFiniteColimits S] :
    PreservesFiniteColimits (relativeLeftAdjoint F S h) where
  preservesFiniteColimits _ _ _ :=
    { preservesColimit := fun {K} => preservesColimit_relativeLeftAdjoint F S h K }

end Relative

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C)
variable {E : Type u₃} [Category.{v₃} E] (S : E ⥤ C)
variable (h : ∀ X : E, F.leftAdjointObjIsDefined (S.obj X))
variable [Preadditive C] [Preadditive D] [F.Additive]

/-- For additive `F`, the relative adjunction bijection is additive. -/
theorem relativeHomEquiv_add {X : E} {Y : D} (f g : (relativeLeftAdjoint F S h).obj X ⟶ Y) :
    relativeHomEquiv F S h X Y (f + g) =
      relativeHomEquiv F S h X Y f + relativeHomEquiv F S h X Y g := by
  rw [relativeHomEquiv_eq F S h f, relativeHomEquiv_eq F S h g,
    relativeHomEquiv_eq F S h (f + g), F.map_add, Preadditive.comp_add]

/-- A left adjoint of an additive functor relative to an additive functor is additive. -/
theorem additive_relativeLeftAdjoint [Preadditive E] [S.Additive] :
    (relativeLeftAdjoint F S h).Additive where
  map_add {X Y f g} := by
    apply (relativeHomEquiv F S h X _).injective
    rw [relativeHomEquiv_add, relativeHomEquiv_map, relativeHomEquiv_map, relativeHomEquiv_map,
      S.map_add, Preadditive.add_comp]

variable (k : Type w) [Semiring k] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
variable [F.Linear k]

omit [F.Additive] in
/-- For linear `F`, the relative adjunction bijection is linear. -/
theorem relativeHomEquiv_smul {X : E} {Y : D} (a : k)
    (f : (relativeLeftAdjoint F S h).obj X ⟶ Y) :
    relativeHomEquiv F S h X Y (a • f) = a • relativeHomEquiv F S h X Y f := by
  rw [relativeHomEquiv_eq F S h f, relativeHomEquiv_eq F S h (a • f), F.map_smul,
    Linear.comp_smul]

omit [F.Additive] in
/-- A left adjoint of a linear functor relative to a linear functor is linear on
morphisms. -/
theorem relativeLeftAdjoint_map_smul [Preadditive E] [CategoryTheory.Linear k E] [S.Additive]
    [S.Linear k]
    {X Y : E} (f : X ⟶ Y) (a : k) :
    (relativeLeftAdjoint F S h).map (a • f) = a • (relativeLeftAdjoint F S h).map f := by
  apply (relativeHomEquiv F S h X _).injective
  rw [relativeHomEquiv_smul, relativeHomEquiv_map, relativeHomEquiv_map, S.map_smul,
    Linear.smul_comp]

end Preadditive

end CategoryTheory.Functor
