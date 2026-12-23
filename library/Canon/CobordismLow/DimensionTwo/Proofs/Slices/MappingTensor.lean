import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting

/-!
# Weak equivalences of mapping spaces in families

A map of mapping spaces acts on the families of maps over a simplicial set of parameters,
compatibly with homotopies. So when restriction along a map of diagrams is a weak equivalence
of Kan complexes, so is restriction along its product with a simplicial set.

## Main definitions

* `CobordismLow.MappingTensor.parameterMap K g`: the action of a map of mapping spaces on families.

## Main results

* `CobordismLow.MappingTensor.isWeakEquivalence_precomp_tensorRight`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon Canon.mapSpace

noncomputable section

namespace CobordismLow.MappingTensor

variable {J : Type} [SmallCategory J] {W X X' Z : J ⥤ SSet.{u}}

/-- The tensor correspondence is natural in the parameters of the maps. -/
theorem tensorEquiv_naturality (K : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B)
    (ψ : B ⟶ mapSpace (X ⋙ tensorRight K) Z) :
    tensorEquiv X Z K A (i ≫ ψ) = K ◁ i ≫ tensorEquiv X Z K B ψ := by
  have h := tensorEquiv_comp (X := X) (Z := Z) (𝟙 K) i ψ
  rw [id_tensorHom, show Functor.whiskerLeft X ((tensoringRight SSet.{u}).map (𝟙 K)) = 𝟙 _ by
    ext j : 2; simp, precomp_id, Category.comp_id] at h
  exact h

/-- A map of mapping spaces applied to each member of a family. -/
def parameterMap (K : SSet.{u}) (g : mapSpace X Z ⟶ mapSpace X' Z) :
    mapSpace (X ⋙ tensorRight K) Z ⟶ mapSpace (X' ⋙ tensorRight K) Z :=
  (tensorEquiv X' Z K _).symm (tensorEquiv X Z K _ (𝟙 _) ≫ g)

/-- The action on families is composition on their members. -/
theorem tensorEquiv_comp_parameterMap (K : SSet.{u}) (g : mapSpace X Z ⟶ mapSpace X' Z)
    {L : SSet.{u}} (ψ : L ⟶ mapSpace (X ⋙ tensorRight K) Z) :
    tensorEquiv X' Z K L (ψ ≫ parameterMap K g) = tensorEquiv X Z K L ψ ≫ g := by
  rw [tensorEquiv_naturality, parameterMap, Equiv.apply_symm_apply, ← Category.assoc,
    ← tensorEquiv_naturality, Category.comp_id]

/-- The action on families is functorial. -/
theorem parameterMap_comp (K : SSet.{u}) (g : mapSpace W Z ⟶ mapSpace X Z)
    (g' : mapSpace X Z ⟶ mapSpace X' Z) :
    parameterMap K g ≫ parameterMap K g' = parameterMap K (g ≫ g') := by
  refine (tensorEquiv X' Z K _).injective ?_
  rw [tensorEquiv_comp_parameterMap, parameterMap, parameterMap, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Category.assoc]

/-- The identity acts as the identity. -/
theorem parameterMap_id (K : SSet.{u}) :
    parameterMap K (𝟙 (mapSpace X Z)) = 𝟙 _ := by
  rw [parameterMap, Category.comp_id, Equiv.symm_apply_apply]

/-- Restriction acts as restriction along the product. -/
theorem parameterMap_precomp (K : SSet.{u}) (f : X ⟶ X') :
    parameterMap K (precomp f Z) = precomp (Functor.whiskerRight f (tensorRight K)) Z := by
  rw [parameterMap, ← tensorEquiv_precomp, Equiv.symm_apply_apply, Category.id_comp]

/-- The action on families of a homotopy. -/
def parameterHomotopy (K : SSet.{u}) {g g' : mapSpace X Z ⟶ mapSpace X' Z}
    (H : SSet.Homotopy g g') : SSet.Homotopy (parameterMap K g) (parameterMap K g') where
  h := (tensorEquiv X' Z K _).symm
    ((α_ _ _ _).inv ≫ tensorEquiv X Z K _ (𝟙 _) ▷ Δ[1] ≫ H.h)
  h₀ := by
    refine (tensorEquiv X' Z K _).injective ?_
    rw [tensorEquiv_naturality, Equiv.apply_symm_apply]
    refine Eq.trans ?_ ((congrArg (tensorEquiv X Z K _ (𝟙 _) ≫ ·) H.h₀).trans
      (Equiv.apply_symm_apply _ _).symm)
    rw [← Category.assoc, show K ◁ SSet.ι₀ ≫ (α_ _ _ _).inv = SSet.ι₀ from rfl,
      ← Category.assoc, ← Category.assoc, ← SSet.ι₀_comp]
  h₁ := by
    refine (tensorEquiv X' Z K _).injective ?_
    rw [tensorEquiv_naturality, Equiv.apply_symm_apply]
    refine Eq.trans ?_ ((congrArg (tensorEquiv X Z K _ (𝟙 _) ≫ ·) H.h₁).trans
      (Equiv.apply_symm_apply _ _).symm)
    rw [← Category.assoc, show K ◁ SSet.ι₁ ≫ (α_ _ _ _).inv = SSet.ι₁ from rfl,
      ← Category.assoc, ← Category.assoc, ← SSet.ι₁_comp]
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The action on families respects homotopy classes. -/
theorem mk_parameterMap_congr (K : SSet.{u}) {g g' : mapSpace X Z ⟶ mapSpace X' Z}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk (parameterMap K g) = HomotopyClass.mk (parameterMap K g') :=
  congrArg (Quot.lift (fun t ↦ HomotopyClass.mk (parameterMap K t))
    fun _ _ ⟨H⟩ ↦ HomotopyClass.mk_eq_of_homotopy (parameterHomotopy K H)) h

/-- **Weak equivalences in families.** When restriction along a map is a weak equivalence of
mapping spaces into an injectively fibrant diagram, so is restriction along its product with a
simplicial set. -/
theorem isWeakEquivalence_precomp_tensorRight {f : X ⟶ X'} (hZ : IsInjectivelyFibrant Z)
    (h : Canon.IsWeakEquivalence (precomp f Z)) (K : SSet.{u}) :
    Canon.IsWeakEquivalence (precomp (Functor.whiskerRight f (tensorRight K)) Z) := by
  have := kanComplex (X := X) hZ
  have := kanComplex (X := X') hZ
  obtain ⟨g, hg, hg'⟩ := ((Bridge.isWeakEquivalence_iff _).1 h).exists_homotopyInverse
  refine (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_of_homotopyInverse _ (parameterMap K g) ?_ ?_)
  · rw [← parameterMap_precomp, parameterMap_comp, ← parameterMap_id K]
    exact mk_parameterMap_congr K hg
  · rw [← parameterMap_precomp, parameterMap_comp, ← parameterMap_id K]
    exact mk_parameterMap_congr K hg'

end CobordismLow.MappingTensor
