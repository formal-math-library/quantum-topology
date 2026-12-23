import Canon.AlgebraicTopology.Chromatic.KnLocal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Topology.Category.TopCat.Limits.Basic

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Chromatic.KnLocal

/-- Cochain complexes of abelian groups (Mathlib's monoidal structure and shift). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The quotient functor `Ch(Ab) → K(Ab)`. -/
abbrev Q : Ch ⥤ HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of abelian groups. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

/-- `K(Ab)` with the tensor product of complexes descended from `Ch(Ab)`, unit `ℤ[0]`. -/
abbrev KAb : Type 1 := LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

instance : Preadditive KAb :=
  inferInstanceAs (Preadditive (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

instance : HasShift KAb ℤ :=
  inferInstanceAs (HasShift (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ)

/-- `M ↦ M[0]`: an abelian group as a complex concentrated in degree `0`, in `K(Ab)`. -/
def heart : ModuleCat.{0} ℤ ⥤ KAb :=
  HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0 ⋙ Q

/-- `H⁰ : K(Ab) ⥤ Ab`, degree-`0` cohomology. -/
def homology0 : KAb ⥤ ModuleCat.{0} ℤ :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0

/-- `H⁰(M[0]) ≅ M`, naturally in `M`. -/
def heartHomologyIso : heart ⋙ homology0 ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ _

/-- `M ↦ M[0]` reflects isomorphisms: `H⁰` recovers `M`. -/
instance : heart.ReflectsIsomorphisms := by
  have : (heart ⋙ homology0).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso heartHomologyIso.symm
  exact reflectsIsomorphisms_of_comp heart homology0

/-- An object `X` of a monoidal category as a bimodule over the unit monoid `𝟙_ V`, both actions
being the unitors. -/
@[simps]
def unitBimod {V : Type*} [Category* V] [MonoidalCategory V] (X : V) :
    Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V)) where
  X := X
  actLeft := (λ_ X).hom
  actRight := (ρ_ X).hom
  left_assoc := by dsimp; monoidal
  right_assoc := by dsimp; monoidal
  middle_assoc := by dsimp; monoidal

/-- `X ↦ unitBimod X`, every object a bimodule over the unit monoid. -/
@[simps]
def unitBimodFunctor (V : Type*) [Category* V] [MonoidalCategory V] :
    V ⥤ Bimod (Mon.mk (𝟙_ V)) (Mon.mk (𝟙_ V)) where
  obj := unitBimod
  map f :=
    { hom := f
      left_act_hom := (leftUnitor_naturality f).symm
      right_act_hom := (rightUnitor_naturality f).symm }

/-- An object isomorphic to the unit, as a bimodule over the unit monoid, is the regular
bimodule. -/
def unitBimodIso {V : Type*} [Category* V] [MonoidalCategory V] {X : V} (e : X ≅ 𝟙_ V) :
    unitBimod X ≅ Bimod.regular (Mon.mk (𝟙_ V)) :=
  Bimod.isoOfIso e (leftUnitor_naturality e.hom).symm
    (by
      change (ρ_ X).hom ≫ e.hom = e.hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom
      rw [unitors_equal]; exact (rightUnitor_naturality e.hom).symm)

/-- The identity functor as `unitBimodFunctor V ⋙ Bimod.forget`, lax monoidal. -/
instance unitBimodForgetLaxMonoidal (V : Type*) [Category* V] [MonoidalCategory V] :
    (unitBimodFunctor V ⋙ Bimod.forget (Mon.mk (𝟙_ V))).LaxMonoidal :=
  (inferInstance : (𝟭 V).LaxMonoidal)

/-- `Σ∞₊ X = ℤ[X][0]`: the free abelian group on the underlying set of `X`, placed in
degree `0`. -/
def suspPlus : TopCat.{0} ⥤ KAb :=
  forget TopCat.{0} ⋙ ModuleCat.free ℤ ⋙ heart

/-- The object `ℤ[X][0]` is `ℤ[0] ⊗ ℤ[X][0]`, naturally in `X` (left unitor). -/
def suspPlusIsoUnitTensor : suspPlus ≅ suspPlus ⋙ tensorLeft (𝟙_ KAb) :=
  NatIso.ofComponents (fun X => (λ_ (suspPlus.obj X)).symm)
    (fun f => leftUnitor_inv_naturality (suspPlus.map f))

end HT.Witnesses.AlgebraicTopology.Chromatic.KnLocal
