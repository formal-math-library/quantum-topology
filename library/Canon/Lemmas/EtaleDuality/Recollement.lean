import Canon.Lemmas.ComplementaryLemmas.EtalePush.OpenImage
import Canon.Lemmas.EtaleDuality.ClosedSite
import Canon.Lemmas.EtaleDuality.EtaleShriek
import Canon.Lemmas.EtaleDuality.Integral.Exact
import Canon.Lemmas.EtaleDuality.Stalk
import Canon.Lemmas.GeometricCanonicalBasis.HomologyMaps
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complement
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Étale sheaves on a closed subscheme and on its open complement

Let `i : Z ⟶ X` be a closed immersion and `j : U ⟶ X` the open complement. The direct image of
étale sheaves along `i` is exact. The direct image of complexes along `i` has a right adjoint `i^!`,
and every complex `K` on `X` lies in exact triangles `j_! j^* K ⟶ K ⟶ i_* i^* K` and
`i_* i^! K ⟶ K ⟶ j_* j^* K`.

## Main definitions

* `EtaleDuality.EtaleComplex.upperShriek κ i`: the functor `i^!`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis Pretriangulated

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] {X Y Z U : Scheme.{u}}

section FullyFaithful

variable (f : Y ⟶ X) [(EtaleSheaf.push κ f).Full] [(EtaleSheaf.push κ f).Faithful]

/-- If the direct image of sheaves is fully faithful, then every complex is the inverse image of its
direct image. -/
instance isIso_counit_pullPushAdj : IsIso (EtaleComplex.pullPushAdj κ f).counit :=
  (EtaleComplex.pullPushAdj κ f).isIso_counit_of_iso
    ((EtaleComplex.push κ f).isoWhiskerLeft
        (Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
          (rightDerivedFunctorPlusCompιIso (EtaleSheaf.pull κ f)).symm) ≪≫
      rightDerivedFunctorPlusCompIso _ _ ≪≫ rightDerivedFunctorPlusCongr
        (asIso (EtaleSheaf.pullPushAdj κ f).counit) ≪≫ rightDerivedFunctorPlusId _)

instance full_push : (EtaleComplex.push κ f).Full :=
  (EtaleComplex.pullPushAdj κ f).fullyFaithfulROfIsIsoCounit.full

instance faithful_push : (EtaleComplex.push κ f).Faithful :=
  (EtaleComplex.pullPushAdj κ f).fullyFaithfulROfIsIsoCounit.faithful

end FullyFaithful

section Open

variable (j : U ⟶ X) [IsOpenImmersion j]

instance isIso_counit_restrictPushAdj : IsIso (EtaleSheaf.restrictPushAdj κ j).counit :=
  (EtaleSheaf.restrictPushAdj κ j).isIso_counit_of_iso
    (Functor.sheafPushforwardContinuousComp' (composeBaseChangeIso j).symm _ _ _ _ ≪≫
      Functor.sheafPushforwardContinuousId _ _)

/-- The direct image from an open subscheme is full. -/
instance full_push_of_isOpenImmersion : (EtaleSheaf.push κ j).Full :=
  (EtaleSheaf.restrictPushAdj κ j).fullyFaithfulROfIsIsoCounit.full

/-- The direct image from an open subscheme is faithful. -/
instance faithful_push_of_isOpenImmersion : (EtaleSheaf.push κ j).Faithful :=
  (EtaleSheaf.restrictPushAdj κ j).fullyFaithfulROfIsIsoCounit.faithful

end Open

section Sheaf

variable {i : Z ⟶ X} {j : U ⟶ X}

/-- The direct image from a subscheme vanishes on an open subscheme that does not meet it. -/
theorem isZero_pull_push [IsOpenImmersion j] (h : Disjoint (Set.range i) (Set.range j))
    (F : EtaleSheaf κ Z) : IsZero ((EtaleSheaf.pull κ j).obj ((EtaleSheaf.push κ i).obj F)) := by
  refine IsZero.of_iso ?_ ((EtaleSheaf.restrictIso κ j).symm.app _)
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _ (Functor.isZero _ fun W ↦ ?_)
  refine IsZero.of_iso (isZero_zero _) ((F.isTerminalOfBotCover (i.etaleBaseChange.obj
    (j.etaleCompose.obj W.unop)) ((mem_smallEtaleTopology_iff _).2 fun x ↦ ?_)).uniqueUpToIso
    (isZero_zero _).isTerminal)
  let a : (i.etaleBaseChange.obj (j.etaleCompose.obj W.unop)).left ⟶ W.unop.left :=
    pullback.fst _ _
  let b : (i.etaleBaseChange.obj (j.etaleCompose.obj W.unop)).left ⟶ Z := pullback.snd _ _
  have w : a ≫ W.unop.hom ≫ j = b ≫ i := pullback.condition
  exact (h.ne_of_mem ⟨b x, rfl⟩ ⟨W.unop.hom (a x), rfl⟩ congr($w.symm x)).elim

variable (i j) in
/-- Inverse images along two jointly surjective morphisms detect isomorphisms. -/
theorem jointlyReflectIsomorphisms_pull_pair (h : Codisjoint (Set.range i) (Set.range j)) :
    JointlyReflectIsomorphisms fun b : Bool ↦
      EtaleSheaf.pull κ (match b with | true => i | false => j : cond b Z U ⟶ X) :=
  EtaleSheaf.jointlyReflectIsomorphisms_pull κ _ fun x ↦ by
    obtain hx | hx := (codisjoint_iff.1 h).ge (Set.mem_univ x)
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

end Sheaf

/-- The direct image of complexes commutes with cohomology if the direct image of sheaves is
exact. -/
def EtaleComplex.pushHomologyIso (f : Y ⟶ X) [PreservesFiniteColimits (EtaleSheaf.push κ f)]
    (n : ℤ) : push κ f ⋙ DerivedCategory.Plus.homologyFunctor _ n ≅
      DerivedCategory.Plus.homologyFunctor _ n ⋙ EtaleSheaf.push κ f :=
  rightDerivedFunctorPlusHomologyIso (EtaleSheaf.push κ f) n

section

variable {i : Z ⟶ X} {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j]
  (h : IsCompl (Set.range i) (Set.range j))

include h

/-- Complexes on a closed subscheme and on the open complement form a recollement. -/
theorem isRecollement :
    IsRecollement (EtaleComplex.pullPushAdj κ i) (EtaleComplex.pullPushAdj κ j) where
  full := inferInstance
  faithful := inferInstance
  full' := inferInstance
  faithful' := inferInstance
  isZero_obj M := (plus_isZero_iff _).2 fun n ↦ (isZero_pull_push κ h.disjoint _).of_iso
    ((EtaleComplex.pullHomologyIso κ j n).app _ ≪≫
      (EtaleSheaf.pull κ j).mapIso ((EtaleComplex.pushHomologyIso κ i n).app M))
  isZero_of_isZero {K} hi hj := (plus_isZero_iff _).2 fun n ↦
    (jointlyReflectIsomorphisms_pull_pair κ i j h.codisjoint).isZero_iff.2 <| Bool.forall_bool.2
      ⟨((DerivedCategory.Plus.homologyFunctor _ n).map_isZero hj).of_iso
          ((EtaleComplex.pullHomologyIso κ j n).app K).symm,
        ((DerivedCategory.Plus.homologyFunctor _ n).map_isZero hi).of_iso
          ((EtaleComplex.pullHomologyIso κ i n).app K).symm⟩

end

variable (i : Z ⟶ X) [IsClosedImmersion i]

instance : (EtaleComplex.push κ i).IsLeftAdjoint := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  exact (isRecollement κ h).isLeftAdjoint

namespace EtaleComplex

/-- The right adjoint of the direct image from a closed subscheme. -/
def upperShriek : EtaleComplex κ X ⥤ EtaleComplex κ Z := (push κ i).rightAdjoint

/-- The direct image from a closed subscheme is left adjoint to `upperShriek`. -/
def upperShriekAdj : push κ i ⊣ upperShriek κ i := Adjunction.ofIsLeftAdjoint _

/-- The right adjoint of the direct image from a closed subscheme commutes with shifts. -/
instance : (upperShriek κ i).CommShift ℤ := (upperShriekAdj κ i).rightAdjointCommShift ℤ

instance : (upperShriekAdj κ i).CommShift ℤ := Adjunction.commShift_of_leftAdjoint _ ℤ

/-- The right adjoint of the direct image from a closed subscheme is triangulated. -/
instance : (upperShriek κ i).IsTriangulated := (upperShriekAdj κ i).isTriangulated_rightAdjoint

variable {i} {j : U ⟶ X} [IsOpenImmersion j] (h : IsCompl (Set.range i) (Set.range j))
  (K : EtaleComplex κ X)

include h

/-- The exact triangle of the extension by zero. -/
theorem exists_triangle_shriek : ∃ δ, Triangle.mk ((shriekPullAdj κ j).counit.app K)
    ((pullPushAdj κ i).unit.app K) δ ∈ distTriang (EtaleComplex κ X) :=
  (isRecollement κ h).exists_triangle_counit _ K

/-- The exact triangle of the right adjoint of the direct image from a closed subscheme. -/
theorem exists_triangle_upperShriek : ∃ δ, Triangle.mk ((upperShriekAdj κ i).counit.app K)
    ((pullPushAdj κ j).unit.app K) δ ∈ distTriang (EtaleComplex κ X) :=
  (isRecollement κ h).exists_triangle_unit _ K

end EtaleComplex

end EtaleDuality
