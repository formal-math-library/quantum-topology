import Canon.Lemmas.EtaleDuality.Scalars.Kernel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedDegreeTwo

/-!
# The part of a divisible object that an endomorphism kills

Let `β` be an endomorphism of the identity functor of an abelian category `B` that is surjective on
injective objects, `F : A ⥤ B` the inclusion of the objects that `β` kills, and `G` its right
adjoint. If `β` is surjective on an object `Q`, then the derived functor of `G` has cohomology in
degree zero only at `Q`: the kernel of `β`.

## Main result

* `EtaleDuality.nonempty_rightDerivedFunctorPlus_kernel_iso`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

namespace EtaleDuality

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {F : A ⥤ B} {G : B ⥤ A}
  {adj : F ⊣ G} {β : 𝟭 B ⟶ 𝟭 B} [HasDerivedCategory B] [EnoughInjectives B]

/-- The endomorphism of complexes that `β` defines is `β` on an object in degree zero. -/
theorem nonempty_arrow_iso (X : B) :
    Nonempty (Arrow.mk ((rightDerivedFunctorPlusMap β).app ((Plus.singleFunctor B 0).obj X)) ≅
      Arrow.mk ((Plus.singleFunctor B 0).map (β.app X))) := by
  let K := (HomotopyCategory.Plus.singleFunctor B 0).obj X
  have h : (NatTrans.mapHomologicalComplex β (.up ℤ)).app
      ((HomologicalComplex.single B (.up ℤ) 0).obj X) =
        (HomologicalComplex.single B (.up ℤ) 0).map (β.app X) := by
    apply HomologicalComplex.from_single_hom_ext
    let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 X
    refine Eq.trans ?_ (HomologicalComplex.single_map_f_self (.up ℤ) 0 (β.app X)).symm
    exact ((Iso.eq_comp_inv e).2 (β.naturality e.hom).symm).trans (Category.assoc _ _ _)
  have h' : (mapHomotopyCategoryPlusMap β).app K =
      (HomotopyCategory.Plus.singleFunctor B 0).map (β.app X) := by
    apply ObjectProperty.hom_ext
    exact congrArg (HomotopyCategory.quotient B (.up ℤ)).map h
  have : IsIso (𝟭 B).rightDerivedFunctorPlusUnit := inferInstance
  have := NatIso.isIso_app_of_isIso (𝟭 B).rightDerivedFunctorPlusUnit K
  let e := asIso ((𝟭 B).rightDerivedFunctorPlusUnit.app K)
  have he : e.hom ≫ (rightDerivedFunctorPlusMap β).app (Plus.Qh.obj K) =
      Plus.Qh.map ((mapHomotopyCategoryPlusMap β).app K) ≫ e.hom :=
    Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso B) _ K
  rw [h'] at he
  exact ⟨(Arrow.isoMk e e he).symm⟩

variable [F.Additive] [G.Additive] [F.Full] [F.Faithful] [HasDerivedCategory A] [EnoughInjectives A]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

attribute [local instance] commShiftRightDerivedFunctorPlus

/-- If `β` is surjective on `Q` with kernel `F N`, then the right derived functor of `G` has the
value `N` at `Q`. -/
theorem nonempty_rightDerivedFunctorPlus_kernel_iso (h : IsExactOnInjectives adj.counit β) {Q : B}
    {N : A} {i : F.obj N ⟶ Q} {w : i ≫ β.app Q = 0}
    (hS : (ShortComplex.mk i (β.app Q) w).ShortExact) :
    Nonempty (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor B 0).obj Q) ≅
      (Plus.singleFunctor A 0).obj N) := by
  let K := (Plus.singleFunctor B 0).obj Q
  obtain ⟨e⟩ := nonempty_arrow_iso (β := β) Q
  obtain ⟨e', -⟩ := exists_iso_of_arrow_iso _ _
    (rot_of_distTriang _ (derivedTriangle_distinguished h K))
    (rot_of_distTriang _ (WebsterWilliamson.plusTriangle_distinguished hS)) e
  let e₁ : (G ⋙ F).rightDerivedFunctorPlus.obj K ≅ (Plus.singleFunctor B 0).obj (F.obj N) :=
    (shiftFunctor _ (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e')
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  let L := G.rightDerivedFunctorPlus.obj K
  let e₂ (n : ℤ) : F.obj ((Plus.homologyFunctor A n).obj L) ≅
      (Plus.homologyFunctor B n).obj ((Plus.singleFunctor B 0).obj (F.obj N)) :=
    ((rightDerivedFunctorPlusHomologyIso F n).app L).symm ≪≫ (Plus.homologyFunctor B n).mapIso
      ((rightDerivedFunctorPlusCompIso G F).app K ≪≫ e₁)
  have hL {n : ℤ} (h : IsZero ((Plus.homologyFunctor B n).obj
      ((Plus.singleFunctor B 0).obj (F.obj N)))) : IsZero ((Plus.homologyFunctor A n).obj L) :=
    (IsZero.iff_id_eq_zero _).2 (F.map_injective ((h.of_iso (e₂ n)).eq_of_src _ _))
  have : L.IsGE 0 := (plus_isGE_iff _ 0).2 fun n hn ↦ hL (Plus.isZero_homology_of_isGE _ 0 n hn)
  have : L.IsLE 0 := (plus_isLE_iff _ 0).2 fun n hn ↦ hL (Plus.isZero_homology_of_isLE _ 0 n hn)
  obtain ⟨N', ⟨i'⟩⟩ := exists_iso_plusSingleFunctor_obj L 0
  let s : N' ≅ (Plus.homologyFunctor A 0).obj L :=
    ((singleFunctorCompHomologyFunctorIso A 0).app N').symm ≪≫
      (Plus.homologyFunctor A 0).mapIso i'.symm
  exact ⟨i' ≪≫ (Plus.singleFunctor A 0).mapIso (F.preimageIso (F.mapIso s ≪≫ e₂ 0 ≪≫
    (singleFunctorCompHomologyFunctorIso B 0).app (F.obj N)))⟩

end EtaleDuality
