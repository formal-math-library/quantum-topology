import Canon.Lemmas.ComplementaryLemmas.StratifiedSpace.LocallyClosed

/-!
# Complexes of sheaves that live on a locally closed subspace

A complex of sheaves whose cohomology sheaves have their stalks in a locally closed subspace `S` is
the extension by zero `i_!` of its restriction to `S`.
-/

universe w w' u

open CategoryTheory Limits Topology TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.StratifiedSpace

section Homology

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A] [Category* B]
  [Abelian B] [HasDerivedCategory.{w'} B] {F G : A ⥤ B} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- A transformation of exact functors that is invertible on the homology of a complex is
invertible on the complex, in the derived category. -/
theorem isIso_mapDerived_app (α : F ⟶ G) (K : DerivedCategory A)
    (h : ∀ n, IsIso (α.app ((DerivedCategory.homologyFunctor A n).obj K))) :
    IsIso ((NatTrans.mapDerived α).app K) := by
  let K' := DerivedCategory.Q.objPreimage K
  refine (NatTrans.isIso_app_iff_of_iso (NatTrans.mapDerived α)
    (DerivedCategory.Q.objObjPreimageIso K)).1 ?_
  have hα : QuasiIso ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K') :=
    ⟨fun n ↦ by
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have h₁ : IsIso (α.app (K'.homology n)) :=
        (NatTrans.isIso_app_iff_of_iso α
          ((DerivedCategory.homologyFunctorFactors A n).symm.app K' ≪≫
            (DerivedCategory.homologyFunctor A n).mapIso
              (DerivedCategory.Q.objObjPreimageIso K))).2 (h n)
      have h₂ := (NatTrans.app_homology α (K'.sc n)).symm
      have h₃ : IsIso (((K'.sc n).mapHomologyIso F).inv ≫
        ShortComplex.homologyMap ((K'.sc n).mapNatTrans α) ≫ ((K'.sc n).mapHomologyIso G).hom) := by
        rw [h₂]
        exact h₁
      have h₄ := IsIso.of_isIso_comp_left ((K'.sc n).mapHomologyIso F).inv
        (ShortComplex.homologyMap ((K'.sc n).mapNatTrans α) ≫ ((K'.sc n).mapHomologyIso G).hom)
      have h₅ : IsIso ((K'.sc n).mapHomologyIso G).hom := ((K'.sc n).mapHomologyIso G).isIso_hom
      exact IsIso.of_isIso_comp_right (ShortComplex.homologyMap ((K'.sc n).mapNatTrans α))
        ((K'.sc n).mapHomologyIso G).hom⟩
  have : IsIso (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K')) := inferInstance
  rw [NatTrans.mapDerived_app]
  infer_instance

end Homology

variable {R : Type u} [Ring R] {S U X : TopCat.{u}} {k : S ⟶ U} {j : U ⟶ X}
  (hk : IsClosedEmbedding k) (hj : IsOpenEmbedding j)

/-- Presheaves of modules on a space have associated sheaves. -/
local instance (T : Type u) [TopologicalSpace T] :
    HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} R) :=
  inferInstance

/-- The map `j_! j^* G ⟶ G` is invertible on the stalks in the open subspace. -/
theorem isIso_stalk_extendCounit (G : TopCat.Sheaf (ModuleCat.{u} R) X) (y : U) :
    IsIso ((moduleStalk R (j y)).map ((extendByZeroAdjunction hj).counit.app G)) := by
  let adj := extendByZeroAdjunction (R := R) hj
  have := isIso_extendByZeroUnit (R := R) hj
  have h : IsIso ((pullback (ModuleCat.{u} R) j).map (adj.counit.app G)) :=
    have : IsIso (adj.unit.app ((pullback (ModuleCat.{u} R) j).obj G) ≫
        (pullback (ModuleCat.{u} R) j).map (adj.counit.app G)) := by
      rw [adj.right_triangle_components]; exact IsIso.id _
    IsIso.of_isIso_comp_left (adj.unit.app _) _
  exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) j y) (adj.counit.app G)).1
    (inferInstanceAs (IsIso ((moduleStalk R y).map _)))

include hk in
/-- The map `G ⟶ k_* k^* G` is invertible on the stalks in the closed subspace. -/
theorem isIso_stalk_pushforwardUnit (G : TopCat.Sheaf (ModuleCat.{u} R) U) (x : S) :
    IsIso ((moduleStalk R (k x)).map
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) k).unit.app G)) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) k
  have := isIso_inducingCounit (R := R) hk.isInducing
  have h : IsIso ((pullback (ModuleCat.{u} R) k).map (adj.unit.app G)) :=
    have : IsIso ((pullback (ModuleCat.{u} R) k).map (adj.unit.app G) ≫
        adj.counit.app ((pullback (ModuleCat.{u} R) k).obj G)) := by
      erw [adj.left_triangle_components G]; exact IsIso.id _
    IsIso.of_isIso_comp_right _ (adj.counit.app ((pullback (ModuleCat.{u} R) k).obj G))
  exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) k x) (adj.unit.app G)).1
    (inferInstanceAs (IsIso ((moduleStalk R x).map _)))

variable (R) in
/-- The natural map `j_! j^* G ⟶ i_! i^* G`. -/
def toShriek : pullback (ModuleCat.{u} R) j ⋙ extendByZero hj ⟶
    pullback (ModuleCat.{u} R) (k ≫ j) ⋙ shriek hj hk :=
  Functor.whiskerRight (Functor.whiskerLeft (pullback (ModuleCat.{u} R) j)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) k).unit ≫
      Functor.whiskerRight (pullbackCompIso R k j).hom (pushforward (ModuleCat.{u} R) k))
    (extendByZero hj)

/-- The map `j_! j^* G ⟶ i_! i^* G` is invertible on the stalks in the subspace. -/
theorem isIso_stalk_toShriek (G : TopCat.Sheaf (ModuleCat.{u} R) X) (x : S) :
    IsIso ((moduleStalk R (j (k x))).map ((toShriek R hk hj).app G)) := by
  have := isIso_stalk_pushforwardUnit hk ((pullback (ModuleCat.{u} R) j).obj G) x
  refine (NatIso.isIso_map_iff (extendByZeroStalkIso (R := R) hj (k x)) _).2 ?_
  change IsIso ((moduleStalk R (k x)).map
    ((pullbackPushforwardAdjunction (ModuleCat.{u} R) k).unit.app _ ≫
      (pushforward (ModuleCat.{u} R) k).map ((pullbackCompIso R k j).hom.app G)))
  rw [Functor.map_comp]
  infer_instance

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) S)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- A complex whose cohomology sheaves have their stalks in a locally closed subspace is the
extension by zero of its restriction. -/
theorem nonempty_shriek_iso (K : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) X))
    (h : ∀ n, IsSupportedIn (Set.range (j ∘ k))
      ((DerivedCategory.homologyFunctor _ n).obj K)) :
    Nonempty ((shriek hj hk).mapDerivedCategory.obj
      ((pullback (ModuleCat.{u} R) (k ≫ j)).mapDerivedCategory.obj K) ≅ K) := by
  have := comp_preservesFiniteLimits (pullback (ModuleCat.{u} R) j) (extendByZero hj)
  have := comp_preservesFiniteColimits (pullback (ModuleCat.{u} R) j) (extendByZero hj)
  have := comp_preservesFiniteLimits (pullback (ModuleCat.{u} R) (k ≫ j)) (shriek hj hk)
  have := comp_preservesFiniteColimits (pullback (ModuleCat.{u} R) (k ≫ j)) (shriek hj hk)
  have h₁ : IsIso ((NatTrans.mapDerived (extendByZeroAdjunction (R := R) hj).counit).app K) :=
    isIso_mapDerived_app _ K fun n ↦ isIso_of_moduleStalk _ fun x ↦ by
      by_cases hx : x ∈ Set.range j
      · obtain ⟨y, rfl⟩ := hx
        exact isIso_stalk_extendCounit hj _ y
      · exact ⟨0, (isZero_extendByZero_stalk hj hx _).eq_of_src _ _,
          (h n x fun ⟨z, hz⟩ ↦ hx ⟨k z, hz⟩).eq_of_src _ _⟩
  have h₂ : IsIso ((NatTrans.mapDerived (toShriek R hk hj)).app K) :=
    isIso_mapDerived_app _ K fun n ↦ isIso_of_moduleStalk _ fun x ↦ by
      by_cases hx : x ∈ Set.range (j ∘ k)
      · obtain ⟨y, rfl⟩ := hx
        exact isIso_stalk_toShriek hk hj _ y
      · refine ⟨0, IsZero.eq_of_src ?_ _ _, (isZero_shriek_stalk hk hj hx _).eq_of_src _ _⟩
        by_cases hy : x ∈ Set.range j
        · obtain ⟨y, rfl⟩ := hy
          exact ((h n (j y) hx).of_iso ((pullbackStalkIso j y).app _)).of_iso
            ((extendByZeroStalkIso hj y).app _)
        · exact isZero_extendByZero_stalk hj hy _
  let e := Functor.mapDerivedComp (pullback (ModuleCat.{u} R) (k ≫ j)) (shriek hj hk)
  exact ⟨(e.app K).symm ≪≫
    (asIso ((NatTrans.mapDerived (toShriek R hk hj)).app K)).symm ≪≫
      asIso ((NatTrans.mapDerived (extendByZeroAdjunction (R := R) hj).counit).app K) ≪≫
        Functor.mapDerivedId.app K⟩

end ComplementaryLemmas.StratifiedSpace
