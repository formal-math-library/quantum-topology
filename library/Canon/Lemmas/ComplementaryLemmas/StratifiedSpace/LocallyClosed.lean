import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Sheaves on a locally closed subspace

Extension by zero `i_!` from a locally closed subspace.
-/

universe w w' u

open CategoryTheory Limits Topology TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.StratifiedSpace

variable {R : Type u} [Ring R] {S U X Y : TopCat.{u}}

/-- Presheaves of modules on a space have associated sheaves. -/
local instance (T : Type u) [TopologicalSpace T] :
    HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} R) :=
  inferInstance

/-- A functor between categories of sheaves preserves colimits if its stalks do. -/
theorem preservesColimits_of_stalk
    (G : TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) Y)
    (h : ∀ y, PreservesColimits (G ⋙ moduleStalk R y)) : PreservesColimits G where
  preservesColimitsOfShape {J _} :=
    { preservesColimit {F} := by
        classical
        have (y : Y) : PreservesColimits (moduleStalk R y) :=
          (stalkSkyscraperSheafAdjunction y).leftAdjoint_preservesColimits
        have : IsIso (colimit.post F G) := isIso_of_moduleStalk _ fun y ↦ by
          have e := colimit.post_post F G (moduleStalk R y)
          have := h y
          have : IsIso (colimit.post (F ⋙ G) (moduleStalk R y) ≫
              (moduleStalk R y).map (colimit.post F G)) := by
            rw [e]
            infer_instance
          exact IsIso.of_isIso_comp_left (colimit.post (F ⋙ G) (moduleStalk R y)) _
        exact preservesColimit_of_isIso_post G F }

/-- Push-forward along a closed embedding preserves colimits. -/
theorem pushforward_preservesColimits {i : X ⟶ Y} (hi : IsClosedEmbedding i) :
    PreservesColimits (pushforward (ModuleCat.{u} R) i) :=
  preservesColimits_of_stalk _ fun y ↦ by
    classical
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      have : PreservesColimits (moduleStalk R x) :=
        (stalkSkyscraperSheafAdjunction x).leftAdjoint_preservesColimits
      exact preservesColimits_of_natIso (pushforwardStalkIso hi.toIsEmbedding x).symm
    · exact Functor.preservesColimitsOfSize_of_isZero _
        ((Functor.isZero_iff _).2 (isZero_pushforward_stalk hi hy))

/-- Push-forward along a closed embedding has a right adjoint. -/
theorem pushforward_isLeftAdjoint {i : X ⟶ Y} (hi : IsClosedEmbedding i) :
    (pushforward (ModuleCat.{u} R) i).IsLeftAdjoint :=
  have := pushforward_preservesColimits (R := R) hi
  isLeftAdjoint_of_preservesColimits_of_isSeparating
    (isSeparator_separator (TopCat.Sheaf (ModuleCat.{u} R) X)) (pushforward (ModuleCat.{u} R) i)

/-- Every complex of sheaves has a K-injective resolution. -/
theorem exists_kInjective_resolution (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) :
    ∃ (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (i : K ⟶ I),
      I.IsKInjective ∧ QuasiIso i := by
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (TopCat.Sheaf (ModuleCat.{u} R) X)
  obtain ⟨-, hq, hI, -⟩ := h K
  exact ⟨I.obj K, η.app K, hI, hq⟩

variable {k : S ⟶ U} {j : U ⟶ X} (hk : IsClosedEmbedding k) (hj : IsOpenEmbedding j)

/-- Extension by zero `i_!` of sheaves along a locally closed embedding `i = k ≫ j`, a closed
embedding followed by an open one. -/
def shriek (_ : IsClosedEmbedding k) :
    TopCat.Sheaf (ModuleCat.{u} R) S ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  pushforward (ModuleCat.{u} R) k ⋙ extendByZero hj

instance pushforward_preservesFiniteLimits (f : X ⟶ Y) :
    PreservesFiniteLimits (pushforward (ModuleCat.{u} R) f) :=
  have := (pullbackPushforwardAdjunction (ModuleCat.{u} R) f).rightAdjoint_preservesLimits.{0, 0}
  inferInstance

instance : (shriek (R := R) hj hk).Additive :=
  inferInstanceAs (pushforward (ModuleCat.{u} R) k ⋙ extendByZero hj).Additive

instance : PreservesFiniteLimits (shriek (R := R) hj hk) :=
  comp_preservesFiniteLimits (pushforward (ModuleCat.{u} R) k) (extendByZero hj)

instance : PreservesFiniteColimits (shriek (R := R) hj hk) :=
  have := pushforward_preservesFiniteColimits (R := R) hk
  comp_preservesFiniteColimits (pushforward (ModuleCat.{u} R) k) (extendByZero hj)

instance : (shriek (R := R) hj hk).IsLeftAdjoint :=
  have := pushforward_isLeftAdjoint (R := R) hk
  inferInstanceAs (pushforward (ModuleCat.{u} R) k ⋙ extendByZero hj).IsLeftAdjoint

/-- The stalks of an extension by zero off the subspace vanish. -/
theorem isZero_shriek_stalk {x : X} (hx : x ∉ Set.range (j ∘ k))
    (G : TopCat.Sheaf (ModuleCat.{u} R) S) :
    IsZero ((moduleStalk R x).obj ((shriek hj hk).obj G)) := by
  by_cases hy : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hy
    exact (isZero_pushforward_stalk hk (fun ⟨z, hz⟩ ↦ hx ⟨z, congrArg j hz⟩) G).of_iso
      ((extendByZeroStalkIso hj y).app _)
  · exact isZero_extendByZero_stalk hj hy _

/-- Restricting an extension by zero to the subspace gives the sheaf back. -/
def shriekPullbackIso :
    shriek (R := R) hj hk ⋙ pullback (ModuleCat.{u} R) (k ≫ j) ≅ 𝟭 _ :=
  have := isIso_extendByZeroUnit (R := R) hj
  have := isIso_inducingCounit (R := R) hk.isInducing
  Functor.isoWhiskerLeft _ (pullbackCompIso R k j).symm ≪≫
    Functor.isoWhiskerLeft (pushforward (ModuleCat.{u} R) k)
      (Functor.isoWhiskerRight (asIso (extendByZeroAdjunction (R := R) hj).unit).symm
        (pullback (ModuleCat.{u} R) k)) ≪≫
      asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) k).counit

section Derived

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A] [Category* B]
  [Abelian B] [HasDerivedCategory.{w'} B]

/-- If the composite of two exact functors is the identity, so is that of the induced functors. -/
def mapDerivedCompIdIso (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 A) :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ 𝟭 _ :=
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  (Functor.mapDerivedComp F G).symm ≪≫ NatIso.mapDerived e ≪≫ Functor.mapDerivedId

end Derived

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) S)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- Extension by zero along a locally closed embedding is fully faithful on derived categories. -/
def shriekFullyFaithful : (shriek (R := R) hj hk).mapDerivedCategory.FullyFaithful :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) U)
  have := pushforward_preservesFiniteColimits (R := R) hk
  have := isIso_extendByZeroUnit (R := R) hj
  have := isIso_inducingCounit (R := R) hk.isInducing
  let adj₁ := (pullbackPushforwardAdjunction (ModuleCat.{u} R) k).mapDerived
  let adj₂ := (extendByZeroAdjunction (R := R) hj).mapDerived
  have : IsIso adj₁.counit := adj₁.isIso_counit_of_iso (mapDerivedCompIdIso _ _
    (asIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) k).counit))
  have : IsIso adj₂.unit := adj₂.isIso_unit_of_iso (mapDerivedCompIdIso _ _
    (asIso (extendByZeroAdjunction (R := R) hj).unit).symm)
  have := comp_preservesFiniteLimits (pushforward (ModuleCat.{u} R) k) (extendByZero hj)
  have := comp_preservesFiniteColimits (pushforward (ModuleCat.{u} R) k) (extendByZero hj)
  (adj₁.fullyFaithfulROfIsIsoCounit.comp adj₂.fullyFaithfulLOfIsIsoUnit).ofIso
    (Functor.mapDerivedComp (pushforward (ModuleCat.{u} R) k) (extendByZero hj)).symm

/-- Extension by zero along a locally closed embedding has a right adjoint on derived categories. -/
theorem shriek_mapDerivedCategory_isLeftAdjoint :
    (shriek (R := R) hj hk).mapDerivedCategory.IsLeftAdjoint := by
  let adj := Adjunction.ofIsLeftAdjoint (shriek (R := R) hj hk)
  have : (shriek (R := R) hj hk).rightAdjoint.Additive := adj.right_adjoint_additive
  obtain ⟨_, adj', -⟩ := adj.exists_derived_adjunction exists_kInjective_resolution
  exact adj'.isLeftAdjoint

/-- The derived inverse image to a subspace has a fully faithful right adjoint. -/
theorem exists_pullback_adjunction {i : S ⟶ X} (hi : IsInducing i) :
    ∃ (P : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) S) ⥤
        DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) X))
      (adj : (pullback (ModuleCat.{u} R) i).mapDerivedCategory ⊣ P), IsIso adj.counit :=
  have := isIso_inducingCounit (R := R) hi
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).exists_derived_adjunction_isIso_counit
    exists_kInjective_resolution

end ComplementaryLemmas.StratifiedSpace
