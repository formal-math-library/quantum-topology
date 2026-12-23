import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.DerivedCategory
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Plane
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf

/-!
# Higher direct images from the plane without the origin

The stalks at the origin of the higher direct images of the constant sheaf on the plane without the
origin have finite dimension: up to the constant sheaf of the plane, they are the cohomology of the
constant sheaf with supports in the origin.

## Main results

* `ComplementaryLemmas.finite_stalk_rightDerived_origin`.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated TopologicalSpace TopCat.Sheaf
  TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson
  MicrolocalSheaf

noncomputable section

universe w u

namespace ComplementaryLemmas

section Finite

variable {k : Type u} [Field k] [HasDerivedCategory (ModuleCat.{u} k)]

/-- All cohomology groups of a complex of vector spaces have finite dimension. -/
def HasFiniteCohomology (E : DerivedCategory (ModuleCat.{u} k)) : Prop :=
  ∀ n : ℤ, Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj E)

theorem HasFiniteCohomology.of_iso {E E' : DerivedCategory (ModuleCat.{u} k)}
    (h : HasFiniteCohomology E) (e : E ≅ E') : HasFiniteCohomology E' := fun n ↦
  have := h n
  Module.Finite.equiv ((homologyFunctor _ n).mapIso e).toLinearEquiv

theorem HasFiniteCohomology.shift {E : DerivedCategory (ModuleCat.{u} k)}
    (h : HasFiniteCohomology E) (m : ℤ) : HasFiniteCohomology (E⟦m⟧) := fun n ↦
  have : Module.Finite k (((homologyFunctor (ModuleCat.{u} k) 0).shift (m + n)).obj E) := h (m + n)
  Module.Finite.equiv (((homologyFunctor (ModuleCat.{u} k) 0).shiftIso m n (m + n) rfl).app
    E).toLinearEquiv.symm

/-- If the outer terms of a distinguished triangle have finite cohomology, so does the middle
one. -/
theorem HasFiniteCohomology.of_distTriang {T : Triangle (DerivedCategory (ModuleCat.{u} k))}
    (hT : T ∈ distTriang _) (h₁ : HasFiniteCohomology T.obj₁) (h₃ : HasFiniteCohomology T.obj₃) :
    HasFiniteCohomology T.obj₂ := fun n ↦ by
  have h := (homologyFunctor (ModuleCat.{u} k) n).map_distinguished_exact T hT
  have : Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj T.obj₁) := h₁ n
  have : Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj T.obj₃) := h₃ n
  have : IsNoetherian k ((shortComplexOfDistTriangle T hT).map (homologyFunctor _ n)).X₁ :=
    inferInstanceAs (IsNoetherian k ((homologyFunctor (ModuleCat.{u} k) n).obj T.obj₁))
  have : IsNoetherian k ((shortComplexOfDistTriangle T hT).map (homologyFunctor _ n)).X₃ :=
    inferInstanceAs (IsNoetherian k ((homologyFunctor (ModuleCat.{u} k) n).obj T.obj₃))
  have : IsNoetherian k ((shortComplexOfDistTriangle T hT).map (homologyFunctor _ n)).X₂ :=
    isNoetherian_of_range_eq_ker _ _ h.moduleCat_range_eq_ker
  exact Module.IsNoetherian.finite k
    ((shortComplexOfDistTriangle T hT).map (homologyFunctor (ModuleCat.{u} k) n)).X₂

theorem hasFiniteCohomology_single (V : ModuleCat.{u} k) [Module.Finite k V] :
    HasFiniteCohomology ((singleFunctor _ 0).obj V) := fun n ↦ by
  obtain hn | rfl | hn := lt_trichotomy n 0
  · have := ModuleCat.subsingleton_of_isZero
      (((singleFunctor _ 0).obj V).isZero_of_isGE 0 n hn)
    infer_instance
  · have : Module.Finite k ((𝟭 (ModuleCat.{u} k)).obj V) := ‹_›
    exact Module.Finite.equiv
      ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app V).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero
      (((singleFunctor _ 0).obj V).isZero_of_isLE 0 n hn)
    infer_instance

end Finite

section Plane

variable {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w} (ModuleCat.{0} k)]

/-- The constant sheaf on the point has finite cohomology. -/
theorem hasFiniteCohomology_pointPlus :
    HasFiniteCohomology ((stalkPlus k (X := TopCat.of PUnit.{1}) PUnit.unit).obj (pointPlus k)) := by
  let M := moduleStalk k (X := TopCat.of PUnit.{1}) PUnit.unit
  let V := constantSheafObj k (TopCat.of PUnit.{1}) (ModuleCat.of k k)
  have : Module.Finite k (M.obj V) := Module.Finite.equiv
    (TopCat.constantSheafStalkIso (TopCat.of PUnit.{1}) (ModuleCat.of k k) _).symm.toLinearEquiv
  exact (hasFiniteCohomology_single (M.obj V)).of_iso
    (M.mapDerivedCategorySingleFunctor 0 |>.symm.app V)

/-- The constant sheaf of the origin, placed in degree one, has finite cohomology. -/
theorem hasFiniteCohomology_directImage_pointMap :
    HasFiniteCohomology ((stalkPlus k (X := TopCat.of ℂ) 0).obj ((directImagePlus k (pointMap (Y := TopCat.of ℂ) 0)).obj
      ((pointPlus k)⟦(-1 : ℤ)⟧))) := by
  have := isIso_counit_of_isClosedEmbedding (R := k) (isClosedEmbedding_pointMap (X := TopCat.of ℂ) 0)
  have h : HasFiniteCohomology ((stalkPlus k (X := TopCat.of PUnit.{1}) PUnit.unit).obj
      ((pointPlus k)⟦(-1 : ℤ)⟧)) := (hasFiniteCohomology_pointPlus.shift (-1)).of_iso
    (((stalkPlus k (X := TopCat.of PUnit.{1}) PUnit.unit).commShiftIso (-1 : ℤ)).symm.app _)
  exact (h.of_iso ((stalkPlus k (X := TopCat.of PUnit.{1}) PUnit.unit).mapIso
    ((asIso (directImageAdjunction k (pointMap (Y := TopCat.of ℂ) 0)).counit).symm.app _))).of_iso
      ((pointStalkIso (R := k) (Y := TopCat.of ℂ) 0).app _)

/-- The derived sections of the constant sheaf with support in the origin, shifted by one. -/
theorem nonempty_supportPlus_origin_iso :
    Nonempty (((supportPlus k origin.1).obj (constantPlus k (TopCat.of ℂ)))⟦(1 : ℤ)⟧ ≅
      (directImagePlus k (pointMap (Y := TopCat.of ℂ) 0)).obj ((pointPlus k)⟦(-1 : ℤ)⟧)) :=
  nonempty_supportPlus_point_iso (fun _ hy h ↦ hy h)
    (have := isIso_unit_toPoint (k := k) (X := TopCat.of ℂ); inferInstance)
    (isUnitCone_puncturedPlane (pointPlus k))

/-- The derived sections of the constant sheaf with support in the origin have finite cohomology. -/
theorem hasFiniteCohomology_supportPlus_origin : HasFiniteCohomology
    ((stalkPlus k (X := TopCat.of ℂ) 0).obj
      (((supportPlus k origin.1).obj (constantPlus k (TopCat.of ℂ)))⟦(1 : ℤ)⟧)) := by
  obtain ⟨e⟩ := nonempty_supportPlus_origin_iso (k := k)
  exact hasFiniteCohomology_directImage_pointMap.of_iso
    ((stalkPlus k (X := TopCat.of ℂ) 0).mapIso e.symm)

/-- The constant sheaf on the plane without the origin has a derived direct image with finite
cohomology at the origin. -/
theorem hasFiniteCohomology_directImage_origin : HasFiniteCohomology
    ((stalkPlus k (X := TopCat.of ℂ) 0).obj ((directImagePlus k origin.1.compl.inclusion').obj
      (constantPlus k PuncturedPlane))) := by
  obtain ⟨δ, hT⟩ := exists_triangle_supportPlusMap origin.1 (constantPlus k (TopCat.of ℂ))
  have h : HasFiniteCohomology ((stalkPlus k (X := TopCat.of ℂ) 0).obj ((directImagePlus k
      origin.1.compl.inclusion').obj ((inverseImagePlus k origin.1.compl.inclusion').obj
        (constantPlus k (TopCat.of ℂ))))) :=
    .of_distTriang ((stalkPlus k (X := TopCat.of ℂ) 0).map_distinguished _
      (rot_of_distTriang _ hT)) (hasFiniteCohomology_pointPlus.of_iso
        ((inverseImageStalkPlusIso (toPoint (TopCat.of ℂ)) 0).symm.app (pointPlus k)))
      hasFiniteCohomology_supportPlus_origin
  exact h.of_iso ((stalkPlus k (X := TopCat.of ℂ) 0).mapIso
    ((directImagePlus k origin.1.compl.inclusion').mapIso
      (pullConstantIso origin.1.compl.inclusion')))

/-- The constant sheaf on a space, as a complex. -/
def constantPlusIso (X : TopCat.{0}) : constantPlus k X ≅
    (DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheafObj k X (ModuleCat.of k k)) :=
  (singlePlusIso (pullback (ModuleCat.{0} k) (toPoint X))).app _ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso ((pullbackConstantIso k (toPoint X)).app _)

variable (k) in
/-- The stalks at the origin of the higher direct images of the constant sheaf on the plane without
the origin have finite dimension. -/
theorem finite_stalk_rightDerived_puncturedPlane (n : ℕ) :
    Module.Finite k ((moduleStalk k (X := TopCat.of ℂ) 0).obj
      (((pushforward (ModuleCat.{0} k) origin.1.compl.inclusion').rightDerived n).obj
        (constantSheafObj k PuncturedPlane (ModuleCat.of k k)))) := by
  let M := moduleStalk k (X := TopCat.of ℂ) 0
  let E := (directImagePlus k origin.1.compl.inclusion').obj ((Plus.singleFunctor _ 0).obj
    (constantSheafObj k PuncturedPlane (ModuleCat.of k k)))
  have h : HasFiniteCohomology ((stalkPlus k (X := TopCat.of ℂ) 0).obj E) :=
    hasFiniteCohomology_directImage_origin.of_iso ((stalkPlus k (X := TopCat.of ℂ) 0).mapIso
      ((directImagePlus k origin.1.compl.inclusion').mapIso (constantPlusIso PuncturedPlane)))
  have : Module.Finite k ((M.mapDerivedCategory ⋙ homologyFunctor (ModuleCat.{0} k) n).obj
    (Plus.ι.obj E)) := h n
  obtain ⟨e⟩ := nonempty_homology_rightDerivedFunctorPlus_iso_rightDerived
    (pushforward (ModuleCat.{0} k) origin.1.compl.inclusion')
    (constantSheafObj k PuncturedPlane (ModuleCat.of k k)) n
  exact Module.Finite.equiv ((M.mapDerivedHomologyIso n).app _ ≪≫ M.mapIso e).toLinearEquiv

end Plane

/-- **The stalks at the origin of the higher direct images** of the constant sheaf on the complement
of the origin in the complex plane have finite dimension. -/
theorem finite_stalk_rightDerived_origin (k : Type) [Field k] (n : ℕ) :
    Module.Finite k ((((pushforward (ModuleCat.{0} k) (TopCat.ofHom
      ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ({0}ᶜ : Set ℂ) ⟶
        TopCat.of ℂ)).rightDerived n).obj (constantSheafObj k (TopCat.of ({0}ᶜ : Set ℂ))
          (ModuleCat.of k k))).presheaf.stalk (0 : ℂ)) :=
  have (X : TopCat.{0}) := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) X)
  have := HasDerivedCategory.standard (ModuleCat.{0} k)
  finite_stalk_rightDerived_puncturedPlane k n

end ComplementaryLemmas
