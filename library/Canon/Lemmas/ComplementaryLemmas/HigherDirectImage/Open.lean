import Canon.Lemmas.MicrolocalSheaf.Strata.InverseImages
import Canon.Lemmas.MicrolocalSheaf.Strata.Stalks
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Higher direct images along an open embedding

Along an open embedding `j` the higher direct images of a sheaf are supported on the complement:
their restrictions to the open subspace are zero, and the restriction of the direct image is the
sheaf itself.

## Main results

* `ComplementaryLemmas.isZero_obj_rightDerived`: an exact functor `L` kills the higher derived functors of
  `G` if the composite of `G` and `L` is exact.
* `ComplementaryLemmas.isLocallyConstant_pullback_rightDerived_of_isOpen`: on an open stratum the
  restrictions of all higher direct images of a locally constant sheaf are locally constant.
* `ComplementaryLemmas.isLocallyConstant_of_subsingleton`: on a point every sheaf is locally constant.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A]

/-- An exact functor `L` kills a higher derived functor of `G` at `F` if and only if the composite
of `G` and `L` is exact on an injective resolution of `F` in this degree. -/
theorem isZero_obj_rightDerived_iff (G : A ⥤ B) [G.Additive] (L : B ⥤ C) [L.Additive]
    [L.PreservesHomology] (n : ℕ) {F : A} (I : InjectiveResolution F) :
    IsZero (L.obj ((G.rightDerived n).obj F)) ↔ ((I.cocomplex.sc n).map (G ⋙ L)).Exact := by
  let S := I.cocomplex.sc n
  have e : L.obj ((G.rightDerived n).obj F) ≅ ((S.map G).map L).homology :=
    L.mapIso (I.isoRightDerivedObj G n) ≪≫ ((S.map G).mapHomologyIso L).symm
  exact e.isZero_iff.trans ((ShortComplex.exact_iff_isZero_homology ((S.map G).map L)).symm)

/-- If the composite of `G` with an exact functor `L` is exact, then `L` kills the higher derived
functors of `G`. -/
theorem isZero_obj_rightDerived (G : A ⥤ B) [G.Additive] (L : B ⥤ C) [L.Additive]
    [L.PreservesHomology] [(G ⋙ L).PreservesHomology] (n : ℕ) (F : A) :
    IsZero (L.obj ((G.rightDerived (n + 1)).obj F)) :=
  (isZero_obj_rightDerived_iff G L (n + 1) (injectiveResolution F)).2
    (((injectiveResolution F).cocomplex_exactAt_succ n).map (G ⋙ L))

variable {k : Type u} [Field k] {X Y : TopCat.{u}}

/-- A constant sheaf is locally constant. -/
theorem isLocallyConstant_of_isConstant {F : X.Sheaf (ModuleCat.{u} k)}
    (hF : F.IsConstant (Opens.grothendieckTopology X)) : F.IsLocallyConstant :=
  MicrolocalSheaf.isLocallyConstant_iff.2 fun _ ↦
    ⟨⊤, trivial, MicrolocalSheaf.isConstant_pullback (⊤ : Opens X).inclusion' hF⟩

/-- On a point every sheaf is locally constant. -/
theorem isLocallyConstant_of_subsingleton [Subsingleton X] (F : X.Sheaf (ModuleCat.{u} k)) :
    F.IsLocallyConstant :=
  isLocallyConstant_of_isConstant (MicrolocalSheaf.isConstant_of_subsingleton F)

/-- Pull-back along an open embedding kills the higher direct images. -/
theorem isZero_pullback_rightDerived {j : X ⟶ Y} (hj : IsOpenEmbedding j) (n : ℕ)
    (F : X.Sheaf (ModuleCat.{u} k)) :
    IsZero ((pullback (ModuleCat.{u} k) j).obj
      (((pushforward (ModuleCat.{u} k) j).rightDerived (n + 1)).obj F)) := by
  have := isIso_openCounit (R := k) hj
  let e : pushforward (ModuleCat.{u} k) j ⋙ pullback (ModuleCat.{u} k) j ≅ 𝟭 _ :=
    asIso (pullbackPushforwardAdjunction (ModuleCat.{u} k) j).counit
  have h₁ := preservesFiniteLimits_of_natIso e.symm
  have h₂ := preservesFiniteColimits_of_natIso e.symm
  exact isZero_obj_rightDerived _ _ n F

/-- On an open stratum the restrictions of all higher direct images of a locally constant sheaf are
locally constant. -/
theorem isLocallyConstant_pullback_rightDerived_of_isOpen {j : X ⟶ Y} (hj : IsOpenEmbedding j)
    (n : ℕ) {F : X.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant) :
    ((pullback (ModuleCat.{u} k) j).obj
      (((pushforward (ModuleCat.{u} k) j).rightDerived n).obj F)).IsLocallyConstant := by
  rcases n with _ | n
  · have := isIso_openCounit (R := k) hj
    have hlim : PreservesFiniteLimits (pushforward (ModuleCat.{u} k) j) := inferInstance
    exact (locallyConstant X k).prop_of_iso
      (((pullback (ModuleCat.{u} k) j).mapIso
        ((pushforward (ModuleCat.{u} k) j).rightDerivedZeroIsoSelf.app F)).trans
        ((asIso (pullbackPushforwardAdjunction (ModuleCat.{u} k) j).counit).app F)).symm hF
  · exact isLocallyConstant_of_isZero (isZero_pullback_rightDerived hj n F)

end ComplementaryLemmas
