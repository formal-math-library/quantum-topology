import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.UnitBall
import Canon.Lemmas.MicrolocalSheaf.Strata.InverseImages
import Canon.Lemmas.MicrolocalSheaf.Strata.NoCovectors
import Canon.Lemmas.MicrolocalSheaf.Strata.ZeroSection

/-!
# The dualizing complex of a vector space

On a space `X` homeomorphic to a real vector space of dimension `n` every exceptional inverse image
functor `a^!` from the point takes a module `A` to the constant sheaf `A` in degree `-n`. Over a
ball this is duality for a projection. By translations the cohomology sheaves of `a^! A` are locally
constant on `X`, hence constant.

## Main results

* `ComplementaryLemmas.nonempty_stalk_functor_iso`: the stalks of the exceptional inverse image along a
  projection.
* `ComplementaryLemmas.isConstant_of_isLocallyConstant`: locally constant sheaves on a vector space are
  constant.
* `ComplementaryLemmas.nonempty_functor_iso_single_of_homeomorph`: the dualizing complex of a vector space.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open DerivedCategory MicrolocalSheaf
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section Constant

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A locally constant sheaf on a vector space is constant. -/
theorem isConstant_of_isLocallyConstant {F : (TopCat.of V).Sheaf (ModuleCat.{u} k)}
    (h : F.IsLocallyConstant) : F.IsConstant (Opens.grothendieckTopology (TopCat.of V)) := by
  have hF : IsLocallyConstantOn (X := TopCat.of V) Set.univ F := isLocallyConstant_pullback _ h
  let F₀ : SheafDerived k (TopCat.of V) := (singleFunctor _ 0).obj F
  have hF₀ : microClass 𝓘(ℝ, V) ∅ F₀ := by
    refine ⟨⟨0, 0, fun x i hi ↦ (moduleStalk k x).map_isZero ?_⟩, fun q hq ↦
      Or.inr (eq_zero_of_mem_microSupport isOpen_univ hF hq (Set.mem_univ _))⟩
    exact hi.elim (fun h ↦ isZero_of_isGE ((singleFunctor _ 0).obj F) 0 i h)
      fun h ↦ isZero_of_isLE ((singleFunctor _ 0).obj F) 0 i h
  exact isConstant_of_iso (MicrolocalSheaf.isConstant_homology _ V rfl F₀ hF₀ 0)
    ((singleFunctorCompHomologyFunctorIso _ 0).app F)

end Constant

section Local

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : TopCat.{u}} [T2Space Y]

/-- The translation of the fibres of a projection by a vector. -/
def fibreTranslation (Y : TopCat.{u}) (v : E) : TopCat.of (E × Y) ≅ TopCat.of (E × Y) :=
  TopCat.isoOfHomeo ((Homeomorph.addRight v).prodCongr (Homeomorph.refl Y))

/-- Around every point there is an open subspace on which the exceptional inverse image along a
projection is the inverse image shifted by the dimension of the fibre. -/
theorem exists_isOpenEmbedding_iso (a : ExceptionalInverseImage k (fibreProj E Y)) (N : DPlus k Y)
    (z : E × Y) : ∃ (V : TopCat.{u}) (g : V ⟶ TopCat.of (E × Y)), IsOpenEmbedding g ∧
      z ∈ Set.range g ∧ Nonempty ((derivedPullback k g).obj (a.functor.obj (Plus.ι.obj N)) ≅
        (derivedPullback k (g ≫ fibreProj E Y)).obj (Plus.ι.obj N)⟦(Module.finrank ℝ E : ℤ)⟧) := by
  let φ := fibreTranslation Y z.1
  have h₁ : IsClosedEmbedding φ.hom := (TopCat.homeoOfIso φ).isClosedEmbedding
  have h₂ : IsOpenEmbedding φ.hom := (TopCat.homeoOfIso φ).isOpenEmbedding
  let U : Opens (TopCat.of (E × Y)) := ⟨{v | ‖v.1‖ < 1}, isOpen_lt (by fun_prop) (by fun_prop)⟩
  let a' : ExceptionalInverseImage k (fibreProj E Y) := exceptionalInverseImageRestrict h₁ a h₂
  obtain ⟨e⟩ := nonempty_restrict_ball_iso a' N (j := U.inclusion') U.isOpenEmbedding fun v ↦ v.2
  refine ⟨_, U.inclusion' ≫ φ.hom, h₂.comp U.isOpenEmbedding, ?_, ?_⟩
  · refine ⟨⟨((0 : E), z.2), by simp [U]⟩, ?_⟩
    change ((0 + z.1, z.2) : E × Y) = z
    rw [zero_add]
  · exact ⟨(derivedPullbackCompIso U.inclusion' φ.hom).symm.app _ ≪≫ e ≪≫
      (Plus.ι.commShiftIso (Module.finrank ℝ E : ℤ)).app _⟩

/-- Around every point there is an open subspace on which the cohomology sheaves of the exceptional
inverse image along a projection are the inverse images of those of the object. -/
theorem exists_isOpenEmbedding_homology_iso (a : ExceptionalInverseImage k (fibreProj E Y))
    (N : DPlus k Y) (z : E × Y) : ∃ (V : TopCat.{u}) (g : V ⟶ TopCat.of (E × Y)),
      IsOpenEmbedding g ∧ z ∈ Set.range g ∧ ∀ i : ℤ, Nonempty
        ((pullback (ModuleCat.{u} k) g).obj
          ((homologyFunctor _ i).obj (a.functor.obj (Plus.ι.obj N))) ≅
        (pullback (ModuleCat.{u} k) (g ≫ fibreProj E Y)).obj
          ((homologyFunctor _ (Module.finrank ℝ E + i)).obj (Plus.ι.obj N))) := by
  obtain ⟨V, g, hg, hz, ⟨e⟩⟩ := exists_isOpenEmbedding_iso a N z
  exact ⟨V, g, hg, hz, fun i ↦ ⟨(derivedPullbackHomologyIso g i _).symm ≪≫
    (homologyFunctor _ i).mapIso e ≪≫
    ((homologyFunctor _ 0).shiftIso (Module.finrank ℝ E : ℤ) i _ rfl).app _ ≪≫
    derivedPullbackHomologyIso (g ≫ fibreProj E Y) _ _⟩⟩

/-- The stalks of the exceptional inverse image along a projection whose fibre has dimension `n` are
those of the object, shifted by `n`. -/
theorem nonempty_stalk_functor_iso (a : ExceptionalInverseImage k (fibreProj E Y)) (N : DPlus k Y)
    (z : TopCat.of (E × Y)) (i : ℤ) : Nonempty
      ((moduleStalk k z).obj ((homologyFunctor _ i).obj (a.functor.obj (Plus.ι.obj N))) ≅
        (moduleStalk k (fibreProj E Y z)).obj
          ((homologyFunctor _ (Module.finrank ℝ E + i)).obj (Plus.ι.obj N))) := by
  obtain ⟨V, g, hg, ⟨v, rfl⟩, h⟩ := exists_isOpenEmbedding_homology_iso a N z
  obtain ⟨e⟩ := h i
  exact ⟨(pullbackStalkIso g v).symm.app _ ≪≫ (moduleStalk k v).mapIso e ≪≫
    (pullbackStalkIso (g ≫ fibreProj E Y) v).app _⟩

end Local

section Point

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a vector space the cohomology sheaves of the exceptional inverse image from the point are
constant. -/
theorem isConstant_homology_functor
    (a : ExceptionalInverseImage k (fibreProj E (TopCat.of PUnit.{u + 1})))
    (N : DPlus k (TopCat.of PUnit.{u + 1})) (i : ℤ) :
    ((homologyFunctor _ i).obj (a.functor.obj (Plus.ι.obj N))).IsConstant
      (Opens.grothendieckTopology (TopCat.of (E × PUnit.{u + 1}))) := by
  refine isConstant_of_isLocallyConstant (V := E × PUnit.{u + 1})
    (isLocallyConstant_of_forall_exists fun z ↦ ?_)
  obtain ⟨V, g, hg, hz, h⟩ := exists_isOpenEmbedding_homology_iso a N z
  obtain ⟨e⟩ := h i
  have : Subsingleton (TopCat.of PUnit.{u + 1}) := inferInstanceAs (Subsingleton PUnit.{u + 1})
  refine ⟨V, g, hg, hz, (locallyConstant _ k).prop_of_iso e.symm (isLocallyConstant_pullback _ ?_)⟩
  exact isLocallyConstant_iff.2 fun x ↦ ⟨⊤, trivial, isConstant_pullback
    (⊤ : Opens (TopCat.of PUnit.{u + 1})).inclusion' (isConstant_of_subsingleton _)⟩

/-- **The dualizing complex of a vector space.** On a vector space of dimension `n` the exceptional
inverse image of a module from the point is the constant sheaf in degree `-n`. -/
theorem nonempty_functor_iso_single
    (a : ExceptionalInverseImage k (fibreProj E (TopCat.of PUnit.{u + 1}))) (A : ModuleCat.{u} k) :
    Nonempty (a.functor.obj ((singleFunctor _ 0).obj (constantSheafObj k _ A)) ≅
      (singleFunctor _ (-(Module.finrank ℝ E : ℤ))).obj (constantSheafObj k _ A)) := by
  let n : ℤ := Module.finrank ℝ E
  let P := TopCat.of PUnit.{u + 1}
  let N : DPlus k P := (Plus.singleFunctor _ 0).obj (constantSheafObj k P A)
  let K : SheafDerived k (TopCat.of (E × P)) := a.functor.obj (Plus.ι.obj N)
  have h₀ (i : ℤ) (hi : i ≠ -n) : IsZero ((homologyFunctor _ i).obj K) := by
    refine isZero_of_isSupportedIn_empty fun z _ ↦ ?_
    obtain ⟨e⟩ := nonempty_stalk_functor_iso a N z i
    refine IsZero.of_iso ((moduleStalk k _).map_isZero ?_) e
    rcases lt_or_gt_of_ne (show n + i ≠ 0 by omega) with h | h
    · exact isZero_of_isGE ((singleFunctor _ 0).obj (constantSheafObj k P A)) 0 _ h
    · exact isZero_of_isLE ((singleFunctor _ 0).obj (constantSheafObj k P A)) 0 _ h
  have : K.IsGE (-n) := (isGE_iff _ _).2 fun i hi ↦ h₀ i hi.ne
  have : K.IsLE (-n) := (isLE_iff _ _).2 fun i hi ↦ h₀ i hi.ne'
  obtain ⟨L, ⟨e⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE (-n)
  let e₁ : (homologyFunctor _ (-n)).obj K ≅ L := (homologyFunctor _ (-n)).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ (-n)).app L
  obtain ⟨B, ⟨e₂⟩⟩ := (isConstant_of_iso (isConstant_homology_functor a N (-n)) e₁).mem_essImage
  obtain ⟨e₃⟩ := nonempty_stalk_functor_iso a N ((0 : E), PUnit.unit) (-n)
  have h : n + -n = 0 := by omega
  let e₄ : B ≅ A :=
    (TopCat.constantSheafStalkIso (TopCat.of (E × P)) B ((0 : E), PUnit.unit)).symm ≪≫
    (moduleStalk k _).mapIso (e₂ ≪≫ e₁.symm) ≪≫ e₃ ≪≫
    (moduleStalk k _).mapIso ((eqToIso (congrArg (homologyFunctor _) h)).app _ ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫ TopCat.constantSheafStalkIso P A _
  exact ⟨e ≪≫ (singleFunctor _ (-n)).mapIso (e₂.symm ≪≫ (constantSheaf _ _).mapIso e₄)⟩

end Point

section Homeomorph

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a space homeomorphic to a vector space of dimension `n` the exceptional inverse image of a
module from the point is the constant sheaf in degree `-n`. -/
theorem nonempty_functor_iso_single_of_homeomorph {X : TopCat.{u}} (φ : V ≃ₜ X)
    (a : ExceptionalInverseImage k (TopCat.isTerminalPUnit.from X)) (A : ModuleCat.{u} k) :
    Nonempty (a.functor.obj ((singleFunctor _ 0).obj (constantSheafObj k _ A)) ≅
      (singleFunctor _ (-(Module.finrank ℝ V : ℤ))).obj (constantSheafObj k X A)) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let E := EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ V)))
  let L : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let h : TopCat.of (E × PUnit.{u + 1}) ≅ X :=
    TopCat.isoOfHomeo ((Homeomorph.prodPUnit E).trans (L.toHomeomorph.trans φ))
  let a' : ExceptionalInverseImage k (fibreProj E (TopCat.of PUnit.{u + 1})) :=
    exceptionalInverseImageRestrict (TopCat.homeoOfIso h).isClosedEmbedding a
      (TopCat.homeoOfIso h).isOpenEmbedding
  obtain ⟨e⟩ := nonempty_functor_iso_single a' A
  rw [show Module.finrank ℝ E = Module.finrank ℝ V by simp [E]] at e
  let s : derivedPullback k h.hom ⋙ derivedPullback k h.inv ≅ 𝟭 (SheafDerived k X) :=
    derivedPullbackCompIso h.inv h.hom ≪≫
      eqToIso (congrArg (fun f ↦ derivedPullback k f) h.inv_hom_id) ≪≫
      NatIso.mapDerived (pullbackIdentityIso X) ≪≫ Functor.mapDerivedId
  exact ⟨s.symm.app _ ≪≫ (derivedPullback k h.inv).mapIso e ≪≫
    ((pullback (ModuleCat.{u} k) h.inv).mapDerivedCategorySingleFunctor _).app _ ≪≫
    (singleFunctor _ _).mapIso ((pullbackConstantIso k h.inv).app A)⟩

end Homeomorph

end ComplementaryLemmas
