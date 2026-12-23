import Canon.Lemmas.ComplementaryLemmas.AffineBaseChange.Pseudofunctor
import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.ClassicalLanglands.DerivedExtendScalarsFlat
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Base change for affine schemes on derived categories of modules

The direct image along a map of affine schemes `Spec S ⟶ Spec R` has a left adjoint, the derived
tensor product with `S`. For a commutative square of affine schemes the mate of the identification
of the direct images along its two sides is the base change map. For a cartesian square it is
invertible exactly if the two maps to the base are Tor-independent, which holds if one of them is
flat.

## Main definitions

* `ComplementaryLemmas.AffineBaseChange.pull`: the inverse image.
* `ComplementaryLemmas.AffineBaseChange.baseChange`: the base change map of a commutative square.
* `ComplementaryLemmas.AffineBaseChange.TorIndependent`: Tor-independent maps to an affine scheme.

## Main results

* `ComplementaryLemmas.AffineBaseChange.isIso_baseChange`: base change for a Tor-independent cartesian
  square.
* `ComplementaryLemmas.AffineBaseChange.torIndependent_of_isIso_baseChange`: its converse.
* `ComplementaryLemmas.AffineBaseChange.torIndependent_of_flat`,
  `ComplementaryLemmas.AffineBaseChange.torIndependent_of_flat_right`: flat maps are Tor-independent of
  all maps.
-/

universe w u

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

section Generators

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [HasShift E ℤ] [HasZeroObject E] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]
  [HasShift F ℤ] [HasZeroObject F] [Preadditive F] [∀ n : ℤ, (shiftFunctor F n).Additive]
  [Pretriangulated F]

/-- A transformation between composites of exact functors that keep coproducts, two of them left
adjoints of exact functors, is invertible if it is so at the shifts of compact generators. -/
theorem isIso_app_of_generators [HasCoproducts.{w} C] [LocallySmall.{w} C] {P : C ⥤ D} {L : D ⥤ E}
    {G : E ⥤ D} (adj : L ⊣ G) {L' : C ⥤ F} {G' : F ⥤ C} (adj' : L' ⊣ G') {P' : F ⥤ E}
    [P.CommShift ℤ] [P.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated] [G'.CommShift ℤ]
    [G'.IsTriangulated] [P'.CommShift ℤ] [P'.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P'] (τ : P ⋙ L ⟶ L' ⋙ P') {ι : Type w}
    (S : ι → C)
    (hc : ∀ (i : ι) (n : ℤ), Triangulated.CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ (i : ι) (n : ℤ), IsIso (τ.app ((S i)⟦n⟧))) (X : C) : IsIso (τ.app X) := by
  let := adj.leftAdjointCommShift ℤ
  let := adj'.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj'.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj'.isTriangulated_leftAdjoint
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) L :=
    (adj.leftAdjoint_preservesColimits).1
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) L' :=
    (adj'.leftAdjoint_preservesColimits).1
  exact τ.isIso_app_of_compact_generators S hc hgen hS X

end Generators

/-- An object of the abelian category in degree zero has no homology in other degrees. -/
theorem isZero_homology_single {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (X : A)
    {i : ℤ} (hi : i ≠ 0) : IsZero ((homologyFunctor A i).obj ((singleFunctor A 0).obj X)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact isZero_of_isGE _ 0 i h
  · exact isZero_of_isLE _ 0 i h

section Heart

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- A map from an object concentrated in degree `m` to an object `B` of the abelian category in
degree `m` is invertible if every map out of it to an object of the abelian category extends
uniquely to `B`. -/
theorem isIso_of_bijective_comp_single {X : DerivedCategory A} {m : ℤ}
    (hX : ∀ i, i ≠ m → IsZero ((homologyFunctor A i).obj X)) {B : A}
    (c : X ⟶ (singleFunctor A m).obj B)
    (hc : ∀ M : A, Function.Bijective fun g : B ⟶ M => c ≫ (singleFunctor A m).map g) :
    IsIso c := by
  have : X.IsLE m := (isLE_iff X m).2 fun i hi => hX i hi.ne'
  have : X.IsGE m := (isGE_iff X m).2 fun i hi => hX i hi.ne
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X m
  obtain ⟨b, hb⟩ := (singleFunctor A m).map_surjective (e.inv ≫ c)
  have hb' : IsIso b := isIso_of_coyoneda_map_bijective b fun M => by
    have h : (fun g : B ⟶ M => (singleFunctor A m).map (b ≫ g)) =
        fun g => e.inv ≫ c ≫ (singleFunctor A m).map g := by
      funext g
      rw [Functor.map_comp, hb, Category.assoc]
    constructor
    · intro g g' hg
      refine (hc M).injective ((cancel_epi e.inv).1 ?_)
      exact (congrFun h g).symm.trans ((congrArg _ hg).trans (congrFun h g'))
    · intro f
      obtain ⟨g, hg⟩ := (hc M).surjective (e.hom ≫ (singleFunctor A m).map f)
      exact ⟨g, (singleFunctor A m).map_injective ((congrFun h g).trans
        ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc _)))⟩
  have : c = e.hom ≫ (singleFunctor A m).map b := by rw [hb, e.hom_inv_id_assoc]
  rw [this]
  infer_instance

end Heart

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The inverse image along `Spec S ⟶ Spec R` on derived categories of modules: the derived tensor
product with `S`. -/
abbrev pull {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  ModuleCat.derivedExtendScalars φ

/-- The inverse image is left adjoint to the direct image. -/
abbrev pullPushAdj {R S : CommRingCat.{u}} (φ : R ⟶ S) : pull φ ⊣ push φ :=
  ModuleCat.derivedExtendScalarsAdj φ

/-- The direct image of a module placed in degree `m`. -/
abbrev pushSingle {R S : CommRingCat.{u}} (φ : R ⟶ S) (m : ℤ) :
    singleFunctor (ModuleCat.{u} S) m ⋙ push φ ≅
      ModuleCat.restrictScalars.{u} φ.hom ⋙ singleFunctor (ModuleCat.{u} R) m :=
  (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategorySingleFunctor m

/-- A linear map from an `R`-module `A` to an `S`-module `B`, as a map from the inverse image of
`A` in degree `m` to `B` in degree `m`. -/
def adjunct {R S : CommRingCat.{u}} (φ : R ⟶ S) (m : ℤ) {A : ModuleCat.{u} R} {B : ModuleCat.{u} S}
    (v : A ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj B) :
    (pull φ).obj ((singleFunctor _ m).obj A) ⟶ (singleFunctor _ m).obj B :=
  ((pullPushAdj φ).homEquiv _ _).symm ((singleFunctor _ m).map v ≫ (pushSingle φ m).inv.app B)

/-- If `B` is the extension of scalars of `A` and the derived inverse image of `A` has no homology
outside its degree, it is `B`. -/
theorem isIso_adjunct {R S : CommRingCat.{u}} (φ : R ⟶ S) (m : ℤ) {A : ModuleCat.{u} R}
    {B : ModuleCat.{u} S} (v : A ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj B)
    (hv : ∀ M : ModuleCat.{u} S,
      Function.Bijective fun g : B ⟶ M => v ≫ (ModuleCat.restrictScalars.{u} φ.hom).map g)
    (hA : ∀ i, i ≠ m →
      IsZero ((homologyFunctor _ i).obj ((pull φ).obj ((singleFunctor _ m).obj A)))) :
    IsIso (adjunct φ m v) := by
  refine isIso_of_bijective_comp_single hA _ fun M => ?_
  let e := (pullPushAdj φ).homEquiv ((singleFunctor _ m).obj A) ((singleFunctor _ m).obj M)
  let F (g : A ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj M) :
      (singleFunctor _ m).obj A ⟶ (push φ).obj ((singleFunctor _ m).obj M) :=
    (singleFunctor _ m).map g ≫ (pushSingle φ m).inv.app M
  have hF : Function.Bijective F := by
    refine ⟨fun g g' h => (singleFunctor _ m).map_injective ((cancel_mono _).1 h), fun f => ?_⟩
    obtain ⟨g, hg⟩ := (singleFunctor _ m).map_surjective (f ≫ (pushSingle φ m).hom.app M)
    exact ⟨g, by simp [F, hg]⟩
  have h : e ∘ (fun g : B ⟶ M => adjunct φ m v ≫ (singleFunctor _ m).map g) =
      F ∘ fun g : B ⟶ M => v ≫ (ModuleCat.restrictScalars.{u} φ.hom).map g := by
    funext g
    have hn := (pushSingle φ m).inv.naturality g
    simp only [Function.comp_apply, e, F, adjunct, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Functor.map_comp, Category.assoc]
    exact congrArg ((singleFunctor _ m).map v ≫ ·) hn.symm
  have h' := hF.comp (hv M)
  rw [← h] at h'
  exact (e.bijective.of_comp_iff' _).1 h'

/-- The derived inverse image of a module in degree `m` has no homology outside this degree if that
of the module in degree zero has none outside degree zero. -/
theorem isZero_homology_pull_single {R S : CommRingCat.{u}} (φ : R ⟶ S) {A : ModuleCat.{u} R}
    (h : ∀ i, i ≠ 0 →
      IsZero ((homologyFunctor _ i).obj ((pull φ).obj ((singleFunctor _ 0).obj A))))
    (m i : ℤ) (hi : i ≠ m) :
    IsZero ((homologyFunctor _ i).obj ((pull φ).obj ((singleFunctor _ m).obj A))) := by
  let := (pullPushAdj φ).leftAdjointCommShift ℤ
  have e : (singleFunctor _ m).obj A ≅ ((singleFunctor _ 0).obj A)⟦-m⟧ :=
    (((singleFunctors (ModuleCat.{u} R)).shiftIso (-m) m 0 (by lia)).app A).symm
  have e' : (pull φ).obj ((singleFunctor _ m).obj A) ≅
      ((pull φ).obj ((singleFunctor _ 0).obj A))⟦-m⟧ :=
    (pull φ).mapIso e ≪≫ ((pull φ).commShiftIso (-m)).app _
  exact (h (i - m) (by lia)).of_iso ((homologyFunctor _ i).mapIso e' ≪≫
    ((homologyFunctor (ModuleCat.{u} S) 0).shiftIso (-m) i (i - m) (by lia)).app _)

/-- The extension of scalars is additive. -/
local instance {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (ModuleCat.extendScalars.{u, u, u} φ.hom).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).left_adjoint_additive

/-- An object given by the extension of scalars of a module in degree zero has no homology in other
degrees. -/
theorem isZero_homology_of_extendScalars {R S : CommRingCat.{u}} (φ : R ⟶ S) {A : ModuleCat.{u} R}
    {X : DerivedCategory (ModuleCat.{u} S)}
    (e : X ≅ Q.obj (((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).obj
      ((CochainComplex.singleFunctor _ 0).obj A))) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj X) := by
  refine IsZero.of_iso ?_ ((homologyFunctor _ i).mapIso e ≪≫ (homologyFunctorFactors _ i).app _)
  exact HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _
    ((ModuleCat.extendScalars.{u, u, u} φ.hom).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A i hi)))

/-- The derived inverse image of a projective module has no homology outside its degree. -/
theorem isZero_homology_pull_single_of_projective {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {A : ModuleCat.{u} R} [Projective A] (m i : ℤ) (hi : i ≠ m) :
    IsZero ((homologyFunctor _ i).obj ((pull φ).obj ((singleFunctor _ m).obj A))) := by
  refine isZero_homology_pull_single φ (fun i hi => ?_) m i hi
  have := isKProjective_single A
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj A
  have h := ModuleCat.isIso_homEquiv_symm_derivedUnitAt φ K
  exact isZero_homology_of_extendScalars φ
    ((pull φ).mapIso ((singleFunctorIsoCompQ _ 0).app A) ≪≫ @asIso _ _ _ _ _ h) hi

/-- The module `N` in degree `m`, restricted along `φ`, as a complex. -/
abbrev singleMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (m : ℤ) (N : ModuleCat.{u} S) :
    (pushComplex φ).obj ((CochainComplex.singleFunctor _ m).obj N) ⟶
      (CochainComplex.singleFunctor _ m).obj ((ModuleCat.restrictScalars.{u} φ.hom).obj N) :=
  (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars.{u} φ.hom)
    (.up ℤ) m).hom.app N

/-- The direct image of a module in degree `m`, on complexes. -/
theorem pushSingle_hom_app {R S : CommRingCat.{u}} (φ : R ⟶ S) (m : ℤ) (N : ModuleCat.{u} S) :
    (pushSingle φ m).hom.app N =
      (pushQ φ).hom.app ((CochainComplex.singleFunctor _ m).obj N) ≫ Q.map (singleMap φ m N) := by
  change (push φ).map (𝟙 _) ≫ 𝟙 _ ≫ (pushQ φ).hom.app _ ≫ 𝟙 _ ≫ Q.map (singleMap φ m N) ≫
    𝟙 _ ≫ 𝟙 _ = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- Two direct images of a module in degree `m` in succession, on complexes. -/
theorem singleMap_comp {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) (m : ℤ)
    (N : ModuleCat.{u} T) :
    (pushComplexComp φ ψ).hom.app ((CochainComplex.singleFunctor _ m).obj N) ≫
      (pushComplex φ).map (singleMap ψ m N) ≫
        singleMap φ m ((ModuleCat.restrictScalars.{u} ψ.hom).obj N) =
      singleMap (φ ≫ ψ) m N ≫ (CochainComplex.singleFunctor _ m).map
        ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  have h₁ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (ModuleCat.restrictScalars.{u} ψ.hom) (.up ℤ) m N
  have h₂ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (ModuleCat.restrictScalars.{u} φ.hom) (.up ℤ) m ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)
  have h₃ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (ModuleCat.restrictScalars.{u} (φ ≫ ψ).hom) (.up ℤ) m N
  have h₄ := HomologicalComplex.single_map_f_self (.up ℤ) m
    ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N)
  change ((pushComplexComp φ ψ).hom.app ((CochainComplex.singleFunctor _ m).obj N)).f m ≫
    (ModuleCat.restrictScalars.{u} φ.hom).map ((singleMap ψ m N).f m) ≫
      (singleMap φ m ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)).f m =
    (singleMap (φ ≫ ψ) m N).f m ≫ ((CochainComplex.singleFunctor _ m).map
        ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N)).f m
  refine (congrArg₂ (fun a b => _ ≫ (ModuleCat.restrictScalars.{u} φ.hom).map a ≫ b) h₁ h₂).trans
    (Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) h₃ h₄).symm)
  let s := HomologicalComplex.singleObjXSelf (V := ModuleCat.{u} T) (.up ℤ) m N
  let b := HomologicalComplex.singleObjXSelf (V := ModuleCat.{u} S) (.up ℤ) m
    ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)
  let e := HomologicalComplex.singleObjXSelf (V := ModuleCat.{u} R) (.up ℤ) m
    ((ModuleCat.restrictScalars.{u} (φ ≫ ψ).hom).obj N)
  let d := HomologicalComplex.singleObjXSelf (V := ModuleCat.{u} R) (.up ℤ) m
    ((ModuleCat.restrictScalars.{u} φ.hom).obj ((ModuleCat.restrictScalars.{u} ψ.hom).obj N))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change d.inv (b.hom (b.inv (s.hom x))) = d.inv (e.hom (e.inv (s.hom x)))
  have hb : b.hom (b.inv (s.hom x)) = s.hom x := b.inv_hom_id_apply _
  have he : e.hom (e.inv (s.hom x)) = s.hom x := e.inv_hom_id_apply _
  exact congrArg d.inv (hb.trans he.symm)

/-- The direct image along a composite, on a module in degree `m`. -/
theorem pushComp_single {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) (m : ℤ)
    (N : ModuleCat.{u} T) :
    (pushComp φ ψ).hom.app ((singleFunctor _ m).obj N) ≫
        (push φ).map ((pushSingle ψ m).hom.app N) ≫
          (pushSingle φ m).hom.app ((ModuleCat.restrictScalars.{u} ψ.hom).obj N) =
      (pushSingle (φ ≫ ψ) m).hom.app N ≫
        (singleFunctor _ m).map ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N) := by
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} T) m).obj N
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} S) m).obj
    ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)
  have h₁ : (push φ).map (Q.map (singleMap ψ m N)) ≫ (pushQ φ).hom.app L =
      (pushQ φ).hom.app ((pushComplex ψ).obj K) ≫
        Q.map ((pushComplex φ).map (singleMap ψ m N)) :=
    (pushQ φ).hom.naturality (singleMap ψ m N)
  have h₂ : Q.map ((pushComplexComp φ ψ).hom.app K) ≫
      Q.map ((pushComplex φ).map (singleMap ψ m N)) ≫
        Q.map (singleMap φ m ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)) =
      Q.map (singleMap (φ ≫ ψ) m N) ≫ Q.map ((CochainComplex.singleFunctor _ m).map
        ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Q.map (singleMap_comp φ ψ m N)
  calc
    _ = (pushComp φ ψ).hom.app (Q.obj K) ≫
        (push φ).map ((pushQ ψ).hom.app K ≫ Q.map (singleMap ψ m N)) ≫ (pushQ φ).hom.app L ≫
          Q.map (singleMap φ m ((ModuleCat.restrictScalars.{u} ψ.hom).obj N)) := by
      rw [pushSingle_hom_app, pushSingle_hom_app]
      rfl
    _ = (pushQ (φ ≫ ψ)).hom.app K ≫ Q.map (singleMap (φ ≫ ψ) m N) ≫
        Q.map ((CochainComplex.singleFunctor _ m).map
          ((ModuleCat.restrictScalarsComp φ.hom ψ.hom).hom.app N)) := by
      rw [pushComp_hom_app]
      simp only [Functor.map_comp, Category.assoc]
      rw [← Functor.map_comp_assoc (push φ) ((pushQ ψ).inv.app K), Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h₁,
        Iso.inv_hom_id_app_assoc, h₂]
    _ = _ := by
      rw [pushSingle_hom_app]
      exact (Category.assoc _ _ _).symm

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The mate of a transformation is determined by the units. -/
theorem unit_mate {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (α : R₁ ⋙ G ⟶ H ⋙ R₂) (β : G ⋙ L₂ ⟶ L₁ ⋙ H)
    (h : β = (mateEquiv adj₁ adj₂).symm α) (X : C) :
    G.map (adj₁.unit.app X) ≫ α.app (L₁.obj X) =
      adj₂.unit.app (G.obj X) ≫ R₂.map (β.app X) := by
  subst h
  exact unit_mateEquiv_symm adj₁ adj₂ α X

section Square

variable {R S R' S' : CommRingCat.{u}} {φ : R ⟶ S} {ψ : R ⟶ R'} {ψ' : S ⟶ S'} {φ' : R' ⟶ S'}

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- Restriction of scalars along equal maps. -/
def restrictCongr {χ χ' : R ⟶ S} (h : χ = χ') (N : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars.{u} χ.hom).obj N ⟶ (ModuleCat.restrictScalars.{u} χ'.hom).obj N :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} χ.hom).obj N)
    (Y := (ModuleCat.restrictScalars.{u} χ'.hom).obj N)
    { toFun x := x
      map_add' _ _ := rfl
      map_smul' r x := by subst h; rfl }

/-- Direct images along equal maps, on a module in degree `m`. -/
theorem pushCongr_single {χ χ' : R ⟶ S} (h : χ = χ') (m : ℤ) (N : ModuleCat.{u} S) :
    (eqToHom (congrArg push h)).app ((singleFunctor _ m).obj N) ≫ (pushSingle χ' m).hom.app N =
      (pushSingle χ m).hom.app N ≫ (singleFunctor _ m).map (restrictCongr h N) := by
  subst h
  have h : restrictCongr (rfl : χ = χ) N = 𝟙 _ := rfl
  rw [h, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The direct images along the two sides of a commutative square of affine schemes agree. -/
def pushSquare (w : φ ≫ ψ' = ψ ≫ φ') : push φ' ⋙ push ψ ≅ push ψ' ⋙ push φ where
  hom := (pushComp ψ φ').inv ≫ eqToHom (congrArg push w.symm) ≫ (pushComp φ ψ').hom
  inv := (pushComp φ ψ').inv ≫ eqToHom (congrArg push w) ≫ (pushComp ψ φ').hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The identification of the direct images along the two sides of a square. -/
theorem pushSquare_hom (w : φ ≫ ψ' = ψ ≫ φ') : (pushSquare w).hom =
    (pushComp ψ φ').inv ≫ eqToHom (congrArg push w.symm) ≫ (pushComp φ ψ').hom :=
  rfl

/-- The base change map of a commutative square of affine schemes: the mate of the identification of
the direct images along its two sides. -/
def baseChange (w : φ ≫ ψ' = ψ ≫ φ') : push ψ ⋙ pull φ ⟶ pull φ' ⋙ push ψ' :=
  (mateEquiv (pullPushAdj φ') (pullPushAdj φ)).symm (pushSquare w).hom

/-- The identification of the restrictions of a module along the two sides of a square. -/
def restrictSquare (w : φ ≫ ψ' = ψ ≫ φ') (N : ModuleCat.{u} S') :
    (ModuleCat.restrictScalars.{u} ψ.hom).obj ((ModuleCat.restrictScalars.{u} φ'.hom).obj N) ⟶
      (ModuleCat.restrictScalars.{u} φ.hom).obj ((ModuleCat.restrictScalars.{u} ψ'.hom).obj N) :=
  (ModuleCat.restrictScalarsComp ψ.hom φ'.hom).inv.app N ≫ restrictCongr w.symm N ≫
    (ModuleCat.restrictScalarsComp φ.hom ψ'.hom).hom.app N

/-- The identification of the direct images along the two sides of a square, on a module in
degree `m`. -/
theorem pushSquare_single (w : φ ≫ ψ' = ψ ≫ φ') (m : ℤ) (N : ModuleCat.{u} S') :
    (pushSquare w).hom.app ((singleFunctor _ m).obj N) ≫
        (push φ).map ((pushSingle ψ' m).hom.app N) ≫
          (pushSingle φ m).hom.app ((ModuleCat.restrictScalars.{u} ψ'.hom).obj N) =
      (push ψ).map ((pushSingle φ' m).hom.app N) ≫
        (pushSingle ψ m).hom.app ((ModuleCat.restrictScalars.{u} φ'.hom).obj N) ≫
          (singleFunctor _ m).map (restrictSquare w N) := by
  have h₁ := pushComp_single ψ φ' m N
  have h₂ := pushComp_single φ ψ' m N
  have h₃ := pushCongr_single w.symm m N
  have h₄ : (pushSingle (ψ ≫ φ') m).hom.app N =
      (pushComp ψ φ').hom.app ((singleFunctor _ m).obj N) ≫
      (push ψ).map ((pushSingle φ' m).hom.app N) ≫
        (pushSingle ψ m).hom.app ((ModuleCat.restrictScalars.{u} φ'.hom).obj N) ≫
          (singleFunctor _ m).map ((ModuleCat.restrictScalarsComp ψ.hom φ'.hom).inv.app N) := by
    rw [reassoc_of% h₁]
    refine ((congrArg (_ ≫ ·) ((singleFunctor _ m).map_comp _ _).symm).trans ?_).symm
    rw [Iso.hom_inv_id_app]
    exact (congrArg (_ ≫ ·) ((singleFunctor _ m).map_id _)).trans (Category.comp_id _)
  rw [pushSquare_hom, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, h₂,
    reassoc_of% h₃, h₄]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, restrictSquare, Functor.map_comp]

/-- The base change map is determined by the units. -/
theorem unit_baseChange (w : φ ≫ ψ' = ψ ≫ φ') (X : DerivedCategory (ModuleCat.{u} R')) :
    (push ψ).map ((pullPushAdj φ').unit.app X) ≫ (pushSquare w).hom.app ((pull φ').obj X) =
      (pullPushAdj φ).unit.app ((push ψ).obj X) ≫ (push φ).map ((baseChange w).app X) :=
  unit_mate (pullPushAdj φ') (pullPushAdj φ) _ _ rfl X

/-- The base change map of a square at a module in degree `m`, followed by a map to a module in
degree `m`. -/
theorem baseChange_single (w : φ ≫ ψ' = ψ ≫ φ') (m : ℤ) {A : ModuleCat.{u} R'}
    {B : ModuleCat.{u} S'} (v : A ⟶ (ModuleCat.restrictScalars.{u} φ'.hom).obj B) :
    (baseChange w).app ((singleFunctor _ m).obj A) ≫ (push ψ').map (adjunct φ' m v) ≫
        (pushSingle ψ' m).hom.app B =
      (pull φ).map ((pushSingle ψ m).hom.app A) ≫
        adjunct φ m ((ModuleCat.restrictScalars.{u} ψ.hom).map v ≫ restrictSquare w B) := by
  apply ((pullPushAdj φ).homEquiv _ _).injective
  have h₁ := unit_baseChange w ((singleFunctor _ m).obj A)
  have h₂ : (pullPushAdj φ').unit.app ((singleFunctor _ m).obj A) ≫
      (push φ').map (adjunct φ' m v) = (singleFunctor _ m).map v ≫ (pushSingle φ' m).inv.app B :=
    ((pullPushAdj φ').homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h₃ : (push ψ).map ((push φ').map (adjunct φ' m v)) ≫
      (pushSquare w).hom.app ((singleFunctor _ m).obj B) =
      (pushSquare w).hom.app _ ≫ (push φ).map ((push ψ').map (adjunct φ' m v)) :=
    (pushSquare w).hom.naturality (adjunct φ' m v)
  have h₄ := pushSquare_single w m B
  have h₅ : (push ψ).map ((singleFunctor _ m).map v) ≫ (pushSingle ψ m).hom.app _ =
      (pushSingle ψ m).hom.app A ≫
        (singleFunctor _ m).map ((ModuleCat.restrictScalars.{u} ψ.hom).map v) :=
    (pushSingle ψ m).hom.naturality v
  have h₆ : (pullPushAdj φ).homEquiv _ _ (adjunct φ m
      ((ModuleCat.restrictScalars.{u} ψ.hom).map v ≫ restrictSquare w B)) =
      (singleFunctor _ m).map ((ModuleCat.restrictScalars.{u} ψ.hom).map v ≫ restrictSquare w B) ≫
        (pushSingle φ m).inv.app _ := Equiv.apply_symm_apply _ _
  refine Eq.trans ?_ (((pullPushAdj φ).homEquiv_naturality_left _ _).trans
    (congrArg ((pushSingle ψ m).hom.app A ≫ ·) h₆)).symm
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, ← reassoc_of% h₁,
    ← reassoc_of% h₃, ← Functor.map_comp_assoc, h₂,
    ← cancel_mono ((pushSingle φ m).hom.app _)]
  simp only [Category.assoc, Functor.map_comp, h₄]
  rw [← Functor.map_comp_assoc (push ψ) ((pushSingle φ' m).inv.app B), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h₅, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _).symm

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The structure map `φ' : R' ⟶ S'` as a linear map. -/
def structureMap {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    ModuleCat.of R R ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj (ModuleCat.of S S) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} φ.hom).obj (ModuleCat.of S S))
    { toFun x := φ.hom x
      map_add' := map_add φ.hom
      map_smul' r x := map_mul φ.hom r x }

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- In a cocartesian square of rings `S'` is the extension of scalars of `R'` from `R` to `S`. -/
theorem bijective_structureMap_comp (h : IsPushout φ ψ ψ' φ') (M : ModuleCat.{u} S) :
    Function.Bijective fun
        g : (ModuleCat.restrictScalars.{u} ψ'.hom).obj (ModuleCat.of S' S') ⟶ M =>
      ((ModuleCat.restrictScalars.{u} ψ.hom).map (structureMap φ') ≫
        restrictSquare h.w (ModuleCat.of S' S')) ≫ (ModuleCat.restrictScalars.{u} φ.hom).map g := by
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let := ψ'.hom.toAlgebra
  let := φ'.hom.toAlgebra
  let : Algebra R S' := (φ ≫ ψ').hom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R R' S' := .of_algebraMap_eq fun x => congr($(h.w).hom x)
  have hp : Algebra.IsPushout R S R' S' := CommRingCat.isPushout_iff_isPushout.1 h
  let : Module R M := Module.compHom M φ.hom
  have : IsScalarTower R S M := .of_algebraMap_smul fun _ _ => rfl
  constructor
  · intro g g' hg
    refine ModuleCat.hom_ext (hp.out.algHom_ext g.hom g'.hom fun x => ?_)
    exact congrArg (fun f => ModuleCat.Hom.hom f x) hg
  · intro f
    let f' : R' →ₗ[R] M :=
      { toFun x := f.hom x
        map_add' := map_add f.hom
        map_smul' := map_smul f.hom }
    refine ⟨ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} ψ'.hom).obj (ModuleCat.of S' S'))
      { toFun x := hp.out.lift f' x
        map_add' := map_add (hp.out.lift f')
        map_smul' := map_smul (hp.out.lift f') }, ?_⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun x => hp.out.lift_eq f' x)

omit [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- A linear map out of the free module of rank one over `S` is determined by its restriction to
`R`. -/
theorem bijective_structureMap (φ : R ⟶ S) (M : ModuleCat.{u} S) :
    Function.Bijective fun g : ModuleCat.of S S ⟶ M =>
      structureMap φ ≫ (ModuleCat.restrictScalars.{u} φ.hom).map g := by
  constructor
  · intro g g' hg
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have h : g.hom (φ.hom 1) = g'.hom (φ.hom 1) :=
      congrArg (fun f => ModuleCat.Hom.hom f (1 : R)) hg
    rwa [map_one] at h
  · intro f
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton S M (f.hom (1 : R))), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change φ.hom x • (show M from f.hom (1 : R)) = f.hom x
    have h := f.hom.map_smul x (1 : R)
    rw [smul_eq_mul, mul_one] at h
    exact h.symm

/-- The maps `Spec S ⟶ Spec R` and `Spec R' ⟶ Spec R` are Tor-independent: the derived tensor
product of `S` and `R'` over `R` has no homology outside degree zero. -/
def TorIndependent (φ : R ⟶ S) (ψ : R ⟶ R') : Prop :=
  ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj ((pull φ).obj ((singleFunctor _ 0).obj
    ((ModuleCat.restrictScalars.{u} ψ.hom).obj (ModuleCat.of R' R')))))

/-- The base change map of a Tor-independent cartesian square of affine schemes is invertible at the
structure sheaf in any degree. -/
theorem isIso_baseChange_single (h : IsPushout φ ψ ψ' φ') (hT : TorIndependent φ ψ) (m : ℤ) :
    IsIso ((baseChange h.w).app ((singleFunctor _ m).obj (ModuleCat.of R' R'))) := by
  have h₁ := isIso_adjunct φ m _ (bijective_structureMap_comp h)
    (isZero_homology_pull_single φ hT m)
  have : Projective (ModuleCat.of R' R') := (IsProjective.iff_projective _).1 inferInstance
  have h₂ := isIso_adjunct φ' m _ (bijective_structureMap φ')
    (isZero_homology_pull_single_of_projective φ' m)
  have h₃ := baseChange_single h.w m (structureMap φ')
  have h₄ : IsIso ((baseChange h.w).app ((singleFunctor _ m).obj (ModuleCat.of R' R')) ≫
      (push ψ').map (adjunct φ' m (structureMap φ')) ≫ (pushSingle ψ' m).hom.app _) := by
    rw [h₃]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((push ψ').map (adjunct φ' m (structureMap φ')) ≫
    (pushSingle ψ' m).hom.app _)

/-- The direct image along a map of affine schemes keeps coproducts. -/
theorem preservesColimitsOfShape_push (φ : R ⟶ S) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (push φ) where
  preservesColimit {K} := by
    let G := Discrete.functor fun i => Q.objPreimage (K.obj ⟨i⟩)
    have e : G ⋙ Q ≅ K := Discrete.natIso fun i => Q.objObjPreimageIso _
    suffices PreservesColimit (G ⋙ Q) (push φ) from preservesColimit_of_iso_diagram _ e
    have hr : PreservesColimitsOfShape (Discrete J) (ModuleCat.restrictScalars.{u} φ.hom) :=
      (ModuleCat.restrictCoextendScalarsAdj.{u} φ.hom).leftAdjoint_preservesColimits.1
    have : PreservesColimitsOfShape (Discrete J) (pushComplex φ) :=
      HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
        @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ (HomologicalComplex.eval _ _ n)
          (ModuleCat.restrictScalars.{u} φ.hom) inferInstance hr
    exact preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit G))
      (IsColimit.mapCoconeEquiv (pushQ φ).symm
        (isColimitOfPreserves (pushComplex φ ⋙ Q) (colimit.isColimit G)))

/-- A transformation of the shape of a base change map is invertible if it is so at the structure
sheaf in all degrees. -/
theorem isIso_of_isIso_structureSheaf (φ : R ⟶ S) (ψ : R ⟶ R') (ψ' : S ⟶ S') (φ' : R' ⟶ S')
    (τ : push ψ ⋙ pull φ ⟶ pull φ' ⋙ push ψ')
    (hτ : ∀ m : ℤ, IsIso (τ.app ((singleFunctor _ m).obj (ModuleCat.of R' R')))) : IsIso τ := by
  have := fun J : Type u => preservesColimitsOfShape_push ψ J
  have := fun J : Type u => preservesColimitsOfShape_push ψ' J
  have h : ∀ X, IsIso (τ.app X) := isIso_app_of_generators (pullPushAdj φ) (pullPushAdj φ') τ
    (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of R' R'))
    (fun _ n => finitelySupported_free_shift n) (fun X hX => isZero_of_free_shift (hX ⟨⟩))
    fun _ n => (NatTrans.isIso_app_iff_of_iso τ
      (((singleFunctors (ModuleCat.{u} R')).shiftIso n (-n) 0 (by lia)).app _).symm).1 (hτ (-n))
  exact NatIso.isIso_of_isIso_app τ

/-- **Base change for affine schemes**: in a Tor-independent cartesian square of affine schemes the
base change map is invertible. -/
theorem isIso_baseChange (h : IsPushout φ ψ ψ' φ') (hT : TorIndependent φ ψ) :
    IsIso (baseChange h.w) :=
  isIso_of_isIso_structureSheaf φ ψ ψ' φ' _ (isIso_baseChange_single h hT)

/-- **Tor-independence is necessary**: a commutative square of affine schemes whose base change map
is invertible is Tor-independent. -/
theorem torIndependent_of_isIso_baseChange (w : φ ≫ ψ' = ψ ≫ φ') (h : IsIso (baseChange w)) :
    TorIndependent φ ψ := by
  have : Projective (ModuleCat.of R' R') := (IsProjective.iff_projective _).1 inferInstance
  have h₂ := isIso_adjunct φ' 0 _ (bijective_structureMap φ')
    (isZero_homology_pull_single_of_projective φ' 0)
  have h₃ := baseChange_single w 0 (structureMap φ')
  let e := (pull φ).map ((pushSingle ψ 0).hom.app (ModuleCat.of R' R'))
  let c := adjunct φ 0 ((ModuleCat.restrictScalars.{u} ψ.hom).map (structureMap φ') ≫
    restrictSquare w (ModuleCat.of S' S'))
  have h₄ : IsIso (e ≫ c) := by
    rw [← h₃]
    infer_instance
  have h₅ : IsIso c := IsIso.of_isIso_comp_left e c
  intro i hi
  exact (isZero_homology_single _ hi).of_iso ((homologyFunctor _ i).mapIso (asIso c))

/-- Maps of affine schemes the first of which is flat are Tor-independent. -/
theorem torIndependent_of_flat (hφ : φ.hom.Flat) : TorIndependent φ ψ := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  have e : pull φ ≅ (ModuleCat.extendScalars.{u, u, u} φ.hom).mapDerivedCategory :=
    (pullPushAdj φ).leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj φ.hom).mapDerived
  intro i hi
  exact (isZero_homology_single _ hi).of_iso ((homologyFunctor _ i).mapIso (e.app _ ≪≫
    ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapDerivedCategorySingleFunctor 0).app _))

/-- Maps of affine schemes the second of which is flat are Tor-independent. -/
theorem torIndependent_of_flat_right (hψ : ψ.hom.Flat) : TorIndependent φ ψ := by
  let A := (ModuleCat.restrictScalars.{u} ψ.hom).obj (ModuleCat.of R' R')
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj A
  let L := ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  let t := (ModuleCat.extendRestrictScalarsAdj φ.hom).untransposeComplexHom (𝟙 L)
  have ht : (ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom t = 𝟙 L := by
    ext n : 1
    exact Equiv.symm_apply_apply _ _
  have hK : ∀ i, Module.Flat R (K.X i) := fun i => by
    have hA : Module.Flat R A := hψ
    by_cases hi : i = 0
    · subst hi
      exact .of_linearEquiv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).toLinearEquiv
    · have : Subsingleton (K.X i) :=
        ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 A i hi)
      infer_instance
  have : QuasiIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom t) := by
    rw [ht]
    infer_instance
  have h := ModuleCat.isIso_homEquiv_symm_of_flat φ 0 hK t
  exact fun i hi => isZero_homology_of_extendScalars φ (@asIso _ _ _ _ _ h) hi

end Square

end ComplementaryLemmas.AffineBaseChange

end
