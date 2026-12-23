import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunctionUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitIso
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Direct image along a closed immersion is fully faithful

Let `f : X ⟶ Y` be a closed embedding and `T` a bimodule on `X`, flat from the right and presented
near every point by sections in the situation of Kashiwara's unit, their number allowed to vary
with the point. The derived unit of `T ⊗ -` is invertible on bounded complexes and `f_*` is fully
faithful on derived categories, so `N ↦ f_*(T ⊗ N)` is fully faithful on bounded complexes: along
a closed immersion `g` the unit of any adjunction `g_* ⊣ g^!` on holonomic complexes is invertible.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsKashiwaraNear.bijective_map_sheafTensor`
* `ClassicalLanglands.RelativeBimodule.bijective_map_embeddingImage`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.isIso_unit_of_isClosedImmersion`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.exists_holPush_adjunction`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.RelativeBimodule

open SixOperations SheafRightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) R.obj R'.obj)

/-- Near every point `T` is in the situation of Kashiwara's unit. -/
def IsKashiwaraNear : Prop :=
  ∀ x : X, ∃ (d : ℕ) (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular R a ∧ ∃ (_ : Module ℚ (T.RightStalk x))
        (W : WeylAction ℚ d (T.RightStalk x)), IsKashiwaraAt T e a hx W

variable {T} (h : T.IsKashiwaraNear)
include h

/-- Kashiwara's unit is invertible. -/
theorem IsKashiwaraNear.isIso_unit : IsIso T.sheafTensorAdjunction.unit := by
  suffices ∀ M, IsIso (T.sheafTensorAdjunction.unit.app M) from NatIso.isIso_of_isIso_app _
  refine fun M => SheafOfModules.isIso_of_stalkAb _ fun x => ?_
  obtain ⟨d, U, hx, e, a, hT, -, -, _, W, hW⟩ := h x
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hW.bijective_unit_stalk hT M

omit h in
/-- A map is invertible when it corresponds to an invertible one. -/
private theorem isIso_of_comp_eq {C : Type*} [Category* C] {A B A' B' : C} {p : A ⟶ B} {e : B ≅ B'}
    {e' : A ≅ A'} {g : A' ⟶ B'} [IsIso g] (h : p ≫ e.hom = e'.hom ≫ g) : IsIso p := by
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

omit h in
/-- `Hom(T, -)` takes a map of complexes to a quasi-isomorphism if near every point its map of
killed germs is one. -/
theorem quasiIso_map_of_killedMap {K I : CochainComplex (SheafOfModules.{u} R) ℤ} (g : K ⟶ I)
    (h : ∀ x : X, ∃ (d : ℕ) (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧
        QuasiIso (killedMap R hx g d (a := a))) :
    QuasiIso ((T.sheafHom.mapHomologicalComplex _).map g) := by
  refine ⟨fun q => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine SheafOfModules.isIso_of_stalkAb _ fun x => ?_
  obtain ⟨d, U, hx, e, a, hT, _⟩ := h x
  exact isIso_of_comp_eq (hT.homologyStalkIso_natural hx _ g q)

omit h in
/-- The image of a quasi-isomorphism under a functor, for other names of the zero maps, of the shape
of the complexes, of the complexes and of the map. -/
private theorem quasiIso_map_of_heq {V W ι : Type*} [Category* V] [Category* W]
    {i' i : HasZeroMorphisms V} {j' j : HasZeroMorphisms W} [CategoryWithHomology W]
    (_ : letI := j'; CategoryWithHomology W) {F : V ⥤ W} [F.PreservesZeroMorphisms]
    {_ : letI := i'; letI := j'; F.PreservesZeroMorphisms} {c c' : ComplexShape ι}
    {K L : HomologicalComplex V c} {K' L' : letI := i'; HomologicalComplex V c'} {f : K ⟶ L}
    {f' : K' ⟶ L'} (h : letI := i'; letI := j'; QuasiIso ((F.mapHomologicalComplex c').map f'))
    (hi : i' = i) (hj : j' = j) (hc : c' = c) (hK : K' ≍ K) (hL : L' ≍ L) (hf : f' ≍ f) :
    QuasiIso ((F.mapHomologicalComplex c).map f) := by
  subst hi hj hc
  cases hK
  cases hL
  cases hf
  exact h

/-- `Hom(T, -)` turns an injective resolution of `T ⊗ M` into a resolution. -/
theorem IsKashiwaraNear.quasiIso_map (M : SheafOfModules.{u} R')
    {I : CochainComplex (SheafOfModules.{u} R) ℤ} (hI : ∀ q, Injective (I.X q))
    (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj
      (T.sheafTensor.obj M.val) ⟶ I) [QuasiIso ε] :
    QuasiIso ((T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
  refine quasiIso_map_of_heq inferInstance (quasiIso_map_of_killedMap ε fun x => ?_) rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨d, U, hx, e, a, hT, hc, hreg, _, W, hW⟩ := h x
  exact ⟨d, U, hx, e, a, hT, quasiIso_killedMap R hx hc hreg I hI ε (hW.isStalkCoregular M.val)⟩

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]

/-- **`T ⊗ -` is fully faithful on bounded complexes.** -/
theorem IsKashiwaraNear.bijective_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves]
    (A B : DerivedCategory (SheafOfModules.{u} R'))
    (hB : DerivedCategory.TStructure.t.bounded B) :
    Function.Bijective (fun φ : A ⟶ B => T.sheafTensorOnSheaves.mapDerivedCategory.map φ) := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  have := SheafOfModules.isGrothendieckAbelian R
  have : IsIso T.sheafTensorAdjunction.unit := h.isIso_unit
  let adj : T.sheafTensorOnSheaves ⊣ T.sheafHom := T.sheafTensorAdjunction
  have : IsIso adj.unit := h.isIso_unit
  have := adj.isIso_unit_app_mapDerivedCategory (fun M => by
    let P := InjectiveResolution.of (T.sheafTensorOnSheaves.obj M)
    have hP : QuasiIso P.ι' := inferInstance
    have hq := @IsKashiwaraNear.quasiIso_map _ _ _ _ h M _ (fun q => inferInstance) P.ι' hP
    exact ⟨P.cochainComplex, P.ι', inferInstance, hP,
      quasiIso_map_of_heq inferInstance hq rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl⟩) B hB
  exact adj.mapDerivedCategory.bijective_map_of_isIso_unit_app A B

end ClassicalLanglands.RelativeBimodule

namespace ClassicalLanglands

/-- The direct image along a closed embedding is fully faithful on derived categories. -/
theorem bijective_map_inverseImagePushforward {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
    [PreservesFiniteLimits (inverseImagePushforward f R)]
    [PreservesFiniteColimits (inverseImagePushforward f R)] (hf : Topology.IsInducing f)
    (A B : DerivedCategory (SheafOfModules.{u} (inverseImageRing f R.obj))) :
    Function.Bijective
      (fun φ : A ⟶ B => (inverseImagePushforward f R).mapDerivedCategory.map φ) := by
  let adj := inverseImageModulesAdjunction f R
  have : IsIso adj.counit := by
    suffices ∀ N, IsIso (adj.counit.app N) from NatIso.isIso_of_isIso_app _
    exact fun N => isIso_inverseImageModulesAdjunction_counit N hf
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} (inverseImageRing f R.obj))
        (ComplexShape.up ℤ)) DerivedCategory.Q (𝟭 _) := ⟨Functor.rightUnitor _⟩
  have : PreservesFiniteLimits (inverseImagePushforward f R ⋙ inverseImageModules f R) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (inverseImagePushforward f R ⋙ inverseImageModules f R) :=
    comp_preservesFiniteColimits _ _
  let e : (inverseImagePushforward f R).mapDerivedCategory ⋙
      (inverseImageModules f R).mapDerivedCategory ≅ 𝟭 _ :=
    (Functor.mapDerivedComp _ _).symm ≪≫ Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((inverseImagePushforward f R ⋙ inverseImageModules f R).mapHomologicalComplex _ ⋙
        DerivedCategory.Q) DerivedCategory.Q _ _
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (asIso adj.counit) _ ≪≫
        Functor.mapHomologicalComplexIdIso _ _) DerivedCategory.Q ≪≫ Functor.leftUnitor _)
  have := adj.mapDerived.isIso_counit_of_iso e
  exact (adj.mapDerived.fullyFaithfulROfIsIsoCounit).map_bijective A B

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R')] [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]

/-- **`N ↦ f_*(T ⊗ N)` is fully faithful on bounded complexes.** -/
theorem bijective_map_embeddingImage (hf : Topology.IsClosedEmbedding f) (hflat : T.IsStalkFlat)
    (h : T.IsKashiwaraNear) (A B : DerivedCategory (SheafOfModules.{u} R'))
    (hB : DerivedCategory.TStructure.t.bounded B) :
    Function.Bijective (fun φ : A ⟶ B => T.embeddingImage.mapDerivedCategory.map φ) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  let e := Functor.mapDerivedComp T.sheafTensorOnSheaves (inverseImagePushforward f R)
  have hcomp := (bijective_map_inverseImagePushforward hf.isInducing _ _).comp
    (h.bijective_map_sheafTensor A B hB)
  have : (fun φ : A ⟶ B => T.embeddingImage.mapDerivedCategory.map φ) =
      (Iso.homCongr (e.app A).symm (e.app B).symm) ∘ fun φ =>
        (T.sheafTensorOnSheaves.mapDerivedCategory ⋙
          (inverseImagePushforward f R).mapDerivedCategory).map φ := funext fun φ => by
    simp [Iso.homCongr]
    exact (NatIso.naturality_2 e φ).symm
  rw [this]
  exact (Iso.homCongr _ _).bijective.comp hcomp

end RelativeBimodule

namespace ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (g : X ⟶ Y)
  [IsClosedImmersion (toSchemeHom g)]
  (hflat : (transferBimoduleLeft g.hom).IsStalkFlat)
  (hdata : (transferBimoduleLeft g.hom).IsKashiwaraNear)

include hflat hdata

/-- **Direct image along a closed immersion is fully faithful on holonomic complexes**: the unit
of any left adjunction to it is invertible. -/
theorem isIso_unit_of_isClosedImmersion {R : Hol.{w} Y ⥤ Hol.{w} X} (adj : P.holPush g ⊣ R) :
    IsIso adj.unit := by
  have hf : Topology.IsClosedEmbedding g.hom.left.base := (toSchemeHom g).isClosedEmbedding
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  let le : holonomicComplexes X.obj ≤ DerivedCategory.TStructure.t.minus := fun _ h => h.1.2
  let e := Functor.isoWhiskerLeft (ObjectProperty.ιOfLE le)
    (directImageIsoEmbeddingImage g.hom hf hflat)
  suffices h : ∀ M N : Hol.{w} X, Function.Bijective (fun φ : M ⟶ N => (P.holPush g).map φ) by
    have : (P.holPush g).Full := ⟨fun φ => (h _ _).2 φ⟩
    have : (P.holPush g).Faithful := ⟨fun hφ => (h _ _).1 hφ⟩
    infer_instance
  intro M N
  have hb := (RelativeBimodule.bijective_map_embeddingImage hf hflat hdata M.obj N.obj
    N.property.1).comp (ObjectProperty.fullyFaithfulι _).homEquiv.bijective (α := M ⟶ N)
  have : (fun φ : M ⟶ N => ((P.holPush g).map φ).hom) =
      (Iso.homCongr (e.app M).symm (e.app N).symm) ∘
        fun φ => (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategory.map φ.hom :=
    funext fun φ => by
      simp [Iso.homCongr]
      exact (NatIso.naturality_2 e φ).symm
  refine (Function.Bijective.of_comp_iff'
    (f := fun ψ : (P.holPush g).obj M ⟶ (P.holPush g).obj N => ψ.hom)
    (ObjectProperty.fullyFaithfulι _).homEquiv.bijective _).1 ?_
  show Function.Bijective fun φ : M ⟶ N => ((P.holPush g).map φ).hom
  rw [this]
  exact (Iso.homCongr _ _).bijective.comp hb

/-- **`g_* ⊣ g^!` on holonomic complexes with invertible unit.** -/
theorem exists_holPush_adjunction
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y.obj))).IsLeftAdjoint]
    (hT : ∀ N, IsAnnihilated ((transferBimoduleLeft g.hom).sheafTensorOnSheaves.obj N))
    (hR : Nonempty ((holonomicComplexes Y.obj).ι ⋙
        DerivedCategory.kInjectiveDerived (transferBimoduleLeft g.hom).embeddingRestriction ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback g.hom)) :
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit := by
  obtain ⟨adj⟩ := P.nonempty_holPush_adjunction g hflat hT hR
  exact ⟨adj, P.isIso_unit_of_isClosedImmersion g hflat hdata adj⟩

end ProperComparison.HolonomicPreservation

end ClassicalLanglands
