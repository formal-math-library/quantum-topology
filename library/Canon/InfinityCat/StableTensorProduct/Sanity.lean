import Canon.InfinityCat.PresentableTensorProduct
import Canon.InfinityCat.PresentableTensorProduct.Sanity
import Canon.InfinityCat.StableTensorProduct
import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.StableBilinear
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.InfinityCat.UnitorTensorProduct
import Canon.Lemmas.FurtherNotions.StableExample.Nonzero
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Models.ChaoticNerve.Cocones
import Canon.Models.FurtherTheory.EnvelopingAlgebra.Modules
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect

/-!
# Tests for tensor products of presentable stable infinity-categories

Tensor products are unique, they are commutative, and an infinity-category with the universal
property of spectra is a unit for them.  With itself, the derived infinity-category of a nonzero
ring has no zero tensor product, while the zero category absorbs every other factor.
-/

namespace InfinityCat.StableTensorProductSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetricMonoidalInfinityCategory

universe w u

variable {C D T : SSet.{u}}

/-- A stable tensor product of presentable infinity-categories is one of stable ones. -/
theorem isStableTensorProduct_of_isPresentableTensorProduct {P : C ⊗ D ⟶ T}
    (hP : IsPresentableTensorProduct.{w} P) (hT : IsStableCategory T) :
    IsStableTensorProduct.{w} P :=
  ⟨hP.1, hT, hP.2.1, fun E hE h _ => hP.2.2 E hE h⟩

/-- Colimit-preserving endofunctors of a tensor product that agree on exterior products are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_eq {P : C ⊗ D ⟶ T} (hP : IsStableTensorProduct.{w} P)
    {f g : T ⟶ T} (hf : PreservesSmallColimits.{w} f) (hg : PreservesSmallColimits.{w} g)
    (h : P ≫ f = P ≫ g) : AreNaturallyEquivalent f g := by
  obtain ⟨⟨hT, hT'⟩, hs, -, hu⟩ := hP
  obtain ⟨R, hR, hqX, hqY, G, h₁, -⟩ := hu T hT hT' hs
  let x : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T f, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff f).2 hf⟩
  let y : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T g, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff g).2 hg⟩
  have hxy : R.app _ x = R.app _ y := by
    apply Subtype.ext
    have hx := ConcreteCategory.congr_hom (congr_app hR _) x
    have hy := ConcreteCategory.congr_hom (congr_app hR _) y
    exact hx.trans ((PresentableTensorProductSanity.app_pre_vertex P f).trans
      ((congrArg _ h).trans
        ((PresentableTensorProductSanity.app_pre_vertex P g).symm.trans hy.symm)))
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ x
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ y
  have hxy' : (R ≫ G).app _ x = (R ≫ G).app _ y := congrArg (G.app _) hxy
  obtain ⟨k⟩ : VertexIso _ ((cocontinuousFunctors.{w} T T).ι.app _ x)
      ((cocontinuousFunctors.{w} T T).ι.app _ y) :=
    ⟨(hoFunctor.map (cocontinuousFunctors.{w} T T).ι).toFunctor.mapIso
      (i ≪≫ eqToIso (congrArg hoObj hxy') ≪≫ j.symm)⟩
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ⟨k⟩

/-- Colimit-preserving endofunctors of a tensor product that are naturally equivalent on exterior
products are naturally equivalent. -/
theorem areNaturallyEquivalent_of_natEquiv_comp {P : C ⊗ D ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {f g : T ⟶ T} (hf : PreservesSmallColimits.{w} f)
    (hg : PreservesSmallColimits.{w} g) (h : NatEquiv (P ≫ f) (P ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨⟨hT, hT'⟩, hs, -, hu⟩ := hP
  obtain ⟨R, hR, hqX, hqY, G, h₁, -⟩ := hu T hT hT' hs
  let x : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T f, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff f).2 hf⟩
  let y : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T g, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff g).2 hg⟩
  have hx := ConcreteCategory.congr_hom (congr_app hR _) x
  have hy := ConcreteCategory.congr_hom (congr_app hR _) y
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at hx hy
  rw [show (cocontinuousFunctors.{w} T T).ι.app _ x = homVertexEquiv T T f from rfl,
    PresentableTensorProductSanity.app_pre_vertex] at hx
  rw [show (cocontinuousFunctors.{w} T T).ι.app _ y = homVertexEquiv T T g from rfl,
    PresentableTensorProductSanity.app_pre_vertex] at hy
  have hm : VertexIso _ ((biCocontinuousFunctors.{w} C D T).ι.app _ (R.app _ x))
      ((biCocontinuousFunctors.{w} C D T).ι.app _ (R.app _ y)) := by
    rw [hx, hy]
    exact h
  obtain ⟨m⟩ : VertexIso _ (R.app _ x) (R.app _ y) := vertexIso_fullSubcomplex hm
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ x
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ y
  obtain ⟨k⟩ : VertexIso _ ((cocontinuousFunctors.{w} T T).ι.app _ x)
      ((cocontinuousFunctors.{w} T T).ι.app _ y) :=
    ⟨(hoFunctor.map (cocontinuousFunctors.{w} T T).ι).toFunctor.mapIso
      (i ≪≫ (hoFunctor.map G).toFunctor.mapIso m ≪≫ j.symm)⟩
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ⟨k⟩

/-- The universal property on objects: a functor to a presentable stable category that preserves
colimits in each variable factors through the exterior product. -/
theorem exists_factor [Quasicategory C] [Quasicategory D] {P : C ⊗ D ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {E : SSet.{u}} [Quasicategory E] (hE : IsPresentable.{w} E)
    (hs : IsStableCategory E) {F : C ⊗ D ⟶ E} (hF : PreservesColimitsInEachVariable.{w} F) :
    ∃ g : T ⟶ E, PreservesSmallColimits.{w} g ∧ AreNaturallyEquivalent (P ≫ g) F := by
  obtain ⟨R, hR, hqX, hqY, G, -, h₂⟩ := hP.2.2.2 E inferInstance hE hs
  let v : (biCocontinuousFunctors.{w} C D E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E F, (PresentableTensorProductSanity.mem_biCocontinuousFunctors_iff F).2 hF⟩
  obtain ⟨g, hg⟩ := (homVertexEquiv T E).surjective (G.app _ v).1
  refine ⟨g, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff g).1
    (hg.symm ▸ (G.app _ v).2), ?_⟩
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₂ v
  obtain ⟨k⟩ : VertexIso _ ((biCocontinuousFunctors.{w} C D E).ι.app _ ((G ≫ R).app _ v))
      ((biCocontinuousFunctors.{w} C D E).ι.app _ v) :=
    ⟨(hoFunctor.map (biCocontinuousFunctors.{w} C D E).ι).toFunctor.mapIso i⟩
  have e : (biCocontinuousFunctors.{w} C D E).ι.app _ ((G ≫ R).app _ v) =
      homVertexEquiv _ E (P ≫ g) := by
    refine (ConcreteCategory.congr_hom (congr_app hR _) (G.app _ v)).trans ?_
    exact (congrArg _ hg.symm).trans (PresentableTensorProductSanity.app_pre_vertex P g)
  rw [e] at k
  have : Quasicategory (C ⊗ D : SSet.{u}) := quasicategory_tensorObj C D
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ⟨k⟩

/-- **Tensor products are unique.**  Two tensor products of the same pair are equivalent by a
colimit-preserving functor that respects the exterior products. -/
theorem exists_isEquivalence_of_isStableTensorProduct [Quasicategory C] [Quasicategory D]
    {T' : SSet.{u}} {P : C ⊗ D ⟶ T} {P' : C ⊗ D ⟶ T'} (hP : IsStableTensorProduct.{w} P)
    (hP' : IsStableTensorProduct.{w} P') :
    ∃ f : T ⟶ T', PreservesSmallColimits.{w} f ∧ IsEquivalence f ∧
      AreNaturallyEquivalent (P ≫ f) P' := by
  obtain ⟨hT, hTp⟩ := hP.1
  obtain ⟨hT', hTp'⟩ := hP'.1
  have : Quasicategory (C ⊗ D : SSet.{u}) := quasicategory_tensorObj C D
  obtain ⟨f, hf, ef⟩ := exists_factor hP hTp' hP'.2.1 hP'.2.2.1
  obtain ⟨g, hg, eg⟩ := exists_factor hP' hTp hP.2.1 hP.2.2.1
  have back : ∀ {S : SSet.{u}} [Quasicategory S] {Q : C ⊗ D ⟶ S}, IsStableTensorProduct.{w} Q →
      ∀ {h : S ⟶ S}, PreservesSmallColimits.{w} h → AreNaturallyEquivalent (Q ≫ h) Q →
        AreNaturallyEquivalent h (𝟙 S) := fun hQ h hh e =>
    areNaturallyEquivalent_of_natEquiv_comp hQ hh (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc)
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
        (by rwa [Category.comp_id]))
  refine ⟨f, hf, ⟨hT, hT', g, (back hP ?_ ?_).symm, back hP' ?_ ?_⟩, ef⟩
  · exact PresentableTensorProductSanity.preservesSmallColimits_comp hf hg
  · simpa only [Category.assoc] using (ef.comp_right g).trans eg
  · exact PresentableTensorProductSanity.preservesSmallColimits_comp hg hf
  · simpa only [Category.assoc] using (eg.comp_right f).trans ef

/-- Exchanging the variables keeps the preservation of colimits in each of them. -/
theorem preservesColimitsInEachVariable_braiding_iff {E : SSet.{u}} {F : C ⊗ D ⟶ E} :
    PreservesColimitsInEachVariable.{w} ((β_ D C).hom ≫ F) ↔
      PreservesColimitsInEachVariable.{w} F := by
  refine and_comm.trans (and_congr (forall_congr' fun y => ?_) (forall_congr' fun x => ?_))
  · rw [← Category.assoc, lift_braiding_hom]
  · rw [← Category.assoc, lift_braiding_hom]

/-- **The tensor product is commutative**: with the variables exchanged, an exterior product of `C`
and `D` is one of `D` and `C`. -/
theorem isStableTensorProduct_braiding {P : C ⊗ D ⟶ T} (hP : IsStableTensorProduct.{w} P) :
    IsStableTensorProduct.{w} ((β_ D C).hom ≫ P) := by
  refine ⟨hP.1, hP.2.1, preservesColimitsInEachVariable_braiding_iff.2 hP.2.2.1,
    fun E hE hEp hEs => ?_⟩
  obtain ⟨R, hR, hRe⟩ := hP.2.2.2 E hE hEp hEs
  let i : (ihom (C ⊗ D)).obj E ≅ (ihom (D ⊗ C)).obj E :=
    (MonoidalClosed.internalHom.mapIso (β_ D C).op).app E
  obtain ⟨e, he⟩ : ∃ e : (biCocontinuousFunctors.{w} C D E : SSet.{u}) ≅
      biCocontinuousFunctors.{w} D C E, e.hom ≫ (biCocontinuousFunctors.{w} D C E).ι =
        (biCocontinuousFunctors.{w} C D E).ι ≫ i.hom :=
    exists_iso_fullSubcomplex i fun x => by
      have hi : (homVertexEquiv (D ⊗ C) E).symm (i.hom.app _ x) =
          (β_ D C).hom ≫ (homVertexEquiv (C ⊗ D) E).symm x :=
        SSet.homOfVertex_pre_app_vertex _ _
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hi]
      exact preservesColimitsInEachVariable_braiding_iff.symm
  have : Quasicategory (biCocontinuousFunctors.{w} C D E : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory (biCocontinuousFunctors.{w} D C E : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  refine ⟨R ≫ e.hom, ?_, hRe.comp (isEquivalence_of_isIso_map e.hom)⟩
  rw [Category.assoc, he, reassoc_of% hR, MonoidalClosed.pre_map]
  rfl

/-- **Spectra are the unit.**  Let evaluation at `S` be an equivalence from the colimit-preserving
functors `U ⟶ E` to `E` for every presentable stable `E`, as for spectra and the sphere.  Then the
action `a` of `U` on a presentable stable `C` with `a (S, -)` the identity exhibits `C` as the
tensor product of `U` and `C`. -/
theorem isStableTensorProduct_of_isUnitConstraint {U : SSet.{u}} [Quasicategory C] {S : U _⦋0⦌}
    {a : U ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C} (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : IsUnitConstraint S a η) (hC : IsPresentable.{w} C) (hCs : IsStableCategory C)
    (hU : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ evalAt E S)) :
    IsStableTensorProduct.{w} a :=
  isStableTensorProduct_of_unit ha ⟨η, hη⟩ hC hCs hU

/-! ### Nonzero tensor products -/

/-- A map naturally equivalent to one with an initial value has an initial value there. -/
theorem isHomInitial_of_areNaturallyEquivalent {K T : SSet.{u}} [Quasicategory T] {f g : K ⟶ T}
    (h : AreNaturallyEquivalent f g) {x : K _⦋0⦌} (hx : IsHomInitial T (f.app _ x)) :
    IsHomInitial T (g.app _ x) := by
  obtain ⟨W, W₀, W₁, hW⟩ := h
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (e := MapEdge.component W W₀ W₁ x)
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ W))) rfl (hW x))
  exact ((isStronglyInitial_of_isHomInitial hx).of_invStruct I).isHomInitial

/-- **Tensor products are not zero.**  Let `C` be a presentable stable infinity-category that is
not zero and has a symmetric monoidal structure whose tensor product preserves colimits in each
variable.  If `P` exhibits a tensor product of `C` with itself, some exterior product is not
zero. -/
theorem exists_not_isHomInitial_app {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablyStableSymmetricMonoidal.{w}) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : ¬ IsHomInitial _ x) {T : SSet.{u}}
    {P : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ T}
    (hP : IsStableTensorProduct.{w} P) : ∃ z, ¬ IsHomInitial T (P.app _ z) := by
  by_contra! h
  obtain ⟨⟨_, hCp⟩, hCt⟩ := hC.1
  obtain ⟨_, -⟩ := hP.1
  obtain ⟨t, ht⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨g, hg, hgt⟩ := exists_factor hP hCp hC.2 (hCt t ht)
  obtain ⟨e, he⟩ := C.exists_unit_object
  refine hx (isHomInitial_of_areNaturallyEquivalent
    (FoundationalLemmas.areNaturallyEquivalent_const_tensor ht he) (x := x) ?_)
  have key := isHomInitial_of_areNaturallyEquivalent hgt (x := (e, x))
    (isHomInitial_app_of_preservesSmallColimits hg (h (e, x)))
  exact (congrArg (fun a => IsHomInitial _ (t.app _ (a, x))) (SSet.const_app_vertex e x)).mpr key

/-- The zero functor exhibits no tensor product of a nonzero `C` with itself. -/
theorem not_isStableTensorProduct_const {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablyStableSymmetricMonoidal.{w}) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : ¬ IsHomInitial _ x) {T : SSet.{u}} {z : T _⦋0⦌} (hz : IsHomInitial T z) :
    ¬ IsStableTensorProduct.{w} (SSet.const z :
      (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ T) := fun hP => by
  obtain ⟨y, hy⟩ := exists_not_isHomInitial_app hC hx hP
  exact hy ((congrArg (IsHomInitial T) (SSet.const_app_vertex z y)).mpr hz)

open DerivedGeometry in
/-- **Quasi-coherent sheaves on a point.**  For a nonzero ring `k` let `P` exhibit a tensor product
of the quasi-coherent sheaves on `Spec k`, the derived infinity-category of `k`, with itself.  Then
some exterior product is not zero. -/
theorem exists_not_isHomInitial_sheaves (k : Type u) [CommRing k] [Nontrivial k] {T : SSet.{u + 1}}
    {P : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ⊗
      (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ⟶ T}
    (hP : IsStableTensorProduct.{u} P) : ∃ z, ¬ IsHomInitial T (P.app _ z) := by
  obtain ⟨h, hC⟩ := FurtherTheory.exists_isPresentablyStableSymmetricMonoidal_qc_point k
  obtain ⟨x, -, hx⟩ := DerivedGeometry.FurtherTheory.exists_not_isDualisable_point k
  by_contra! hz
  have hall : ∀ y : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) _⦋0⦌, IsHomInitial _ y := by
    by_contra! hy
    obtain ⟨y, hy⟩ := hy
    obtain ⟨z, hz'⟩ := exists_not_isHomInitial_app hC hy hP
    exact hz' (hz z)
  let C : SymmetricMonoidalInfinityCategory := ⟨_, _, h⟩
  obtain ⟨e, he⟩ := C.exists_unit_object
  obtain ⟨⟨_, -⟩, -⟩ := hC.1
  obtain ⟨f⟩ := (hall e).nonempty_edge x
  obtain ⟨g⟩ := (hall x).nonempty_edge e
  have hs (a b) := subsingleton_hom_of_isHomInitial (hall a) b
  exact hx (Operators.isDualisable_of_iso (C := C)
    ⟨Truncated.HomotopyCategory.homMk g.toTruncated, Truncated.HomotopyCategory.homMk f.toTruncated,
      (hs _ _).elim _ _, (hs _ _).elim _ _⟩ (Operators.isDualisable_of_isUnitObject he))

/-! ### Tensor products with the zero category -/

/-- The nerve of an inhabited indiscrete category is contractible. -/
theorem trivialFibrations_toUnit_indiscrete {S : Type u} (s : S) :
    trivialFibrations (toUnit (nerve (Codiscrete S))) := by
  rw [trivialFibrations]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {σ τ} _ => ?_⟩
  classical
  let φ : B _⦋0⦌ → S := fun b => if h : ∃ a, i.app _ a = b then ((σ.app _ h.choose).obj 0).as else s
  refine ⟨⟨⟨SSet.ChaoticNerve.ofVertices φ, ?_, toUnit_unique _ _⟩⟩⟩
  refine (SSet.ChaoticNerve.isChaotic_chaotic S).hom_ext fun a => ?_
  change (SSet.ChaoticNerve.ofVertices φ).app _ (i.app _ a) = σ.app _ a
  rw [SSet.ChaoticNerve.ofVertices_app_zero]
  have h : ∃ a', i.app _ a' = i.app _ a := ⟨a, rfl⟩
  have ha : h.choose = a :=
    (mono_iff_injective (i.app _)).1 inferInstance h.choose_spec
  simp only [φ, dif_pos h, ha]
  exact nerveEquiv.injective rfl

/-- Every object of an indiscrete category is initial. -/
theorem isHomInitial_indiscrete {S : Type u} (x : (nerve (Codiscrete S)) _⦋0⦌) :
    IsHomInitial (nerve (Codiscrete S)) x :=
  (SSet.ChaoticNerve.h_zero _ (SSet.ChaoticNerve.isChaotic_chaotic S) x).1

/-- The zero infinity-category, in any number of isomorphic copies of its object, is a tensor
product of two preorders: all functors out of them into stable infinity-categories are zero. -/
theorem isStableTensorProduct_indiscrete {P Q : Type u} [Preorder P] [Preorder Q] {S : Type u}
    (s : S) :
    IsStableTensorProduct.{w}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk s)) :
        nerve P ⊗ nerve Q ⟶ nerve (Codiscrete S)) := by
  have hf : PreservesColimitsInEachVariable.{w}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk s)) :
        nerve P ⊗ nerve Q ⟶ nerve (Codiscrete S)) :=
    ⟨fun y => by
      erw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (isHomInitial_indiscrete _),
    fun x => by
      erw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (isHomInitial_indiscrete _)⟩
  exact ⟨⟨inferInstance, PresentableCategorySanity.isPresentable_of_contractible
      (trivialFibrations_toUnit_indiscrete s)⟩,
    SSet.ChaoticNerve.isStableCategory_chaotic' s, hf, fun E _ _ hE =>
      exists_restriction_of_preorder hf hE fun g hg x =>
        isHomInitial_app_of_preservesSmallColimits hg (isHomInitial_indiscrete x)⟩

/-- **The tensor product of the zero category with itself is the zero category.** -/
theorem isStableTensorProduct_zero :
    IsStableTensorProduct.{w}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk PUnit.unit)) :
        nerve PUnit.{u + 1} ⊗ nerve PUnit.{u + 1} ⟶ nerve (Codiscrete PUnit.{u + 1})) :=
  isStableTensorProduct_indiscrete _

/-- **Stable targets only.**  The zero category receives the universal functor out of two copies
of the truth values among stable infinity-categories. -/
theorem isStableTensorProduct_truth_zero :
    IsStableTensorProduct.{1}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk PUnit.unit)) :
        nerve Bool ⊗ nerve Bool ⟶ nerve (Codiscrete PUnit.{1})) :=
  isStableTensorProduct_indiscrete _

/-- **Equivalent models count.**  Two isomorphic zero objects serve as well as one. -/
theorem isStableTensorProduct_truth_two_zeros :
    IsStableTensorProduct.{1}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk true)) :
        nerve Bool ⊗ nerve Bool ⟶ nerve (Codiscrete Bool)) :=
  isStableTensorProduct_indiscrete _

/-- **Tensoring with the zero category.**  For every infinity-category `D`, in particular every
presentable stable one, the zero category is the tensor product of itself and `D`. -/
theorem isStableTensorProduct_zero_left (D : SSet.{u}) :
    IsStableTensorProduct.{w}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk PUnit.unit)) :
        nerve (Codiscrete PUnit.{u + 1}) ⊗ D ⟶ nerve (Codiscrete PUnit.{u + 1})) := by
  have hf : PreservesColimitsInEachVariable.{w}
      (SSet.const (nerveEquiv.symm (Codiscrete.mk PUnit.unit)) :
        nerve (Codiscrete PUnit.{u + 1}) ⊗ D ⟶ nerve (Codiscrete PUnit.{u + 1})) :=
    ⟨fun y => by
      erw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (isHomInitial_indiscrete _),
    fun x => by
      erw [comp_const]
      exact preservesSmallColimits_const_of_isHomInitial (isHomInitial_indiscrete _)⟩
  have hzero : ∀ {E : SSet.{u}} [Quasicategory E] (g : nerve (Codiscrete PUnit.{u + 1}) ⟶ E),
      PreservesSmallColimits.{w} g → ∀ x, IsHomInitial E (g.app _ x) :=
    fun g hg x => isHomInitial_app_of_preservesSmallColimits hg (isHomInitial_indiscrete x)
  exact ⟨⟨inferInstance, PresentableCategorySanity.isPresentable_of_contractible
      (trivialFibrations_toUnit_indiscrete PUnit.unit)⟩,
    SSet.ChaoticNerve.isStableCategory_chaotic' PUnit.unit, hf, fun E _ _ hE =>
      exists_restriction_of_forall_isHomInitial hf hE hzero hzero⟩

/-- **Nothing else is the tensor product with the zero category.**  If a constant functor at an
initial object exhibits `T` as a tensor product of the zero category and some `D`, every object
of `T` is initial: no presentable stable infinity-category with a nonzero object is one. -/
theorem isHomInitial_of_isStableTensorProduct_zero_left {D T : SSet.{u}} {z : T _⦋0⦌}
    (hz : IsHomInitial T z)
    (hP : IsStableTensorProduct.{w}
      (SSet.const z : nerve (Codiscrete PUnit.{u + 1}) ⊗ D ⟶ T)) (x : T _⦋0⦌) :
    IsHomInitial T x := by
  obtain ⟨hT, -⟩ := hP.1
  refine isHomInitial_of_areNaturallyEquivalent (f := SSet.const z) (g := 𝟙 T)
    (areNaturallyEquivalent_of_comp_eq hP (preservesSmallColimits_const_of_isHomInitial hz)
      (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) (by rw [comp_const, Category.comp_id]))
    ((congrArg (IsHomInitial T) (SSet.const_app_vertex z x)).mpr hz)

open FurtherTheory.DerivedInfinityCategory in
/-- **Functors factor uniquely.**  The derived infinity-category of a nonzero ring is no tensor
product of the zero category and some `D`: every functor of two variables factors through it, but
not in one way. -/
theorem not_isStableTensorProduct_derived (R : Type u) [Ring R] [Nontrivial R] (D : SSet.{u + 1})
    {z : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌} (hz : IsHomInitial _ z) :
    ¬ IsStableTensorProduct.{u} (SSet.const z :
      nerve (Codiscrete PUnit.{u + 2}) ⊗ D ⟶ derivedInfinityCategory (ModuleCat.{u} R)) :=
  fun h => by
    obtain ⟨x, hx⟩ := FurtherNotions.StableExample.exists_not_isHomInitial_derived R
    exact hx (isHomInitial_of_isStableTensorProduct_zero_left hz h x)

/-- The truth values have no zero object. -/
theorem not_isStableCategory_truth : ¬ IsStableCategory (nerve Bool) := fun h => by
  obtain ⟨z, hz⟩ := h.exists_zero
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have := (isZeroVertex_nerve_iff_isZero x).1 hz
  exact absurd (leOfHom (this.from_ true ≫ this.to_ false)) (by decide)

/-- **Not a tensor product.**  The truth values receive nothing from two empty categories and all
functors out of them that preserve colimits to stable categories are zero, but they are not
stable. -/
theorem not_isStableTensorProduct_empty_truth
    (f : nerve PEmpty.{1} ⊗ nerve PEmpty.{1} ⟶ nerve Bool) :
    ¬ IsStableTensorProduct.{1} f :=
  fun h => not_isStableCategory_truth h.2.1

end InfinityCat.StableTensorProductSanity
