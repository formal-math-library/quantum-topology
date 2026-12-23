import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.FibreProductPushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SliceAffine
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.PointwisePushforward
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# Pushforward from fibre products of perfect stacks, over any commutative ring

Let quasi-coherent sheaves be, compatibly with pullback, those of a family of modules over
animated algebras, and let `f : X ⟶ Y` be a map of perfect stacks.  Then pushforward from the path
replacement of `f` to the affine slices over `Y` is pointwise and preserves small colimits, so
for `π : Z ⟶ Y` a left fibration on points pullback to the fibre product has a right adjoint that
preserves small colimits and stays zero on the slices (Ben-Zvi, Francis and Nadler,
Proposition 3.10 and proof of Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.perfect_descendedSheaves`
* `DerivedGeometry.Prestack.exists_qcPushforward_slice_fst_of_perfect`: to a slice.
* `DerivedGeometry.Prestack.exists_qcPushforward_fst_of_perfect`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {M : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}}
  (D : ∀ Y : Prestack k,
    (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
  (hD : ∀ Y : Prestack k,
    IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hDs : ∀ Y : Prestack k,
    IsSymMonFunctor (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hnat : ∀ {X Y : Prestack k} (f : X ⟶ Y),
    D Y ≫ qcPullback f = FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X)
  (hp : FamilySheaves.IsModuleFamily q₂)

include hq hD hDs in
/-- **Perfection passes to the descended sheaves.** -/
theorem perfect_descendedSheaves {W : Prestack k} (hW : IsPerfectQC W) :
    InfinityCat.IsCompactlyGenerated.{u}
        (underlyingSSet (FamilySheaves.sheaves hp.family W.proj)) ∧
      ∀ x : (underlying (FamilySheaves.sheaves hp.family W.proj).proj : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x →
          InfinityCat.IsDualisable (FamilySheaves.sheaves hp.family W.proj).proj x := by
  have := (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  have he := (hD W).isEquivalence_underlyingMap
  exact ⟨⟨(underlyingQCat (FamilySheaves.sheaves hp.family W.proj)).property,
    (he.isPresentableRelativeTo_iff _).2 hW.compact.1.2⟩, fun x hx =>
      Operators.isDualisable_of_isEquivalence_underlyingMap
        (C := FamilySheaves.sheaves hp.family W.proj) (D := qcMonoidal hq W) (hDs W) he
        ((hW.compact.2 _).1 ((he.isCardinalCompact_iff ℵ₀ x).2 hx))⟩

include hq hD hnat in
/-- Right adjoints of pullback that preserve small colimits pass to the descended sheaves. -/
theorem exists_descendedPushforward {A B : Prestack k} (q : A ⟶ B)
    {G : underlyingQCat (qcMonoidal hq A) ⟶ underlyingQCat (qcMonoidal hq B)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    ∃ (G' : underlyingQCat (FamilySheaves.sheaves hp.family A.proj) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family B.proj))
      (_ : InfinityCat.Adjunction
        (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)) G'),
      SSet.PreservesSmallColimits.{u} G'.hom := by
  have := fun W : Prestack k => (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := fun W : Prestack k =>
    (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  have := fun W : Prestack k => (underlyingQCat (qcMonoidal hq W)).property
  have := fun W : Prestack k =>
    (underlyingQCat (FamilySheaves.sheaves hp.family W.proj)).property
  let E := fun W : Prestack k => (ObjectProperty.homMk (InfinityCat.underlyingMap (D W) (hD W).1) :
    underlyingQCat (FamilySheaves.sheaves hp.family W.proj) ⟶ underlyingQCat (qcMonoidal hq W))
  have hE : ∀ W, InfinityCat.IsEquivalence (E W).hom := fun W =>
    (hD W).isEquivalence_underlyingMap
  have e : (E B).hom ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom =
      (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
        (E A).hom := underlyingMap_descended_comp_qcPullback D hD hnat hp q
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square
    (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)) adj
    (hE B) (hE A) (e ▸ areNaturallyEquivalent_refl _)
  refine ⟨G', adj', ?_⟩
  obtain ⟨-, -, Ψ, h₁, h₂⟩ := id (hE B)
  have hΨ : InfinityCat.IsEquivalence Ψ :=
    ⟨(underlyingQCat (qcMonoidal hq B)).property,
      (underlyingQCat (FamilySheaves.sheaves hp.family B.proj)).property, (E B).hom, h₂.symm,
      h₁.symm⟩
  have h : AreNaturallyEquivalent ((E A).hom ≫ G.hom ≫ Ψ) G'.hom := by
    have h₃ := hG'.comp_right Ψ
    simp only [Category.assoc] at h₃
    refine h₃.symm.trans ?_
    simpa only [Category.comp_id] using (h₁.comp_left G'.hom).symm
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun T hT => hp.hasColimitsOfShape_sheaves B.proj hT)
    (PresentableObj.preservesSmallColimits_comp (hE A).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hG hΨ.preservesSmallColimits)) h

variable (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {X Y Z : Prestack k} (f : X ⟶ Y) (π : Z ⟶ Y)

include hq hD hDs hnat hp hmod in
/-- Pushforward from a fibre product of perfect stacks to an affine slice is pointwise and
preserves small colimits. -/
theorem exists_descendedPushforward_slice (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hπ : SSet.leftFibrations (Hom.points π)) (z : Z.points _⦋0⦌) :
    FamilySheaves.HasPointwisePushforward q₂ (pointSlice Z z).proj
        (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) ∧
      ∃ (G' : underlyingQCat (FamilySheaves.sheaves hp.family
            (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f) ≫
              (pointSlice Z z).proj)) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj))
        (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) rfl) G'),
        SSet.PreservesSmallColimits.{u} G'.hom := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base Z
  have hT : ∀ (V : Prestack k) (T), (qcMonoidal hq V).IsTensorProduct T →
      PreservesColimitsInEachVariable.{u} T := fun V T hT' => by
    obtain ⟨hst, hco, -⟩ := qc_stable_cocomplete hq V
    have : Quasicategory (underlying (qcMonoidal hq V).proj : SSet.{u + 1}) := hst.quasicategory
    exact (qcMonoidal hq V).preservesColimitsInEachVariable_of_compatible hco
      (fun K hK => isCompatibleWithColimitsOfShape_qcProj hq hmod V K hK) hT'
  have hP := isPerfectQC_pathReplacement hq hT f hX hY.1
  obtain ⟨G₀, adj₀, hG₀, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj f) hP hY
  -- the path replacement, over the parameters of `Y`
  have key : ∀ (w : (pathReplacement f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (pathReplacement.proj f) ≫ Y.proj = w),
      InfinityCat.IsCompactlyGenerated.{u} (underlyingSSet (FamilySheaves.sheaves hp.family w)) →
      (∀ x : (underlying (FamilySheaves.sheaves hp.family w).proj : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x →
          InfinityCat.IsDualisable (FamilySheaves.sheaves hp.family w).proj x) →
      (∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family Y.proj))
        (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (pathReplacement.proj f)) hw) G), SSet.PreservesSmallColimits.{u} G.hom) →
      ∀ (v : (pointSlice Z z).points ⟶ animatedAlgebras k),
        Hom.points (pointSlice.toBase Z z ≫ π) ≫ Y.proj = v →
          FamilySheaves.HasPointwisePushforward q₂ v
              (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) ∧
            ∃ (G' : underlyingQCat (FamilySheaves.sheaves hp.family
                  (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f) ≫ v)) ⟶
                underlyingQCat (FamilySheaves.sheaves hp.family v))
              (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
                (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) rfl) G'),
              SSet.PreservesSmallColimits.{u} G'.hom := by
    rintro _ rfl hL hLd ⟨G, adj, hG⟩ _ rfl
    obtain ⟨hu, hua, -, -⟩ := isAffineMorphism_points_slice_and_baseChange f hY.1 π z hπ
    have hsq := isPullback_points_toPathReplacement (pointSlice.toBase Z z ≫ π) f
    have hz := pathReplacement.leftFibrations_points f
    have hc := HomInitial.isStronglyInitial_identity z
    have := hu.innerFibration
    have : Quasicategory (pointSlice Z z).points :=
      quasicategory_of_innerFibration (Hom.points (pointSlice.toBase Z z ≫ π))
    refine ⟨hp.hasPointwisePushforward_slice (animatedAlgebras.hasPushouts k) Y.property hz hL hLd
      adj hG hsq hu hua hc, ?_⟩
    obtain ⟨Gf, ⟨adjf⟩⟩ :=
      hp.exists_adjunction_localPushforward Y.property hsq hz hu hua hc hL
    exact ⟨Gf, adjf,
      hp.preservesSmallColimits_localPushforward Y.property hsq hz hu hua adj hG adjf⟩
  obtain ⟨hL, hLd⟩ := perfect_descendedSheaves hq D hD hDs hp hP
  exact key _ (Hom.points_proj _) hL hLd (exists_descendedPushforward hq D hD hnat hp _ adj₀ hG₀) _
    (Hom.points_proj _)

include hq hD hDs hnat hp hmod in
/-- Pullback from an affine slice to its fibre product with a map of perfect stacks has a right
adjoint. -/
theorem exists_qcPushforward_slice_fst_of_perfect (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hπ : SSet.leftFibrations (Hom.points π)) (z : Z.points _⦋0⦌) :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z ≫ π) f)) ⟶
        underlyingQCat (qcMonoidal hq (pointSlice Z z)))
      (_ : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f))) G),
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨-, G', adj', hG'⟩ :=
    exists_descendedPushforward_slice hq D hD hDs hnat hp hmod f π hX hY hπ z
  have key : ∀ (w : (fibreProduct (pointSlice.toBase Z z ≫ π) f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f) ≫
        (pointSlice Z z).proj = w),
      ∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj))
        (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) hw) G),
        SSet.PreservesSmallColimits.{u} G.hom := by
    rintro _ rfl
    exact ⟨G', adj', hG'⟩
  obtain ⟨G₁, adj₁, hG₁⟩ := key _ (Hom.points_proj _)
  obtain ⟨G, adj, hc, -⟩ := exists_qcPushforward_of_descended hq hp.family D hD hnat _ adj₁
  exact ⟨G, adj, hc hG₁⟩

include hq hD hDs hnat hp hmod in
/-- **Pushforward from a fibre product of perfect stacks** to the source of a left fibration
preserves small colimits and stays zero on the slices. -/
theorem exists_qcPushforward_fst_of_perfect (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hπ : SSet.leftFibrations (Hom.points π)) :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcMonoidal hq Z))
      (_ : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        ∀ (z : Z.points _⦋0⦌)
          {G' : underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z ≫ π) f)) ⟶
            underlyingQCat (qcMonoidal hq (pointSlice Z z))}
          (_ : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f))) G'),
          ∀ s, IsZeroVertex (underlyingSSet (qcMonoidal hq Z)) (G.hom.app _ s) →
            IsZeroVertex (underlyingSSet (qcMonoidal hq (pointSlice Z z))) (G'.hom.app _
              ((InfinityCat.underlyingMap (qcPullback (fibreProduct.mapLeft (g := f)
                (pointSlice.toBase Z z)
                (rfl : pointSlice.toBase Z z ≫ π = pointSlice.toBase Z z ≫ π)))
                  (qcPullback_proj _)).app _ s)) :=
  exists_qcPushforward_fst_of_slices hq D hD hnat hp f π
    (exists_descendedPushforward_slice hq D hD hDs hnat hp hmod f π hX hY hπ)

end DerivedGeometry.Prestack
