import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectPushforward
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.SquareBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeAcrossEquivalences

/-!
# Base change along any map for perfect stacks, over any commutative ring

Let quasi-coherent sheaves be, compatibly with pullback, those of a family of modules over
animated algebras, and let `f : X ⟶ Y` be a map of perfect stacks.  Pushforward from the path
replacement of `f` is pointwise, so it commutes with pullback along every `g : Z ⟶ Y`
(Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.hasPointwisePushforward_pathReplacement`
* `DerivedGeometry.Prestack.isExchangeEquivalence_qc_toPathReplacement`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Forgetting the path and its start is a trivial fibration on points. -/
theorem pathReplacement.trivialFibrations_points_snd {Y Z : Prestack k} (g : Z ⟶ Y) :
    trivialFibrations (Hom.points (fibreProduct.snd (𝟙 Y) g)) :=
  InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom Y.property

variable [Quasicategory (animatedAlgebras k)]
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
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {X Y Z : Prestack k} (f : X ⟶ Y) (g : Z ⟶ Y)

include hq hD hDs hnat hp hmod in
/-- **Pushforward from the path replacement of a map of perfect stacks is pointwise.** -/
theorem hasPointwisePushforward_pathReplacement (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    FamilySheaves.HasPointwisePushforward q₂ Y.proj (Hom.points (pathReplacement.proj f)) := by
  have := pointSlice.quasicategory_base Y
  have hP := isPerfectQC_pathReplacement hq (preservesColimitsInEachVariable_qc hq hmod) f hX hY.1
  obtain ⟨G₀, adj₀, hG₀, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj f) hP hY
  obtain ⟨hL, hLd⟩ := perfect_descendedSheaves hq D hD hDs hp hP
  obtain ⟨hK, hKd⟩ := perfect_descendedSheaves hq D hD hDs hp hY
  obtain ⟨G, adj, hG⟩ := exists_descendedPushforward hq D hD hnat hp _ adj₀ hG₀
  have key : ∀ (w : (pathReplacement f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (pathReplacement.proj f) ≫ Y.proj = w)
      {G : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family Y.proj)},
      InfinityCat.IsCompactlyGenerated.{u} (underlyingSSet (FamilySheaves.sheaves hp.family w)) →
      (∀ x : (underlying (FamilySheaves.sheaves hp.family w).proj : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x →
          InfinityCat.IsDualisable (FamilySheaves.sheaves hp.family w).proj x) →
      InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
        (Hom.points (pathReplacement.proj f)) hw) G →
      SSet.PreservesSmallColimits.{u} G.hom →
        FamilySheaves.HasPointwisePushforward q₂ Y.proj
          (Hom.points (pathReplacement.proj f)) := by
    rintro _ rfl G hL hLd adj hG
    exact hp.hasPointwisePushforward_of_perfect Y.property
      (pathReplacement.leftFibrations_points f) hL hLd adj hG hK hKd
      (isAffineMorphism_forget_of_hasAffineDiagonal Y.property hY.1
        animatedAlgebras.exists_isStronglyInitial_slices)
  exact key _ (Hom.points_proj _) hL hLd adj hG

include hp in
/-- Base change of descended sheaves along any map, from pointwise pushforward. -/
theorem isExchangeEquivalence_descended_toPathReplacement
    (hext : FamilySheaves.HasPointwisePushforward q₂ Y.proj (Hom.points (pathReplacement.proj f)))
    {Gp : underlyingQCat (FamilySheaves.sheaves hp.family (pathReplacement f).proj) ⟶
      underlyingQCat (FamilySheaves.sheaves hp.family Y.proj)}
    (adjp : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
      (Hom.points (pathReplacement.proj f)) (Hom.points_proj _)) Gp)
    {Gb : underlyingQCat (FamilySheaves.sheaves hp.family (fibreProduct g f).proj) ⟶
      underlyingQCat (FamilySheaves.sheaves hp.family Z.proj)}
    (adjb : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
      (Hom.points (fibreProduct.fst g f)) (Hom.points_proj _)) Gb) :
    IsExchangeEquivalence adjp adjb
      (FamilySheaves.pullbackFunctor hp.family (Hom.points g) (Hom.points_proj g))
      (FamilySheaves.pullbackFunctor hp.family (Hom.points (fibreProduct.toPathReplacement g f))
        (Hom.points_proj _))
      (fst _ Δ[1] ≫ (FamilySheaves.pullbackFunctor hp.family (Hom.points g) (Hom.points_proj g) ≫
        FamilySheaves.pullbackFunctor hp.family (Hom.points (fibreProduct.fst g f))
          (Hom.points_proj _)).hom) := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pathReplacement g)
  have hW := isPullback_points_toPathReplacement (pathReplacement.proj g) f
  have hW₀ := isPullback_points_toPathReplacement g f
  have hg : Hom.points (pathReplacement.incl g) ≫ Hom.points (pathReplacement.proj g) =
      Hom.points g := congrArg Hom.points (pathReplacement.incl_proj g)
  let j := hW.lift (Hom.points (fibreProduct.toPathReplacement g f))
    (Hom.points (fibreProduct.fst g f) ≫ Hom.points (pathReplacement.incl g))
    (by rw [Category.assoc, hg, hW₀.w])
  have hj₂ : j ≫ Hom.points (fibreProduct.toPathReplacement (pathReplacement.proj g) f) =
      Hom.points (fibreProduct.toPathReplacement g f) := hW.lift_fst _ _ _
  have hj : IsPullback j (Hom.points (fibreProduct.fst g f))
      (Hom.points (fibreProduct.fst (pathReplacement.proj g) f))
      (Hom.points (pathReplacement.incl g)) := by
    refine IsPullback.of_right ?_ (hW.lift_snd _ _ _) hW
    rw [hj₂, hg]
    exact hW₀
  have key : ∀ (wL : (pathReplacement f).points ⟶ animatedAlgebras k)
      (hL : Hom.points (pathReplacement.proj f) ≫ Y.proj = wL)
      (wK : Z.points ⟶ animatedAlgebras k) (hK : Hom.points g ≫ Y.proj = wK)
      (w : (fibreProduct g f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (fibreProduct.fst g f) ≫ wK = w)
      (ha : Hom.points (fibreProduct.toPathReplacement g f) ≫ wL = w)
      {Gp : underlyingQCat (FamilySheaves.sheaves hp.family wL) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family Y.proj)}
      (adjp : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
        (Hom.points (pathReplacement.proj f)) hL) Gp)
      {Gb : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family wK)}
      (adjb : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
        (Hom.points (fibreProduct.fst g f)) hw) Gb),
      IsExchangeEquivalence adjp adjb
        (FamilySheaves.pullbackFunctor hp.family (Hom.points g) hK)
        (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.toPathReplacement g f)) ha)
        (fst _ Δ[1] ≫ (FamilySheaves.pullbackFunctor hp.family (Hom.points g) hK ≫
          FamilySheaves.pullbackFunctor hp.family (Hom.points (fibreProduct.fst g f)) hw).hom) := by
    rintro _ rfl _ rfl _ rfl ha Gp adjp Gb adjb
    exact FamilySheaves.isExchangeEquivalence_of_factor hp.family hext
      (pathReplacement.leftFibrations_points g) hW
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hW
        (pathReplacement.leftFibrations_points f))
      (pathReplacement.trivialFibrations_points_snd g)
      (congrArg Hom.points (pathReplacement.incl_snd g))
      (by rw [Hom.points_proj, Hom.points_proj, Hom.points_proj]) hj hg hj₂ hW₀.w adjp adjb
  exact key _ (Hom.points_proj _) _ (Hom.points_proj g) _ (Hom.points_proj _) (Hom.points_proj _)
    adjp adjb

include hq hD hDs hnat hp hmod in
/-- **Base change along any map**: pushforward from the path replacement of a map of perfect
stacks commutes with pullback along every map to the target. -/
theorem isExchangeEquivalence_qc_toPathReplacement (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    {Gp : underlyingQCat (qcMonoidal hq (pathReplacement f)) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjp : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj f))) Gp)
    {Gb : underlyingQCat (qcMonoidal hq (fibreProduct g f)) ⟶ underlyingQCat (qcMonoidal hq Z)}
    (adjb : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst g f))) Gb) :
    IsExchangeEquivalence adjp adjb
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq g))
      (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement g f)))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq g) ≫
        underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst g f))).hom) := by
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
  have hsq : ∀ {A B : Prestack k} (q : A ⟶ B),
      (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
          (E A).hom =
        (E B).hom ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom :=
    fun q => (underlyingMap_descended_comp_qcPullback D hD hnat hp q).symm
  have hsq' : ∀ {A B : Prestack k} (q : A ⟶ B), AreNaturallyEquivalent
      ((FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
        (E A).hom)
      ((E B).hom ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom) :=
      fun q => by
    rw [hsq q]
    exact areNaturallyEquivalent_refl _
  obtain ⟨Gp', ⟨adjp'⟩, -⟩ := exists_rightAdjoint_square
    (FamilySheaves.pullbackFunctor hp.family (Hom.points (pathReplacement.proj f))
      (Hom.points_proj _)) adjp (hE Y) (hE (pathReplacement f)) (hsq' (pathReplacement.proj f))
  obtain ⟨Gb', ⟨adjb'⟩, -⟩ := exists_rightAdjoint_square
    (FamilySheaves.pullbackFunctor hp.family (Hom.points (fibreProduct.fst g f))
      (Hom.points_proj _)) adjb (hE Z) (hE (fibreProduct g f)) (hsq' (fibreProduct.fst g f))
  have w₁ := underlyingFunctor_square
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj f))
    (isSymmetricMonoidalFunctor_qcPullback hq g)
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement g f))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst g f))
    (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj])
  have w₂ := underlyingFunctor_square
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family
      (Hom.points (pathReplacement.proj f)) (Hom.points_proj _))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family (Hom.points g) (Hom.points_proj g))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family
      (Hom.points (fibreProduct.toPathReplacement g f)) (Hom.points_proj _))
    (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family
      (Hom.points (fibreProduct.fst g f)) (Hom.points_proj _))
    (FamilySheaves.pullback_square (isPullback_points_toPathReplacement g f).w.symm)
  exact adjp'.isExchangeEquivalence_of_equivalences adjp (hE Y) (hE (pathReplacement f))
    adjb' adjb (hE Z) (hE (fibreProduct g f))
    (hsq (fibreProduct.fst g f)) (hsq g) (hsq (fibreProduct.toPathReplacement g f))
    (hsq (pathReplacement.proj f)) (congrArg (·.hom) w₁.symm) (congrArg (·.hom) w₂.symm)
    (isExchangeEquivalence_descended_toPathReplacement hp f g
      (hasPointwisePushforward_pathReplacement hq D hD hDs hnat hp hmod f hX hY) adjp' adjb')

end DerivedGeometry.Prestack
