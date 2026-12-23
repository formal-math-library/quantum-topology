/-
Schemes as finite colimits of affine schemes in Zariski sheaves.
-/
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ChartCover
import Canon.Lemmas.FurtherTheory.QuasiSmooth.SchemePointsSheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Schemes in Zariski sheaves

The points of the schemes over `k` are sheaves for the Zariski topology on algebras.  A scheme that
is quasi-compact and quasi-separated is the coequaliser of two maps of affine schemes, in these
sheaves.

## Main definitions

* `DerivedGeometry.pointSheaf k`: the sheaves of points of the schemes over `k`.

## Main results

* `DerivedGeometry.exists_isColimit_pointSheaf`: quasi-compact quasi-separated schemes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- **The sheaves of points** of the schemes over `k`, for the Zariski topology on algebras. -/
def pointSheaf : Over (Spec (CommRingCat.of k)) ⥤ Sheaf (zariskiTopology k) (Type (u + 1)) :=
  ObjectProperty.lift _ (Scheme.schemePoints (CommRingCat.of k) ⋙
    (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u} ⋙
      (Functor.whiskeringLeft _ _ _).obj (unopUnop _))
    FurtherTheory.QuasiSmooth.isSheaf_schemePoints

/-- Fibre products are taken on points. -/
instance : PreservesLimitsOfShape WalkingCospan (pointSheaf k) := by
  have h : PreservesLimitsOfShape WalkingCospan (pointSheaf k ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (algSpec (CommRingCat.of k)).rightOp) ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u} ⋙
          (Functor.whiskeringLeft _ _ _).obj (unopUnop _)))
  exact preservesLimitsOfShape_of_reflects_of_preserves (pointSheaf k) (sheafToPresheaf _ _)

variable {k}

/-- **A quasi-compact scheme is a quotient of an affine scheme** in Zariski sheaves. -/
theorem exists_epi_pointSheaf (X : Over (Spec (CommRingCat.of k))) [CompactSpace X.left] :
    ∃ (A : CommAlgCat.{u} k) (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X),
      Epi ((pointSheaf k).map p) := by
  let 𝒰 := X.left.affineCover.finiteSubcover
  have : IsAffine (∐ 𝒰.X) := inferInstance
  let U : Over (Spec (CommRingCat.of k)) := Over.mk (Sigma.desc 𝒰.f ≫ X.hom)
  obtain ⟨A, ⟨e⟩⟩ := (essImage_algSpec (G := U)).2 this
  let p : U ⟶ X := Over.homMk (Sigma.desc 𝒰.f)
  refine ⟨A.unop, e.hom ≫ p, ?_⟩
  have : Sheaf.IsLocallySurjective ((pointSheaf k).map (e.hom ≫ p)) := by
    refine ⟨fun {R} σ => ?_⟩
    let x : (algSpec (CommRingCat.of k)).obj R ⟶ X := σ.down
    obtain ⟨s, hs, hsU⟩ := exists_span_eq_top_basicOpen_le_preimage x.left
      (fun i => (𝒰.f i).opensRange) fun p => ⟨𝒰.idx p, 𝒰.covers p⟩
    refine top_le_iff.1 (hs.ge.trans (Ideal.span_mono fun r hr T f hf => ?_))
    obtain ⟨i, hi⟩ := hsU r hr
    let y := (algSpec (CommRingCat.of k)).map f.op ≫ x
    have hy : Set.range y.left ⊆ Set.range (𝒰.f i) := by
      rintro _ ⟨q, rfl⟩
      refine hi (x := (((algSpec (CommRingCat.of k)).map f.op).left q)) ?_
      exact fun h => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hf)
    have ht : (IsOpenImmersion.lift (𝒰.f i) y.left hy ≫ Sigma.ι 𝒰.X i) ≫ Sigma.desc 𝒰.f =
        y.left := by simp
    let t : (algSpec (CommRingCat.of k)).obj (op T) ⟶ U := Over.homMk _
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) ht).trans (Over.w y)))
    refine ⟨ULift.up (t ≫ e.inv), ULift.ext _ _ (Eq.trans (b := t ≫ p) ?_
      (Over.OverMorphism.ext ht))⟩
    exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (e.inv_hom_id_assoc p))
  infer_instance

/-- **A quasi-compact quasi-separated scheme is the coequaliser of two maps of affine schemes** in
Zariski sheaves. -/
theorem exists_isColimit_pointSheaf (X : Over (Spec (CommRingCat.of k))) [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] :
    ∃ (A B : CommAlgCat.{u} k) (f g : A ⟶ B) (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X)
      (h : (algSpec (CommRingCat.of k)).map f.op ≫ p = (algSpec (CommRingCat.of k)).map g.op ≫ p),
      Nonempty (IsColimit ((pointSheaf k).mapCocone (Cofork.ofπ p h))) := by
  obtain ⟨A, p, hp⟩ := exists_epi_pointSheaf X
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op A)).left :=
    inferInstanceAs (IsAffine (Spec _))
  have hc : CompactSpace (pullback p.left p.left :) := inferInstance
  have : CompactSpace (pullback p p).left :=
    @Homeomorph.compactSpace _ _ _ _ hc (PreservesPullback.iso (Over.forget _) p p).inv.homeomorph
  obtain ⟨B, q, hq⟩ := exists_epi_pointSheaf (pullback p p)
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let f := F.preimage (q ≫ pullback.fst p p)
  let g := F.preimage (q ≫ pullback.snd p p)
  have hf : (algSpec (CommRingCat.of k)).map f = q ≫ pullback.fst p p := F.map_preimage _
  have hg : (algSpec (CommRingCat.of k)).map g = q ≫ pullback.snd p p := F.map_preimage _
  have h : (algSpec (CommRingCat.of k)).map f ≫ p = (algSpec (CommRingCat.of k)).map g ≫ p := by
    rw [hf, hg, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨A, B, f.unop, g.unop, p, h, ?_⟩
  have : IsRegularEpi ((pointSheaf k).map p) := IsRegularEpiCategory.regularEpiOfEpi _
  have h₁ := isCoequalizerEpiComp (isColimitCoforkOfEffectiveEpi ((pointSheaf k).map p) _
    (isLimitPullbackConeMapOfIsLimit (pointSheaf k) _ (pullbackIsPullback p p)))
      ((pointSheaf k).map q) (hm := hq)
  have key : ∀ {P Q R : Sheaf (zariskiTopology k) (Type (u + 1))} {f f' g g' : P ⟶ Q} {π : Q ⟶ R}
      {w : f ≫ π = g ≫ π} {w' : f' ≫ π = g' ≫ π}, f = f' → g = g' →
        IsColimit (Cofork.ofπ π w) → IsColimit (Cofork.ofπ π w') := by
    rintro P Q R f _ g _ π w w' rfl rfl h
    exact h
  exact ⟨(isColimitMapCoconeCoforkEquiv (pointSheaf k) h).symm (key
    (((pointSheaf k).map_comp _ _).symm.trans (congrArg _ hf.symm))
    (((pointSheaf k).map_comp _ _).symm.trans (congrArg _ hg.symm)) h₁)⟩

end DerivedGeometry

end
