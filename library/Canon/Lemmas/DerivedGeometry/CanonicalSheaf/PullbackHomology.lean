import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SheafHomology

/-!
# Homology of pulled back sheaves

The homology of a pulled back quasi-coherent sheaf, with its maps, is that of the sheaf at the
images of the dg points.

## Main results

* `DerivedGeometry.RingModule.IsBaseChange`: base changes of rings with modules compose.
* `DerivedGeometry.Prestack.restrictHomology_pullback`: the homology of a pullback.
* `DerivedGeometry.Prestack.IsCanonicalSheafInDegree.pullback`: restrictions of canonical sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace RingModule

/-- A map of rings with modules that is a base change. -/
abbrev IsBaseChange {M N : RingModule k} (f : M ⟶ N) : Prop :=
  f.ring.hom.toRingHom.IsBaseChangeMap f.map

/-- An equality of rings with modules is a base change. -/
theorem isBaseChange_eqToHom {M N : RingModule k} (h : M = N) : IsBaseChange (eqToHom h) := by
  subst h
  exact ⟨fun _ _ => rfl, fun P _ _ v hv => ⟨⟨⟨v, v.map_add⟩, hv⟩, fun _ => rfl,
    fun w hw => LinearMap.ext hw⟩⟩

/-- Base changes compose. -/
theorem IsBaseChange.comp {M N P : RingModule k} {f : M ⟶ N} {g : N ⟶ P} (hf : IsBaseChange f)
    (hg : IsBaseChange g) : IsBaseChange (f ≫ g) :=
  RingHom.IsBaseChangeMap.comp hf hg

end RingModule

namespace Prestack

variable [Algebra ℚ k] {X Y : Prestack k}

/-- The pair of a pulled back sheaf is that of the sheaf at the image. -/
theorem pairAt_pullback (f : X ⟶ Y) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    pairAt ((underlyingPullback f).app _ F) x = pairAt F ((dgPointsMap f).app _ x) :=
  congrArg SemifreePair.ofVertex
    (congrArg (fun g => g.app (op ⦋0⦌) (x, F)) (whiskerLeft_qcohSingle f))

/-- The homology of a pulled back sheaf is that of the sheaf at the image. -/
theorem sheafHomologyAt_pullback (f : X ⟶ Y) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    sheafHomologyAt ((underlyingPullback f).app _ F) n x =
      sheafHomologyAt F n ((dgPointsMap f).app _ x) :=
  congrArg (SemifreePair.ringHomologyIn n) (pairAt_pullback f F x)

/-- The map on the homology of a pulled back sheaf is that at the images. -/
theorem restrictHomology_pullback (f : X ⟶ Y) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    {x x' : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge x x') :
    eqToHom (sheafHomologyAt_pullback f F n x).symm ≫
        restrictHomology ((underlyingPullback f).app _ F) n e =
      restrictHomology F n (e.map (dgPointsMap f)) ≫
        eqToHom (sheafHomologyAt_pullback f F n x').symm := by
  have key : ∀ {A B A' B' : RingModule k} {g : A ⟶ B} {g' : A' ⟶ B'} (hA : A' = A) (hB : B' = B),
      Arrow.mk g = Arrow.mk g' → eqToHom hA ≫ g = g' ≫ eqToHom hB := by
    rintro _ _ _ _ g g' rfl rfl h
    rw [Arrow.mk_injective _ _ h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine key _ _ ?_
  obtain ⟨g, hg, hg'⟩ := exists_pairMap ((underlyingPullback f).app _ F) e
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_pairMap F (e.map (dgPointsMap f))
  rw [hg', hg₁']
  refine SemifreePair.arrowMk_ringHomologyMap (SemifreePair.arrowMk_eq_of_edge_eq _ _ ?_)
  rw [hg, hg₁]
  rfl

variable {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d : ℕ} {n : ℤ}

/-- Canonical homology on affine opens pulls back along a map that sends affine opens to affine
opens. -/
theorem hasCanonicalHomology_pullback
    (hF : HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint Y y.1.1} d n) (f : X ⟶ Y)
    (hf : ∀ x, IsAffineOpenPoint X x → IsAffineOpenPoint Y ((Hom.points f).app _ x)) :
    HasCanonicalHomology (sheafSection ((underlyingPullback f).app _ F))
      {x | IsAffineOpenPoint X x.1.1} d n := by
  obtain ⟨hvan, θ, hnat⟩ := hasCanonicalHomology_iff.1 hF
  refine hasCanonicalHomology_iff.2 ⟨fun x hx m hm => ?_,
    fun x hx => RingModule.formsOfIso (eqToIso (sheafHomologyAt_pullback f F n x).symm)
      (θ ((dgPointsMap f).app _ x) (hf _ hx)), fun x x' hx hx' e c => ?_⟩
  · rw [sheafHomologyAt_pullback]
    exact hvan _ (hf _ hx) m hm
  · have h := hnat _ _ (hf _ hx) (hf _ hx') (e.map (dgPointsMap f))
    exact RingModule.formsOfIso_natural (eqToIso (sheafHomologyAt_pullback f F n x).symm)
      (eqToIso (sheafHomologyAt_pullback f F n x').symm) (restrictHomology_pullback f F n e) h c

omit [Algebra ℚ k] in
/-- A derived stack with a cover by affine opens that are affine opens of a smooth scheme is one. -/
theorem IsSmoothOfDimension.of_map (hY : IsSmoothOfDimension Y d) (f : X ⟶ Y)
    (hf : ∀ x, IsAffineOpenPoint X x → IsAffineOpenPoint Y ((Hom.points f).app _ x))
    (hX : IsDerivedStack X.obj) (hcov : HasAffineOpenCover X) : IsSmoothOfDimension X d := by
  refine ⟨hX, hcov, fun x hx => ?_⟩
  have h := hY.2.2 _ (hf x hx)
  have key : ∀ {p : X.points ⟶ animatedAlgebras k} (_ : Hom.points f ≫ Y.proj = p),
      animatedAlgebras.IsTruncated 0 (p.app _ x) ∧
        AlgebraicGeometry.SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap k (pointRing (animatedAlgebras.piZero k) p x)))) := by
    rintro _ rfl
    exact h
  exact key (Hom.points_proj f)

/-- **Canonical sheaves restrict to canonical sheaves** along a map that sends affine opens to
affine opens. -/
theorem IsCanonicalSheafInDegree.pullback (hF : IsCanonicalSheafInDegree Y d n F) (f : X ⟶ Y)
    (hf : ∀ x, IsAffineOpenPoint X x → IsAffineOpenPoint Y ((Hom.points f).app _ x))
    (hX : IsDerivedStack X.obj) (hcov : HasAffineOpenCover X) :
    IsCanonicalSheafInDegree X d n ((underlyingPullback f).app _ F) :=
  ⟨hF.1.of_map f hf hX hcov, hasCanonicalHomology_pullback hF.2 f hf⟩

end Prestack

end DerivedGeometry

end
