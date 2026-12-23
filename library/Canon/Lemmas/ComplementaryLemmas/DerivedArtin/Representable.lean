import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Levels
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas

/-!
# Affine maps are `m`-representable

The base changes of an affine map to affine schemes are affine schemes, which are `m`-Artin for
every `m`.  An affine map is smooth as an `m`-representable map exactly when its base changes are
spectra of smooth algebras.

## Main results

* `ComplementaryLemmas.DerivedArtin.isRepresentable_of_isAffineMorphism`: affine maps.
* `ComplementaryLemmas.DerivedArtin.isRepresentable_id`: identities.
* `ComplementaryLemmas.DerivedArtin.isRepresentableWith_of_isAffineMorphismWith`: properties of affine
  maps.
* `ComplementaryLemmas.DerivedArtin.isRepresentableWith_isSmooth_iff`: smooth affine maps.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k} {f : Y ⟶ Z}

/-- **Affine maps are `m`-representable** for every `m`. -/
theorem isRepresentable_of_isAffineMorphism (m : ℕ) (hf : IsAffineMorphism (Hom.points f)) :
    IsRepresentable m f := fun x =>
  have ⟨_, hc⟩ := hf x
  isArtin_of_isStronglyInitial m hc

/-- **Identities are `m`-representable** for every `m`. -/
theorem isRepresentable_id (m : ℕ) (Y : Prestack k) : IsRepresentable m (𝟙 Y) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  isRepresentable_of_isAffineMorphism m
    (isAffineMorphism_of_trivialFibrations (MorphismProperty.rlp_of_isIso _ (𝟙 Y.points)))

/-- An affine scheme is its own smooth atlas. -/
theorem isAtlas_of_isStronglyInitial {c : AffineOver Y.obj} (hc : IsStronglyInitial c) :
    IsAtlas Y fun _ : PUnit.{u + 2} => c :=
  ⟨fun _ => (isSmoothOver_iff (FurtherNotions.isDerivedStack_of_isStronglyInitial Y.property hc)
    (n := 0) ⟨c, hc⟩).2 (isSmoothOfLevel_of_isStronglyInitial 0 Y.property hc).1,
    isJointlySurjective_of_isStronglyInitial hc⟩

/-- **A property of affine maps** is one of `m`-representable maps. -/
theorem isRepresentableWith_of_isAffineMorphismWith (m : ℕ) {S : Set ((animatedAlgebras k) _⦋1⦌)}
    (hf : IsAffineMorphismWith Z.proj S (Hom.points f)) : IsRepresentableWith m S f :=
  ⟨isRepresentable_of_isAffineMorphism m fun x => (hf.exists_initial x).imp fun _ h => h.1,
    fun x =>
      have ⟨_, hc, hs⟩ := hf.exists_initial x
      ⟨_, inferInstance, _, isAtlas_of_isStronglyInitial hc, fun _ => hs⟩⟩

/-- **An affine map is smooth** as an `m`-representable map exactly when its base changes to affine
schemes are the spectra of smooth algebras. -/
theorem isRepresentableWith_isSmooth_iff (m : ℕ) (hf : IsAffineMorphism (Hom.points f)) :
    IsRepresentableWith m {e | animatedAlgebras.IsSmooth e} f ↔
      IsAffineMorphismWith Z.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f) := by
  refine ⟨fun ⟨_, h⟩ => ⟨animatedAlgebras.quasicategory k, Z.property,
    (Hom.points_proj f).symm ▸ Y.property, fun x => ?_⟩,
    isRepresentableWith_of_isAffineMorphismWith m⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  obtain ⟨c, hc⟩ := hf x
  obtain ⟨ι, -, v, ⟨hv, hs⟩, hS⟩ := h x
  have hW : leftFibrations (baseChangeProj f x) := (baseChange f x).property
  refine ⟨c, hc, isSmooth_slicePointEdge_of_cover (r := baseChangeProj f x)
    ((pointFibreProduct (Hom.points f) x).ι ≫ snd _ _) ?_ fun p => ?_⟩
  · have h := congrArg (· ≫ Z.proj) (isPullback_fibreProduct (Hom.points f)
      (altSlice.forget (SSet.const x : Δ[0] ⟶ Z.points))).w
    simp only [Category.assoc, Hom.points_proj] at h
    exact h.symm
  · obtain ⟨i, z, e, e', q, rfl⟩ := hs c p
    obtain ⟨s⟩ := hc.nonempty_edge (v i)
    obtain ⟨t⟩ := hc.nonempty_compStruct s e' e
    refine ⟨v i, s, (isSmoothOfLevel_of_isStronglyInitial 0 hW hc).2 ((isSmoothOver_iff
      (FurtherNotions.isDerivedStack_of_isStronglyInitial hW hc) (n := 0) ⟨c, hc⟩).1 (hv i)) s, hS i,
      PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) _ e').hom.toRingHom q, ?_⟩
    have h : pointMap (animatedAlgebras.piZero k) (baseChange f x).proj s ≫ pointMap _ _ e' =
        pointMap _ _ e := nerve.homEquiv_comp (t.map _)
    exact comap_of_comp h q

end ComplementaryLemmas.DerivedArtin
