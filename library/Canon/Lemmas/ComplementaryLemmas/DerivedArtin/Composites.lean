import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointComposites
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointDiagonal
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.SmoothComposites
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathReplacementFibration

/-!
# Composites and fibre products of `m`-Artin stacks

The source of an `m`-representable map to an `m`-Artin stack is an `m`-Artin stack, and every map
of `m`-Artin stacks is `m`-representable.  So `m`-representable maps are stable under composition
and base change, and fibre products of `m`-Artin stacks are `m`-Artin stacks.

## Main results

* `ComplementaryLemmas.DerivedArtin.IsArtin.of_isRepresentable`,
  `ComplementaryLemmas.DerivedArtin.IsArtin.isRepresentable`: maps to and of `m`-Artin stacks.
* `ComplementaryLemmas.DerivedArtin.IsRepresentable.comp`: composites.
* `ComplementaryLemmas.DerivedArtin.IsRepresentable.fibreProduct_fst`: base changes.
* `ComplementaryLemmas.DerivedArtin.IsArtin.fibreProduct`: fibre products.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {U Y Z : Prestack k}

/-- A map of prestacks is equivalent to its path replacement. -/
theorem isEquivalence_incl (f : Y ⟶ Z) :
    InfinityCat.IsEquivalence (Hom.points (pathReplacement.incl f)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (pathReplacement f).property
  have h : InfinityCat.IsEquivalence (Hom.points (fibreProduct.snd (𝟙 Z) f)) :=
    isEquivalence_of_trivialFibration _ fun _ =>
      pathFibreProduct.trivialFibrations_snd_id f.hom Z.property _ (inferInstanceAs (Mono _))
  exact h.of_comp_right (Eq.subst (congrArg Hom.points (pathReplacement.incl_snd f)).symm
    (isEquivalence_of_isIso (𝟙 _)))

variable [Algebra ℚ k]

/-- **Derived stacks over derived stacks.**  A prestack over a derived stack is a derived stack if
its base changes to affine schemes are. -/
theorem isDerivedStack_of_forall_baseChange {f : Y ⟶ Z} (hZ : IsDerivedStack Z.obj)
    (hf : ∀ x, IsDerivedStack (baseChange f x).obj) : IsDerivedStack Y.obj := by
  obtain ⟨r, hr⟩ := exists_isEquivalence_symm (isEquivalence_incl f)
  refine isDerivedStack_of_isEquivalence hr (FurtherNotions.isDerivedStack_of_forall_baseChange
    (f := pathReplacement.proj f)
    (pathFibreProduct.leftFibrations_fst_id f.hom Y.property Z.property) hZ fun x => ?_)
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_of_isEquivalence (isEquivalence_incl f)
    (pathReplacement.incl_proj f) x
  exact isDerivedStack_of_isEquivalence hΦ (hf x)

/-- Equivalent prestacks are `m`-Artin stacks together. -/
theorem isArtin_iff_of_isEquivalence (m : ℕ) (F : Y ⟶ Z)
    (hF : InfinityCat.IsEquivalence (Hom.points F)) : IsArtin m Y ↔ IsArtin m Z :=
  have ⟨G, hG⟩ := exists_isEquivalence_symm hF
  ⟨isArtin_of_isEquivalence m F hF, isArtin_of_isEquivalence m G hG⟩

/-- **The source of an `m`-representable map to an `m`-Artin stack** is an `m`-Artin stack. -/
theorem IsArtin.of_isRepresentable (m : ℕ) : ∀ {Y Z : Prestack k} {f : Y ⟶ Z}, IsArtin m Z →
    IsRepresentable m f → IsArtin m Y := by
  induction m with
  | zero =>
    rintro Y Z f ⟨hZ, ι, z, hz⟩ hf
    choose hd κ w hw using fun i => hf (z i)
    exact ⟨isDerivedStack_of_forall_baseChange hZ fun x => (hf x).isDerivedStack, _, _,
      hz.toSource hw⟩
  | succ m ih =>
    intro Y Z f hZ hf
    have hY := isDerivedStack_of_forall_baseChange hZ.isDerivedStack fun x => (hf x).isDerivedStack
    obtain ⟨hl, hs⟩ := isArtinOfLevel_of_forall_baseChange _ f hZ.isArtinOfLevel
      fun x => (hf x).isArtinOfLevel
    obtain ⟨ι, hι, v, hv, hvs⟩ := hZ.2.2
    choose κ hκ w hw hws using fun i => (hf (v i)).2.2
    exact ⟨hY, forall_baseChange_diagonal (isArtin_iff_of_isEquivalence m)
      (fun f hZ hf => ih (f := f) hZ hf) (isArtin_of_isStronglyInitial m) (f := f) hZ.2.1
      fun x => (hf x).2.1, (i : ι) × κ i, inferInstance, _, fun a =>
        (Prestack.isSmoothOver_iff hY hl).2
          (hs ((Prestack.isSmoothOver_iff hZ.1 hZ.isArtinOfLevel).1 (hv a.1))
            ((Prestack.isSmoothOver_iff (hf _).1 (hf _).isArtinOfLevel).1 (hw a.1 a.2))),
      isJointlySurjective_toSource hvs hws⟩

/-- **Maps of `m`-Artin stacks are `m`-representable.** -/
theorem IsArtin.isRepresentable {m : ℕ} (hY : IsArtin m Y) (hZ : IsArtin m Z) (f : Y ⟶ Z) :
    IsRepresentable m f := fun x =>
  hY.of_isRepresentable m (f := toSource f x) fun y =>
    have ⟨Φ, hΦ, _⟩ := exists_isEquivalence_baseChange_toSource f x y
    (isArtin_iff_of_isEquivalence m Φ hΦ).2
      (baseChange_affineMap_of_diagonal (isArtin_iff_of_isEquivalence m) hZ.succ.2.1 x _)

/-- **Composites of `m`-representable maps** are `m`-representable. -/
theorem IsRepresentable.comp {m : ℕ} {f : U ⟶ Y} {g : Y ⟶ Z} (hf : IsRepresentable m f)
    (hg : IsRepresentable m g) : IsRepresentable m (f ≫ g) :=
  forall_baseChange_comp (isArtin_iff_of_isEquivalence m)
    (fun f hZ hf => hZ.of_isRepresentable m (f := f) hf) hf hg

/-- **Base changes of `m`-representable maps** are `m`-representable. -/
theorem IsRepresentable.fibreProduct_fst {m : ℕ} {g : U ⟶ Z} (hg : IsRepresentable m g)
    (f : Y ⟶ Z) : IsRepresentable m (fibreProduct.fst f g) := fun y => by
  obtain ⟨Φ, hΦ, -⟩ := exists_isEquivalence_baseChange_of_isPullback
    (a := fibreProduct.toPathReplacement f g) (f := fibreProduct.fst f g)
    (f' := pathReplacement.proj g) (l := f) (pathFibreProduct.isPullback_mapFirst f.hom g.hom)
    (.inr (pathFibreProduct.leftFibrations_fst_id g.hom U.property Z.property)) y
  obtain ⟨Ψ, hΨ, -⟩ := exists_isEquivalence_baseChange_of_isEquivalence (isEquivalence_incl g)
    (pathReplacement.incl_proj g) ((Hom.points f).app _ y)
  exact (isArtin_iff_of_isEquivalence m Φ hΦ).2 ((isArtin_iff_of_isEquivalence m Ψ hΨ).1 (hg _))

/-- **Fibre products of `m`-Artin stacks** are `m`-Artin stacks. -/
theorem IsArtin.fibreProduct {m : ℕ} (hY : IsArtin m Y) (hU : IsArtin m U) (hZ : IsArtin m Z)
    (f : Y ⟶ Z) (g : U ⟶ Z) : IsArtin m (Prestack.fibreProduct f g) :=
  hY.of_isRepresentable m ((hU.isRepresentable hZ g).fibreProduct_fst f)

end ComplementaryLemmas.DerivedArtin
