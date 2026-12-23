import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Mathlib.AlgebraicGeometry.Morphisms.Descent

/-!
# Pairs of points with the same image in a scheme

Let `A` be an algebra of finite type over a field with a map from its spectrum to a scheme locally
of finite type.  The pairs of points of `A` with the same image are the points of a scheme of finite
type.  It has a surjection from the spectrum of an algebra of finite type.

## Main results

* `AlgebraicGeometry.Scheme.exists_pairAlgebra`
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A point of the target of a surjection lifts after an extension of fields. -/
theorem exists_field_lift {Y T E : Scheme.{u}} [Nonempty E] (f : Y ⟶ T) [Surjective f]
    (t : E ⟶ T) : ∃ (L : Type u) (_ : Field L) (a : Spec (CommRingCat.of L) ⟶ E)
      (b : Spec (CommRingCat.of L) ⟶ Y), b ≫ f = a ≫ t := by
  obtain ⟨y, hy⟩ := f.surjective (t (Classical.arbitrary E))
  obtain ⟨v, -, -⟩ := Pullback.exists_preimage_pullback (f := t) (g := f) _ y hy.symm
  let s := (pullback t f).fromSpecResidueField v
  exact ⟨(pullback t f).residueField v, inferInstance, s ≫ pullback.fst t f, s ≫ pullback.snd t f,
    by rw [Category.assoc, Category.assoc, pullback.condition]⟩

variable {k : Type u} [Field k]

/-- **The pairs of points with the same image** in a scheme locally of finite type are, after
extensions of fields, those of an algebra of finite type. -/
theorem exists_pairAlgebra {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    {Z : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Z.hom]
    (z : ((schemePoints (CommRingCat.of k)).obj Z).obj A) :
    ∃ (B : CommAlgCat.{u} k) (q₁ q₂ : A ⟶ B), Algebra.FiniteType k B ∧
      ((schemePoints (CommRingCat.of k)).obj Z).map q₁ z =
        ((schemePoints (CommRingCat.of k)).obj Z).map q₂ z ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (φ ψ : A ⟶ CommAlgCat.of k K),
        ((schemePoints (CommRingCat.of k)).obj Z).map φ z =
          ((schemePoints (CommRingCat.of k)).obj Z).map ψ z →
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (g : CommAlgCat.of k K ⟶ CommAlgCat.of k L)
          (r : B ⟶ CommAlgCat.of k L), q₁ ≫ r = φ ≫ g ∧ q₂ ≫ r = ψ ≫ g := by
  let F := algSpec (CommRingCat.of k)
  let hF := algSpec.fullyFaithful (R := CommRingCat.of k)
  let S : Over (Spec (CommRingCat.of k)) := F.obj (op A)
  let w : S ⟶ Z := z
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have hS : LocallyOfFiniteType S.hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hw : LocallyOfFiniteType w.left := by
    have : LocallyOfFiniteType (w.left ≫ Z.hom) := by rwa [Over.w]
    exact locallyOfFiniteType_of_comp w.left Z.hom
  have : CompactSpace S.left := inferInstanceAs (CompactSpace (Spec (CommRingCat.of A)))
  have : QuasiCompact w.left := quasiCompact_of_compactSpace _
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities @LocallyOfFiniteType.{u} :=
    ⟨fun X => inferInstanceAs (LocallyOfFiniteType (𝟙 X))⟩
  obtain ⟨Y, p, hp, hp', hY⟩ := Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource
    @LocallyOfFiniteType (pullback w.left w.left)
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (p ≫ pullback.fst _ _ ≫ S.hom)
  have : IsAffine V.left := hY
  obtain ⟨B, j, hj, hr⟩ := Scheme.exists_algSpec_range_eq (S := V) (isAffineOpen_top V.left)
  have hV : LocallyOfFiniteType V.hom := by
    change LocallyOfFiniteType (p ≫ pullback.fst _ _ ≫ S.hom)
    infer_instance
  let u₁ : V ⟶ S := Over.homMk (p ≫ pullback.fst _ _) (Category.assoc _ _ _)
  let u₂ : V ⟶ S := Over.homMk (p ≫ pullback.snd _ _) (by
    change (p ≫ pullback.snd _ _) ≫ S.hom = p ≫ pullback.fst _ _ ≫ S.hom
    rw [Category.assoc, ← Over.w w, pullback.condition_assoc])
  have hu : u₁ ≫ w = u₂ ≫ w := Over.OverMorphism.ext (by
    change (p ≫ pullback.fst _ _) ≫ w.left = (p ≫ pullback.snd _ _) ≫ w.left
    rw [Category.assoc, Category.assoc, pullback.condition])
  have hB : LocallyOfFiniteType (F.obj (op B)).hom := by
    rw [← Over.w j]
    infer_instance
  have h₁ : F.map (hF.preimage (j ≫ u₁)) = j ≫ u₁ := hF.map_preimage _
  have h₂ : F.map (hF.preimage (j ≫ u₂)) = j ≫ u₂ := hF.map_preimage _
  refine ⟨B, (hF.preimage (j ≫ u₁)).unop, (hF.preimage (j ≫ u₂)).unop,
    RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hB), ?_, ?_⟩
  · change F.map (hF.preimage (j ≫ u₁)) ≫ w = F.map (hF.preimage (j ≫ u₂)) ≫ w
    rw [h₁, h₂, Category.assoc, Category.assoc, hu]
  intro K _ _ φ ψ h
  have h' : F.map φ.op ≫ w = F.map ψ.op ≫ w := h
  let t := pullback.lift (F.map φ.op).left (F.map ψ.op).left congr(($h').left)
  let f := j.left ≫ p
  have hf : Surjective f := by
    have : Surjective j.left := ⟨Set.range_eq_univ.1 hr⟩
    infer_instance
  let E := F.obj (op (CommAlgCat.of k K))
  have : Nonempty E.left := inferInstanceAs (Nonempty (Spec (CommRingCat.of K)))
  obtain ⟨L, _, a, b, hab⟩ := exists_field_lift f t
  have hab' : b ≫ j.left ≫ p = a ≫ t := hab
  have ht₁ : t ≫ pullback.fst w.left w.left = (F.map φ.op).left := pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd w.left w.left = (F.map ψ.op).left := pullback.lift_snd _ _ _
  let κ := Spec.preimage (a ≫ E.hom)
  let _ : Algebra k L := κ.hom.toAlgebra
  let W := F.obj (op (CommAlgCat.of k L))
  let a' : W ⟶ E := Over.homMk a (Spec.map_preimage _).symm
  have e₁ : b ≫ j.left ≫ p ≫ pullback.fst w.left w.left = a ≫ (F.map φ.op).left := by
    rw [← ht₁, reassoc_of% hab']
  have e₂ : b ≫ j.left ≫ p ≫ pullback.snd w.left w.left = a ≫ (F.map ψ.op).left := by
    rw [← ht₂, reassoc_of% hab']
  let b' : W ⟶ F.obj (op B) := Over.homMk b
    (((congrArg (b ≫ ·) (Over.w j).symm).trans ((congrArg (· ≫ S.hom) e₁).trans
      (congrArg (a ≫ ·) (Over.w (F.map φ.op))))).trans (Spec.map_preimage _).symm)
  refine ⟨L, inferInstance, inferInstance, (hF.preimage a').unop, (hF.preimage b').unop, ?_, ?_⟩
  · refine Quiver.Hom.op_inj (hF.map_injective ((F.map_comp _ _).trans (Eq.trans ?_
      (F.map_comp _ _).symm)))
    exact (congr($(hF.map_preimage b') ≫ $h₁)).trans
      ((Over.OverMorphism.ext e₁).trans (congrArg (· ≫ _) (hF.map_preimage a').symm))
  · refine Quiver.Hom.op_inj (hF.map_injective ((F.map_comp _ _).trans (Eq.trans ?_
      (F.map_comp _ _).symm)))
    exact (congr($(hF.map_preimage b') ≫ $h₂)).trans
      ((Over.OverMorphism.ext e₂).trans (congrArg (· ≫ _) (hF.map_preimage a').symm))

end AlgebraicGeometry.Scheme

end
