/-
Proof that pointed braided fusion categories are pre-metric groups.
-/
import Canon.Lemmas.FurtherTheorems.PointedBraided.FunctorIso
import Canon.Lemmas.FurtherTheorems.PointedBraided.FunctorOfIsometry
import Canon.Lemmas.FurtherNotions.WittRelation
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.FurtherTheorems.PointedBraided.Statements

/-!
# Proof: pointed braided fusion categories are pre-metric groups

* `FurtherTheorems.PointedBraided.toPreMetricGroup_isEquivalence_proved`.
-/

universe w v u

namespace FurtherTheorems.PointedBraided

open CategoryTheory MonoidalCategory TensorCat PointedBraidedFusionCat groupCohomology

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Every orthogonal homomorphism of the pre-metric groups of two pointed braided fusion
categories is induced by a braided tensor functor. -/
theorem exists_inducedHom_eq {C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k}
    (f : C₁.preMetricGroup ⟶ C₂.preMetricGroup) :
    ∃ F : BraidedTensorFunctor k C₁.carrier C₂.carrier, inducedHom F = f := by
  obtain ⟨F, _, hF, h⟩ := exists_isTensorFunctor (k := k)
    (isGroupOfSimples_fromSkeleton k C₁.isPointed) (isGroupOfSimples_fromSkeleton k C₂.isPointed)
    C₁.braiding_eq_selfBraiding_smul C₂.braiding_eq_selfBraiding_smul
    (MonoidHom.toAdditive.symm f.toLinearMap.toAddMonoidHom)
    fun g => congrArg Additive.toMul (f.map_app (Additive.ofMul g))
  refine ⟨{ obj := { toFunctor := F }, property := hF },
    QuadraticMap.Isometry.ext fun g => congrArg Additive.ofMul (Units.ext ?_)⟩
  exact (congr_toSkeleton_of_iso (h g.toMul).some).trans (toSkeleton_fromSkeleton_obj _)

/-- Two braided tensor functors between pointed braided fusion categories that induce the same
homomorphism of pre-metric groups are isomorphic as tensor functors. -/
theorem nonempty_iso_of_inducedHom_eq {C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k}
    {F F' : BraidedTensorFunctor k C₁.carrier C₂.carrier} (h : inducedHom F = inducedHom F') :
    Nonempty (F ≅ F') := by
  have := F.property.additive
  have := F.property.linear
  have := F'.property.additive
  have := F'.property.linear
  have hg (g : InvertibleClasses C₁.carrier) :
      toSkeleton (F.obj.toFunctor.obj ((fromSkeleton C₁.carrier).obj g)) =
        toSkeleton (F'.obj.toFunctor.obj ((fromSkeleton C₁.carrier).obj g)) :=
    congrArg (fun f => ((f.toLinearMap (Additive.ofMul g)).toMul : InvertibleClasses _).val) h
  obtain ⟨e, he⟩ := exists_monoidal_natIso k (isGroupOfSimples_fromSkeleton k C₁.isPointed)
    F.obj.toFunctor F'.obj.toFunctor fun g => toSkeleton_eq_toSkeleton_iff.1 (hg g)
  exact BraidedTensorFunctor.nonempty_iso e he

/-- Every pre-metric group is isomorphic to that of a pointed braided fusion category with objects
in the same universe. -/
theorem exists_preMetricGroup_iso (P : PreMetricGroup.{u} kˣ) :
    ∃ C : PointedBraidedFusionCat.{w, w, u} k, Nonempty (C.preMetricGroup ≅ P) := by
  obtain ⟨ζ, hV, hs, hq⟩ := VecG.exists_braiding_self_eq_of_preMetricGroup P
  obtain ⟨C₀, _, _, _, _, _, hE⟩ := FurtherNotions.exists_isBraidedEquivalent_universe.{w, w, _, u}
    (k := k) (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have hF := hE.isTensorEquivalent.isFusion_iff.1 hV
  let C : PointedBraidedFusionCat.{w, w, u} k :=
    { carrier := C₀, isPointed := .of_isTensorEquivalent' hE.isTensorEquivalent hs.isPointed }
  obtain ⟨F, _, hF⟩ := hE
  obtain ⟨e, -, he⟩ := IsBraidedEquivalence.exists_mulEquiv_braiding_self (F := F) hF hs
    (isGroupOfSimples_fromSkeleton k C.isPointed) (fun g => hq g _ ⟨Iso.refl _⟩)
    C.braiding_eq_selfBraiding_smul
  obtain ⟨i⟩ := (QuadraticMap.nonempty_isometryEquiv_iff_exists_mulEquiv P.form
    C.preMetricGroup.form).2 ⟨e, he⟩
  exact ⟨C, ⟨{
    hom := i.symm.toIsometry
    inv := i.toIsometry
    hom_inv_id := QuadraticMap.Isometry.ext i.toLinearEquiv.apply_symm_apply
    inv_hom_id := QuadraticMap.Isometry.ext i.toLinearEquiv.symm_apply_apply }⟩⟩

/-- Let `k` be an algebraically closed field.  Every orthogonal homomorphism between the pre-metric
groups of two pointed braided fusion categories over `k` is induced by a braided tensor functor,
and two braided tensor functors that induce the same homomorphism are isomorphic as tensor
functors.  The functor from pointed braided fusion categories to pre-metric groups is an
equivalence of categories.

Route: the published proof.  Full: both categories have skeletal models `Vec_G^(ω,c)`; the cocycle
of the first and the pulled back cocycle of the second have equal diagonals, so they are
cohomologous, and the cochain gives the functor (`exists_isTensorFunctor`).  Faithful: two functors
with the same homomorphism differ by a symmetric 2-cocycle, which is a coboundary
(`exists_monoidal_natIso`).  Essentially surjective: every quadratic form is the diagonal of an
abelian cocycle (`VecG.exists_braiding_self_eq_of_preMetricGroup`).  Departure: both halves of the
theorem of Eilenberg and Mac Lane are proved with cochains
(`mulAbelianCocycles₃.exists_cochain_of_diag_eq`, `exists_isAbelianMulCocycle₃_diag_eq`) and not
with later results on braided categories. -/
theorem toPreMetricGroup_isEquivalence_proved (k : Type w) [Field k] [IsAlgClosed k] :
    (∀ (C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k)
      (f : C₁.preMetricGroup ⟶ C₂.preMetricGroup),
      ∃ F : BraidedTensorFunctor k C₁.carrier C₂.carrier, inducedHom F = f) ∧
    (∀ (C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k)
      (F F' : BraidedTensorFunctor k C₁.carrier C₂.carrier),
      inducedHom F = inducedHom F' → Nonempty (F ≅ F')) ∧
    (toPreMetricGroup.{w, w, u} k).IsEquivalence := by
  refine ⟨fun _ _ => exists_inducedHom_eq, fun _ _ _ _ => nonempty_iso_of_inducedHom_eq,
    { faithful := ⟨?_⟩, full := ⟨fun f => ?_⟩, essSurj := ⟨exists_preMetricGroup_iso⟩ }⟩
  · rintro C₁ C₂ ⟨F⟩ ⟨F'⟩ h
    exact Quotient.sound (nonempty_iso_of_inducedHom_eq h)
  · obtain ⟨F, hF⟩ := exists_inducedHom_eq f
    exact ⟨Quotient.mk _ F, hF⟩

end FurtherTheorems.PointedBraided
