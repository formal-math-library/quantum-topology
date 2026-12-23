/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Duality and vanishing on an open subset

The sections over `U` of the complex of maps into a complex `I` only see the restriction of the
source to `U`. So when all terms of a complex of D-modules vanish on an open `W`, so do the
cohomology sheaves of its dual.

## Main results

* `ClassicalLanglands.isZero_over_homology_duality`
* `ClassicalLanglands.isZero_over_homology_duality_single`
-/

noncomputable section

universe w u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  LanglandsStatement

namespace SheafOfModules

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- A map to the direct image from `U` is zero if the source has no sections inside `U`. -/
theorem eq_zero_to_openDirectImage {A B : SheafOfModules.{u} R} {U : Opens T}
    (hA : ∀ V ≤ U, Subsingleton (A.val.obj (op V))) (f : A ⟶ (openDirectImage U).obj B) :
    f = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  ext s
  have h0 : restrictSection A (inf_le_right : U ⊓ W.unop ≤ W.unop) s = 0 :=
    @Subsingleton.elim _ (hA _ inf_le_left) _ _
  have h := restrictSection_app f (inf_le_right : U ⊓ W.unop ≤ W.unop) s
  rw [h0, map_zero] at h
  let t : B.val.obj (op (U ⊓ W.unop)) := f.val.app W s
  have h' : restrictSection B (inf_le_inf_left U (inf_le_right : U ⊓ W.unop ≤ W.unop)) t = 0 := h
  calc t = restrictSection B (le_refl _) t := (restrictSection_self B t).symm
    _ = restrictSection B (le_inf inf_le_left le_rfl : U ⊓ W.unop ≤ U ⊓ (U ⊓ W.unop))
        (restrictSection B (inf_le_inf_left U (inf_le_right : U ⊓ W.unop ≤ W.unop)) t) :=
      (restrictSection_restrictSection B _ _ t).symm
    _ = 0 := by rw [h', map_zero]

end SheafOfModules

namespace ClassicalLanglands

namespace SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) {K : CochainComplex (SheafOfModules.{u} R) ℤ}
  {W : Opens T}

/-- If the source vanishes on `W`, so does each term of the complex of maps out of it. -/
theorem isZero_over_complex_X (hK : ∀ p, IsZero ((K.X p).over W)) (n : ℤ) :
    IsZero (((complex hcomm I K).X n).over W) := by
  refine (SheafOfModules.isZero_over_iff _).2 fun V hV => ?_
  refine ⟨fun (z z' : Sections I K n φ V) => CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_⟩
  have h (f : K.X p ⟶ (target φ I V).X q) : f = 0 := SheafOfModules.eq_zero_to_openDirectImage
    (fun V' hV' => (SheafOfModules.isZero_over_iff _).1 (hK p) V' (hV'.trans hV)) f
  exact (h _).trans (h _).symm

/-- If the source vanishes on `W`, so does the cohomology of the complex of maps out of it. -/
theorem isZero_over_complex_homology (hK : ∀ p, IsZero ((K.X p).over W)) (n : ℤ) :
    IsZero (((complex hcomm I K).homology n).over W) := by
  let L := complex hcomm I K
  let res := SheafOfModules.overFunctor S W
  have : Mono (res.map (L.iCycles n)) := inferInstance
  have : Epi (res.map (L.homologyπ n)) := inferInstance
  exact IsZero.of_epi (res.map (L.homologyπ n))
    (IsZero.of_mono (res.map (L.iCycles n)) (isZero_over_complex_X hcomm I hK n))

end SheafHomComplex

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- If all terms of a complex vanish on `W`, so do the cohomology sheaves of its dual. -/
theorem isZero_over_homology_duality
    {K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} {W : X.left.Opens}
    (hK : ∀ p, IsZero ((K.X p).over W)) (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj
      ((duality X).obj (op (DerivedCategory.Q.obj K)))).over W) := by
  let e := (DerivedCategory.homologyFunctor _ n).mapIso ((dualityQIso X).app (op K)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _
  exact (SheafHomComplex.isZero_over_complex_homology (φ := firstFactor X) (ψ := secondFactor X)
    (fun U => firstFactor_mul_secondFactor X U.unop) (dualityResolution X) hK n).of_iso
      ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W).mapIso e)

/-- If a module vanishes on `W`, so do the cohomology sheaves of its dual. -/
theorem isZero_over_homology_duality_single
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}
    (hK : IsZero (K.over W)) (i n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ i).obj K)))).over W) := by
  let e := (DerivedCategory.singleFunctorIsoCompQ _ i).app K
  refine (isZero_over_homology_duality X (K := (CochainComplex.singleFunctor _ i).obj K)
    (W := W) (fun p => ?_) n).of_iso ((SheafOfModules.overFunctor _ W).mapIso
      ((DerivedCategory.homologyFunctor _ n).mapIso ((duality X).mapIso e.op.symm)))
  by_cases hp : p = i
  · subst hp
    exact hK.of_iso ((SheafOfModules.overFunctor _ W).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p K))
  · exact (SheafOfModules.overFunctor _ W).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i K p hp)

end ClassicalLanglands

end
