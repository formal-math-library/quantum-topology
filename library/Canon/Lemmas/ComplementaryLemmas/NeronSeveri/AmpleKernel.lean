/-
The kernel of the homomorphism of an ample line bundle is finite.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.Mukai.Rigidity
import Canon.Lemmas.ClassicalLanglands.Mukai.TranslationKernel
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# The kernel of the homomorphism of an ample line bundle

Let `L` be an ample line bundle on an abelian variety `A` and `φ_L : A → B` its homomorphism to the
dual. On a closed subvariety `X` of the kernel of `φ_L` the bundles `L` and `(-1)^*L` are dual to
each other. Both are ample, so that `X` is affine, hence a point. So the kernel is finite.

## Main results

* `ComplementaryLemmas.NeronSeveri.finite_kernel`: the kernel has finitely many rational points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
open AlgebraicGeometry Scheme LineClass Autoduality

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

/-- The reduced closed subscheme of an irreducible closed subset is integral. -/
theorem isIntegral_subscheme_vanishingIdeal {X : Scheme.{u}} {C : Closeds X}
    (hC : IsIrreducible (C : Set X)) :
    AlgebraicGeometry.IsIntegral (IdealSheafData.vanishingIdeal C).subscheme := by
  let I := IdealSheafData.vanishingIdeal C
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal C
  have hrange : Set.range I.subschemeι = C := by
    rw [I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  have : IrreducibleSpace (Set.range I.subschemeι) := hrange ▸ Subtype.irreducibleSpace hC
  let e := I.subschemeι.isEmbedding.toHomeomorph.symm
  have : IrreducibleSpace I.subscheme := (irreducibleSpace_def _).2 (by
    simpa using (IrreducibleSpace.isIrreducible_univ _).image e e.continuous.continuousOn)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] {P : RigidifiedLineBundle η[A] B} (hP : IsDualAbelianVariety A B P)
  (hT : P.IsTensorLaw) {L : A.left.Modules} (hL : L.IsInvertible)

/-- A proper variety with an affine morphism to the kernel is a point. -/
theorem subsingleton_of_comp_eq_one (hL' : StatementNotions.IsAmple L)
    {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsProper X.hom] (j : X ⟶ A)
    [IsAffineHom j.left] (hj : j ≫ polarizationMap hP hT (LineClass.mk L hL) = 1) :
    Subsingleton X.left := by
  have h1 : pairing (LineClass.mk L hL) j⁻¹ j = 1 := by
    rw [← classAt_polarizationMap hP hT, hj, hT.classAt_one_right]
  have h2 : along j⁻¹ (LineClass.mk L hL) = (along j (LineClass.mk L hL))⁻¹ := by
    rw [pairing, inv_mul_cancel, Hom.one_def, along_toUnit_comp, one_div, inv_eq_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  obtain ⟨e⟩ := mk_eq_mk_iff.1 (h2.trans (inv_mk (hL.pullback j.left)))
  have : IsIso (ι[A]).left := inferInstanceAs (IsIso ((Over.forget _).map ι[A]))
  have : IsAffineHom (j⁻¹).left := inferInstanceAs (IsAffineHom (j.left ≫ (ι[A]).left))
  have : IsAffine X.left :=
    StatementNotions.isAffine_of_isAmple_dual (isField_of_universallyClosed k X.hom)
      (hL'.pullback j.left) (StatementNotions.isAmple_of_iso (hL'.pullback (j⁻¹).left) e)
  exact ⟨fun x y => apply_eq_of_isAffine_of_universallyClosed X.hom (𝟙 X.left) x y⟩

/-- **The kernel of the homomorphism of an ample line bundle has finitely many rational points.** -/
theorem finite_kernel (hL' : StatementNotions.IsAmple L) :
    {a : 𝟙_ _ ⟶ A | a ≫ polarizationMap hP hT (LineClass.mk L hL) = 1}.Finite := by
  let φ : A ⟶ B := polarizationMap hP hT (LineClass.mk L hL)
  let pt : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hpt : IsClosed ({(η[B]).left pt} : Set B.left) :=
    (pointEquivClosedPoint B.hom ⟨(η[B]).left, Over.w η[B]⟩).2
  have hone {X : Over (Spec (CommRingCat.of k))} (x : X.left) :
      (1 : X ⟶ B).left x = (η[B]).left pt := by
    rw [Hom.one_def, Over.comp_left, Scheme.Hom.comp_apply]
    exact congrArg (η[B]).left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  let S : Closeds A.left := ⟨φ.left ⁻¹' {(η[B]).left pt}, hpt.preimage φ.left.continuous⟩
  suffices h : (S : Set A.left).Finite by
    refine (h.subset ?_).of_finite_image rationalPoint_injective.injOn
    rintro _ ⟨a, ha, rfl⟩
    have h1 : φ.left (a.left pt) = (a ≫ φ).left pt := rfl
    exact h1.trans ((congrArg (fun f : 𝟙_ _ ⟶ B => f.left pt) ha).trans (hone _))
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherian A.left := {}
  obtain ⟨Cs, hCs, hS⟩ := NoetherianSpace.exists_finset_irreducible S
  suffices h : ∀ C ∈ Cs, (C : Set A.left).Subsingleton by
    rw [hS, Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion]
    exact Cs.finite_toSet.biUnion fun C hC => (h C hC).finite
  intro C hC
  have hCS : (C : Set A.left) ⊆ S := SetLike.coe_subset_coe.2 (hS ▸ Finset.le_sup (f := id) hC)
  let I := IdealSheafData.vanishingIdeal C
  have hrange : Set.range I.subschemeι = C := by
    rw [I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (I.subschemeι ≫ A.hom)
  have : AlgebraicGeometry.IsIntegral X.left := isIntegral_subscheme_vanishingIdeal (hCs ⟨C, hC⟩)
  have : IsProper X.hom := inferInstanceAs (IsProper (I.subschemeι ≫ A.hom))
  let j : X ⟶ A := Over.homMk I.subschemeι
  have : IsAffineHom j.left := inferInstanceAs (IsAffineHom I.subschemeι)
  have : LocallyOfFiniteType ((j ≫ φ).left ≫ B.hom) := by
    rw [Over.w]
    infer_instance
  have : Subsingleton I.subscheme :=
    subsingleton_of_comp_eq_one hP hT hL hL' j (Over.OverMorphism.ext
      (ext_of_apply_eq B.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
        (fun x _ _ => (hCS (hrange.subset ⟨x, rfl⟩)).trans (hone x).symm) (by rw [Over.w, Over.w])))
  rw [← hrange]
  exact Set.subsingleton_range _

end ComplementaryLemmas.NeronSeveri

end
