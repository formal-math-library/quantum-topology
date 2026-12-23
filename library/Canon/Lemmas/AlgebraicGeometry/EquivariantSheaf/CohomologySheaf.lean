/-
The cohomology sheaves of bounded complexes of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.GeneratorWeight
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.CoherentOperations

/-!
# Cohomology sheaves

A coherent sheaf placed in one degree and twisted has cohomology in that degree alone, where it is
the twisted sheaf.  So the weight of a generator moves with the twist.

## Main definitions

* `FurtherTheory.EquivariantSheaf.cohomologySheaf`: the cohomology in one degree, as a sheaf.

## Main results

* `FurtherTheory.EquivariantSheaf.cohomologySheaf_ofSheaf`
* `FurtherTheory.EquivariantSheaf.isGeneratedOnlyIn_ofSheaf`
* `FurtherTheory.EquivariantSheaf.finrank_cohomologySheaf_ofSheaf`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

/-- The cohomology of an object in the degree `i`, as a sheaf. -/
abbrev cohomologySheaf (K : BoundedDerived X) (i : ℤ) : X.Modules :=
  (DerivedCategory.homologyFunctor _ i).obj ((toModules X).obj K)

/-- The cohomology of a twisted sheaf in one degree. -/
theorem cohomologySheaf_ofSheaf (M : X.Modules) (hM : IsCoherent M) (m k : ℤ) :
    Nonempty (cohomologySheaf (ofSheaf M hM m k) m ≅ (X.twist (-k)).obj M) ∧
      ∀ i ≠ m, IsZero (cohomologySheaf (ofSheaf M hM m k) i) := by
  have e (i : ℤ) := (DerivedCategory.homologyFunctor _ i).mapIso
    (FurtherNotions.CautisKamnitzer.ofSheafSingleIso M hM m k) ≪≫
      (DerivedCategory.nonempty_homology_singleFunctor_iso ((X.twist (-k)).obj M) m i).some
  exact ⟨⟨e m ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _⟩, fun i hi =>
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)).of_iso (e i)⟩

/-- The weight of a generator of a twisted sheaf in one degree. -/
theorem isGeneratedOnlyIn_ofSheaf {M : X.Modules} (hM : IsCoherent M) {U : P} {l : ℤ}
    (h : IsGeneratedOnlyIn M U l) (m k : ℤ) {l' : ℤ} (hl : l - k = l') :
    IsGeneratedOnlyIn (cohomologySheaf (ofSheaf M hM m k) m) U l' :=
  (h.twist (-k) hl).of_iso (cohomologySheaf_ofSheaf M hM m k).1.some.symm

/-- Isomorphic objects have generators of the same weights. -/
theorem isGeneratedOnlyIn_of_nonempty_iso {K K' : BoundedDerived X} (e : Nonempty (K ≅ K'))
    {i l : ℤ} {U : P} (h : IsGeneratedOnlyIn (cohomologySheaf K' i) U l) :
    IsGeneratedOnlyIn (cohomologySheaf K i) U l :=
  h.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso ((toModules X).mapIso e.some.symm))

omit [IsSmoothVariety X] in
/-- Isomorphic sheaves have sections of the same dimension. -/
theorem finrank_eq_of_iso {M M' : X.Modules} (e : M ≅ M') (A : X.Site) :
    Module.finrank ℂ (M.obj.obj A) = Module.finrank ℂ (M'.obj.obj A) :=
  ((Linear.RightModule.valueAt ℂ A).mapIso e).toLinearEquiv.finrank_eq

omit [IsSmoothVariety X] in
/-- The zero sheaf has sections of dimension zero. -/
theorem finrank_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) (A : X.Site) :
    Module.finrank ℂ (M.obj.obj A) = 0 :=
  have := ModuleCat.subsingleton_of_isZero ((Linear.RightModule.valueAt ℂ A).map_isZero h)
  Module.finrank_zero_of_subsingleton (M := (Linear.RightModule.valueAt ℂ A).obj M)

/-- The dimensions of the cohomology of a twisted sheaf in one degree. -/
theorem finrank_cohomologySheaf_ofSheaf {M : X.Modules} (hM : IsCoherent M) (m k i : ℤ)
    (A : X.Site) : Module.finrank ℂ ((cohomologySheaf (ofSheaf M hM m k) i).obj.obj A) =
      if i = m then Module.finrank ℂ (M.obj.obj ⟨A.pos, A.wt + k⟩) else 0 := by
  obtain ⟨⟨e⟩, hz⟩ := cohomologySheaf_ofSheaf M hM m k
  split_ifs with h
  · subst h
    rw [← sub_neg_eq_add]
    exact finrank_eq_of_iso e A
  · exact finrank_eq_zero_of_isZero (hz i h) A

end FurtherTheory.EquivariantSheaf

end
