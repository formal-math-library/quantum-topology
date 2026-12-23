import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactHomology
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.IndCoh.CompactObjects
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.CategoryTheory.Triangulated.CompactEquivalences
import Canon.RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities

/-!
# Compact complexes of vector spaces

In the homotopy category of complexes of vector spaces, the compact objects are those isomorphic to
a bounded complex of finite-dimensional spaces.

## Main results

* `ComplementaryLemmas.isCohKVect_iff_isCompact`
-/

universe w u

open CategoryTheory Limits CategoryTheory.Triangulated.CompactThick
open RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities

noncomputable section

namespace ComplementaryLemmas

/-- Over a split abelian category the homotopy category is the derived category. -/
theorem isEquivalence_Qh {C : Type*} [Category* C] [Abelian C] [SplitMonoCategory C]
    [HasDerivedCategory.{w} C] :
    (DerivedCategory.Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).IsEquivalence where
  faithful := ⟨fun {X Y} _ _ h =>
    have := CochainComplex.isKInjective_of_splitMonoCategory Y.as
    (CochainComplex.IsKInjective.Qh_map_bijective X Y.as).injective h⟩
  full := ⟨fun {X Y} f =>
    have := CochainComplex.isKInjective_of_splitMonoCategory Y.as
    (CochainComplex.IsKInjective.Qh_map_bijective X Y.as).surjective f⟩
  essSurj := ⟨fun X => ⟨(HomotopyCategory.quotient _ _).obj (DerivedCategory.Q.objPreimage X),
    ⟨(DerivedCategory.quotientCompQhIso C).app _ ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩⟩

variable (k : Type) [Field k]

/-- Over a field every module is projective. -/
theorem hasProjectiveDimensionLT_one (M : ModuleCat.{0} k) : HasProjectiveDimensionLT M 1 :=
  have : Module.Free k M := Module.Free.of_divisionRing k M
  projective_iff_hasProjectiveDimensionLT_one.1
    ((IsProjective.iff_projective M).1 Module.Projective.of_free)

variable {k} in
/-- A complex with the homology of a bounded complex of finite-dimensional spaces is, in the
homotopy category, such a complex. -/
theorem isCohKVect_of_homology (M : KVect k) (h : ∀ n : ℤ, Module.Finite k (M.as.homology n))
    (S : Finset ℤ) (hS : ∀ n ∉ S, IsZero (M.as.homology n)) : isCohKVect k M := by
  have := ModuleCat.splitMonoCategory k
  obtain ⟨f, hf⟩ := CochainComplex.exists_quasiIso_from_homology M.as
  let := HasDerivedCategory.standard (ModuleCat.{0} k)
  have := isEquivalence_Qh (C := ModuleCat.{0} k)
  refine ⟨(HomologicalComplex.ofGradedObject _ (ComplexShape.up ℤ)).obj
    fun i => M.as.homology i, S, h, hS, ⟨?_⟩⟩
  have : IsIso ((HomotopyCategory.quotient (ModuleCat.{0} k) (ComplexShape.up ℤ)).map f) := by
    have : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{0} k) (ComplexShape.up ℤ)).map f)) :=
      (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) f).2 inferInstance
    exact isIso_of_reflects_iso _ DerivedCategory.Qh
  exact (asIso ((HomotopyCategory.quotient (ModuleCat.{0} k) (ComplexShape.up ℤ)).map f)).symm

/-- **Compact complexes of vector spaces** are those isomorphic to a bounded complex of
finite-dimensional spaces. -/
theorem isCohKVect_iff_isCompact (M : KVect k) : isCohKVect k M ↔ PDG.IsCompact.{0} M := by
  have := ModuleCat.splitMonoCategory k
  obtain ⟨_⟩ := DerivedCategory.nonempty_hasDerivedCategory.{0} (ModuleCat.{0} k)
  have := isEquivalence_Qh (C := ModuleCat.{0} k)
  let E : KVect k ⥤ DerivedCategory (ModuleCat.{0} k) := DerivedCategory.Qh
  have : HasCoproducts.{0} (KVect k) := fun J => Adjunction.hasColimitsOfShape_of_equivalence E
  have : HasFiniteCoproducts (KVect k) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  rw [isCompact_iff_factorsFiniteSums, ← Triangulated.factorsFiniteSums_obj_iff E,
    DerivedCategory.factorsFiniteSums_iff_noetherianHomology (d := 1) fun M _ =>
      hasProjectiveDimensionLT_one k M]
  let e (K : CochainComplex (ModuleCat.{0} k) ℤ) (n : ℤ) :
      (DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).obj
        (E.obj ((HomotopyCategory.quotient _ _).obj K)) ≅ K.homology n :=
    (DerivedCategory.homologyFunctorFactorsh (ModuleCat.{0} k) n).app _ ≪≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} k) (ComplexShape.up ℤ) n).app K
  constructor
  · rintro ⟨C, S, hfin, hS, ⟨i⟩⟩
    refine (DerivedCategory.noetherianHomology k).prop_of_retract (Retract.ofIso (E.mapIso i))
      ⟨fun n => ?_, (S.sup Int.natAbs : ℕ), fun n hn => IsZero.of_iso ?_ (e C n)⟩
    · have := hfin n
      have : IsNoetherian k (C.cycles n) :=
        isNoetherian_of_injective _ ((ModuleCat.mono_iff_injective (C.iCycles n)).1 inferInstance)
      have : IsNoetherian k (C.homology n) := isNoetherian_of_surjective _
        (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance))
      exact isNoetherian_of_linearEquiv (e C n).symm.toLinearEquiv
    · refine (C.exactAt_iff_isZero_homology n).1
        (ShortComplex.exact_of_isZero_X₂ _ (hS n fun h => ?_))
      have := Finset.le_sup (f := Int.natAbs) h
      rw [Int.abs_eq_natAbs] at hn
      omega
  · rintro ⟨hfin, N, hN⟩
    refine isCohKVect_of_homology M (fun n => ?_) (Finset.Icc (-N) N) fun n hn => ?_
    · have : IsNoetherian k ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) n).obj
        (E.obj ((HomotopyCategory.quotient _ _).obj M.as))) := hfin n
      have : IsNoetherian k (M.as.homology n) :=
        isNoetherian_of_linearEquiv (e M.as n).toLinearEquiv
      infer_instance
    · refine (hN n ?_).of_iso (e M.as n).symm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      exact lt_abs.2 (hn.symm.imp id fun h => by omega)

end ComplementaryLemmas
