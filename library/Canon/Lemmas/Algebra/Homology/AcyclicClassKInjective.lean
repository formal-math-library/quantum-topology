import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Adapted resolutions map to K-injective ones

Let `P` be a class of objects adapted to a left exact functor `F`. A quasi-isomorphism from a
bounded below complex with terms in `P` to a K-injective complex remains a quasi-isomorphism
after applying `F`, so either complex computes the derived functor.

## Main results

* `CategoryTheory.Functor.IsAcyclicClass.quasiIso_map_of_isKInjective`
-/

universe v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Functor.IsAcyclicClass

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [EnoughInjectives C] {P : ObjectProperty C}

/-- A quasi-isomorphism from a bounded below complex with terms in an adapted class to a
K-injective complex stays a quasi-isomorphism under the functor. -/
theorem quasiIso_map_of_isKInjective (hP : IsAcyclicClass F P) {K I : CochainComplex C ℤ} (a : ℤ)
    [K.IsStrictlyGE a] (hKX : ∀ n, P (K.X n)) [I.IsKInjective] (i : K ⟶ I) [QuasiIso i] :
    QuasiIso ((F.mapHomologicalComplex _).map i) := by
  let := HasDerivedCategory.standard C
  obtain ⟨J, j, hj, hJ, hJa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := K) a
  have := CochainComplex.isKInjective_of_injective J a
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective J I
    (CategoryTheory.inv (DerivedCategory.Q.map j) ≫ DerivedCategory.Q.map i)
  dsimp only at hg
  have e : DerivedCategory.Q.map (j ≫ g) = DerivedCategory.Q.map i := by
    rw [Functor.map_comp, hg, IsIso.hom_inv_id_assoc]
  have H : Homotopy (j ≫ g) i := HomotopyCategory.homotopyOfEq _ _ (sub_eq_zero.1 (by
    rw [← Functor.map_sub, ← DerivedCategory.Q_map_eq_zero_iff_of_isKInjective, Functor.map_sub,
      e, sub_self]))
  have : QuasiIso (j ≫ g) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap, H.homologyMap_eq n,
      ← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  have : QuasiIso g := quasiIso_of_comp_left j g
  obtain ⟨e', he'⟩ := (CochainComplex.IsKInjective.quasiIso_iff g).1 inferInstance
  have hFg : QuasiIso ((F.mapHomologicalComplex _).map g) := by
    rw [← he']
    exact (F.mapHomotopyEquiv e').quasiIso_hom
  have hFj : QuasiIso ((F.mapHomologicalComplex _).map j) :=
    hP.quasiIso_map j a a hKX fun n ↦ hP.of_injective _
  have hcomp : QuasiIso ((F.mapHomologicalComplex _).map (j ≫ g)) := by
    rw [Functor.map_comp]
    infer_instance
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ← (F.mapHomotopy H).homologyMap_eq n,
    ← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

end CategoryTheory.Functor.IsAcyclicClass
