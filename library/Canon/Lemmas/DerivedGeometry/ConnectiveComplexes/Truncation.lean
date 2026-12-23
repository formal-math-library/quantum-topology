import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCoreflection
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory

/-!
# Truncation of complexes

Every complex has a map from a connective complex through which every map from a connective complex
factors uniquely up to homotopy: its truncation.

## Main results

* `DerivedGeometry.exists_module_truncation`: truncation of modules over a semifree algebra.
* `DerivedGeometry.exists_truncation_vect`: truncation of complexes.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Truncation of modules.**  Every module `M` has a map from a semifree module `P` without
homology in negative degrees through which every map from such a module factors uniquely up to
homotopy. -/
theorem exists_module_truncation (M : SemifreeModule R.1.obj) :
    ∃ (P : SemifreeModule R.1.obj)
      (e : SSet.hoObj (moduleObject R P) ⟶ SSet.hoObj (moduleObject R M)),
      (∀ i < 0, P.toDGModule.HomologyVanishes i) ∧
        ∀ Q : SemifreeModule R.1.obj, (∀ i < 0, Q.toDGModule.HomologyVanishes i) →
          Function.Bijective
            fun a : SSet.hoObj (moduleObject R Q) ⟶ SSet.hoObj (moduleObject R P) => a ≫ e := by
  have hA := IsSemifree.deg_eq_bot R.2
  obtain ⟨P, g, hg⟩ := exists_semifree_resolution (M.toDGModule.connectiveCover 0 hA)
  have hq := hg.quasiIsomorphisms
  let ι := M.toDGModule.connectiveCoverι 0 hA
  refine ⟨P, SSet.Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := R) (homCycleOfHom (g ≫ ι))).toTruncated,
    fun i hi => (homologyVanishes_connectiveCover hA hi).of_injOn g (hq i).2, fun Q hQ => ?_⟩
  have h₁ := Q.homComp_bijective (isQuasiIsoMap_of_homology (homCycleOfHom g)
    (fun n => (hq n).1) fun n => (hq n).2) 0
  have h₂ := SemifreeModule.homComp_connectiveCoverι_bijective (M := M.toDGModule) hA hQ le_rfl
  have hc : ∀ c : homCycles Q.toDGModule P.toDGModule 0,
      homComp (add_zero 0) (homClass (homCycleOfHom ι))
        (homComp (add_zero 0) (homClass (homCycleOfHom g)) (homClass c)) =
      homClass ⟨(homCycleOfHom (g ≫ ι)).1.comp c.1,
        comp_mem_homCycles (add_zero 0) (homCycleOfHom (g ≫ ι)).2 c.2⟩ := fun c => rfl
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_homMk_chainMapEdge a
    obtain ⟨b, rfl⟩ := exists_homMk_chainMapEdge b
    have h := homMk_chainMapEdge_eq_iff.1 ((homMk_chainMapEdge_comp a _).symm.trans
      (hab.trans (homMk_chainMapEdge_comp b _)))
    rw [← hc, ← hc] at h
    exact homMk_chainMapEdge_eq_iff.2 (h₁.1 (h₂.1 h))
  · obtain ⟨f, rfl⟩ := exists_homMk_chainMapEdge f
    obtain ⟨a, ha⟩ := (h₂.comp h₁).2 (homClass f)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) a).toTruncated,
      (homMk_chainMapEdge_comp a _).trans (homMk_chainMapEdge_eq_iff.2 ((hc a).symm.trans ha))⟩

/-- A complex lies in the connective part of `Vect` if and only if it has no homology in negative
degrees. -/
theorem moduleObject_mem_connectiveVect_iff {k : Type u} [CommRing k]
    {P : SemifreeModule (groundSemifree k).1.obj} :
    (moduleObject (groundSemifree k) P).1 ∈ (connectiveVect k).obj (op ⦋0⦌) ↔
      ∀ i < 0, P.toDGModule.HomologyVanishes i :=
  (vertex_mem_fullSubcomplex_iff _).trans
    ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

/-- **Truncation of complexes.**  Every complex has a map from a connective complex through which
every map from a connective complex factors uniquely up to homotopy. -/
theorem exists_truncation_vect (x : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (y : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌) (e : SSet.hoObj y ⟶ SSet.hoObj x),
      y.1 ∈ (connectiveVect k).obj (op ⦋0⦌) ∧
        ∀ z : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌,
          z.1 ∈ (connectiveVect k).obj (op ⦋0⦌) →
            Function.Bijective fun a : SSet.hoObj z ⟶ SSet.hoObj y => a ≫ e := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := groundSemifree k) x
  obtain ⟨P, e, hP, he⟩ := exists_module_truncation M
  refine ⟨moduleObject _ P, e, moduleObject_mem_connectiveVect_iff.2 hP, fun z hz => ?_⟩
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject (R := groundSemifree k) z
  exact he Q (moduleObject_mem_connectiveVect_iff.1 hz)

end DerivedGeometry
