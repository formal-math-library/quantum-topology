import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteTests
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Homology at a vertex of the algebras

Over any vertex of the dg algebras some object of the modules, the algebra, corepresents the
vanishing of homology in degree zero and meets finitely many summands of a coproduct, and shifts
move the vanishing of homology by their amount.  These are the inputs for the functors that
detect the t-structure on quasi-coherent sheaves.

## Main results

* `DerivedGeometry.exists_unit_at`;
* `DerivedGeometry.homologyVanishes_iff_of_shift_iso`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Over any vertex some object corepresents the vanishing of homology in degree zero, maps out of
it into coproducts factor through finitely many summands, and finitely many maps from it test the
others where homology in degree zero is finitely generated. -/
theorem exists_unit_at (v : (DGAlgebra k) _⦋0⦌)
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))] :
    ∃ E : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}),
      CategoryTheory.Triangulated.CompactThick.factorsFiniteSums.{u}
          (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) E ∧
        (∀ x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
          (∀ f : E ⟶ hoObj x, f = 0) ↔
            ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes 0) ∧
        ∀ x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
          (∀ a, ((tupleOf x.1.1).obj a).toDGModule.HasFiniteHomology 0) →
            ∃ G : Finset (E ⟶ hoObj x), ∀ Y (f : hoObj x ⟶ Y),
              (∀ g ∈ G, g ≫ f = 0) → ∀ g : E ⟶ hoObj x, g ≫ f = 0 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  refine ⟨hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)),
    factorsFiniteSums_shift_unit R 0, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    refine (forall_hom_shift_unit_eq_zero_iff R 0 M).trans ?_
    have h := forall_tupleOf_iff (moduleObject R M) 0
    rw [moduleOf_moduleObject] at h
    exact h.symm
  · obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    rw [show tupleOf (moduleObject R M).1.1 = _ from
      tupleOf_moduleCategoryIncl R (moduleObject R M), moduleOf_moduleObject] at hx
    obtain ⟨G, hG⟩ := exists_finite_unit_tests R 0 M (hx (⟨0, Nat.one_pos⟩ : Fin 1))
    refine ⟨G, fun Y f hf => ?_⟩
    obtain ⟨N, rfl⟩ := exists_hoObj_moduleObject_eq Y
    exact hG N f hf

/-- The iterated suspension moves the vanishing of homology by its length. -/
theorem homologyVanishes_iff_of_isIteratedSuspension {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (m : ℕ) (x y : (moduleCategory R) _⦋0⦌) (h : IsIteratedSuspension (moduleCategory R) m x y)
    (n : ℤ) :
    (moduleOf R y).toDGModule.HomologyVanishes n ↔
      (moduleOf R x).toDGModule.HomologyVanishes (n - m) := by
  induction m generalizing x with
  | zero =>
    obtain ⟨e⟩ := h
    rw [Nat.cast_zero, sub_zero]
    exact ⟨homologyVanishes_moduleOf_of_iso e.symm, homologyVanishes_moduleOf_of_iso e⟩
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ := h
    rw [ih z hzy, homologyVanishes_iff_of_isSuspension hz, Nat.cast_succ, sub_sub]

/-- A shift by `m` moves the vanishing of homology by `m`. -/
theorem homologyVanishes_iff_of_shift_iso {v : (DGAlgebra k) _⦋0⦌}
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (e : (hoObj x)⟦m⟧ ≅ hoObj y) (n : ℤ) :
    (∀ a, ((tupleOf y.1.1).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes (n - m) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  refine (forall_tupleOf_iff y n).trans (Iff.trans ?_ (forall_tupleOf_iff x (n - m)).symm)
  have h := (isShift_iff φ (isStableCategory_moduleCategory R) m x y).2 ⟨e⟩
  match m, h with
  | .ofNat m, h => exact homologyVanishes_iff_of_isIteratedSuspension m x y h n
  | .negSucc m, h =>
    rw [homologyVanishes_iff_of_isIteratedSuspension (m + 1) y x h (n - Int.negSucc m),
      show n - Int.negSucc m - ((m + 1 : ℕ) : ℤ) = n by omega]

end DerivedGeometry

end
