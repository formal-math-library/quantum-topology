import Canon.Lemmas.ComplementaryLemmas.StableBridge.Complexes

/-!
# The heart of the t-structure on modules

The modules over a semifree algebra whose homology vanishes outside degree zero are the objects of
the heart of the standard t-structure of the infinity-category of modules.

## Main result

* `DerivedGeometry.mem_heartObjects_iff`.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The heart of the standard t-structure.** A module has homology in degree zero alone exactly
when it is both connective and coconnective for the t-structure on the infinity-category of
modules, whose connective part consists of the modules without homology in negative degrees. -/
theorem mem_heartObjects_iff (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (x : (moduleCategory R) _⦋0⦌) :
    x ∈ heartObjects R ↔ (ComplementaryLemmas.complexTStructure R).le 0 x ∧
      (ComplementaryLemmas.complexTStructure R).ge 0 x := by
  rw [ComplementaryLemmas.complexTStructure_le_iff, ComplementaryLemmas.complexTStructure_ge_iff, neg_zero]
  have key {T : SemifreeTuple k} (hT : T = oneTuple R (moduleOf R x)) (i : ℤ) :
      (∀ a, (T.obj a).toDGModule.HomologyVanishes i) ↔
        (moduleOf R x).toDGModule.HomologyVanishes i := by
    subst hT
    exact ⟨fun h ↦ h (0 : Fin 1), fun h _ ↦ h⟩
  replace key := key (tupleOf_moduleCategoryIncl R x)
  exact ⟨fun h ↦ ⟨fun i hi ↦ (key i).1 fun a ↦ h a i hi.ne,
      fun i hi ↦ (key i).1 fun a ↦ h a i hi.ne'⟩,
    fun h a i hi ↦ (key i).2 (hi.lt_or_gt.elim (h.1 i) (h.2 i)) a⟩

end DerivedGeometry
