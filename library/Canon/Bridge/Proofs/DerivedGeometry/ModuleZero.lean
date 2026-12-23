import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Torsion
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure

/-!
# The zero objects among the modules over a semifree algebra

A semifree module is a zero object exactly when it is acyclic.

* `DerivedGeometry.isZeroVertex_moduleObject_iff`, `DerivedGeometry.isZeroVertex_moduleCategory_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **A semifree module is a zero object exactly when it is acyclic.** -/
theorem isZeroVertex_moduleObject_iff {K : SemifreeModule R.1.obj} :
    IsZeroVertex (moduleCategory R) (moduleObject R K) ↔ K.toDGModule.IsAcyclic := by
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : ∀ z : Z.toDGModule.carrier, z = 0 := fun z =>
    Finsupp.ext (f := (z : Z.basis →₀ R.1.obj.carrier)) fun i => isEmptyElim i
  refine ⟨fun h n => ?_, fun h => isZeroVertex_moduleObject_of_quasiIso (Z := Z) (r := 0)
    fun n => ⟨fun y _ => ⟨0, zero_mem _, by rw [hZ y, map_zero, sub_zero]; exact zero_mem _⟩,
      fun x hx _ => h n hx⟩⟩
  have hq : DGModule.quasiIsomorphisms R.1.obj (𝟙 Z.toDGModule) := fun n =>
    ⟨fun y hy => ⟨y, hy, by rw [hZ y, hZ (_ - _)]; exact zero_mem _⟩,
      fun x _ _ => by rw [hZ x]; exact zero_mem _⟩
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex (isZeroVertex_moduleObject_of_quasiIso hq) h
  have := homologyVanishes_moduleOf_of_iso e (n := n) (by
    rw [moduleOf_moduleObject]
    exact fun z _ => (hZ z).symm ▸ zero_mem _)
  rwa [moduleOf_moduleObject] at this

/-- An object of the modules is zero exactly when its module is acyclic. -/
theorem isZeroVertex_moduleCategory_iff (x : (moduleCategory R) _⦋0⦌) :
    IsZeroVertex (moduleCategory R) x ↔ (moduleOf R x).toDGModule.IsAcyclic := by
  obtain ⟨K, rfl⟩ := exists_eq_moduleObject x
  rw [moduleOf_moduleObject]
  exact isZeroVertex_moduleObject_iff

end DerivedGeometry
