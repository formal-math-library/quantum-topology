import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.Rigid
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable

/-!
# The compact objects of `Vect` are dualisable

Over a field of characteristic zero the modules over the ground ring are symmetric monoidal and
have all small colimits, so their compact objects are dualisable.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9.

## Main results

* `DerivedGeometry.vect_isDualisable_of_isCardinalCompact`
* `DerivedGeometry.vect_rigid_of_compact_unitShifts`: `Vect` is rigid once the shifts of its unit
  are compact.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The compact objects of `Vect` are dualisable. -/
theorem vect_isDualisable_of_isCardinalCompact
    {x : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x) : IsDualisable (vectProj k) x :=
  isDualisable_of_isCardinalCompact hx

/-- `Vect` is rigid when the unit and its shifts are compact: its unit is compact, it is compactly
generated and its compact objects are dualisable. -/
theorem vect_rigid_of_compact_unitShifts
    (hu₀ : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (vectUnit k))
    (hu : ∀ n : ℤ, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject (groundSemifree k) ((SemifreeModule.unit (groundSemifree k).1.obj).shift n))) :
    ∃ h : IsSymmetricMonoidal (vectProj k),
      SymmetricMonoidalInfinityCategory.IsUnitObject ⟨Vect k, vectProj k, h⟩ (vectUnit k) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (vectUnit k) ∧
        IsCompactlyGenerated.{u} (underlying (vectProj k)) ∧
        ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x →
            InfinityCat.IsDualisable (vectProj k) x := by
  have h := isSymmetricMonoidal_modProj (groundSemifree k)
  have := quasicategory_moduleCategory (groundSemifree k)
  let G : Set ((moduleCategory (groundSemifree k)) _⦋0⦌) := Set.range fun n : ℤ =>
    moduleObject (groundSemifree k) ((SemifreeModule.unit (groundSemifree k).1.obj).shift n)
  have : Small.{u} G := inferInstanceAs (Small.{u} (Set.range _))
  exact ⟨h, isUnitObject_unitObject (groundSemifree k) h, hu₀,
    isCompactlyGenerated_of_detecting (moduleCategory_exists_isColimitCocone (groundSemifree k))
      (exists_small_homSpace_moduleCategory (groundSemifree k)) G
      (fun g ⟨n, hn⟩ => hn ▸ hu n) (detectsInvertible_unitShifts (groundSemifree k)),
    fun _ hx => vect_isDualisable_of_isCardinalCompact hx⟩

end DerivedGeometry
