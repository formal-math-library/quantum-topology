import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Comparison
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The modules over a semifree algebra are locally small and presentable

The mapping spaces of the modules over a semifree algebra have small models, the simplicial
groups of maps.  With the small colimits, a small set of compact modules that detects invertible
edges makes the modules presentable.

## Main results

* `DerivedGeometry.exists_small_homSpace_moduleCategory`: small mapping spaces.
* `DerivedGeometry.isPresentable_moduleCategory_of_detecting`: presentability.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The mapping spaces of the coherent nerve of the semifree modules have small models. -/
theorem exists_small_homSpace_semifreeModules
    (a b : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (SimplicialNerve (semifreeModules R).Obj) a b),
        SSet.IsWeakEquivalence f := by
  have : KanComplex (SSet.coneSlice.homSpace a b) :=
    (SSet.Ulift.kanComplex_iff.{u + 1} _).2 inferInstance
  obtain ⟨φ, hφ, -⟩ := SSet.coneSlice.exists_isWeakEquivalence_homSpace a b
    fun A B => inferInstance
  exact ⟨_, fun n => small_of_injective (β := (sHom _ _).obj n)
    (f := ULift.down) (fun _ _ h => ULift.ext _ _ h), φ,
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hφ)⟩

/-- The mapping spaces of the modules over a semifree algebra have small models. -/
theorem exists_small_homSpace_moduleCategory (a b : (moduleCategory R) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (moduleCategory R) a b), SSet.IsWeakEquivalence f := by
  obtain ⟨Y, hY, f, hf⟩ := exists_small_homSpace_semifreeModules R
    ((moduleNerveIso R).inv.app _ a) ((moduleNerveIso R).inv.app _ b)
  have := quasicategory_moduleCategory R
  have h := (exists_small_homSpace_iff_of_trivialFibration
    (π := (moduleNerveIso R).hom) (fun _ _ _ _ => inferInstance) _ _).1 ⟨Y, hY, f, hf⟩
  rwa [(moduleNerveIso R).inv_hom_id_app_apply _ a,
    (moduleNerveIso R).inv_hom_id_app_apply _ b] at h

variable [CharZero k]

/-- A small set of compact modules that detects invertible edges makes the modules
presentable. -/
theorem isPresentable_moduleCategory_of_detecting {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (G₀ : Set ((moduleCategory R) _⦋0⦌)) [Small.{u} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{u} κ g) (hdet : DetectsInvertible G₀) :
    ∃ h : Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h := by
  have := quasicategory_moduleCategory R
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hC
    (exists_small_homSpace_moduleCategory R) hκ G₀ hG₀ hdet
  refine ⟨this, hC, exists_small_homSpace_moduleCategory R, κ, G, hκ, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hfil, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hfil, hk, hh.sset, ha⟩

end DerivedGeometry
