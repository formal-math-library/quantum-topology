import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Compact
import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.KappaCommutes

/-!
# A common degree of compactness for small families in the derived infinity-category

Every small family of objects of the derived infinity-category of a Grothendieck abelian category
is compact for one regular cardinal.

## Main results

* `InfinityCat.exists_cardinal_isCardinalCompact_derived`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- **Small families of objects are compact for one regular cardinal.** -/
theorem exists_cardinal_isCardinalCompact_derived {ι : Type w}
    (a : ι → (derivedInfinityCategory A) _⦋0⦌) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ i, SSet.IsCardinalCompact.{w} κ (a i) := by
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  obtain ⟨κ, hκ, -, hℵ, H⟩ :=
    exists_cardinal_homologyCommutes A (fun i => derivedUnderlying A (a i)) Cardinal.aleph0
  refine ⟨κ, hκ, fun i => isCardinalCompact_derived_of_homologyCommutes hℵ (a i) ?_⟩
  intro K hK hK' q hq T c hc R hR e he
  obtain ⟨hon, hinj⟩ := H i K hK hK' q hq T c hc R hR e he
  refine ⟨fun d t ht => ?_, fun d l z hz hlz => ?_⟩
  · obtain ⟨l, z, hz, w, hw⟩ := hon d t ht
    exact ⟨l, z, hz, w, hw⟩
  · obtain ⟨w, hw⟩ := hlz
    obtain ⟨j, f, h₀, h₁, w', hw'⟩ := hinj d l z hz ⟨w, hw⟩
    exact ⟨j, f, w', hw'⟩

end InfinityCat

end
