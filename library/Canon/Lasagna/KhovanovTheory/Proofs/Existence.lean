/-
A lasagna algebra of gl₂ Khovanov–Rozansky homology exists.
-/
import Canon.Bridge.Proofs.KhRTwo.Clauses.Reading
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.Exists
import Canon.Lemmas.Lasagna.FoamReading
import Canon.Models.FurtherNotions.FoamAlgebra.SplitDiagrams

/-!
# A lasagna algebra of `gl₂` Khovanov–Rozansky homology

Over a field of characteristic zero the algebra of the homology of `gl₂` foams has the properties of
`KhR₂`: under the comparison of foam homology with Khovanov homology of the mirror image the maps of
cobordisms agree up to signs.

## Main results

* `Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra`: foam homology is `KhR₂`.
* `Lasagna.GlTwo.exists_isKhRTwo`.
-/

noncomputable section

namespace Lasagna.GlTwo

/-- **The algebra of the homology of `gl₂` foams is `KhR₂`.** -/
theorem isKhRTwo_of_isFoamKhRAlgebra {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : FoamCat.IsFoamKhRAlgebra A) : A.IsKhRTwo :=
  ⟨exists_foamReading hA, fun so => KhRTwo.exists_isFunctorial so hA,
    fun _ hU => KhRTwo.exists_isFrobeniusReading hA hU,
    fun _ _ _ hE _ => KhRTwo.bijective_totalEvaluate_of_isSplit hA hE⟩

/-- **A lasagna algebra of `KhR₂` exists.** -/
theorem exists_isKhRTwo (k : Type) [Field k] [CharZero k] :
    ∃ A : Theory.{0} k 2, A.IsKhRTwo :=
  (KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl).imp fun _ =>
    isKhRTwo_of_isFoamKhRAlgebra

end Lasagna.GlTwo

end
