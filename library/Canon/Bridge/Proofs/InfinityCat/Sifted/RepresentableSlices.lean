import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.InfinityCat.SiftedCocompletion
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# The slices of the sifted cocompletion over its members

Let `j : C ⟶ P(C)` factor through `P_Σ(C)` by a map preserving finite coproducts, as a Yoneda
embedding does.  Then for a presheaf `X` in `P_Σ(C)` the slice `C ×_{P(C)} P(C)_{/X}` is sifted.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15 (proof).

## Main results

* `InfinityCat.isSifted_comma_of_mem_siftedCocompletion`
-/

universe w

open CategoryTheory Simplicial Opposite SSet
open InfinityCat.KanExtensions (comma)

noncomputable section

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- The slices of representable presheaves over a member of the sifted cocompletion are sifted. -/
theorem isSifted_comma_of_mem_siftedCocompletion (hC : HasFiniteCoproducts C)
    {j : C ⟶ presheaves.{w} C} {j' : C ⟶ (siftedCocompletion C : SSet.{w + 1})}
    (h : j' ≫ (siftedCocompletion C).ι = j) (hj' : PreservesFiniteCoproducts j')
    {X : (presheaves.{w} C) _⦋0⦌} (hX : X ∈ (siftedCocompletion C).obj (op ⦋0⦌)) :
    IsSifted (comma j X) := by
  subst h
  have : Quasicategory (siftedCocompletion C : SSet.{w + 1}) :=
    Export.Higher.quasicategory_fullSubcomplex _
  let x : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌ := ⟨X, hX⟩
  let m : comma j' x ⟶ comma (j' ≫ (siftedCocompletion C).ι) X :=
    commaMapTarget j' (siftedCocompletion C).ι x
  have : IsIso m := isIso_commaMapTarget j' (SSet.isFullInclusion_infinityCat_fullSubcomplex _) x
  exact (isSifted_comma j' hC hj' x).of_iso (asIso m)

end InfinityCat

end
