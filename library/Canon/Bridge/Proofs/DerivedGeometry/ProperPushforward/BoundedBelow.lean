import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.ProperPushforward.LeftExactExtension
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Functors that are equivalences on bounded below objects

Let `F` be a t-exact functor that preserves small colimits and is an equivalence on the objects with
each lower bound, as that from ind-coherent to quasi-coherent sheaves.  It is bijective on maps from
any object to a bounded below one.  In an Ind-completion an object has the lower bound of its image
as soon as `F` is bijective on the maps to it from the values of the completion.

## Main results

* `InfinityCat.bijective_map_of_mem_coconnectiveUpTo`: maps to bounded below objects.
* `InfinityCat.IsIndCompletion.mem_coconnectiveUpTo`: objects that are bounded below.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityFoundations

noncomputable section

namespace InfinityCat

section Maps

variable {C D : SSet.{u}} {P Q : Set (C _⦋0⦌)} {P' Q' : Set (D _⦋0⦌)}

/-- **Maps to bounded below objects.**  A t-exact functor preserving small colimits that is an
equivalence on the objects with each lower bound is bijective on maps from any object to a bounded
below one. -/
theorem bijective_map_of_mem_coconnectiveUpTo [UnivLE.{w, u}] (hC : IsTStructure C P Q)
    (hD : IsTStructure D P' Q') {F : C ⟶ D} (hex : IsTExact F P Q P' Q')
    (heq : ∀ n : ℤ, IsEquivalenceBetween F (coconnectiveUpTo C Q (-n))
      (coconnectiveUpTo D Q' (-n)))
    (hF : SSet.PreservesSmallColimits.{w} F) (hcC : SSet.IsCocomplete.{w} C) {n : ℤ} {y : C _⦋0⦌}
    (hy : y ∈ coconnectiveUpTo C Q (-n)) (x : C _⦋0⦌) :
    Function.Bijective ((hoFunctor.map F).toFunctor.map : (hoObj x ⟶ hoObj y) → _) := by
  have hsC := hC.isStableCategory
  have hsD := hD.isStableCategory
  have := hsC.quasicategory
  have := hsD.quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor C hsC
  obtain ⟨_, _, _, _, _, ψ, _, hdist'⟩ := exists_isTriangulated_hoFunctor D hsD
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hsD.exists_zero φ ψ
    hsC.exists_zero (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  obtain ⟨t, hle, hge⟩ := hC.exists_homotopy_tStructure hdist
  obtain ⟨t', hle', hge'⟩ := hD.exists_homotopy_tStructure hdist'
  let T := (hoFunctor.map F).toFunctor
  have hQ : ∀ m : ℤ, coconnectiveUpTo C Q (-m) = {x | t.ge m (hoObj x)} := fun m => by
    rw [← coconnectiveUpTo_neg_ge_eq φ hsC t m]
    exact congrArg (coconnectiveUpTo C · (-m)) (Set.ext fun x => (hge x).symm)
  refine ProperPushforward.bijective_map_of_plus t t' T (fun X m hX => ?_) (fun X m hX => ?_)
    (fun m X Y hX hY => ?_) (hoObj x) (Y := hoObj y) ⟨n, ⟨(hQ n).subset hy⟩⟩
  · exact ((t'.isLE_shift_iff (T.obj X) m m 0).1 ⟨(t'.le 0).prop_of_iso ((T.commShiftIso m).app X)
      ((hle' _).2 (hex.1 _ ((hle _).1 (t.le_shift m m 0 (add_zero m) X hX))))⟩).le
  · exact ((t'.isGE_shift_iff (T.obj X) m m 0).1 ⟨(t'.ge 0).prop_of_iso ((T.commShiftIso m).app X)
      ((hge' _).2 (hex.2 _ ((hge _).1 (t.ge_shift m m 0 (add_zero m) X hX))))⟩).ge
  · exact (SatakeTheory.OneLabel.isEquivalenceOnto_of_isEquivalenceBetween (heq m)).bijective
      ((hQ m).superset hX) ((hQ m).superset hY)

end Maps

section Completion

variable {A C D : SSet.{w + 1}} {P Q : Set (C _⦋0⦌)} {P' Q' : Set (D _⦋0⦌)}

/-- **Lower bounds are seen by the image.**  An object of an Ind-completion has the lower bound of
its image if the functor is bijective on the maps to it from each value of the completion. -/
theorem IsIndCompletion.mem_coconnectiveUpTo {j : A ⟶ C} (hj : IsIndCompletion.{w} j)
    (hA : SSet.IsStableCategory A) (hC : IsTStructure C P Q) (hD : IsTStructure D P' Q')
    {F : C ⟶ D} (hex : IsTExact F P Q P' Q')
    (heq : ∀ n : ℤ, IsEquivalenceBetween F (coconnectiveUpTo C Q (-n))
      (coconnectiveUpTo D Q' (-n)))
    (hF : SSet.PreservesSmallColimits.{w} F) (hcC : SSet.IsCocomplete.{w} C) {n : ℤ} {y : C _⦋0⦌}
    (h : ∀ a, Function.Bijective
      ((hoFunctor.map F).toFunctor.map : (hoObj (j.app _ a) ⟶ hoObj y) → _))
    (hy : F.app _ y ∈ coconnectiveUpTo D Q' (-n)) : y ∈ coconnectiveUpTo C Q (-n) := by
  have hsC := hC.isStableCategory
  have := hsC.quasicategory
  have := hD.isStableCategory.quasicategory
  let T := (hoFunctor.map F).toFunctor
  obtain ⟨Z, hZ, ⟨e⟩⟩ := (SatakeTheory.OneLabel.isEquivalenceOnto_of_isEquivalenceBetween
    (heq n)).exists_iso (b := hoObj (F.app _ y)) hy
  have hbij := bijective_map_of_mem_coconnectiveUpTo hC hD hex heq hF hcC hZ
  obtain ⟨v, hv⟩ := (hbij y).2 e.inv
  have : IsIso v := hj.isIso_of_bijective hA hsC v fun a => by
    refine (Function.Bijective.of_comp_iff' (hbij (j.app _ a)) _).1 ?_
    have e₁ : (T.map : (hoObj (j.app _ a) ⟶ hoObj Z.as.as) → _) ∘ (fun f => f ≫ v) =
        (fun f => f ≫ e.inv) ∘ T.map := funext fun f => (T.map_comp f v).trans
          (congrArg (T.map f ≫ ·) hv)
    exact e₁ ▸ (Iso.homToEquiv e.symm).bijective.comp (h a)
  obtain ⟨x, hx, hs⟩ := hZ
  exact ⟨x, hx, IsShift.of_iso hsC (Iso.refl _) (asIso v).symm hs⟩

end Completion

end InfinityCat

end
