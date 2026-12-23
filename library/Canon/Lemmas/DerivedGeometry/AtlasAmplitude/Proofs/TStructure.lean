import Canon.Bridge.Proofs.DerivedGeometry.ArtinStackTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SmoothDescentTStructure
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TStructures

/-!
# The t-structure of an Artin stack is read on any smooth atlas

Sheaves on an Artin stack have the t-structure whose connective objects are the sheaves with
connective pullback to every affine.  A sheaf lies in one of its degrees exactly when its pullback
to a smooth atlas does.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.5.4.

## Main results

* `DerivedGeometry.Prestack.isTStructure_atlas`: the t-structure.
* `DerivedGeometry.Prestack.mem_atlasCoconnective_iff_forall_subsingleton`: the objects in degrees
  at most `d`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat LanglandsSpectral

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {ι : Type (u + 1)}
  {v : ι → Y.points _⦋0⦌}

/-- **The t-structure of an Artin stack, read on an atlas.**  The connective sheaves, those with
connective pullback to every affine, are those with connective pullback to the atlas, and the
coconnective objects of their t-structure are the sheaves with coconnective pullback to it. -/
theorem isTStructure_atlas (hY : IsArtinStack Y) (hv : IsSmoothAtlas Y v) :
    atlasConnective Y v = connectiveSheaves Y ∧
      IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) (atlasCoconnective Y v) := by
  obtain ⟨P, Q, h, hPQ⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  obtain ⟨rfl, rfl⟩ := hPQ ι v hv
  have h' := (connectiveSheaves_eq_atlasConnective hv).symm
  exact ⟨h', h' ▸ h⟩

/-- **The sheaves in degrees at most `d`**: the pullback to a smooth atlas of an Artin stack lies in
degrees at most `d` exactly when every map to the sheaf from a connective sheaf shifted by `d + 1`
is zero. -/
theorem mem_atlasCoconnective_iff_forall_subsingleton (hY : IsArtinStack Y)
    (hv : IsSmoothAtlas Y v) (d : ℤ) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ atlasCoconnective Y v d ↔
      ∀ G ∈ connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) (d + 1),
        Subsingleton (hoObj G ⟶ hoObj F) := by
  have h := (isTStructure_atlas hY hv).2
  refine Iff.trans ?_ (SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h d F)
  have hC := h.isStableCategory
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨t, -, hQ⟩ := h.exists_homotopy_tStructure (φ := suspensionShiftIso hC) fun T => Iff.rfl
  have h₀ := coconnectiveUpTo_neg_ge_eq (suspensionShiftIso hC) hC t (-d)
  rw [neg_neg, show {x | t.ge 0 (hoObj x)} = atlasCoconnective Y v from Set.ext hQ] at h₀
  rw [h₀, Set.mem_ofPred_eq, ← t.shift_ge (-d) 0 (-d) (add_zero _)]
  refine Iff.trans (forall_congr' fun i => exists_congr fun w => and_congr_right fun _ => ?_)
    (hQ ((hoObj F)⟦-d⟧).as.as).symm
  have key := homologyVanishes_valueTuple_shift_iff (suspensionShiftIso hC) (hoObj F) w (-d)
  refine ⟨fun H a n hn => (key n).2 (fun b => H b _ (by omega)) a, fun H a n hn => ?_⟩
  have := (key (n - d)).1 (fun b => H b _ (by omega)) a
  rwa [sub_neg_eq_add, sub_add_cancel] at this

end DerivedGeometry.Prestack

end
