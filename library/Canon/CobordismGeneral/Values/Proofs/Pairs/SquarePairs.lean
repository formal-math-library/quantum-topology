import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm

/-!
# Pairs with a cap as pairs with the cell attached to its boundary

When a cap is its boundary with a cell attached, a cap extending given data on the boundary is a
cell extending them on the boundary of the cell.  So pairs of a map out of `N` and a cap are pairs
of such a map and a cell, and the pairs form passes to the cell.  A condition on the cap becomes
one on pairs, as it depends on the data of the whole boundary.

## Main definitions

* `CobordismGeneral.Values.cellPairs sq v Z`: from pairs with a cap to pairs with the cell.
* `CobordismGeneral.Values.cellPairClasses sq v U`: the components of pairs with assembled cap in
  `U`.

## Main results

* `CobordismGeneral.Values.isIso_cellPairs`, `mk_mem_cellPairClasses_iff`
* `CobordismGeneral.Values.IsPairsForm.cell`: **the pairs form of the attached cell.**
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {Z : Local.Diagram n} {O B E Q N T : Local.Diagram n} {w : E ⟶ O} {i' : E ⟶ Q}
  {i : O ⟶ B} {c : Q ⟶ B}

/-- A map out of `N` and a cap, seen as that map and the cell of the cap. -/
def cellPairs (sq : IsPushout w i' i c) (v : O ⟶ N) (Z : Local.Diagram n) :
    pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) ⟶
      pullback (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z) :=
  pullback.map _ _ _ _ (𝟙 _) (mapSpace.precomp c Z) (mapSpace.precomp w Z)
    (by rw [Category.id_comp, Canon.mapSpace.precomp_comp])
    (by rw [← Canon.mapSpace.precomp_comp, sq.w, Canon.mapSpace.precomp_comp])

/-- The comparison keeps the map out of `N`. -/
theorem cellPairs_fst (sq : IsPushout w i' i c) (v : O ⟶ N) (Z : Local.Diagram n) :
    cellPairs sq v Z ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [cellPairs, pullback.lift_fst, Category.comp_id]

/-- The second part is the cell of the cap. -/
theorem cellPairs_snd (sq : IsPushout w i' i c) (v : O ⟶ N) (Z : Local.Diagram n) :
    cellPairs sq v Z ≫ pullback.snd _ _ = pullback.snd _ _ ≫ mapSpace.precomp c Z :=
  pullback.lift_snd _ _ _

/-- **Pairs with a cap are pairs with its cell.** -/
instance isIso_cellPairs (sq : IsPushout w i' i c) (v : O ⟶ N) (Z : Local.Diagram n) :
    IsIso (cellPairs sq v Z) := by
  have hp := ((IsPullback.of_hasPullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)).flip
    |>.paste_horiz (Canon.mapSpace.isPullback_precomp sq Z).flip).flip
  let e := hp.isoIsPullback _ _ (IsPullback.of_hasPullback
    (mapSpace.precomp v Z ≫ mapSpace.precomp w Z) (mapSpace.precomp i' Z))
  let f : pullback (mapSpace.precomp v Z ≫ mapSpace.precomp w Z) (mapSpace.precomp i' Z) ≅
      pullback (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z) :=
    pullback.congrHom (Canon.mapSpace.precomp_comp w v Z).symm rfl
  have h : cellPairs sq v Z = (e ≪≫ f).hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [cellPairs_fst, Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
        Category.comp_id]
      exact (hp.isoIsPullback_hom_fst _ _ _).symm
    · rw [cellPairs_snd, Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd,
        Category.comp_id]
      exact (hp.isoIsPullback_hom_snd _ _ _).symm
  rw [h]
  infer_instance

/-- The components of pairs with a cell whose assembled cap lies in `U`. -/
def cellPairClasses (sq : IsPushout w i' i c) (v : O ⟶ N)
    (U : Set (SSet.π₀ (mapSpace B Z))) :
    Set (SSet.π₀ (pullback (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z) : SSet.{0})) :=
  SSet.mapπ₀ (inv (cellPairs sq v Z)) ⁻¹' (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)

/-- A pair is in the chosen components exactly when a cap assembled from it is in `U`. -/
theorem mk_mem_cellPairClasses_iff (sq : IsPushout w i' i c) (v : O ⟶ N)
    (U : Set (SSet.π₀ (mapSpace B Z)))
    (y : (pullback (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z) : SSet.{0}) _⦋0⦌)
    (b : (mapSpace B Z) _⦋0⦌)
    (hi : (mapSpace.precomp i Z).app (op ⦋0⦌) b =
      (mapSpace.precomp v Z).app (op ⦋0⦌) ((pullback.fst (mapSpace.precomp (w ≫ v) Z)
          (mapSpace.precomp i' Z)).app (op ⦋0⦌) y))
    (hc : (mapSpace.precomp c Z).app (op ⦋0⦌) b =
      (pullback.snd (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌) y) :
    SSet.π₀.mk y ∈ cellPairClasses sq v U ↔ SSet.π₀.mk b ∈ U := by
  have hb : (inv (cellPairs sq v Z) ≫ pullback.snd _ _).app (op ⦋0⦌) y = b := by
    refine ((Types.isPullback_iff _ _ _ _).1
      ((Canon.mapSpace.isPullback_precomp sq Z).map ((evaluation _ _).obj (op ⦋0⦌)))).2.1 _ _
      ⟨?_, ?_⟩
    · change ((_ ≫ _) ≫ mapSpace.precomp i Z).app _ y = _
      rw [Category.assoc, ← pullback.condition, ← cellPairs_fst sq v Z,
        Category.assoc, IsIso.inv_hom_id_assoc]
      exact (NatTrans.comp_app_apply _ _ _ _).trans hi.symm
    · change ((_ ≫ _) ≫ mapSpace.precomp c Z).app _ y = _
      rw [Category.assoc, ← cellPairs_snd sq v Z, IsIso.inv_hom_id_assoc]
      exact hc.symm
  rw [cellPairClasses, Set.mem_preimage, Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← NatTrans.comp_app_apply, hb]

/-- **The pairs form of the attached cell.** If all maps out of `T` are pairs of a map out of `N`
and a cap in `U`, they are the pairs of a map out of `N` and a cell with assembled cap in `U`. -/
theorem IsPairsForm.cell (hZ : Canon.IsInjectivelyFibrant Z) [Mono i] [Mono i'] {v : O ⟶ N}
    {a : N ⟶ T} {cap : B ⟶ T} {hw : v ≫ a = i ≫ cap} {U : Set (SSet.π₀ (mapSpace B Z))}
    (hP : IsPairsForm hw U) (sq : IsPushout w i' i c) (hw' : (w ≫ v) ≫ a = i' ≫ c ≫ cap) :
    ∃ h, Canon.IsWeakEquivalence
      (componentsLift (cellPairClasses sq v U) (pairsMap hw' Z) h) := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have : Fibration (mapSpace.precomp i' Z) := Canon.mapSpace.fibration_precomp i' hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z))
  have : SSet.KanComplex (pullback (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp (w ≫ v) Z) (mapSpace.precomp i' Z))
  have he : pairsMap hw' Z ≫ inv (cellPairs sq v Z) = pairsMap hw Z := by
    rw [IsIso.comp_inv_eq]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, cellPairs_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, cellPairs_snd, pullback.lift_snd, pullback.lift_snd_assoc,
        Canon.mapSpace.precomp_comp]
  obtain ⟨h, hwe⟩ := hP
  exact ⟨fun z ↦ (by
      rw [cellPairClasses, Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, he]
      exact h z),
    Slices.isWeakEquivalence_componentsLift_preimage (.of_isIso _) _ he hwe _⟩

end CobordismGeneral.Values
