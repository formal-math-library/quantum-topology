/-
The functional of copies of a manifold on threaded copies of a link.
-/
import Canon.Bridge.Proofs.TQFT.ClosedFunctional
import Canon.Bridge.Proofs.TQFT.Copies
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport

/-!
# Threaded copies of a link in copies of a manifold

A framed link of a manifold gives copies of itself in copies of the manifold, and the functional
of the copies takes on them, threaded, the product of the values of the functional of the
manifold.

## Main results

* `Canon.exists_copiesLink`
* `Canon.apply_threadEach_copies`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {A : ClosedOrientedManifold 3}

/-- A first copy and `k` further ones are `k + 1` copies. -/
private def copiesSplit (k n : ℕ) : Fin n ⊕ Fin k × Fin n ≃ Fin (k + 1) × Fin n where
  toFun := Sum.elim (fun i => (0, i)) fun q => (q.1.succ, q.2)
  invFun q := Fin.cases (Sum.inl q.2) (fun i => Sum.inr (i, q.2)) q.1
  left_inv := by rintro (i | ⟨i, j⟩) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    induction i using Fin.cases <;> rfl

/-- The copies of a link in the copies of a manifold. -/
theorem exists_copiesLink (K : FramedLink (𝓡 3) A.carrier) : ∀ k : ℕ,
    ∃ (L : FramedLink (𝓡 3) (A.copies k).carrier)
      (idx : Fin L.numComponents ≃ Fin k × Fin K.numComponents),
      ∀ j t, L.band j t =
        tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl (idx j).1) (K.band (idx j).2 t)
  | 0 => ⟨FramedLink.emptyLink _ _, Equiv.equivOfIsEmpty (Fin 0) _, fun j => j.elim0⟩
  | k + 1 => by
    obtain ⟨L, idx, hL⟩ := exists_copiesLink K k
    let hl := A.orientation.isOrientationPreserving_inl (A.copies k).orientation
    let hr := A.orientation.isOrientationPreserving_inr (A.copies k).orientation
    refine ⟨(K.map (ContMDiff.inl (M' := (A.copies k).carrier)) Sum.inl_injective
        hl.injective_mfderiv).union
      (L.map (ContMDiff.inr (M := A.carrier)) Sum.inr_injective hr.injective_mfderiv) ?_,
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) idx).trans
        (copiesSplit k K.numComponents))), ?_⟩
    · rw [FramedLink.image_map, FramedLink.image_map]
      exact isCompl_range_inl_range_inr.disjoint.mono (image_subset_range _ _)
        (image_subset_range _ _)
    · refine fun j => Fin.addCases (m := K.numComponents) (n := L.numComponents)
        (fun i t => ?_) (fun i t => ?_) j
      · refine (congrFun (Fin.append_left (m := K.numComponents) (n := L.numComponents) _ _ i)
          t).trans ?_
        refine Eq.trans ?_ (congrArg (fun q : Fin (k + 1) × Fin K.numComponents =>
          tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl q.1) (K.band q.2 t))
            (congrArg (fun q => copiesSplit k K.numComponents
              (Equiv.sumCongr (Equiv.refl _) idx q)) (finSumFinEquiv_symm_apply_castAdd i)).symm)
        rfl
      · refine (congrFun (Fin.append_right (m := K.numComponents) (n := L.numComponents) _ _ i)
          t).trans ?_
        refine Eq.trans ?_ (congrArg (fun q : Fin (k + 1) × Fin K.numComponents =>
          tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl q.1) (K.band q.2 t))
            (congrArg (fun q => copiesSplit k K.numComponents
              (Equiv.sumCongr (Equiv.refl _) idx q)) (finSumFinEquiv_symm_apply_natAdd i)).symm)
        show tangentMap (𝓡 3) (𝓡 3) Sum.inr (L.band i t) = _
        rw [hL i t]
        exact (tangentMap_comp_at (g := (Sum.inr : _ → A.carrier ⊕ (A.copies k).carrier))
          (K.band (idx i).2 t) (mdifferentiableAt_inr _)
          ((A.isLocalDiffeomorph_copiesIncl (idx i).1 _).mdifferentiableAt (by simp))).symm

/-- On threaded copies of a link the functional of the copies is the product of the values of the
functional of the manifold. -/
theorem apply_threadEach_copies (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {ΦA : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} (hA : IsClosedFunctional θ p ΦA)
    (K : FramedLink (𝓡 3) A.carrier) :
    ∀ (k : ℕ) {Φ : SkeinModule (A.copies k).orientation ℂ a →ₗ[ℂ] ℂ},
      IsClosedFunctional θ p Φ → ∀ (L : FramedLink (𝓡 3) (A.copies k).carrier)
        (idx : Fin L.numComponents ≃ Fin k × Fin K.numComponents),
        (∀ j t, L.band j t =
          tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl (idx j).1) (K.band (idx j).2 t)) →
        ∀ P : Fin k → Fin K.numComponents → ℂ[X],
          Φ (SkeinModule.threadEach (A.copies k).orientation a L
            fun j => P (idx j).1 (idx j).2) =
          ∏ i, ΦA (SkeinModule.threadEach A.orientation a K (P i))
  | 0, Φ, hΦ, L, idx, _, P => by
    have : IsEmpty (Fin L.numComponents) := idx.isEmpty
    rw [SkeinModule.threadEach, Fintype.prod_empty]
    simp [hΦ.apply_of_isEmpty hp ha hθ]
  | k + 1, Φ, hΦ, L, idx, hL, P => by
    obtain ⟨L', idx', hL'⟩ := exists_copiesLink K k
    obtain ⟨Φ', hΦ'⟩ := exists_closedFunctional hp ha hθ (A.copies k)
    let hl := A.orientation.isOrientationPreserving_inl (A.copies k).orientation
    let hr := A.orientation.isOrientationPreserving_inr (A.copies k).orientation
    have hd : Disjoint (K.map (ContMDiff.inl (M' := (A.copies k).carrier)) Sum.inl_injective
        hl.injective_mfderiv).image
        (L'.map (ContMDiff.inr (M := A.carrier)) Sum.inr_injective hr.injective_mfderiv).image := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact isCompl_range_inl_range_inr.disjoint.mono (image_subset_range _ _)
        (image_subset_range _ _)
    set U := (K.map (ContMDiff.inl (M' := (A.copies k).carrier)) Sum.inl_injective
      hl.injective_mfderiv).union
      (L'.map (ContMDiff.inr (M := A.carrier)) Sum.inr_injective hr.injective_mfderiv) hd
    let e : Fin U.numComponents ≃ Fin L.numComponents :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) idx').trans
        (copiesSplit k K.numComponents)) |>.trans idx.symm
    have he₁ : ∀ i : Fin K.numComponents,
        idx (e (Fin.castAdd L'.numComponents i)) = (0, i) := fun i => by
      refine (idx.apply_symm_apply _).trans ?_
      exact congrArg (fun q => copiesSplit k K.numComponents
        (Equiv.sumCongr (Equiv.refl _) idx' q)) (finSumFinEquiv_symm_apply_castAdd i)
    have he₂ : ∀ i : Fin L'.numComponents,
        idx (e (Fin.natAdd K.numComponents i)) = ((idx' i).1.succ, (idx' i).2) := fun i => by
      refine (idx.apply_symm_apply _).trans ?_
      exact congrArg (fun q => copiesSplit k K.numComponents
        (Equiv.sumCongr (Equiv.refl _) idx' q)) (finSumFinEquiv_symm_apply_natAdd i)
    have key : SkeinModule.threadEach (A.disjointUnion (A.copies k)).orientation a U
        (Fin.append (P 0) fun j => P (idx' j).1.succ (idx' j).2) =
        SkeinModule.threadEach (A.disjointUnion (A.copies k)).orientation a L
          fun j => P (idx j).1 (idx j).2 := by
      refine Eq.trans (congrArg _ (funext fun j => ?_))
        (SkeinModule.threadEach_of_band_eq e.symm (fun _ => false) (fun c t => ?_) _)
      · show _ = P (idx (e j)).1 (idx (e j)).2
        refine Fin.addCases (m := K.numComponents) (n := L'.numComponents)
          (fun i => ?_) (fun i => ?_) j
        · exact (Fin.append_left ..).trans (congrArg (fun q => P q.1 q.2) (he₁ i)).symm
        · exact (Fin.append_right ..).trans (congrArg (fun q => P q.1 q.2) (he₂ i)).symm
      · obtain ⟨c, rfl⟩ := e.surjective c
        rw [e.symm_apply_apply]
        show U.band c t = L.band (e c) t
        rw [hL]
        refine Fin.addCases (m := K.numComponents) (n := L'.numComponents)
          (fun i => ?_) (fun i => ?_) c
        · refine (congrFun (Fin.append_left (m := K.numComponents) (n := L'.numComponents) _ _ i)
            t).trans ?_
          exact (congrArg (fun q : Fin (k + 1) × Fin K.numComponents =>
            tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl q.1) (K.band q.2 t)) (he₁ i)).symm
        · refine (congrFun (Fin.append_right (m := K.numComponents) (n := L'.numComponents) _ _ i)
            t).trans ?_
          refine Eq.trans ?_ (congrArg (fun q : Fin (k + 1) × Fin K.numComponents =>
            tangentMap (𝓡 3) (𝓡 3) (A.copiesIncl q.1) (K.band q.2 t)) (he₂ i)).symm
          show tangentMap (𝓡 3) (𝓡 3) Sum.inr (L'.band i t) = _
          rw [hL' i t]
          exact (tangentMap_comp_at (g := (Sum.inr : _ → A.carrier ⊕ (A.copies k).carrier))
            (K.band (idx' i).2 t) (mdifferentiableAt_inr _)
            ((A.isLocalDiffeomorph_copiesIncl (idx' i).1 _).mdifferentiableAt (by simp))).symm
    refine (congrArg Φ key.symm).trans ?_
    refine (congrArg Φ (SkeinModule.threadEach_union_map K L' (P 0)
      (fun j => P (idx' j).1.succ (idx' j).2) _ _ hl _ _ hr
      isCompl_range_inl_range_inr.disjoint hd)).trans ?_
    rw [Fin.prod_univ_succ, ← apply_threadEach_copies hp ha hθ hA K k hΦ' L' idx' hL'
        fun i => P i.succ]
    exact closedFunctional_union₂ hp ha hθ hA hΦ' hΦ _ _

end Canon

end
