import Canon.HigherFusion.Condensation.Proofs.Interface
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.HigherFusion.Condensation.Proofs.Calculus.Retract

/-!
# Condensation complete spaces are absolute

When restriction along fully faithful maps exhausted by condensates is an equivalence into every
condensation complete target, a fully faithful map between condensation complete spaces whose
target consists of condensates of the image has a homotopy inverse on objects, so it is a
Dwyer–Kan equivalence: condensates in such spaces are unique.

## Main results

* `HigherFusion.Condensation.isAbsolute_of_restrictionEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Under restriction equivalences in fewer directions, a complete and condensation complete
space is absolute. -/
theorem isAbsolute_of_restrictionEquivalence : ∀ {n : ℕ} (R : NUpleSimplicialSpace.{u} n),
    IsCompleteNFoldSegal R → IsCondensationComplete R →
      (∀ m < n, RestrictionEquivalence.{u} m) → IsAbsolute R
  | 0, _, _, _, _ => trivial
  | n + 1, R, hR, hc, hU => by
    refine ⟨fun R' f hR' hc' hf hf' => ⟨fun y => ?_, hf⟩, fun x y =>
      isAbsolute_of_restrictionEquivalence _ (isCompleteNFoldSegal_homSpace hR x y) (hc.1 x y)
        fun m hm => hU m (Nat.lt_succ_of_lt hm)⟩
    have hu := hU n (Nat.lt_succ_self n)
    obtain ⟨c, hc₁⟩ := (hu R R' R f hR hR' hR hc hf hf').bijective_mapπ₀.2
      (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 R)))
    obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc₁
    have h₂ : SSet.π₀.mk ((coherentNat.postcomp R' f).app (op ⦋0⦌) r) =
        SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 R')) := by
      apply (hu R R' R' f hR hR' hR' hc' hf hf').bijective_mapπ₀.1
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk,
        show (coherentNat.precomp f R').app (op ⦋0⦌) ((coherentNat.postcomp R' f).app (op ⦋0⦌) r) =
          (coherentNat.postcomp R f).app (op ⦋0⦌) ((coherentNat.precomp f R).app (op ⦋0⦌) r) from
            congrArg (fun t => t.app (op ⦋0⦌) r) (coherentNat.precomp_postcomp f f).symm,
        coherentNat.precomp_ofNatTrans, Category.comp_id, ← SSet.mapπ₀_mk, hc₁, SSet.mapπ₀_mk,
        coherentNat.postcomp_ofNatTrans, Category.id_comp]
    refine ⟨(coherentNat.evalAt (op (zeroIndex (n + 1))) y).app (op ⦋0⦌) r, ?_⟩
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hR' _ _).2 ?_
    have h₃ := congrArg (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex (n + 1))) y)) h₂
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans] at h₃
    refine Eq.trans ?_ h₃
    exact congrArg SSet.π₀.mk
      (congrArg (fun t => t.app (op ⦋0⦌) r) (coherentNat.postcomp_evalAt f _ y)).symm

end HigherFusion.Condensation
