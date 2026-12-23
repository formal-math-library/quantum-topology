/-
The half twist strip in the block of the triples.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwist
import Canon.FoamCategories.Webster.Proofs.RedCut.Transfer
import Canon.Lemmas.FloerLinks.Webster.Moves.StripCut
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTransport

/-!
# The half twist in the block of the triples

The block of the triples is the part of the cut quotient under a central idempotent that the
reflection fixes. So its strip between an order of the red colours and the reversed order is
tilting on both sides, as it is in the cut quotient.

## Main statements

* `FloerLinks.Webster.RedCut.isTiltingBimodule_blockUnit`: the strip of the block is tilting.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedCut

universe u v

open MulOpposite
open Canon.Stendhal (finP finContent redQuotientMap)
open Canon.KLR (Seq)
open Canon.KLR.SizeAlgebra
open RedKLR RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ}

/-- An order of the red colours read backwards. -/
theorem reverse_orderList (π : Equiv.Perm (Fin l)) :
    (orderList (I := I) (π⁻¹).toEmbedding).reverse =
      orderList (I := I) ((Fin.revPerm * π)⁻¹).toEmbedding := by
  rw [orderList, orderList, ← List.map_reverse, List.finRange_reverse, List.map_map]
  exact List.map_congr_left fun m _ => by simp [mul_inv_rev]

variable [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {lam : Fin l → I → ℕ} {μ : I →₀ ℕ} {n : ℕ}
  (h : Canon.KLR.size μ + l = n)

/-- The weight of the triples is cut out by the lists of its content. -/
theorem cutValue_one_eq_cornerIdem :
    cutValue P lam h 1 = cutMap (finP P lam) (redColours I l) n (cornerIdem (finP P lam) n
      {L | ∃ s : Seq (finContent (ℓ := l) μ h).1, s.1 = L}) := by
  rw [← map_one (redQuotientMap P lam μ), cutValue_mk, map_one]
  congr 1
  funext ν
  rcases eq_or_ne ν (finContent μ h) with rfl | hne
  · rw [Pi.single_eq_same, cornerIdem, ← Canon.KLR.sum_e]
    exact Finset.sum_congr rfl fun s _ => (if_pos ⟨s, rfl⟩).symm
  · rw [Pi.single_eq_of_ne hne, cornerIdem]
    refine (Finset.sum_eq_zero fun s _ => if_neg fun ⟨t, ht⟩ => hne (Subtype.ext ?_)).symm
    rw [← Finsupp.toMultiset_toFinsupp ν.1, ← Finsupp.toMultiset_toFinsupp (finContent μ h).1,
      ← s.2, ← t.2, ht]

/-- The half twist is tilting on the part of the weight of the triples. -/
theorem isTiltingBimodule_cutValue (hB : HasBlackEnds (finP P lam) (redColours I l))
    (hR : HasRedSweeps (finP P lam) (redColours I l)) (π : Equiv.Perm (Fin l)) :
    haveI := SMulCommClass.symm (isIdempotentElem_cutValue_orderUnit P lam h π).Corner
      (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π)).Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h π)
        (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π)))
    IsTiltingBimodule (isIdempotentElem_cutValue_orderUnit P lam h π).Corner
      (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π)).Corner
      (Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h π)
        (NonUnitalRingHom.id _)
        (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π))) := by
  have hz : IsIdempotentElem (cutValue P lam h 1) := by
    rw [IsIdempotentElem, ← cutValue_mul, mul_one]
  have hcut : ∀ (p q : CutAlgebra (finP P lam) (redColours I l) n) (hp : IsIdempotentElem p)
      (hq : IsIdempotentElem q) p' q' (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q'),
      p' = p * cutValue P lam h 1 → q' = q * cutValue P lam h 1 →
      IsExtFullStrip hp hq → IsExtFullStrip hp' hq' := by
    rintro p q hp hq _ _ hp' hq' rfl rfl hf
    exact hf.cut hz (commute_cutValue_one h)
  have hrev : ∀ w : Equiv.Perm (Fin l), IsExtFullStrip
      (isIdempotentElem_cutValue_orderUnit P lam h w)
      (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * w)) := fun w =>
    hcut _ _ _ _ _ _ _ _ (cutValue_orderUnit h w)
      (by rw [cutValue_orderUnit h, ← reverse_orderList])
      (isExtFullStrip_reverse hB hR n (orderList (I := I) (w⁻¹).toEmbedding)
        ((List.nodup_finRange l).map (Sum.inr_injective.comp (w⁻¹).injective))
        fun a ha => by obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha; exact ⟨_, rfl⟩)
  obtain ⟨φ, -, hφ, -⟩ := exists_cutFlip (finP P lam) (redColours I l) n
  have hfix : ∀ w, φ (cutValue P lam h (orderUnit P lam μ w)) =
      op (cutValue P lam h (orderUnit P lam μ w)) := fun w => by
    rw [cutValue_orderUnit, ← (commute_cutValue_one h _).eq, map_mul, hφ,
      cutValue_one_eq_cornerIdem h, hφ, ← op_mul, ← cutValue_one_eq_cornerIdem h,
      (commute_cutValue_one h _).eq]
  have hrev' : ∀ w w' : Equiv.Perm (Fin l), Fin.revPerm * w = w' → IsExtFullStrip
      (isIdempotentElem_cutValue_orderUnit P lam h w)
      (isIdempotentElem_cutValue_orderUnit P lam h w') := by
    rintro w _ rfl
    exact hrev w
  exact isTiltingBimodule_of_flip φ (hfix _) (hfix _) (hrev π)
    (hrev' _ _ (Equiv.ext fun m => Fin.rev_rev (π m)))

/-- The value of the inverse corner isomorphism. -/
theorem val_blockToCut_symm (w : Equiv.Perm (Fin l))
    (c : (isIdempotentElem_cutValue_orderUnit P lam h w).Corner) :
    ((blockToCut P lam h w).symm c).val = cutProj P lam h c.val := by
  obtain ⟨c, rfl⟩ := (blockToCut P lam h w).surjective c
  rw [RingEquiv.symm_apply_apply, val_blockToCut, cutProj_blockValue]

/-- The strips of the block are those under the central idempotent. -/
def cutToBlockStrip (w w' : Equiv.Perm (Fin l)) :
    Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h w)
        (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h w') ≃+
      Strip (NonUnitalRingHom.id (CutBlock P lam μ))
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w)
        (NonUnitalRingHom.id _)
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w') where
  toFun x := Strip.mk (cutProj P lam h x.val)
    (by
      show blockUnit P lam μ w * _ = _
      rw [blockUnit, ← cutProj_cutValue h, ← map_mul]
      exact congrArg _ x.left_val)
    (by
      show _ * blockUnit P lam μ w' = _
      rw [blockUnit, ← cutProj_cutValue h, ← map_mul]
      exact congrArg _ x.val_right)
  invFun y := Strip.mk (blockValue P lam h y.val)
    (by
      show cutValue P lam h (orderUnit P lam μ w) * blockValue P lam h y.val = _
      rw [← blockValue_blockMap, ← blockValue_mul]
      exact congrArg _ y.left_val)
    (by
      show blockValue P lam h y.val * cutValue P lam h (orderUnit P lam μ w') = _
      rw [← blockValue_blockMap, ← blockValue_mul]
      exact congrArg _ y.val_right)
  left_inv x := Strip.ext <| by
    show blockValue P lam h (cutProj P lam h x.val) = x.val
    rw [blockValue_cutProj, ← x.left_val, ← mul_assoc]
    exact congrArg (· * x.val) (show cutValue P lam h 1 * cutValue P lam h (orderUnit P lam μ w) =
      cutValue P lam h (orderUnit P lam μ w) by rw [← cutValue_mul, one_mul])
  right_inv y := Strip.ext (cutProj_blockValue h y.val)
  map_add' x y := Strip.ext (map_add (cutProj P lam h) x.val y.val)

/-- **The half twist strip of the block is tilting on both sides.** -/
theorem isTiltingBimodule_blockUnit (hB : HasBlackEnds (finP P lam) (redColours I l))
    (hR : HasRedSweeps (finP P lam) (redColours I l)) (π : Equiv.Perm (Fin l)) :
    haveI := SMulCommClass.symm
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π).Corner
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π)).Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id (CutBlock P lam μ))
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π)
        (NonUnitalRingHom.id _)
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π)))
    IsTiltingBimodule (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π).Corner
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π)).Corner
      (Strip (NonUnitalRingHom.id (CutBlock P lam μ))
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π)
        (NonUnitalRingHom.id _)
        (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π))) := by
  have h : Canon.KLR.size μ + l = Canon.KLR.size μ + l := rfl
  have := SMulCommClass.symm (isIdempotentElem_cutValue_orderUnit P lam h π).Corner
    (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π)).Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h π)
      (NonUnitalRingHom.id _) (isIdempotentElem_cutValue_orderUnit P lam h (Fin.revPerm * π)))
  have := SMulCommClass.symm
    (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π).Corner
    (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π)).Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id (CutBlock P lam μ))
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π)
      (NonUnitalRingHom.id _)
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (Fin.revPerm * π)))
  refine IsTiltingBimodule.of_semilinear (blockToCut P lam h π).symm
    (blockToCut P lam h (Fin.revPerm * π)).symm (cutToBlockStrip h π (Fin.revPerm * π))
    (fun a x => Strip.ext ?_) (fun b x => Strip.ext ?_) (isTiltingBimodule_cutValue h hB hR π)
  · show cutProj P lam h (a.val * x.val) = _ * cutProj P lam h x.val
    rw [map_mul]
    exact congrArg (· * _) (val_blockToCut_symm h π a).symm
  · show cutProj P lam h (x.val * b.val) = cutProj P lam h x.val * _
    rw [map_mul]
    exact congrArg (_ * ·) (val_blockToCut_symm h _ b).symm

end FloerLinks.Webster.RedCut

end
