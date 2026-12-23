/-
The diagrams onto the block of the triples and onto one weight of the cut quotient, exactly.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.PullComp
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockProduct

/-!
# Exact maps onto parts of the cut quotient

The diagrams on a number of strands map onto the block of the triples, and onto the part that a
central idempotent of the cut quotient cuts out. Both maps carry the strips that start at an order
of red colours without repetition exactly.

## Main definitions

* `FloerLinks.Webster.RedCut.centralPart`: a ring onto the part of a central idempotent.
* `FloerLinks.Webster.RedStrip.toBlock`: the diagrams onto the block of the triples.

## Main statements

* `FloerLinks.Webster.RedCut.hasExactPull_centralPart`,
  `FloerLinks.Webster.RedStrip.hasExactPull_toBlock`: the exactness.
-/

noncomputable section

universe u v

open Canon.Stendhal (finP)
open Canon.KLR (SizeAlgebra)
open Canon.KLR.SizeAlgebra (cornerIdem)
open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance high] instBEqOfDecidableEq

namespace FloerLinks.Webster

namespace RedCut

variable {S : Type u} [Ring S] {c : S}

/-- A ring onto the part of a central idempotent. -/
def centralPart (hc : IsIdempotentElem c) (hcomm : ∀ z, Commute c z) : S →ₙ+* hc.Corner where
  toFun := IsIdempotentElem.Corner.mk' hc
  map_mul' a b := IsIdempotentElem.Corner.val_injective <| by
    simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mk']
    have h : ∀ z, c * z * c = c * z := fun z => by rw [mul_assoc, ← (hcomm z).eq, ← mul_assoc, hc.eq]
    rw [h, h, h, mul_assoc c a (c * b), ← mul_assoc a c b, ← (hcomm a).eq, mul_assoc c a b,
      ← mul_assoc c c, hc.eq]
  map_zero' := IsIdempotentElem.Corner.val_injective (by simp)
  map_add' a b := IsIdempotentElem.Corner.val_injective (by simp [mul_add, add_mul])

/-- The value of the part. -/
theorem val_centralPart (hc : IsIdempotentElem c) (hcomm : ∀ z, Commute c z) (z : S) :
    (centralPart hc hcomm z).val = c * z := by
  show c * z * c = c * z
  rw [mul_assoc, ← (hcomm z).eq, ← mul_assoc, hc.eq]

/-- It carries every strip exactly. -/
theorem hasExactPull_centralPart (hc : IsIdempotentElem c) (hcomm : ∀ z, Commute c z) {e g : S}
    (he : IsIdempotentElem e) (hg : IsIdempotentElem g) :
    HasExactPull (centralPart hc hcomm) he hg :=
  hasExactPull_of_section (AddMonoidHom.mk' (fun a : hc.Corner => a.val) fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun a => IsIdempotentElem.Corner.val_injective <| by
      rw [val_centralPart]
      exact IsIdempotentElem.Corner.mul_val a)
    (val_centralPart hc hcomm) hcomm he hg

/-- The diagrams onto the part of a central idempotent of the cut quotient, exactly from an order
without repetition. -/
theorem hasExactPull_centralPart_cutMap {I : Type u} [Fintype I] {k : Type v} [Field k]
    {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ}
    {c : CutAlgebra P red n} (hc : IsIdempotentElem c) (hcomm : ∀ z, Commute c z) {σ : List I}
    (hσ : σ.Nodup) (O : Set (List I)) :
    HasExactPull ((centralPart hc hcomm).comp (cutMap P red n))
      (isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ))
      (isIdempotentElem_cornerIdem (P := P) (n := n) O) :=
  (hasExactPull_centralPart hc hcomm _ _).comp (hasExactPull_cutMap hσ n O)

end RedCut

namespace RedStrip

open RedKLR RedCut

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I} {l : ℕ}
  (P : Canon.KLRParameters D k) (lam : Fin l → I → ℕ) {μ : I →₀ ℕ} {n : ℕ}
  (h : Canon.KLR.size μ + l = n)

/-- The diagrams onto the block of the triples. -/
def toBlock : SizeAlgebra (finP P lam) n →ₙ+* CutBlock P lam μ :=
  (cutProj P lam h).toRingHom.toNonUnitalRingHom.comp (cutMap (finP P lam) (redColours I l) n)

variable {P lam}

/-- The idempotent of an order goes to that of the block. -/
theorem toBlock_orderIdem (w : Equiv.Perm (Fin l)) :
    toBlock P lam h (cornerIdem (finP P lam) n
      (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding))) =
      blockUnit P lam μ w :=
  cutProj_cornerIdem h w

/-- **The diagrams onto the block carry the strips from an order without repetition exactly.** -/
theorem hasExactPull_toBlock {σ : List (I ⊕ Fin l)} (hσ : σ.Nodup) (O : Set (List (I ⊕ Fin l))) :
    HasExactPull (toBlock P lam h)
      (isIdempotentElem_cornerIdem (P := finP P lam) (n := n) (orderLists (redColours I l) σ))
      (isIdempotentElem_cornerIdem (P := finP P lam) (n := n) O) :=
  (hasExactPull_of_section (π := (cutProj P lam h).toRingHom.toNonUnitalRingHom)
    (blockValue P lam h).toAddMonoidHom (c := cutValue P lam h 1) (blockValue_mul h)
    (cutProj_blockValue h) (blockValue_cutProj h) (commute_cutValue_one h) _ _).comp
    (RedCut.hasExactPull_cutMap hσ n O)

end RedStrip

end FloerLinks.Webster

end
