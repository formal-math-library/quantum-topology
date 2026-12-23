/-
The red colours of the two parts of a cup in the algebra of all orders, and exact pulls to them.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCorner

/-!
# The orders of a cup in the algebra of all orders

The red colours in the content of the ends of a cup and in that of the strands beside it are
those of their orders, and from a nodup order the strips of the other strands are carried exactly
onto those of their weight in the cut quotient.

## Main statements

* `FloerLinks.Webster.CupFirst.filter_endsWeight`,
  `FloerLinks.Webster.CupFirst.filter_restWeight`: the red colours.
* `FloerLinks.Webster.CupFirst.nodup_wholeOrder`: the whole order has no repetition.
* `FloerLinks.Webster.CupFirst.hasExactPull_restCut_E`: the exact pull to a sequence.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (finP)
open Canon.KLR.SizeAlgebra (cornerIdem)
open FloerLinks.Webster.RedCut (redColours orderList centralPart)
open FoamCat.Webster (gapSkip)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

variable {I : Type u} {l : ℕ}

/-- Black strands have no red colour. -/
theorem filter_mapDomain_inl {n : ℕ} (μ : I →₀ ℕ) :
    (Finsupp.toMultiset (μ.mapDomain Sum.inl)).filter (· ∈ redColours I n) = 0 := by
  rw [← Finsupp.toMultiset_map, Multiset.filter_eq_nil]
  rintro a ha ⟨m, rfl⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ha
  exact Sum.inl_ne_inr hi

/-- Red colours are all kept. -/
theorem filter_map_inr {n : ℕ} (s : Multiset (Fin n)) :
    (s.map Sum.inr).filter (· ∈ redColours I n) = s.map Sum.inr :=
  Multiset.filter_eq_self.2 fun a ha => by
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨m, rfl⟩

variable {w : Equiv.Perm (Fin (l + 2))}

/-- The red colours of the ends of the cup. -/
theorem filter_endsWeight (g : I →₀ ℕ) :
    (Finsupp.toMultiset (endsWeight l g)).filter (· ∈ redColours I (l + 2)) =
      ((endsOrder I l : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) := by
  simp only [endsWeight, map_add, Finsupp.toMultiset_single, one_smul, Multiset.filter_add,
    filter_mapDomain_inl, zero_add]
  rw [← Multiset.map_singleton Sum.inr (0 : Fin (l + 2)),
    ← Multiset.map_singleton Sum.inr (1 : Fin (l + 2)), filter_map_inr, filter_map_inr]
  rfl

/-- The red colours of the strands beside the cup, in any order of them. -/
theorem filter_restWeight (μ : I →₀ ℕ) (h₀ : w 0 = 0) (h₁ : w 1 = 1) :
    (Finsupp.toMultiset (restWeight l μ)).filter (· ∈ redColours I (l + 2)) =
      ((orderList (restEmb w) : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) := by
  have hgap := sum_gapSkip (h₀ := inv_apply_zero h₀) (h₁ := inv_apply_one h₁)
    fun a => ({Sum.inr a} : Multiset (I ⊕ Fin (l + 2)))
  simp only [restWeight, map_add, map_sum, Finsupp.toMultiset_single, one_smul,
    Multiset.filter_add, filter_mapDomain_inl, zero_add]
  rw [← hgap, show ∑ m : Fin l, ({Sum.inr (w⁻¹ (gapSkip 0 m))} : Multiset (I ⊕ Fin (l + 2))) =
    ((Finset.univ : Finset (Fin l)).val.map (restEmb w)).map Sum.inr by
      conv_rhs => rw [Multiset.map_map, ← Multiset.sum_map_singleton (Multiset.map _ _),
        Multiset.map_map]
      rfl,
    filter_map_inr, Multiset.map_map, orderList, ← Multiset.map_coe]
  rfl

/-- The order of the ends and of the other strands has no repetition. -/
theorem nodup_wholeOrder (h₀ : w 0 = 0) (h₁ : w 1 = 1) :
    (endsOrder I l ++ orderList (restEmb w) : List (I ⊕ Fin (l + 2))).Nodup := by
  rw [← orderList_inv h₀ h₁]
  exact (List.nodup_finRange (l + 2)).map fun a b h => (w⁻¹).injective (Sum.inr_injective h)

variable [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) (Lam : Fin (l + 2) → I → ℕ) (μ : I →₀ ℕ)

/-- **The strips of the other strands from an order without repetition to a sequence are carried
exactly onto those of their weight in the cut quotient.** -/
theorem hasExactPull_restCut_E {σ : List (I ⊕ Fin (l + 2))} (hσ : σ.Nodup)
    (t : List (I ⊕ Fin (l + 2))) :
    HasExactPull (restCut P Lam μ)
      (isIdempotentElem_cornerIdem (P := finP P Lam) (n := Canon.KLR.size (restWeight l μ))
        (orderLists (redColours I (l + 2)) σ))
      (isIdempotentElem_E (P := finP P Lam) t) := by
  have key : ∀ {g : Canon.KLR.SizeAlgebra (finP P Lam) (Canon.KLR.size (restWeight l μ))}
      (hg : IsIdempotentElem g),
      cornerIdem (finP P Lam) (Canon.KLR.size (restWeight l μ)) {t} = g →
      HasExactPull (restCut P Lam μ)
        (isIdempotentElem_cornerIdem (P := finP P Lam) (n := Canon.KLR.size (restWeight l μ))
          (orderLists (redColours I (l + 2)) σ)) hg := by
    rintro g hg rfl
    exact RedCut.hasExactPull_centralPart_cutMap (isIdempotentElem_restCentre P Lam μ)
      (commute_restCentre P Lam μ) hσ {t}
  exact key _ (cornerIdem_singleton t)

end FloerLinks.Webster.CupFirst

end
