/-
Exact products of the strips between orders in the block of the triples.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Quotient
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Reduced
import Canon.FoamCategories.Webster.Proofs.RedCut.Corner
import Canon.FoamCategories.Webster.Proofs.RedCut.Transfer

/-!
# Exact products in the block of the triples

When the inversions of two permutations add up, the middle one of the three orders lies between
the outer two. So the product of the strips is bijective without higher `Tor` in the cut quotient,
and also in the block of the triples, which is the part cut out by a central idempotent.

## Main statements

* `FloerLinks.Webster.hasExactPull_of_section`: a map with a section, onto a central part.
* `FloerLinks.Webster.RedStrip.hasExactProduct_blockUnit`: the exact products of the block.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

/-- Exactness only depends on the idempotents. -/
theorem HasExactProduct.congr {R : Type u} [Ring R] {e f g e' f' g' : R}
    {he : IsIdempotentElem e} {hf : IsIdempotentElem f} {hg : IsIdempotentElem g}
    {he' : IsIdempotentElem e'} {hf' : IsIdempotentElem f'} {hg' : IsIdempotentElem g'}
    (h : HasExactProduct he hf hg)
    (h₁ : e = e') (h₂ : f = f') (h₃ : g = g') : HasExactProduct he' hf' hg' := by
  subst h₁ h₂ h₃
  exact h

section Section

variable {S T : Type u} [Ring S] [Ring T] {π : S →ₙ+* T} (s : T →+ S) {c : S}
  (hmul : ∀ a b, s (a * b) = s a * s b) (hπs : ∀ a, π (s a) = a)
  (hsπ : ∀ z, s (π z) = c * z) (hc : ∀ z, Commute c z) {e g : S}
  (he : IsIdempotentElem e) (hg : IsIdempotentElem g)

include hmul hπs hsπ hc

/-- A map with a multiplicative section onto the part of a central idempotent pulls exactly. -/
theorem hasExactPull_of_section : HasExactPull π he hg := by
  have hcc : c * (c * e) = c * e := by
    rw [← hsπ e]
    conv_rhs => rw [← hπs (π e)]
    exact (hsπ _).symm
  have hce : IsIdempotentElem (c * e) := by
    rw [← hsπ e, IsIdempotentElem, ← hmul, ← map_mul π, he.eq]
  have hright : ∀ a z, s a * z = s (a * π z) := fun a z => by
    rw [hmul, hsπ, ← mul_assoc, ← (hc (s a)).eq, ← hsπ, hπs]
  have hle₁ : c * e * e = c * e := by rw [mul_assoc, he.eq]
  have hle₂ : e * (c * e) = c * e := by rw [← mul_assoc, ← (hc e).eq, hle₁]
  let eY : Strip (NonUnitalRingHom.id S) hce (NonUnitalRingHom.id S) he ≃ₗ[he.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id T) (he.map π) π he :=
    { toFun := fun y => Strip.mk (π y.val)
        (show π e * π y.val = π y.val by
          rw [← map_mul, ← show c * e * y.val = y.val from y.left_val, ← mul_assoc, hle₂])
        (show π y.val * π e = π y.val by
          rw [← map_mul, show y.val * e = y.val from y.val_right])
      map_add' := fun x y => Strip.ext (by simp)
      map_smul' := fun a y => Strip.ext (by simp [map_mul])
      invFun := fun x => Strip.mk (s x.val)
        (show c * e * s x.val = s x.val by
          rw [← hsπ, ← hmul, show π e * x.val = x.val from x.left_val])
        (show s x.val * e = s x.val by
          rw [hright, show x.val * π e = x.val from x.val_right])
      left_inv := fun y => Strip.ext <| by
        show s (π y.val) = y.val
        rw [hsπ, ← show c * e * y.val = y.val from y.left_val, ← mul_assoc, hcc]
      right_inv := fun x => Strip.ext (hπs x.val) }
  have : Module.Projective he.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id S) hce (NonUnitalRingHom.id S) he) :=
    Strip.projective_of_le_left hle₁ hle₂
  have : Module.Projective he.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id T) (he.map π) π he) :=
    Module.Projective.of_equiv eY
  refine ⟨isTorAcyclic_of_projective_left, ?_⟩
  let φ : Strip (NonUnitalRingHom.id S) hce (NonUnitalRingHom.id S) hg →+
      Strip (NonUnitalRingHom.id T) (he.map π) π hg :=
    AddMonoidHom.mk' (fun y => Strip.mk (π y.val)
        (show π e * π y.val = π y.val by
          rw [← map_mul, ← show c * e * y.val = y.val from y.left_val, ← mul_assoc, hle₂])
        (show π y.val * π g = π y.val by
          rw [← map_mul, show y.val * g = y.val from y.val_right]))
      fun x y => Strip.ext (by simp)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Strip.ext ?_, fun x => ?_⟩
    · have h' := congrArg (fun z => s z.val) h
      simp only [φ, AddMonoidHom.mk'_apply, Strip.val_mk, hsπ] at h'
      have hfix : ∀ z : Strip (NonUnitalRingHom.id S) hce (NonUnitalRingHom.id S) hg,
          c * z.val = z.val := fun z => by
        rw [← show c * e * z.val = z.val from z.left_val, ← mul_assoc, hcc]
      rwa [hfix, hfix] at h'
    · refine ⟨Strip.mk (s x.val)
        (show c * e * s x.val = s x.val by
          rw [← hsπ, ← hmul, show π e * x.val = x.val from x.left_val])
        (show s x.val * g = s x.val by
          rw [hright, show x.val * π g = x.val from x.val_right]), Strip.ext (hπs x.val)⟩
  refine (Function.Bijective.of_comp_iff _ (map_equiv_id_bijective eY)).1 ?_
  have key : (Strip.pullHom : BalancedTensorProduct he.Corner
      (Strip (NonUnitalRingHom.id T) (he.map π) π he)
      (Strip (NonUnitalRingHom.id S) he (NonUnitalRingHom.id S) hg) →+
        Strip (NonUnitalRingHom.id T) (he.map π) π hg).comp
        (map (eY : _ →ₗ[he.Cornerᵐᵒᵖ] _) LinearMap.id) = φ.comp Strip.mulHom :=
    addHom_ext fun x y => Strip.ext (by simp [φ, eY, map_mul])
  rw [← AddMonoidHom.coe_comp, key, AddMonoidHom.coe_comp]
  exact hφ.comp (Strip.mulHom_bijective_of_le_left hle₁ hle₂)

end Section

namespace RedStrip

open KLR.WStendhalDiagram (inversions)
open Canon.Stendhal (finP)
open RedKLR RedCut
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

/-- When the inversions add up, what the first permutation exchanges stays exchanged. -/
theorem lt_of_inversions_add {l : ℕ} {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ) {x y : Fin l} (hxy : x < y)
    (h : τ (σ x) < τ (σ y)) : σ x < σ y := by
  by_contra hσ
  have hσ' : σ y < σ x := lt_of_le_of_ne (not_lt.1 hσ) (σ.injective.ne hxy.ne')
  set A := Finset.univ.filter fun p : Fin l × Fin l => p.1 < p.2 ∧ σ p.2 < σ p.1
  set B := Finset.univ.filter fun p : Fin l × Fin l =>
    σ p.1 < σ p.2 ∧ τ (σ p.2) < τ (σ p.1)
  set C := Finset.univ.filter fun p : Fin l × Fin l =>
    p.1 < p.2 ∧ τ (σ p.2) < τ (σ p.1) with hC
  have hB : B.card = inversions τ := by
    rw [inversions]
    exact Finset.card_equiv (Equiv.prodCongr σ σ) fun p => by simp [B]
  have hsub : C ⊆ A ∪ B := fun p hp => by
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases lt_or_gt_of_ne (σ.injective.ne hp.1.ne) with h' | h'
    · exact Finset.mem_union_right _ (by simp [B, h', hp.2])
    · exact Finset.mem_union_left _ (by simp [A, h', hp.1])
  have hcard : A.card + B.card = C.card := by
    rw [hB]
    exact hlen.symm
  have hmem : (x, y) ∈ C := by
    rw [Finset.eq_of_subset_of_card_le hsub ((Finset.card_union_le A B).trans hcard.le)]
    exact Finset.mem_union_left _ (by simp [A, hxy, hσ'])
  simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact lt_asymm h hmem.2

variable {I : Type u} {l : ℕ}

/-- Two red colours in an order. -/
theorem pair_sublist_orderList_iff (w : Equiv.Perm (Fin l)) {a b : I ⊕ Fin l} :
    [a, b].Sublist (orderList (I := I) (w⁻¹).toEmbedding) ↔
      ∃ p q, a = Sum.inr p ∧ b = Sum.inr q ∧ w p < w q := by
  rw [orderList, List.sublist_map_iff]
  constructor
  · rintro ⟨L, hL, e⟩
    match L, e with
    | [i, j], e =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      refine ⟨w⁻¹ i, w⁻¹ j, e.1, e.2, ?_⟩
      simpa using List.rel_of_pairwise_cons ((List.pairwise_lt_finRange l).sublist hL)
        (List.mem_singleton_self j)
  · rintro ⟨p, q, rfl, rfl, hlt⟩
    refine ⟨[w p, w q], (pair_sublist_total (List.mem_finRange _) (List.mem_finRange _)
      hlt.ne).resolve_right fun h => ?_, by simp⟩
    exact lt_asymm hlt (List.rel_of_pairwise_cons ((List.pairwise_lt_finRange l).sublist h)
      (List.mem_singleton_self _))

/-- The orders of the permutations are permutations of one another. -/
theorem orderList_perm (w w' : Equiv.Perm (Fin l)) :
    (orderList (I := I) (w⁻¹).toEmbedding).Perm (orderList (I := I) (w'⁻¹).toEmbedding) := by
  refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ ?_
  · exact (List.nodup_finRange l).map (Sum.inr_injective.comp (w⁻¹).injective)
  · exact (List.nodup_finRange l).map (Sum.inr_injective.comp (w'⁻¹).injective)
  · ext a
    simp only [List.mem_toFinset, orderList, List.mem_map, List.mem_finRange, true_and]
    constructor <;> rintro ⟨m, rfl⟩
    · exact ⟨w' (w⁻¹ m), by simp⟩
    · exact ⟨w (w'⁻¹ m), by simp⟩

/-- The middle order is between the outer two. -/
theorem isBetween_orderList {π σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ) :
    IsBetween (orderList (I := I) (π⁻¹).toEmbedding)
      (orderList (I := I) ((σ * π)⁻¹).toEmbedding)
      (orderList (I := I) ((τ * σ * π)⁻¹).toEmbedding) := by
  refine ⟨orderList_perm _ _, orderList_perm _ _, fun a b h h' => ?_⟩
  obtain ⟨p, q, rfl, rfl, hπ⟩ := (pair_sublist_orderList_iff π).1 h
  obtain ⟨p', q', hp, hq, hτ⟩ := (pair_sublist_orderList_iff _).1 h'
  obtain rfl := Sum.inr_injective hp
  obtain rfl := Sum.inr_injective hq
  exact (pair_sublist_orderList_iff _).2
    ⟨p, q, rfl, rfl, lt_of_inversions_add hlen hπ hτ⟩

variable [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {lam : Fin l → I → ℕ} {μ : I →₀ ℕ}

/-- The image of the idempotent of an order. -/
theorem cutProj_cornerIdem {n : ℕ} (h : Canon.KLR.size μ + l = n) (w : Equiv.Perm (Fin l)) :
    cutProj P lam h (cutMap (finP P lam) (redColours I l) n
      (Canon.KLR.SizeAlgebra.cornerIdem (finP P lam) n
        (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding)))) =
      blockUnit P lam μ w := by
  have e := congrArg (cutProj P lam h) (cutValue_orderUnit (P := P) (lam := lam) h w)
  rw [map_mul, cutProj_cutValue, cutProj_cutValue, map_one, mul_one] at e
  exact e.symm

/-- **Exact products of the block**: when the inversions add up, the product of the strips
between the orders is bijective and without higher `Tor`. -/
theorem hasExactProduct_blockUnit (π σ τ : Equiv.Perm (Fin l))
    (hlen : inversions (τ * σ) = inversions σ + inversions τ) :
    HasExactProduct (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) π)
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (σ * π))
      (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) (τ * σ * π)) := by
  have h : Canon.KLR.size μ + l = Canon.KLR.size μ + l := rfl
  have hnd : ∀ w : Equiv.Perm (Fin l), (orderList (I := I) (w⁻¹).toEmbedding).Nodup :=
    fun w => (List.nodup_finRange l).map (Sum.inr_injective.comp (w⁻¹).injective)
  have hpull := fun {e g} (he : IsIdempotentElem e) (hg : IsIdempotentElem g) =>
    hasExactPull_of_section (π := (cutProj P lam h).toRingHom.toNonUnitalRingHom)
      (blockValue P lam h).toAddMonoidHom (c := cutValue P lam h 1) (blockValue_mul h)
      (cutProj_blockValue h) (blockValue_cutProj h) (commute_cutValue_one h) (e := e) (g := g)
      he hg
  refine (((orderStrip_reduced (P := finP P lam) (S := redColours I l)
    (n := Canon.KLR.size μ + l) (hnd π) (isBetween_orderList hlen)).map
      (RedCut.hasExactPull_cutMap (hnd π) _ _) (RedCut.hasExactPull_cutMap (hnd π) _ _)
      (RedCut.hasExactPull_cutMap (hnd _) _ _)).map (hpull _ _) (hpull _ _) (hpull _ _)).congr
    (cutProj_cornerIdem h π) (cutProj_cornerIdem h _) (cutProj_cornerIdem h _)

end RedStrip

end FloerLinks.Webster

end
