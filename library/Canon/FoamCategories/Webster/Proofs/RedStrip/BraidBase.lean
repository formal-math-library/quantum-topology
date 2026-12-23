/-
The bimodules of at most one crossing of red strands as strips.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.Lemmas.FoamCategories.Webster.BraidingOne

/-!
# At most one crossing of red strands

Along the change of the order of the red colours it is enough to look at labels in their own
order. There `B_1` is the corner of that order, and `B_w` for one crossing `w` is the strip
between the two orders.

## Main statements

* `FloerLinks.Webster.RedStrip.braidingStrip_bijective_of_one_order`: the change of order.
* `FloerLinks.Webster.RedStrip.braidingStrip_bijective_one`: no crossing.
* `FloerLinks.Webster.RedStrip.braidingStrip_bijective_crossing`: one crossing.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit)
open KLR KLR.StendhalTriple RedKLR MulOpposite
open KLR.WStendhalDiagram (IsStack IsReducedFor toSpan)
open FoamCat.Webster (crossingPerm braidingOneEquiv braidingOneUnit)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (π σ : Equiv.Perm (Fin l))

/-- The change of order takes the values in the order of the labels to those in the order `π`. -/
theorem blockIso_braidingValue (h : lam' = lam ∘ ⇑π⁻¹)
    (h₁ : lam' = (lam ∘ ⇑π⁻¹) ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹)
    (x : BraidingBimodule Q lam' σ ν) :
    blockIso hQ.toOther lam μ π (braidingValue hQ (lam ∘ ⇑π⁻¹) hν 1 σ h₁ x) =
      braidingValue hQ lam hν π σ h x := by
  obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
  rw [braidingValue_class, braidingValue_class, blockIso_blockMap, quotientVal_mk, quotientVal_mk,
    orderQuotientIso_spanVal, one_mul]

/-- **It is enough to look at the order of the labels.** -/
theorem braidingStrip_bijective_of_one_order (h : lam' = lam ∘ ⇑π⁻¹)
    (h₁ : lam' = (lam ∘ ⇑π⁻¹) ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹)
    {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (hb : Function.Bijective
      (braidingStrip hQ (lam ∘ ⇑π⁻¹) hν 1 σ h₁ (mul_one σ).symm)) :
    Function.Bijective (braidingStrip hQ lam hν π σ h hπ) := by
  subst hπ
  refine ⟨fun x y hxy => hb.1 (Strip.ext ?_), fun y => ?_⟩
  · refine (blockIso hQ.toOther lam μ π).injective ?_
    rw [val_braidingStrip, val_braidingStrip, blockIso_braidingValue hQ lam hν π σ h h₁,
      blockIso_braidingValue hQ lam hν π σ h h₁]
    exact congrArg Strip.val hxy
  · have hleft : blockUnit hQ.toOther (lam ∘ ⇑π⁻¹) μ 1 *
        (blockIso hQ.toOther lam μ π).symm y.val = (blockIso hQ.toOther lam μ π).symm y.val :=
      (blockIso hQ.toOther lam μ π).injective (by
        rw [map_mul, blockIso_blockUnit, one_mul, AlgEquiv.apply_symm_apply]
        exact y.left_val)
    have hright : (blockIso hQ.toOther lam μ π).symm y.val *
        blockUnit hQ.toOther (lam ∘ ⇑π⁻¹) μ σ = (blockIso hQ.toOther lam μ π).symm y.val :=
      (blockIso hQ.toOther lam μ π).injective (by
        rw [map_mul, blockIso_blockUnit, AlgEquiv.apply_symm_apply]
        exact y.val_right)
    obtain ⟨x, hx⟩ := hb.2 (Strip.mk _ hleft hright)
    refine ⟨x, Strip.ext ?_⟩
    rw [val_braidingStrip, ← blockIso_braidingValue hQ lam hν π σ h h₁,
      show braidingValue hQ (lam ∘ ⇑π⁻¹) hν 1 σ h₁ x = _ from congrArg Strip.val hx,
      Strip.val_mk, AlgEquiv.apply_symm_apply]

/-- The straight strands have the idempotent of the order as value. -/
theorem braidingValue_one_unit (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) :
    braidingValue hQ lam hν 1 1 h (braidingOneUnit Q lam ν) = blockUnit hQ.toOther lam μ 1 := by
  show braidingValue hQ lam hν 1 1 h
    (braidingClass Q lam 1 ν (toSpan 1 (WStendhalDiagram.rawOne k lam ν))) = _
  rw [braidingValue_class, quotientVal_mk, spanVal_toSpan, WStendhalDiagram.rawOne, map_sum,
    map_sum, blockUnit, orderUnit, map_sum (redQuotientMap _ _ _)]
  refine congrArg _ (Fintype.sum_equiv (tripleEquiv hν) _ _ fun s => ?_)
  have hr : IsReducedFor (1 : Equiv.Perm (Fin l)) ([] : List (WStendhalDiagram.Piece lam ν)) :=
    ⟨by simp [WStendhalDiagram.redPerm], (Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun x _ hc => lt_asymm hc.1 hc.2)).symm⟩
  rw [reducedPart_single, List.nil_append, if_pos hr, rawVal_single,
    if_pos (show IsStack ([] : List (WStendhalDiagram.Piece lam ν)) s s from rfl), stackVal,
    stackWord_nil, mul_one]
  rfl

/-- **Without crossings `B_1` is the corner of the order.** -/
theorem braidingStrip_bijective_one (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) :
    Function.Bijective (braidingStrip hQ lam hν 1 1 h (mul_one _).symm) := by
  set e := algebraValue hQ lam hν 1 h
  have hv : ∀ a : TensorProductAlgebra Q lam ν,
      (braidingStrip hQ lam hν 1 1 h (mul_one _).symm (braidingOneEquiv a)).val = (e a).val :=
    fun a => by
      rw [val_braidingStrip, show braidingOneEquiv a = a • braidingOneUnit Q lam ν from rfl,
        braidingValue_smul, braidingValue_one_unit, IsIdempotentElem.Corner.val_mul_self]
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).surjective x
    obtain ⟨b, rfl⟩ := (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).surjective y
    have h0 := congrArg Strip.val hxy
    rw [hv, hv] at h0
    rw [e.injective (IsIdempotentElem.Corner.val_injective h0)]
  · obtain ⟨a, ha⟩ := e.surjective (IsIdempotentElem.Corner.mk' _ y.val)
    refine ⟨braidingOneEquiv a, Strip.ext ?_⟩
    rw [hv, ha]
    show blockUnit hQ.toOther lam μ 1 * y.val * blockUnit hQ.toOther lam μ 1 = _
    rw [show blockUnit hQ.toOther lam μ 1 * y.val = y.val from y.left_val]
    exact y.val_right

/-- **For one crossing `B_w` is the strip between the two orders.** -/
theorem braidingStrip_bijective_crossing (i : Fin (l - 1))
    (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) :
    Function.Bijective
      (braidingStrip hQ lam hν 1 (crossingPerm i) h (mul_one _).symm) := by
  have hv : ∀ v : WStendhalModule k lam (crossingPerm i) ν,
      braidingValue hQ lam hν 1 (crossingPerm i) h (braidingClass Q lam (crossingPerm i) ν v) =
        blockMap hQ.toOther lam μ (crossingMap hQ lam i hν (LocalWQuotient.mk v)).1 := fun v =>
    (braidingValue_class hQ lam hν 1 _ h v).trans
      (congrArg _ (quotientVal_eq_crossingMap hQ lam hν i _))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    have h0 := congrArg Strip.val hx
    rw [val_braidingStrip, hv, Strip.val_zero, blockMap_eq_zero,
      crossingMap_mem_blackFirstImage_iff] at h0
    exact (Submodule.Quotient.mk_eq_zero
      (LocalWQuotient.violatedSubbimodule Q lam (crossingPerm i) ν)).2 h0
  · obtain ⟨z, hz⟩ := blockMap_surjective y.val
    have hl : redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) *
        redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) =
          redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) := by
      rw [← orderUnit_one, orderUnit_mul_orderUnit]
    obtain ⟨q, hq⟩ := crossingMap_surjective hν (hQ := hQ) (lam := lam) (i := i)
      ⟨redQuotientMap hQ.toOther lam μ (redUnit hQ.toOther lam μ) * z *
          orderUnit hQ.toOther lam μ (crossingPerm i),
        by rw [← mul_assoc, ← mul_assoc, hl],
        by rw [mul_assoc, orderUnit_mul_orderUnit]⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨braidingClass Q lam (crossingPerm i) ν v, Strip.ext ?_⟩
    rw [val_braidingStrip, hv]
    refine (congrArg (fun w => blockMap hQ.toOther lam μ w.1) hq).trans ?_
    rw [map_mul, map_mul, ← orderUnit_one, hz]
    exact (congrArg (· * _) y.left_val).trans y.val_right

end FloerLinks.Webster.RedStrip

end
