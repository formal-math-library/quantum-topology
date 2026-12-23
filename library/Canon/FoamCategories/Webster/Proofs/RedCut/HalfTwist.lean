/-
The strip between an order of the red colours and its reverse.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.AddLast
import Canon.FoamCategories.Webster.Proofs.RedCut.Flip
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands
import Canon.Lemmas.FloerLinks.Webster.Moves.LastStrandStep
import Canon.Lemmas.FloerLinks.Webster.Moves.Inflation
import Canon.Lemmas.FloerLinks.Webster.Moves.FlippedStrip

/-!
# The half twist is tilting

Modulo the cut ideal the strip between an order of the red colours and the reversed order is tilting
on both sides, if black last strands induce strips with traces and red last strands sweep across
all others. The proof takes away the last strand; the left side is the right side turned upside
down.

## Main definitions

* `FloerLinks.Webster.RedCut.HasBlackEnds`, `FloerLinks.Webster.RedCut.HasRedSweeps`: the
  two inputs.

## Main results

* `FloerLinks.Webster.RedCut.isExtFullStrip_reverse`: the right side.
* `FloerLinks.Webster.RedCut.isTiltingBimodule_reverse`: both sides.
-/

noncomputable section

universe u v

open MulOpposite CategoryTheory Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

/-- The strip from an idempotent to itself. -/
theorem isExtFullStrip_of_eq {R : Type u} [Ring R] {p q : R} {hp : IsIdempotentElem p}
    {hq : IsIdempotentElem q} (h : p = q) : IsExtFullStrip hp hq := by
  subst h
  have : Module.Projective hp.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hp) :=
    Strip.projective_of_le_left hp.eq hp.eq
  have hX : Projective (ModuleCat.of hp.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hp)) :=
    (IsProjective.iff_projective (R := hp.Cornerᵐᵒᵖ) _).1 this
  refine ⟨isExtOrthogonal_of_projective _ _, ⟨fun a b e => cornerVal_injective ?_, fun f => ?_⟩,
    1, projective_iff_hasProjectiveDimensionLT_one.1 hX⟩
  · have := congrArg Strip.val (LinearMap.congr_fun e
      (Strip.mk p hp.eq hp.eq : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hp))
    simpa [mul_assoc, cornerVal_mul_self] using this
  · let u : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hp := Strip.mk p hp.eq hp.eq
    refine ⟨toCorner hp (f u).val (f u).left_val (f u).val_right, LinearMap.ext fun x => ?_⟩
    conv_rhs => rw [show x = op (toCorner hp x.val x.left_val x.val_right) • u from
      Strip.ext x.left_val.symm, map_smul]
    exact Strip.ext rfl

/-- The strip from zero. -/
theorem isExtFullStrip_zero {R : Type u} [Ring R] {q : R} {hq : IsIdempotentElem q}
    {h0 : IsIdempotentElem (0 : R)} : IsExtFullStrip h0 hq := by
  have hz : ∀ x : Strip (NonUnitalRingHom.id R) h0 (NonUnitalRingHom.id R) hq, x = 0 := fun x =>
    Strip.ext (x.left_val.symm.trans (zero_mul x.val))
  have : Subsingleton (Strip (NonUnitalRingHom.id R) h0 (NonUnitalRingHom.id R) hq) :=
    subsingleton_of_forall_eq 0 hz
  have hX : Projective (ModuleCat.of hq.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) h0 (NonUnitalRingHom.id R) hq)) :=
    (IsProjective.iff_projective (R := hq.Cornerᵐᵒᵖ) _).1 inferInstance
  refine ⟨isExtOrthogonal_of_projective _ _, ⟨fun a b _ => cornerVal_injective ?_, fun f => ?_⟩,
    1, projective_iff_hasProjectiveDimensionLT_one.1 hX⟩
  · rw [← mul_cornerVal a, ← mul_cornerVal b, zero_mul, zero_mul]
  · exact ⟨0, LinearMap.ext fun x => Subsingleton.elim _ _⟩

namespace RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) (red : Set I)

/-- The idempotent of an order modulo the cut ideal. -/
theorem isIdempotentElem_cutOrder (n : ℕ) (σ : List I) :
    IsIdempotentElem (cutMap P red n (cornerIdem P n (orderLists red σ))) :=
  (isIdempotentElem_cornerIdem (orderLists red σ)).map (cutMap P red n)

/-- Black last strands induce the strips between orders and have traces. -/
def HasBlackEnds : Prop :=
  ∀ (n : ℕ) (σ τ : List I), σ.Nodup → (∀ a ∈ σ, a ∈ red) → τ.Perm σ → ∀ c : I, c ∉ red →
    IsBlackEnd (cutAddLast P red n c) (isIdempotentElem_cutOrder P red (n + 1) σ)
      (isIdempotentElem_cutOrder P red (n + 1) τ) (isIdempotentElem_cutOrder P red n σ)
      (isIdempotentElem_cutOrder P red n τ)

/-- A red last strand of one order that is first in the other sweeps across all strands, and the
quotient of the corner has no higher `Tor` with itself and finite projective dimension. -/
def HasRedSweeps : Prop :=
  ∀ (n : ℕ) (b : I) (σ τ : List I), b ∈ red → (σ ++ [b]).Nodup → (∀ a ∈ σ, a ∈ red) → τ.Perm σ →
    ∃ π Φ, IsRedSweep (cutAddLast P red n b) (isIdempotentElem_cutOrder P red n σ)
        (isIdempotentElem_cutOrder P red (n + 1) (b :: τ)) (isIdempotentElem_cutOrder P red n τ)
        π Φ ∧
      (letI := Module.compHom (isIdempotentElem_cutOrder P red n τ).Corner π
      letI := Module.compHom (isIdempotentElem_cutOrder P red n τ).Corner π.op
      IsTorAcyclic (isIdempotentElem_cutOrder P red (n + 1) (b :: τ)).Corner
        (isIdempotentElem_cutOrder P red n τ).Corner (isIdempotentElem_cutOrder P red n τ).Corner) ∧
      letI := Module.compHom (isIdempotentElem_cutOrder P red n τ).Corner π.op
      ∃ d, HasProjectiveDimensionLT (ModuleCat.of
        (isIdempotentElem_cutOrder P red (n + 1) (b :: τ)).Cornerᵐᵒᵖ
        (isIdempotentElem_cutOrder P red n τ).Corner) d

variable {P red} {n : ℕ}

/-- **The right side of the half twist.** -/
theorem isExtFullStrip_reverse (hB : HasBlackEnds P red) (hR : HasRedSweeps P red) :
    ∀ (n : ℕ) (σ : List I), σ.Nodup → (∀ a ∈ σ, a ∈ red) →
      IsExtFullStrip (isIdempotentElem_cutOrder P red n σ)
        (isIdempotentElem_cutOrder P red n σ.reverse) := by
  intro n
  induction n with
  | zero =>
    intro σ _ _
    refine isExtFullStrip_of_eq (congrArg _ (cornerIdem_congr fun l hl => ?_))
    obtain rfl := List.length_eq_zero_iff.1 hl
    show ([] : List I) = σ ↔ [] = σ.reverse
    rw [eq_comm, eq_comm (a := ([] : List I)), List.reverse_eq_nil_iff]
  | succ n ih =>
    intro σ hσ hred
    let E := cornerIdem P (n + 1) (orderLists red σ)
    have hblack : ∀ c : {c : I // c ∉ red},
        cutAddLast P red n c.1 (cutMap P red n (cornerIdem P n (orderLists red σ))) =
          cutMap P red (n + 1) (E * colour P n c.1) := fun c => by
      rw [cutAddLast_cutMap, IsPiece.addLast_eq ⟨hσ, .inl ⟨c.2, rfl⟩⟩]
    have htotal : ∑ c : I, cutMap P red (n + 1) (E * colour P n c) = cutMap P red (n + 1) E := by
      rw [← map_sum, ← Finset.mul_sum, sum_colour n.lt_succ_self, mul_one]
    have hsplit : ∀ pb, (∑ c : {c : I // c ∈ red}, cutMap P red (n + 1) (E * colour P n c.1)) = pb →
        ∑ c : {c : I // c ∉ red},
          cutAddLast P red n c.1 (cutMap P red n (cornerIdem P n (orderLists red σ))) + pb =
          cutMap P red (n + 1) E := fun pb h => by
      rw [← h, ← htotal, Finset.sum_congr rfl fun c _ => hblack c]
      refine (add_comm _ _).trans ?_
      exact Fintype.sum_subtype_add_sum_subtype (· ∈ red)
        fun c => cutMap P red (n + 1) (E * colour P n c)
    obtain rfl | ⟨σ', b, rfl⟩ := σ.eq_nil_or_concat'
    · refine isExtFullStrip_of_pieces (pb := 0) (hpb := IsIdempotentElem.zero)
        (hsplit 0 (Finset.sum_eq_zero fun c _ => ?_)) (mul_zero _) (zero_mul _)
        (fun c => hB n [] [] List.nodup_nil hred (List.Perm.refl _) c.1 c.2)
        (fun _ => ih [] List.nodup_nil hred) isExtFullStrip_zero
      rw [cornerIdem_mul_colour_eq_zero c.2 fun σ' => by simp, map_zero]
    · have hb : b ∈ red := hred b (by simp)
      have hred' : ∀ a ∈ σ', a ∈ red := fun a ha => hred a (by simp [ha])
      have hpiece : IsPiece red (σ' ++ [b]) b σ' := ⟨hσ, .inr ⟨hb, rfl⟩⟩
      have hp₁ := hpiece.addLast_eq (P := P) (n := n)
      have hpb : cutAddLast P red n b (cutMap P red n (cornerIdem P n (orderLists red σ'))) =
          cutMap P red (n + 1) (E * colour P n b) := by rw [cutAddLast_cutMap, hp₁]
      have hidem : IsIdempotentElem
          (cutAddLast P red n b (cutMap P red n (cornerIdem P n (orderLists red σ')))) :=
        (isIdempotentElem_cutOrder P red n σ').map (cutAddLast P red n b)
      have hsum : ∑ c : {c : I // c ∈ red}, cutMap P red (n + 1) (E * colour P n c.1) =
          cutAddLast P red n b (cutMap P red n (cornerIdem P n (orderLists red σ'))) := by
        rw [hpb, Finset.sum_eq_single (⟨b, hb⟩ : {c : I // c ∈ red}) (fun c _ hc => ?_) (by simp)]
        rw [cornerIdem_mul_colour_eq_zero (σ := σ' ++ [b]) c.2 fun σ'' e => hc (Subtype.ext
          (List.singleton_inj.1 (List.append_inj' e rfl).2).symm), map_zero]
      have hE : cutMap P red (n + 1) E * cutMap P red (n + 1) E = cutMap P red (n + 1) E :=
        (isIdempotentElem_cutOrder P red (n + 1) (σ' ++ [b])).eq
      have hcomm : E * colour P n b = colour P n b * E := by
        rw [colour_eq_cornerIdem, cornerIdem_mul_cornerIdem, cornerIdem_mul_cornerIdem,
          Set.inter_comm]
      obtain ⟨π, Φ, hΦ, hTor, hdim⟩ := hR n b σ' σ'.reverse hb hσ hred' σ'.reverse_perm
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      refine isExtFullStrip_of_pieces (hpb := hidem) (hsplit _ hsum) ?_ ?_
        (fun c => hB n _ _ hσ hred
          (by simpa using (List.reverse_perm (σ' ++ [b]))) c.1 c.2)
        (fun _ => by simpa using ih _ hσ hred)
        (hΦ.isExtFullStrip (ih σ' (List.nodup_append.1 hσ).1 hred') hTor hdim)
      · rw [hpb, map_mul, ← mul_assoc, hE]
      · rw [hpb, hcomm, map_mul, mul_assoc, hE]

/-- **The half twist is tilting on both sides.** -/
theorem isTiltingBimodule_reverse (hB : HasBlackEnds P red) (hR : HasRedSweeps P red) (n : ℕ)
    {σ : List I} (hσ : σ.Nodup) (hred : ∀ a ∈ σ, a ∈ red) :
    haveI := SMulCommClass.symm (isIdempotentElem_cutOrder P red n σ).Corner
      (isIdempotentElem_cutOrder P red n σ.reverse).Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutOrder P red n σ) (NonUnitalRingHom.id _)
        (isIdempotentElem_cutOrder P red n σ.reverse))
    IsTiltingBimodule (isIdempotentElem_cutOrder P red n σ).Corner
      (isIdempotentElem_cutOrder P red n σ.reverse).Corner
      (Strip (NonUnitalRingHom.id _) (isIdempotentElem_cutOrder P red n σ) (NonUnitalRingHom.id _)
        (isIdempotentElem_cutOrder P red n σ.reverse)) := by
  obtain ⟨φ, -, hφ, -⟩ := exists_cutFlip P red n
  refine isTiltingBimodule_of_flip φ (hφ _) (hφ _) (isExtFullStrip_reverse hB hR n σ hσ hred) ?_
  have := isExtFullStrip_reverse hB hR n σ.reverse (List.nodup_reverse.2 hσ)
    fun a ha => hred a (List.mem_reverse.1 ha)
  simpa using this

end RedCut

end FloerLinks.Webster

end
