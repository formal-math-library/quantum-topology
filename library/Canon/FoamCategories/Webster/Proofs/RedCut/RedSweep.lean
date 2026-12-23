/-
A red last strand sweeps to the first place.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.AddLast
import Canon.FoamCategories.Webster.Proofs.RedCut.TwistOnce
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds

/-!
# The red sweep in the quotient by the cut ideal

Let `b` be red, last in one order of the red colours and first in another. Modulo the cut ideal
the diagrams between these orders are those of one strand less under the word across all strands,
and the corner of the second order maps onto that of the order left by taking the first strand
away.

## Main definitions

* `FloerLinks.Webster.RedCut.sweepCoeff`: the coefficient of the word across all strands.
* `FloerLinks.Webster.RedCut.sweepMap`: the product with that word.

## Main statements

* `FloerLinks.Webster.RedCut.sweepMap_bijective`: the strips agree.
* `FloerLinks.Webster.RedCut.exists_isRedSweep`: the sweep.
-/

noncomputable section

universe u v

open MulOpposite Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {b : I} {σ τ : List I}

/-! ### The coefficient of the word across all strands -/

variable (P red n b) in
/-- The coefficient at the word across all strands of colour `b` without dots, in the quotient. -/
def sweepCoeff : SizeAlgebra P (n + 1) →ₗ[k] CutAlgebra P red n :=
  cutLinear P red n ∘ₗ (Polynomial.lcoeff (SizeAlgebra P n) 0).restrictScalars k ∘ₗ
    LinearMap.proj b ∘ₗ LinearMap.proj (Fin.last n) ∘ₗ (cosetEquiv P n).symm.toLinearMap

/-- The coefficient of a combination of coset words. -/
theorem sweepCoeff_cosetMap (c : Fin (n + 1) → I → Polynomial (SizeAlgebra P n)) :
    sweepCoeff P red n b (cosetMap P n c) = cutMap P red n ((c (Fin.last n) b).coeff 0) := by
  show cutMap P red n (((cosetEquiv P n).symm (cosetEquiv P n c) (Fin.last n) b).coeff 0) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The coefficient is linear over the old diagrams. -/
theorem sweepCoeff_addStrand_mul (s : SizeAlgebra P n) (z : SizeAlgebra P (n + 1)) :
    sweepCoeff P red n b (addStrand P n s * z) = cutMap P red n s * sweepCoeff P red n b z := by
  obtain ⟨c, rfl⟩ := cosetMap_surjective z
  rw [← topColour_C, ← cosetMap_mul, sweepCoeff_cosetMap, sweepCoeff_cosetMap]
  simp [map_mul]

/-- A dot on the last strand has no such coefficient. -/
theorem sweepCoeff_X_mul (z : SizeAlgebra P (n + 1)) :
    sweepCoeff P red n b (X P n * z) = 0 := by
  obtain ⟨c, rfl⟩ := cosetMap_surjective z
  rw [← topColour_X, ← cosetMap_mul, sweepCoeff_cosetMap]
  simp

/-- The coefficient of the word itself. -/
theorem sweepCoeff_addLast_mul_fullCycle (s : SizeAlgebra P n) :
    sweepCoeff P red n b (addLast P n b s * fullCycle P n) = cutMap P red n s := by
  have h := cosetMap_single_monomial (P := P) (Fin.last n) b 0 s
  rw [pow_zero, one_mul, Fin.val_last] at h
  rw [fullCycle, ← h, sweepCoeff_cosetMap]
  simp

/-! ### The two ends -/

omit [Fintype I] in
/-- The colour that leads an order is in no sequence of the order left. -/
theorem notMem_orderLists_tail (hb : b ∈ red) (hτ : (b :: τ).Nodup) :
    ∀ l ∈ orderLists red τ, b ∉ l := fun l hl hbl =>
  (List.nodup_cons.1 hτ).1 (by
    rw [← show redPart red l = τ from hl]
    simp [redPart, hbl, hb])

/-- The dot of a red last strand is in the cut ideal. -/
theorem cutMap_X_mul_addLast (hb : b ∈ red) {O : Set (List I)} (hO : ∀ l ∈ O, b ∉ l)
    (z : SizeAlgebra P (n + 1)) :
    cutMap P red (n + 1) (X P n * addLast P n b (cornerIdem P n O) * z) = 0 := by
  rw [← addLast_mul_redDots_self hO, cutMap_eq_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)))

/-- Strands of two colours at the last place do not compose. -/
theorem addLast_mul_addLast_of_ne {c : I} (hc : c ≠ b) (r s : SizeAlgebra P n) :
    addLast P n b r * addLast P n c s = 0 := by
  rw [addLast_apply, addLast_apply, (commute_addStrand_colour s c).eq,
    mul_assoc (addStrand P n r), ← mul_assoc (colour P n b), colour_mul_colour,
    if_neg (Ne.symm hc), zero_mul, mul_zero]

/-- A power of the dot of a red last strand kills a diagram modulo the cut ideal. -/
theorem cutMap_addLast_mul_X_pow_mul (hb : b ∈ red) {O : Set (List I)} (hO : ∀ l ∈ O, b ∉ l)
    (s : SizeAlgebra P n) {p : ℕ} (hp : 0 < p) (z : SizeAlgebra P (n + 1)) :
    cutMap P red (n + 1) (addLast P n b (cornerIdem P n O * s) * (X P n ^ p * z)) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [pow_succ', ← mul_assoc, ← mul_assoc, (commute_addLast_X b _).eq, map_mul (addLast P n b),
    ← mul_assoc (X P n), mul_assoc _ (X P n ^ p) z, mul_assoc _ (addLast P n b s)]
  exact cutMap_X_mul_addLast hb hO _

/-- Modulo the cut ideal an order that begins with a red colour begins with that strand. -/
theorem cutMap_orderLists_cons (hb : b ∈ red) :
    cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))) =
      cutMap P red (n + 1) (addFirst P n b (cornerIdem P n (orderLists red τ))) := by
  suffices key : ∀ t : List.Vector I (n + 1),
      cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ)) * E P t.1) =
        cutMap P red (n + 1) (addFirst P n b (cornerIdem P n (orderLists red τ)) * E P t.1) by
    rw [← mul_one (cornerIdem P (n + 1) _), ← mul_one (addFirst P n b _), ← sum_E, Finset.mul_sum,
      Finset.mul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => key t
  rintro ⟨_ | ⟨i, l⟩, ht⟩
  · simp at ht
  have hl : l.length = n := by simpa using ht
  show cutMap P red (n + 1) (_ * E P (i :: l)) = cutMap P red (n + 1) (_ * E P (i :: l))
  rw [cornerIdem_mul_E]
  by_cases hi : i = b
  · subst hi
    rw [← addFirst_E i hl, ← map_mul, cornerIdem_mul_E]
    have hmem : i :: l ∈ orderLists red (i :: τ) ↔ l ∈ orderLists red τ := by
      simp [orderLists, hb]
    rw [apply_ite (addFirst P n i), map_zero, if_congr hmem rfl rfl]
  · have h1 : addFirst P n b (cornerIdem P n (orderLists red τ)) * E P (i :: l) = 0 := by
      rw [← mul_one (cornerIdem P n _), map_mul, mul_assoc, addFirst_one, colour_mul_E,
        if_neg (by simpa using hi), mul_zero]
    rw [h1]
    split_ifs with hm
    · have hi' : i ∉ red := fun hir => by
        simp [orderLists, hir, hi] at hm
      rw [map_zero, cutMap_eq_zero]
      have h := Ideal.mul_mem_left (cutIdeal P red (n + 1)) (E P (i :: l))
        (cyclotomicIdeal_le_cutIdeal (colour_zero_mem_cyclotomicIdeal (P := P) hi'))
      rwa [E_mul_colour, if_pos (by simp)] at h
    · rfl

/-- The coefficient kills the cut ideal under a red last strand. -/
theorem sweepCoeff_addLast_mul_mem (hb : b ∈ red) (hσ : (σ ++ [b]).Nodup)
    {w : SizeAlgebra P (n + 1)} (hw : w ∈ cutIdeal P red (n + 1)) :
    sweepCoeff P red n b (addLast P n b (cornerIdem P n (orderLists red σ)) * w) = 0 := by
  have h : IsPiece red (σ ++ [b]) b σ := ⟨hσ, Or.inr ⟨hb, rfl⟩⟩
  set e' := cornerIdem P n (orderLists red σ)
  refine cutIdeal_induction' (motive := fun w => sweepCoeff P red n b (addLast P n b e' * w) = 0)
    (by simp) (fun x y hx hy => by rw [mul_add, map_add, hx, hy, add_zero])
    (fun i hi u s => ?_) (fun r hr u s => ?_) hw
  · have hib : i ≠ b := fun e => hi (e ▸ hb)
    induction u using coset_induction with
    | zero => simp
    | add x y hx hy => rw [add_mul, add_mul, mul_add, map_add, hx, hy, add_zero]
    | single d m p r =>
      have hd := Nat.lt_succ_iff.1 d.2
      rw [cosetMap_single_monomial, addLast_apply, addLast_apply]
      rcases hd.lt_or_eq with hd | hd
      · have hcol : Commute (X (n := n + 1) P n ^ p * cycle P n d) (colour P 0 i) :=
          ((commute_X_colour n 0 i).pow_left p).mul_left (commute_cycle hd.le fun l _ _ =>
            (commute_T_colour (by omega) (by omega) i).symm).symm
        have hstep : addStrand P n e' * colour P n b *
            (addStrand P n r * colour P n m * (X P n ^ p * cycle P n d) * colour P 0 i * s) =
            addStrand P n (e' * (r * colour P 0 i)) *
              (colour P n b * (colour P n m * (X P n ^ p * cycle P n d) * s)) := by
          rw [mul_assoc (addStrand P n r * colour P n m) _ (colour P 0 i), hcol.eq,
            ← mul_assoc (addStrand P n r * colour P n m), mul_assoc (addStrand P n r),
            (commute_colour n 0 m i).eq, ← mul_assoc (addStrand P n r),
            ← addStrand_colour (show 0 < n by omega), ← map_mul, map_mul _ e' (r * _)]
          simp only [mul_assoc]
          congr 1
          rw [← mul_assoc (colour P n b), ← (commute_addStrand_colour _ b).eq, mul_assoc]
        rw [hstep, sweepCoeff_addStrand_mul, cutMap_eq_zero.2 (Ideal.mul_mem_left _ _
          (Ideal.mul_mem_left _ _ (cyclotomicIdeal_le_cutIdeal
            (colour_zero_mem_cyclotomicIdeal hi)))), zero_mul]
      · have hstep : addStrand P n e' * colour P n b *
            (addStrand P n r * colour P n m * (X P n ^ p * cycle P n d) * colour P 0 i * s) =
            0 := by
          rw [show cycle (N := n + 1) P n d = fullCycle P n by rw [hd]; rfl,
            mul_assoc (addStrand P n r * colour P n m), mul_assoc (X P n ^ p),
            ← colour_mul_fullCycle, ← mul_assoc (X P n ^ p),
            ((commute_X_colour n n i).pow_left p).eq]
          simp only [mul_assoc]
          rw [← mul_assoc (colour P n b), ← (commute_addStrand_colour r b).eq, mul_assoc,
            ← mul_assoc (colour P n b) (colour P n m), (commute_colour n n b m).eq, mul_assoc,
            ← mul_assoc (colour P n b) (colour P n i), colour_mul_colour, if_neg hib.symm]
          simp
        rw [hstep, map_zero]
  · have e1 : addLast P n b e' * (u * redDots P (n + 1) r * s) =
        addLast P n b e' * redDots P (n + 1) r * (u * s) := by
      rw [h.addLast_eq, (commute_cornerIdem_colour n b).eq]
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc u, ← mul_assoc (cornerIdem P (n + 1) _), orderIdem_mul_redDots_mul h.1 hr]
      simp only [mul_assoc]
    rw [e1]
    by_cases hrb : r = b
    · subst hrb
      rw [addLast_mul_redDots_self fun l hl => h.notMem hb hl, mul_assoc, sweepCoeff_X_mul]
    · rw [addLast_mul_redDots_of_ne hrb, addLast_apply, mul_assoc, sweepCoeff_addStrand_mul,
        cutMap_eq_zero.2 (Ideal.mul_mem_left _ _ (mem_cutIdeal_of_generator
          (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩))), zero_mul]

/-! ### The strips -/

/-- A strip of one strand less under the word across all strands. -/
def sweepMap (hp' : IsIdempotentElem (cutMap P red n (cornerIdem P n (orderLists red σ))))
    (hq : IsIdempotentElem (cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ)))))
    (hq' : IsIdempotentElem (cutMap P red n (cornerIdem P n (orderLists red τ)))) :
    Strip (NonUnitalRingHom.id (CutAlgebra P red n)) hp'
        (NonUnitalRingHom.id (CutAlgebra P red n)) hq' →+
      Strip (cutAddLast P red n b) hp' (NonUnitalRingHom.id (CutAlgebra P red (n + 1))) hq :=
  AddMonoidHom.mk' (fun x => Strip.mk
    (cutAddLast P red n b x.val * (cutMap P red (n + 1) (fullCycle P n) *
      cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ)))))
    (by rw [← mul_assoc, ← map_mul]; exact congrArg ((cutAddLast P red n b) · * _) x.left_val)
    (by rw [mul_assoc, mul_assoc, NonUnitalRingHom.id_apply, hq.eq]))
    fun x y => Strip.ext (by simp [add_mul])

variable {hp' : IsIdempotentElem (cutMap P red n (cornerIdem P n (orderLists red σ)))}
  {hq : IsIdempotentElem (cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))))}
  {hq' : IsIdempotentElem (cutMap P red n (cornerIdem P n (orderLists red τ)))}

/-- The word under an element of the smaller strip, read on diagrams. -/
theorem map_mul_sweep (hb : b ∈ red) (hτ : (b :: τ).Nodup) {g : SizeAlgebra P n}
    (hg : g * cornerIdem P n (orderLists red τ) = g) :
    cutAddLast P red n b (cutMap P red n g) * (cutMap P red (n + 1) (fullCycle P n) *
        cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ)))) =
      cutMap P red (n + 1) (addLast P n b g * fullCycle P n) := by
  rw [cutMap_orderLists_cons hb, cutAddLast_cutMap, ← map_mul, ← map_mul,
    fullCycle_mul_addFirst (notMem_orderLists_tail hb hτ) (isIdempotentElem_cornerIdem _).eq,
    ← mul_assoc, ← map_mul, hg]

/-- **The strips agree.** -/
theorem sweepMap_bijective (hb : b ∈ red) (hσ : (σ ++ [b]).Nodup) (hτ : (b :: τ).Nodup) :
    Function.Bijective (sweepMap hp' hq hq') := by
  have h : IsPiece red (σ ++ [b]) b σ := ⟨hσ, Or.inr ⟨hb, rfl⟩⟩
  have hτm := notMem_orderLists_tail hb hτ
  set e := cornerIdem P n (orderLists red σ)
  set f := cornerIdem P n (orderLists red τ)
  have he : IsIdempotentElem e := isIdempotentElem_cornerIdem _
  have hf : IsIdempotentElem f := isIdempotentElem_cornerIdem _
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨g, hg⟩ := cutMap_surjective x.val
    have hx1 : cutMap P red n (e * g * f) = x.val := by
      have h1 : cutMap P red n e * x.val = x.val := x.left_val
      have h2 : x.val * cutMap P red n f = x.val := x.val_right
      rw [map_mul, map_mul, hg, h1, h2]
    have h0 := congrArg Strip.val hx
    rw [Strip.val_zero] at h0
    change cutAddLast P red n b x.val * _ = 0 at h0
    rw [← hx1, map_mul_sweep hb hτ (by rw [mul_assoc _ f f, hf.eq]), cutMap_eq_zero] at h0
    have h1 := sweepCoeff_addLast_mul_mem hb hσ h0
    rw [← mul_assoc, ← map_mul, sweepCoeff_addLast_mul_fullCycle, ← mul_assoc e, ← mul_assoc e e,
      he.eq] at h1
    exact Strip.ext (hx1.symm.trans h1)
  · suffices key : ∀ r, ∃ x, (sweepMap hp' hq hq' x).val =
        cutMap P red (n + 1) (addLast P n b e * r * addFirst P n b f) by
      obtain ⟨r, hr⟩ := cutMap_surjective y.val
      obtain ⟨x, hx⟩ := key r
      refine ⟨x, Strip.ext (hx.trans ?_)⟩
      have h1 : cutAddLast P red n b (cutMap P red n e) * y.val = y.val := y.left_val
      have h2 : y.val * cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))) =
        y.val := y.val_right
      rw [map_mul, map_mul, hr, ← cutAddLast_cutMap, ← cutMap_orderLists_cons hb, h1, h2]
    intro r
    induction r using coset_induction with
    | zero => exact ⟨0, by simp⟩
    | add r s hr hs =>
      obtain ⟨x, hx⟩ := hr
      obtain ⟨x', hx'⟩ := hs
      exact ⟨x + x', by rw [map_add, Strip.val_add, hx, hx', mul_add, add_mul, map_add]⟩
    | single d m p s =>
      rw [cosetMap_single_monomial]
      by_cases hm : m = b
      swap
      · exact ⟨0, by rw [← mul_assoc, addLast_mul_addLast_of_ne hm]; simp⟩
      subst hm
      rw [← mul_assoc, ← map_mul]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      swap
      · refine ⟨0, ?_⟩
        rw [map_zero, Strip.val_zero, mul_assoc (addLast P n m (e * s)), mul_assoc (X P n ^ p),
          cutMap_addLast_mul_X_pow_mul hb (fun l hl => h.notMem hb hl) s hp]
      rw [pow_zero, one_mul]
      rcases (Nat.lt_succ_iff.1 d.2).lt_or_eq with hd | hd
      · refine ⟨0, ?_⟩
        have hcyc : Commute (cycle (N := n + 1) P n d) (colour P 0 m) :=
          (commute_cycle hd.le fun l _ _ =>
            (commute_T_colour (by omega) (by omega) m).symm).symm
        rw [map_zero, Strip.val_zero, ← addFirst_mul_onceIdem hτm, addLast_apply,
          show addFirst P n m f = colour P 0 m * addFirst P n m f by
            rw [← addFirst_one, ← map_mul, one_mul]]
        rw [mul_assoc (colour P 0 m), ← (commute_onceIdem (addFirst P n m f)).eq,
          mul_assoc (addStrand P n (e * s)), mul_assoc (addStrand P n (e * s)),
          ← mul_assoc (colour P 0 m), ← mul_assoc (colour P n m * cycle P n d),
          ← mul_assoc (colour P n m * cycle P n d) (colour P 0 m),
          mul_assoc (colour P n m), hcyc.eq, ← mul_assoc (colour P n m),
          mul_assoc (colour P n m * colour P 0 m), (commute_onceIdem (cycle P n d)).eq.symm,
          ← mul_assoc (colour P n m * colour P 0 m),
          colour_mul_colour_mul_onceIdem (show n ≠ 0 by omega)]
        simp
      · refine ⟨Strip.mk (cutMap P red n (e * s * f))
          (by rw [NonUnitalRingHom.id_apply, ← map_mul, mul_assoc e s f, ← mul_assoc e e, he.eq])
          (by rw [NonUnitalRingHom.id_apply, ← map_mul, mul_assoc _ f f, hf.eq]), ?_⟩
        show cutAddLast P red n m (cutMap P red n (e * s * f)) * _ = _
        rw [map_mul_sweep hb hτ (by rw [mul_assoc _ f f, hf.eq]),
          show cycle (N := n + 1) P n d = fullCycle P n by rw [hd]; rfl,
          mul_assoc _ (fullCycle P n),
          fullCycle_mul_addFirst hτm hf.eq, ← mul_assoc, ← map_mul]

/-- **A red last strand that is first in the other order sweeps across all others.** -/
theorem exists_isRedSweep (hb : b ∈ red) (hσ : (σ ++ [b]).Nodup) (hτ : (b :: τ).Nodup) :
    ∃ (π : hq.Corner →+* hq'.Corner)
      (Φ : Strip (NonUnitalRingHom.id (CutAlgebra P red n)) hp'
          (NonUnitalRingHom.id (CutAlgebra P red n)) hq' →+
        Strip (cutAddLast P red n b) hp' (NonUnitalRingHom.id (CutAlgebra P red (n + 1))) hq),
      IsRedSweep (cutAddLast P red n b) hp' hq hq' π Φ ∧
      (∀ x, (Φ x).val = cutAddLast P red n b x.val * (cutMap P red (n + 1) (fullCycle P n) *
        cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))))) ∧
      ∀ g (β : hq.Corner), cornerVal β =
          cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))) *
            cutMap P red (n + 1) (addFirst P n b g) *
            cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ))) →
        cornerVal (π β) = cutMap P red n (cornerIdem P n (orderLists red τ)) * cutMap P red n g *
          cutMap P red n (cornerIdem P n (orderLists red τ)) := by
  have hτ' : (τ ++ [b]).Nodup := (List.perm_append_singleton b τ).nodup_iff.2 hτ
  let f := cornerIdem P n (orderLists red τ)
  let q := cutMap P red (n + 1) (cornerIdem P (n + 1) (orderLists red (b :: τ)))
  let K := cutMap P red (n + 1) (fullCycle P n) * q
  let j := cutAddLast P red n b
  have hf : IsIdempotentElem f := isIdempotentElem_cornerIdem _
  -- the strip under the sweep of the order left onto itself
  have hbij := sweepMap_bijective (hp' := hq') (hq := hq) (hq' := hq') hb hτ' hτ
  let Ψ := sweepMap hq' hq hq'
  let one : Strip (NonUnitalRingHom.id (CutAlgebra P red n)) hq'
      (NonUnitalRingHom.id (CutAlgebra P red n)) hq' := Strip.mk (cutMap P red n f) hq'.eq hq'.eq
  let inv : hq.Corner → hq'.Corner := fun β =>
    let x := (Equiv.ofBijective Ψ hbij).symm (op β • Ψ one)
    toCorner hq' x.val x.left_val x.val_right
  have hinv : ∀ β, j (cornerVal (inv β)) * K = j (cutMap P red n f) * K * cornerVal β := fun β =>
    congrArg Strip.val (Equiv.ofBijective_apply_symm_apply Ψ hbij (op β • Ψ one))
  have huniq : ∀ (β : hq.Corner) (a : hq'.Corner),
      j (cornerVal a) * K = j (cutMap P red n f) * K * cornerVal β → inv β = a := fun β a ha => by
    have h1 := hbij.1 (a₁ := (Equiv.ofBijective Ψ hbij).symm (op β • Ψ one))
      (a₂ := Strip.mk (cornerVal a) (mul_cornerVal a) (cornerVal_mul_self a))
      (Strip.ext ((hinv β).trans ha.symm))
    exact cornerVal_injective (congrArg Strip.val h1)
  let π : hq.Corner →+* hq'.Corner :=
    { toFun := inv
      map_one' := huniq 1 1 (by
        rw [cornerVal_one, cornerVal_one, mul_assoc, mul_assoc, hq.eq])
      map_mul' := fun β β' => huniq _ _ (by
        calc j (cornerVal (inv β * inv β')) * K
            = j (cornerVal (inv β)) * (j (cornerVal (inv β')) * K) := by
              rw [cornerVal_mul, map_mul, mul_assoc]
          _ = j (cornerVal (inv β) * cutMap P red n f) * K * cornerVal β' := by
              rw [hinv β', map_mul]; simp only [mul_assoc]
          _ = j (cornerVal (inv β)) * K * cornerVal β' := by rw [cornerVal_mul_self]
          _ = _ := by rw [hinv β, cornerVal_mul]; simp only [mul_assoc])
      map_zero' := huniq 0 0 (by simp)
      map_add' := fun β β' => huniq _ _ (by
        rw [cornerVal_add, cornerVal_add, map_add, add_mul, hinv β, hinv β', mul_add]) }
  have hfirst : ∀ g (β : hq.Corner),
      cornerVal β = q * cutMap P red (n + 1) (addFirst P n b g) * q →
      cornerVal (π β) = cutMap P red n f * cutMap P red n g * cutMap P red n f := by
    intro g β hβ
    have h0 : ∀ a : hq'.Corner, cornerVal a = cutMap P red n (f * g * f) → inv β = a := fun a ha =>
      huniq _ _ (by
        rw [ha, hβ, map_mul_sweep hb hτ (by rw [mul_assoc _ f f, hf.eq]),
          map_mul_sweep hb hτ hf.eq, show q = cutMap P red (n + 1) (addFirst P n b f) from
            cutMap_orderLists_cons hb, ← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [← fullCycle_mul_addFirst (notMem_orderLists_tail hb hτ)
            (g := f * g * f) (by rw [mul_assoc _ f f, hf.eq]),
          ← fullCycle_mul_addFirst (notMem_orderLists_tail hb hτ) hf.eq]
        simp only [mul_assoc, ← map_mul]
        rw [← mul_assoc f f, hf.eq])
    show cornerVal (inv β) = _
    rw [h0 (toCorner hq' (cutMap P red n (f * g * f))
      (by rw [← map_mul, mul_assoc f g f, ← mul_assoc f f, hf.eq])
      (by rw [← map_mul, mul_assoc _ f f, hf.eq])) rfl, cornerVal_toCorner, map_mul, map_mul]
  refine ⟨π, sweepMap hp' hq hq', ⟨fun a => ?_, sweepMap_bijective hb hσ hτ,
    fun a x => Strip.ext ?_, fun β x => Strip.ext ?_, fun y h₁ h₂ => ?_⟩, fun _ => rfl, hfirst⟩
  · obtain ⟨g, hg⟩ := cutMap_surjective (cornerVal a)
    refine ⟨toCorner hq (q * cutMap P red (n + 1) (addFirst P n b g) * q)
      (by rw [← mul_assoc, ← mul_assoc, hq.eq]) (by rw [mul_assoc _ q q, hq.eq]),
      cornerVal_injective ?_⟩
    rw [hfirst g _ (cornerVal_toCorner _ _ _), hg, mul_cornerVal, cornerVal_mul_self]
  · show j (cornerVal a * x.val) * K = j (cornerVal a) * (j x.val * K)
    rw [map_mul, mul_assoc]
  · show j (x.val * cornerVal (π β)) * K = j x.val * K * cornerVal β
    rw [map_mul, mul_assoc, show j (cornerVal (π β)) * K = _ from hinv β, ← mul_assoc, ← mul_assoc,
      ← map_mul, show x.val * cutMap P red n f = x.val from x.val_right]
  · have hσm : ∀ l ∈ orderLists red σ, b ∉ l := fun l hl =>
      IsPiece.notMem (σ := σ ++ [b]) ⟨hσ, Or.inr ⟨hb, rfl⟩⟩ hb hl
    set e := cornerIdem P n (orderLists red σ)
    have he : IsIdempotentElem e := isIdempotentElem_cornerIdem _
    suffices key : ∀ r, ∃ g, cutMap P red (n + 1) (addLast P n b e * r * addLast P n b e) =
        cutMap P red (n + 1) (addLast P n b (e * g * e)) by
      obtain ⟨r, rfl⟩ := cutMap_surjective y
      obtain ⟨g, hg⟩ := key r
      refine ⟨toCorner hp' (cutMap P red n (e * g * e))
        (by rw [← map_mul, mul_assoc e g e, ← mul_assoc e e, he.eq])
        (by rw [← map_mul, mul_assoc _ e e, he.eq]), ?_⟩
      rw [cornerVal_toCorner, cutAddLast_cutMap, ← hg, map_mul, map_mul, ← cutAddLast_cutMap, h₁,
        h₂]
    intro r
    induction r using coset_induction with
    | zero => exact ⟨0, by simp⟩
    | add r s hr hs =>
      obtain ⟨g, hg⟩ := hr
      obtain ⟨g', hg'⟩ := hs
      exact ⟨g + g', by simp only [mul_add, add_mul, map_add, hg, hg']⟩
    | single d m p s =>
      rw [cosetMap_single_monomial]
      by_cases hm : m = b
      swap
      · exact ⟨0, by rw [← mul_assoc, addLast_mul_addLast_of_ne hm]; simp⟩
      subst hm
      rw [← mul_assoc, ← map_mul]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      swap
      · refine ⟨0, ?_⟩
        rw [mul_assoc (addLast P n m (e * s)), mul_assoc (X P n ^ p),
          cutMap_addLast_mul_X_pow_mul hb hσm s hp]
        simp
      rw [pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos (d : ℕ) with hd | hd
      · exact ⟨s, by rw [hd, show cycle (N := n + 1) P n 0 = 1 from rfl, mul_one, ← map_mul]⟩
      · refine ⟨0, ?_⟩
        have hdn := Nat.lt_succ_iff.1 d.2
        obtain ⟨n, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
        obtain ⟨d', hd'⟩ : ∃ t, (d : ℕ) = t + 1 := ⟨d - 1, by omega⟩
        have hcyc : Commute (cycle (N := n + 1 + 1) P n d') (colour P (n + 1) m) :=
          (commute_cycle (by omega) fun l _ _ =>
            (commute_T_colour (by omega) (by omega) m).symm).symm
        rw [hd', cycle_succ, addLast_apply (n := n + 1) m (e * s), ← addLast_mul_onceIdem hσm,
          show addLast P (n + 1) m e = colour P (n + 1) m * addLast P (n + 1) m e by
            rw [← addLast_one, ← map_mul, one_mul],
          mul_assoc (colour P (n + 1) m) (addLast P (n + 1) m e),
          ← (commute_onceIdem (addLast P (n + 1) m e)).eq]
        simp only [mul_assoc]
        rw [← mul_assoc (cycle P n d'), hcyc.eq, mul_assoc (colour P (n + 1) m),
          ← mul_assoc (T P n), T_mul_colour (by omega), Equiv.swap_apply_right,
          mul_assoc (colour P n m), ← mul_assoc (colour P (n + 1) m),
          ← mul_assoc (cycle P n d'), ← (commute_onceIdem (cycle P n d')).eq,
          mul_assoc (onceIdem P (n + 1 + 1) m), ← mul_assoc (T P n),
          ← (commute_onceIdem (T P n)).eq, mul_assoc (onceIdem P (n + 1 + 1) m),
          ← mul_assoc (colour P (n + 1) m * colour P n m),
          colour_mul_colour_mul_onceIdem (show n + 1 ≠ n by omega)]
        simp

end FloerLinks.Webster.RedCut

end
