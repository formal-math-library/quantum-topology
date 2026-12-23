/-
The corners of orders of red colours in the cut quotient.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Piece
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Reduced
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Quotient

/-!
# The corners of orders in the cut quotient

For an order of red colours that do not repeat, the strips of the cut quotient starting at its
idempotent are those of its corner tensored with the strips of diagrams, and their higher `Tor`
vanishes. This is by induction on the strands: a last black strand comes from a passage along the
word across all strands, a last red one from its dot.

## Main statements

* `FloerLinks.Webster.RedCut.hasExactPull_cutMap`: the base change to the cut quotient.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra MulOpposite BalancedTensorProduct
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {c : I} {σ σ' : List I}

/-- A last black strand comes from the first place. -/
theorem IsPiece.isPassage_black (h : IsPiece red σ c σ') (hc : c ∉ red) :
    IsPassage (firstStrand P n c) (lastStrand P n c) (fullCycle P n)
      (cornerIdem P n (orderLists red σ')) red where
  hadd := fullCycle_hadd hc _
  hdot := fullCycle_hdot hc _
  hker := exists_pass_of_generators h (fun _ => exists_pass_pow hc _) fun hc' => absurd hc' hc
  hzero y := by
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_))
    rw [show (firstStrand P n c).add 1 = colour P 0 c from addFirst_one c]
    exact cyclotomicIdeal_le_cutIdeal (colour_zero_mem_cyclotomicIdeal hc)
  hmem _ hr := h.addLast_mem hr

/-- A last red strand is multiplied by its dot. -/
theorem IsPiece.isPassage_red (h : IsPiece red σ c σ') (hc : c ∈ red) :
    IsPassage (lastStrand P n c) (lastStrand P n c) (X P n)
      (cornerIdem P n (orderLists red σ')) red where
  hadd g y := by
    rw [show (lastStrand P n c).add g * X P n = X P n * (lastStrand P n c).add g from
      ((lastStrand P n c).commute_dot g).eq, mul_assoc]
  hdot _ := rfl
  hker := exists_pass_of_generators h (fun hc' => absurd hc hc') fun _ y => ⟨y, by
    rw [pass_apply, ← mul_assoc, ← show (lastStrand P n c).add 1 * X P n =
      X P n * (lastStrand P n c).add 1 from ((lastStrand P n c).commute_dot 1).eq, mul_assoc,
      (lastStrand P n c).theta_one_mul]⟩
  hzero y := by
    rw [← mul_assoc, show (lastStrand P n c).add (cornerIdem P n (orderLists red σ')) * X P n =
        addLast P n c (cornerIdem P n (orderLists red σ')) * redDots P (n + 1) c from
      (((lastStrand P n c).commute_dot _).eq).trans
        (addLast_mul_redDots_self fun l hl => h.notMem hc hl).symm]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩)))
  hmem _ hr := h.addLast_mem hr

/-- Without strands the cut ideal vanishes. -/
theorem eq_zero_of_mem_cutIdeal {r : SizeAlgebra P 0} (hr : r ∈ cutIdeal P red 0) : r = 0 := by
  refine cutIdeal_induction' (motive := fun r => r = 0) rfl
    (fun x y hx hy => by rw [hx, hy, add_zero])
    (fun i _ u s => ?_) (fun i _ u s => ?_) hr
  · rw [show colour (n := 0) P 0 i = 0 from funext fun ν => Finset.sum_eq_zero fun s _ =>
      if_neg (by simp [List.getElem?_eq_none (s.length_eq.trans ν.2).le]), mul_zero, zero_mul]
  · rw [show redDots P 0 i = 0 from funext fun ν => Finset.sum_eq_zero fun s _ => by
      rw [x_out P (by rw [ν.2]; exact Nat.zero_le _), zero_mul], mul_zero, zero_mul]

variable {Oe Of : Set (List I)}

/-- The strip of the cut quotient without strands is that of the diagrams. -/
theorem pull_zero (he : IsIdempotentElem (cornerIdem P 0 Oe))
    (hf : IsIdempotentElem (cornerIdem P 0 Of)) :
    IsTorAcyclic he.Corner (CutStrip red he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P 0)) he (NonUnitalRingHom.id _) hf) ∧
      Function.Bijective (Strip.pullHom : BalancedTensorProduct he.Corner (CutStrip red he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P 0)) he (NonUnitalRingHom.id _) hf) →+
          Strip (cutMap P red 0) he (cutMap P red 0) hf) := by
  have hinj : Function.Injective (cutMap P red 0) := fun a b hab =>
    sub_eq_zero.1 (eq_zero_of_mem_cutIdeal (cutMap_eq.1 hab))
  let read : ∀ {g : SizeAlgebra P 0} (hg : IsIdempotentElem g),
      Strip (NonUnitalRingHom.id (SizeAlgebra P 0)) he (NonUnitalRingHom.id _) hg →
        Strip (cutMap P red 0) he (cutMap P red 0) hg := fun hg x =>
    Strip.mk (cutMap P red 0 x.val) (by rw [← map_mul]; exact congrArg _ x.left_val)
      (by rw [← map_mul]; exact congrArg _ x.val_right)
  have hread : ∀ {g : SizeAlgebra P 0} (hg : IsIdempotentElem g), Function.Bijective (read hg) :=
    fun {g} hg => ⟨fun a b hab => Strip.ext (hinj (congrArg Strip.val hab)), fun y => by
      obtain ⟨r, hr⟩ := cutMap_surjective (red := red) y.val
      exact ⟨Strip.mk r (hinj (by rw [NonUnitalRingHom.id_apply, map_mul, hr, y.left_val]))
        (hinj (by rw [NonUnitalRingHom.id_apply, map_mul, hr, y.val_right])), Strip.ext hr⟩⟩
  let E : Strip (NonUnitalRingHom.id (SizeAlgebra P 0)) he (NonUnitalRingHom.id _) he
      →ₗ[he.Cornerᵐᵒᵖ] CutStrip red he :=
    { toFun := read he
      map_add' := fun a b => Strip.ext (by simp [read])
      map_smul' := fun a b => Strip.ext (by simp [read]) }
  let E' := LinearEquiv.ofBijective E (hread he)
  have := Strip.projective_of_le_left (i := NonUnitalRingHom.id (SizeAlgebra P 0)) (he := he)
    (hp := he) he.eq he.eq
  refine ⟨fun j => (isTorAcyclic_of_projective_left j).congr_left E', ?_⟩
  have hm := Strip.mulHom_bijective_of_le_left (i := NonUnitalRingHom.id (SizeAlgebra P 0))
    (he := he) (hp := he) (l := NonUnitalRingHom.id (SizeAlgebra P 0)) (hg := hf) he.eq he.eq
  refine (Function.Bijective.of_comp_iff _ (map_equiv_id_bijective E')).1 ?_
  convert (hread hf).comp hm using 1
  funext z
  induction z using tmul_induction with
  | zero => exact Strip.ext (by simp [read])
  | tmul a b => exact Strip.ext (by simp [E', E, read])
  | add a b ha hb =>
    simp only [Function.comp_apply, map_add] at ha hb ⊢
    rw [ha, hb]
    exact Strip.ext (by simp [read])

/-- A vanishing piece. -/
theorem pull_piece_zero {E : SizeAlgebra P n} (hE : IsIdempotentElem E) (h0 : E = 0)
    (he : IsIdempotentElem (cornerIdem P n Oe)) (hf : IsIdempotentElem (cornerIdem P n Of)) :
    IsTorAcyclic he.Corner (Strip (cutMap P red n) hE (cutMap P red n) he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he (NonUnitalRingHom.id _) hf) ∧
      Function.Bijective (Strip.pullHom : BalancedTensorProduct he.Corner
        (Strip (cutMap P red n) hE (cutMap P red n) he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he (NonUnitalRingHom.id _) hf) →+
          Strip (cutMap P red n) hE (cutMap P red n) hf) := by
  have h : ∀ {g : SizeAlgebra P n} {hg : IsIdempotentElem g}
      (x : Strip (cutMap P red n) hE (cutMap P red n) hg), x = 0 := fun x =>
    Strip.ext (x.left_val.symm.trans (by
      rw [show cutMap P red n E = 0 by rw [h0, map_zero], zero_mul]
      rfl))
  refine ⟨fun j => TorVanishes.of_family_left (ι := PEmpty.{1})
    (M' := fun _ => Strip (cutMap P red n) hE (cutMap P red n) he) (fun m => m.elim)
    (fun m => m.elim) (fun x => ⟨∅, fun T _ => ?_⟩) fun m => m.elim, fun a b _ => ?_,
    fun y => ⟨0, (h _).trans (h y).symm⟩⟩
  · rw [h x]
    exact Finset.sum_eq_zero fun m _ => m.elim
  · have hz : ∀ z : BalancedTensorProduct he.Corner (Strip (cutMap P red n) hE (cutMap P red n) he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he (NonUnitalRingHom.id _) hf), z = 0 :=
      fun z => by
        induction z using tmul_induction with
        | zero => rfl
        | tmul x y => rw [h x, map_zero]; rfl
        | add x y hx hy => rw [hx, hy, add_zero]
    rw [hz a, hz b]

/-- The higher `Tor` of the cut strips vanishes and their products are bijective. -/
theorem pull_cutStrip : ∀ (n : ℕ) {σ : List I}, σ.Nodup → ∀ (O : Set (List I))
    {g : SizeAlgebra P n} (hg : IsIdempotentElem g), g = cornerIdem P n O →
    IsTorAcyclic (isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).Corner
        (CutStrip red (isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)))
        (Strip (NonUnitalRingHom.id (SizeAlgebra P n))
          (isIdempotentElem_cornerIdem (orderLists red σ)) (NonUnitalRingHom.id _) hg) ∧
      Function.Bijective (Strip.pullHom : BalancedTensorProduct
        (isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).Corner
        (CutStrip red (isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)))
        (Strip (NonUnitalRingHom.id (SizeAlgebra P n))
          (isIdempotentElem_cornerIdem (orderLists red σ)) (NonUnitalRingHom.id _) hg) →+
        Strip (cutMap P red n) (isIdempotentElem_cornerIdem (orderLists red σ))
          (cutMap P red n) hg) := by
  intro n
  induction n with
  | zero =>
    intro σ _ O g hg hgO
    subst hgO
    exact pull_zero _ hg
  | succ n ih =>
    intro σ hσ O g hg hgO
    subst hgO
    have he : IsIdempotentElem (orderIdem P (n + 1) red σ) := isIdempotentElem_cornerIdem _
    have hcom : ∀ i, Commute (orderIdem P (n + 1) red σ) (colour P n i) :=
      fun i => commute_cornerIdem_colour n i
    have hle : ∀ i, orderIdem P (n + 1) red σ * (orderIdem P (n + 1) red σ * colour P n i) =
        orderIdem P (n + 1) red σ * colour P n i := fun i => by rw [← mul_assoc, he.eq]
    have hε : ∀ i, IsIdempotentElem (orderIdem P (n + 1) red σ * colour P n i) := fun i =>
      he.mul_of_commute (hcom i) (colour_mul_self n i)
    have hsum : ∑ i, orderIdem P (n + 1) red σ * colour P n i = orderIdem P (n + 1) red σ := by
      rw [← Finset.mul_sum, sum_colour (Nat.lt_succ_self n), mul_one]
    have key : ∀ (i : I) {E : SizeAlgebra P (n + 1)} (hE : IsIdempotentElem E),
        E = orderIdem P (n + 1) red σ * colour P n i →
        IsTorAcyclic he.Corner (Strip (cutMap P red (n + 1)) hE (cutMap P red (n + 1)) he)
            (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hg) ∧
          Function.Bijective (Strip.pullHom : BalancedTensorProduct he.Corner
            (Strip (cutMap P red (n + 1)) hE (cutMap P red (n + 1)) he)
            (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hg) →+
              Strip (cutMap P red (n + 1)) hE (cutMap P red (n + 1)) hg) := by
      intro i E hE hEq
      by_cases hi : i ∈ red ∧ ∀ σ', σ ≠ σ' ++ [i]
      · exact pull_piece_zero hE (hEq.trans (cornerIdem_mul_colour_eq_zero hi.1 hi.2)) he hg
      obtain ⟨σ', h⟩ : ∃ σ', IsPiece red σ i σ' := by
        by_cases hc : i ∈ red
        · push Not at hi
          obtain ⟨σ', hσ'⟩ := hi hc
          exact ⟨σ', hσ, .inr ⟨hc, hσ'⟩⟩
        · exact ⟨σ, hσ, .inl ⟨hc, rfl⟩⟩
      have hlast : addLast P n i (cornerIdem P n (orderLists red σ')) =
          orderIdem P (n + 1) red σ * colour P n i := h.addLast_eq
      have h₂ : orderIdem P (n + 1) red σ * addLast P n i (cornerIdem P n (orderLists red σ')) =
          addLast P n i (cornerIdem P n (orderLists red σ')) := by rw [hlast, hle]
      have h₁ : addLast P n i (cornerIdem P n (orderLists red σ')) * orderIdem P (n + 1) red σ =
          addLast P n i (cornerIdem P n (orderLists red σ')) := by
        rw [hlast, mul_assoc, ← (hcom i).eq, hle]
      have IH := fun l : List I => ih h.nodup {l} (isIdempotentElem_E (P := P) (n := n) l)
        (cornerIdem_singleton l).symm
      rw [← hlast] at hEq
      subst hEq
      by_cases hc : i ∈ red
      · exact (h.isPassage_red hc).piece IH h₁ h₂ h₁ h₂
      · have hup : ∀ u ∈ orderLists red σ', i :: u ∈ orderLists red σ := fun u hu => by
          obtain ⟨-, (⟨-, rfl⟩ | ⟨hc', -⟩)⟩ := h
          · rw [mem_orderLists, List.filter_cons, if_neg (by simpa using hc)]
            exact hu
          · exact absurd hc' hc
        obtain ⟨f₁, f₂⟩ := addFirst_orderIdem_mul (P := P) (n := n) i hup
        exact (h.isPassage_black hc).piece IH f₁ f₂ h₁ h₂
    exact ⟨Strip.isTorAcyclic_of_pieces (hε := hε) hle hsum fun i => (key i (hε i) rfl).1,
      Strip.pullHom_bijective_of_pieces (hε := hε) hle hsum fun i => (key i (hε i) rfl).2⟩

/-- **The base change of the strips to the cut quotient is exact.** -/
theorem hasExactPull_cutMap {σ : List I} (hσ : σ.Nodup) (n : ℕ) (O : Set (List I)) :
    HasExactPull (cutMap P red n) (isIdempotentElem_cornerIdem (orderLists red σ))
      (isIdempotentElem_cornerIdem O) :=
  pull_cutStrip n hσ O (isIdempotentElem_cornerIdem O) rfl

end FloerLinks.Webster.RedCut

end
