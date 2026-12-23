/-
First and last strands and the cut ideal.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Model
import Canon.FoamCategories.Webster.Proofs.RedCut.LeftTwist
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders
import Canon.Lemmas.FloerLinks.Webster.CornerFamily

/-!
# Strands at either end and the cut ideal

Strands added at the two ends are ways of adding a strand. Under a last strand the idempotent of an
order of the red colours is that of the order left, and the cut ideal of one strand less goes into
the cut ideal. A last black strand comes across from the first place by the word across all
strands, and a last red strand is multiplied by its dot. Both passages reach all coefficients of
the cut ideal, so they keep all coefficients.

## Main definitions

* `FloerLinks.Webster.RedCut.lastStrand`, `FloerLinks.Webster.RedCut.firstStrand`.
* `FloerLinks.Webster.RedCut.IsPiece`: the order left under a last colour.

## Main statements

* `FloerLinks.Webster.RedCut.exists_pass_pow`,
  `FloerLinks.Webster.RedCut.exists_pass_of_generators`: the coefficients of the cut ideal are
  reached.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {c : I}

/-- Sets that agree on the lists of the length at hand have the same idempotent. -/
theorem cornerIdem_congr {O O' : Set (List I)} (h : ∀ l : List I, l.length = n → (l ∈ O ↔ l ∈ O')) :
    cornerIdem P n O = cornerIdem P n O' :=
  ext_e fun ν s => by
    rw [cornerIdem_mul_e, cornerIdem_mul_e, if_congr (h s.1 (s.length_eq.trans ν.2)) rfl rfl]

/-- A dot past the last strand vanishes. -/
theorem X_eq_zero {a : ℕ} (h : n ≤ a) : X (n := n) P a = 0 :=
  funext fun ν => x_out P (ν.2.symm ▸ h)

/-- The dots on a red strand pass diagrams into an order without repeated red colours. -/
theorem orderIdem_mul_redDots_mul {σ : List I} (hσ : σ.Nodup) {r : I} (hr : r ∈ red)
    (g : SizeAlgebra P n) : cornerIdem P n (orderLists red σ) * (g * redDots P n r) =
      cornerIdem P n (orderLists red σ) * (redDots P n r * g) :=
  funext fun ν => by
    simp only [Pi.mul_apply, cornerIdem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · have h2 := congrFun (E_mul_redDots_mul (l := s.1)
        (by rw [show redPart red s.1 = σ from h]; exact hσ) hr g) ν
      simp only [Pi.mul_apply] at h2
      rwa [show E (n := n) P s.1 ν = e P s from E_apply ν s] at h2
    · rw [zero_mul, zero_mul]

/-- Over an order whose last colour cannot be `c` nothing has last colour `c`. -/
theorem cornerIdem_mul_colour_eq_zero {σ : List I} (hc : c ∈ red) (h : ∀ σ', σ ≠ σ' ++ [c]) :
    cornerIdem P (n + 1) (orderLists red σ) * colour P n c = 0 := by
  rw [colour_eq_cornerIdem, cornerIdem_mul_cornerIdem, cornerIdem_congr (O' := ∅) fun l hl => ?_]
  · exact ext_e fun ν s => by rw [cornerIdem_mul_e]; simp
  · refine iff_of_false (fun ⟨hl₁, hl₂⟩ => ?_) id
    obtain ⟨l', d, rfl⟩ : ∃ l' d, l = l' ++ [d] :=
      ⟨l.dropLast, l.getLast (by rintro rfl; simp at hl), (List.dropLast_append_getLast _).symm⟩
    obtain rfl : d = c := by simpa [show l'.length = n by simpa using hl] using hl₂
    exact h (redPart red l') (hl₁.symm.trans ((redPart_concat l' d).trans (if_pos hc)))

variable [Fintype I]

/-- The idempotents of all colour sequences add up to `1`. -/
theorem sum_E : ∑ t : List.Vector I n, E P t.1 = (1 : SizeAlgebra P n) := by
  have h : cornerIdem P n (Set.univ : Set (List I)) = 1 :=
    ext_e fun ν s => by rw [cornerIdem_mul_e, if_pos (Set.mem_univ _), Pi.one_apply, one_mul]
  rw [← h, cornerIdem_eq_sum P n]
  exact Finset.sum_nbij (fun t => t.1) (fun t _ => mem_listsOfLength.2 ⟨t.2, trivial⟩)
    (fun t _ t' _ h => Subtype.ext h)
    (fun L hL => ⟨⟨L, (mem_listsOfLength.1 hL).1⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩)
    (fun _ _ => rfl)

/-- Freeness at each sequence gives freeness on the places. -/
theorem isLeftFree_slots {j : SizeAlgebra P n →ₙ+* SizeAlgebra P (n + 1)}
    {w : ∀ t : List.Vector I (n + 1), Places t.1 n c → SizeAlgebra P (n + 1)}
    (h : ∀ t : List.Vector I (n + 1),
      IsLeftFree j (E P t.1) (fun m : Places t.1 n c => E P (t.1.eraseIdx m.1.1)) (w t)) :
    IsLeftFree j 1 (fun m : Slot n c × ℕ => slotIdem P m.1) fun m => w m.1.1 (m.1.2, m.2) :=
  (IsLeftFree.sum h (fun t => isIdempotentElem_E t.1)
    (fun s t hst => by
      show E P s.1 * E P t.1 = 0
      rw [E_mul_E, if_neg fun h => hst (Subtype.ext h)])
    sum_E).reindex (Equiv.sigmaProdDistrib _ ℕ)

variable (P) in
/-- A strand added at the right end. -/
def lastStrand (n : ℕ) (c : I) : Strand P n c where
  add := addLast P n c
  dot := X P n
  word m := lastWord P m.1.1.1 n c (m.1.2, m.2)
  free := isLeftFree_slots fun t => isLeftFree_addLast c t.2
  dot_word s q := by
    show X P n * (X P n ^ q * _) = X P n ^ (q + 1) * _
    rw [← mul_assoc, ← pow_succ']
  commute_dot r := commute_addLast_X c r
  map_smul a r := by simp [addLast_apply]
  word_idem m := by
    rw [lastWord, mul_assoc, mul_assoc, (isIdempotentElem_E _).eq]

variable (P) in
/-- A strand added at the left end. -/
def firstStrand (n : ℕ) (c : I) : Strand P n c where
  add := addFirst P n c
  dot := X P 0
  word m := firstWord P m.1.1.1 n c (m.1.2, m.2)
  free := isLeftFree_slots fun t => isLeftFree_addFirst c t.2
  dot_word s q := by
    show X P 0 * (X P 0 ^ q * _) = X P 0 ^ (q + 1) * _
    rw [← mul_assoc, ← pow_succ']
  commute_dot r := commute_addFirst_X c r
  map_smul a r := by simp [addFirst_apply, addLast_apply]
  word_idem m := by
    rw [firstWord, mul_assoc]
    congr 1
    conv_lhs => arg 2; rw [← List.reverse_reverse m.1.1.1, ← flipSize_E]
    rw [← map_mul, mul_assoc, (isIdempotentElem_E _).eq]

omit [Fintype I] in
/-- The colour of the last strand passes through the word across all strands. -/
theorem colour_mul_fullCycle (i : I) :
    colour (n := n + 1) P n i * fullCycle P n = fullCycle P n * colour P 0 i := by
  have key : ∀ d ≤ n, colour (n := n + 1) P n i * cycle P n d =
      cycle P n d * colour P (n - d) i := by
    intro d hd
    induction d with
    | zero => simp [cycle]
    | succ d ih =>
      rw [cycle, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc, T_mul_colour (by omega)]
      congr 2
      rw [show n - (d + 1) = n - 1 - d by omega, Equiv.swap_apply_left]
      congr 1
      omega
  simpa [fullCycle] using key n le_rfl

/-! ### The generators of the cut ideal -/

/-- A black first strand lies in the cut ideal. -/
theorem colour_zero_mem_cyclotomicIdeal {i : I} (hi : i ∉ red) :
    colour (n := n) P 0 i ∈ cyclotomicIdeal P n (cutPoly k red) := by
  have h := bottom_mul_mem_cyclotomicIdeal (P := P) (n := n) (a := cutPoly k red) (Pi.single i 1)
  rwa [show cutPoly k red * Pi.single i 1 = Pi.single i 1 by
    funext j; by_cases hj : j = i <;> simp [hj, cutPoly, hi],
    bottom_single, map_one, one_mul] at h

omit [Fintype I] in
/-- The dot of the first strand is the dot on its colour. -/
theorem X_zero_mul_colour (i : I) :
    X (n := n) P 0 * colour P 0 i = redDots P n i * colour P 0 i :=
  ext_e fun ν s => by
    simp only [Pi.mul_apply, mul_assoc, colour_mul_e, mul_ite, mul_zero]
    split_ifs with h
    · have h0 : s.1.idxOf i = 0 := by
        rcases hs : s.1 with _ | ⟨a, l⟩
        · simp [hs] at h
        · simp [hs] at h
          simp [h]
      rw [redDots, Finset.sum_mul, Finset.sum_eq_single s]
      · rw [mul_assoc, e_mul_self, h0]
        rfl
      · intro t _ ht
        rw [mul_assoc, e_mul_of_ne P ht, mul_zero]
      · simp
    · rfl

/-- The cut ideal is generated by black first strands and dots on red strands. -/
theorem cutIdeal_induction' {motive : SizeAlgebra P n → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (black : ∀ i ∉ red, ∀ u s, motive (u * colour P 0 i * s))
    (dot : ∀ i ∈ red, ∀ u s, motive (u * redDots P n i * s)) {r : SizeAlgebra P n}
    (hr : r ∈ cutIdeal P red n) : motive r := by
  refine cutIdeal_induction zero add (fun u g hg s => ?_) hr
  rcases hg with rfl | ⟨i, hi, rfl⟩
  · rw [bottom, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_induction _ motive add zero fun i _ => ?_
    by_cases hi : i ∈ red
    · rw [cutPoly, if_pos hi, Polynomial.aeval_X, X_zero_mul_colour, ← mul_assoc,
        mul_assoc (u * redDots P n i)]
      exact dot i hi u _
    · rw [cutPoly, if_neg hi, map_one, one_mul]
      exact black i hi u s
  · exact dot i hi u s

/-! ### The order left under a last colour -/

variable (red) in
/-- `σ'` is the order of the red colours left under a last strand of colour `c` in the order
`σ`. -/
def IsPiece (σ : List I) (c : I) (σ' : List I) : Prop :=
  σ.Nodup ∧ ((c ∉ red ∧ σ' = σ) ∨ (c ∈ red ∧ σ = σ' ++ [c]))

variable {σ σ' : List I}

omit [Fintype I] in
theorem IsPiece.nodup (h : IsPiece red σ c σ') : σ'.Nodup := by
  obtain ⟨hσ, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := h
  · exact hσ
  · exact (List.nodup_append.1 hσ).1

omit [Fintype I] in
theorem IsPiece.notMem (h : IsPiece red σ c σ') (hc : c ∈ red) {l : List I}
    (hl : l ∈ orderLists red σ') : c ∉ l := fun hcl => by
  obtain ⟨hσ, (⟨hc', -⟩ | ⟨-, rfl⟩)⟩ := h
  · exact hc' hc
  · have hmem : c ∈ σ' := by
      rw [← show redPart red l = σ' from hl]
      simp [redPart, hcl, hc]
    exact (List.nodup_append.1 hσ).2.2 c hmem c (by simp) rfl

/-- Under a last strand the idempotent of an order is that of the order left. -/
theorem IsPiece.addLast_eq (h : IsPiece red σ c σ') :
    addLast P n c (cornerIdem P n (orderLists red σ')) =
      cornerIdem P (n + 1) (orderLists red σ) * colour P n c := by
  rw [addLast_apply, addStrand_cornerIdem, colour_eq_cornerIdem, cornerIdem_mul_cornerIdem,
    cornerIdem_mul_cornerIdem]
  refine cornerIdem_congr fun l hl => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_left fun hc => ?_
  obtain ⟨l', d, rfl⟩ : ∃ l' d, l = l' ++ [d] :=
    ⟨l.dropLast, l.getLast (by rintro rfl; simp at hl), (List.dropLast_append_getLast _).symm⟩
  have hd : d = c := by simpa [show l'.length = n by simpa using hl] using hc
  subst hd
  rw [List.dropLast_concat]
  show redPart red l' = σ' ↔ redPart red (l' ++ [d]) = σ
  rw [redPart_concat]
  obtain ⟨-, (⟨hc, rfl⟩ | ⟨hc, rfl⟩)⟩ := h
  · rw [if_neg hc]
  · rw [if_pos hc]; simp

/-- The dot on a red strand under a last strand of another colour. -/
theorem addLast_mul_redDots_of_ne {r : I} (hr : r ≠ c) (O : Set (List I)) :
    addLast P n c (cornerIdem P n O) * redDots P (n + 1) r =
      addLast P n c (cornerIdem P n O * redDots P n r) := by
  rw [cornerIdem_eq_sum P n, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l hl' => ?_
  obtain ⟨hlen, h⟩ := mem_listsOfLength.1 hl'
  let t : List.Vector I n := ⟨l, hlen⟩
  rw [show l = t.1 from rfl]
  rw [E_mul_redDots, redDots_mul_E, addLast_E c t.2, E_mul_redDots, redDots_mul_E]
  by_cases hl : r ∈ t.1
  · have hlt : t.1.idxOf r < n := by
      simpa [t.2] using List.idxOf_lt_length_of_mem hl
    rw [List.idxOf_append_of_mem hl, addLast_apply, map_mul, addStrand_X hlt, mul_assoc,
      ← addLast_apply, addLast_E c t.2]
  · rw [List.idxOf_append_of_notMem hl, List.idxOf_cons_ne _ hr.symm, List.idxOf_nil,
      List.idxOf_eq_length hl, t.2, X_eq_zero (by omega), X_eq_zero le_rfl, zero_mul, zero_mul,
      map_zero]

/-- The dot on a red last strand of a colour met nowhere else. -/
theorem addLast_mul_redDots_self {O : Set (List I)} (hO : ∀ l ∈ O, c ∉ l) :
    addLast P n c (cornerIdem P n O) * redDots P (n + 1) c =
      X P n * addLast P n c (cornerIdem P n O) := by
  rw [cornerIdem_eq_sum P n, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl' => ?_
  obtain ⟨hlen, h⟩ := mem_listsOfLength.1 hl'
  let t : List.Vector I n := ⟨l, hlen⟩
  rw [show l = t.1 from rfl]
  rw [addLast_E c t.2, E_mul_redDots, redDots_mul_E, List.idxOf_append_of_notMem (hO _ h),
    List.idxOf_cons_self, t.2, add_zero]

/-- Where a colour is met nowhere, its dot vanishes. -/
theorem cornerIdem_mul_redDots_eq_zero {O : Set (List I)} (hO : ∀ l ∈ O, c ∉ l) :
    cornerIdem P n O * redDots P n c = 0 := by
  rw [cornerIdem_eq_sum P n, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l hl' => ?_
  obtain ⟨hlen, h⟩ := mem_listsOfLength.1 hl'
  rw [E_mul_redDots, redDots_mul_E, List.idxOf_eq_length (hO _ h), hlen, X_eq_zero le_rfl,
    zero_mul]

/-- **The cut ideal of one strand less goes into the cut ideal.** -/
theorem IsPiece.addLast_mem (h : IsPiece red σ c σ') {r : SizeAlgebra P n}
    (hr : r ∈ cutIdeal P red n) :
    addLast P n c (cornerIdem P n (orderLists red σ') * r) ∈ cutIdeal P red (n + 1) := by
  refine cutIdeal_induction'
    (motive := fun z => addLast P n c (cornerIdem P n (orderLists red σ') * z) ∈ _)
    (by simp) (fun x y hx hy => by rw [mul_add, map_add]; exact add_mem hx hy)
    (fun i hi u s => ?_) (fun i hi u s => ?_) hr
  · rw [← mul_assoc, map_mul, ← mul_assoc, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    rw [addLast_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show colour (n := 0) P 0 i = 0 from funext fun ν => Finset.sum_eq_zero fun s _ =>
        if_neg (by simp [List.getElem?_eq_none (s.length_eq.trans ν.2).le]), map_zero, zero_mul]
      exact zero_mem _
    · rw [addStrand_colour hn]
      exact Ideal.mul_mem_right _ _
        (cyclotomicIdeal_le_cutIdeal (colour_zero_mem_cyclotomicIdeal hi))
  · rw [← mul_assoc (cornerIdem P n _), orderIdem_mul_redDots_mul h.nodup hi, ← mul_assoc,
      mul_assoc _ u, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    by_cases hc : i = c
    · subst hc
      rw [cornerIdem_mul_redDots_eq_zero fun l hl => h.notMem hi hl, map_zero]
      exact zero_mem _
    · rw [← addLast_mul_redDots_of_ne hc]
      exact Ideal.mul_mem_left _ _
        (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))

/-! ### Passing to a last strand -/

theorem theta_colour_mul (e' : SizeAlgebra P n) (z : SizeAlgebra P (n + 1)) :
    (lastStrand P n c).theta red e' (colour P n c * z) = (lastStrand P n c).theta red e' z := by
  rw [← addLast_one]
  exact (lastStrand P n c).theta_one_mul e' z

theorem theta_addStrand_mul_killedLeft (e' r : SizeAlgebra P n) (p : ℕ)
    {z : SizeAlgebra P (n + 1)} (hz : z ∈ killedLeft P n (cutPoly k red)) :
    (lastStrand P n c).theta red e' (addStrand P n r * (X P n ^ p * z)) = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, y, rfl⟩ := hz
    rw [← mul_assoc (X P n ^ p), ← ((commute_addStrand_X b).pow_right p).eq, mul_assoc,
      ← mul_assoc (addStrand P n r), ← map_mul, ← theta_colour_mul e', ← mul_assoc (colour P n c),
      ← (commute_addStrand_colour _ c).eq]
    refine Finsupp.ext fun q => funext fun s => ?_
    show (lastStrand P n c).theta red e' ((lastStrand P n c).add (r * b) * _) q s = _
    rw [Strand.theta_add_mul_apply, cutMap_eq_zero.2 (Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (cyclotomicIdeal_le_cutIdeal hb))), zero_mul]
    rfl
  | zero => simp
  | add u w _ _ hu hw => rw [mul_add, mul_add, map_add, hu, hw, add_zero]
  | smul a u _ hu => rw [mul_smul_comm, mul_smul_comm, map_smul, hu, smul_zero]

/-- Diagrams under a first black strand pass to diagrams under a last one. -/
theorem fullCycle_hadd (hc : c ∉ red) (e' g : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) :
    (lastStrand P n c).theta red e'
        ((lastStrand P n c).add g * fullCycle P n * ((firstStrand P n c).add 1 * y)) =
      (lastStrand P n c).theta red e'
        (fullCycle P n * ((firstStrand P n c).add g * ((firstStrand P n c).add 1 * y))) := by
  show (lastStrand P n c).theta red e' (addLast P n c g * fullCycle P n * (addFirst P n c 1 * y)) =
    (lastStrand P n c).theta red e'
      (fullCycle P n * (addFirst P n c g * (addFirst P n c 1 * y)))
  have h := theta_addStrand_mul_killedLeft (c := c) e' 1 0
    (fullCycle_twist_mem_killedLeft (a := cutPoly k red) (c := c) (if_neg hc) g y)
  rw [map_one, one_mul, pow_zero, one_mul, sub_mul, sub_mul, map_sub, sub_eq_zero] at h
  rw [addFirst_one, addLast_apply, (commute_addStrand_colour g c).eq, mul_assoc, mul_assoc,
    theta_colour_mul, ← mul_assoc, ← mul_assoc, h, mul_assoc, mul_assoc]

/-- The dot of a first black strand passes to that of a last one. -/
theorem fullCycle_hdot (hc : c ∉ red) (e' : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) :
    (lastStrand P n c).theta red e'
        (fullCycle P n * ((firstStrand P n c).dot * ((firstStrand P n c).add 1 * y))) =
      (lastStrand P n c).theta red e'
        ((lastStrand P n c).dot * (fullCycle P n * ((firstStrand P n c).add 1 * y))) := by
  show (lastStrand P n c).theta red e' (fullCycle P n * (X P 0 * (addFirst P n c 1 * y))) =
    (lastStrand P n c).theta red e' (X P n * (fullCycle P n * (addFirst P n c 1 * y)))
  have hb : bottom (n := n + 1) P (cutPoly k red * Pi.single c 1) = colour P 0 c := by
    rw [show cutPoly k red * Pi.single c 1 = Pi.single c 1 by
      funext i; by_cases h : i = c <;> simp [h, cutPoly, hc], bottom_single, map_one, one_mul]
  have h := theta_addStrand_mul_killedLeft (c := c) e' 1 0
    (X_mul_fullCycle_memLeft (P := P) (n := n) (a := cutPoly k red) (Pi.single c 1) y)
  rw [hb, map_one, one_mul, pow_zero, one_mul, sub_mul, sub_mul, map_sub, sub_eq_zero] at h
  simp only [addFirst_one, ← mul_assoc]
  exact h.symm

/-- The coefficients of a power of the last dot times the word are reached. -/
theorem exists_pass_pow (hc : c ∉ red) (e' r : SizeAlgebra P n) (p : ℕ)
    (y : SizeAlgebra P (n + 1)) :
    ∃ x, pass red (firstStrand P n c) (lastStrand P n c) (fullCycle P n) e' x =
      (lastStrand P n c).theta red e'
        (addLast P n c r * (X P n ^ p * (fullCycle P n * (colour P 0 c * y)))) := by
  induction p generalizing y with
  | zero =>
    refine ⟨addFirst P n c r * (colour P 0 c * y), ?_⟩
    have h := fullCycle_hadd (red := red) hc e' r y
    rw [show (firstStrand P n c).add 1 = colour P 0 c from addFirst_one c,
      show (lastStrand P n c).add r = addLast P n c r from rfl, mul_assoc,
      show (firstStrand P n c).add r = addFirst P n c r from rfl] at h
    rw [pow_zero, one_mul, h, pass_apply, ← mul_assoc ((firstStrand P n c).add 1),
      show (firstStrand P n c).add 1 * addFirst P n c r = addFirst P n c r from
        (firstStrand P n c).add_one_mul_add r]
  | succ p ih =>
    obtain ⟨x, hx⟩ := ih (X P 0 * y)
    refine ⟨x, hx.trans (sub_eq_zero.1 ?_).symm⟩
    have hb : bottom (n := n + 1) P (cutPoly k red * Pi.single c 1) = colour P 0 c := by
      rw [show cutPoly k red * Pi.single c 1 = Pi.single c 1 by
        funext i; by_cases h : i = c <;> simp [h, cutPoly, hc], bottom_single, map_one, one_mul]
    have h := theta_addStrand_mul_killedLeft (c := c) e' r p
      (X_mul_fullCycle_memLeft (P := P) (n := n) (a := cutPoly k red) (Pi.single c 1) y)
    rw [hb] at h
    rw [← map_sub, addLast_apply, (commute_addStrand_colour r c).eq, mul_assoc, mul_assoc,
      ← mul_sub, theta_colour_mul, ← mul_sub]
    refine Eq.trans ?_ h
    congr 2
    rw [pow_succ, mul_assoc (X P n ^ p), ← mul_sub]
    congr 1
    simp only [sub_mul, mul_assoc]
    rw [← mul_assoc (X P 0) (colour P 0 c), (commute_X_colour 0 0 c).eq, mul_assoc]

/-- The part of the cut ideal under a last strand. -/
theorem exists_pass_of_generators (h : IsPiece red σ c σ')
    {S₀ : Strand P n c} {F : SizeAlgebra P (n + 1)}
    (hblack : c ∉ red → ∀ r p y, ∃ x, pass red S₀ (lastStrand P n c) F
      (cornerIdem P n (orderLists red σ')) x = (lastStrand P n c).theta red
        (cornerIdem P n (orderLists red σ'))
        (addLast P n c r * (X P n ^ p * (fullCycle P n * (colour P 0 c * y)))))
    (hred : c ∈ red → ∀ y, ∃ x, pass red S₀ (lastStrand P n c) F
      (cornerIdem P n (orderLists red σ')) x = (lastStrand P n c).theta red
        (cornerIdem P n (orderLists red σ')) (X P n * y))
    (z : SizeAlgebra P (n + 1))
    (hz : (lastStrand P n c).add (cornerIdem P n (orderLists red σ')) * z ∈
      cutIdeal P red (n + 1)) :
    ∃ x, pass red S₀ (lastStrand P n c) F (cornerIdem P n (orderLists red σ')) x =
      (lastStrand P n c).theta red (cornerIdem P n (orderLists red σ')) z := by
  set e' := cornerIdem P n (orderLists red σ')
  let W := LinearMap.range (pass red S₀ (lastStrand P n c) F e')
  suffices key : ∀ w ∈ cutIdeal P red (n + 1), (lastStrand P n c).theta red e' w ∈ W by
    have := key _ hz
    rwa [(lastStrand P n c).theta_idem_mul (isIdempotentElem_cornerIdem _)] at this
  intro w hw
  have he : ∀ v, (lastStrand P n c).theta red e' v =
      (lastStrand P n c).theta red e' (addLast P n c e' * v) := fun v =>
    ((lastStrand P n c).theta_idem_mul (isIdempotentElem_cornerIdem _) v).symm
  refine cutIdeal_induction' (motive := fun w => (lastStrand P n c).theta red e' w ∈ W)
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun i hi u s => ?_) (fun i hi u s => ?_) hw
  · induction u using coset_induction generalizing s with
    | zero => simp
    | add a b ha hb => rw [add_mul, add_mul, map_add]; exact add_mem (ha s) (hb s)
    | single d j p r =>
      rw [cosetMap_single_monomial, ← theta_colour_mul, addLast_apply]
      have hd := Nat.lt_succ_iff.1 d.2
      by_cases hj : j = c
      swap
      · rw [(commute_addStrand_colour r j).eq]
        simp only [← mul_assoc]
        rw [colour_mul_colour, if_neg (Ne.symm hj)]
        simp
      subst hj
      rw [theta_colour_mul]
      rcases hd.lt_or_eq with hd | hd
      · have hcol : Commute (X (n := n + 1) P n ^ p * cycle P n d) (colour P 0 i) :=
          ((commute_X_colour n 0 i).pow_left p).mul_left (commute_cycle hd.le fun l _ _ =>
            (commute_T_colour (by omega) (by omega) i).symm).symm
        rw [mul_assoc (addStrand P n r * colour P n j) _ (colour P 0 i), hcol.eq,
          ← mul_assoc (addStrand P n r * colour P n j), mul_assoc (addStrand P n r) (colour P n j),
          (commute_colour n 0 j i).eq, ← mul_assoc (addStrand P n r) (colour P 0 i),
          ← addStrand_colour (show 0 < n by omega), ← map_mul]
        have h0 := theta_addStrand_mul_killedLeft (c := j) (red := red) e' 1 0
          (addStrand_mul_mem_killedLeft (Ideal.mul_mem_left _ r
            (colour_zero_mem_cyclotomicIdeal (P := P) hi))
            (colour P n j * (X P n ^ p * cycle P n d) * s))
        rw [map_one, one_mul, pow_zero, one_mul] at h0
        simp only [mul_assoc] at h0 ⊢
        rw [h0]
        exact zero_mem _
      · have hF : cycle (N := n + 1) P n d = fullCycle P n := by rw [hd]; rfl
        rw [hF]
        have hstep :
            addStrand P n r * colour P n j * (X P n ^ p * fullCycle P n) * colour P 0 i * s =
              addLast P n j r * (X P n ^ p * (fullCycle P n * (colour P 0 j * (colour P 0 i * s))))
            := by
          rw [addLast_apply]
          simp only [mul_assoc]
          congr 1
          rw [← mul_assoc (fullCycle P n) (colour P 0 j), ← colour_mul_fullCycle,
            mul_assoc (colour P n j) (fullCycle P n), ← mul_assoc (X P n ^ p) (colour P n j),
            ((commute_X_colour n n j).pow_left p).eq, mul_assoc (colour P n j) (X P n ^ p),
            ← mul_assoc (colour P n j) (colour P n j), colour_mul_self]
        rw [hstep, ← mul_assoc (colour P 0 j), colour_mul_colour]
        split_ifs with hji
        · subst hji
          obtain ⟨x, hx⟩ := hblack hi r p s
          exact ⟨x, hx⟩
        · simp
  · have e1 : addLast P n c e' * (u * redDots P (n + 1) i * s) =
        addLast P n c e' * redDots P (n + 1) i * (u * s) := by
      rw [h.addLast_eq, (commute_cornerIdem_colour n c).eq]
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc u, ← mul_assoc (cornerIdem P (n + 1) _), orderIdem_mul_redDots_mul h.1 hi]
      simp only [mul_assoc]
    rw [he, e1]
    by_cases hic : i = c
    · subst hic
      rw [addLast_mul_redDots_self fun l hl => h.notMem hi hl, mul_assoc]
      obtain ⟨x, hx⟩ := hred hi (addLast P n i e' * (u * s))
      exact ⟨x, hx⟩
    · rw [addLast_mul_redDots_of_ne hic]
      convert zero_mem W
      refine Finsupp.ext fun q => funext fun t => ?_
      show (lastStrand P n c).theta red e' ((lastStrand P n c).add _ * _) q t = _
      rw [Strand.theta_add_mul_apply, cutMap_eq_zero.2 (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ (mem_cutIdeal_of_generator
          (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)))), zero_mul]
      rfl

end FloerLinks.Webster.RedCut

end
