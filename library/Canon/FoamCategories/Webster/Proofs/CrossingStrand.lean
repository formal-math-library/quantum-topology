/-
One strand split off from the diagrams of a KLR algebra.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Corner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Flip

/-!
# One strand split off at either end

For a colour `c` the diagrams of `n` strands map to those of `n + 1` strands by adding a strand of
colour `c` at the right end or at the left end. The diagrams into a given colour sequence are free
over the smaller algebra on the powers of the dot of that strand times the words that bring a
strand of colour `c` to that end, one for each position of `c` in the sequence; this holds on
either side.

## Main definitions

* `FloerLinks.Webster.addLast`, `FloerLinks.Webster.addFirst`: adding a strand.
* `FloerLinks.Webster.lastWord`, `FloerLinks.Webster.firstWord`: the basis.

## Main results

* `FloerLinks.Webster.isLeftFree_addLast`, `FloerLinks.Webster.isLeftFree_addFirst`,
  `FloerLinks.Webster.isRightFree_addLast`, `FloerLinks.Webster.isRightFree_addFirst`.
-/

noncomputable section

universe u v w

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

section Transport

variable {B R : Type u} [Ring B] [Ring R] {j : B →ₙ+* R} {e : R} {ι : Type v} {ι' : Type w}
  {x : ι → B} {y : ι → R}

/-- Freeness does not depend on the names of the indices. -/
theorem IsLeftFree.reindex (h : IsLeftFree j e x y) (g : ι' ≃ ι) :
    IsLeftFree j e (x ∘ g) (y ∘ g) where
  idem m := h.idem _
  mul_right m := h.mul_right _
  left_mul m := h.left_mul _
  exists_coeff z h₁ h₂ := by
    obtain ⟨c, hc, hs⟩ := h.exists_coeff z h₁ h₂
    refine ⟨c.equivMapDomain g.symm, fun m => by simpa using hc (g m), ?_⟩
    rw [Finsupp.sum_equivMapDomain, ← hs]
    simp
  eq_zero c hc hs := by
    have h0 := h.eq_zero (c.equivMapDomain g) (fun m => by simpa using hc (g.symm m))
      (by rw [Finsupp.sum_equivMapDomain]; exact hs)
    exact Finsupp.ext fun m => by simpa using DFunLike.congr_fun h0 (g m)

/-- An automorphism carries freeness over. -/
theorem IsLeftFree.map (h : IsLeftFree j e x y) (φ : R →+* R) (ψ : B →+* B)
    (hφ : ∀ r, φ (φ r) = r) (hψ : ∀ b, ψ (ψ b) = b) {j' : B →ₙ+* R}
    (hj : ∀ b, j' b = φ (j (ψ b))) : IsLeftFree j' (φ e) (ψ ∘ x) (φ ∘ y) where
  idem m := (h.idem m).map ψ
  mul_right m := by simp [← map_mul, h.mul_right]
  left_mul m := by simp [hj, hψ, ← map_mul, h.left_mul]
  exists_coeff z h₁ h₂ := by
    obtain ⟨c, hc, hs⟩ := h.exists_coeff (φ z)
      (by rw [← hφ (j 1), ← map_mul]; simpa [hj] using congrArg φ h₁)
      (by rw [← hφ e, ← map_mul, h₂])
    refine ⟨c.mapRange ψ (map_zero ψ), fun m => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply, Function.comp_apply, ← map_mul, hc]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp), ← hφ z, ← hs, map_finsuppSum]
      exact Finsupp.sum_congr fun m _ => by simp [hj, hψ]
  eq_zero c hc hs := by
    have h0 := h.eq_zero (c.mapRange ψ (map_zero ψ)) (fun m => ?_) ?_
    · exact Finsupp.ext fun m => by
        simpa [hψ] using congrArg ψ (DFunLike.congr_fun h0 m)
    · rw [Finsupp.mapRange_apply]
      conv_rhs => rw [← hc m]
      simp [hψ]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp), ← map_zero φ, ← hs, map_finsuppSum]
      exact Finsupp.sum_congr fun m _ => by simp [hj, hφ]

/-- An antiinvolution turns freeness on the left into freeness on the right. -/
theorem IsLeftFree.reflect (h : IsLeftFree j e x y) (φ : R →+ R) (ψ : B →+ B)
    (hmul : ∀ r s, φ (r * s) = φ s * φ r) (hmul' : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hφ : ∀ r, φ (φ r) = r) (hψ : ∀ b, ψ (ψ b) = b) (hj : ∀ b, φ (j b) = j (ψ b))
    (he : φ e = e) (hx : ∀ m, ψ (x m) = x m) (h1 : ψ 1 = 1) :
    IsRightFree j e x (φ ∘ y) where
  idem := h.idem
  left_mul m := by
    have := congrArg φ (h.mul_right m)
    rwa [hmul, he] at this
  mul_right m := by
    have := congrArg φ (h.left_mul m)
    rwa [hmul, hj, hx] at this
  exists_coeff z h₁ h₂ := by
    obtain ⟨c, hc, hs⟩ := h.exists_coeff (φ z)
      (by conv_rhs => rw [← h₂, hmul, hj, h1])
      (by conv_rhs => rw [← h₁, hmul, he])
    refine ⟨c.mapRange ψ (map_zero ψ), fun m => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply, ← hx, ← hmul', hc]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp), ← hφ z, ← hs, map_finsuppSum]
      exact Finsupp.sum_congr fun m _ => by simp [hmul, hj]
  eq_zero c hc hs := by
    have h0 := h.eq_zero (c.mapRange ψ (map_zero ψ)) (fun m => ?_) ?_
    · exact Finsupp.ext fun m => by
        simpa [hψ] using congrArg ψ (DFunLike.congr_fun h0 m)
    · rw [Finsupp.mapRange_apply]
      conv_rhs => rw [← hc m, hmul', hx]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp), ← map_zero φ, ← hs, map_finsuppSum]
      exact Finsupp.sum_congr fun m _ => by simp [hmul, hj, hφ]

end Transport

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ}

theorem cornerIdem_mul_cornerIdem (O O' : Set (List I)) :
    cornerIdem P n O * cornerIdem P n O' = cornerIdem P n (O ∩ O') :=
  ext_e fun ν s => by
    rw [Pi.mul_apply, mul_assoc, cornerIdem_mul_e, mul_ite, mul_zero, cornerIdem_mul_e,
      cornerIdem_mul_e, ← ite_and]
    simp [and_comm]

theorem cornerIdem_singleton (l : List I) : cornerIdem P n {l} = E P l :=
  ext_e fun ν s => by
    rw [cornerIdem_mul_e, Set.mem_singleton_iff]
    by_cases h : (l : Multiset I) = Finsupp.toMultiset ν.1
    · rw [show E (n := n) P l ν = e P ⟨l, h⟩ from dif_pos h, e_mul_e]
      split_ifs with h1 h2 h2
      · rw [h2]
      · exact absurd (Seq.ext h1.symm) h2
      · exact absurd (congrArg Seq.val h2).symm h1
      · rfl
    · rw [E_apply_of_ne _ h, zero_mul, if_neg fun hs : s.1 = l => h (by rw [← hs, s.2])]

theorem colour_eq_cornerIdem (a : ℕ) (i : I) :
    colour P a i = cornerIdem P n {l | l[a]? = some i} :=
  ext_e fun ν s => by
    rw [colour_mul_e, cornerIdem_mul_e]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; simp_all)

theorem isIdempotentElem_E (l : List I) : IsIdempotentElem (E (n := n) P l) := by
  rw [← cornerIdem_singleton]
  exact cornerIdem_mul_self

theorem isIdempotentElem_cornerIdem (O : Set (List I)) :
    IsIdempotentElem (cornerIdem P n O) :=
  cornerIdem_mul_self

theorem E_mul_cornerIdem (l : List I) (O : Set (List I)) :
    E P l * cornerIdem P n O = if l ∈ O then E P l else 0 := by
  rw [← cornerIdem_singleton, cornerIdem_mul_cornerIdem]
  split_ifs with h
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.singleton_inter_eq_empty.2 h]
    exact ext_e fun ν s => by rw [cornerIdem_mul_e]; simp

theorem cornerIdem_mul_E (l : List I) (O : Set (List I)) :
    cornerIdem P n O * E P l = if l ∈ O then E P l else 0 := by
  rw [← E_mul_cornerIdem, ← cornerIdem_singleton, cornerIdem_mul_cornerIdem,
    cornerIdem_mul_cornerIdem, Set.inter_comm]

theorem E_mul_colour (l : List I) (a : ℕ) (i : I) :
    E P l * colour (n := n) P a i = if l[a]? = some i then E P l else 0 := by
  rw [colour_eq_cornerIdem, E_mul_cornerIdem]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; simp_all)

theorem colour_mul_E (l : List I) (a : ℕ) (i : I) :
    colour (n := n) P a i * E P l = if l[a]? = some i then E P l else 0 := by
  rw [colour_eq_cornerIdem, cornerIdem_mul_E]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; simp_all)

theorem E_mul_E (l l' : List I) :
    E P l * E (n := n) P l' = if l = l' then E P l else 0 := by
  rw [← cornerIdem_singleton l', E_mul_cornerIdem]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; simp_all)

/-- Moving the entry in front of the last `d` ones to the end. -/
theorem eraseIdx_swapAt {t : List I} {a : ℕ} (h : a + 1 < t.length) :
    (swapAt t a).eraseIdx (a + 1) ++ [(swapAt t a)[a + 1]'(by
        rw [(swapAt_perm t a).length_eq]; exact h)] = t.eraseIdx a ++ [t[a]] := by
  obtain ⟨l₁, l₂, p, q, rfl, rfl⟩ := exists_eq_append_of_lt h
  simp [swapAt_append, List.eraseIdx_append_of_length_le]

/-- A coset word at a colour sequence moves one entry to the end. -/
theorem cycle_mul_E {t : List I} (ht : t.length = n + 1) (d : ℕ) (hd : d ≤ n) :
    cycle (N := n + 1) P n d * E P t =
      E P (t.eraseIdx (n - d) ++ [t[n - d]'(by omega)]) * cycle P n d := by
  induction d generalizing t with
  | zero =>
    rw [show cycle (N := n + 1) P n 0 = 1 from rfl, one_mul, mul_one]
    congr 1
    simp only [Nat.sub_zero]
    rw [List.eraseIdx_eq_take_drop_succ, List.drop_eq_nil_of_le (by omega), List.append_nil,
      ← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
  | succ d ih =>
    have hlen : (swapAt t (n - 1 - d)).length = n + 1 := by
      rw [(swapAt_perm _ _).length_eq, ht]
    rw [cycle, mul_assoc, T_mul_E, ← mul_assoc, ih hlen (by omega), mul_assoc]
    congr 2
    have he : n - d = n - 1 - d + 1 := by omega
    have h1 := eraseIdx_swapAt (t := t) (a := n - 1 - d) (by omega)
    have he' : n - (d + 1) = n - 1 - d := by omega
    simp only [he, he'] at h1 ⊢
    exact h1

variable [Fintype I]

variable (P n) in
/-- A strand of colour `c` added at the right end. -/
def addLast (c : I) : SizeAlgebra P n →ₙ+* SizeAlgebra P (n + 1) where
  toFun r := addStrand P n r * colour P n c
  map_zero' := by rw [map_zero, zero_mul]
  map_add' r s := by rw [map_add, add_mul]
  map_mul' r s := by
    rw [map_mul, mul_assoc (addStrand P n r) (colour P n c), ← mul_assoc (colour P n c),
      ← (commute_addStrand_colour s c).eq, mul_assoc (addStrand P n s), colour_mul_self, mul_assoc]

theorem addLast_apply (c : I) (r : SizeAlgebra P n) :
    addLast P n c r = addStrand P n r * colour P n c := rfl

theorem addLast_one (c : I) : addLast P n c 1 = colour P n c := by
  rw [addLast_apply, map_one, one_mul]

theorem commute_addLast_X (c : I) (r : SizeAlgebra P n) :
    Commute (addLast P n c r) (X P n) :=
  (commute_addStrand_X r).mul_left (commute_X_colour n n c).symm

theorem addLast_E (c : I) {l : List I} (hl : l.length = n) :
    addLast P n c (E P l) = E P (l ++ [c]) := by
  rw [addLast_apply, addStrand_E, if_pos hl, Finset.sum_mul, Finset.sum_eq_single c]
  · rw [E_mul_colour, if_pos (by simp [← hl])]
  · intro i _ hi
    rw [E_mul_colour, if_neg (by simp [← hl, hi])]
  · simp

theorem reflect_addLast (c : I) (r : SizeAlgebra P n) :
    reflect P (n + 1) (addLast P n c r) = addLast P n c (reflect P n r) := by
  rw [addLast_apply, addLast_apply, reflect_mul, reflect_colour, ← addStrand_reflect,
    (commute_addStrand_colour _ c).eq]

/-- The positions of a colour, with a power of a dot. -/
abbrev Places (t : List I) (n : ℕ) (c : I) : Type := {p : Fin (n + 1) // t[(p : ℕ)]? = some c} × ℕ

variable (P) in
/-- The word that takes the strand in position `p` to the right end, with dots there. -/
def lastWord (t : List I) (n : ℕ) (c : I) (m : Places t n c) : SizeAlgebra P (n + 1) :=
  X P n ^ m.2 * (cycle P n (n - m.1.1) * E P t)

theorem cycle_place_mul_E {t : List I} (ht : t.length = n + 1) {c : I} (p : Fin (n + 1))
    (hp : t[(p : ℕ)]? = some c) : cycle (N := n + 1) P n (n - p) * E P t =
      addLast P n c (E P (t.eraseIdx p)) * cycle P n (n - p) := by
  have hp' := p.2
  rw [cycle_mul_E ht _ (by omega), addLast_E c (by
    rw [List.length_eraseIdx_of_lt (by omega), ht]; omega)]
  have he : n - (n - (p : ℕ)) = p := by omega
  simp only [he]
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hp
  rw [hp]

theorem lastWord_eq {t : List I} (ht : t.length = n + 1) {c : I} (m : Places t n c) :
    lastWord P t n c m = addLast P n c (E P (t.eraseIdx m.1.1)) * (X P n ^ m.2 *
      cycle P n (n - m.1.1)) := by
  rw [lastWord, cycle_place_mul_E ht _ m.1.2, ← mul_assoc, ← mul_assoc,
    ((commute_addLast_X c _).pow_right _).eq]

/-- The value of one coefficient on a coset word with dots. -/
theorem cosetMap_single_monomial (d : Fin (n + 1)) (c : I) (p : ℕ) (r : SizeAlgebra P n) :
    cosetMap P n (Pi.single d (Pi.single c (Polynomial.monomial p r))) =
      addLast P n c r * (X P n ^ p * cycle P n d) := by
  rw [cosetMap_single, topColour_single, topHom_monomial, addLast_apply,
    mul_assoc (addStrand P n r), ((commute_X_colour n n c).pow_left p).eq]
  simp only [mul_assoc]

/-- The diagrams from `t` to sequences ending with `c` are free on the left over those of one
strand less. -/
theorem isLeftFree_addLast (c : I) {t : List I} (ht : t.length = n + 1) :
    IsLeftFree (addLast P n c) (E P t)
      (fun m : Places t n c => E P (t.eraseIdx m.1.1)) (lastWord P t n c) where
  idem _ := isIdempotentElem_E _
  mul_right m := by rw [lastWord, mul_assoc, mul_assoc, (isIdempotentElem_E t).eq]
  left_mul m := by
    rw [lastWord_eq ht, ← mul_assoc, ← map_mul, (isIdempotentElem_E _).eq]
  exists_coeff y h₁ h₂ := by
    rw [addLast_one] at h₁
    suffices key : ∀ z, ∃ g : Places t n c →₀ SizeAlgebra P n,
        (∀ m, g m * E P (t.eraseIdx m.1.1) = g m) ∧
          g.sum (fun m b => addLast P n c b * lastWord P t n c m) = colour P n c * (z * E P t) by
      obtain ⟨g, hg, hs⟩ := key y
      exact ⟨g, hg, hs.trans (by rw [h₂, h₁])⟩
    intro z
    induction z using coset_induction with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨g, hg, hs⟩ := ha
      obtain ⟨g', hg', hs'⟩ := hb
      refine ⟨g + g', fun m => by simp [add_mul, hg, hg'], ?_⟩
      rw [Finsupp.sum_add_index' (fun m => by simp) (fun m a b => by rw [map_add, add_mul]),
        hs, hs', add_mul, mul_add]
    | single d i p r =>
      have hd := d.2
      have hdle : (d : ℕ) ≤ n := by omega
      have hcol : colour (n := n + 1) P n c * addLast P n i r =
          if i = c then addLast P n c r else 0 := by
        rw [addLast_apply, ← mul_assoc, ← (commute_addStrand_colour r c).eq, mul_assoc,
          colour_mul_colour]
        split_ifs with h h' h'
        · rw [addLast_apply]
        · exact absurd h.symm h'
        · exact absurd h'.symm h
        · rw [mul_zero]
      rw [cosetMap_single_monomial]
      simp only [← mul_assoc, hcol]
      split_ifs with hi
      swap
      · exact ⟨0, by simp⟩
      by_cases hp : t[n - (d : ℕ)]? = some c
      · let m : Places t n c := (⟨⟨n - d, by omega⟩, hp⟩, p)
        refine ⟨Finsupp.single m (r * E P (t.eraseIdx m.1.1)), fun m' => ?_, ?_⟩
        · rw [Finsupp.single_apply]
          split_ifs with h
          · subst h
            rw [mul_assoc, (isIdempotentElem_E _).eq]
          · rw [zero_mul]
        · rw [Finsupp.sum_single_index (by simp), map_mul, mul_assoc, lastWord_eq ht,
            ← mul_assoc (addLast P n c (E P _)), ← map_mul, (isIdempotentElem_E _).eq,
            ← lastWord_eq ht, lastWord]
          simp only [m, show n - (n - (d : ℕ)) = d by omega, mul_assoc]
      · refine ⟨0, by simp, ?_⟩
        rw [Finsupp.sum_zero_index, mul_assoc, mul_assoc, cycle_mul_E ht _ hdle,
          ← mul_assoc (X P n ^ p), ← mul_assoc, ← mul_assoc]
        rw [addLast_apply, mul_assoc (addStrand P n r), ← ((commute_X_colour n n c).pow_left p).eq]
        simp only [mul_assoc]
        rw [← mul_assoc (colour P n c), colour_mul_E, if_neg, zero_mul, mul_zero, mul_zero]
        rw [List.getElem?_eq_getElem (by omega)] at hp
        rw [List.getElem?_append_right (by rw [List.length_eraseIdx_of_lt (by omega), ht]; omega)]
        simpa [List.length_eraseIdx_of_lt, show n - (d : ℕ) < t.length by omega, ht] using hp
  eq_zero g hg hs := by
    let C : Places t n c → Fin (n + 1) → I → Polynomial (SizeAlgebra P n) := fun m =>
      Pi.single ⟨n - m.1.1, by omega⟩ (Pi.single c (Polynomial.monomial m.2 (g m)))
    have h0 : ∑ m ∈ g.support, C m = 0 := by
      refine cosetMap_injective ?_
      rw [map_zero, map_sum, ← hs]
      refine Finset.sum_congr rfl fun m _ => ?_
      show _ = addLast P n c (g m) * lastWord P t n c m
      rw [cosetMap_single_monomial, lastWord_eq ht]
      conv_rhs => rw [← mul_assoc, ← map_mul, hg]
    refine Finsupp.ext fun m => ?_
    by_contra hm
    have h1 := congrArg (Polynomial.coeff · m.2)
      (congrFun (congrFun h0 ⟨n - m.1.1, by omega⟩) c)
    rw [Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Pi.zero_apply, Polynomial.coeff_zero,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single m] at h1
    · exact hm (by simpa [C] using h1)
    · intro m' _ hne
      by_cases hp : (⟨n - m'.1.1, by omega⟩ : Fin (n + 1)) = ⟨n - m.1.1, by omega⟩
      · have hp' : m'.1 = m.1 := Subtype.ext (Fin.ext (by
          have := congrArg Fin.val hp
          simp only at this
          omega))
        have hk : m'.2 ≠ m.2 := fun h => hne (Prod.ext hp' h)
        simp [C, hp, Polynomial.coeff_monomial, hk]
      · simp [C, Pi.single_eq_of_ne (Ne.symm hp)]
    · intro h
      exact absurd (Finsupp.mem_support_iff.2 hm) h

/-- The diagrams from sequences ending with `c` to `t` are free on the right over those of one
strand less. -/
theorem isRightFree_addLast (c : I) {t : List I} (ht : t.length = n + 1) :
    IsRightFree (addLast P n c) (E P t) (fun m : Places t n c => E P (t.eraseIdx m.1.1))
      (reflect P (n + 1) ∘ lastWord P t n c) :=
  (isLeftFree_addLast c ht).reflect (reflect P (n + 1)).toAddMonoidHom
    (reflect P n).toAddMonoidHom reflect_mul reflect_mul reflect_reflect reflect_reflect
    (reflect_addLast c) (reflect_E _) (fun _ => reflect_E _) reflect_one

variable (P n) in
/-- The flip of the diagrams from left to right in every weight. -/
def flipSize : SizeAlgebra P n →ₐ[k] SizeAlgebra P n :=
  AlgHom.pi fun ν => (flip P ν.1).comp (Pi.evalAlgHom k _ ν)

omit [Fintype I] in
theorem flipSize_apply (r : SizeAlgebra P n) (ν : SizeWeight I n) :
    flipSize P n r ν = flip P ν.1 (r ν) := rfl

omit [Fintype I] in
theorem flipSize_flipSize (r : SizeAlgebra P n) : flipSize P n (flipSize P n r) = r :=
  funext fun _ => flip_flip P _

omit [Fintype I] in
theorem flipSize_E (l : List I) : flipSize P n (E P l) = E P l.reverse := by
  funext ν
  rw [flipSize_apply]
  by_cases h : (l : Multiset I) = Finsupp.toMultiset ν.1
  · rw [show E (n := n) P l ν = e P ⟨l, h⟩ from dif_pos h, flip_e]
    exact (E_apply ν (Seq.rev ⟨l, h⟩)).symm
  · rw [E_apply_of_ne _ h, map_zero, E_apply_of_ne]
    exact fun h' => h ((Multiset.coe_eq_coe.2 (List.reverse_perm l)).symm.trans h')

omit [Fintype I] in
theorem flipSize_X {a : ℕ} (ha : a < n) : flipSize P n (X P a) = X P (n - 1 - a) :=
  funext fun ν => by rw [flipSize_apply, X, flip_x P (ν.2.symm ▸ ha), ν.2]; rfl

omit [Fintype I] in
theorem flipSize_colour {a : ℕ} (ha : a < n) (i : I) :
    flipSize P n (colour P a i) = colour P (n - 1 - a) i := by
  funext ν
  rw [flipSize_apply, colour, map_sum, colour]
  refine Fintype.sum_equiv ⟨Seq.rev, Seq.rev, Seq.rev_rev, Seq.rev_rev⟩ _ _ fun s => ?_
  have hl : s.1.length = n := s.length_eq.trans ν.2
  rw [apply_ite (flip P ν.1), map_zero, flip_e]
  refine if_congr ?_ rfl rfl
  simp only [Equiv.coe_fn_mk, Seq.rev]
  rw [List.getElem?_reverse (by omega), hl, show n - 1 - (n - 1 - a) = a by omega]

theorem flipSize_sameColour {a : ℕ} (ha : a + 1 < n) :
    flipSize P n (sameColour P a) = sameColour P (n - 2 - a) := by
  rw [sameColour, sameColour, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, flipSize_colour (by omega), flipSize_colour ha,
    show n - 1 - a = n - 2 - a + 1 by omega, show n - 1 - (a + 1) = n - 2 - a by omega,
    (commute_colour _ _ i i).eq]

theorem sameColour_mul_self (a : ℕ) :
    sameColour (n := n) P a * sameColour P a = sameColour P a := by
  rw [sameColour, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [(commute_colour (a + 1) a i i).mul_mul_mul_comm, colour_mul_self, colour_mul_self]
  · intro j _ hj
    rw [(commute_colour (a + 1) a i j).mul_mul_mul_comm, colour_mul_colour, if_neg hj.symm,
      zero_mul]
  · simp

variable (P n) in
/-- The sign `-1` on two strands of one colour. -/
def crossingTwist (a : ℕ) : SizeAlgebra P n := 1 - (2 : k) • sameColour P a

theorem crossingTwist_mul_self (a : ℕ) :
    crossingTwist P n a * crossingTwist P n a = 1 := by
  rw [crossingTwist, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
    sameColour_mul_self, smul_smul]
  module

theorem flipSize_crossingTwist {a : ℕ} (ha : a + 1 < n) :
    flipSize P n (crossingTwist P n a) = crossingTwist P n (n - 2 - a) := by
  rw [crossingTwist, crossingTwist, map_sub, map_one, map_smul, flipSize_sameColour ha]

theorem flipSize_T {a : ℕ} (ha : a + 1 < n) :
    flipSize P n (T P a) = T P (n - 2 - a) * crossingTwist P n (n - 2 - a) := by
  refine ext_e fun ν s => ?_
  have hb : n - 2 - a + 1 < s.1.length := by rw [s.length_eq, ν.2]; omega
  obtain ⟨l₁, l₂, p, q, hs, hl⟩ := exists_eq_append_of_lt hb
  rw [flipSize_apply, T, flip_tau P (ν.2.symm ▸ ha), ν.2, flipTau_mul_e,
    crossingSign_append hs hl.symm, Pi.mul_apply, T, mul_assoc]
  have hsame : sameColour (n := n) P (n - 2 - a) ν * e P s = if p = q then e P s else 0 := by
    rw [sameColour, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.mul_apply, mul_assoc, colour_mul_e, mul_ite, mul_zero, hs, ← hl,
      List.getElem?_append_right (le_refl l₁.length),
      List.getElem?_append_right (Nat.le_succ l₁.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq]
    by_cases hpq : p = q
    · subst hpq
      simp
    · rw [if_neg hpq]
      exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all
  rw [crossingTwist, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, sub_mul, one_mul, smul_mul_assoc,
    hsame]
  split_ifs with h
  · rw [show (-1 : k) = 1 - 2 by norm_num, sub_smul, one_smul, mul_sub, mul_smul_comm]
  · rw [smul_zero, sub_zero, one_smul]

variable (P n) in
/-- A strand of colour `c` added at the left end. -/
def addFirst (c : I) : SizeAlgebra P n →ₙ+* SizeAlgebra P (n + 1) :=
  ((flipSize P (n + 1)).toRingHom.toNonUnitalRingHom).comp
    ((addLast P n c).comp (flipSize P n).toRingHom.toNonUnitalRingHom)

theorem addFirst_apply (c : I) (r : SizeAlgebra P n) :
    addFirst P n c r = flipSize P (n + 1) (addLast P n c (flipSize P n r)) := rfl

theorem addFirst_one (c : I) : addFirst P n c 1 = colour P 0 c := by
  rw [addFirst_apply, map_one, addLast_one, flipSize_colour (Nat.lt_succ_self n)]
  simp

theorem addFirst_E (c : I) {l : List I} (hl : l.length = n) :
    addFirst P n c (E P l) = E P (c :: l) := by
  rw [addFirst_apply, flipSize_E, addLast_E c (by simpa), flipSize_E]
  simp

theorem addFirst_X (c : I) {a : ℕ} (ha : a < n) :
    addFirst P n c (X P a) = X P (a + 1) * colour P 0 c := by
  rw [addFirst_apply, flipSize_X ha, addLast_apply, addStrand_X (by omega), map_mul,
    flipSize_X (by omega), flipSize_colour (Nat.lt_succ_self n),
    show n + 1 - 1 - (n - 1 - a) = a + 1 by omega]
  simp

theorem addFirst_T (c : I) {a : ℕ} (ha : a + 1 < n) :
    addFirst P n c (T P a) = T P (a + 1) * colour P 0 c := by
  have hs : addStrand P n (crossingTwist P n (n - 2 - a)) =
      crossingTwist P (n + 1) (n - 2 - a) := by
    rw [crossingTwist, crossingTwist, map_sub, map_one, map_smul, sameColour, sameColour, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, addStrand_colour (by omega), addStrand_colour (by omega)]
  rw [addFirst_apply, flipSize_T ha, addLast_apply, map_mul (addStrand P n),
    addStrand_T (by omega), hs, map_mul, map_mul, flipSize_T (by omega),
    flipSize_colour (Nat.lt_succ_self n), flipSize_crossingTwist (by omega),
    show n + 1 - 2 - (n - 2 - a) = a + 1 by omega,
    mul_assoc (T P (a + 1)), crossingTwist_mul_self, mul_one]
  simp

theorem commute_addFirst_X (c : I) (r : SizeAlgebra P n) :
    Commute (addFirst P n c r) (X P 0) := by
  have h := (commute_addLast_X c (flipSize P n r)).map (flipSize P (n + 1))
  rwa [flipSize_X (Nat.lt_succ_self n), ← addFirst_apply, show n.succ - 1 - n = 0 by omega] at h

variable (P) in
/-- The word that takes the strand in position `p` to the left end, with dots there. -/
def firstWord (t : List I) (n : ℕ) (c : I) (m : Places t n c) : SizeAlgebra P (n + 1) :=
  X P 0 ^ m.2 * flipSize P (n + 1) (cycle P n m.1.1 * E P t.reverse)

/-- The positions of a colour in a sequence, seen from the right. -/
def placesRev {t : List I} (ht : t.length = n + 1) (c : I) :
    Places t n c ≃ Places t.reverse n c :=
  (Fin.revPerm.subtypeEquiv fun p => by
    have := p.2
    rw [Fin.revPerm_apply, List.getElem?_reverse (by rw [Fin.val_rev]; omega), ht, Fin.val_rev]
    exact iff_of_eq (congrArg (fun q => t[q]? = some c) (by omega))).prodCongr (Equiv.refl ℕ)

omit [Fintype I] in
theorem placesRev_eraseIdx {t : List I} (ht : t.length = n + 1) (c : I) (m : Places t n c) :
    t.reverse.eraseIdx (placesRev ht c m).1.1 = (t.eraseIdx m.1.1).reverse := by
  have hp := m.1.1.2
  have he : ((placesRev ht c m).1.1 : ℕ) = t.length - (m.1.1 + 1) := by
    simp [placesRev, Fin.val_rev, ht]
  rw [he, List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.reverse_append,
    List.take_reverse, List.drop_reverse]
  congr 2
  · congr 1; omega
  · congr 1; omega

/-- The diagrams from `t` to sequences beginning with `c` are free on the left over those of one
strand less. -/
theorem isLeftFree_addFirst (c : I) {t : List I} (ht : t.length = n + 1) :
    IsLeftFree (addFirst P n c) (E P t)
      (fun m : Places t n c => E P (t.eraseIdx m.1.1)) (firstWord P t n c) := by
  have h := ((isLeftFree_addLast (P := P) c (t := t.reverse) (by simpa using ht)).map
    (flipSize P (n + 1)).toRingHom (flipSize P n).toRingHom flipSize_flipSize flipSize_flipSize
    (j' := addFirst P n c) fun _ => rfl).reindex (placesRev ht c)
  have e1 : (flipSize P (n + 1)).toRingHom (E P t.reverse) = E P t :=
    (flipSize_E _).trans (by rw [List.reverse_reverse])
  rw [e1] at h
  convert h using 1
  · funext m
    show E P _ = flipSize P n (E P _)
    rw [placesRev_eraseIdx, flipSize_E, List.reverse_reverse]
  · funext m
    show firstWord P t n c m = flipSize P (n + 1) (lastWord P t.reverse n c _)
    rw [firstWord, lastWord, map_mul _ (X P n ^ _), map_pow, flipSize_X (Nat.lt_succ_self n),
      show ((placesRev ht c m).1.1 : ℕ) = n - m.1.1 by simp [placesRev, Fin.val_rev],
      show n - (n - (m.1.1 : ℕ)) = m.1.1 by omega]
    simp [placesRev]

theorem reflect_addFirst (c : I) (r : SizeAlgebra P n) :
    reflect P (n + 1) (addFirst P n c r) = addFirst P n c (reflect P n r) := by
  induction r using SizeAlgebra.induction with
  | algebraMap a =>
    rw [reflect_algebraMap, Algebra.algebraMap_eq_smul_one]
    simp only [addFirst_apply, map_smul, map_one, addLast_apply, smul_mul_assoc, one_mul,
      flipSize_colour (Nat.lt_succ_self n), reflect_colour]
  | E l =>
    rw [reflect_E, addFirst_apply, addLast_apply, flipSize_E, addStrand_E]
    split_ifs <;> simp [Finset.sum_mul, E_mul_colour, flipSize_E, apply_ite]
  | X a ha => rw [reflect_X, addFirst_X c ha, reflect_mul, reflect_X, reflect_colour,
      (commute_X_colour (a + 1) 0 c).eq]
  | T a ha =>
    rw [reflect_T, addFirst_T c ha, reflect_mul, reflect_T, reflect_colour,
      (commute_T_colour (by omega) (by omega) c).eq]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  | mul a b ha hb => rw [map_mul, reflect_mul, reflect_mul, ha, hb, map_mul]

/-- The diagrams from sequences beginning with `c` to `t` are free on the right over those of one
strand less. -/
theorem isRightFree_addFirst (c : I) {t : List I} (ht : t.length = n + 1) :
    IsRightFree (addFirst P n c) (E P t) (fun m : Places t n c => E P (t.eraseIdx m.1.1))
      (reflect P (n + 1) ∘ firstWord P t n c) :=
  (isLeftFree_addFirst c ht).reflect (reflect P (n + 1)).toAddMonoidHom
    (reflect P n).toAddMonoidHom reflect_mul reflect_mul reflect_reflect reflect_reflect
    (reflect_addFirst c) (reflect_E _) (fun _ => reflect_E _) reflect_one

end FloerLinks.Webster

end
