/-
Adding a strand on the left of a diagram, and the relation with adding one on the right.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Corner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Flip

/-!
# A strand on the left

The flip of left and right turns `SizeAlgebra.addStrand` into `shift`, which adds a strand on the
left. For a cyclotomic polynomial `a` the element `loopHead`, the bottom polynomial times the word
that takes the first strand to the last position, intertwines the two maps modulo the left ideal
`loopAnnihilator` of the diagrams that vanish on induced modules of the cyclotomic quotient.

## Main statements

* `FloerLinks.Webster.QuiverHecke.exists_lastColour_basis`,
  `FloerLinks.Webster.QuiverHecke.exists_firstColour_basis`: free bases on the right.
* `FloerLinks.Webster.QuiverHecke.shift_mul_loopHead_sub_mem`: the intertwining.
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

universe u v

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {n : ℕ}

variable (P n) in
/-- The flip of left and right in every weight. -/
def flipAll : SizeAlgebra P n →ₐ[k] SizeAlgebra P n :=
  AlgHom.pi fun ν =>
    (KLR.flip P ν.1).comp (Pi.evalAlgHom k (fun ν : SizeWeight I n => KLRAlgebra P ν.1) ν)

omit [Fintype I] in
/-- The flip in one weight. -/
theorem flipAll_apply (r : SizeAlgebra P n) (ν : SizeWeight I n) :
    flipAll P n r ν = KLR.flip P ν.1 (r ν) := rfl

omit [Fintype I] in
/-- The flip is an involution. -/
theorem flipAll_flipAll (r : SizeAlgebra P n) : flipAll P n (flipAll P n r) = r :=
  funext fun ν => flip_flip P (r ν)

omit [Fintype I] in
/-- The flip moves a dot to the mirrored strand. -/
theorem flipAll_X {a : ℕ} (h : a < n) : flipAll P n (X P a) = X P (n - 1 - a) :=
  funext fun ν => by
    rw [flipAll_apply, X, flip_x P (ν.2.symm ▸ h), ν.2]
    rfl

omit [Fintype I] in
/-- The flip reverses a sequence. -/
theorem flipAll_E (l : List I) : flipAll P n (E P l) = E P l.reverse := funext fun ν => by
  rw [flipAll_apply]
  by_cases h : (l : Multiset I) = Finsupp.toMultiset ν.1
  · have h' : (l.reverse : Multiset I) = Finsupp.toMultiset ν.1 :=
      (Multiset.coe_reverse l).trans h
    rw [show E (n := n) P l ν = e P ⟨l, h⟩ from dif_pos h, flip_e,
      show E (n := n) P l.reverse ν = e P ⟨l.reverse, h'⟩ from dif_pos h']
    rfl
  · rw [E_apply_of_ne _ h, map_zero, E_apply_of_ne]
    rwa [Multiset.coe_reverse]

omit [Fintype I] in
/-- The flip moves a colour to the mirrored strand. -/
theorem flipAll_colour {a : ℕ} (h : a < n) (i : I) :
    flipAll P n (colour P a i) = colour P (n - 1 - a) i := ext_e fun ν s => by
  rw [flipAll_apply, show e P s = KLR.flip P ν.1 (e P s.rev) by rw [flip_e, Seq.rev_rev],
    ← map_mul, colour_mul_e, apply_ite (KLR.flip P ν.1), map_zero, flip_e, Seq.rev_rev,
    colour_mul_e]
  have hl : s.1.length = n := s.length_eq.trans ν.2
  simp [Seq.rev, hl, h,
    List.getElem?_eq_getElem (show n - 1 - a < s.1.length by omega)]

/-- The crossing with a sign on two strands of one colour. -/
def signedCrossing (P : KLRParameters D k) (n b : ℕ) : SizeAlgebra P n :=
  ∑ i, ∑ j, (if i = j then (-1 : k) else 1) • (T P b * (colour P b i * colour P (b + 1) j))

/-- The flip of a crossing is a crossing with a sign. -/
theorem flipAll_T {a : ℕ} (h : a + 1 < n) :
    flipAll P n (T P a) = signedCrossing P n (n - 2 - a) := ext_e fun ν s => by
  set b := n - 2 - a with hb
  have hl : s.1.length = n := s.length_eq.trans ν.2
  rw [flipAll_apply, T, flip_tau P (ν.2.symm ▸ h), ν.2, ← hb, flipTau_mul_e, signedCrossing]
  simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, Pi.mul_apply, smul_mul_assoc,
    mul_assoc, colour_mul_e, mul_ite, mul_zero]
  obtain ⟨p, hp⟩ : ∃ p, s.1[b]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨q, hq⟩ : ∃ q, s.1[b + 1]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp [hp, hq, crossingSign, T]
  · intro j _ hj; simp [hq, hj.symm]
  · simp
  · intro i _ hi; simp [hp, hi.symm]
  · simp

/-- Adding a strand on the right keeps a crossing with a sign. -/
theorem addStrand_signedCrossing {b : ℕ} (h : b + 1 < n) :
    addStrand P n (signedCrossing P n b) = signedCrossing P (n + 1) b := by
  simp only [signedCrossing, map_sum, map_smul, map_mul, addStrand_T h,
    addStrand_colour (show b < n by omega), addStrand_colour h]

variable (P n) in
/-- Adding a strand of any colour on the left. -/
def shift : SizeAlgebra P n →ₐ[k] SizeAlgebra P (n + 1) :=
  ((flipAll P (n + 1)).comp (addStrand P n)).comp (flipAll P n)

/-- The shift, unfolded. -/
theorem shift_apply (r : SizeAlgebra P n) :
    shift P n r = flipAll P (n + 1) (addStrand P n (flipAll P n r)) := rfl

/-- The shift moves a dot one strand to the right. -/
theorem shift_X {a : ℕ} (h : a < n) : shift P n (X P a) = X P (a + 1) := by
  rw [shift_apply, flipAll_X h, addStrand_X (by omega), flipAll_X (by omega)]
  congr 1
  omega

/-- The shift moves a crossing one strand to the right. -/
theorem shift_T {a : ℕ} (h : a + 1 < n) : shift P n (T P a) = T P (a + 1) := by
  rw [shift_apply, flipAll_T h, addStrand_signedCrossing (by omega),
    show n - 2 - a = n + 1 - 2 - (a + 1) by omega,
    ← flipAll_T (show a + 1 + 1 < n + 1 by omega), flipAll_flipAll]

/-- The shift puts any colour in front of a sequence. -/
theorem shift_E (l : List I) :
    shift P n (E P l) = if l.length = n then ∑ j, E (n := n + 1) P (j :: l) else 0 := by
  rw [shift_apply, flipAll_E, addStrand_E, List.length_reverse, apply_ite (flipAll P (n + 1)),
    map_zero, map_sum]
  simp only [flipAll_E, List.reverse_append, List.reverse_reverse, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append]

variable (P n) in
/-- A diagram with a strand of colour `i` added on the right. -/
def lastColour (i : I) : SizeAlgebra P n →ₙₐ[k] SizeAlgebra P (n + 1) where
  toFun r := addStrand P n r * colour P n i
  map_smul' c r := by simp only [map_smul, smul_mul_assoc, MonoidHom.id_apply]
  map_zero' := by rw [map_zero, zero_mul]
  map_add' r s := by rw [map_add, add_mul]
  map_mul' r s := by
    rw [map_mul, (commute_addStrand_colour s i).symm.mul_mul_mul_comm, colour_mul_self]

/-- The added strand, unfolded. -/
theorem lastColour_apply (i : I) (r : SizeAlgebra P n) :
    lastColour P n i r = addStrand P n r * colour P n i := rfl

/-- The unit goes to the colour idempotent. -/
theorem lastColour_one (i : I) : lastColour P n i 1 = colour P n i := by
  rw [lastColour_apply, map_one, one_mul]

variable (P n) in
/-- A diagram with a strand of colour `i` added on the left. -/
def firstColour (i : I) : SizeAlgebra P n →ₙₐ[k] SizeAlgebra P (n + 1) where
  toFun r := flipAll P (n + 1) (lastColour P n i (flipAll P n r))
  map_smul' c r := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_add' r s := by simp only [map_add]
  map_mul' r s := by simp only [map_mul]

/-- The added strand, unfolded. -/
theorem firstColour_apply (i : I) (r : SizeAlgebra P n) :
    firstColour P n i r = shift P n r * colour P 0 i := by
  show flipAll P (n + 1) (addStrand P n (flipAll P n r) * colour P n i) = _
  rw [map_mul, flipAll_colour (Nat.lt_succ_self n), shift_apply,
    show n + 1 - 1 - n = 0 by omega]

/-! ### Free bases on the right -/

variable (P n) in
/-- A basis vector of `R_{n+1}` times the last colour as a right module over `R_n`. -/
def lastWord (i : I) (q : Fin (n + 1) × ℕ) : SizeAlgebra P (n + 1) :=
  reflect P (n + 1) (cycle P n q.1) * X P n ^ q.2 * colour P n i

variable (P n) in
/-- The coordinates in the colour `i` for the reversed coset words. -/
def lastCoord (i : I) : SizeAlgebra P (n + 1) →ₗ[k] (Fin (n + 1) × ℕ) →₀ SizeAlgebra P n :=
  (∑ d : Fin (n + 1), (Polynomial.lsum fun p =>
      Finsupp.lsingle (d, p) ∘ₗ reflect P n) ∘ₗ coeffAt P n d i) ∘ₗ
    (cosetEquiv P n).symm.toLinearMap ∘ₗ reflect P (n + 1)

/-- The coordinates of a reversed coset word. -/
theorem lastCoord_word (i : I) (d : Fin (n + 1)) (l : I) (p : ℕ) (r : SizeAlgebra P n) :
    lastCoord P n i
        (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r) =
      if l = i then Finsupp.single (d, p) r else 0 := by
  have hy : reflect P (n + 1)
      (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r) =
        cosetMap P n (Pi.single d (Pi.single l (Polynomial.monomial p (reflect P n r)))) := by
    rw [cosetMap_single, topColour_single, topHom_monomial, reflect_mul, reflect_mul, reflect_mul,
      reflect_reflect, reflect_colour, reflect_pow, reflect_X, addStrand_reflect]
    simp only [mul_assoc]
  have hc : (cosetEquiv P n).symm
      (cosetMap P n (Pi.single d (Pi.single l (Polynomial.monomial p (reflect P n r))))) =
        Pi.single d (Pi.single l (Polynomial.monomial p (reflect P n r))) :=
    (cosetEquiv P n).symm_apply_apply _
  simp only [lastCoord, LinearMap.comp_apply, LinearEquiv.coe_coe, hy, hc, LinearMap.sum_apply,
    coeffAt, LinearMap.proj_apply]
  rw [Finset.sum_eq_single d]
  · rw [Pi.single_eq_same]
    rcases eq_or_ne l i with rfl | hl
    · rw [Pi.single_eq_same, if_pos rfl, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
      simp
    · rw [Pi.single_eq_of_ne hl.symm, if_neg hl, map_zero]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, Pi.zero_apply, map_zero]
  · simp

/-- A reversed coset word times the colour of the last strand. -/
theorem word_mul_lastColour (i : I) (d : Fin (n + 1)) (l : I) (p : ℕ) (r s : SizeAlgebra P n) :
    reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r *
        lastColour P n i s =
      if l = i then
        reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n (r * s)
      else 0 := by
  rw [lastColour_apply, ← mul_assoc, mul_assoc _ (addStrand P n r), ← map_mul,
    mul_assoc _ (addStrand P n (r * s)), (commute_addStrand_colour _ i).eq, ← mul_assoc,
    mul_assoc _ (X P n ^ p), ((commute_X_colour n n i).pow_left p).eq, ← mul_assoc,
    mul_assoc _ (colour P n l), colour_mul_colour]
  split_ifs <;> simp

/-- **The free basis for a strand on the right.** -/
theorem exists_lastColour_basis (i : I) :
    ∃ c : SizeAlgebra P (n + 1) →ₗ[k] (Fin (n + 1) × ℕ) →₀ SizeAlgebra P n,
      (∀ y a q, c (y * lastColour P n i a) q = c y q * a) ∧
      (∀ y, ((c y).sum fun q a => lastWord P n i q * lastColour P n i a) =
        y * lastColour P n i 1) ∧
      ∀ q a, c (lastWord P n i q * lastColour P n i a) = Finsupp.single q a := by
  have hword (q : Fin (n + 1) × ℕ) : lastWord P n i q =
      reflect P (n + 1) (cycle P n q.1) * colour P n i * X P n ^ q.2 * addStrand P n 1 := by
    rw [lastWord, map_one, mul_one, mul_assoc, ((commute_X_colour n n i).pow_left _).eq, mul_assoc]
  refine ⟨lastCoord P n i, fun y a q => ?_, fun y => ?_, fun q a => ?_⟩
  · induction y using reflect_coset_induction with
    | zero => simp
    | add u w hu hw => simp only [add_mul, map_add, Finsupp.add_apply, hu, hw]
    | word d l p r =>
      rw [word_mul_lastColour, lastCoord_word]
      split_ifs with hl
      · rw [lastCoord_word, if_pos hl, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> simp
      · simp
  · induction y using reflect_coset_induction with
    | zero => simp
    | add u w hu hw =>
      rw [map_add, Finsupp.sum_add_index' (by simp) (by simp [mul_add]), hu, hw, add_mul]
    | word d l p r =>
      rw [word_mul_lastColour, lastCoord_word, mul_one]
      split_ifs with hl
      · subst hl
        rw [Finsupp.sum_single_index (by simp), hword, word_mul_lastColour, if_pos rfl, one_mul]
      · simp
  · rw [hword, word_mul_lastColour, if_pos rfl, one_mul, lastCoord_word, if_pos rfl]

variable (P n) in
/-- A basis vector of `R_{n+1}` times the first colour as a right module over `R_n`. -/
def firstWord (i : I) (q : Fin (n + 1) × ℕ) : SizeAlgebra P (n + 1) :=
  flipAll P (n + 1) (lastWord P n i q)

/-- **The free basis for a strand on the left.** -/
theorem exists_firstColour_basis (i : I) :
    ∃ c : SizeAlgebra P (n + 1) →ₗ[k] (Fin (n + 1) × ℕ) →₀ SizeAlgebra P n,
      (∀ y a q, c (y * firstColour P n i a) q = c y q * a) ∧
      (∀ y, ((c y).sum fun q a => firstWord P n i q * firstColour P n i a) =
        y * firstColour P n i 1) ∧
      ∀ q a, c (firstWord P n i q * firstColour P n i a) = Finsupp.single q a := by
  obtain ⟨c, hc, hu, hb⟩ := exists_lastColour_basis (P := P) (n := n) i
  have hflip : ∀ r, flipAll P (n + 1) (firstColour P n i r) =
      lastColour P n i (flipAll P n r) := fun r => flipAll_flipAll _
  refine ⟨Finsupp.mapRange.linearMap (flipAll P n).toLinearMap ∘ₗ c ∘ₗ
    (flipAll P (n + 1)).toLinearMap, fun y a q => ?_, fun y => ?_, fun q a => ?_⟩
  · show flipAll P n (c (flipAll P (n + 1) (y * firstColour P n i a)) q) =
      flipAll P n (c (flipAll P (n + 1) y) q) * a
    rw [map_mul, hflip, hc, map_mul, flipAll_flipAll]
  · show ((c (flipAll P (n + 1) y)).mapRange (flipAll P n) (map_zero _)).sum _ = _
    rw [Finsupp.sum_mapRange_index (by simp)]
    have h := congrArg (flipAll P (n + 1)) (hu (flipAll P (n + 1) y))
    rw [Finsupp.sum, map_sum, map_mul, flipAll_flipAll] at h
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (h.trans ?_)
    · show flipAll P (n + 1) _ * flipAll P (n + 1) (lastColour P n i _) = _
      rw [flipAll_flipAll, map_mul]
    · show _ = y * flipAll P (n + 1) (lastColour P n i (flipAll P n 1))
      rw [map_one (flipAll P n)]
  · show (c (flipAll P (n + 1) (firstWord P n i q * firstColour P n i a))).mapRange
      (flipAll P n) (map_zero _) = _
    rw [map_mul, hflip, firstWord, flipAll_flipAll, hb, Finsupp.mapRange_single, flipAll_flipAll]

/-! ### The intertwiner -/

variable {a : I → Polynomial k}

variable (P n a) in
/-- The left ideal of the diagrams of the cyclotomic ideal of `n` strands with one more strand. -/
def loopAnnihilator : Ideal (SizeAlgebra P (n + 1)) :=
  Ideal.span (addStrand P n '' cyclotomicIdeal P n a)

/-- The left ideal is a subspace. -/
theorem smul_mem_loopAnnihilator (t : k) {z : SizeAlgebra P (n + 1)}
    (hz : z ∈ loopAnnihilator P n a) : t • z ∈ loopAnnihilator P n a := by
  rw [← one_mul z, ← smul_mul_assoc]
  exact Ideal.mul_mem_left _ _ hz

/-- An old diagram of the ideal, times anything on the left. -/
theorem mul_addStrand_mem (y : SizeAlgebra P (n + 1)) {r : SizeAlgebra P n}
    (hr : r ∈ cyclotomicIdeal P n a) : y * addStrand P n r ∈ loopAnnihilator P n a :=
  Ideal.mul_mem_left _ y (Ideal.subset_span ⟨r, hr, rfl⟩)

/-- The left ideal is stable under old diagrams and the last colour on the right. -/
theorem mul_lastColour_mem {z : SizeAlgebra P (n + 1)} (hz : z ∈ loopAnnihilator P n a)
    (s : SizeAlgebra P n) :
    z * addStrand P n s ∈ loopAnnihilator P n a ∧
      ∀ i, z * colour P n i ∈ loopAnnihilator P n a := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    refine ⟨?_, fun i => ?_⟩
    · rw [← map_mul, ← one_mul (addStrand P n (r * s))]
      exact mul_addStrand_mem 1 (Ideal.mul_mem_right _ _ hr)
    · rw [(commute_addStrand_colour r i).eq]
      exact mul_addStrand_mem _ hr
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [add_mul]
    exact ⟨add_mem hy.1 hz.1, fun i => add_mem (hy.2 i) (hz.2 i)⟩
  | smul c z _ hz =>
    simp only [smul_eq_mul, mul_assoc]
    exact ⟨Ideal.mul_mem_left _ c hz.1, fun i => Ideal.mul_mem_left _ c (hz.2 i)⟩

omit [Fintype I] in
/-- The reflection keeps commutation. -/
theorem commute_reflect {m : ℕ} {r s : SizeAlgebra P m} (h : Commute r s) :
    Commute (reflect P m r) (reflect P m s) := by
  show _ * _ = _ * _
  rw [← reflect_mul, ← h.eq, reflect_mul]

/-- An old diagram between two parts of a loop lands in the annihilator. -/
theorem reflect_cycle_mul_lowerLoop_mem {b d : ℕ} (h : b + d < n) {q : SizeAlgebra P n}
    {H : SizeAlgebra P (n + 1)} (hq : Commute (addStrand P n q) (cycle P n d))
    (hH : Commute H (lowerLoop P n a 1 b)) :
    reflect P (n + 1) (cycle P n d * (addStrand P n q * H) * lowerLoop P n a 1 b) ∈
      loopAnnihilator P n a := by
  have key : cycle P n d * (addStrand P n q * H) * lowerLoop P n a 1 b =
      addStrand P n (q * (cycle P b b * bottom P (a * 1))) * (cycle P n d * H) := by
    rw [mul_assoc, mul_assoc (addStrand P n q), hH.eq, ← mul_assoc, ← mul_assoc, ← hq.eq,
      mul_assoc (addStrand P n q) (cycle P n d), (commute_cycle_lowerLoop h 1).eq,
      lowerLoop_eq_addStrand (show b < n by omega), ← mul_assoc, ← map_mul, mul_assoc]
  rw [key, reflect_mul, ← addStrand_reflect]
  exact mul_addStrand_mem _ (reflect_mem_cyclotomicIdeal
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (bottom_mul_mem_cyclotomicIdeal 1))))

/-- An error of a dot in a loop lands in the annihilator. -/
theorem reflect_cycle_sameColour_mem {b d : ℕ} (h : b + d + 1 = n) :
    reflect P (n + 1) (cycle P n d * sameColour P b * lowerLoop P n a 1 b) ∈
      loopAnnihilator P n a := by
  simp only [sameColour, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine sum_mem fun i _ => ?_
  rw [show colour (n := n + 1) P b i = addStrand P n (colour P b i) from
    (addStrand_colour (by omega) i).symm]
  refine reflect_cycle_mul_lowerLoop_mem (by omega) ?_ (commute_colour_lowerLoop (by omega) i 1)
  rw [addStrand_colour (show b < n by omega)]
  exact commute_cycle (by omega) fun _ _ _ => (commute_T_colour (by omega) (by omega) i).symm

variable (P n a) in
/-- The bottom polynomial after the word that takes the first strand to the end. -/
def loopHead (i : I) : SizeAlgebra P (n + 1) :=
  bottom P a * reflect P (n + 1) (fullCycle P n) * colour P n i

/-- A relation that passes the word gives an intertwining. -/
theorem mul_loopHead_sub_mem (i : I) {z z' : SizeAlgebra P (n + 1)}
    (h : reflect P (n + 1) ((z * fullCycle P n - fullCycle P n * z') * bottom P a) ∈
      loopAnnihilator P n a)
    (hz' : Commute z' (bottom P a)) (hc : Commute z (colour P n i))
    (hr : reflect P (n + 1) z = z) (hr' : reflect P (n + 1) z' = z') :
    z' * loopHead P n a i - loopHead P n a i * z ∈ loopAnnihilator P n a := by
  have h2 := (mul_lastColour_mem (neg_mem h) 1).2 i
  rw [sub_mul, map_sub, reflect_mul, reflect_mul, reflect_mul, reflect_mul, reflect_bottom, hr,
    hr'] at h2
  convert h2 using 1
  rw [loopHead, neg_sub, sub_mul]
  simp only [← mul_assoc, hz'.eq]
  simp only [mul_assoc, hc.eq]

/-- A dot passes the word from the end to the start. -/
theorem reflect_X_mul_fullCycle_mem {d : ℕ} (hd : d ≤ n) :
    reflect P (n + 1)
      ((X P n * cycle P n d - cycle P n d * X P (n - d)) * lowerLoop P n a 1 (n - d)) ∈
      loopAnnihilator P n a := by
  induction d with
  | zero => simp [cycle]
  | succ d ih =>
    have hX := X_succ_mul_T (P := P) (n := n + 1) (a := n - 1 - d) (by omega)
    rw [show n - 1 - d + 1 = n - d by omega] at hX
    have hlow : T P (n - 1 - d) * lowerLoop P n a 1 (n - 1 - d) = lowerLoop P n a 1 (n - d) := by
      rw [lowerLoop, lowerLoop, ← mul_assoc, ← cycle_succ, show n - 1 - d + 1 = n - d by omega]
    have hstep : (X (n := n + 1) P n * cycle P n (d + 1) -
        cycle P n (d + 1) * X P (n - (d + 1))) * lowerLoop P n a 1 (n - (d + 1)) =
        (X P n * cycle P n d - cycle P n d * X P (n - d)) * lowerLoop P n a 1 (n - d) -
          cycle P n d * sameColour P (n - 1 - d) * lowerLoop P n a 1 (n - 1 - d) := by
      rw [show n - (d + 1) = n - 1 - d by omega, cycle, ← hlow,
        ← mul_assoc (X P n * cycle P n d - _), sub_mul (X P n * cycle P n d),
        mul_assoc (cycle P n d) (X P (n - d)), hX]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [hstep, map_sub]
    exact sub_mem (ih (by omega)) (reflect_cycle_sameColour_mem (by omega))

/-- The first dot is the last dot modulo the annihilator. -/
theorem X_zero_mul_loopHead_sub_mem (i : I) :
    X P 0 * loopHead P n a i - loopHead P n a i * X P n ∈ loopAnnihilator P n a := by
  refine mul_loopHead_sub_mem i ?_ (commute_X_bottom 0 a) (commute_X_colour n n i) (reflect_X _)
    (reflect_X _)
  have h := reflect_X_mul_fullCycle_mem (P := P) (a := a) (le_refl n)
  rwa [Nat.sub_self, lowerLoop_zero, mul_one] at h

/-- An old dot passes the word. -/
theorem X_succ_mul_loopHead_sub_mem (i : I) {c : ℕ} (hc : c < n) :
    X P (c + 1) * loopHead P n a i - loopHead P n a i * X P c ∈ loopAnnihilator P n a := by
  refine mul_loopHead_sub_mem i ?_ (commute_X_bottom _ a) (commute_X_colour c n i) (reflect_X _)
    (reflect_X _)
  have hV : fullCycle P n = cycle P n (n - 1 - c) * T P c * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 1 - c) (c + 1)
    rw [show n - 1 - c + (c + 1) = n by omega, show n - (n - 1 - c) = c + 1 by omega,
      cycle_succ, ← mul_assoc] at h
    exact h
  have h1 : Commute (X (n := n + 1) P c) (cycle P n (n - 1 - c)) :=
    commute_cycle (by omega) fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have h2 : Commute (X (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have hstep : X P c * fullCycle P n - fullCycle P n * X P (c + 1) =
      cycle P n (n - 1 - c) * sameColour P c * cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (X P c) (T P c),
      X_mul_T (by omega), mul_add, add_mul, mul_assoc _ (cycle P c c) (X P (c + 1)), ← h2.eq]
    simp only [mul_assoc]
    abel
  rw [hstep, mul_assoc _ (cycle P c c)]
  have := reflect_cycle_sameColour_mem (P := P) (a := a) (b := c) (d := n - 1 - c) (n := n)
    (by omega)
  rwa [lowerLoop, mul_one] at this

/-- An error term of a crossing in a loop lands in the annihilator. -/
theorem reflect_cycle_powers_mem {c : ℕ} (hc : c + 1 < n) (u v w : ℕ) (i j l : I) :
    reflect P (n + 1) (cycle P n (n - 2 - c) * (X P c ^ u * X P (c + 1) ^ v * X P (c + 2) ^ w *
        (colour P c i * colour P (c + 1) j * colour P (c + 2) l)) * lowerLoop P n a 1 c) ∈
      loopAnnihilator P n a := by
  let Z : SizeAlgebra P n := X P c ^ u * X P (c + 1) ^ v * (colour P c i * colour P (c + 1) j)
  have hZ : addStrand P n Z = X P c ^ u * X P (c + 1) ^ v *
      (colour P c i * colour P (c + 1) j) := by
    simp only [Z, map_mul, map_pow, addStrand_X (show c < n by omega), addStrand_X hc,
      addStrand_colour (show c < n by omega), addStrand_colour hc]
  have hw : X (n := n + 1) P c ^ u * X P (c + 1) ^ v * X P (c + 2) ^ w *
      (colour P c i * colour P (c + 1) j * colour P (c + 2) l) =
      addStrand P n Z * (X P (c + 2) ^ w * colour P (c + 2) l) := by
    have h : Commute (X (n := n + 1) P (c + 2) ^ w) (colour P c i * colour P (c + 1) j) :=
      ((commute_X_colour _ _ i).mul_right (commute_X_colour _ _ j)).pow_left w
    rw [hZ, h.mul_mul_mul_comm]
  rw [hw]
  refine reflect_cycle_mul_lowerLoop_mem (by omega) ?_
    (((commute_X_lowerLoop (by omega) 1).pow_left w).mul_left
      (commute_colour_lowerLoop (by omega) l 1))
  refine commute_cycle (by omega) fun t _ _ => ?_
  rw [hZ]
  exact (((commute_T_X (by omega) (by omega)).symm.pow_left u).mul_left
    ((commute_T_X (by omega) (by omega)).symm.pow_left v)).mul_left
    ((commute_T_colour (by omega) (by omega) i).symm.mul_left
      (commute_T_colour (by omega) (by omega) j).symm)

/-- An old crossing passes the word. -/
theorem T_succ_mul_loopHead_sub_mem (i : I) {c : ℕ} (hc : c + 1 < n) :
    T P (c + 1) * loopHead P n a i - loopHead P n a i * T P c ∈ loopAnnihilator P n a := by
  refine mul_loopHead_sub_mem i ?_ (commute_T_bottom c.succ_pos a)
    (commute_T_colour (by omega) (by omega) i) (reflect_T _) (reflect_T _)
  have hV : fullCycle P n = cycle P n (n - 2 - c) * (T P (c + 1) * T P c) * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 2 - c) (c + 1 + 1)
    rw [show n - 2 - c + (c + 1 + 1) = n by omega, show n - (n - 2 - c) = c + 1 + 1 by omega,
      cycle_succ, cycle_succ, ← mul_assoc (T P (c + 1)), ← mul_assoc] at h
    exact h
  have h1 : Commute (T (n := n + 1) P c) (cycle P n (n - 2 - c)) :=
    commute_cycle (by omega) fun _ _ _ => commute_T (by omega)
  have h2 : Commute (T (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T (by omega)).symm
  have hone : T (n := n + 1) P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1) =
      ∑ i, ∑ j, ∑ l, if i = l then dividedDiff (P.Q i j) (X P c) (X P (c + 1)) (X P (c + 2)) *
        (colour P c i * colour P (c + 1) j * colour P (c + 2) l) else 0 := by
    conv_lhs => rw [← mul_one (T P c * T P (c + 1) * T P c - _),
      show (1 : SizeAlgebra P (n + 1)) = (∑ i, colour P c i) * (∑ j, colour P (c + 1) j) *
          ∑ l, colour P (c + 2) l by
        rw [sum_colour (show c < n + 1 by omega), sum_colour (show c + 1 < n + 1 by omega),
          sum_colour (show c + 2 < n + 1 by omega), one_mul, one_mul]]
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, braid (show c + 2 < n + 1 by omega)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hstep : T P c * fullCycle P n - fullCycle P n * T P (c + 1) =
      cycle P n (n - 2 - c) * (T P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1)) *
        cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (cycle P c c) (T P (c + 1)), ← h2.eq]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [hstep, mul_assoc _ (cycle P c c), hone,
    show cycle P c c * bottom P a = lowerLoop P n a 1 c by rw [lowerLoop, mul_one]]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => sum_mem fun l _ => ?_
  split_ifs
  · rw [dividedDiff]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
    refine sum_mem fun m _ => smul_mem_loopAnnihilator _ (sum_mem fun u _ => ?_)
    rw [((commute_X (n := n + 1) (P := P) (c + 2) (c + 1)).pow_pow _ _).right_comm]
    exact reflect_cycle_powers_mem hc u _ _ i j l
  · simp

/-- The first colour is fixed by the intertwiner. -/
theorem colour_zero_mul_loopHead (i : I) :
    colour P 0 i * loopHead P n a i = loopHead P n a i := by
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
  have h := congrArg (reflect P (n + 1)) (key n le_rfl)
  rw [reflect_mul, reflect_mul, reflect_colour, reflect_colour, Nat.sub_self] at h
  rw [loopHead, ← mul_assoc, ← mul_assoc, (commute_colour_bottom 0 i a).eq,
    mul_assoc (bottom P a), fullCycle, ← h, mul_assoc (bottom P a), mul_assoc _ (colour P n i),
    colour_mul_self, mul_assoc]

/-- **The intertwining**: a diagram shifted to the right passes `loopHead`. -/
theorem shift_mul_loopHead_sub_mem (i : I) (r : SizeAlgebra P n) :
    shift P n r * loopHead P n a i - loopHead P n a i * addStrand P n r ∈
      loopAnnihilator P n a := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes, sub_self]; exact zero_mem _
  | E l =>
    rw [shift_E, addStrand_E]
    split_ifs with hl
    · refine mul_loopHead_sub_mem i ?_ (Commute.sum_left _ _ _ fun j _ => commute_bottom ?_ ?_ _)
        ?_ (by simp) (by simp)
      · simp only [Finset.sum_mul, Finset.mul_sum, E_mul_fullCycle l _ hl, sub_self, zero_mul,
          map_zero, zero_mem]
      · exact funext fun ν => by
          show E (n := n + 1) P _ ν * x P ν.1 0 = x P ν.1 0 * E (n := n + 1) P _ ν
          rw [E]
          split_ifs <;> simp [x_mul_e]
      · exact fun m => funext fun ν => by
          show E (n := n + 1) P _ ν * colour (n := n + 1) P 0 m ν =
            colour (n := n + 1) P 0 m ν * E (n := n + 1) P _ ν
          rw [E]
          split_ifs
          · rw [colour_mul_e, e_mul_colour]
          · simp
      · have := commute_addStrand_colour (P := P) (E (n := n) P l) i
        rwa [addStrand_E, if_pos hl] at this
    · simp
  | X c hc => rw [shift_X hc, addStrand_X hc]; exact X_succ_mul_loopHead_sub_mem i hc
  | T c hc => rw [shift_T hc, addStrand_T hc]; exact T_succ_mul_loopHead_sub_mem i hc
  | add r s hr hs =>
    rw [map_add, map_add, add_mul, mul_add, add_sub_add_comm]
    exact add_mem hr hs
  | mul r s hr hs =>
    convert add_mem (Ideal.mul_mem_left _ (shift P n r) hs) (mul_lastColour_mem hr s).1 using 1
    rw [map_mul, map_mul]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- The bottom polynomial below a shorter word is in the annihilator. -/
theorem bottom_mul_word_mem {d : ℕ} (hd : d < n) :
    bottom P a * reflect P (n + 1) (cycle P n d) ∈ loopAnnihilator P n a := by
  have hb : Commute (bottom P a) (cycle (N := n + 1) P n d) :=
    commute_cycle hd.le fun l _ _ => (commute_T_bottom (by omega) a).symm
  have h := commute_reflect hb
  rw [reflect_bottom] at h
  rw [h.eq, ← addStrand_bottom (by omega : 0 < n)]
  exact mul_addStrand_mem _ bottom_mem_cyclotomicIdeal

end FloerLinks.Webster.QuiverHecke

end
