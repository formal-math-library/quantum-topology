/-
The action of the braid groups on free products of groups of order two.
-/
import Canon.Lemmas.Braid.ArtinFaithful
import Canon.Lemmas.Braid.InvolutionProduct
import Mathlib.Tactic.Group

/-!
# The braid groups acting on free products of groups of order two

Artin's action descends from the free group to the free product of groups of order two, the
generator `σ i` acting by `x_i ↦ x_i x_{i+1} x_i`, `x_{i+1} ↦ x_i`.  The descended action is
still faithful, and a braid that acts by a conjugation is a power of the full twist.

## Main definitions

* `InvolutionProduct.fold`: the projection from the free group.
* `Braid.BraidGroup.involutionAction`: the descended action.

## Main results

* `Braid.BraidGroup.eq_one_of_involutionAction_fixed`: faithfulness.
* `Braid.BraidGroup.turn_spec`: the `n`-th power of `σ 0 ⋯ σ (n-2)` is conjugation by
  `x_0 ⋯ x_{n-1}`, and its powers are all the braids that act by a conjugation.
-/

namespace InvolutionProduct

variable {α : Type*}

/-- The projection of the free group onto the free product of groups of order two. -/
def fold : FreeGroup α →* InvolutionProduct α := PresentedGroup.mk _

/-- The projection on a generator. -/
@[simp]
theorem fold_of (a : α) : fold (FreeGroup.of a) = gen a := rfl

/-- The projection is onto. -/
theorem fold_surjective : Function.Surjective (fold : FreeGroup α → InvolutionProduct α) :=
  PresentedGroup.mk_surjective _

variable [DecidableEq α]

/-- The Artin substitution descends to the substitution of the free product. -/
theorem fold_artinHom {a b : α} (h : a ≠ b) (g : FreeGroup α) :
    fold (FreeGroup.artinHom a b g) = twist a b (fold g) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom (fold.comp (FreeGroup.artinHom a b))
    ((twist a b).comp fold) fun c => ?_) g
  by_cases hca : c = a
  · subst hca
    simp
  · by_cases hcb : c = b
    · subst hcb
      simp [twist_right h, FreeGroup.artinHom_of_right h]
    · simp [twist_of_ne hca hcb, FreeGroup.artinHom_of_ne hca hcb]

/-- The inverse Artin substitution descends to the substitution of the reversed pair. -/
theorem fold_artinInvHom {a b : α} (h : a ≠ b) (g : FreeGroup α) :
    fold (FreeGroup.artinInvHom a b g) = twist b a (fold g) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom (fold.comp (FreeGroup.artinInvHom a b))
    ((twist b a).comp fold) fun c => ?_) g
  by_cases hca : c = a
  · subst hca
    simp [twist_right h.symm]
  · by_cases hcb : c = b
    · subst hcb
      simp [FreeGroup.artinInvHom_of_right h]
    · simp [twist_of_ne hcb hca, FreeGroup.artinInvHom_of_ne hca hcb]

/-- The substitution as an automorphism. -/
def twistEquiv (a b : α) (h : a ≠ b) : MulAut (InvolutionProduct α) :=
  MonoidHom.toMulEquiv (twist a b) (twist b a) (MonoidHom.ext (twist_twist h))
    (MonoidHom.ext (twist_twist h.symm))

/-- The value of the automorphism. -/
@[simp]
theorem twistEquiv_apply {a b : α} (h : a ≠ b) (g : InvolutionProduct α) :
    twistEquiv a b h g = twist a b g := rfl

/-- The product of the first `k` generators. -/
def firstProd (k : ℕ) : InvolutionProduct ℕ := ((List.range k).map gen).prod

/-- The empty product. -/
@[simp]
theorem firstProd_zero : firstProd 0 = 1 := rfl

/-- One more factor. -/
theorem firstProd_succ (k : ℕ) : firstProd (k + 1) = firstProd k * gen k := by
  simp [firstProd, List.range_succ]

/-- The composite of the substitutions of the pairs `(0, 1), …, (m - 1, m)`. -/
def chainTwist : ℕ → InvolutionProduct ℕ →* InvolutionProduct ℕ
  | 0 => MonoidHom.id _
  | m + 1 => (chainTwist m).comp (twist m (m + 1))

/-- The values of the composite on the generators. -/
theorem chainTwist_gen (m j : ℕ) :
    chainTwist m (gen j) =
      if j < m then gen 0 * gen (j + 1) * gen 0 else if j = m then gen 0 else gen j := by
  induction m generalizing j with
  | zero => by_cases h : j = 0 <;> simp [chainTwist, h]
  | succ m ih =>
    rw [chainTwist, MonoidHom.comp_apply]
    by_cases hm : j = m
    · subst hm
      simp [ih]
    by_cases hm' : j = m + 1
    · subst hm'
      simp [twist_right m.succ_ne_self.symm, ih]
    rw [twist_of_ne hm hm', ih]
    by_cases hlt : j < m
    · simp [hlt, show j < m + 1 by omega]
    · simp [hlt, hm, hm', show ¬ j < m + 1 by omega]

end InvolutionProduct

namespace Braid

open InvolutionProduct

namespace BraidGroup

variable {n : ℕ}

/-- The descended automorphism of a generator agrees with the Artin automorphism. -/
theorem twistEquiv_fold (i : ℕ) (g : FreeGroup ℕ) :
    twistEquiv i (i + 1) i.succ_ne_self.symm (fold g) = fold (artinAut i g) :=
  (fold_artinHom i.succ_ne_self.symm g).symm

/-- The action of the braid group on `n` strands on the free product of groups of order two, in
which `σ i` maps `x_i` to `x_i x_{i+1} x_i` and `x_{i+1}` to `x_i`. -/
def involutionAction (n : ℕ) : BraidGroup n →* MulAut (InvolutionProduct ℕ) :=
  lift (fun i => twistEquiv i.val (i.val + 1) i.val.succ_ne_self.symm)
    (fun i j h => MulEquiv.ext fun g => by
      obtain ⟨g, rfl⟩ := fold_surjective g
      simp only [MulAut.mul_apply, twistEquiv_fold]
      exact congrArg fold (DFunLike.congr_fun (artinAut_comm h) g))
    (fun i j h => MulEquiv.ext fun g => by
      obtain ⟨g, rfl⟩ := fold_surjective g
      simp only [MulAut.mul_apply, ← h, twistEquiv_fold]
      exact congrArg fold (DFunLike.congr_fun (artinAut_braid i.val) g))

/-- The action of a generator. -/
theorem involutionAction_σ (i : Fin (n - 1)) (g : InvolutionProduct ℕ) :
    involutionAction n (σ i) g = twist i.val (i.val + 1) g := by
  simp [involutionAction]

/-- The descended action is the projection of Artin's action. -/
theorem involutionAction_fold (β : BraidGroup n) (g : FreeGroup ℕ) :
    involutionAction n β (fold g) = fold (artinAction n β g) := by
  obtain ⟨w, rfl⟩ := mk_surjective n β
  induction w using FreeGroup.induction_on generalizing g with
  | C1 => simp
  | of i =>
    rw [mk_of, involutionAction_σ, artinAction_σ]
    exact twistEquiv_fold i.val g
  | inv_of i ih =>
    rw [map_inv, map_inv, map_inv, MulAut.inv_def, MulAut.inv_def, MulEquiv.symm_apply_eq, ih]
    simp
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- The letters of index larger than `i` keep a last letter `x_i`, and the positive letter of
index `i` makes it a last letter of a longer word. -/
private theorem fold_prod_artinLetter {i : ℕ} {w : List (ℕ × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    (word (fold ((w.map artinLetter).prod (FreeGroup.of i)))).getLast? = some i ∧
      fold ((w.map artinLetter).prod (FreeGroup.of i)) ≠ gen i := by
  induction w with
  | nil => simp at hpos
  | cons l w ih =>
    have hge' : ∀ l' ∈ w, i ≤ l'.1 := fun l' hl' => hge l' (List.mem_cons_of_mem _ hl')
    have hneg' : (i, false) ∉ w := fun h => hneg (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply]
    obtain ⟨j, e⟩ := l
    rcases Nat.eq_or_lt_of_le (hge (j, e) List.mem_cons_self) with hj | hj
    · obtain rfl : i = j := hj
      cases e
      · exact absurd List.mem_cons_self hneg
      have key : ∀ h : FreeGroup ℕ, (word (fold h)).getLast? = some i →
          (word (fold (artinLetter (i, true) h))).getLast? = some i ∧
            fold (artinLetter (i, true) h) ≠ gen i := fun h hh => by
        have h1 : fold (artinLetter (i, true) h) = twist i (i + 1) (fold h) :=
          fold_artinHom i.succ_ne_self.symm h
        obtain ⟨h2, h3⟩ := getLast?_word_twist i.succ_ne_self.symm hh
        refine ⟨h1 ▸ h2, fun he => ?_⟩
        rw [← h1, he, word_gen] at h3
        simp at h3
      by_cases hw : (i, true) ∈ w
      · exact key _ (ih hge' hw hneg').1
      · refine key _ ?_
        rw [prod_artinLetter_apply_of fun l' hl' => ?_]
        · simp
        obtain ⟨k, e'⟩ := l'
        refine (hge' _ hl').lt_of_ne ?_
        rintro (rfl : i = k)
        cases e'
        exacts [hneg' hl', hw hl']
    · have hw : (i, true) ∈ w := by
        rcases List.mem_cons.1 hpos with h | h
        · simp only [Prod.mk.injEq] at h
          omega
        · exact h
      obtain ⟨h1, h2⟩ := ih hge' hw hneg'
      have h3 : i ≠ j ∧ i ≠ j + 1 := ⟨by simp at hj; omega, by simp at hj; omega⟩
      cases e
      · rw [show artinLetter (j, false) = (artinAut j)⁻¹ from rfl]
        simp only [MulAut.inv_def, artinAut, FreeGroup.artinEquiv_symm_apply]
        rw [fold_artinInvHom j.succ_ne_self.symm]
        exact ⟨getLast?_word_twist_of_ne j.succ_ne_self h3.2 h3.1 h1, fun h => h2
          (twist_injective j.succ_ne_self (h.trans (twist_of_ne h3.2 h3.1).symm))⟩
      · rw [show artinLetter (j, true) = artinAut j from rfl, artinAut_apply,
          fold_artinHom j.succ_ne_self.symm]
        exact ⟨getLast?_word_twist_of_ne j.succ_ne_self.symm h3.1 h3.2 h1, fun h => h2
          (twist_injective j.succ_ne_self.symm (h.trans (twist_of_ne h3.1 h3.2).symm))⟩

/-- The braid of a `σ_i`-positive word moves `x_i` in the free product as well. -/
theorem involutionAction_mk_ne_of_pos {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    involutionAction n (mk n (FreeGroup.mk w)) (gen i.val) ≠ gen i.val := by
  rw [← fold_of, involutionAction_fold, artinAction_mk_mk]
  refine (fold_prod_artinLetter (i := i.val) ?_ ?_ ?_).2
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hge l' hl'
  · exact List.mem_map.2 ⟨(i, true), hpos, rfl⟩
  · intro hl
    obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    obtain rfl : j = i := Fin.ext h3
    exact hneg hl'

/-- **The action on the free product of groups of order two is faithful.** A braid that fixes
the first `n` generators is trivial. -/
theorem eq_one_of_involutionAction_fixed (β : BraidGroup n)
    (h : ∀ i < n, involutionAction n β (gen i) = gen i) : β = 1 := by
  rcases eq_one_or_exists_pos β with h1 | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact h1
  · exact absurd (h i.val (by omega)) (involutionAction_mk_ne_of_pos h3 h1 h2)
  · refine absurd ?_ (involutionAction_mk_ne_of_pos h3 h1 h2)
    rw [h4, map_inv, MulAut.inv_def, MulEquiv.symm_apply_eq, h i.val (by omega)]

/-- The product of all `n` generators is fixed. -/
theorem involutionAction_firstProd (β : BraidGroup n) :
    involutionAction n β (firstProd n) = firstProd n := by
  obtain ⟨w, rfl⟩ := mk_surjective n β
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [mk_of, involutionAction_σ]
    suffices key : ∀ k, (k ≤ i.val → twist i.val (i.val + 1) (firstProd k) = firstProd k) ∧
        (i.val + 2 ≤ k → twist i.val (i.val + 1) (firstProd k) = firstProd k) from
      (key n).2 (by omega)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [firstProd_succ, map_mul, ih.1 (by omega), twist_of_ne (by omega) (by omega)]
      rcases eq_or_lt_of_le (show i.val + 1 ≤ k by omega) with rfl | hk'
      · have h0 : twist i.val (i.val + 1) (firstProd i.val) = firstProd i.val := by
          clear ih hk
          generalize hm : i.val = m
          have : ∀ k ≤ m, twist m (m + 1) (firstProd k) = firstProd k := fun k hk => by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [firstProd_succ, map_mul, ih (by omega), twist_of_ne (by omega) (by omega)]
          exact this m le_rfl
        rw [firstProd_succ, firstProd_succ, map_mul, map_mul, h0, twist_left,
          twist_right i.val.succ_ne_self.symm]
        simp [mul_assoc]
      · rw [firstProd_succ, map_mul, ih.2 (by omega), twist_of_ne (by omega) (by omega)]
  | inv_of i ih => rw [map_inv, map_inv, MulAut.inv_def, MulEquiv.symm_apply_eq, ih]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- The product of the generators in their order acts as the composite of all the substitutions
of neighbouring pairs. -/
theorem involutionAction_prod_σ (g : InvolutionProduct ℕ) :
    involutionAction n ((List.finRange (n - 1)).map σ).prod g = chainTwist (n - 1) g := by
  suffices ∀ m (hm : m ≤ n - 1) (g : InvolutionProduct ℕ),
      involutionAction n (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : BraidGroup n)).prod g =
        chainTwist m g by
    simpa [List.ofFn_eq_map] using this _ le_rfl g
  intro m hm
  induction m with
  | zero => simp [chainTwist]
  | succ m ih =>
    intro g
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, map_mul,
      MulAut.mul_apply, involutionAction_σ]
    exact (ih (by omega) _)

/-- **The full twist.** The `n`-th power of the product of the generators in their order is
conjugation by the product of `x_0, …, x_{n-1}`, and its powers are all the braids that act on
these by one conjugation. -/
theorem turn_spec (hn : 2 ≤ n) :
    (∀ j < n, involutionAction n (((List.finRange (n - 1)).map σ).prod ^ n) (gen j) =
      firstProd n * gen j * (firstProd n)⁻¹) ∧
    ∀ (β : BraidGroup n) (u : InvolutionProduct ℕ),
      (∀ j < n, involutionAction n β (gen j) = u * gen j * u⁻¹) →
        β ∈ Subgroup.zpowers (((List.finRange (n - 1)).map σ).prod ^ n) := by
  set δ : BraidGroup n := ((List.finRange (n - 1)).map σ).prod with hδdef
  have hδ : ∀ g, involutionAction n δ g = chainTwist (n - 1) g := involutionAction_prod_σ
  set T := involutionAction n δ with hT
  have hlt : ∀ j, j + 1 < n → T (gen j) = gen 0 * gen (j + 1) * gen 0 := fun j hj => by
    rw [hδ, chainTwist_gen, if_pos (by omega)]
  have hlast : T (gen (n - 1)) = gen 0 := by
    rw [hδ, chainTwist_gen, if_neg (by omega), if_pos rfl]
  -- the turn shifts the partial products
  have hprod : ∀ k, k < n → T (firstProd k) = firstProd (k + 1) * gen 0 := fun k hk => by
    induction k with
    | zero => simp [firstProd_succ]
    | succ k ih =>
      rw [firstProd_succ k, map_mul, ih (by omega), hlt k hk, firstProd_succ (k + 1)]
      simp [mul_assoc]
  have hshift : ∀ k m, m + k ≤ n →
      (T ^ k) (firstProd m) = firstProd (m + k) * (firstProd k)⁻¹ := fun k m hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih (by omega), map_mul, map_inv, hprod _ (by omega),
        hprod _ (by omega)]
      simp [mul_assoc, Nat.add_assoc]
  have hup : ∀ k j, j + k < n →
      (T ^ k) (gen j) = firstProd k * gen (j + k) * (firstProd k)⁻¹ := fun k j hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih (by omega), map_mul, map_mul, map_inv,
        hlt _ (by omega), hprod _ (by omega), ← Nat.add_assoc]
      simp [mul_assoc]
  have hfull : ∀ j < n, (T ^ n) (gen j) = firstProd n * gen j * (firstProd n)⁻¹ := fun j hj => by
    have hround : (T ^ (n - j)) (gen j) =
        firstProd (n - j) * gen 0 * (firstProd (n - j))⁻¹ := by
      conv_lhs => rw [show n - j = n - 1 - j + 1 by omega, pow_succ', MulAut.mul_apply,
        hup _ _ (by omega), show j + (n - 1 - j) = n - 1 by omega]
      rw [map_mul, map_mul, map_inv, hlast, hprod _ (by omega),
        show n - 1 - j + 1 = n - j by omega]
      simp [mul_assoc]
    rw [show T ^ n = T ^ j * T ^ (n - j) by rw [← pow_add]; congr 1; omega, MulAut.mul_apply,
      hround, map_mul, map_mul, map_inv, hshift _ _ (by omega),
      hup j 0 (by omega), Nat.sub_add_cancel hj.le, Nat.zero_add]
    simp [mul_assoc]
  refine ⟨fun j hj => by rw [map_pow, ← hT]; exact hfull j hj, fun β u hu => ?_⟩
  -- the conjugating element is a power of the product
  set P := firstProd n with hPdef
  have hconj : ∀ k ≤ n, involutionAction n β (firstProd k) = u * firstProd k * u⁻¹ := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih => rw [firstProd_succ, map_mul, ih (by omega), hu k (by omega)]; simp [mul_assoc]
  have hcomm : Commute u P := by
    have h := hconj n le_rfl
    rw [involutionAction_firstProd, eq_mul_inv_iff_mul_eq] at h
    exact h.symm
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_commute List.nodup_range (by simpa using hn) hcomm)
  rw [show ((List.range n).map gen).prod = P from rfl] at *
  set A := involutionAction n (δ ^ n) with hA
  have hAgen : ∀ j < n, A (gen j) = P * gen j * P⁻¹ := fun j hj => by
    rw [hA, map_pow, ← hT]; exact hfull j hj
  have hAP : A P = P := involutionAction_firstProd _
  have hpow : ∀ j < n, ∀ z : ℤ, (A ^ z) (gen j) = P ^ z * gen j * (P ^ z)⁻¹ := fun j hj z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ z ih =>
      rw [show (z : ℤ) + 1 = 1 + z from add_comm _ _, zpow_add, zpow_one, MulAut.mul_apply, ih,
          map_mul,
        map_mul, map_inv, map_zpow, hAP, hAgen j hj]
      group
    | pred z ih =>
      rw [show -(z : ℤ) - 1 = -1 + -z by ring, zpow_add, MulAut.mul_apply, ih, zpow_neg_one,
        MulAut.inv_def, MulEquiv.symm_apply_eq]
      rw [map_mul, map_mul, map_inv, map_zpow, hAP, hAgen j hj]
      group
  refine ⟨k, ?_⟩
  rw [eq_comm, ← inv_mul_eq_one]
  refine inv_injective ?_
  rw [inv_one, mul_inv_rev, inv_inv]
  refine eq_one_of_involutionAction_fixed _ fun j hj => ?_
  show involutionAction n (((δ ^ n) ^ k)⁻¹ * β) (gen j) = gen j
  rw [map_mul, MulAut.mul_apply, hu j hj, map_inv, map_zpow, ← hA, MulAut.inv_def,
    MulEquiv.symm_apply_eq, hpow j hj]

end BraidGroup

end Braid
