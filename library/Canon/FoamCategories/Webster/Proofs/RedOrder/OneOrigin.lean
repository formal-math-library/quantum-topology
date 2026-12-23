import Canon.FoamCategories.Webster.Proofs.RedOrder.Origin
import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Relabel

/-!
# One red strand and the cyclotomic quotient

For one red strand, which then stands first, `T^lam` is the quotient of the KLR algebra by the
powers of the first dot given by the weight. So turning diagrams upside down reverses its
products, and the graded dimensions modulo dots are symmetric.

## Main definitions

* `FloerLinks.Webster.RedOrder.OriginCyclotomic`: the quotient of the KLR algebra.
* `FloerLinks.Webster.RedOrder.originEquiv`: its isomorphism with `T^lam`.

## Main statements

* `FloerLinks.Webster.RedOrder.seqGdim_comm`: the graded dimensions are symmetric.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open MulOpposite
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ)

/-- The powers of the first dot that are set to zero. -/
def firstDotRel (a b : KLR.KLRAlgebra P μ) : Prop :=
  b = 0 ∧ ∃ (s : KLR.Seq μ) (c : I) (l : List I), s.1 = c :: l ∧
    a = KLR.x P μ 0 ^ lam 0 c * KLR.e P s

/-- The KLR algebra modulo the powers of the first dot given by the weight. -/
def OriginCyclotomic : Type (max u v) := RingQuot (firstDotRel P lam μ)

instance : Ring (OriginCyclotomic P lam μ) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra k (OriginCyclotomic P lam μ) := inferInstanceAs (Algebra k (RingQuot _))

/-- The quotient map. -/
def toOriginCyclotomic : KLR.KLRAlgebra P μ →ₐ[k] OriginCyclotomic P lam μ :=
  RingQuot.mkAlgHom k _

variable {P lam μ}

/-- Its generators of vertical strands. -/
theorem toOriginCyclotomic_firstDot {s : KLR.Seq μ} {c : I} {l : List I} (hs : s.1 = c :: l) :
    toOriginCyclotomic P lam μ (KLR.x P μ 0 ^ lam 0 c * KLR.e P s) = 0 :=
  (RingQuot.mkAlgHom_rel k (s := firstDotRel P lam μ) ⟨rfl, s, c, l, hs, rfl⟩).trans (map_zero _)

/-- Colour sequences give distinct triples. -/
theorem originTriple_injective : Function.Injective (originTriple (μ := μ)) := fun s t h => by
  have h' : none :: s.1.map some = none :: t.1.map some := congrArg Triple.val h
  exact KLR.Seq.ext (List.map_injective_iff.2 (Option.some_injective I) (List.cons.inj h').2)

/-- A triple whose red strand is first is that of a colour sequence. -/
theorem exists_originTriple {w : Triple μ 1} {l : List (Option I)} (hw : w.1 = none :: l) :
    ∃ s : KLR.Seq μ, originTriple s = w := by
  have hl : ∀ p ∈ l, p ≠ none := by
    intro p hp hn
    subst hn
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have h := w.redCount_eq
    rw [hw] at h
    simp [redCount] at h
  have hmap : (l.filterMap id).map some = l := by
    clear hw
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 (hl p (List.mem_cons_self))
      rw [List.filterMap_cons_some (f := id) (b := i) rfl, List.map_cons,
        ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
  refine ⟨⟨l.filterMap id, ?_⟩, Triple.ext ?_⟩
  · refine Multiset.map_injective (Option.some_injective I) ?_
    have h := w.2
    rw [hw, ← Multiset.cons_coe, Multiset.replicate_one, add_comm,
      Multiset.singleton_add] at h
    rw [Multiset.map_coe, hmap]
    exact (Multiset.cons_inj_right _).1 h
  · show none :: (l.filterMap id).map some = w.1
    rw [hmap, hw]

/-- A triple is that of a colour sequence or is violated. -/
theorem exists_originTriple_or_isViolated (w : Triple μ 1) :
    (∃ s, originTriple s = w) ∨ w.IsViolated := by
  rcases hw : w.1 with _ | ⟨_ | i, l⟩
  · have := w.length_eq
    rw [hw] at this
    simp at this
  · exact .inl (exists_originTriple hw)
  · exact .inr ⟨i, l, hw⟩

variable (P lam μ)

/-- The value of a KLR generator in `T^lam`. -/
def originGen : KLR.Gen μ → TensorProductAlgebra P lam μ
  | .e s => TensorProductAlgebra.e P lam (originTriple s)
  | .x a => ofStendhal P lam μ (StendhalAlgebra.x P lam μ (a + 1))
  | .tau a => ofStendhal P lam μ (StendhalAlgebra.tau P lam μ (a + 1))

variable {P lam μ}

/-- A crossing past the first strand. -/
theorem swapAt_cons_succ {α : Type*} (p : α) (l : List α) (a : ℕ) :
    KLR.swapAt (p :: l) (a + 1) = p :: KLR.swapAt l a := by
  cases l <;> simp [KLR.swapAt]

/-- The KLR relations hold among the values. -/
theorem originGen_rel ⦃a b : FreeAlgebra k (KLR.Gen μ)⦄ (h : KLR.Rel P μ a b) :
    FreeAlgebra.lift k (originGen P lam μ) a = FreeAlgebra.lift k (originGen P lam μ) b := by
  let q := ofStendhal P lam μ
  have he : ∀ s : KLR.Seq μ, originGen P lam μ (.e s) =
      q (StendhalAlgebra.e P lam (originTriple s)) := fun _ => rfl
  have hx : ∀ a, originGen P lam μ (.x a) = q (StendhalAlgebra.x P lam μ (a + 1)) := fun _ => rfl
  have ht : ∀ a, originGen P lam μ (.tau a) = q (StendhalAlgebra.tau P lam μ (a + 1)) :=
    fun _ => rfl
  have hsw : ∀ (s : KLR.Seq μ) a, (originTriple s).swap (a + 1) = originTriple (s.swap a) :=
    fun s a => Triple.ext (by
      show KLR.swapAt (none :: s.1.map some) (a + 1) = none :: (KLR.swapAt s.1 a).map some
      rw [swapAt_cons_succ, ← KLR.swapAt_map])
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (originGen P lam μ)), map_zero]
    rw [he s, he t, ← map_mul, StendhalAlgebra.e_mul_e]
    simp only [originTriple_injective.eq_iff]
    split_ifs <;> simp
  | sum_e =>
    simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one]
    rw [← map_one q, ← StendhalAlgebra.sum_e P lam, map_sum]
    refine Finset.sum_bij_ne_zero (fun s _ _ => originTriple s) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => originTriple_injective h) (fun w _ hw => ?_) fun _ _ _ => rfl
    rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
    · exact ⟨s, Finset.mem_univ _, hw, rfl⟩
    · exact absurd (TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv) hw
  | x_out a h =>
    rw [FreeAlgebra.lift_ι_apply, hx, StendhalAlgebra.x_out P lam (by omega), map_zero, map_zero]
  | tau_out a h =>
    rw [FreeAlgebra.lift_ι_apply, ht, StendhalAlgebra.tau_out P lam (by omega), map_zero, map_zero]
  | x_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [hx, he, ← map_mul, ← map_mul, StendhalAlgebra.x_mul_e]
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [ht, he, he, ← map_mul, ← map_mul, StendhalAlgebra.tau_mul_e, hsw]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [hx, hx, ← map_mul, ← map_mul, StendhalAlgebra.x_mul_x]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [ht, ht, ← map_mul, ← map_mul,
      StendhalAlgebra.tau_mul_tau P lam (show a + 1 + 1 < b + 1 by omega)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [ht, hx, ← map_mul, ← map_mul, StendhalAlgebra.tau_mul_x P lam
      (show b + 1 ≠ a + 1 by omega) (show b + 1 ≠ a + 1 + 1 by omega)]
  | tau_mul_x_left s l₁ l₂ i j hs =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (originGen P lam μ)), map_zero]
    rw [ht, hx, hx, he, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
      StendhalAlgebra.tau_mul_x_left P lam (l₁ := none :: l₁.map some) (p := some i)
      (q := some j) (l₂ := l₂.map some) (by simp [hs]) (by simp)]
    by_cases hij : i = j <;> simp [hij]
  | x_mul_tau_left s l₁ l₂ i j hs =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (originGen P lam μ)), map_zero]
    rw [ht, hx, hx, he, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
      StendhalAlgebra.x_mul_tau_left P lam (l₁ := none :: l₁.map some) (p := some i)
      (q := some j) (l₂ := l₂.map some) (by simp [hs]) (by simp)]
    by_cases hij : i = j <;> simp [hij]
  | tau_sq s l₁ l₂ i j hs =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply]
    rw [ht, hx, hx, he, ← KLR.map_evalPair, ← map_mul, ← map_mul, ← map_mul,
      StendhalAlgebra.tau_sq_black P lam (l₁ := none :: l₁.map some) (i := i) (j := j)
      (l₂ := l₂.map some) (by simp [hs]) (by simp)]
  | braid s l₁ l₂ i j l hs =>
    simp only [map_mul, map_sub, KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (originGen P lam μ)), map_zero]
    rw [ht, ht, hx, hx, hx, he]
    simp only [← KLR.map_dividedDiff, ← map_mul, ← map_sub]
    rw [StendhalAlgebra.braid_black P lam (l₁ := none :: l₁.map some) (i := i) (j := j) (l := l)
      (l₂ := l₂.map some) (by simp [hs]) (by simp)]
    split_ifs <;> simp [q]

variable (P lam μ)

/-- The KLR algebra onto `T^lam` with one red strand. -/
def fromKLR : KLR.KLRAlgebra P μ →ₐ[k] TensorProductAlgebra P lam μ :=
  KLR.lift (originGen P lam μ) originGen_rel

/-- It kills the powers of the first dot. -/
theorem fromKLR_firstDotRel ⦃a b : KLR.KLRAlgebra P μ⦄ (h : firstDotRel P lam μ a b) :
    fromKLR P lam μ a = fromKLR P lam μ b := by
  obtain ⟨rfl, s, c, l, hs, rfl⟩ := h
  rw [map_zero, map_mul, map_pow, fromKLR, KLR.x, KLR.e, KLR.lift_mk, KLR.lift_mk]
  show ofStendhal P lam μ (StendhalAlgebra.x P lam μ (0 + 1)) ^ lam 0 c *
    ofStendhal P lam μ (StendhalAlgebra.e P lam (originTriple s)) = 0
  rw [← map_pow, ← map_mul, ← StendhalAlgebra.tau_sq_red_black P lam (a := 0) (l₁ := [])
    (l₂ := l.map some) (i := c) (m := (0 : Fin 1)) (by simp [hs]) rfl rfl, mul_assoc,
    StendhalAlgebra.tau_mul_e, ← mul_assoc, map_mul, map_mul]
  have hv : ((originTriple s).swap 0).IsViolated :=
    ⟨c, none :: l.map some, Triple.swap_val_append (l₁ := []) (l₂ := l.map some)
      (by simp [hs]) rfl⟩
  rw [show ofStendhal P lam μ (StendhalAlgebra.e P lam ((originTriple s).swap 0)) = 0 from
    TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, mul_zero, zero_mul]

/-- The value of a Stendhal generator in the quotient of the KLR algebra. -/
def cyclotomicGen : Stendhal.Gen μ 1 → OriginCyclotomic P lam μ
  | .e w => if h : ∃ s, originTriple s = w then toOriginCyclotomic P lam μ (KLR.e P h.choose) else 0
  | .x 0 => 0
  | .x (a + 1) => toOriginCyclotomic P lam μ (KLR.x P μ a)
  | .tau 0 => 0
  | .tau (a + 1) => toOriginCyclotomic P lam μ (KLR.tau P μ a)

variable {P lam μ}

/-- The value on the triple of a colour sequence. -/
theorem cyclotomicGen_e (s : KLR.Seq μ) :
    cyclotomicGen P lam μ (.e (originTriple s)) = toOriginCyclotomic P lam μ (KLR.e P s) := by
  rw [cyclotomicGen, dif_pos ⟨s, rfl⟩,
    originTriple_injective (⟨s, rfl⟩ : ∃ t, originTriple t = originTriple s).choose_spec]

/-- The value on a triple whose first strand is black. -/
theorem cyclotomicGen_e_eq_zero {w : Triple μ 1} {i : I} {l : List (Option I)}
    (hw : w.1 = some i :: l) : cyclotomicGen P lam μ (.e w) = 0 := by
  rw [cyclotomicGen, dif_neg]
  rintro ⟨s, rfl⟩
  simp at hw

/-- A pattern either follows the red strand or lies in a triple that is sent to zero. -/
theorem pattern_cases {w : Triple μ 1} {l₁ l : List (Option I)} (hw : w.1 = l₁ ++ l) :
    l₁ = [] ∨ cyclotomicGen P lam μ (.e w) = 0 ∨
      ∃ (m₁ m : List I) (s : KLR.Seq μ), l₁ = none :: m₁.map some ∧ l = m.map some ∧
        s.1 = m₁ ++ m ∧ originTriple s = w := by
  rcases l₁ with _ | ⟨_ | i, r⟩
  · exact .inl rfl
  · obtain ⟨s, rfl⟩ := exists_originTriple (w := w) (l := r ++ l) (by simpa using hw)
    refine .inr (.inr ?_)
    simp only [originTriple_val, List.cons_append, List.cons.injEq, true_and] at hw
    obtain ⟨m₁, m, hs, h₁, h₂⟩ := List.map_eq_append_iff.1 hw
    exact ⟨m₁, m, s, by rw [h₁], h₂.symm, hs, rfl⟩
  · exact .inr (.inl (cyclotomicGen_e_eq_zero (l := r ++ l) (by simpa using hw)))

/-- A pattern at the left end with a black first strand is sent to zero. -/
theorem cyclotomicGen_e_eq_zero_of_some {w : Triple μ 1} {i : I} {l : List (Option I)}
    (hw : w.1 = [] ++ some i :: l) : cyclotomicGen P lam μ (.e w) = 0 :=
  cyclotomicGen_e_eq_zero hw

variable (P lam μ)

/-- The Stendhal relations hold among the values. -/
theorem cyclotomicGen_rel ⦃a b : FreeAlgebra k (Stendhal.Gen μ 1)⦄
    (h : Stendhal.Rel P lam μ a b) :
    FreeAlgebra.lift k (cyclotomicGen P lam μ) a = FreeAlgebra.lift k (cyclotomicGen P lam μ) b := by
  have hx0 : cyclotomicGen P lam μ (.x 0) = 0 := rfl
  have ht0 : cyclotomicGen P lam μ (.tau 0) = 0 := rfl
  have hx : ∀ a, cyclotomicGen P lam μ (.x (a + 1)) = (toOriginCyclotomic P lam μ) (KLR.x P μ a) :=
    fun _ => rfl
  have ht : ∀ a, cyclotomicGen P lam μ (.tau (a + 1)) = (toOriginCyclotomic P lam μ) (KLR.tau P μ a) :=
    fun _ => rfl
  have hcase : ∀ w : Triple μ 1, (∃ s, originTriple s = w) ∨ ∃ i l, w.1 = some i :: l :=
    fun w => (exists_originTriple_or_isViolated w).imp id id
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (cyclotomicGen P lam μ)), map_zero]
    rcases hcase w with ⟨s, rfl⟩ | ⟨i, l, hw⟩
    · rcases hcase z with ⟨t, rfl⟩ | ⟨i, l, hz⟩
      · rw [cyclotomicGen_e, cyclotomicGen_e, ← map_mul, KLR.e_mul_e]
        simp only [originTriple_injective.eq_iff]
        split_ifs <;> simp
      · rw [cyclotomicGen_e_eq_zero hz, mul_zero, if_neg]
        rintro rfl
        simp at hz
    · rw [cyclotomicGen_e_eq_zero hw, zero_mul]
      split_ifs <;> rfl
  | sum_e =>
    simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one]
    rw [← map_one (toOriginCyclotomic P lam μ), ← KLR.sum_e P, map_sum]
    refine (Finset.sum_bij_ne_zero (fun s _ _ => originTriple s) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => originTriple_injective h) (fun w _ hw => ?_)
      fun s _ _ => (cyclotomicGen_e s).symm).symm
    rcases hcase w with ⟨s, rfl⟩ | ⟨i, l, hl⟩
    · exact ⟨s, Finset.mem_univ _, by rw [← cyclotomicGen_e]; exact hw, rfl⟩
    · exact absurd (cyclotomicGen_e_eq_zero hl) hw
  | x_out a h =>
    simp only [FreeAlgebra.lift_ι_apply, map_zero]
    rcases a with _ | a
    · exact hx0
    · rw [hx, KLR.x_out P (by omega), map_zero]
  | tau_out a h =>
    simp only [FreeAlgebra.lift_ι_apply, map_zero]
    rcases a with _ | a
    · exact ht0
    · rw [ht, KLR.tau_out P (by omega), map_zero]
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases hcase w with ⟨s, rfl⟩ | ⟨i, l, hw⟩
    · rw [cyclotomicGen_e]
      rcases a with _ | a
      · simp [hx0]
      · rw [hx, ← map_mul, ← map_mul, KLR.x_mul_e]
    · simp [cyclotomicGen_e_eq_zero hw]
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [ht0]
    rcases hcase w with ⟨s, rfl⟩ | ⟨i, l, hw⟩
    · have e : (originTriple s).swap (a + 1) = originTriple (s.swap a) := Triple.ext (by
        show KLR.swapAt (none :: s.1.map some) (a + 1) = none :: (KLR.swapAt s.1 a).map some
        rw [swapAt_cons_succ, ← KLR.swapAt_map])
      rw [cyclotomicGen_e, e, cyclotomicGen_e, ht, ← map_mul, ← map_mul, KLR.tau_mul_e]
    · have e : (w.swap (a + 1)).1 = some i :: KLR.swapAt l a := by
        show KLR.swapAt w.1 (a + 1) = _
        rw [hw, swapAt_cons_succ]
      simp [cyclotomicGen_e_eq_zero hw, cyclotomicGen_e_eq_zero e]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [hx0]
    rcases b with _ | b
    · simp [hx0]
    rw [hx, hx, ← map_mul, ← map_mul, KLR.x_mul_x]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [ht0]
    rcases b with _ | b
    · simp [ht0]
    rw [ht, ht, ← map_mul, ← map_mul, KLR.tau_mul_tau P (by omega)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [ht0]
    rcases b with _ | b
    · simp [hx0]
    rw [ht, hx, ← map_mul, ← map_mul, KLR.tau_mul_x P (by omega) (by omega)]
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, -, hm, -, -⟩
    · simp [hx0]
    · simp [h0]
    · rcases m with _ | ⟨i, m⟩ <;> simp at hm
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, -, hm, -, -⟩
    · simp [ht0]
    · simp [h0]
    · rcases m with _ | ⟨i, m⟩ <;> simp at hm
  | tau_mul_x_left w l₁ l₂ p p' hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (cyclotomicGen P lam μ)), map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · rw [List.length_nil, ht0]
      split_ifs with hp
      · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp.2
        rw [cyclotomicGen_e_eq_zero hw]
        simp
      · simp
    · simp [h0]
    · obtain _ | ⟨i, _ | ⟨j, m⟩⟩ := m <;> simp at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [List.length_cons, List.length_map]
      rw [ht, hx, hx, cyclotomicGen_e]
      simp only [← map_mul, ← map_sub]
      rw [KLR.tau_mul_x_left P hs rfl]
      by_cases hij : i = j <;> simp [hij]
  | x_mul_tau_left w l₁ l₂ p p' hw =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (cyclotomicGen P lam μ)), map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · rw [List.length_nil, ht0]
      split_ifs with hp
      · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp.2
        rw [cyclotomicGen_e_eq_zero hw]
        simp
      · simp
    · simp [h0]
    · obtain _ | ⟨i, _ | ⟨j, m⟩⟩ := m <;> simp at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [List.length_cons, List.length_map]
      rw [ht, hx, hx, cyclotomicGen_e]
      simp only [← map_mul, ← map_sub]
      rw [KLR.x_mul_tau_left P hs rfl]
      by_cases hij : i = j <;> simp [hij]
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · simp [cyclotomicGen_e_eq_zero hw]
    · simp [h0]
    · obtain _ | ⟨i', _ | ⟨j', m⟩⟩ := m <;> simp at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [List.length_cons, List.length_map]
      rw [ht, hx, hx, cyclotomicGen_e, ← KLR.map_evalPair, ← map_mul, ← map_mul, ← map_mul,
        KLR.tau_sq P hs rfl]
  | tau_sq_black_red w l₁ l₂ i m₀ hw hm₀ =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · simp [cyclotomicGen_e_eq_zero hw]
    · simp [h0]
    · obtain _ | ⟨i', _ | ⟨j', m⟩⟩ := m <;> simp at hm
  | tau_sq_red_black w l₁ l₂ i m₀ hw hm₀ =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · obtain ⟨s, rfl⟩ := exists_originTriple hw
      simp only [originTriple_val, List.nil_append, List.cons.injEq, true_and] at hw
      obtain ⟨c, l', hs, hc, hl⟩ := List.map_eq_cons_iff.1 hw
      obtain rfl := Option.some.inj hc
      rw [List.length_nil, ht0, hx, cyclotomicGen_e, Subsingleton.elim m₀ 0, ← map_pow, ← map_mul,
        toOriginCyclotomic_firstDot hs]
      simp
    · simp [h0]
    · obtain _ | ⟨i', m⟩ := m <;> simp at hm
  | braid_black w l₁ l₂ i j l hw =>
    simp only [map_mul, map_sub, KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (cyclotomicGen P lam μ)), map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · simp [cyclotomicGen_e_eq_zero hw]
    · simp [h0]
    · obtain _ | ⟨i', _ | ⟨j', _ | ⟨l', m⟩⟩⟩ := m <;> simp at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      simp only [List.length_cons, List.length_map]
      rw [ht, ht, hx, hx, hx, cyclotomicGen_e]
      simp only [← map_mul, ← map_sub, ← KLR.map_dividedDiff]
      rw [KLR.braid P hs rfl]
      split_ifs <;> simp
  | braid_red_middle w l₁ l₂ i l m₀ hw hm₀ =>
    simp only [map_mul, map_sub, map_sum, map_pow, FreeAlgebra.lift_ι_apply,
      apply_ite (FreeAlgebra.lift k (cyclotomicGen P lam μ)), map_zero]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · simp [cyclotomicGen_e_eq_zero hw]
    · simp [h0]
    · obtain _ | ⟨i', _ | ⟨j', m⟩⟩ := m <;> simp at hm
  | braid_red_outer w l₁ l₂ p p' r hw hpr =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply]
    rcases pattern_cases (P := P) (lam := lam) hw with rfl | h0 | ⟨m₁, m, s, rfl, hm, hs, rfl⟩
    · simp [ht0]
    · simp [h0]
    · obtain _ | ⟨i', _ | ⟨j', _ | ⟨l', m⟩⟩⟩ := m <;> simp at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      rcases hpr with h | h <;> simp at h

/-- `T^lam` with one red strand onto the quotient of the KLR algebra. -/
def toCyclotomicAlg : TensorProductAlgebra P lam μ →ₐ[k] OriginCyclotomic P lam μ :=
  RingQuot.liftAlgHom k ⟨StendhalAlgebra.lift (cyclotomicGen P lam μ) (cyclotomicGen_rel P lam μ),
    fun a b => by
      rintro ⟨w, ⟨i, l, hw⟩, rfl, rfl⟩
      rw [map_zero, StendhalAlgebra.e, StendhalAlgebra.lift_mk, cyclotomicGen_e_eq_zero hw]⟩

/-- The quotient of the KLR algebra onto `T^lam`. -/
def fromCyclotomicAlg : OriginCyclotomic P lam μ →ₐ[k] TensorProductAlgebra P lam μ :=
  RingQuot.liftAlgHom k ⟨fromKLR P lam μ, fromKLR_firstDotRel P lam μ⟩

variable {P lam μ}

/-- Its value on a class. -/
theorem fromCyclotomicAlg_apply (r : KLR.KLRAlgebra P μ) :
    fromCyclotomicAlg P lam μ (toOriginCyclotomic P lam μ r) = fromKLR P lam μ r :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ (fromKLR_firstDotRel P lam μ) r

/-- Its value on a class of `T^lam`. -/
theorem toCyclotomicAlg_apply (r : StendhalAlgebra P lam μ) :
    toCyclotomicAlg P lam μ (ofStendhal P lam μ r) =
      StendhalAlgebra.lift (cyclotomicGen P lam μ) (cyclotomicGen_rel P lam μ) r :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ r

variable (P lam μ)

/-- `T^lam` with one red strand is the quotient of the KLR algebra. -/
def originEquiv : OriginCyclotomic P lam μ ≃ₐ[k] TensorProductAlgebra P lam μ :=
  AlgEquiv.ofAlgHom (fromCyclotomicAlg P lam μ) (toCyclotomicAlg P lam μ)
    (RingQuot.ringQuot_ext' _ _ _ (StendhalAlgebra.algHom_ext
      (fun w => by
        show fromCyclotomicAlg P lam μ (toCyclotomicAlg P lam μ (ofStendhal P lam μ _)) =
          ofStendhal P lam μ _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.e, StendhalAlgebra.lift_mk]
        rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
        · rw [cyclotomicGen_e, fromCyclotomicAlg_apply, fromKLR, KLR.e, KLR.lift_mk]
          rfl
        · obtain ⟨i, l, hw⟩ := hv
          rw [cyclotomicGen_e_eq_zero hw, map_zero]
          exact (TensorProductAlgebra.e_eq_zero_of_isViolated P lam ⟨i, l, hw⟩).symm)
      (fun a => by
        show fromCyclotomicAlg P lam μ (toCyclotomicAlg P lam μ (ofStendhal P lam μ _)) =
          ofStendhal P lam μ _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.x, StendhalAlgebra.lift_mk]
        rcases a with _ | a
        · rw [show cyclotomicGen P lam μ (.x 0) = 0 from rfl, map_zero]
          show 0 = ofStendhal P lam μ (StendhalAlgebra.x P lam μ 0)
          rw [← mul_one (StendhalAlgebra.x P lam μ 0), ← StendhalAlgebra.sum_e P lam,
            Finset.mul_sum, map_sum, eq_comm]
          refine Finset.sum_eq_zero fun w _ => ?_
          rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
          · rw [StendhalAlgebra.x_red P lam (w := originTriple s) (l₁ := []) (l₂ := s.1.map some)
              (a := 0) rfl rfl, map_zero]
          · rw [map_mul, show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = 0 from
              TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, mul_zero]
        · rw [show cyclotomicGen P lam μ (.x (a + 1)) = toOriginCyclotomic P lam μ (KLR.x P μ a)
            from rfl, fromCyclotomicAlg_apply, fromKLR, KLR.x, KLR.lift_mk]
          rfl)
      (fun a => by
        show fromCyclotomicAlg P lam μ (toCyclotomicAlg P lam μ (ofStendhal P lam μ _)) =
          ofStendhal P lam μ _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.tau, StendhalAlgebra.lift_mk]
        rcases a with _ | a
        · rw [show cyclotomicGen P lam μ (.tau 0) = 0 from rfl, map_zero]
          show 0 = ofStendhal P lam μ (StendhalAlgebra.tau P lam μ 0)
          rw [← mul_one (StendhalAlgebra.tau P lam μ 0), ← StendhalAlgebra.sum_e P lam,
            Finset.mul_sum, map_sum, eq_comm]
          refine Finset.sum_eq_zero fun w _ => ?_
          rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
          · rcases hs : s.1 with _ | ⟨c, l⟩
            · have : KLR.size μ = 0 := by rw [← s.length_eq, hs]; rfl
              rw [StendhalAlgebra.tau_out P lam (by omega), zero_mul, map_zero]
            · have hv : ((originTriple s).swap 0).IsViolated :=
                ⟨c, none :: l.map some, Triple.swap_val_append (l₁ := []) (l₂ := l.map some)
                  (by simp [hs]) rfl⟩
              rw [StendhalAlgebra.tau_mul_e, map_mul,
                show ofStendhal P lam μ (StendhalAlgebra.e P lam ((originTriple s).swap 0)) = 0
                  from TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, zero_mul]
          · rw [map_mul, show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = 0 from
              TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, mul_zero]
        · rw [show cyclotomicGen P lam μ (.tau (a + 1)) = toOriginCyclotomic P lam μ (KLR.tau P μ a)
            from rfl, fromCyclotomicAlg_apply, fromKLR, KLR.tau,
            KLR.lift_mk]
          rfl)))
    (RingQuot.ringQuot_ext' _ _ _ (KLR.algHom_ext
      (fun s => by
        show toCyclotomicAlg P lam μ (fromCyclotomicAlg P lam μ (toOriginCyclotomic P lam μ _)) =
          toOriginCyclotomic P lam μ _
        rw [fromCyclotomicAlg_apply, fromKLR, KLR.e, KLR.lift_mk]
        show toCyclotomicAlg P lam μ (ofStendhal P lam μ _) = _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.e, StendhalAlgebra.lift_mk, cyclotomicGen_e]
        rfl)
      (fun a => by
        show toCyclotomicAlg P lam μ (fromCyclotomicAlg P lam μ (toOriginCyclotomic P lam μ _)) =
          toOriginCyclotomic P lam μ _
        rw [fromCyclotomicAlg_apply, fromKLR, KLR.x, KLR.lift_mk]
        show toCyclotomicAlg P lam μ (ofStendhal P lam μ _) = _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.x, StendhalAlgebra.lift_mk]
        exact rfl)
      (fun a => by
        show toCyclotomicAlg P lam μ (fromCyclotomicAlg P lam μ (toOriginCyclotomic P lam μ _)) =
          toOriginCyclotomic P lam μ _
        rw [fromCyclotomicAlg_apply, fromKLR, KLR.tau, KLR.lift_mk]
        show toCyclotomicAlg P lam μ (ofStendhal P lam μ _) = _
        rw [toCyclotomicAlg_apply, StendhalAlgebra.tau, StendhalAlgebra.lift_mk]
        exact rfl)))

end FloerLinks.Webster.RedOrder

end
