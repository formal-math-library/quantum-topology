/-
The map that forgets the first red strand.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.InflationOfKernel

/-!
# Forgetting the first red strand

Forgetting the first red strand maps `T^λ` onto the algebra of the labels after the first, and
its kernel is the ideal of a black strand after the first red one. So every block with two red
strands or more has a first-red inflation.

## Main statements

* `FloerLinks.Webster.hasFirstRedInflations`: the inflations.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin (ℓ + 2) → I → ℕ} {ν : I →₀ ℕ}

/-- A triple behind one more red strand at the left. -/
def redCons {n : ℕ} (w : Triple ν n) : Triple ν (n + 1) :=
  ⟨none :: w.1, by
    rw [← Multiset.cons_coe, w.2, Multiset.replicate_succ none n, Multiset.add_cons]⟩

/-- A crossing away from the first strand keeps it. -/
theorem swap_redCons {n : ℕ} (w : Triple ν n) (a : ℕ) :
    (redCons w).swap (a + 1) = redCons (w.swap a) :=
  Triple.ext (by
    show KLR.swapAt (none :: w.1) (a + 1) = none :: KLR.swapAt w.1 a
    cases w.1 <;> rfl)

/-- A triple is another behind a red strand, or begins with a black one. -/
theorem eq_redCons_or (w : Triple ν (ℓ + 2)) :
    (∃ w', redCons w' = w) ∨ ∃ i l, w.1 = some i :: l := by
  rcases h : w.1 with _ | ⟨_ | i, l⟩
  · simpa [h] using w.length_eq
  · refine Or.inl ⟨⟨l, ?_⟩, Triple.ext h.symm⟩
    have := w.2
    rwa [h, ← Multiset.cons_coe, Multiset.replicate_succ none (ℓ + 1), Multiset.add_cons,
      Multiset.cons_inj_right] at this
  · exact Or.inr ⟨i, l, rfl⟩

variable (P lam ν) in
/-- The values of the forgetful map on the generators. -/
def dropGen : Gen ν (ℓ + 2) → TensorProductAlgebra P (lam ∘ Fin.succ) ν
  | .e w => ∑ w' with redCons w' = w, TensorProductAlgebra.e P (lam ∘ Fin.succ) w'
  | .x a => match a with
    | 0 => 0
    | a + 1 => ofStendhal P _ ν (StendhalAlgebra.x P (lam ∘ Fin.succ) ν a)
  | .tau a => match a with
    | 0 => 0
    | a + 1 => ofStendhal P _ ν (StendhalAlgebra.tau P (lam ∘ Fin.succ) ν a)

/-- The value on a triple behind a red strand. -/
theorem dropGen_redCons (w : Triple ν (ℓ + 1)) :
    dropGen P lam ν (.e (redCons w)) = TensorProductAlgebra.e P (lam ∘ Fin.succ) w := by
  refine (Finset.sum_subset (s₁ := {w}) (fun x hx => ?_) fun x hx hne => ?_).symm.trans
    (Finset.sum_singleton ..)
  · simp [Finset.mem_singleton.1 hx]
  · refine absurd (Finset.mem_singleton.2 (Triple.ext ?_)) hne
    exact (List.cons.inj (congrArg Triple.val (Finset.mem_filter.1 hx).2)).2

/-- The value on a triple that begins with a black strand. -/
theorem dropGen_eq_zero {w : Triple ν (ℓ + 2)} {i : I} {l : List (Option I)}
    (h : w.1 = some i :: l) : dropGen P lam ν (.e w) = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  have := congrArg Triple.val (Finset.mem_filter.1 hx).2
  rw [h] at this
  simp [redCons] at this

/-- A position of a triple is the first, or a position of the triple after it. -/
theorem exists_dropGen_eq {w : Triple ν (ℓ + 2)} {h : Option I} {l : List (Option I)}
    (hw : w.1 = h :: l) :
    dropGen P lam ν (.e w) = 0 ∨ h = none ∧ ∃ w' : Triple ν (ℓ + 1), w'.1 = l ∧
      dropGen P lam ν (.e w) = TensorProductAlgebra.e P (lam ∘ Fin.succ) w' := by
  rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l', h'⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    exact Or.inr ⟨rfl, w', rfl, dropGen_redCons w'⟩
  · exact Or.inl (dropGen_eq_zero h')

/-- The values respect the relations. -/
theorem dropGen_rel ⦃c d : FreeAlgebra k (Gen ν (ℓ + 2))⦄ (h : Stendhal.Rel P lam ν c d) :
    FreeAlgebra.lift k (dropGen P lam ν) c = FreeAlgebra.lift k (dropGen P lam ν) d := by
  have gx0 : dropGen P lam ν (.x 0) = 0 := rfl
  have gt0 : dropGen P lam ν (.tau 0) = 0 := rfl
  have gx (a : ℕ) : dropGen P lam ν (.x (a + 1)) =
      ofStendhal P _ ν (StendhalAlgebra.x P (lam ∘ Fin.succ) ν a) := rfl
  have gt (a : ℕ) : dropGen P lam ν (.tau (a + 1)) =
      ofStendhal P _ ν (StendhalAlgebra.tau P (lam ∘ Fin.succ) ν a) := rfl
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply]
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, hw⟩
    swap
    · simp [dropGen_eq_zero hw]
    rcases eq_redCons_or z with ⟨z', rfl⟩ | ⟨i, l, hz⟩
    swap
    · rw [dropGen_eq_zero hz, mul_zero, if_neg fun h => by rw [← h] at hz; simp [redCons] at hz]
    rw [dropGen_redCons, dropGen_redCons]
    by_cases hwz : w' = z'
    · subst hwz; rw [if_pos rfl, TensorProductAlgebra.e_mul_self]
    · rw [if_neg fun h => hwz (Triple.ext (List.cons.inj (congrArg Triple.val h)).2)]
      exact (orthogonalIdempotents_e P (lam ∘ Fin.succ)).ortho hwz
  | sum_e =>
    simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one, dropGen]
    exact (Finset.sum_fiberwise Finset.univ redCons _).trans (sum_triple_e P (lam ∘ Fin.succ))
  | x_out a h =>
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp [gx, StendhalAlgebra.x_out P (lam ∘ Fin.succ) (show KLR.size ν + (ℓ + 1) ≤ a by omega)]
  | tau_out a h =>
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp [gt,
      StendhalAlgebra.tau_out P (lam ∘ Fin.succ) (show KLR.size ν + (ℓ + 1) ≤ a + 1 by omega)]
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [gx0]
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, hw⟩
    · rw [dropGen_redCons, gx, TensorProductAlgebra.e, ← map_mul, ← map_mul,
        StendhalAlgebra.x_mul_e]
    · simp [dropGen_eq_zero hw]
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [gt0]
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, hw⟩
    · rw [swap_redCons, dropGen_redCons, dropGen_redCons, gt, TensorProductAlgebra.e,
        TensorProductAlgebra.e, ← map_mul, ← map_mul, StendhalAlgebra.tau_mul_e]
    · rw [dropGen_eq_zero hw, dropGen_eq_zero (w := w.swap (a + 1)) (i := i)
        (l := KLR.swapAt l a) (by show KLR.swapAt w.1 (a + 1) = _; rw [hw]; cases l <;> rfl)]
      simp
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [gx0]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · rw [h0, List.length_cons, gx, TensorProductAlgebra.e, ← map_mul,
        StendhalAlgebra.x_red P _ hw' rfl, map_zero]
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [gt0]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · rw [h0, List.length_cons, gt, TensorProductAlgebra.e, ← map_mul,
        StendhalAlgebra.tau_red P _ hw' rfl, map_zero]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [gx0]
    rcases b with _ | b
    · simp [gx0]
    rw [gx, gx, ← map_mul, ← map_mul, StendhalAlgebra.x_mul_x]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [gt0]
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [gt, gt, ← map_mul, ← map_mul, StendhalAlgebra.tau_mul_tau P _ (by omega)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases a with _ | a
    · simp [gt0]
    rcases b with _ | b
    · simp [gx0]
    rw [gt, gx, ← map_mul, ← map_mul, StendhalAlgebra.tau_mul_x P _ (by omega) (by omega)]
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · rcases p with _ | i
      · simp [gt0]
      · simp [gt0, dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · simp only [h0, List.length_cons, gx, gt, TensorProductAlgebra.e, ← map_mul, ← map_sub]
      rw [StendhalAlgebra.tau_mul_x_left P _ hw' rfl, apply_ite (ofStendhal P _ ν), map_zero]
      split_ifs <;> rfl
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · rcases p with _ | i
      · simp [gt0]
      · simp [gt0, dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · simp only [h0, List.length_cons, gx, gt, TensorProductAlgebra.e, ← map_mul, ← map_sub]
      rw [StendhalAlgebra.x_mul_tau_left P _ hw' rfl, apply_ite (ofStendhal P _ ν), map_zero]
      split_ifs <;> rfl
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · simp only [h0, List.length_cons, gx, gt, TensorProductAlgebra.e, ← map_mul,
        ← KLR.map_evalPair, StendhalAlgebra.tau_sq_black P _ hw' rfl]
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨rfl, w', hw', h0⟩
    · simp [h0]
    · obtain ⟨m', rfl⟩ : ∃ m' : Fin (ℓ + 1), m = m'.succ :=
        Fin.eq_succ_of_ne_zero (fun h => by simp [redCount, h] at hm)
      simp only [h0, List.length_cons, gx, gt, TensorProductAlgebra.e, ← map_mul, ← map_pow,
        StendhalAlgebra.tau_sq_black_red P (lam ∘ Fin.succ) hw'
          (show redCount l = m' by simpa [redCount] using hm) rfl, Function.comp_apply]
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
      · simp [h0]
      · simp [h0, TensorProductAlgebra.e_eq_zero_of_isViolated P _ (w := w') ⟨_, _, hw'⟩]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨rfl, w', hw', h0⟩
    · simp [h0]
    · obtain ⟨m', rfl⟩ : ∃ m' : Fin (ℓ + 1), m = m'.succ :=
        Fin.eq_succ_of_ne_zero (fun h => by simp [redCount, h] at hm)
      simp only [h0, List.length_cons, gx, gt, TensorProductAlgebra.e, ← map_mul, ← map_pow,
        StendhalAlgebra.tau_sq_red_black P (lam ∘ Fin.succ) hw'
          (show redCount l = m' by simpa [redCount] using hm) rfl, Function.comp_apply]
  | braid_black w l₁ l₂ i j l' hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, KLR.map_dividedDiff,
      FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · simp only [h0, List.length_cons, gx, gt, Nat.add_right_comm _ 1, TensorProductAlgebra.e,
        ← map_mul, ← map_sub, ← KLR.map_dividedDiff]
      rw [StendhalAlgebra.braid_black P _ hw' rfl, apply_ite (ofStendhal P _ ν), map_zero]
      split_ifs <;> rfl
  | braid_red_middle w l₁ l₂ i l' m hw hm =>
    simp only [map_mul, map_sub, apply_ite, map_zero, map_sum, map_pow, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [dropGen_eq_zero (P := P) (lam := lam) hw]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨rfl, w', hw', h0⟩
    · simp [h0]
    · obtain ⟨m', rfl⟩ : ∃ m' : Fin (ℓ + 1), m = m'.succ :=
        Fin.eq_succ_of_ne_zero (fun h => by simp [redCount, h] at hm)
      simp only [h0, List.length_cons, gx, gt, Nat.add_right_comm _ 1, TensorProductAlgebra.e,
        ← map_mul, ← map_sub, ← map_pow, ← map_sum]
      rw [StendhalAlgebra.braid_red_middle P (lam ∘ Fin.succ) hw'
        (show redCount l = m' by simpa [redCount] using hm) rfl, apply_ite (ofStendhal P _ ν),
        map_zero, Function.comp_apply]
      split_ifs <;> rfl
  | braid_red_outer w l₁ l₂ p q r hw h' =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply]
    rcases l₁ with _ | ⟨h, l⟩
    · simp [gt0]
    rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
    · simp [h0]
    · simp only [h0, List.length_cons, gt, TensorProductAlgebra.e,
        ← map_mul, ← map_sub]
      rw [StendhalAlgebra.braid_red_outer P _ hw' h' rfl, map_zero]

variable (P lam ν) in
/-- The map that forgets the first red strand. -/
def dropFirstRed : TensorProductAlgebra P lam ν →ₐ[k] TensorProductAlgebra P (lam ∘ Fin.succ) ν :=
  TensorProductAlgebra.descend (StendhalAlgebra.lift (dropGen P lam ν) dropGen_rel)
    fun w ⟨i, l, h⟩ => by
      rw [StendhalAlgebra.e, StendhalAlgebra.lift_mk]
      exact dropGen_eq_zero h

/-- The forgetful map on the generators. -/
theorem dropFirstRed_mk (g : Gen ν (ℓ + 2)) :
    dropFirstRed P lam ν
        (ofStendhal P lam ν (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g))) =
      dropGen P lam ν g := by
  rw [dropFirstRed, TensorProductAlgebra.descend_ofStendhal, StendhalAlgebra.lift_mk]

/-- The ideal of a black strand after the first red one is two-sided. -/
instance firstRedIdeal_isTwoSided : (firstRedIdeal P lam ν).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.asIdeal _).IsTwoSided

variable (P lam ν) in
/-- The class of a diagram modulo the first-red ideal. -/
abbrev firstRedMk :
    StendhalAlgebra P lam ν →ₐ[k] TensorProductAlgebra P lam ν ⧸ firstRedIdeal P lam ν :=
  (Ideal.Quotient.mkₐ k (firstRedIdeal P lam ν)).comp (ofStendhal P lam ν)

/-- The values of a generator moved behind one more red strand, under a map `f`. -/
def consGen {B : Type*} [Ring B] [Algebra k B] (f : StendhalAlgebra P lam ν →ₐ[k] B) :
    Gen ν (ℓ + 1) → B
  | .e w => f (StendhalAlgebra.e P lam (redCons w))
  | .x a => f (StendhalAlgebra.x P lam ν (a + 1))
  | .tau a => f (StendhalAlgebra.tau P lam ν (a + 1))

/-- Vertical strands that begin with a black strand are zero, also after one red strand, modulo
the first-red ideal. -/
theorem firstRedMk_e_eq_zero {w : Triple ν (ℓ + 2)} {i : I} {l : List (Option I)}
    (h : w.1 = some i :: l ∨ w.1 = none :: some i :: l) :
    firstRedMk P lam ν (StendhalAlgebra.e P lam w) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  show TensorProductAlgebra.e P lam w ∈ firstRedIdeal P lam ν
  rcases h with h | h
  · rw [TensorProductAlgebra.e_eq_zero_of_isViolated P lam (w := w) ⟨i, l, h⟩]
    exact zero_mem _
  · exact TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨w, i, l, h, rfl⟩)

/-- The values respect the relations if `f` kills a black first strand. -/
theorem consGen_rel {B : Type*} [Ring B] [Algebra k B] {f : StendhalAlgebra P lam ν →ₐ[k] B}
    (hf : ∀ (w : Triple ν (ℓ + 2)) (i : I) (l : List (Option I)), w.1 = some i :: l →
      f (StendhalAlgebra.e P lam w) = 0) ⦃c d : FreeAlgebra k (Gen ν (ℓ + 1))⦄
    (h : Stendhal.Rel P (lam ∘ Fin.succ) ν c d) :
    FreeAlgebra.lift k (consGen f) c = FreeAlgebra.lift k (consGen f) d := by
  have ge (w : Triple ν (ℓ + 1)) : consGen f (.e w) =
      f (StendhalAlgebra.e P lam (redCons w)) := rfl
  have gx (a : ℕ) : consGen f (.x a) =
      f (StendhalAlgebra.x P lam ν (a + 1)) := rfl
  have gt (a : ℕ) : consGen f (.tau a) =
      f (StendhalAlgebra.tau P lam ν (a + 1)) := rfl
  have hv : ∀ {w : Triple ν (ℓ + 1)} {l : List (Option I)}, w.1 = l →
      (redCons w).1 = none :: l := fun h => by rw [← h]; rfl
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge]
    rw [← map_mul, StendhalAlgebra.e_mul_e]
    by_cases hwz : w = z
    · rw [if_pos hwz, if_pos (congrArg redCons hwz)]
    · rw [if_neg hwz, if_neg fun h => hwz (Triple.ext (List.cons.inj (congrArg Triple.val h)).2),
        map_zero]
  | sum_e =>
    simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one, ge]
    rw [← map_one (f), ← StendhalAlgebra.sum_e P lam, map_sum]
    refine Finset.sum_of_injOn redCons
      (fun x _ y _ h => Triple.ext (List.cons.inj (congrArg Triple.val h)).2)
      (fun x _ => Finset.mem_univ _) (fun w _ hw => ?_) fun _ _ => rfl
    rcases eq_redCons_or w with ⟨w', hw'⟩ | ⟨i, l, h⟩
    · exact absurd ⟨w', Finset.mem_univ _, hw'⟩ hw
    · exact hf w i l h
  | x_out a h =>
    simp [gx, StendhalAlgebra.x_out P lam (show KLR.size ν + (ℓ + 2) ≤ a + 1 by omega)]
  | tau_out a h =>
    simp [gt, StendhalAlgebra.tau_out P lam (show KLR.size ν + (ℓ + 2) ≤ a + 1 + 1 by omega)]
  | x_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, gx, ge]
    rw [← map_mul, ← map_mul, StendhalAlgebra.x_mul_e]
  | tau_mul_e a w =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, gt, ge]
    rw [← map_mul, ← map_mul, StendhalAlgebra.tau_mul_e, swap_redCons]
  | x_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, gx, ge]
    rw [← map_mul, StendhalAlgebra.x_red P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw) rfl,
      map_zero]
  | tau_red w l₁ l₂ hw =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, gt, ge]
    rw [← map_mul, StendhalAlgebra.tau_red P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw)
      rfl,
      map_zero]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, gx]
    rw [← map_mul, ← map_mul, StendhalAlgebra.x_mul_x]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, gt]
    rw [← map_mul, ← map_mul, StendhalAlgebra.tau_mul_tau P lam (show a + 1 + 1 < b + 1 by omega)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, gt, gx]
    rw [← map_mul, ← map_mul, StendhalAlgebra.tau_mul_x P lam (show b + 1 ≠ a + 1 by omega)
      (show b + 1 ≠ a + 1 + 1 by omega)]
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [apply_ite (FreeAlgebra.lift k (consGen f)), map_mul, map_sub, map_zero,
      FreeAlgebra.lift_ι_apply, gt, gx, ge]
    simp only [← map_mul, ← map_sub]
    rw [StendhalAlgebra.tau_mul_x_left P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw) rfl,
      apply_ite (f), map_zero]
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [apply_ite (FreeAlgebra.lift k (consGen f)), map_mul, map_sub, map_zero,
      FreeAlgebra.lift_ι_apply, gt, gx, ge]
    simp only [← map_mul, ← map_sub]
    rw [StendhalAlgebra.x_mul_tau_left P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw) rfl,
      apply_ite (f), map_zero]
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply, gt, gx, ge]
    simp only [← map_mul, ← KLR.map_evalPair,
      StendhalAlgebra.tau_sq_black P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw) rfl]
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, gt, gx, ge, Function.comp_apply]
    simp only [← map_mul, ← map_pow, StendhalAlgebra.tau_sq_black_red P lam
      (a := l₁.length + 1) (l₁ := none :: l₁) (m := m.succ) (hv hw) (by simp [redCount, hm]) rfl]
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, gt, gx, ge, Function.comp_apply]
    simp only [← map_mul, ← map_pow, StendhalAlgebra.tau_sq_red_black P lam
      (a := l₁.length + 1) (l₁ := none :: l₁) (m := m.succ) (hv hw) (by simp [redCount, hm]) rfl]
  | braid_black w l₁ l₂ i j l' hw =>
    simp only [apply_ite (FreeAlgebra.lift k (consGen f)), map_mul, map_sub, map_zero,
      KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply, gt, gx, ge, ← Nat.add_right_comm _ 1]
    simp only [← map_mul, ← map_sub, ← KLR.map_dividedDiff]
    rw [StendhalAlgebra.braid_black P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw) rfl,
      apply_ite (f), map_zero]
  | braid_red_middle w l₁ l₂ i l' m hw hm =>
    simp only [apply_ite (FreeAlgebra.lift k (consGen f)), map_mul, map_sub, map_zero,
      map_sum, map_pow, FreeAlgebra.lift_ι_apply, gt, gx, ge, ← Nat.add_right_comm _ 1,
      Function.comp_apply]
    simp only [← map_mul, ← map_sub, ← map_pow, ← map_sum]
    rw [StendhalAlgebra.braid_red_middle P lam (a := l₁.length + 1) (l₁ := none :: l₁)
      (m := m.succ) (hv hw) (by simp [redCount, hm]) rfl, apply_ite (f), map_zero]
  | braid_red_outer w l₁ l₂ p q r hw h' =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply, gt, ge]
    simp only [← map_mul, ← map_sub]
    rw [StendhalAlgebra.braid_red_outer P lam (a := l₁.length + 1) (l₁ := none :: l₁) (hv hw)
      h' rfl,
      map_zero]

variable (P lam ν) in
/-- The section of the forgetful map modulo the first-red ideal. -/
def consFirstRed : TensorProductAlgebra P (lam ∘ Fin.succ) ν →ₐ[k]
    TensorProductAlgebra P lam ν ⧸ firstRedIdeal P lam ν :=
  TensorProductAlgebra.descend (StendhalAlgebra.lift (consGen (firstRedMk P lam ν))
    (consGen_rel fun _ _ _ h => firstRedMk_e_eq_zero (Or.inl h)))
    fun w ⟨i, l, h⟩ => by
      rw [StendhalAlgebra.e, StendhalAlgebra.lift_mk]
      exact firstRedMk_e_eq_zero (Or.inr (by show none :: w.1 = _; rw [h]))

/-- The section on the generators. -/
theorem consFirstRed_mk (g : Gen ν (ℓ + 1)) :
    consFirstRed P lam ν (ofStendhal P _ ν
        (StendhalAlgebra.mk P (lam ∘ Fin.succ) ν (FreeAlgebra.ι k g))) =
      consGen (firstRedMk P lam ν) g := by
  rw [consFirstRed, TensorProductAlgebra.descend_ofStendhal, StendhalAlgebra.lift_mk]

/-- The section inverts the forgetful map modulo the first-red ideal. -/
theorem consFirstRed_dropFirstRed (r : StendhalAlgebra P lam ν) :
    consFirstRed P lam ν (dropFirstRed P lam ν (ofStendhal P lam ν r)) =
      firstRedMk P lam ν r := by
  have h0 : ∀ (g : StendhalAlgebra P lam ν), (∀ w : Triple ν (ℓ + 1),
      firstRedMk P lam ν (g * StendhalAlgebra.e P lam (redCons w)) = 0) →
        firstRedMk P lam ν g = 0 := fun g hg => by
    rw [← mul_one g, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, h⟩
    · exact hg w'
    · rw [map_mul, firstRedMk_e_eq_zero (Or.inl h), mul_zero]
  induction r using StendhalAlgebra.induction with
  | algebraMap c => simp only [AlgHom.commutes]
  | e w =>
    rw [StendhalAlgebra.e, dropFirstRed_mk]
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, h⟩
    · rw [dropGen_redCons, TensorProductAlgebra.e, StendhalAlgebra.e, consFirstRed_mk]
      rfl
    · rw [dropGen_eq_zero h, map_zero]
      exact (firstRedMk_e_eq_zero (Or.inl h)).symm
  | x a =>
    rw [StendhalAlgebra.x, dropFirstRed_mk]
    rcases a with _ | a
    · rw [show dropGen P lam ν (.x 0) = 0 from rfl, map_zero]
      refine (h0 (StendhalAlgebra.x P lam ν 0) fun w => ?_).symm
      rw [StendhalAlgebra.x_red P lam (a := 0) (l₁ := []) (w := redCons w) (l₂ := w.1) rfl rfl,
        map_zero]
    · exact consFirstRed_mk (.x a)
  | tau a =>
    rw [StendhalAlgebra.tau, dropFirstRed_mk]
    rcases a with _ | a
    · rw [show dropGen P lam ν (.tau 0) = 0 from rfl, map_zero]
      refine (h0 (StendhalAlgebra.tau P lam ν 0) fun w => ?_).symm
      rcases hw : w.1 with _ | ⟨_ | i, l⟩
      · simpa [hw] using w.length_eq
      · rw [StendhalAlgebra.tau_red P lam (a := 0) (l₁ := []) (w := redCons w) (l₂ := l)
          (by show none :: w.1 = _; rw [hw]; rfl) rfl, map_zero]
      · rw [map_mul, firstRedMk_e_eq_zero (w := redCons w)
          (Or.inr (by show none :: w.1 = _; rw [hw])), mul_zero]
    · exact consFirstRed_mk (.tau a)
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]

/-- The forgetful map is onto. -/
theorem dropFirstRed_surjective : Function.Surjective (dropFirstRed P lam ν) := by
  intro y
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P _ y
  induction r using StendhalAlgebra.induction with
  | algebraMap c => exact ⟨algebraMap k _ c, by simp only [AlgHom.commutes]⟩
  | e w => exact ⟨_, (dropFirstRed_mk (.e (redCons w))).trans (dropGen_redCons w)⟩
  | x a => exact ⟨_, dropFirstRed_mk (.x (a + 1))⟩
  | tau a => exact ⟨_, dropFirstRed_mk (.tau (a + 1))⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩

/-- The kernel of the forgetful map. -/
theorem dropFirstRed_eq_zero_iff (y : TensorProductAlgebra P lam ν) :
    dropFirstRed P lam ν y = 0 ↔ y ∈ firstRedIdeal P lam ν := by
  refine ⟨fun h => ?_, fun hy => ?_⟩
  · obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
    have h1 := consFirstRed_dropFirstRed r
    rw [h, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1.symm
  · have hy' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1
      (TwoSidedIdeal.mem_asIdeal.1 hy)
    clear hy
    induction hy' using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨_, ⟨a, -, _, ⟨w, i, l, hw, rfl⟩, rfl⟩, b, -, rfl⟩ := hz
      have he : dropFirstRed P lam ν (TensorProductAlgebra.e P lam w) = 0 := by
        rw [TensorProductAlgebra.e, StendhalAlgebra.e, dropFirstRed_mk]
        rcases exists_dropGen_eq (P := P) (lam := lam) hw with h0 | ⟨-, w', hw', h0⟩
        · exact h0
        · rw [h0]
          exact TensorProductAlgebra.e_eq_zero_of_isViolated P _ ⟨i, l, hw'⟩
      rw [map_mul, map_mul, he, mul_zero, zero_mul]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]

variable (P) in
/-- **Every block with two red strands or more has a first-red inflation.** -/
theorem hasFirstRedInflations : HasFirstRedInflations P := fun lam ν =>
  ⟨dropFirstRed P lam ν, isFirstRedInflation_of_kernel _ dropFirstRed_surjective
    dropFirstRed_eq_zero_iff
    (fun w w' h => by
      obtain rfl : w = redCons w' := Triple.ext h
      exact (dropFirstRed_mk _).trans (dropGen_redCons w'))
    (fun a => dropFirstRed_mk (.x (a + 1))) fun a => dropFirstRed_mk (.tau (a + 1))⟩

end FloerLinks.Webster

end
