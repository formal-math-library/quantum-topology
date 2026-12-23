/-
Wenzl's relations of the Birman–Murakami–Wenzl algebra and his rules of the Markov trace.
-/
import Canon.Lemmas.BMW.MinusTraceComm

/-!
# Wenzl's relations and rules of the Markov trace

Wenzl presents the algebra `C_n(r, q)` by invertible `g i` and elements `e i` with four sets of
relations, for `q ^ 2 ≠ 1`.  They imply the longer list of `BWMAlgebra`, at the loop value
`x = 1 + (r - r⁻¹) / (q - q⁻¹)`.  His Markov trace on the union of the algebras is given by the
values of a product with the last generator; it is that of `BWMAlgebra.IsMarkovTrace`.

## Main statements

* `BWMAlgebra.isPresentedBy_wenzlRelations`: the algebra is presented by the four sets.
* `BWMAlgebra.isMarkovTrace_iff_wenzlRules`: the two descriptions of the Markov trace agree.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- Wenzl's relations (i) to (iv) for units `G i` and elements `E i` of an algebra: the braid
relations, `g - g⁻¹ = (q - q⁻¹) (1 - e)`, `g e = e g = r⁻¹ e`, and `e g' ^ (±1) e = r ^ (±1) e` for
neighbours. -/
structure WenzlRelations (r q : Rˣ) (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A) : Prop where
  braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → (G i : A) * G j * G i = G j * G i * G j
  comm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i
  skein : ∀ i, (G i : A) - ((G i)⁻¹ : Aˣ) = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (1 - E i)
  g_mul_e : ∀ i, (G i : A) * E i = ((r⁻¹ : Rˣ) : R) • E i
  e_mul_g : ∀ i, E i * (G i : A) = ((r⁻¹ : Rˣ) : R) • E i
  e_g_e : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → E i * (G j : A) * E i = (r : R) • E i
  e_gInv_e : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 →
    E i * ((G j)⁻¹ : Aˣ) * E i = ((r⁻¹ : Rˣ) : R) • E i

section Relations

variable {r q : Rˣ} {G : Fin (n - 1) → Aˣ} {E : Fin (n - 1) → A}

/-- The product of two neighbouring crossings exchanges them. -/
private theorem WenzlRelations.semiconj (h : WenzlRelations r q G E) {i j : Fin (n - 1)}
    (hij : Nat.dist i.val j.val = 1) : SemiconjBy ((G i : A) * G j) (G i) (G j) := by
  rw [SemiconjBy, ← mul_assoc]
  have hd : i.val + 1 = j.val ∨ j.val + 1 = i.val := by unfold Nat.dist at hij; omega
  exact hd.elim (h.braid i j) fun hd => (h.braid j i hd).symm

/-- Distant crossings commute, in either order. -/
private theorem WenzlRelations.comm_of_dist (h : WenzlRelations r q G E) {i j : Fin (n - 1)}
    (hij : 2 ≤ Nat.dist i.val j.val) : Commute (G i : A) (G j) := by
  have hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by unfold Nat.dist at hij; omega
  exact hd.elim (h.comm i j) fun hd => (h.comm j i hd).symm

/-- **Wenzl's relations are those of the algebra**: at the loop value of `r` and `q` they imply the
long list, and conversely. -/
theorem wenzlRelations_iff {δ : R} (hq : IsUnit ((q : R) - ((q⁻¹ : Rˣ) : R)))
    (hδ : ((q : R) - ((q⁻¹ : Rˣ) : R)) * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) :
    WenzlRelations r q G E ↔ Relations r δ (((q⁻¹ : Rˣ) : R) - q) G E := by
  have hr : ((r⁻¹ : Rˣ) : R) * r = 1 := r.inv_mul
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hq.exists_left_inv
    have hE : ∀ i, E i = 1 - c • ((G i : A) - ((G i)⁻¹ : Aˣ)) := fun i => by
      rw [h.skein, smul_smul, hc, one_smul, sub_sub_cancel]
    have hcr : c * ((r : R) - ((r⁻¹ : Rˣ) : R)) = δ - 1 := by
      rw [← hδ, ← mul_assoc, hc, one_mul]
    have hinv : ∀ i, E i * (((G i)⁻¹ : Aˣ) : A) = (r : R) • E i := fun i => by
      have h1 := congrArg (fun x => (r : R) • (x * (((G i)⁻¹ : Aˣ) : A))) (h.e_mul_g i)
      simp only [mul_assoc, Units.mul_inv, mul_one, smul_mul_assoc, smul_smul, one_smul] at h1
      exact h1.symm
    have hconj : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 →
        (G i : A) * G j * E i = E j * (G i * G j) := fun i j hij => by
      have hs := h.semiconj hij
      have hs' := hs.units_inv_right
      rw [hE i, hE j, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_sub,
        sub_mul, hs.eq, hs'.eq]
    have hcomm : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val → Commute (G i : A) (E j) :=
      fun i j hij => by
        rw [hE j]
        have hs := h.comm_of_dist hij
        exact (Commute.one_right _).sub_right ((hs.sub_right hs.units_inv_right).smul_right c)
    have hee : ∀ i, E i * E i = δ • E i := fun i => by
      nth_rewrite 2 [hE i]
      rw [mul_sub, mul_one, mul_smul_comm, mul_sub, h.e_mul_g, hinv]
      match_scalars
      linear_combination hcr
    refine ⟨hee, h.braid, h.comm, fun i j hij => (hcomm i j hij).eq, fun i j hij => ?_,
      fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_, h.g_mul_e, h.e_mul_g,
      h.e_g_e⟩
    · have hs := (hcomm j i (by unfold Nat.dist; omega)).symm
      rw [hE j]
      exact (Commute.one_right _).sub_right ((hs.sub_right hs.units_inv_right).smul_right c)
    · rw [hE j, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
        h.e_g_e i j hij, h.e_gInv_e i j hij, hee]
      match_scalars
      linear_combination -hcr
    · refine smul_left_cancel r⁻¹ ?_
      rw [Units.smul_def, Units.smul_def]
      calc ((r⁻¹ : Rˣ) : R) • ((G i : A) * G j * E i)
          = (G i : A) * G j * E i * ((G j)⁻¹ : Aˣ) * E i := by
            rw [← mul_smul_comm, ← h.e_gInv_e i j hij]
            simp only [mul_assoc]
        _ = ((r⁻¹ : Rˣ) : R) • (E j * E i) := by
            rw [hconj i j hij, ← mul_assoc, Units.mul_inv_cancel_right, mul_assoc, h.g_mul_e,
              mul_smul_comm]
    · refine smul_left_cancel r⁻¹ ?_
      rw [Units.smul_def, Units.smul_def]
      have hji : Nat.dist j.val i.val = 1 := by rw [Nat.dist_comm, hij]
      calc ((r⁻¹ : Rˣ) : R) • (E i * (G j : A) * G i)
          = E i * ((G j)⁻¹ : Aˣ) * (E i * (G j * G i)) := by
            rw [mul_assoc, ← smul_mul_assoc, ← h.e_gInv_e i j hij]
            simp only [mul_assoc]
        _ = ((r⁻¹ : Rˣ) : R) • (E i * E j) := by
            rw [← hconj j i hji, mul_assoc (G j : A), ← mul_assoc (E i * _),
              Units.inv_mul_cancel_right, ← mul_assoc, h.e_mul_g, smul_mul_assoc]
    · rw [h.skein]
      match_scalars <;> ring
  · intro h
    refine ⟨h.braid, h.g_comm, fun i => ?_, h.g_mul_e, h.e_mul_g, h.e_g_e, fun i j hij => ?_⟩
    · rw [h.skein]
      match_scalars <;> ring
    · have h1 : (((G j)⁻¹ : Aˣ) : A) = G j - (((q⁻¹ : Rˣ) : R) - q) • (E j - 1) := by
        rw [← h.skein, sub_sub_cancel]
      rw [h1, mul_sub, sub_mul, h.e_g_e i j hij, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
        h.e_e_e i j hij, mul_one, h.e_mul_e]
      match_scalars
      linear_combination -hδ

end Relations

section Field

variable {K : Type*} [Field K] {r q : Kˣ}

private theorem sub_inv_ne_zero (hq : (q : K) ^ 2 ≠ 1) : (q : K) - (q : K)⁻¹ ≠ 0 := fun h => by
  apply hq
  rw [pow_two, ← mul_inv_cancel₀ q.ne_zero, ← sub_eq_zero.1 h]

private theorem sub_mul_loopValue_sub_one (hq : (q : K) ^ 2 ≠ 1) :
    ((q : K) - (q : K)⁻¹) * (loopValue (r : K) q - 1) = r - (r : K)⁻¹ := by
  rw [loopValue, add_sub_cancel_right, mul_div_cancel₀ _ (sub_inv_ne_zero hq)]

/-- Over a field, for `q ^ 2 ≠ 1`, Wenzl's relations are those of the algebra at his loop value
`x = 1 + (r - r⁻¹) / (q - q⁻¹)`. -/
theorem wenzlRelations_iff_relations (hq : (q : K) ^ 2 ≠ 1) {B : Type*} [Ring B] [Algebra K B]
    {G : Fin (n - 1) → Bˣ} {E : Fin (n - 1) → B} :
    WenzlRelations r q G E ↔ Relations r (loopValue (r : K) q) ((q : K)⁻¹ - q) G E := by
  have h0 := sub_inv_ne_zero hq
  have h1 := sub_mul_loopValue_sub_one (r := r) hq
  rw [← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val] at h1
  rw [← Units.val_inv_eq_inv_val] at h0 ⊢
  exact wenzlRelations_iff h0.isUnit h1

/-- **Wenzl's presentation.**  For `q ^ 2 ≠ 1` the algebra `C_n(r, q)` is presented by the four sets
of relations: its generators satisfy them, and units and elements of an algebra that do are the
images of the generators under exactly one algebra map. -/
theorem isPresentedBy_wenzlRelations (hq : (q : K) ^ 2 ≠ 1) (n : ℕ) :
    WenzlRelations r q (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n := n)) (e _ _ _) ∧
      ∀ (B : Type*) [Ring B] [Algebra K B] (G : Fin (n - 1) → Bˣ) (E : Fin (n - 1) → B),
        WenzlRelations r q G E →
          ∃! φ : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₐ[K] B,
            (∀ i, φ (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
              BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) = G i) ∧
            ∀ i, φ (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) = E i := by
  refine ⟨(wenzlRelations_iff_relations hq).2 (relations _ _ _), fun B _ _ G E h => ?_⟩
  have h' := (wenzlRelations_iff_relations hq).1 h
  exact ⟨lift h', ⟨lift_g h', lift_e h'⟩, fun φ hφ => algHom_ext
    (fun i => (hφ.1 i).trans (lift_g h' i).symm) fun i => (hφ.2 i).trans (lift_e h' i).symm⟩

/-- **Wenzl's rules of the Markov trace.**  For `q ^ 2 ≠ 1` and `x ≠ 0` a family of linear forms is
the Markov trace just when it is a trace on the union of the algebras, with value `1` at `1`, and
for `a` in `C_n` the value at `a e_n` is `x⁻¹ tr a` and that at `a g_n ^ (±1)` is
`r ^ (±1) x⁻¹ tr a`. -/
theorem isMarkovTrace_iff_wenzlRules (hq : (q : K) ^ 2 ≠ 1) (hx : loopValue (r : K) q ≠ 0)
    (tr : ∀ n : ℕ, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K) :
    IsMarkovTrace r q tr ↔
      (∀ n, tr n 1 = 1) ∧ (∀ n a b, tr n (a * b) = tr n (b * a)) ∧
      (∀ n a, tr (n + 1) (ι a) = tr n a) ∧
      ∀ n a, tr (n + 2) (ι a * eLast _ _ _ n) = (loopValue (r : K) q)⁻¹ * tr (n + 1) a ∧
        tr (n + 2) (ι a * gLast _ _ _ n) = r * (loopValue (r : K) q)⁻¹ * tr (n + 1) a ∧
        tr (n + 2) (ι a * gLastInv _ _ _ n) =
          (r : K)⁻¹ * (loopValue (r : K) q)⁻¹ * tr (n + 1) a := by
  constructor
  · intro h
    have hm := markovRules_of_rules h.map_one h.map_g h.map_e h.map_mul_mul
    refine ⟨h.map_one, h.map_mul_comm, fun n a => ?_, fun n a => ⟨?_, ?_, ?_⟩⟩
    · cases n with
      | zero =>
        obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one r (loopValue (r : K) q)
          ((q : K)⁻¹ - q) zero_le_one a
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          map_smul, map_smul, h.map_one, h.map_one]
      | succ n => exact hm.tr_incl n a
    · rw [hm.tr_incl_mul_e]; ring
    · rw [hm.tr_incl_mul_g]; ring
    · have h2 := hm.tr_mul_gInv_mul n a 1
      rw [map_one, mul_one, mul_one] at h2
      have h3 := sub_mul_loopValue_sub_one (r := r) hq
      rw [h2, div_eq_mul_inv, one_div]
      linear_combination tr (n + 1) a * (((q : K) - (q : K)⁻¹) * inv_mul_cancel₀ hx -
        (loopValue (r : K) q)⁻¹ * h3)
  · rintro ⟨h1, hc, hi, hl⟩
    have key : ∀ (c : K) (x : ∀ n, Fin (n - 1) →
        BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n),
        (∀ n (i : Fin (n + 1 - 1)), ι (x (n + 1) i) = x (n + 2) (Fin.castSucc i)) →
        (∀ n, tr (n + 2) (x (n + 2) (Fin.last n)) = c) → ∀ n i, tr n (x n i) = c := by
      intro c x hx hc n
      induction n with
      | zero => exact fun i => i.elim0
      | succ n ih =>
        cases n with
        | zero => exact fun i => i.elim0
        | succ n =>
          intro i
          induction i using Fin.lastCases with
          | last => exact hc n
          | cast i => rw [← hx, hi]; exact ih i
    refine ⟨hc, h1, key _ (fun n i => (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i).val)
        (fun n i => incl_g ..) fun n => ?_,
      key _ (fun n i => e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) (fun n i => incl_e ..)
        fun n => ?_, fun n A B χ hχ => ?_⟩
    · have h2 := (hl n 1).2.1
      rwa [map_one, one_mul, h1, mul_one, ← div_eq_mul_inv] at h2
    · have h2 := (hl n 1).1
      rw [map_one, one_mul, h1, mul_one] at h2
      rw [one_div]
      exact h2
    · have h2 : ∀ c : K, (∀ a, tr (n + 2) (ι a * χ) = c * tr (n + 1) a) →
          tr (n + 2) (ι A * χ * ι B) = tr (n + 1) (A * B) * tr (n + 2) χ := fun c hχ => by
        have h3 := hχ 1
        rw [map_one, one_mul, h1, mul_one] at h3
        rw [hc, ← mul_assoc, ← map_mul, hχ, h3, hc _ B A, mul_comm]
      rcases hχ with rfl | rfl | rfl
      · exact h2 _ fun a => (hl n a).2.1
      · exact h2 _ fun a => (hl n a).1
      · exact h2 1 fun a => by rw [mul_one, hi, one_mul]

end Field

end BWMAlgebra
