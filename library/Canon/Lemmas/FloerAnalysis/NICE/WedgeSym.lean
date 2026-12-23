/-
The symmetric products of a wedge of circles and the skeleta of a torus.
-/
import Canon.Lemmas.FloerAnalysis.NICE.TorusSkeleton
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The symmetric product of a wedge of circles

The wedge of `n` circles is the `1`-skeleton of the torus `(S¹)ⁿ`.  The products of the `d`
entries of an unordered tuple in the wedge give a point of the `d`-skeleton, and this map has a
homotopy left inverse: in every coordinate the polynomial with the entries as roots is moved
linearly to the one with the same constant term and at most one root other than one.  The
multiplicity of the root one cannot drop on the way, so the roots still form an unordered tuple
of the wedge, taken now in the annuli of the nonzero complex numbers, from where it is pushed
back radially.

## Main results

* `FloerAnalysis.exists_wedge_sym_leftInverse`: the product map from `Sym^d` of the wedge to the
  skeleton and its homotopy left inverse.
* `FloerAnalysis.nullhomotopic_wedge_sym`: the maps of the two-sphere into `Sym^d` of the wedge
  of `n` circles are null-homotopic when `3 ≤ d` or `n ≤ d`.
-/

open Set Metric Topology Polynomial
open scoped unitInterval

noncomputable section

namespace FloerAnalysis

variable {n d : ℕ}

/-- A product of factors close to one is close to one. -/
private theorem norm_prod_one_add_sub_one_le {M : Multiset ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ M, ‖x‖ ≤ ε) :
    ‖(M.map fun x => 1 + x).prod - 1‖ ≤ (1 + ε) ^ Multiset.card M - 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    set p := (s.map fun x => 1 + x).prod
    have hp : ‖p‖ ≤ (1 + ε) ^ Multiset.card s := by
      linarith [norm_le_norm_add_norm_sub' p 1, norm_one (α := ℂ)]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    calc ‖(1 + a) * p - 1‖ = ‖(p - 1) + a * p‖ := by ring_nf
      _ ≤ ‖p - 1‖ + ‖a‖ * ‖p‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ((1 + ε) ^ Multiset.card s - 1) + ε * (1 + ε) ^ Multiset.card s :=
        add_le_add hs (mul_le_mul ha hp (norm_nonneg _) hε)
      _ = _ := by ring

/-- The factors are within half of the distance to zero for a small enough modulus. -/
private theorem one_add_pow_lt_two {ε : ℝ} (hε : 0 ≤ ε) (h : ε < ((2 : ℝ) ^ d)⁻¹) :
    (1 + ε) ^ d < 2 := by
  have key : ∀ k ≤ d, (1 + ε) ^ k ≤ 1 + (2 ^ k - 1) * ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 : ε ≤ 1 :=
        h.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
      have := mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith : (0 : ℝ) ≤ 1 + ε)
      rw [← pow_succ] at this
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 hε), pow_succ (2 : ℝ) k]
  have hd : (2 : ℝ) ^ d * ε < 1 := by
    rwa [← lt_inv_mul_iff₀ (by positivity), mul_one]
  nlinarith [key d le_rfl]

/-- A root of a mean of two monic products of `d` factors with roots of modulus one and equal
constant terms has modulus between `2⁻ᵈ` and `2ᵈ`. -/
private theorem root_mem_annulus {A B : Multiset ℂ} (hA : Multiset.card A = d)
    (hB : Multiset.card B = d) (hA₁ : ∀ x ∈ A, ‖x‖ = 1) (hB₁ : ∀ x ∈ B, ‖x‖ = 1)
    (hAB : A.prod = B.prod) {t : ℝ} (ht : t ∈ I) {z : ℂ}
    (hz : (1 - t : ℂ) * (A.map fun x => z - x).prod + t * (B.map fun x => z - x).prod = 0) :
    ((2 : ℝ) ^ d)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ^ d := by
  have key : ∀ (c : ℂ) (u : ℂ → ℂ) (ε : ℝ), c ≠ 0 → 0 ≤ ε → ε < ((2 : ℝ) ^ d)⁻¹ →
      (∀ x ∈ A + B, ‖u x‖ ≤ ε) → (A.map fun x => z - x).prod = c * (A.map fun x => 1 + u x).prod →
      (B.map fun x => z - x).prod ≠ c * (B.map fun x => 1 + u x).prod := by
    intro c u ε hc hε hε' hu eA eB
    have bound : ∀ M : Multiset ℂ, Multiset.card M = d → (∀ x ∈ M, ‖u x‖ ≤ ε) →
        ‖(M.map fun x => 1 + u x).prod - 1‖ < 1 := fun M hM hM' => by
      have := norm_prod_one_add_sub_one_le (M := M.map u) hε fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        exact hM' x hx
      rw [Multiset.map_map, Multiset.card_map, hM] at this
      exact this.trans_lt (by linarith [one_add_pow_lt_two hε hε'])
    have bA := bound A hA fun x hx => hu x (Multiset.mem_add.2 (.inl hx))
    have bB := bound B hB fun x hx => hu x (Multiset.mem_add.2 (.inr hx))
    rw [eA, eB] at hz
    have h0 : (1 - t : ℂ) * ((A.map fun x => 1 + u x).prod - 1)
        + t * ((B.map fun x => 1 + u x).prod - 1) = -1 :=
      mul_left_cancel₀ hc (by linear_combination hz)
    have := congrArg norm h0
    rw [norm_neg, norm_one] at this
    refine absurd this (ne_of_lt ((norm_add_le _ _).trans_lt ?_))
    rw [norm_mul, norm_mul, show (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (sub_nonneg.2 ht.2), Complex.norm_of_nonneg ht.1]
    exact convex_Iio (1 : ℝ) bA bB (sub_nonneg.2 ht.2) ht.1 (by ring)
  constructor <;> by_contra hlt <;> rw [not_le] at hlt
  · -- near the origin every factor is close to its constant term
    have e : ∀ M : Multiset ℂ, (∀ x ∈ M, ‖x‖ = 1) → (M.map fun x => z - x).prod
        = (-1) ^ Multiset.card M * M.prod * (M.map fun x => 1 + -(z / x)).prod := fun M hM => by
      conv_rhs => rw [show M.prod = (M.map fun x => x).prod by simp]
      rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul,
        ← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x hx => ?_)
      have : x ≠ 0 := fun h => by simpa [h] using hM x hx
      field_simp
      ring
    have hc : (-1 : ℂ) ^ d * A.prod ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Multiset.prod_ne_zero fun h => ?_)
      simpa using hA₁ 0 h
    refine key _ (fun x => -(z / x)) ‖z‖ hc (norm_nonneg _) hlt (fun x hx => ?_) (by
      rw [e A hA₁, hA]) (by rw [e B hB₁, hB, hAB])
    rw [norm_neg, norm_div, (Multiset.mem_add.1 hx).elim (hA₁ x) (hB₁ x), div_one]
  · -- far out every factor is close to the variable
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((by positivity : (0 : ℝ) ≤ 2 ^ d).trans_lt hlt)
    have e : ∀ M : Multiset ℂ, (M.map fun x => z - x).prod
        = z ^ Multiset.card M * (M.map fun x => 1 + -(x / z)).prod := fun M => by
      rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
      field_simp
      ring
    refine key _ (fun x => -(x / z)) ‖z‖⁻¹ (pow_ne_zero d hz0) (by positivity)
      (inv_strictAnti₀ (by positivity) hlt) (fun x hx => ?_) (by rw [e A, hA]) (by rw [e B, hB])
    rw [norm_neg, norm_div, (Multiset.mem_add.1 hx).elim (hA₁ x) (hB₁ x), one_div]

/-- The wedge of the annuli of radii `R⁻¹` and `R` at one. -/
private def annulusWedge (n : ℕ) (R : ℝ) : Set (Fin n → ℂ) :=
  {z | (∀ i, R⁻¹ ≤ ‖z i‖ ∧ ‖z i‖ ≤ R) ∧ {i | z i ≠ 1}.ncard ≤ 1}

private theorem isCompact_annulusWedge (R : ℝ) : IsCompact (annulusWedge n R) := by
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ?_ fun z hz i _ => mem_closedBall_zero_iff.2 (hz.1 i).2
  have : annulusWedge n R = (⋂ i, {z | R⁻¹ ≤ ‖z i‖} ∩ {z | ‖z i‖ ≤ R}) ∩
      ⋂ (i) (j) (_ : i ≠ j), {z | z i = 1} ∪ {z | z j = 1} := by
    ext z
    simp only [annulusWedge, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
      ncard_le_one_iff (toFinite {i : Fin n | z i ≠ 1})]
    constructor
    · exact fun h => ⟨h.1, fun i j hij => or_iff_not_imp_left.2 fun hi => by_contra fun hj =>
        hij (h.2 hi hj)⟩
    · exact fun h => ⟨h.1, fun {i j} hi hj => by_contra fun hij => (h.2 i j hij).elim hi hj⟩
  rw [this]
  exact (isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter <| isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)

/-- The polynomial functions of the coordinates of an unordered tuple. -/
private def polys {X : Type*} [TopologicalSpace X] (x : X → Fin n → ℂ)
    (s : SymmetricProductSpace X d) (i : Fin n) (w : ℂ) : ℂ :=
  ((SymmetricProductSpace.points s).map fun p => w - x p i).prod

private theorem continuous_polys {X : Type*} [TopologicalSpace X] {x : X → Fin n → ℂ}
    (hx : Continuous x) : Continuous (polys x : SymmetricProductSpace X d → _) := by
  refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2
    (continuous_pi fun i => continuous_pi fun w => ?_)
  simp only [Function.comp_apply, polys, SymmetricProductSpace.points_mk, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  fun_prop

/-- An unordered tuple of a wedge is determined by the tuples of its coordinates. -/
private theorem wedge_ext {M N : Multiset (Fin n → ℂ)} (hc : Multiset.card M = Multiset.card N)
    (hM : ∀ x ∈ M, {i | x i ≠ 1}.ncard ≤ 1) (hN : ∀ x ∈ N, {i | x i ≠ 1}.ncard ≤ 1)
    (h : ∀ i, M.map (fun x => x i) = N.map fun x => x i) : M = N := by
  classical
  have key : ∀ P : Multiset (Fin n → ℂ), (∀ x ∈ P, {i | x i ≠ 1}.ncard ≤ 1) →
      ∀ (x : Fin n → ℂ) i, x i ≠ 1 → {j | x j ≠ 1}.ncard ≤ 1 →
        P.count x = (P.map fun y => y i).count (x i) := by
    intro P hP x i hi hx1
    rw [Multiset.count_map, Multiset.count, Multiset.countP_eq_card_filter]
    refine congrArg Multiset.card (Multiset.filter_congr fun y hy => ⟨fun e => by rw [e],
      fun e => funext fun j => ?_⟩)
    by_cases hj : j = i
    · rw [hj, e]
    have h1 : ∀ v : Fin n → ℂ, {k | v k ≠ 1}.ncard ≤ 1 → v i ≠ 1 → v j = 1 := fun v hv hvi =>
      by_contra fun hvj => hj ((ncard_le_one_iff (toFinite _)).1 hv hvj hvi)
    rw [h1 x hx1 hi, h1 y (hP y hy) (e ▸ hi)]
  have hne : ∀ x, x ≠ (fun _ => 1) → M.count x = N.count x := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    by_cases hw : {j | x j ≠ 1}.ncard ≤ 1
    · rw [key M hM x i hi hw, key N hN x i hi hw, h i]
    · rw [Multiset.count_eq_zero.2 fun hm => hw (hM x hm),
        Multiset.count_eq_zero.2 fun hm => hw (hN x hm)]
  have hf : M.filter (· ≠ fun _ => 1) = N.filter (· ≠ fun _ => 1) := Multiset.ext.2 fun x => by
    by_cases hx : x = fun _ => 1
    · simp [hx]
    · simp [hx, hne x hx]
  refine Multiset.ext.2 fun x => ?_
  by_cases hx : x = fun _ => 1
  · subst hx
    have e : ∀ P : Multiset (Fin n → ℂ), Multiset.card P =
        P.count (fun _ => 1) + Multiset.card (P.filter (· ≠ fun _ => 1)) := fun P => by
      rw [Multiset.count, Multiset.countP_eq_card_filter, ← Multiset.card_add]
      simp only [eq_comm (a := fun _ => (1 : ℂ)), ne_eq, Multiset.filter_add_not]
    have := e M
    rw [hf, hc, e N] at this
    omega
  · exact hne x hx

private theorem polys_injective {R : ℝ} :
    Function.Injective (polys (fun p : annulusWedge n R => p.1) :
      SymmetricProductSpace (annulusWedge n R) d → _) := by
  intro s s' h
  refine SymmetricProductSpace.ext (Multiset.map_injective Subtype.val_injective
    (wedge_ext (by simp [SymmetricProductSpace.card_points]) ?_ ?_ fun i => ?_))
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact y.2.2
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact y.2.2
  · have e : ∀ M : Multiset ℂ, (M.map fun a => X - C a).prod.roots = M :=
      roots_multiset_prod_X_sub_C
    rw [Multiset.map_map, Multiset.map_map, ← e ((SymmetricProductSpace.points s).map _),
      ← e ((SymmetricProductSpace.points s').map _)]
    refine congrArg Polynomial.roots (Polynomial.funext fun w => ?_)
    simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    exact congrFun (congrFun h i) w

/-- The mean at `t` of the polynomial functions of unordered tuples on the circle and of the
polynomial functions with the same constant terms and the root one otherwise. -/
private def target (t : ℝ) (P : Fin n → ℂ → ℂ) (m : Fin n → Circle) (i : Fin n) (w : ℂ) : ℂ :=
  (1 - t : ℂ) * P i w + t * ((w - 1) ^ (d - 1) * (w - m i))

open Classical in
/-- The mean is the polynomial function of an unordered tuple of the wedge of annuli. -/
private theorem exists_polys_eq (hd : 0 < d) {t : ℝ} (ht : t ∈ I) (A : Fin n → Multiset Circle)
    (hA : ∀ i, Multiset.card (A i) = d)
    (hsum : ∑ i, (A i).countP (· ≠ 1) ≤ d) :
    ∃ y : SymmetricProductSpace (annulusWedge n (2 ^ d)) d,
      polys (fun p : annulusWedge n (2 ^ d) => p.1) y =
        target (d := d) t (fun i w => ((A i).map fun a : Circle => w - a).prod)
          fun i => (A i).prod := by
  classical
  set c : Fin n → ℕ := fun i => (A i).countP (· ≠ 1)
  set P : Fin n → ℂ[X] := fun i => ((A i).map fun a : Circle => X - C (a : ℂ)).prod with hPdef
  set Q : Fin n → ℂ[X] := fun i => C (1 - t : ℂ) * P i
    + C (t : ℂ) * ((X - C 1) ^ (d - 1) * (X - C (((A i).prod : Circle) : ℂ)))
  have hPm : ∀ i, (P i).Monic ∧ (P i).natDegree = d := fun i => by
    refine ⟨monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C _, ?_⟩
    rw [hPdef, natDegree_multiset_prod_of_monic _ (by
      simp only [Multiset.mem_map, forall_exists_index, and_imp]
      rintro _ a - rfl
      exact monic_X_sub_C _)]
    simp [Multiset.map_map, hA]
  have hBm : ∀ m : ℂ, ((X - C 1) ^ (d - 1) * (X - C m) : ℂ[X]).Monic ∧
      ((X - C 1) ^ (d - 1) * (X - C m) : ℂ[X]).natDegree = d := fun m => by
    refine ⟨((monic_X_sub_C _).pow _).mul (monic_X_sub_C _), ?_⟩
    rw [((monic_X_sub_C _).pow _).natDegree_mul (monic_X_sub_C _), natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hQm : ∀ i, (Q i).Monic ∧ (Q i).natDegree = d := fun i => by
    have hle : (Q i).natDegree ≤ d := (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (hPm i).2.le) ((natDegree_C_mul_le _ _).trans (hBm _).2.le))
    have hco : (Q i).coeff d = 1 := by
      have h1 := (hPm i).1.coeff_natDegree
      have h2 := (hBm (((A i).prod : Circle) : ℂ)).1.coeff_natDegree
      rw [(hPm i).2] at h1
      rw [(hBm _).2] at h2
      rw [coeff_add, coeff_C_mul, coeff_C_mul, h1, h2]
      ring
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one d hle hco,
      le_antisymm hle (le_natDegree_of_ne_zero (by rw [hco]; exact one_ne_zero))⟩
  set r : Fin n → Multiset ℂ := fun i => (Q i).roots
  have hr : ∀ i, Multiset.card (r i) = d := fun i => by
    rw [← (IsAlgClosed.splits (Q i)).natDegree_eq_card_roots, (hQm i).2]
  have hc : ∀ i, (r i).countP (· ≠ 1) ≤ c i := fun i => by
    have hdvd₁ : (X - C 1) ^ (d - c i) ∣ P i := by
      have h := Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
        (f := fun a : Circle => X - C (a : ℂ)) (Multiset.filter_le (· = 1) (A i)))
      rw [Multiset.filter_eq' (A i) 1, Multiset.map_replicate, Multiset.prod_replicate] at h
      convert h using 2
      · simp
      · rw [← hA i, Multiset.card_eq_countP_add_countP (· = 1) (A i), Multiset.count]
        simp only [eq_comm (a := (1 : Circle)), c, ne_eq]
        omega
    have hdvd₂ : (X - C 1) ^ (d - c i) ∣
        ((X - C 1) ^ (d - 1) * (X - C (((A i).prod : Circle) : ℂ))) := by
      rcases Nat.eq_zero_or_pos (c i) with h0 | h0
      · have : (A i).prod = 1 := Multiset.prod_eq_one fun a ha =>
          not_not.1 (Multiset.countP_eq_zero.1 h0 a ha)
        rw [this, h0, Nat.sub_zero, Circle.coe_one, ← pow_succ, Nat.sub_add_cancel hd]
      · exact (pow_dvd_pow _ (by omega)).mul_right _
    have hle := (le_rootMultiplicity_iff (hQm i).1.ne_zero).2
      (dvd_add (hdvd₁.mul_left (C (1 - t : ℂ))) (hdvd₂.mul_left (C (t : ℂ))))
    rw [← count_roots, Multiset.count] at hle
    have := Multiset.card_eq_countP_add_countP (1 = ·) (r i)
    rw [hr i] at this
    simp only [r, ne_eq, eq_comm (a := (1 : ℂ))] at this hle ⊢
    omega
  have hann : ∀ i, ∀ z ∈ r i, ((2 : ℝ) ^ d)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ^ d := fun i z hz => by
    refine root_mem_annulus (A := (A i).map fun a : Circle => (a : ℂ))
      (B := (((A i).prod : Circle) : ℂ) ::ₘ Multiset.replicate (d - 1) 1) (by simp [hA])
      (by simp; omega) (fun x hx => ?_) (fun x hx => ?_) ?_ ht ?_
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Circle.norm_coe a
    · rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact Circle.norm_coe _
      · rw [Multiset.eq_of_mem_replicate hx, norm_one]
    · simp only [Multiset.prod_cons, Multiset.prod_replicate, one_pow, mul_one]
      exact (map_multiset_prod Circle.coeHom (A i)).symm
    have := (mem_roots'.1 hz).2
    simp only [IsRoot, Q, hPdef, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      eval_multiset_prod, Multiset.map_map, Function.comp_def] at this
    simp only [Multiset.map_map, Function.comp_def, Multiset.map_cons, Multiset.map_replicate,
      Multiset.prod_cons, Multiset.prod_replicate]
    linear_combination this
  -- the roots other than one, each on its axis
  set one : Fin n → ℂ := fun _ => 1
  set M₀ : Multiset (Fin n → ℂ) :=
    ∑ i, ((r i).filter (· ≠ 1)).map fun z => Function.update one i z
  set M := M₀ + Multiset.replicate (d - Multiset.card M₀) one
  have hM₀ : Multiset.card M₀ ≤ d := by
    simp only [M₀, Multiset.card_sum, Multiset.card_map]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
    rw [← Multiset.countP_eq_card_filter]
    exact hc i
  have hMmem : ∀ x ∈ M, x ∈ annulusWedge n (2 ^ d) := by
    intro x hx
    have hone : ((2 : ℝ) ^ d)⁻¹ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 2 ^ d := by
      simp [one_le_pow₀, inv_le_one_of_one_le₀]
    rcases Multiset.mem_add.1 hx with hx | hx
    · obtain ⟨i, -, hx⟩ := Multiset.mem_sum.1 hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      refine ⟨fun j => ?_, (ncard_le_ncard (t := {i}) (fun j hj => ?_) (toFinite _)).trans_eq
        (ncard_singleton i)⟩
      · rcases eq_or_ne j i with rfl | hj
        · simpa using hann j z (Multiset.mem_filter.1 hz).1
        · simpa [hj, one] using hone
      · by_contra hji
        exact hj (by simp [show j ≠ i from hji, one])
    · rw [Multiset.eq_of_mem_replicate hx]
      exact ⟨fun _ => hone, by simp [one]⟩
  have hMc : Multiset.card M = d := by simp [M]; omega
  refine ⟨⟨M.pmap Subtype.mk hMmem, by simp [hMc]⟩, funext fun i => funext fun w => ?_⟩
  have hMi : M.map (fun x => x i) = r i := by
    refine Multiset.ext.2 fun z => ?_
    have e0 : ∀ (a : ℂ), a ≠ 1 → (M.map fun x => x i).count a = (r i).count a := fun a ha => by
      rw [Multiset.map_add, Multiset.count_add, Multiset.map_replicate, Multiset.count_replicate,
        if_neg ha.symm, add_zero, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.count_sum',
        Finset.sum_eq_single i]
      · simp [Multiset.map_map, ha]
      · exact fun j _ hj => Multiset.count_eq_zero.2 fun hm => by
          simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map] at hm
          obtain ⟨v, -, hv⟩ := Multiset.mem_map.1 hm
          simp [hj.symm, one, ha.symm] at hv
      · simp
    by_cases hz : z = 1
    · subst hz
      have hf : (M.map fun x => x i).filter (· ≠ 1) = (r i).filter (· ≠ 1) :=
        Multiset.ext.2 fun a => by
          by_cases ha : a = 1
          · simp [ha]
          · simp [Multiset.count_filter_of_pos, ha, e0 a ha]
      have e : ∀ N : Multiset ℂ,
          Multiset.card N = N.count 1 + Multiset.card (N.filter (· ≠ 1)) := fun N => by
        rw [Multiset.count, Multiset.countP_eq_card_filter, ← Multiset.card_add]
        simp only [eq_comm (a := (1 : ℂ)), ne_eq, Multiset.filter_add_not]
      have := e (M.map fun x => x i)
      rw [hf, Multiset.card_map, hMc, ← hr i, e (r i)] at this
      omega
    · exact e0 z hz
  show ((M.pmap Subtype.mk hMmem).map fun p => w - p.1 i).prod = _
  rw [Multiset.map_pmap]
  change (Multiset.pmap (fun a _ => w - a i) M hMmem).prod = _
  rw [Multiset.pmap_eq_map]
  have hev := congrArg (Polynomial.eval w)
    ((IsAlgClosed.splits (Q i)).eq_prod_roots_of_monic (hQm i).1)
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
    Q, hPdef, eval_add, eval_mul, eval_pow] at hev
  rw [target, hev, show (fun x : Fin n → ℂ => w - x i) = (fun z => w - z) ∘ fun x => x i from rfl,
    ← Multiset.map_map, hMi]

/-- The products of the entries and their homotopy left inverse. -/
theorem exists_wedge_sym_leftInverse (n : ℕ) (hd : 0 < d) :
    ∃ (μ : C(SymmetricProductSpace (torusSkeleton n 1) d, torusSkeleton n d))
      (G : C(torusSkeleton n d, SymmetricProductSpace (torusSkeleton n 1) d)),
      (G.comp μ).Homotopic (ContinuousMap.id _) := by
  classical
  let Y := SymmetricProductSpace (annulusWedge n (2 ^ d)) d
  have : CompactSpace (annulusWedge n ((2 : ℝ) ^ d)) :=
    isCompact_iff_compactSpace.1 (isCompact_annulusWedge _)
  have : CompactSpace Y := SymmetricProductSpace.isQuotientMap_mk.surjective.compactSpace
    SymmetricProductSpace.mk.continuous
  let Ψ : Y → Fin n → ℂ → ℂ := polys fun p => p.1
  have hΨ : IsClosedEmbedding Ψ :=
    (continuous_polys continuous_subtype_val).isClosedEmbedding polys_injective
  -- the products
  let μ₀ : SymmetricProductSpace (torusSkeleton n 1) d → Fin n → Circle := fun s i =>
    ((SymmetricProductSpace.points s).map fun a : torusSkeleton n 1 => (a : Fin n → Circle) i).prod
  have hμ₀ : Continuous μ₀ := by
    refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 (continuous_pi fun i => ?_)
    simp only [Function.comp_apply, μ₀, SymmetricProductSpace.points_mk, Multiset.map_coe,
      Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    exact continuous_finsetProd _ fun k _ =>
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_apply k))
  have hcount : ∀ M : Multiset (torusSkeleton n 1),
      ∑ i, (M.map fun a : torusSkeleton n 1 => (a : Fin n → Circle) i).countP (· ≠ 1) ≤ Multiset.card M := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.countP_cons, Finset.sum_add_distrib,
        Finset.sum_boole, Nat.cast_id, Multiset.card_cons]
      refine add_le_add ih (le_of_eq_of_le ?_ a.2)
      rw [← ncard_coe_finset]
      simp
  have hμ : ∀ s, μ₀ s ∈ torusSkeleton n d := fun s => by
    refine le_trans ?_ ((hcount _).trans_eq (SymmetricProductSpace.card_points s))
    rw [← Finset.coe_filter_univ, ncard_coe_finset, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · refine Multiset.countP_pos.2 ?_
      by_contra hno
      exact h (Multiset.prod_eq_one fun x hx => by_contra fun hx1 => hno ⟨x, hx, hx1⟩)
    · exact Nat.zero_le _
  -- the paths
  let T₁ : I × SymmetricProductSpace (torusSkeleton n 1) d → Fin n → ℂ → ℂ := fun q =>
    target (d := d) q.1
      (polys (fun (a : torusSkeleton n 1) i => ((a : Fin n → Circle) i : ℂ)) q.2) (μ₀ q.2)
  have hT₁ : ∀ q, ∃ y, Ψ y = T₁ q := fun q => by
    obtain ⟨y, hy⟩ := exists_polys_eq hd q.1.2
      (fun i => (SymmetricProductSpace.points q.2).map fun a : torusSkeleton n 1 => (a : Fin n → Circle) i)
      (fun i => by simp [SymmetricProductSpace.card_points])
      ((hcount _).trans_eq (SymmetricProductSpace.card_points q.2))
    refine ⟨y, hy.trans ?_⟩
    simp only [T₁, μ₀, Multiset.map_map, Function.comp_def]
    rfl
  have hT₂ : ∀ a : torusSkeleton n d, ∃ y, Ψ y =
      target (d := d) 1 0 (fun i => (a : Fin n → Circle) i) := fun a => by
    obtain ⟨y, hy⟩ := exists_polys_eq hd (by simp : (1 : ℝ) ∈ I)
      (fun i => (a : Fin n → Circle) i ::ₘ Multiset.replicate (d - 1) 1)
      (fun i => by simp; omega) (by
        refine le_of_eq_of_le ?_ a.2
        rw [← Finset.coe_filter_univ, ncard_coe_finset, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Multiset.countP_cons, Multiset.countP_eq_zero, Multiset.mem_replicate])
    refine ⟨y, hy.trans ?_⟩
    funext i w
    simp [target]
  choose H hH using hT₁
  choose G hG using hT₂
  have hHc : Continuous H := by
    refine hΨ.isInducing.continuous_iff.2 ?_
    rw [show Ψ ∘ H = T₁ from funext hH]
    have hP : Continuous
        (polys fun (a : torusSkeleton n 1) i => ((a : Fin n → Circle) i : ℂ) :
          SymmetricProductSpace (torusSkeleton n 1) d → _) :=
      continuous_polys <| continuous_pi fun i =>
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    refine continuous_pi fun i => continuous_pi fun w => ?_
    simp only [T₁, target]
    fun_prop
  have hGc : Continuous G := by
    refine hΨ.isInducing.continuous_iff.2 ?_
    rw [show Ψ ∘ G = _ from funext hG]
    refine continuous_pi fun i => continuous_pi fun w => ?_
    have : Continuous fun a : torusSkeleton n d => (((a : Fin n → Circle) i : Circle) : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    simp only [target]
    fun_prop
  -- back to the circles along the rays
  have hne : ∀ (z : annulusWedge n ((2 : ℝ) ^ d)) i, (z : Fin n → ℂ) i ≠ 0 := fun z i h0 => by
    have := (z.2.1 i).1
    rw [h0, norm_zero] at this
    linarith [inv_pos.2 (pow_pos (two_pos : (0 : ℝ) < 2) d)]
  let ray : annulusWedge n ((2 : ℝ) ^ d) → torusSkeleton n 1 := fun z =>
    ⟨fun i => ⟨(z : Fin n → ℂ) i / ‖(z : Fin n → ℂ) i‖, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne z i))]⟩,
      by
        refine le_trans (ncard_le_ncard (t := {i | (z : Fin n → ℂ) i ≠ 1}) ?_ (toFinite _)) z.2.2
        exact fun i hi h1 => hi (Subtype.ext (by simp [h1]))⟩
  have hray : Continuous ray := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
    exact ((continuous_apply i).comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val).norm)
      fun z => by simpa using hne z i
  have hmap : Continuous (SymmetricProductSpace.map ray :
      Y → SymmetricProductSpace (torusSkeleton n 1) d) := by
    refine continuousOn_univ.1 ((SymmetricProductSpace.continuousOn_map isOpen_univ
      hray.continuousOn).mono fun s _ x _ => mem_univ x)
  refine ⟨⟨fun s => ⟨μ₀ s, hμ s⟩, by fun_prop⟩,
    ⟨fun a => SymmetricProductSpace.map ray (G a), hmap.comp hGc⟩, ContinuousMap.Homotopic.symm ⟨{
    toContinuousMap := ⟨fun q => SymmetricProductSpace.map ray (H q), hmap.comp hHc⟩
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_ }⟩⟩
  · -- at the start the tuple itself
    let ι : torusSkeleton n 1 → annulusWedge n ((2 : ℝ) ^ d) := fun a =>
      ⟨fun i => ((a : Fin n → Circle) i : ℂ), fun i =>
        (Circle.norm_coe ((a : Fin n → Circle) i)).symm ▸
          ⟨inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two), one_le_pow₀ one_le_two⟩,
        by
          refine le_trans (ncard_le_ncard (t := {i | (a : Fin n → Circle) i ≠ 1}) ?_ (toFinite _))
            a.2
          exact fun i hi h1 => hi (by simp [h1])⟩
    have h : H (0, s) = SymmetricProductSpace.map ι s := polys_injective <| (hH _).trans <| by
      funext i w
      simp [T₁, target, polys, SymmetricProductSpace.points_map, Multiset.map_map, ι]
    show SymmetricProductSpace.map ray (H (0, s)) = s
    rw [h, SymmetricProductSpace.map_map]
    conv_rhs => rw [← SymmetricProductSpace.map_id' s]
    exact SymmetricProductSpace.map_congr fun a _ => Subtype.ext <| funext fun i =>
      Subtype.ext (by simp [ray, ι, Circle.norm_coe])
  · show SymmetricProductSpace.map ray (H (1, s)) = SymmetricProductSpace.map ray (G ⟨μ₀ s, hμ s⟩)
    congr 1
    refine polys_injective ((hH _).trans (Eq.trans ?_ (hG _).symm))
    funext i w
    simp [T₁, target]

/-- Maps of the two-sphere into `Sym^d` of a wedge of `n` circles are null-homotopic when
`3 ≤ d` or `n ≤ d`. -/
theorem nullhomotopic_wedge_sym (hd : 0 < d) (h : 3 ≤ d ∨ n ≤ d)
    (f : C(sphere (0 : ℂ × ℝ) 1, SymmetricProductSpace (torusSkeleton n 1) d)) :
    f.Nullhomotopic := by
  obtain ⟨μ, G, hG⟩ := exists_wedge_sym_leftInverse (d := d) n hd
  obtain ⟨y, hy⟩ := nullhomotopic_torusSkeleton h (μ.comp f)
  exact ⟨G y, ((hG.comp (.refl f)).symm).trans (ContinuousMap.Homotopic.comp (.refl G) hy)⟩

end FloerAnalysis
