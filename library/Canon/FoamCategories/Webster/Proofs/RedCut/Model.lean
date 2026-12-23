/-
Coefficients of a strand split off, modulo the cut ideal of one strand less.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Ideal
import Canon.Other.Proofs.Lemmas.Algebra.PolynomialEndomorphism
import Mathlib.Data.Fintype.Vector

/-!
# Coefficients modulo the cut ideal

A way of adding a strand of colour `c` that makes the diagrams of `n + 1` strands free over those
of `n` gives coefficients in the quotient by the cut ideal, one for each place of `c` in a colour
sequence and each power of the dot. A diagram that carries one such way to another, commuting
with the dots, gives an endomorphism of these coefficients that commutes with the shift. If its
cokernel has finite dimension, then it is injective.

## Main definitions

* `FloerLinks.Webster.RedCut.Strand`: a way of adding a strand, with its basis.
* `FloerLinks.Webster.RedCut.Strand.theta`: the coefficients.

## Main statements

* `FloerLinks.Webster.RedCut.theta_eq_zero_of_pass`: the endomorphism is injective.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {c : I}

/-- A place of a colour in a sequence of `n + 1` colours. -/
abbrev Slot (n : ℕ) (c : I) : Type u :=
  Σ t : List.Vector I (n + 1), {p : Fin (n + 1) // t.1[(p : ℕ)]? = some c}

variable (P) in
/-- The sequence left when the strand at a place is taken out. -/
def slotIdem (s : Slot n c) : SizeAlgebra P n := E P (s.1.1.eraseIdx s.2.1)

variable (P) in
/-- A way of adding a strand of colour `c`, with its dot and basis. -/
structure Strand (n : ℕ) (c : I) where
  /-- The diagrams with the strand added. -/
  add : SizeAlgebra P n →ₙ+* SizeAlgebra P (n + 1)
  /-- The dot of the strand. -/
  dot : SizeAlgebra P (n + 1)
  /-- The word that takes the strand at a place to its end, with dots. -/
  word : Slot n c × ℕ → SizeAlgebra P (n + 1)
  free : IsLeftFree add 1 (fun m => slotIdem P m.1) word
  dot_word : ∀ s q, dot * word (s, q) = word (s, q + 1)
  commute_dot : ∀ r, Commute (add r) dot
  map_smul : ∀ (a : k) r, add (a • r) = a • add r
  word_idem : ∀ m, word m * E P m.1.1.1 = word m

variable (P red n) in
/-- The quotient map as a linear map. -/
def cutLinear : SizeAlgebra P n →ₗ[k] CutAlgebra P red n :=
  (Ideal.Quotient.mkₐ k (cutIdeal P red n)).toLinearMap

variable (P red n) in
/-- A linear section of the quotient map. -/
def cutSection : CutAlgebra P red n →ₗ[k] SizeAlgebra P n :=
  ((cutLinear P red n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 cutMap_surjective)).choose

theorem cutMap_cutSection (v : CutAlgebra P red n) :
    cutMap P red n (cutSection P red n v) = v :=
  LinearMap.congr_fun ((cutLinear P red n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 cutMap_surjective)).choose_spec v

theorem cutMap_smul (a : k) (r : SizeAlgebra P n) :
    cutMap P red n (a • r) = a • cutMap P red n r :=
  (cutLinear P red n).map_smul a r

variable (P red n c) in
/-- Coefficients modulo the cut ideal. -/
abbrev Coeffs : Type (max u v) := ℕ →₀ (Slot n c → CutAlgebra P red n)

variable (red) in
/-- Cutting coefficients down to their idempotents on both sides. -/
def mask (e' : SizeAlgebra P n) :
    (Slot n c → CutAlgebra P red n) →ₗ[k] (Slot n c → CutAlgebra P red n) :=
  LinearMap.pi fun s => (LinearMap.mulLeft k (cutMap P red n e') ∘ₗ
    LinearMap.mulRight k (cutMap P red n (slotIdem P s))) ∘ₗ LinearMap.proj s

theorem mask_apply (e' : SizeAlgebra P n) (v : Slot n c → CutAlgebra P red n) (s : Slot n c) :
    mask red e' v s = cutMap P red n e' * (v s * cutMap P red n (slotIdem P s)) := rfl

namespace Strand

variable (S : Strand P n c) (e' : SizeAlgebra P n)

omit [Fintype I] in
theorem add_one_mul_add (r : SizeAlgebra P n) : S.add 1 * S.add r = S.add r := by
  rw [← map_mul, one_mul]

omit [Fintype I] in
/-- A property of combinations of the basis holds on the part at the strand. -/
theorem induction {motive : SizeAlgebra P (n + 1) → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (word : ∀ m b, b * slotIdem P m.1 = b → motive (S.add b * S.word m))
    (z : SizeAlgebra P (n + 1)) : motive (S.add 1 * z) := by
  rw [← S.free.sum_coeff (y := S.add 1 * z) (by rw [← mul_assoc, S.add_one_mul_add]) (mul_one _)]
  exact Finset.sum_induction _ motive add zero fun m _ => word m _ (S.free.coeff_fix _ m)

omit [Fintype I] in
theorem coeff_word {m : Slot n c × ℕ} {b : SizeAlgebra P n} (hb : b * slotIdem P m.1 = b) :
    S.free.coeff (S.add b * S.word m) = Finsupp.single m b := by
  have h := S.free.coeff_sum (c := Finsupp.single m b) (fun m' => by
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hb
    · exact zero_mul _)
  rwa [Finsupp.sum_single_index (by simp)] at h

omit [Fintype I] in
theorem coeff_add_one (y y' : SizeAlgebra P (n + 1)) :
    S.free.coeff (S.add 1 * (y + y')) =
      S.free.coeff (S.add 1 * y) + S.free.coeff (S.add 1 * y') := by
  rw [mul_add]
  exact S.free.coeff_add (by rw [← mul_assoc, S.add_one_mul_add]) (mul_one _)
    (by rw [← mul_assoc, S.add_one_mul_add]) (mul_one _)

omit [Fintype I] in
theorem coeff_add_mul (r : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) (m : Slot n c × ℕ) :
    S.free.coeff (S.add 1 * (S.add r * y)) m = r * S.free.coeff (S.add 1 * y) m := by
  rw [← mul_assoc, S.add_one_mul_add,
    show S.add r * y = S.add r * (S.add 1 * y) by rw [← mul_assoc, ← map_mul, mul_one]]
  exact S.free.coeff_mul (by rw [← mul_assoc, S.add_one_mul_add]) (mul_one _) r m

variable (red) in
/-- The coefficients of a diagram, cut by an idempotent on the left. -/
def theta : SizeAlgebra P (n + 1) →ₗ[k] Coeffs P red n c where
  toFun z := (S.free.coeff (S.add 1 * z)).sum fun m b =>
    Finsupp.single m.2 (Pi.single m.1 (cutMap P red n (e' * b)) : Slot n c → CutAlgebra P red n)
  map_add' y y' := by
    rw [S.coeff_add_one, Finsupp.sum_add_index' (fun m => by simp)
      (fun m b b' => by simp [mul_add, Pi.single_add])]
  map_smul' a z := by
    have h : S.free.coeff (S.add 1 * (a • z)) = a • S.free.coeff (S.add 1 * z) := by
      refine Finsupp.ext fun m => ?_
      have h1 := S.coeff_add_mul (a • (1 : SizeAlgebra P n)) z m
      rw [S.map_smul, smul_mul_assoc, ← mul_smul_comm, smul_mul_assoc, one_mul] at h1
      rw [Finsupp.smul_apply, ← h1, mul_smul_comm, mul_smul_comm, ← mul_assoc (S.add 1),
        S.add_one_mul_add]
    rw [h, Finsupp.sum_smul_index' (fun m => by simp), Finsupp.smul_sum, RingHom.id_apply]
    exact Finsupp.sum_congr fun m _ => by
      rw [mul_smul_comm, cutMap_smul, Pi.single_smul, Finsupp.smul_single]

theorem theta_apply (z : SizeAlgebra P (n + 1)) (q : ℕ) (s : Slot n c) :
    S.theta red e' z q s = cutMap P red n (e' * S.free.coeff (S.add 1 * z) (s, q)) := by
  show ((S.free.coeff (S.add 1 * z)).sum fun m b =>
    Finsupp.single m.2 (Pi.single m.1 (cutMap P red n (e' * b)) :
        Slot n c → CutAlgebra P red n)) q s = _
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_eq_single (s, q)]
  · simp
  · intro m _ hm
    by_cases hq : m.2 = q
    · have hs : m.1 ≠ s := fun hs => hm (Prod.ext hs hq)
      simp [hq, Pi.single_eq_of_ne hs.symm]
    · simp [hq]
  · intro hm
    simp [Finsupp.notMem_support_iff.1 hm]

theorem theta_one_mul (z : SizeAlgebra P (n + 1)) :
    S.theta red e' (S.add 1 * z) = S.theta red e' z :=
  Finsupp.ext fun q => funext fun s => by
    rw [theta_apply, theta_apply, ← mul_assoc, S.add_one_mul_add]

theorem theta_add_mul_apply (r : SizeAlgebra P n) (z : SizeAlgebra P (n + 1)) (q : ℕ)
    (s : Slot n c) : S.theta red e' (S.add r * z) q s =
      cutMap P red n (e' * r) * cutMap P red n (S.free.coeff (S.add 1 * z) (s, q)) := by
  rw [theta_apply, S.coeff_add_mul, ← map_mul, mul_assoc]

theorem theta_word {m : Slot n c × ℕ} {b : SizeAlgebra P n} (hb : b * slotIdem P m.1 = b) :
    S.theta red e' (S.add b * S.word m) =
      Finsupp.single m.2 (Pi.single m.1 (cutMap P red n (e' * b)) :
          Slot n c → CutAlgebra P red n) := by
  show ((S.free.coeff (S.add 1 * (S.add b * S.word m))).sum fun m b =>
    Finsupp.single m.2 (Pi.single m.1 (cutMap P red n (e' * b)) :
        Slot n c → CutAlgebra P red n)) = _
  rw [← mul_assoc, S.add_one_mul_add, S.coeff_word hb, Finsupp.sum_single_index (by simp)]

/-- The dot shifts the coefficients. -/
theorem theta_dot_mul (z : SizeAlgebra P (n + 1)) :
    S.theta red e' (S.dot * z) = (S.theta red e' z).mapDomain Nat.succ := by
  rw [← S.theta_one_mul e' z, ← S.theta_one_mul e' (S.dot * z), ← mul_assoc,
    (S.commute_dot 1).eq, mul_assoc]
  refine S.induction (motive := fun y => S.theta red e' (S.dot * y) =
    (S.theta red e' y).mapDomain Nat.succ) (by simp) (fun x y hx hy => ?_) (fun m b hb => ?_) z
  · simp only [mul_add, map_add, Finsupp.mapDomain_add, hx, hy]
  · rw [← mul_assoc, ← (S.commute_dot b).eq, mul_assoc, S.dot_word, S.theta_word e' hb,
      S.theta_word (m := (m.1, m.2 + 1)) e' hb, Finsupp.mapDomain_single]

/-- An idempotent of sequences on the right keeps vanishing coefficients. -/
theorem theta_mul_cornerIdem (O : Set (List I)) {z : SizeAlgebra P (n + 1)}
    (hz : S.theta red e' z = 0) : S.theta red e' (z * cornerIdem P (n + 1) O) = 0 := by
  have h : S.theta red e' (S.add 1 * z * cornerIdem P (n + 1) O) =
      Finsupp.mapRange (fun v s => if s.1.1 ∈ O then v s else 0) (by ext; simp)
        (S.theta red e' (S.add 1 * z)) := by
    refine S.induction (motive := fun y => S.theta red e' (y * cornerIdem P (n + 1) O) =
      Finsupp.mapRange (fun v s => if s.1.1 ∈ O then v s else 0) (by ext; simp)
        (S.theta red e' y)) (by simp) (fun x y hx hy => ?_) (fun m b hb => ?_) z
    · rw [add_mul, map_add, map_add, hx, hy, Finsupp.mapRange_add]
      intro v w
      ext s
      by_cases hs : s.1.1 ∈ O <;> simp [hs]
    · rw [mul_assoc, ← S.word_idem m, mul_assoc, E_mul_cornerIdem]
      split_ifs with hm
      · rw [S.word_idem, S.theta_word e' hb, Finsupp.mapRange_single]
        congr 1
        ext s
        by_cases hs : s = m.1
        · subst hs; simp [hm]
        · simp [Pi.single_eq_of_ne hs]
      · rw [mul_zero, mul_zero, map_zero, S.word_idem, S.theta_word e' hb,
          Finsupp.mapRange_single]
        refine (Finsupp.single_eq_zero.2 (funext fun s => ?_)).symm
        by_cases hs : s = m.1
        · subst hs; simp [hm]
        · simp [Pi.single_eq_of_ne hs]
  rw [S.theta_one_mul, hz, Finsupp.mapRange_zero, mul_assoc, S.theta_one_mul] at h
  exact h

/-- A diagram from coefficients. -/
def lift : Coeffs P red n c →ₗ[k] SizeAlgebra P (n + 1) :=
  Finsupp.lsum k fun q => ∑ s : Slot n c,
    (LinearMap.mulRight k (S.word (s, q)) ∘ₗ
      { toFun := fun r => S.add (e' * r * slotIdem P s)
        map_add' := fun r r' => by rw [mul_add, add_mul, map_add]
        map_smul' := fun a r => by
          rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, S.map_smul] }) ∘ₗ
      cutSection P red n ∘ₗ LinearMap.proj s

theorem lift_single (q : ℕ) (v : Slot n c → CutAlgebra P red n) :
    S.lift e' (Finsupp.single q v) = ∑ s : Slot n c,
      S.add (e' * cutSection P red n (v s) * slotIdem P s) * S.word (s, q) := by
  rw [lift, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

theorem lift_mapDomain_succ (v : Coeffs P red n c) :
    S.lift e' (v.mapDomain Nat.succ) = S.dot * S.lift e' v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [Finsupp.mapDomain_add, map_add, map_add, mul_add, hv, hw]
  | single q v =>
    rw [Finsupp.mapDomain_single, S.lift_single, S.lift_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc S.dot, ← (S.commute_dot _).eq, mul_assoc (S.add _), S.dot_word]

variable {e'}

theorem theta_lift (he' : IsIdempotentElem e') (v : Coeffs P red n c) :
    S.theta red e' (S.lift e' v) = v.mapRange (mask red e') (map_zero _) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, Finsupp.mapRange_add (map_add _)]
  | single q v =>
    rw [S.lift_single, map_sum, Finsupp.mapRange_single]
    have h : ∀ s : Slot n c, S.theta red e'
        (S.add (e' * cutSection P red n (v s) * slotIdem P s) * S.word (s, q)) =
        Finsupp.single q (Pi.single s (mask red e' v s)) := fun s => by
      rw [S.theta_word e' (by rw [mul_assoc, (S.free.idem (s, q)).eq]), ← mul_assoc, ← mul_assoc,
        he'.eq, map_mul, map_mul, cutMap_cutSection, mask_apply, mul_assoc]
    rw [Finset.sum_congr rfl fun s _ => h s, ← Finsupp.single_finsetSum,
      Finset.univ_sum_single]

theorem mask_theta (he' : IsIdempotentElem e') (z : SizeAlgebra P (n + 1)) :
    (S.theta red e' z).mapRange (mask red e') (map_zero _) = S.theta red e' z :=
  Finsupp.ext fun q => funext fun s => by
    rw [Finsupp.mapRange_apply, mask_apply, theta_apply, ← map_mul, ← map_mul, mul_assoc e',
      S.free.coeff_fix (S.add 1 * z) (s, q), ← mul_assoc, he'.eq]

theorem theta_sub_lift (he' : IsIdempotentElem e') (z : SizeAlgebra P (n + 1)) :
    S.theta red e' (z - S.lift e' (S.theta red e' z)) = 0 := by
  rw [map_sub, S.theta_lift he', S.mask_theta he', sub_self]

/-- The idempotent on the left does not change the coefficients. -/
theorem theta_idem_mul (he' : IsIdempotentElem e') (z : SizeAlgebra P (n + 1)) :
    S.theta red e' (S.add e' * z) = S.theta red e' z :=
  Finsupp.ext fun q => funext fun s => by
    rw [theta_add_mul_apply, theta_apply, he'.eq, map_mul]

end Strand

/-! ### Passing from one strand to another -/

section Pass

variable (S₀ S₁ : Strand P n c) (F : SizeAlgebra P (n + 1)) (e' : SizeAlgebra P n)

variable (red) in
/-- The coefficients after passing from one way of adding the strand to the other. -/
def pass : SizeAlgebra P (n + 1) →ₗ[k] Coeffs P red n c :=
  S₁.theta red e' ∘ₗ LinearMap.mulLeft k F ∘ₗ LinearMap.mulLeft k (S₀.add 1)

theorem pass_apply (z : SizeAlgebra P (n + 1)) :
    pass red S₀ S₁ F e' z = S₁.theta red e' (F * (S₀.add 1 * z)) := rfl

variable {S₀ S₁ F e'} (he' : IsIdempotentElem e')
  (hadd : ∀ g y, S₁.theta red e' (S₁.add g * F * (S₀.add 1 * y)) =
    S₁.theta red e' (F * (S₀.add g * (S₀.add 1 * y))))

include hadd in
theorem pass_eq_zero_of_theta {z : SizeAlgebra P (n + 1)} (hz : S₀.theta red e' z = 0) :
    pass red S₀ S₁ F e' z = 0 := by
  rw [pass_apply, ← S₀.free.sum_coeff (y := S₀.add 1 * z)
    (by rw [← mul_assoc, S₀.add_one_mul_add]) (mul_one _), Finsupp.mul_sum, map_finsuppSum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : cutMap P red n (e' * S₀.free.coeff (S₀.add 1 * z) m) = 0 := by
    have := congrFun (DFunLike.congr_fun hz m.2) m.1
    rwa [S₀.theta_apply] at this
  have h1 := hadd (S₀.free.coeff (S₀.add 1 * z) m) (S₀.word m)
  rw [← mul_assoc (S₀.add _), ← map_mul, mul_one] at h1
  show S₁.theta red e' (F * (S₀.add _ * S₀.word m)) = 0
  rw [← h1]
  refine Finsupp.ext fun q => funext fun s => ?_
  rw [mul_assoc, S₁.theta_add_mul_apply, h0, zero_mul, Finsupp.zero_apply, Pi.zero_apply]

variable (hdot : ∀ y, S₁.theta red e' (F * (S₀.dot * (S₀.add 1 * y))) =
  S₁.theta red e' (S₁.dot * (F * (S₀.add 1 * y))))
  (hker : ∀ z, S₁.add e' * z ∈ cutIdeal P red (n + 1) →
    ∃ x, pass red S₀ S₁ F e' x = S₁.theta red e' z)

include he' hadd hdot hker in
/-- **Passing from one strand to the other keeps all coefficients.** -/
theorem theta_eq_zero_of_pass {z : SizeAlgebra P (n + 1)}
    (hz : pass red S₀ S₁ F e' z = 0) : S₀.theta red e' z = 0 := by
  let M : Coeffs P red n c →ₗ[k] Coeffs P red n c := Finsupp.mapRange.linearMap (mask red e')
  have hM : ∀ (S : Strand P n c) (v : Coeffs P red n c), S.theta red e' (S.lift e' v) = M v :=
    fun S v => S.theta_lift he' v
  have hMθ : ∀ (S : Strand P n c) x, M (S.theta red e' x) = S.theta red e' x :=
    fun S x => S.mask_theta he' x
  let φ : Coeffs P red n c →ₗ[k] Coeffs P red n c :=
    pass red S₀ S₁ F e' ∘ₗ S₀.lift e' + (LinearMap.id - M)
  have hpass : ∀ x, pass red S₀ S₁ F e' (S₀.lift e' (S₀.theta red e' x)) =
      pass red S₀ S₁ F e' x := fun x => by
    have := pass_eq_zero_of_theta hadd (S₀.theta_sub_lift (red := red) he' x)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hφ : ∀ x, φ (S₀.theta red e' x) = pass red S₀ S₁ F e' x := fun x => by
    simp only [φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, hMθ, sub_self, add_zero, hpass]
  have hφM : ∀ v, φ (v - M v) = v - M v := fun v => by
    have h0 : M (v - M v) = 0 := by
      rw [map_sub, ← hM S₀ v, hMθ, sub_self]
    have h1 : pass red S₀ S₁ F e' (S₀.lift e' (v - M v)) = 0 :=
      pass_eq_zero_of_theta hadd (by rw [hM S₀, h0])
    simp only [φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, h1, h0, sub_zero, zero_add]
  let V := Slot n c → CutAlgebra P red n
  have : FiniteDimensional k (CutAlgebra P red n) := finiteDimensional_cutAlgebra
  have : FiniteDimensional k (CutAlgebra P red (n + 1)) := finiteDimensional_cutAlgebra
  have hinj : Function.Injective φ := by
    refine Canon.injective_of_commute_shift (V := V) φ (fun v => ?_) ?_
    · have hMs : M (v.mapDomain Nat.succ) = (M v).mapDomain Nat.succ :=
        (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm
      simp only [φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, S₀.lift_mapDomain_succ, hMs, pass_apply,
        Finsupp.mapDomain_add, Finsupp.mapDomain_sub]
      congr 1
      rw [← mul_assoc (S₀.add 1), (S₀.commute_dot 1).eq, mul_assoc, hdot, S₁.theta_dot_mul]
    · let ω : Coeffs P red n c →ₗ[k] CutAlgebra P red (n + 1) :=
        cutLinear P red (n + 1) ∘ₗ LinearMap.mulLeft k (S₁.add e') ∘ₗ S₁.lift e'
      have : FiniteDimensional k (Coeffs P red n c ⧸ LinearMap.ker ω) :=
        LinearEquiv.finiteDimensional ω.quotKerEquivRange.symm
      have hle : LinearMap.ker ω ≤ LinearMap.range φ := fun v hv => by
        obtain ⟨x, hx⟩ := hker (S₁.lift e' v)
          (cutMap_eq_zero.1 (show cutMap P red (n + 1) (S₁.add e' * S₁.lift e' v) = 0 from hv))
        rw [hM S₁] at hx
        refine ⟨S₀.theta red e' x + (v - M v), ?_⟩
        rw [map_add, hφ, hφM, hx]
        abel
      exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  exact hinj (by rw [hφ, hz, map_zero])

end Pass

end FloerLinks.Webster.RedCut

end
