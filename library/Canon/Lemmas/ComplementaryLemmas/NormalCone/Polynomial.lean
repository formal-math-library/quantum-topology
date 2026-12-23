/-
The differential operators on the normal cone of a coordinate subspace.
-/
import Canon.Lemmas.ComplementaryLemmas.NormalCone.HomogeneousPart
import Canon.Lemmas.ComplementaryLemmas.NormalCone.Symbol
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The normal cone of a coordinate subspace

For the ideal of a coordinate subspace of affine space, every differential operator on the
associated graded ring is a finite sum of symbols.  So the graded ring of the filtration of the
differential operators by their shifts along the ideal is the ring of differential operators on the
normal cone.

## Main results

* `ComplementaryLemmas.mem_pow_span_X_iff`: the powers of the ideal spanned by some of the variables.
* `ComplementaryLemmas.exists_eq_sum_symbol`: every operator on the normal cone is a sum of symbols.
-/

noncomputable section

open MvPolynomial Algebra Ideal.AssociatedGradedRing

namespace ComplementaryLemmas

variable {k σ : Type*} [CommRing k] (S : Set σ)

/-- The weight of a monomial in the variables of `S`. -/
def normalWeight : (σ →₀ ℕ) →+ ℤ := Finsupp.weight (S.indicator 1)

/-- The variables of `S` have weight one. -/
theorem normalWeight_single (i : σ) (hi : i ∈ S) : normalWeight S (Finsupp.single i 1) = 1 := by
  simp [normalWeight, Finsupp.weight_apply, hi]

/-- The weights of monomials are not negative. -/
theorem normalWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ normalWeight S d := by
  rw [normalWeight, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun i _ =>
    nsmul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) i) _

/-- A monomial of positive weight is divisible by a variable of `S`. -/
theorem exists_mem_of_normalWeight_pos {d : σ →₀ ℕ} (hd : 0 < normalWeight S d) :
    ∃ i ∈ S, d i ≠ 0 := by
  by_contra! h
  refine hd.ne' ?_
  rw [normalWeight, Finsupp.weight_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change d i • S.indicator 1 i = 0
  by_cases hi : i ∈ S
  · rw [h i hi, zero_nsmul]
  · rw [Set.indicator_of_notMem hi, nsmul_zero]

/-- The powers of the ideal spanned by the variables of `S` are the polynomials all of whose
monomials have at least that weight in these variables. -/
theorem mem_pow_span_X_iff (n : ℕ) (f : MvPolynomial σ k) :
    f ∈ Ideal.span (X '' S : Set (MvPolynomial σ k)) ^ n ↔
      ∀ d ∈ f.support, (n : ℤ) ≤ normalWeight S d := by
  constructor
  · intro hf
    induction n generalizing f with
    | zero => exact fun d _ => normalWeight_nonneg S d
    | succ n ih =>
      rw [pow_succ] at hf
      induction hf using Submodule.mul_induction_on' with
      | mem_mul_mem p hp q hq =>
        intro d hd
        classical
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
        obtain ⟨i, hi, hbi⟩ := mem_ideal_span_X_image.1 hq b hb
        obtain ⟨c, rfl⟩ :=
          le_iff_exists_add.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hbi))
        rw [map_add, map_add, normalWeight_single S i hi]
        have := ih p hp a ha
        have := normalWeight_nonneg S c
        push_cast
        omega
      | add p _ q _ hp hq =>
        intro d hd
        classical
        rcases Finset.mem_union.1 (support_add hd) with h | h
        exacts [hp d h, hq d h]
  · intro hf
    rw [f.as_sum]
    refine sum_mem fun d hd => ?_
    replace hf := hf d hd
    generalize f.coeff d = r
    clear hd
    induction n generalizing d with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ n ih =>
      obtain ⟨i, hi, hdi⟩ := exists_mem_of_normalWeight_pos S (d := d) (by omega)
      obtain ⟨c, rfl⟩ :=
        le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hdi))
      rw [monomial_add_single, pow_one, pow_succ]
      refine Ideal.mul_mem_mul (ih c ?_) (Ideal.subset_span ⟨i, hi, rfl⟩)
      rw [map_add, normalWeight_single S i hi] at hf
      push_cast at hf
      omega

/-- Operators of bounded order are carried along an isomorphism of algebras. -/
theorem comp_mem_diffOpOrderLT {A G : Type*} [CommRing A] [Algebra k A] [CommRing G] [Algebra k G]
    (ψ : A →ₗ[k] G) (π : G →ₗ[k] A) (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (hπ : ∀ a x, π (ψ a * x) = a * π x) {n : ℕ} {Q : Module.End k G}
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k G) n) :
    π ∘ₗ Q ∘ₗ ψ ∈ diffOpOrderLT (AlgHom.id k A) n := by
  induction n generalizing Q with
  | zero =>
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ ⊢
    rw [hQ, LinearMap.zero_comp, LinearMap.comp_zero]
  | succ n ih =>
    intro b
    convert ih (hQ (ψ b))
    refine LinearMap.ext fun a => ?_
    change π (Q (ψ (b * a))) - b * π (Q (ψ a)) = π (Q (ψ b * ψ a) - ψ b * Q (ψ a))
    rw [hψ, map_sub, hπ]

section Classes

variable {I : Ideal (MvPolynomial σ k)} (hI : I = Ideal.span (X '' S))

include hI

/-- A monomial lies in the powers of the ideal up to its weight. -/
theorem monomial_mem (d : σ →₀ ℕ) (r : k) (i : ℕ) (h : r ≠ 0 → (i : ℤ) ≤ normalWeight S d) :
    monomial d r ∈ I ^ i := by
  subst hI
  refine (mem_pow_span_X_iff S i _).2 fun e he => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset he)
  exact h fun hr => by rw [hr, map_zero] at he; exact (Finset.notMem_empty _ he)

/-- A homogeneous part of an operator shifts the powers of the ideal. -/
theorem homogeneousPart_mem_pow (j : ℤ) (Q : Module.End k (MvPolynomial σ k)) (i : ℕ)
    (a : MvPolynomial σ k) (ha : a ∈ I ^ i) :
    homogeneousPart (S.indicator 1) j Q a ∈ I ^ ((i : ℤ) + j).toNat := by
  subst hI
  rw [a.as_sum, map_sum]
  refine sum_mem fun d hd => (mem_pow_span_X_iff S _ _).2 fun e he => ?_
  rw [homogeneousPart_monomial] at he
  have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := S.indicator 1)
    (Finsupp.weight (S.indicator 1) d + j) (Q (monomial d (a.coeff d))) (mem_support_iff.1 he)
  have h1 : normalWeight S e = normalWeight S d + j := h
  have h2 := normalWeight_nonneg S e
  have h3 := (mem_pow_span_X_iff S i a).1 ha d hd
  omega

/-- Over the ideal of a coordinate subspace, an operator on the classes is a sum of symbols. -/
theorem exists_sum_of_classes [Finite σ] {G : Type*} [CommRing G] [Algebra k G]
    (c : ∀ i : ℕ, ↥(I ^ i) → G) (hadd : ∀ i a b, c i (a + b) = c i a + c i b)
    (hsmul : ∀ (i : ℕ) (r : k) (a : ↥(I ^ i)), c i (r • a) = r • c i a)
    (hc : ∀ p : G → Prop, p 0 → (∀ i a, p (c i a)) → (∀ x y, p x → p y → p (x + y)) → ∀ x, p x)
    (h0 : ∀ (i : ℕ) (a : ↥(I ^ i)), (a : MvPolynomial σ k) ∈ I ^ (i + 1) → c i a = 0)
    (hmul : ∀ (m n : ℕ) (a : ↥(I ^ m)) (b : ↥(I ^ n)) (ab : ↥(I ^ (m + n))),
      (a * b : MvPolynomial σ k) = ab → c m a * c n b = c (m + n) ab)
    (π : G →ₗ[k] MvPolynomial σ k)
    (hπ : ∀ (i : ℕ) (a : ↥(I ^ i)), π (c i a) =
      weightedHomogeneousComponent (S.indicator 1) (i : ℤ) (a : MvPolynomial σ k))
    {n : ℕ} {Q : Module.End k G} (hQ : Q ∈ diffOpOrderLT (AlgHom.id k G) n) :
    ∃ (s : Finset ℤ) (P : ℤ → Module.End k (MvPolynomial σ k))
      (hP : ∀ (j : ℤ) (i : ℕ), ∀ a ∈ I ^ i, P j a ∈ I ^ ((i : ℤ) + j).toNat),
      (∀ j, P j ∈ diffOpOrderLT (AlgHom.id k (MvPolynomial σ k)) n) ∧
      ∀ T : ℤ → Module.End k G, (∀ (j : ℤ) (i : ℕ) (a : ↥(I ^ i)), T j (c i a) =
        if 0 ≤ (i : ℤ) + j then c ((i : ℤ) + j).toNat ⟨P j a, hP j i a a.2⟩ else 0) →
        Q = ∑ j ∈ s, T j := by
  have hcongr {m n : ℕ} (h : m = n) {a : ↥(I ^ m)} {b : ↥(I ^ n)}
      (hab : (a : MvPolynomial σ k) = b) : c m a = c n b := by
    subst h
    rw [Subtype.ext hab]
  have hw (d : σ →₀ ℕ) : (((normalWeight S d).toNat : ℕ) : ℤ) = normalWeight S d :=
    Int.toNat_of_nonneg (normalWeight_nonneg S d)
  let m (d : σ →₀ ℕ) (r : k) : ↥(I ^ (normalWeight S d).toNat) :=
    ⟨monomial d r, monomial_mem S hI d r _ fun _ => (hw d).le⟩
  let ψ : MvPolynomial σ k →ₗ[k] G := (basisMonomials σ k).constr k fun d => c _ (m d 1)
  have hψ (d : σ →₀ ℕ) (r : k) : ψ (monomial d r) = c _ (m d r) := by
    have h : (monomial d r : MvPolynomial σ k) = r • monomial d 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have h1 : ψ (monomial d 1) = c _ (m d 1) := (basisMonomials σ k).constr_basis k _ d
    rw [h, map_smul, h1, ← hsmul]
    exact congrArg _ (Subtype.ext h.symm)
  have hψmul (f g : MvPolynomial σ k) : ψ (f * g) = ψ f * ψ g := by
    induction f using MvPolynomial.induction_on' with
    | monomial d r =>
      induction g using MvPolynomial.induction_on' with
      | monomial e t =>
        have hde : (normalWeight S (d + e)).toNat =
            (normalWeight S d).toNat + (normalWeight S e).toNat := by
          rw [map_add, Int.toNat_add (normalWeight_nonneg S d) (normalWeight_nonneg S e)]
        rw [monomial_mul, hψ, hψ, hψ, hmul _ _ (m d r) (m e t)
          ⟨monomial (d + e) (r * t), hde ▸ (m (d + e) (r * t)).2⟩ monomial_mul]
        exact hcongr hde rfl
      | add p q hp hq => rw [mul_add, map_add, map_add, mul_add, hp, hq]
    | add p q hp hq => rw [add_mul, map_add, map_add, add_mul, hp, hq]
  have hπψ (f : MvPolynomial σ k) : π (ψ f) = f := by
    induction f using MvPolynomial.induction_on' with
    | monomial d r =>
      rw [hψ, hπ, hw]
      exact (isWeightedHomogeneous_monomial _ d r rfl).weightedHomogeneousComponent_same
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  have hψw (i : ℕ) (a : ↥(I ^ i)) :
      ψ (weightedHomogeneousComponent (S.indicator 1) (i : ℤ) (a : MvPolynomial σ k)) = c i a := by
    have hi (d : σ →₀ ℕ) (h : a.1.coeff d ≠ 0) : (i : ℤ) ≤ normalWeight S d :=
      (mem_pow_span_X_iff S i a.1).1 (hI ▸ a.2) d (mem_support_iff.2 h)
    have ha : a = ∑ d ∈ a.1.support, ⟨monomial d (a.1.coeff d), monomial_mem S hI d _ i (hi d)⟩ :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact a.1.as_sum)
    have hca : c i a = ∑ d ∈ a.1.support,
        c i ⟨monomial d (a.1.coeff d), monomial_mem S hI d _ i (hi d)⟩ :=
      (congrArg (c i) ha).trans (map_sum (AddMonoidHom.mk' (c i) (hadd i)) _ _)
    refine (congrArg (fun f => ψ (weightedHomogeneousComponent (S.indicator 1) (i : ℤ) f))
      a.1.as_sum).trans ?_
    rw [hca, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hid := hi d (mem_support_iff.1 hd)
    by_cases h : normalWeight S d = i
    · rw [(isWeightedHomogeneous_monomial _ d _ h).weightedHomogeneousComponent_same, hψ]
      exact hcongr (by omega) rfl
    · rw [(isWeightedHomogeneous_monomial _ d _ rfl).weightedHomogeneousComponent_ne _ (Ne.symm h),
        map_zero]
      exact (h0 i _ (monomial_mem S hI d _ (i + 1) fun _ => by push_cast; omega)).symm
  have hψπ (x : G) : ψ (π x) = x := by
    refine hc (fun x => ψ (π x) = x) ?_ (fun i a => ?_) (fun x y hx hy => ?_) x
    · rw [map_zero, map_zero]
    · rw [hπ, hψw]
    · rw [map_add, map_add, hx, hy]
  have hQ' := comp_mem_diffOpOrderLT ψ π hψmul
    (fun f x => by rw [← hψπ x, ← hψmul, hπψ, hψπ]) hQ
  obtain ⟨s, hs⟩ := exists_sum_homogeneousPart (S.indicator 1) hQ'
  refine ⟨s, fun j => homogeneousPart (S.indicator 1) j (π ∘ₗ Q ∘ₗ ψ),
    fun j => homogeneousPart_mem_pow S hI j _, fun j => homogeneousPart_mem _ j hQ', fun T hT => ?_⟩
  refine LinearMap.ext fun x => ?_
  rw [← hψπ x]
  generalize π x = f
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have h : π (Q (ψ (monomial d r))) = _ := LinearMap.congr_fun hs (monomial d r)
    rw [LinearMap.sum_apply, ← hψπ (Q (ψ (monomial d r))), h, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hψ, hT]
    have hg : IsWeightedHomogeneous (S.indicator 1)
        (homogeneousPart (S.indicator 1) j (π ∘ₗ Q ∘ₗ ψ) (monomial d r))
        (((normalWeight S d).toNat : ℤ) + j) := by
      rw [hw, homogeneousPart_monomial]
      exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    split_ifs with hj
    · rw [← hψw, Int.toNat_of_nonneg hj]
      exact congrArg ψ hg.weightedHomogeneousComponent_same.symm
    · refine (congrArg ψ ?_).trans (map_zero ψ)
      by_contra hne
      obtain ⟨e, he⟩ := ne_zero_iff.1 hne
      exact hj ((normalWeight_nonneg S e).trans_eq (hg he))
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The classes of polynomials in the degrees of the associated graded ring are represented by
homogeneous polynomials. -/
theorem exists_homogeneous_lift : ∃ π : I.AssociatedGradedRing →ₗ[k] MvPolynomial σ k,
    ∀ (i : ℕ) (a : ↥(I ^ i)), π (mk I i a) =
      weightedHomogeneousComponent (S.indicator 1) (i : ℤ) (a : MvPolynomial σ k) := by
  have : DirectSum.Decomposition fun i => LinearMap.range (mk I i) :=
    inferInstanceAs (DirectSum.Decomposition (gradedPiece I))
  refine exists_linearMap_of_pieces (k := k) (N := MvPolynomial σ k) (mk I)
    (fun i => weightedHomogeneousComponent (S.indicator 1) (i : ℤ) ∘ₗ
      (I ^ i).subtype.restrictScalars k) fun i a ha => ?_
  have ha := (mem_pow_span_X_iff S (i + 1) a.1).1 (hI ▸ (class_eq_zero_iff i a).1 ha)
  refine weightedHomogeneousComponent_eq_zero' _ _ fun d hd h => ?_
  have := ha d hd
  have : normalWeight S d = i := h
  omega

/-- **Every differential operator on the normal cone of a coordinate subspace is a sum of symbols**
of differential operators that shift the powers of the ideal. -/
theorem exists_eq_sum_symbol [Finite σ] (Q : diffOp k I.AssociatedGradedRing) :
    ∃ (s : Finset ℤ) (P : ℤ → diffOp k (MvPolynomial σ k))
      (hP : ∀ (j : ℤ) (i : ℕ), ∀ a ∈ I ^ i, (P j).1 a ∈ I ^ ((i : ℤ) + j).toNat),
      Q = ∑ j ∈ s, symbol j (P j) (hP j) := by
  obtain ⟨π, hπ⟩ := exists_homogeneous_lift (k := k) S hI
  obtain ⟨n, hn⟩ := mem_diffOp_iff.1 Q.2
  have h := exists_sum_of_classes (k := k) (G := I.AssociatedGradedRing) S hI (fun i => mk I i)
    (fun i => map_add (mk I i)) (fun i => (mk I i).map_smul_of_tower)
    (fun _ h h' h'' x => class_induction x h h' h'') (fun i a => (class_eq_zero_iff i a).2)
    (fun m n a b ab hab => (class_mul_class m n a b).trans (class_congr rfl hab))
  obtain ⟨s, P, hP, hPn, h⟩ :=
    h { toFun := π, map_add' := π.map_add, map_smul' := π.map_smul } hπ hn
  refine ⟨s, fun j => ⟨P j, mem_diffOp_iff.2 ⟨n, hPn j⟩⟩, hP, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact h _ fun j i a => symbol_mk (P := ⟨P j, mem_diffOp_iff.2 ⟨n, hPn j⟩⟩) (hP j) i a

end Classes

end ComplementaryLemmas
