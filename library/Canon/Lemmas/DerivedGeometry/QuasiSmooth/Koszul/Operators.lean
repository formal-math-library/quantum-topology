import Canon.Lemmas.DerivedGeometry.Cells.Extend
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Cycles

/-!
# Koszul operators on a free extension by generators of degree one

Let `B` be concentrated in degree zero. On the free extension of `B` by finitely many generators
of degree one the derivations dual to the generators and the multiplications by the generators are
Koszul operators, a differential with values `bₗ` in `B` is `∑ bₗ cₗ`, and the maps acting on the
coefficients alone commute with the operators.

## Main results

* `DerivedGeometry.Koszul.exists_deriv_eq_of_dual`: with dual derivations of the values, cycles of
  positive degree are boundaries.
* `DerivedGeometry.Koszul.mem_span_of_exact`: when cycles of degree one are boundaries, the
  relations between the values have coefficients in their ideal.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry.Koszul

open FreeExtension

variable {k : Type u} [CommRing k] {B : CommDGAlgCat.{u} k} {ι : Type u} [LinearOrder ι]

variable (B ι) in
/-- The free extension of `B` by generators of degree one. -/
abbrev OddCells : Type u := FreeExtension B (fun _ : ι => 1)

/-- The map given on each coefficient by an additive map. -/
def coeffMap (g : B.obj.carrier →+ B.obj.carrier) : OddCells B ι →+ OddCells B ι :=
  Finsupp.mapRange.addMonoidHom g

theorem coeffMap_monomial (g : B.obj.carrier →+ B.obj.carrier) (e : ι →₀ ℕ)
    (a : B.obj.carrier) :
    coeffMap g (monomial B (fun _ : ι => 1) e a) = monomial B (fun _ : ι => 1) e (g a) := by
  by_cases he : IsAllowed (fun _ : ι => 1) e
  · rw [monomial_coe ⟨e, he⟩, monomial_coe ⟨e, he⟩]
    exact Finsupp.mapRange_single (hf := map_zero g)
  · simp [monomial_of_not_isAllowed he]

theorem monomial_zero_mul (a b : B.obj.carrier) (e : ι →₀ ℕ) :
    monomial B (fun _ : ι => 1) 0 a * monomial B (fun _ : ι => 1) e b =
      monomial B (fun _ : ι => 1) e (a * b) := by
  rw [monomial_mul_monomial]
  simp

variable (hB : ∀ a : B.obj.carrier, a ∈ B.obj.deg 0)

include hB in
omit [LinearOrder ι] in
/-- In an algebra concentrated in degree zero the other degrees vanish. -/
theorem eq_zero_of_mem {i : ℤ} (hi : i ≠ 0) {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) :
    a = 0 := by
  by_contra h
  exact hi (DirectSum.degree_eq_of_mem_mem B.obj.deg ha (hB a) h)

include hB in
theorem coeffMap_mem (g : B.obj.carrier →+ B.obj.carrier) {N : ℤ} {p : OddCells B ι}
    (hp : p ∈ deg B (fun _ : ι => 1) N) : coeffMap g p ∈ deg B (fun _ : ι => 1) N := fun e => by
  show g (coeff e p) ∈ _
  by_cases h : N - weight (fun _ : ι => 1) e.1 = 0
  · rw [h]
    exact hB _
  · rw [eq_zero_of_mem hB h (hp e), map_zero]
    exact zero_mem _

include hB in
theorem coeff_mul_comm (a : B.obj.carrier) (p : OddCells B ι) :
    p * monomial B (fun _ : ι => 1) 0 a = monomial B (fun _ : ι => 1) 0 a * p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | mono e i b hb =>
    have h := (freeExtension B (fun _ : ι => 1)).property
      (monomial_mem_deg hb (e := e) rfl) (monomial_mem_deg (hB a) (e := 0) (by simp : _ = (0 : ℤ)))
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
    exact h

omit [LinearOrder ι] in
theorem gen_mem_one (i : ι) : gen B (fun _ : ι => 1) i ∈ deg B (fun _ : ι => 1) 1 :=
  gen_mem (n := fun _ : ι => 1) i

theorem gen_mul_gen (i j : ι) : gen B (fun _ : ι => 1) i * gen B (fun _ : ι => 1) j =
    -(gen B (fun _ : ι => 1) j * gen B (fun _ : ι => 1) i) := by
  have h := (freeExtension B (fun _ : ι => 1)).property (gen_mem_one (B := B) i)
    (gen_mem_one (B := B) j)
  rw [mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul] at h
  exact h

include hB in
theorem gen_mul_coeff_mul (i : ι) (a : B.obj.carrier) (p : OddCells B ι) :
    gen B (fun _ : ι => 1) i * (monomial B (fun _ : ι => 1) 0 a * p) =
      monomial B (fun _ : ι => 1) 0 a * (gen B (fun _ : ι => 1) i * p) := by
  rw [← mul_assoc, coeff_mul_comm hB, mul_assoc]

include hB in
theorem coeffMap_gen_mul (g : B.obj.carrier →+ B.obj.carrier) (i : ι) (p : OddCells B ι) :
    coeffMap g (gen B (fun _ : ι => 1) i * p) = gen B (fun _ : ι => 1) i * coeffMap g p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | mono e j a _ =>
    rw [gen, monomial_mul_monomial_of_mem _ _ _ (hB a), map_zsmul, coeffMap_monomial,
      coeffMap_monomial, monomial_mul_monomial_of_mem _ _ _ (hB (g a)), one_mul, one_mul]

theorem coeffMap_coeff_mul (g : B.obj.carrier →+ B.obj.carrier)
    (hg : ∀ a b, g (a * b) = g a * b + a * g b) (a : B.obj.carrier) (p : OddCells B ι) :
    coeffMap g (monomial B (fun _ : ι => 1) 0 a * p) =
      monomial B (fun _ : ι => 1) 0 (g a) * p + monomial B (fun _ : ι => 1) 0 a * coeffMap g p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add, mul_add]; abel
  | mono e j b _ =>
    rw [monomial_zero_mul, coeffMap_monomial, coeffMap_monomial, monomial_zero_mul,
      monomial_zero_mul, hg, map_add]

theorem dualValue_mem [DecidableEq ι] (i l : ι) :
    (if l = i then 1 else 0 : OddCells B ι) ∈
      deg B (fun _ : ι => 1) ((((fun _ : ι => 1) l : ℕ) : ℤ) - 1) := by
  have h : ((((fun _ : ι => 1) l : ℕ) : ℤ) - 1) = 0 := by simp
  rw [h]
  split_ifs
  · rw [FreeExtension.one_def]
    exact monomial_mem_deg (SetLike.one_mem_graded B.obj.deg) (by simp)
  · exact zero_mem _

variable [Algebra ℚ k]

variable (B) in
/-- The contraction with the dual of a generator: the derivation of degree `-1` that vanishes on the
coefficients and sends this generator to one and the others to zero. -/
def contraction (i : ι) : OddCells B ι →ₗ[k] OddCells B ι :=
  deriv (v := fun l => if l = i then 1 else 0) (dualValue_mem i) - coeffD B (fun _ : ι => 1)

theorem contraction_mem (i : ι) {N : ℤ} {p : OddCells B ι}
    (hp : p ∈ deg B (fun _ : ι => 1) N) :
    contraction B i p ∈ deg B (fun _ : ι => 1) (N - 1) :=
  sub_mem (deriv_mem (dualValue_mem i) hp) ((freeExtension B fun _ : ι => 1).obj.d_mem hp)

/-- The contraction is a derivation. -/
theorem contraction_mul (i : ι) {N : ℤ} {p : OddCells B ι} (q : OddCells B ι)
    (hp : p ∈ deg B (fun _ : ι => 1) N) :
    contraction B i (p * q) =
      contraction B i p * q + (N.negOnePow : ℤ) • (p * contraction B i q) := by
  simp only [contraction, LinearMap.sub_apply, deriv_mul (dualValue_mem i) q hp, coeffD_mul q hp,
    sub_mul, mul_sub, smul_sub]
  abel

/-- The contraction vanishes on the coefficients. -/
theorem contraction_coeff (i : ι) (a : B.obj.carrier) :
    contraction B i (monomial B (fun _ : ι => 1) 0 a) = 0 := by
  rw [contraction, LinearMap.sub_apply, deriv_coeff, coeffD_monomial, sub_self]

/-- The values of the contraction on the generators. -/
theorem contraction_gen (i l : ι) :
    contraction B i (gen B (fun _ : ι => 1) l) = if l = i then 1 else 0 := by
  rw [contraction, LinearMap.sub_apply, deriv_gen, coeffD_gen, sub_zero]

theorem contraction_one (i : ι) : contraction B i 1 = 0 :=
  contraction_coeff i 1

include hB in
theorem contraction_coeff_mul (i : ι) (a : B.obj.carrier) (p : OddCells B ι) :
    contraction B i (monomial B (fun _ : ι => 1) 0 a * p) =
      monomial B (fun _ : ι => 1) 0 a * contraction B i p := by
  rw [contraction_mul i p (monomial_mem_deg (hB a) (by simp : _ = (0 : ℤ))), contraction_coeff]
  simp

theorem contraction_gen_mul (i l : ι) (p : OddCells B ι) :
    contraction B i (gen B (fun _ : ι => 1) l * p) =
      (if l = i then p else 0) - gen B (fun _ : ι => 1) l * contraction B i p := by
  rw [contraction_mul i p (gen_mem_one l), contraction_gen, Int.negOnePow_one, Units.val_neg,
    Units.val_one, neg_one_smul, ← sub_eq_add_neg]
  split_ifs <;> simp

include hB in
theorem contraction_contraction (i j : ι) (p : OddCells B ι) :
    contraction B i (contraction B j p) + contraction B j (contraction B i p) = 0 := by
  induction p using induction_on with
  | one => rw [contraction_one, contraction_one, map_zero, map_zero, add_zero]
  | add p q hp hq =>
    simp only [map_add]
    rw [add_add_add_comm, hp, hq, add_zero]
  | coeff_mul a p hp =>
    simp only [contraction_coeff_mul hB, ← mul_add, hp, mul_zero]
  | gen_mul l p hp =>
    simp only [contraction_gen_mul, map_sub, apply_ite (contraction B i),
      apply_ite (contraction B j), map_zero]
    rw [eq_neg_of_add_eq_zero_left hp, mul_neg]
    abel

include hB in
theorem contraction_self (i : ι) (p : OddCells B ι) :
    contraction B i (contraction B i p) = 0 := by
  induction p using induction_on with
  | one => rw [contraction_one, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | coeff_mul a p hp => simp only [contraction_coeff_mul hB, hp, mul_zero]
  | gen_mul l p hp =>
    simp only [contraction_gen_mul, map_sub, apply_ite (contraction B i), map_zero, hp, mul_zero,
      sub_zero, sub_self]

include hB in
theorem coeffMap_contraction (g : B.obj.carrier →+ B.obj.carrier)
    (hg : ∀ a b, g (a * b) = g a * b + a * g b) (i : ι) (p : OddCells B ι) :
    coeffMap g (contraction B i p) = contraction B i (coeffMap g p) := by
  induction p using induction_on with
  | one =>
    have h := hg 1 1
    rw [mul_one, mul_one, one_mul, left_eq_add] at h
    rw [contraction_one, map_zero, FreeExtension.one_def, coeffMap_monomial, h, map_zero, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | coeff_mul a p hp =>
    simp only [contraction_coeff_mul hB, coeffMap_coeff_mul g hg, map_add, hp]
  | gen_mul l p hp =>
    simp only [contraction_gen_mul, map_sub, apply_ite (coeffMap g), map_zero,
      coeffMap_gen_mul hB, hp]

variable [Fintype ι]

include hB in
/-- A differential with values in the coefficients is the sum of the contractions. -/
theorem deriv_eq_sum {v : ι → OddCells B ι}
    (hv : ∀ l, v l ∈ deg B (fun _ : ι => 1) ((((fun _ : ι => 1) l : ℕ) : ℤ) - 1))
    {b : ι → B.obj.carrier} (hvb : ∀ l, v l = monomial B (fun _ : ι => 1) 0 (b l))
    (p : OddCells B ι) :
    deriv hv p = ∑ l, monomial B (fun _ : ι => 1) 0 (b l) * contraction B l p := by
  induction p using induction_on with
  | one => simp [FreeExtension.deriv_one, contraction_one]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | coeff_mul a p hp =>
    have hd : B.obj.d a = 0 := eq_zero_of_mem hB (by decide) (B.obj.d_mem (hB a))
    rw [deriv_mul _ _ (monomial_mem_deg (hB a) (by simp : _ = (0 : ℤ))), deriv_coeff, hd, hp,
      map_zero, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [contraction_coeff_mul hB, ← mul_assoc, ← mul_assoc, coeff_mul_comm hB]
  | gen_mul i p hp =>
    rw [deriv_mul _ _ (gen_mem_one i), deriv_gen, hvb, hp, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_one_smul, ← sub_eq_add_neg]
    simp only [contraction_gen_mul, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, gen_mul_coeff_mul hB]

theorem sum_gen_mul_contraction_monomial (e : ι →₀ ℕ) :
    ∑ l, gen B (fun _ : ι => 1) l * contraction B l (monomial B (fun _ : ι => 1) e 1) =
      weight (fun _ : ι => 1) e • monomial B (fun _ : ι => 1) e 1 := by
  induction e using Finsupp.induction with
  | zero =>
    rw [weight_zero, zero_smul, ← FreeExtension.one_def]
    simp [contraction_one]
  | single_add i r e _ hr0 ih =>
    clear hr0
    induction r with
    | zero => rwa [Finsupp.single_zero, zero_add]
    | succ r hr =>
      set e' := Finsupp.single i r + e with he'
      have hs : monomial B (fun _ : ι => 1) (Finsupp.single i (r + 1) + e) 1 =
          ((crossing (fun _ : ι => 1) (Finsupp.single i 1) e' : ℤ).negOnePow : ℤ) •
            (gen B (fun _ : ι => 1) i * monomial B (fun _ : ι => 1) e' 1) := by
        rw [gen, monomial_mul_monomial_of_mem _ _ _ (SetLike.one_mem_graded B.obj.deg), mul_zero,
          add_zero, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
          mul_one, he', ← add_assoc, ← Finsupp.single_add, add_comm 1 r]
      have hw : weight (fun _ : ι => 1) (Finsupp.single i (r + 1) + e) =
          weight (fun _ : ι => 1) e' + 1 := by
        simp [he', weight_add]
        omega
      rw [hs, hw]
      simp only [map_zsmul, mul_smul_comm, ← Finset.smul_sum, contraction_gen_mul, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [smul_comm _ (_ : ℤ), succ_nsmul']
      refine congrArg _ ?_
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ ?_
      rw [← mul_smul_comm, ← hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, gen_mul_gen l i, neg_mul, neg_neg, mul_assoc]

include hB in
/-- The Euler identity: on degree `q` the sum of the products of generators and contractions is
multiplication by `q`. -/
theorem sum_gen_mul_contraction {q : ℕ} {p : OddCells B ι}
    (hp : p ∈ deg B (fun _ : ι => 1) (q : ℤ)) :
    ∑ l, gen B (fun _ : ι => 1) l * contraction B l p = q • p := by
  refine FreeExtension.deg_induction
    (C := fun p => ∑ l, gen B (fun _ : ι => 1) l * contraction B l p = q • p) hp
    (by simp) (fun p p' h h' => by simp only [map_add, mul_add, Finset.sum_add_distrib, h, h',
      smul_add]) fun e a ha => ?_
  by_cases h : weight (fun _ : ι => 1) e = q
  · rw [monomial_eq_mul]
    simp only [contraction_coeff_mul hB, gen_mul_coeff_mul hB, ← Finset.mul_sum,
      sum_gen_mul_contraction_monomial, h, mul_smul_comm]
  · rw [eq_zero_of_mem hB (by omega) ha, map_zero]
    simp

section Values

variable {R : Type u} [CommRing R] [Algebra k R] (σ : R ≃ₐ[k] B.obj.carrier) {x : ι → R}
  {v : ι → OddCells B ι}
  (hv : ∀ l, v l ∈ deg B (fun _ : ι => 1) ((((fun _ : ι => 1) l : ℕ) : ℤ) - 1))
  (hvx : ∀ l, v l = monomial B (fun _ : ι => 1) 0 (σ (x l)))

include hB hvx in
/-- With derivations dual to the values of the differential, modulo their ideal, every cycle of
positive degree is a boundary. -/
theorem exists_deriv_eq_of_dual [IsNoetherianRing R] (δ : ι → Derivation k R R)
    (hδ : ∀ i, δ i (x i) - 1 ∈ Ideal.span (Set.range x))
    (hδ' : ∀ i j, i ≠ j → δ i (x j) ∈ Ideal.span (Set.range x))
    {q : ℕ} (hq : 1 ≤ q) {z : OddCells B ι} (hz : z ∈ deg B (fun _ : ι => 1) (q : ℤ))
    (hdz : deriv hv z = 0) :
    ∃ w ∈ deg B (fun _ : ι => 1) ((q : ℤ) + 1), deriv hv w = z := by
  classical
  let _ : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  let scalar : R →+* OddCells B ι :=
    (incl B (fun _ : ι => 1)).hom.toAlgHom.toRingHom.comp (σ : R →+* B.obj.carrier)
  let _ : Module R (OddCells B ι) := Module.compHom _ scalar
  have hsmul : ∀ (r : R) (p : OddCells B ι),
      r • p = monomial B (fun _ : ι => 1) 0 (σ r) * p := fun _ _ => rfl
  let _ : Finite (Exponent (fun _ : ι => 1)) :=
    Finite.of_injective (fun e => (fun i => (⟨e.1 i, Nat.lt_succ_of_le (e.2 i odd_one)⟩ : Fin 2)))
      fun e e' h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  have : Module.Finite R (OddCells B ι) := by
    refine ⟨Submodule.fg_def.2 ⟨Set.range fun e : Exponent (fun _ : ι => 1) =>
      monomial B (fun _ : ι => 1) e.1 1, Set.finite_range _, ?_⟩⟩
    refine eq_top_iff.2 fun p _ => ?_
    induction p using induction_homogeneous with
    | zero => exact zero_mem _
    | add p p' h h' => exact add_mem (h trivial) (h' trivial)
    | mono e i a _ =>
      by_cases he : IsAllowed (fun _ : ι => 1) e
      · rw [monomial_eq_mul, ← σ.apply_symm_apply a, ← hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)
      · rw [monomial_of_not_isAllowed he]
        exact zero_mem _
  let ε := (Fintype.equivFin ι).symm
  let K : KoszulOperators (OddCells B ι) (Fintype.card ι) (1 : R) :=
    { c := fun i =>
        { toFun := contraction B (ε i)
          map_add' := map_add _
          map_smul' := fun r p => contraction_coeff_mul hB _ _ p }
      w := fun i =>
        { toFun := fun p => gen B (fun _ : ι => 1) (ε i) * p
          map_add' := mul_add _
          map_smul' := fun r p => gen_mul_coeff_mul hB _ _ p }
      c_c := fun i j => contraction_contraction hB (ε i) (ε j)
      c_self := fun i => contraction_self hB (ε i)
      c_w := fun i j p => by
        show contraction B (ε i) (gen B (fun _ : ι => 1) (ε j) * p) +
          gen B (fun _ : ι => 1) (ε j) * contraction B (ε i) p = if i = j then (1 : R) • p else 0
        rw [contraction_gen_mul, sub_add_cancel, one_smul]
        simp [EmbeddingLike.apply_eq_iff_eq, eq_comm] }
  have hd : ∀ p, K.d (x ∘ ε) (Fintype.card ι) p = deriv hv p := fun p => by
    rw [KoszulOperators.d_apply, deriv_eq_sum hB hv hvx]
    simp only [Fin.is_lt, Finset.filter_true]
    exact Fintype.sum_equiv ε _ _ fun i => rfl
  let deg' : ℕ → Submodule R (OddCells B ι) := fun q =>
    { carrier := deg B (fun _ : ι => 1) (q : ℤ)
      zero_mem' := zero_mem _
      add_mem' := add_mem
      smul_mem' := fun r p hp => by
        have h := SetLike.mul_mem_graded
          (monomial_mem_deg (hB (σ r)) (e := 0) (by simp : _ = (0 : ℤ)) :
            monomial B (fun _ : ι => 1) 0 (σ r) ∈ deg B (fun _ : ι => 1) 0) hp
        rwa [zero_add] at h }
  let g : ι → B.obj.carrier →+ B.obj.carrier := fun i =>
    (σ.toLinearMap ∘ₗ (δ i).toLinearMap ∘ₗ σ.symm.toLinearMap).toAddMonoidHom
  have hg : ∀ i a b, g i (a * b) = g i a * b + a * g i b := fun i a b => by
    show σ (δ i (σ.symm (a * b))) = σ (δ i (σ.symm a)) * b + a * σ (δ i (σ.symm b))
    rw [map_mul, (δ i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm (σ.symm b), map_add, map_mul,
      map_mul, σ.apply_symm_apply, σ.apply_symm_apply, add_comm]
  have hrange : Set.range (x ∘ ε) = Set.range x := ε.surjective.range_comp x
  obtain ⟨w, hw, hwz⟩ := K.exists_d_eq_of_dual (x := x ∘ ε)
    (fun i => (δ (ε i)).restrictScalars ℤ)
    (fun i j => by
      rw [hrange]
      split_ifs with h
      · subst h
        exact hδ (ε i)
      · simpa using hδ' (ε i) (ε j) (ε.injective.ne h))
    (fun i => coeffMap (g (ε i)))
    (fun i r p => by
      rw [hsmul, hsmul, hsmul, coeffMap_coeff_mul _ (hg (ε i))]
      simp [g])
    (fun i j p => coeffMap_contraction hB _ (hg (ε i)) (ε j) p) deg'
    (fun i q p hp => coeffMap_mem hB _ hp)
    (fun i q p hp => by
      have h := SetLike.mul_mem_graded (gen_mem_one (B := B) (ε i)) hp
      rwa [add_comm, ← Nat.cast_succ] at h)
    (fun q p hp => by
      rw [hd]
      have h := deriv_mem hv hp
      rwa [Nat.cast_succ, add_sub_cancel_right] at h)
    (fun q p hp => by
      rw [Nat.cast_smul_eq_nsmul R q p, ← sum_gen_mul_contraction hB hp]
      exact Fintype.sum_equiv ε _ _ fun i => rfl)
    hq hz ((hd z).trans hdz)
  refine ⟨w, ?_, (hd w).symm.trans hwz⟩
  have h : w ∈ deg B (fun _ : ι => 1) ((q + 1 : ℕ) : ℤ) := hw
  rwa [Nat.cast_succ] at h

include hB hvx in
/-- If every cycle of degree one is a boundary, the relations between the values of the
differential have coefficients in the ideal of the values. -/
theorem mem_span_of_exact
    (hexact : ∀ z ∈ deg B (fun _ : ι => 1) 1, deriv hv z = 0 → ∃ w, deriv hv w = z)
    {r : ι → R} (hr : ∑ l, r l * x l = 0) (l : ι) : r l ∈ Ideal.span (Set.range x) := by
  classical
  let z : OddCells B ι :=
    ∑ j, monomial B (fun _ : ι => 1) 0 (σ (r j)) * gen B (fun _ : ι => 1) j
  have hz : z ∈ deg B (fun _ : ι => 1) 1 := sum_mem fun j _ => by
    have h := SetLike.mul_mem_graded
      (monomial_mem_deg (hB (σ (r j))) (e := 0) (by simp : _ = (0 : ℤ)) :
        monomial B (fun _ : ι => 1) 0 (σ (r j)) ∈ deg B (fun _ : ι => 1) 0)
      (gen_mem_one (B := B) j)
    rwa [zero_add] at h
  have hc : ∀ i, contraction B i z = monomial B (fun _ : ι => 1) 0 (σ (r i)) := fun i => by
    simp only [z, map_sum, contraction_coeff_mul hB]
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [← mul_one (gen B (fun _ : ι => 1) i), contraction_gen_mul, if_pos rfl, contraction_one,
        mul_zero, sub_zero, mul_one]
    · rw [← mul_one (gen B (fun _ : ι => 1) j), contraction_gen_mul, if_neg hj, contraction_one,
        mul_zero, sub_zero, mul_zero]
  have hdz : deriv hv z = 0 := by
    simp only [deriv_eq_sum hB hv hvx, hc, monomial_zero_mul, ← map_mul, ← map_sum]
    rw [Finset.sum_congr rfl fun i _ => mul_comm (x i) (r i), hr, map_zero, map_zero]
  obtain ⟨w, hw⟩ := hexact z hz hdz
  let e₀ : Exponent (fun _ : ι => 1) := ⟨0, isAllowed_zero⟩
  have hcoeff : ∀ a (p : OddCells B ι),
      coeff e₀ (monomial B (fun _ : ι => 1) 0 a * p) = a * coeff e₀ p := fun a p => by
    induction p using induction_homogeneous with
    | zero => simp
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
    | mono e i b _ =>
      rw [monomial_zero_mul]
      by_cases he : e = e₀.1
      · subst he
        rw [coeff_monomial_self, coeff_monomial_self]
      · rw [coeff_monomial_of_ne he, coeff_monomial_of_ne he, mul_zero]
  have key : r l = ∑ j, x j * σ.symm (coeff e₀ (contraction B l (contraction B j w))) := by
    apply σ.injective
    have h := congrArg (coeff e₀) (hc l)
    rw [← hw, deriv_eq_sum hB hv hvx, map_sum, map_sum] at h
    simp only [contraction_coeff_mul hB, hcoeff] at h
    rw [show coeff e₀ (monomial B (fun _ : ι => 1) 0 (σ (r l))) = σ (r l) from
      coeff_monomial_self e₀ _] at h
    simp only [map_sum, map_mul, σ.apply_symm_apply, h]
  rw [key]
  exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

end Values

end DerivedGeometry.Koszul
