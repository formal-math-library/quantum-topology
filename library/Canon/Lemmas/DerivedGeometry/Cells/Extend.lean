import Canon.Lemmas.DerivedGeometry.Cells.FreeExtension
import Canon.Lemmas.DerivedGeometry.DGHom.AdjoinOdd

/-!
# Maps and derivations of free extensions

Over a `ℚ`-algebra a map of graded algebras out of a free extension is the same as a map on the
coefficients with homogeneous values on the generators. Applied to the algebra with an odd
square-zero element adjoined, this gives the derivations of degree `-1` that extend the
differential of the coefficients with prescribed values on the generators.

* `DerivedGeometry.FreeExtension.extend`: the map with given values on the generators.
* `DerivedGeometry.FreeExtension.deriv`: the derivation with given values on the generators.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.FreeExtension

variable {k : Type u} [CommRing k] {B S : CommDGAlgCat.{u} k} {ι : Type u} {n : ι → ℕ}
  [LinearOrder ι]

/-- The linear map with given values on the coefficients and the generators. -/
noncomputable def extendLinear (f : B.obj.carrier →ₐ[k] S.obj.carrier)
    (y : ι → S.obj.carrier) : FreeExtension B n →ₗ[k] S.obj.carrier :=
  Finsupp.lsum k fun e : Exponent n =>
    LinearMap.mulRight k (orderedMonomial y e.1) ∘ₗ f.toLinearMap

variable [Algebra ℚ k] (f : B.obj.carrier →ₐ[k] S.obj.carrier)
  (hf : ∀ {i : ℤ} {a : B.obj.carrier}, a ∈ B.obj.deg i → f a ∈ S.obj.deg i)
  {y : ι → S.obj.carrier} (hy : ∀ i, y i ∈ S.obj.deg (n i : ℤ))

include hy in
theorem extendLinear_monomial (e : ι →₀ ℕ) (a : B.obj.carrier) :
    extendLinear f y (monomial B n e a) = f a * orderedMonomial y e := by
  by_cases he : IsAllowed n e
  · rw [monomial_coe ⟨e, he⟩]
    exact Finsupp.lsum_single _ _ _ _
  · obtain ⟨i, hi, hei⟩ : ∃ i, Odd (n i) ∧ 2 ≤ e i := by
      simp only [IsAllowed, not_forall] at he
      obtain ⟨i, hi, hei⟩ := he
      exact ⟨i, hi, not_le.1 hei⟩
    rw [monomial_of_not_isAllowed he, map_zero, orderedMonomial_eq_zero hy hi hei, mul_zero]

include hy in
theorem extendLinear_coeff_mul (a : B.obj.carrier) (p : FreeExtension B n) :
    extendLinear f y (monomial B n 0 a * p) = f a * extendLinear f y p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | mono e i b hb =>
    rw [monomial_mul_monomial_of_mem 0 e a hb, crossing_zero_left, weight_zero]
    simp [extendLinear_monomial f hy, mul_assoc]

include hf hy in
theorem extendLinear_gen_mul (i : ι) (p : FreeExtension B n) :
    extendLinear f y (gen B n i * p) = y i * extendLinear f y p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | mono e j b hb =>
    have hxb : gen B n i * monomial B n 0 b =
        (((n i : ℤ) * j).negOnePow : ℤ) • (monomial B n 0 b * gen B n i) :=
      (freeExtension B n).property (gen_mem i) (monomial_mem_deg hb (by simp))
    have hx : gen B n i * orderedMonomial (gen B n) e =
        (degSign (insertExponent n i ((insert i e.support).sort (· ≤ ·)) e) : k) •
          orderedMonomial (gen B n) (e + Finsupp.single i 1) :=
      mul_orderedMonomial (A := freeExtension B n) gen_mem i e
    rw [monomial_eq_mul e b, ← orderedMonomial_gen, ← mul_assoc, hxb, zsmul_mul', mul_assoc, hx,
      mul_smul', orderedMonomial_gen, orderedMonomial_gen, ← monomial_eq_mul, ← monomial_eq_mul,
      map_zsmul, map_smul, extendLinear_monomial f hy, extendLinear_monomial f hy, ← mul_assoc,
      S.property (hy i) (hf hb), smul_mul_assoc, mul_assoc, mul_orderedMonomial hy,
      mul_smul_comm]

omit [Algebra ℚ k] in
theorem extendLinear_one : extendLinear f y (1 : FreeExtension B n) = 1 := by
  show extendLinear f y (monomial B n (⟨0, isAllowed_zero⟩ : Exponent n).1 1) = 1
  rw [monomial_coe]
  refine (Finsupp.lsum_single _ _ _ _).trans ?_
  simp [orderedMonomial]

include hf hy in
theorem extendLinear_mul (p q : FreeExtension B n) :
    extendLinear f y (p * q) = extendLinear f y p * extendLinear f y q := by
  induction p using induction_on generalizing q with
  | one => rw [one_mul, extendLinear_one, one_mul]
  | add p p' hp hp' => rw [add_mul, map_add, hp, hp', map_add, add_mul]
  | coeff_mul a p hp =>
    rw [mul_assoc, extendLinear_coeff_mul f hy, hp, extendLinear_coeff_mul f hy, mul_assoc]
  | gen_mul i p hp =>
    rw [mul_assoc, extendLinear_gen_mul f hf hy, hp, extendLinear_gen_mul f hf hy, mul_assoc]

/-- The map of graded algebras with given values on the coefficients and the generators. -/
noncomputable def extend : FreeExtension B n →ₐ[k] S.obj.carrier :=
  AlgHom.ofLinearMap (extendLinear f y) (extendLinear_one f) (extendLinear_mul f hf hy)

theorem extend_monomial (e : ι →₀ ℕ) (a : B.obj.carrier) :
    extend f hf hy (monomial B n e a) = f a * orderedMonomial y e :=
  extendLinear_monomial f hy e a

theorem extend_coeff (a : B.obj.carrier) : extend f hf hy (monomial B n 0 a) = f a := by
  rw [extend_monomial]
  simp [orderedMonomial]

theorem extend_gen (i : ι) : extend f hf hy (gen B n i) = y i := by
  rw [gen, extend_monomial]
  simp [orderedMonomial]

theorem extend_mem_deg {N : ℤ} {p : FreeExtension B n} (hp : p ∈ deg B n N) :
    extend f hf hy p ∈ S.obj.deg N := by
  refine deg_induction (C := fun p => extend f hf hy p ∈ S.obj.deg N) hp
    (by rw [map_zero]; exact zero_mem _)
    (fun p q h h' => by rw [map_add]; exact add_mem h h') fun e a ha => ?_
  rw [extend_monomial]
  have h := SetLike.mul_mem_graded (hf ha) (orderedMonomial_mem_deg hy e)
  rwa [show ((e.sum fun j r => r * n j : ℕ) : ℤ) = (weight n e : ℤ) from rfl,
    sub_add_cancel] at h

section Derivation

variable {v : ι → FreeExtension B n} (hv : ∀ i, v i ∈ deg B n ((n i : ℤ) - 1))

variable (B n) in
/-- The free extension with an odd square-zero cycle adjoined. -/
noncomputable abbrev oddTarget : CommDGAlgCat.{u} k :=
  adjoinOdd (freeExtension B n) 0 (zero_mem _) (map_zero _)

variable (v) in
/-- The values on the generators of the map that defines a derivation. -/
noncomputable def oddValue (i : ι) : (oddTarget B n).obj.carrier :=
  OddExtension.mk' (gen B n i) (v i)

variable (B n) in
/-- The coefficient part of the map into the extension by an odd element that defines a
derivation. -/
noncomputable def toOdd : B.obj.carrier →ₐ[k]
    (oddTarget B n).obj.carrier :=
  AlgHom.ofLinearMap
    { toFun := fun a => OddExtension.mk' (monomial B n 0 a) (monomial B n 0 (B.obj.d a))
      map_add' := fun a b => OddExtension.ext (map_add (monomial B n 0) a b)
        ((congrArg _ (map_add B.obj.d a b)).trans (map_add (monomial B n 0) _ _))
      map_smul' := fun c a => OddExtension.ext (map_smul (monomial B n 0) c a)
        ((congrArg _ (map_smul B.obj.d c a)).trans (map_smul (monomial B n 0) c _)) }
    (OddExtension.ext rfl
      ((congrArg (monomial B n 0) (DGAlgCat.d_unit B.obj)).trans (map_zero _)))
    fun a b => by
      let F := (incl B n).hom
      refine OddExtension.ext (map_mul F.toAlgHom a b) ?_
      show F.toAlgHom (B.obj.d (a * b)) = F.toAlgHom (B.obj.d a) * F.toAlgHom b +
        Twist.twist (freeExtension B n).obj (F.toAlgHom a) * F.toAlgHom (B.obj.d b)
      rw [Twist.d_mul, map_add, map_mul, map_mul, Twist.map_twist]

omit [Algebra ℚ k] in
theorem toOdd_mem {i : ℤ} {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) :
    toOdd B n a ∈ (oddTarget B n).obj.deg i :=
  ⟨monomial_mem_deg ha (by simp), monomial_mem_deg (B.obj.d_mem ha) (by simp)⟩

omit [Algebra ℚ k] in
include hv in
theorem oddValue_mem (i : ι) : oddValue v i ∈ (oddTarget B n).obj.deg (n i : ℤ) :=
  ⟨gen_mem i, hv i⟩

/-- The map into the extension by an odd element that defines a derivation. -/
noncomputable def derivHom : FreeExtension B n →ₐ[k]
    (oddTarget B n).obj.carrier :=
  extend (toOdd B n) toOdd_mem (oddValue_mem hv)

theorem derivHom_coeff (a : B.obj.carrier) :
    derivHom hv (monomial B n 0 a) = toOdd B n a :=
  extend_coeff (toOdd B n) toOdd_mem (oddValue_mem hv) a

theorem derivHom_gen (i : ι) : derivHom hv (gen B n i) = oddValue v i :=
  extend_gen (toOdd B n) toOdd_mem (oddValue_mem hv) i

theorem derivHom_mem {N : ℤ} {p : FreeExtension B n} (hp : p ∈ deg B n N) :
    derivHom hv p ∈ (oddTarget B n).obj.deg N :=
  extend_mem_deg (toOdd B n) toOdd_mem (oddValue_mem hv) hp

theorem derivHom_fst (p : FreeExtension B n) : (derivHom hv p).fst = p := by
  induction p using induction_on with
  | one => exact congrArg OddExtension.fst (map_one (derivHom hv))
  | add p q hp hq =>
    exact (congrArg OddExtension.fst (map_add (derivHom hv) p q)).trans
      ((congrArg₂ (· + ·) hp hq))
  | coeff_mul a p hp =>
    refine (congrArg OddExtension.fst (map_mul (derivHom hv) _ p)).trans ?_
    refine congrArg₂ (· * ·) ?_ hp
    exact congrArg OddExtension.fst (derivHom_coeff hv a)
  | gen_mul i p hp =>
    refine (congrArg OddExtension.fst (map_mul (derivHom hv) _ p)).trans ?_
    refine congrArg₂ (· * ·) ?_ hp
    exact congrArg OddExtension.fst (derivHom_gen hv i)

/-- The derivation with given values on the generators that extends the differential. -/
noncomputable def deriv : FreeExtension B n →ₗ[k] FreeExtension B n :=
  (LinearMap.snd k _ _ ∘ₗ (OddExtension.prodEquiv (R := (freeExtension B n).obj)).toLinearMap) ∘ₗ
    (derivHom hv).toLinearMap

theorem deriv_coeff (a : B.obj.carrier) :
    deriv hv (monomial B n 0 a) = monomial B n 0 (B.obj.d a) :=
  congrArg OddExtension.snd (derivHom_coeff hv a)

theorem deriv_gen (i : ι) : deriv hv (gen B n i) = v i :=
  congrArg OddExtension.snd (derivHom_gen hv i)

theorem deriv_mem {N : ℤ} {p : FreeExtension B n} (hp : p ∈ deg B n N) :
    deriv hv p ∈ deg B n (N - 1) :=
  (derivHom_mem hv hp).2

theorem deriv_mul {N : ℤ} {p : FreeExtension B n} (q : FreeExtension B n)
    (hp : p ∈ deg B n N) :
    deriv hv (p * q) = deriv hv p * q + (N.negOnePow : ℤ) • (p * deriv hv q) := by
  refine (congrArg OddExtension.snd (map_mul (derivHom hv) p q)).trans ?_
  show @HAdd.hAdd (FreeExtension B n) (FreeExtension B n) _ _
    (@HMul.hMul (FreeExtension B n) (FreeExtension B n) _ _ (deriv hv p) (derivHom hv q).fst)
    (@HMul.hMul (FreeExtension B n) (FreeExtension B n) _ _
      (Twist.twist (freeExtension B n).obj (derivHom hv p).fst) (deriv hv q)) = _
  rw [derivHom_fst, derivHom_fst,
    Twist.twist_apply (A := (freeExtension B n).obj) hp]
  exact congrArg (deriv hv p * q + ·) (zsmul_mul' _ p _)

theorem deriv_one : deriv hv (1 : FreeExtension B n) = 0 := by
  rw [one_def, deriv_coeff, DGAlgCat.d_unit, map_zero]

/-- The derivation squares to zero as soon as it kills the values on the generators. -/
theorem deriv_deriv (h : ∀ i, deriv hv (v i) = 0) (p : FreeExtension B n) :
    deriv hv (deriv hv p) = 0 := by
  have key : ∀ {N : ℤ} {x : FreeExtension B n}, x ∈ deg B n N → deriv hv (deriv hv x) = 0 →
      ∀ p, deriv hv (deriv hv p) = 0 → deriv hv (deriv hv (x * p)) = 0 := by
    intro N x hx hxx p hp
    rw [deriv_mul hv p hx, map_add, map_zsmul, deriv_mul hv p (deriv_mem hv hx), hxx, zero_mul,
      zero_add, deriv_mul hv (deriv hv p) hx, hp, mul_zero, smul_zero, add_zero,
      Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul,
      neg_add_cancel]
  induction p using induction_on with
  | one => rw [deriv_one, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | coeff_mul a p hp =>
    induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a a' ha ha' => rw [map_add, add_mul, map_add, map_add, ha, ha', add_zero]
    | @homogeneous j a =>
      refine key (monomial_mem_deg a.2 (by simp : j + weight n 0 = j)) ?_ p hp
      rw [deriv_coeff, deriv_coeff, B.obj.d_d, map_zero]
  | gen_mul i p hp =>
    refine key (gen_mem i) ?_ p hp
    rw [deriv_gen, h]

/-- A map of graded algebras that commutes with the derivation and a derivation `δ` of the target
on the coefficients and on the generators occurring in a term does so on that term. -/
theorem map_deriv_monomial (φ : FreeExtension B n →ₐ[k] S.obj.carrier)
    (hφ : ∀ {N : ℤ} {p : FreeExtension B n}, p ∈ deg B n N → φ p ∈ S.obj.deg N)
    (δ : S.obj.carrier →ₗ[k] S.obj.carrier)
    (hδ : ∀ {N : ℤ} {x : S.obj.carrier} (y : S.obj.carrier), x ∈ S.obj.deg N →
      δ (x * y) = δ x * y + (N.negOnePow : ℤ) • (x * δ y))
    (hB : ∀ a, φ (monomial B n 0 (B.obj.d a)) = δ (φ (monomial B n 0 a)))
    {e : ι →₀ ℕ} (hgen : ∀ i ∈ e.support, φ (v i) = δ (φ (gen B n i)))
    (a : B.obj.carrier) :
    φ (deriv hv (monomial B n e a)) = δ (φ (monomial B n e a)) := by
  let P (x : FreeExtension B n) : Prop :=
    (∃ N, x ∈ deg B n N) ∧ φ (deriv hv x) = δ (φ x)
  have key : ∀ x y, P x → φ (deriv hv y) = δ (φ y) → φ (deriv hv (x * y)) = δ (φ (x * y)) := by
    rintro x y ⟨⟨N, hx⟩, hxd⟩ hyd
    rw [deriv_mul hv y hx, map_add, map_zsmul, map_mul, map_mul, hxd, hyd, map_mul,
      hδ _ (hφ hx)]
  have mul : ∀ x y, P x → P y → P (x * y) := fun x y hx hy =>
    ⟨⟨_, SetLike.mul_mem_graded hx.1.choose_spec hy.1.choose_spec⟩, key x y hx hy.2⟩
  have one : P 1 :=
    ⟨⟨0, SetLike.one_mem_graded (deg B n)⟩, by
      have h := hδ (1 : S.obj.carrier) (SetLike.one_mem_graded S.obj.deg)
      simp only [mul_one, one_mul, Int.negOnePow_zero, Units.val_one, one_smul,
        left_eq_add] at h
      rw [deriv_one, map_zero, map_one, h]⟩
  have hmon : P (orderedMonomial (gen B n) e) := by
    refine List.prod_induction P mul one fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hgeni : P (gen B n i) :=
      ⟨⟨_, gen_mem i⟩, by rw [deriv_gen, hgen i ((Finset.mem_sort _).1 hi)]⟩
    induction e i with
    | zero => rw [pow_zero]; exact one
    | succ r ih => rw [pow_succ]; exact mul _ _ ih hgeni
  rw [monomial_eq_mul, ← orderedMonomial_gen]
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' => rw [map_add, add_mul, map_add, map_add, ha, ha', map_add, map_add]
  | @homogeneous j a =>
    exact key _ _ ⟨⟨j, monomial_mem_deg a.2 (by simp)⟩, by rw [deriv_coeff, hB]⟩ hmon.2

/-- A map of graded algebras that commutes with the derivation and a derivation `δ` of the target
on the coefficients and the generators does so everywhere. -/
theorem map_deriv (φ : FreeExtension B n →ₐ[k] S.obj.carrier)
    (hφ : ∀ {N : ℤ} {p : FreeExtension B n}, p ∈ deg B n N → φ p ∈ S.obj.deg N)
    (δ : S.obj.carrier →ₗ[k] S.obj.carrier)
    (hδ : ∀ {N : ℤ} {x : S.obj.carrier} (y : S.obj.carrier), x ∈ S.obj.deg N →
      δ (x * y) = δ x * y + (N.negOnePow : ℤ) • (x * δ y))
    (hB : ∀ a, φ (monomial B n 0 (B.obj.d a)) = δ (φ (monomial B n 0 a)))
    (hgen : ∀ i, φ (v i) = δ (φ (gen B n i))) (p : FreeExtension B n) :
    φ (deriv hv p) = δ (φ p) :=
  induction_homogeneous (C := fun p => φ (deriv hv p) = δ (φ p)) (by simp)
    (fun p q hp hq => by rw [map_add, map_add, hp, hq, map_add, map_add])
    (fun _ _ a _ => map_deriv_monomial hv φ hφ δ hδ hB (fun i _ => hgen i) a) p

end Derivation

end DerivedGeometry.FreeExtension
