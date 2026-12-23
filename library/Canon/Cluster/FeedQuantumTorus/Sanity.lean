import Canon.Cluster.FeedQuantumTorus
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.QuantumTorus.Presentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the quantum torus algebra of a feed

The quantum torus algebra of a feed is given by generators and relations. The tests give the
arithmetic of the exponents `D * ε̂ k l`, the relations in the forms in which they are used, the
universal property, and an isomorphism with the based quantum torus of the lattice `ℤ ^ I`
over the Laurent polynomials `ℤ[T;T⁻¹]`, which shows that the presentation does not collapse:
`q ^ (1 / D)` has infinite order and `X k` and `X l` commute only if `ε k l = 0`. The involution
is determined by its values on the generators, it is of order two, and no homomorphism and no
anti-homomorphism fixing `q ^ (1 / D)` could take its place. The last tests read the
presentation and the involution off the two components of the pair `QuantumTorus i`.
-/

namespace Cluster.Feed

namespace QuantumTorus

open FreeAlgebra MulOpposite

variable {I : Type*} [Finite I]

section Exponents

/-- Every `d k` divides the least common multiple `D`. -/
theorem dvd_lcmD (i : Feed I) (k : I) : i.d k ∣ lcmD i :=
  Finset.dvd_lcm (f := id) ((Set.finite_range i.d).mem_toFinset.mpr (Set.mem_range_self k))

/-- The number `D` divides exactly the common multiples of the `d k`. -/
theorem lcmD_dvd_iff (i : Feed I) (n : ℕ) : lcmD i ∣ n ↔ ∀ k, i.d k ∣ n := by
  rw [lcmD, Finset.lcm_dvd_iff]
  simp

/-- The number `D` is positive. -/
theorem lcmD_pos (i : Feed I) : 0 < lcmD i := by
  rw [Nat.pos_iff_ne_zero, lcmD, Ne, Finset.lcm_eq_zero_iff]
  simpa using fun k => (i.d_pos k).ne'

/-- On a finite type with a chosen enumeration, `D` is the least common multiple of the family
`d`. -/
theorem lcmD_eq_univ_lcm [Fintype I] (i : Feed I) : lcmD i = Finset.univ.lcm i.d :=
  Nat.dvd_antisymm ((lcmD_dvd_iff i _).mpr fun k => Finset.dvd_lcm (Finset.mem_univ k))
    (Finset.lcm_dvd fun k _ => dvd_lcmD i k)

/-- If `I` is empty then `D = 1`. -/
theorem lcmD_of_isEmpty [IsEmpty I] (i : Feed I) : lcmD i = 1 :=
  Nat.dvd_one.mp ((lcmD_dvd_iff i 1).mpr isEmptyElim)

/-- If every `d k` is `1` then `D = 1`. -/
theorem lcmD_of_d_eq_one (i : Feed I) (h : ∀ k, i.d k = 1) : lcmD i = 1 :=
  Nat.dvd_one.mp ((lcmD_dvd_iff i 1).mpr fun k => (h k).dvd)

/-- The integer `scaledSkew i k l` is `D * ε̂ k l`, for the rational number
`ε̂ k l = ε k l / d l`. -/
theorem scaledSkew_cast (i : Feed I) (k l : I) :
    (scaledSkew i k l : ℚ) = lcmD i * ((i.ε k l : ℚ) / i.d l) := by
  rw [scaledSkew, Int.cast_mul, Int.cast_natCast, Nat.cast_div (dvd_lcmD i l)
    (by exact_mod_cast (i.d_pos l).ne')]
  ring

/-- The integers `D * ε̂ k l` form a skew-symmetric matrix. -/
theorem scaledSkew_swap (i : Feed I) (k l : I) : scaledSkew i l k = -scaledSkew i k l := by
  have h : (scaledSkew i l k : ℚ) = -(scaledSkew i k l : ℚ) := by
    rw [scaledSkew_cast, scaledSkew_cast, i.skew l k]
    ring
  exact_mod_cast h

/-- If every `d k` is `1` then `D * ε̂ k l = ε k l`. -/
theorem scaledSkew_of_d_eq_one (i : Feed I) (h : ∀ k, i.d k = 1) (k l : I) :
    scaledSkew i k l = i.ε k l := by
  rw [scaledSkew, lcmD_of_d_eq_one i h, h l]
  simp

/-- The integer `D * ε̂ k l` vanishes exactly when `ε k l` does. -/
theorem scaledSkew_eq_zero_iff (i : Feed I) (k l : I) : scaledSkew i k l = 0 ↔ i.ε k l = 0 := by
  have h : 0 < lcmD i / i.d l :=
    Nat.div_pos (Nat.le_of_dvd (lcmD_pos i) (dvd_lcmD i l)) (i.d_pos l)
  rw [scaledSkew, mul_eq_zero, or_iff_left (by exact_mod_cast h.ne')]

end Exponents

section Relations

/-- The generator `q ^ (1 / D)` is central in the quantum torus algebra. -/
theorem qRoot_central (i : Feed I) (x : Carrier i) :
    (qRoot i : Carrier i) * x = x * qRoot i := by
  obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (Rel i) x
  change (qRoot i : Carrier i) * mk i y = mk i y * qRoot i
  refine FreeAlgebra.induction ℤ _ (fun r => ?_) (fun s => ?_) (fun a b ha hb => ?_)
    (fun a b ha hb => ?_) y
  · rw [eq_intCast (algebraMap ℤ (FreeAlgebra ℤ (Option I ⊕ Option I))) r, map_intCast]
    exact (Int.cast_commute r _).symm.eq
  · exact (map_mul (mk i) _ _).symm.trans <|
      (RingQuot.mkRingHom_rel (r := Rel i) (Or.inr (Or.inl ⟨s, rfl, rfl⟩))).trans
        (map_mul (mk i) _ _)
  · rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  · rw [map_add, mul_add, add_mul, ha, hb]

/-- The commutation rule in the form `X k * X l = q ^ (2 * ε̂ k l) * (X l * X k)`. -/
theorem X_mul_X (i : Feed I) (k l : I) :
    X i k * X i l = qRoot i ^ (2 * scaledSkew i k l) * (X i l * X i k) := by
  have h := qRoot_zpow_mul_X_mul_X i k l
  rw [scaledSkew_swap i k l, neg_neg] at h
  have h1 : X i k * X i l =
      qRoot i ^ scaledSkew i k l * (qRoot i ^ (-scaledSkew i k l) * X i k * X i l) := by
    group
  rw [h1, h]
  group

/-- The commutation rule with the rational exponent: if the integer `n` is `2 * D * ε̂ k l`,
where `ε̂ k l = ε k l / d l`, then `X k * X l = (q ^ (1 / D)) ^ n * (X l * X k)`. -/
theorem X_mul_X_of_cast (i : Feed I) (k l : I) (n : ℤ)
    (h : (n : ℚ) = 2 * (lcmD i * ((i.ε k l : ℚ) / i.d l))) :
    X i k * X i l = qRoot i ^ n * (X i l * X i k) := by
  have hn : (n : ℚ) = ((2 * scaledSkew i k l : ℤ) : ℚ) := by
    rw [h, Int.cast_mul, scaledSkew_cast]
    norm_num
  rw [Int.cast_injective hn, X_mul_X]

/-- If every `d k` is `1`, so that `D = 1` and `q ^ (1 / D) = q`, the commutation rule is
`X k * X l = q ^ (2 * ε k l) * (X l * X k)`. -/
theorem X_mul_X_of_d_eq_one (i : Feed I) (h : ∀ k, i.d k = 1) (k l : I) :
    X i k * X i l = qRoot i ^ (2 * i.ε k l) * (X i l * X i k) := by
  rw [X_mul_X, scaledSkew_of_d_eq_one i h]

/-- The commutation rule through `q = (q ^ (1 / D)) ^ D` and the integer matrix `ε`:
`X k * (X l) ^ (d l) = q ^ (2 * ε k l) * ((X l) ^ (d l) * X k)`. -/
theorem X_mul_X_pow (i : Feed I) (k l : I) :
    X i k * X i l ^ i.d l = (qRoot i ^ lcmD i) ^ (2 * i.ε k l) * (X i l ^ i.d l * X i k) := by
  have hz : ∀ g : (Carrier i)ˣ, Commute (qRoot i) g := fun g =>
    Units.ext (qRoot_central i g)
  have h := Skein.QuantumTorus.zpow_mul_zpow_of_central (qRoot i) (X i k) (X i l) hz
    (2 * scaledSkew i k l) (X_mul_X i k l) 1 (i.d l)
  have hd : (i.d l : ℤ) * ((lcmD i / i.d l : ℕ) : ℤ) = lcmD i := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_lcmD i l)
  rw [zpow_one, zpow_natCast] at h
  rw [h, ← zpow_natCast (qRoot i) (lcmD i), ← zpow_mul]
  congr 2
  rw [scaledSkew, ← hd]
  ring

end Relations

section Universal

variable {B : Type*} [Ring B]

/-- The homomorphism given by units `u k` and `t` sends `X k` to `u k`. -/
theorem lift_X (i : Feed I) (u : I → Bˣ) (t : Bˣ) (ht : ∀ k, Commute t (u k))
    (hu : ∀ k l, t ^ (-scaledSkew i k l) * u k * u l = t ^ (-scaledSkew i l k) * u l * u k)
    (k : I) : lift i u t ht hu (X i k) = u k := by
  change RingQuot.lift _ (RingQuot.mkRingHom (Rel i) (ι ℤ (Sum.inl (some k)))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

/-- The homomorphism given by units `u k` and `t` sends `q ^ (1 / D)` to `t`. -/
theorem lift_qRoot (i : Feed I) (u : I → Bˣ) (t : Bˣ) (ht : ∀ k, Commute t (u k))
    (hu : ∀ k l, t ^ (-scaledSkew i k l) * u k * u l = t ^ (-scaledSkew i l k) * u l * u k) :
    lift i u t ht hu (qRoot i) = t := by
  change RingQuot.lift _ (RingQuot.mkRingHom (Rel i) (ι ℤ (Sum.inl none))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

/-- Two ring homomorphisms from the quantum torus algebra that agree on every `X k` and on
`q ^ (1 / D)` are equal: the algebra is generated by these elements and their inverses. -/
theorem ringHom_ext (i : Feed I) {f g : Carrier i →+* B} (hX : ∀ k, f (X i k) = g (X i k))
    (hq : f (qRoot i) = g (qRoot i)) : f = g := by
  have hgen : ∀ c : Option I, Units.map (f : Carrier i →* B) (gen i c) =
      Units.map (g : Carrier i →* B) (gen i c) := by
    rintro (_ | k)
    · exact Units.ext hq
    · exact Units.ext (hX k)
  refine RingQuot.ringQuot_ext f g (RingHom.ext fun y => ?_)
  have h := FreeAlgebra.hom_ext (f := (f.comp (mk i)).toIntAlgHom)
    (g := (g.comp (mk i)).toIntAlgHom) (funext fun s => ?_)
  · exact DFunLike.congr_fun h y
  · rcases s with c | c
    · exact congrArg Units.val (hgen c)
    · exact congrArg (fun v : Bˣ => ((v⁻¹ : Bˣ) : B)) (hgen c)

/-- The presentation of the quantum torus algebra: units `u k` and `t` of a ring such that `t`
commutes with every `u k` and `t ^ (-(D * ε̂ k l)) * u k * u l = t ^ (-(D * ε̂ l k)) * u l * u k`
are the images of the `X k` and of `q ^ (1 / D)` under exactly one ring homomorphism. -/
theorem existsUnique_ringHom (i : Feed I) (u : I → Bˣ) (t : Bˣ) (ht : ∀ k, Commute t (u k))
    (hu : ∀ k l, t ^ (-scaledSkew i k l) * u k * u l = t ^ (-scaledSkew i l k) * u l * u k) :
    ∃! f : Carrier i →+* B, (∀ k, f (X i k) = u k) ∧ f (qRoot i) = t :=
  ⟨lift i u t ht hu, ⟨lift_X i u t ht hu, lift_qRoot i u t ht hu⟩, fun _ hf =>
    ringHom_ext i (fun k => (hf.1 k).trans (lift_X i u t ht hu k).symm)
      (hf.2.trans (lift_qRoot i u t ht hu).symm)⟩

/-- The specialisation at `q ^ (1 / D) = -1`: since the exponents `2 * D * ε̂ k l` of the
commutation rule are even, there is a ring homomorphism to the integers sending `q ^ (1 / D)`
to `-1` and every `X k` to `1`. -/
theorem exists_ringHom_neg_one (i : Feed I) :
    ∃ f : Carrier i →+* ℤ, (∀ k, f (X i k) = 1) ∧ f (qRoot i) = -1 := by
  have hu : ∀ k l : I, (-1 : ℤˣ) ^ (-scaledSkew i k l) * 1 * 1 =
      (-1 : ℤˣ) ^ (-scaledSkew i l k) * 1 * 1 := by
    intro k l
    rw [scaledSkew_swap i k l, neg_neg, zpow_neg, Int.units_inv_eq_self]
  exact ⟨lift i (fun _ => 1) (-1) (fun _ => Commute.one_right _) hu,
    fun k => by rw [lift_X]; rfl, by rw [lift_qRoot]; rfl⟩

end Universal

section Laurent

open LaurentPolynomial

/-- The variable `T` as a unit of the ring `ℤ[T;T⁻¹]` of integral Laurent polynomials. -/
noncomputable def tUnit : ℤ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- The powers of the unit `tUnit` are the monomials `T n`. -/
theorem tUnit_zpow (n : ℤ) : ((tUnit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, T_add]
    rfl
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
    rfl

/-- The homomorphism from the Laurent polynomials to the quantum torus algebra that sends the
variable `T` to `q ^ (1 / D)`. -/
noncomputable def laurentHom (i : Feed I) : ℤ[T;T⁻¹] →ₐ[ℤ] Carrier i :=
  AddMonoidAlgebra.lift ℤ (Carrier i) ℤ
    ((Units.coeHom (Carrier i)).comp (zpowersHom (Carrier i)ˣ (qRoot i)))

/-- The homomorphism `laurentHom` sends `T n` to the `n`-th power of `q ^ (1 / D)`. -/
theorem laurentHom_T (i : Feed I) (n : ℤ) :
    laurentHom i (T n) = ((qRoot i ^ n : (Carrier i)ˣ) : Carrier i) := by
  rw [laurentHom, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The image of `laurentHom` is central. -/
theorem laurentHom_central (i : Feed I) (c : ℤ[T;T⁻¹]) (x : Carrier i) :
    laurentHom i c * x = x * laurentHom i c := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, laurentHom_T, eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a, map_intCast]
    exact ((Int.cast_commute a x).mul_left
      (Commute.units_zpow_left (show Commute ((qRoot i : (Carrier i)ˣ) : Carrier i) x
        from qRoot_central i x) n)).eq

end Laurent

section Model

open LaurentPolynomial Skein

variable [Fintype I] [DecidableEq I]

/-- The based quantum torus of a feed: the quantum torus over `ℤ[T;T⁻¹]` of the lattice `ℤ ^ I`
with the form whose matrix is `D * ε̂`, in which the generators `e a` form a basis and
`e a * e b = T ^ (D * ε̂ (a, b)) • e (a + b)`. -/
abbrev Model (i : Feed I) : Type _ :=
  Skein.QuantumTorus ℤ[T;T⁻¹] tUnit (TorusModel.form (Matrix.of (scaledSkew i)))

omit [DecidableEq I] in
/-- The form with matrix `D * ε̂` is skew-symmetric. -/
theorem modelForm_swap (i : Feed I) (a b : I → ℤ) :
    TorusModel.form (Matrix.of (scaledSkew i)) b a =
      -TorusModel.form (Matrix.of (scaledSkew i)) a b := by
  simp only [TorusModel.form_apply, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [scaledSkew_swap i k l]
  ring

/-- The homomorphism from the quantum torus algebra to the based quantum torus that sends
`X k` to the basis vector of the `k`-th basis vector of the lattice and `q ^ (1 / D)` to
`T`. -/
noncomputable def toModel (i : Feed I) : Carrier i →+* Model i :=
  lift i (fun k => QuantumTorus.eUnit tUnit _ (Pi.single k 1))
    (Units.map (algebraMap ℤ[T;T⁻¹] (Model i) : ℤ[T;T⁻¹] →* Model i) tUnit)
    (fun k => Commute.units_of_val (Algebra.commute_algebraMap_left _ _)) fun k l => by
      refine Units.ext ?_
      rw [← map_zpow, ← map_zpow, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
        Units.coe_map, Units.coe_map, MonoidHom.coe_coe, QuantumTorus.coe_eUnit,
        QuantumTorus.coe_eUnit, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc,
        smul_mul_assoc, QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, smul_smul, smul_smul,
        ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, TorusModel.form_single,
        TorusModel.form_single, Matrix.of_apply, Matrix.of_apply, neg_add_cancel,
        neg_add_cancel, add_comm (Pi.single l 1)]

/-- The homomorphism to the based quantum torus sends `X k` to the basis vector of the `k`-th
basis vector of the lattice. -/
theorem toModel_X (i : Feed I) (k : I) :
    toModel i (X i k) = QuantumTorus.e tUnit _ (Pi.single k 1) := by
  rw [toModel, lift_X, QuantumTorus.coe_eUnit]

/-- The homomorphism to the based quantum torus sends `q ^ (1 / D)` to `T`. -/
theorem toModel_qRoot (i : Feed I) :
    toModel i (qRoot i) = algebraMap ℤ[T;T⁻¹] (Model i) (T 1) := by
  rw [toModel, lift_qRoot]
  rfl

/-- The homomorphism to the based quantum torus sends the `n`-th power of `q ^ (1 / D)` to
`T ^ n`. -/
theorem toModel_qRoot_zpow (i : Feed I) (n : ℤ) :
    toModel i ((qRoot i ^ n : (Carrier i)ˣ) : Carrier i) =
      algebraMap ℤ[T;T⁻¹] (Model i) (T n) := by
  have h2 : Units.map (toModel i : Carrier i →* Model i) (qRoot i) =
      Units.map (algebraMap ℤ[T;T⁻¹] (Model i) : ℤ[T;T⁻¹] →* Model i) tUnit :=
    Units.ext (toModel_qRoot i)
  have h3 := congrArg (fun v : (Model i)ˣ => ((v ^ n : (Model i)ˣ) : Model i)) h2
  simp only [← map_zpow, Units.coe_map, MonoidHom.coe_coe, tUnit_zpow] at h3
  exact h3

/-- The quantum torus algebra of a feed is isomorphic to the based quantum torus over
`ℤ[T;T⁻¹]` of the lattice `ℤ ^ I` with the form `D * ε̂`, by the homomorphism sending `X k` to
the basis vector of the `k`-th basis vector and `q ^ (1 / D)` to `T`. So the quantum torus
algebra is free over `ℤ[q ^ (1 / D), q ^ (-1 / D)]` on the monomials in the `X k`. -/
theorem toModel_bijective (i : Feed I) : Function.Bijective (toModel i) := by
  let _ : Algebra ℤ[T;T⁻¹] (Carrier i) :=
    (laurentHom i : ℤ[T;T⁻¹] →+* Carrier i).toAlgebra' (laurentHom_central i)
  have hsmul : ∀ (c : ℤ[T;T⁻¹]) (x : Carrier i), c • x = laurentHom i c * x := fun c x =>
    Algebra.smul_def c x
  have hu : ∀ k l : I, ((X i k : (Carrier i)ˣ) : Carrier i) * X i l =
      ((tUnit ^ (2 * TorusModel.form (Matrix.of (scaledSkew i)) (Pi.single k 1)
        (Pi.single l 1)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        (((X i l : (Carrier i)ˣ) : Carrier i) * X i k) := by
    intro k l
    rw [hsmul, tUnit_zpow, laurentHom_T, TorusModel.form_single, Matrix.of_apply,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, X_mul_X]
  obtain ⟨ψ, hψ⟩ := QuantumTorus.exists_algHom_single tUnit
    (TorusModel.form (Matrix.of (scaledSkew i))) (modelForm_swap i) (X i) hu
  have hc : ∀ c : ℤ[T;T⁻¹], toModel i (laurentHom i c) = algebraMap ℤ[T;T⁻¹] (Model i) c := by
    intro c
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, map_mul, map_mul, laurentHom_T, toModel_qRoot_zpow,
        eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a, map_intCast, map_intCast, map_intCast]
  have h1 : ∀ x, ψ (toModel i x) = x := by
    have h : (ψ : Model i →+* Carrier i).comp (toModel i) = RingHom.id _ := by
      refine ringHom_ext i (fun k => ?_) ?_
      · change ψ (toModel i (X i k)) = X i k
        rw [toModel_X, hψ]
      · change ψ (toModel i (qRoot i)) = qRoot i
        rw [toModel_qRoot, AlgHom.commutes]
        change laurentHom i (T 1) = _
        rw [laurentHom_T, zpow_one]
    exact fun x => DFunLike.congr_fun h x
  have h2 : ∀ y, toModel i (ψ y) = y := by
    let χ : Model i →ₐ[ℤ[T;T⁻¹]] Model i :=
      { (toModel i).comp (ψ : Model i →+* Carrier i) with
        commutes' := fun c => by
          change toModel i (ψ (algebraMap ℤ[T;T⁻¹] (Model i) c)) = _
          rw [AlgHom.commutes]
          exact hc c }
    have h : χ = AlgHom.id ℤ[T;T⁻¹] (Model i) :=
      QuantumTorus.algHom_ext_single tUnit _ fun k => by
        change toModel i (ψ (QuantumTorus.e tUnit _ (Pi.single k 1))) = _
        rw [hψ, toModel_X]
        rfl
    exact fun y => DFunLike.congr_fun h y
  exact ⟨Function.LeftInverse.injective h1, fun y => ⟨ψ y, h2 y⟩⟩

end Model

section NonDegenerate

open LaurentPolynomial Skein

/-- The powers of `q ^ (1 / D)` are pairwise distinct: `q ^ (1 / D)` has infinite order. -/
theorem qRoot_zpow_injective (i : Feed I) : Function.Injective fun n : ℤ => qRoot i ^ n := by
  cases nonempty_fintype I
  classical
  intro m n h
  have h1 : algebraMap ℤ[T;T⁻¹] (Model i) (T m) = algebraMap ℤ[T;T⁻¹] (Model i) (T n) := by
    rw [← toModel_qRoot_zpow, ← toModel_qRoot_zpow]
    exact congrArg (fun v : (Carrier i)ˣ => toModel i v) h
  have h2 := congrArg (QuantumTorus.coeff tUnit (TorusModel.form (Matrix.of (scaledSkew i)))) h1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← QuantumTorus.e_zero,
    map_smul, map_smul, QuantumTorus.coeff_e, Finsupp.smul_single, Finsupp.smul_single,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  have h3 := congrArg LaurentPolynomial.degree (Finsupp.single_injective _ h2)
  rw [degree_T, degree_T] at h3
  exact WithBot.coe_injective h3

/-- The generators `X k` and `X l` commute exactly when `ε k l = 0`. -/
theorem X_mul_X_comm_iff (i : Feed I) (k l : I) :
    X i k * X i l = X i l * X i k ↔ i.ε k l = 0 := by
  rw [X_mul_X, ← scaledSkew_eq_zero_iff, mul_eq_right]
  constructor
  · intro h
    have h1 : qRoot i ^ (2 * scaledSkew i k l) = qRoot i ^ (0 : ℤ) := by rw [h, zpow_zero]
    have h2 : 2 * scaledSkew i k l = 0 := qRoot_zpow_injective i h1
    omega
  · intro h
    rw [h, mul_zero, zpow_zero]

/-- The generators `X k` are pairwise distinct. -/
theorem X_injective (i : Feed I) : Function.Injective (X i) := by
  cases nonempty_fintype I
  classical
  intro k l h
  have h1 : QuantumTorus.e tUnit (TorusModel.form (Matrix.of (scaledSkew i)))
      (Pi.single k (1 : ℤ)) = QuantumTorus.e tUnit _ (Pi.single l 1) := by
    rw [← toModel_X, ← toModel_X, h]
  have h2 := congrFun (QuantumTorus.e_injective h1) k
  by_contra hkl
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl] at h2
  exact one_ne_zero h2

end NonDegenerate

section Star

/-- The involution fixes every `X k`. -/
theorem star_X (i : Feed I) (k : I) :
    starHom i (X i k) = op ((X i k : (Carrier i)ˣ) : Carrier i) := by
  rw [starHom, lift_X]
  rfl

/-- The involution sends `q ^ (1 / D)` to `q ^ (-1 / D)`. -/
theorem star_qRoot (i : Feed I) :
    starHom i (qRoot i) = op (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) := by
  rw [starHom, lift_qRoot]
  rfl

/-- The involution sends `q ^ (-1 / D)` to `q ^ (1 / D)`. -/
theorem star_qRoot_inv (i : Feed I) :
    starHom i (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) =
      op ((qRoot i : (Carrier i)ˣ) : Carrier i) := by
  have h1 : starHom i (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) *
      op (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) = 1 := by
    rw [← star_qRoot, ← map_mul, Units.inv_mul, map_one]
  calc starHom i (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i)
      = starHom i (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) *
          (op (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) *
            op ((qRoot i : (Carrier i)ˣ) : Carrier i)) := by
        rw [← op_mul, Units.mul_inv, op_one, mul_one]
    _ = op ((qRoot i : (Carrier i)ˣ) : Carrier i) := by
        rw [← mul_assoc, h1, one_mul]

/-- The involution sends `q = (q ^ (1 / D)) ^ D` to `q⁻¹`. -/
theorem star_q (i : Feed I) :
    starHom i ((qRoot i ^ lcmD i : (Carrier i)ˣ) : Carrier i) =
      op (((qRoot i ^ lcmD i)⁻¹ : (Carrier i)ˣ) : Carrier i) := by
  rw [Units.val_pow_eq_pow_val, map_pow, star_qRoot, ← op_pow, ← Units.val_pow_eq_pow_val,
    inv_pow]

/-- The involution reverses products: `*(a * b) = (*b) * (*a)`. -/
theorem star_mul_rev (i : Feed I) (a b : Carrier i) :
    (starHom i (a * b)).unop = (starHom i b).unop * (starHom i a).unop := by
  rw [map_mul, unop_mul]

/-- The involution is of order two. -/
theorem star_star (i : Feed I) (x : Carrier i) : (starHom i (starHom i x).unop).unop = x := by
  have h : (RingEquiv.opOp (Carrier i)).symm.toRingHom.comp
      ((RingHom.op (starHom i)).comp (starHom i)) = RingHom.id (Carrier i) := by
    refine ringHom_ext i (fun k => ?_) ?_
    · change (starHom i (starHom i (X i k)).unop).unop = X i k
      rw [star_X, unop_op, star_X, unop_op]
    · change (starHom i (starHom i (qRoot i)).unop).unop = qRoot i
      rw [star_qRoot, unop_op, star_qRoot_inv, unop_op]
  exact DFunLike.congr_fun h x

/-- The involution is a bijection from the quantum torus algebra onto its opposite ring: it is
an anti-automorphism. -/
theorem star_bijective (i : Feed I) : Function.Bijective (starHom i) :=
  ⟨fun x y h => by rw [← star_star i x, ← star_star i y, h],
    fun y => ⟨(starHom i y.unop).unop, unop_injective (star_star i y.unop)⟩⟩

/-- The involution is the only ring homomorphism to the opposite ring that fixes every `X k` and
sends `q ^ (1 / D)` to `q ^ (-1 / D)`. -/
theorem star_unique (i : Feed I) (f : Carrier i →+* (Carrier i)ᵐᵒᵖ)
    (hX : ∀ k, f (X i k) = op ((X i k : (Carrier i)ˣ) : Carrier i))
    (hq : f (qRoot i) = op (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i)) :
    f = starHom i :=
  ringHom_ext i (fun k => (hX k).trans (star_X i k).symm) (hq.trans (star_qRoot i).symm)

/-- The involution cannot be a ring homomorphism: if `ε k l ≠ 0` for some `k` and `l`, no ring
endomorphism of the quantum torus algebra fixes every `X k` and sends `q ^ (1 / D)` to
`q ^ (-1 / D)`. -/
theorem not_exists_ringHom_X_qRoot_inv (i : Feed I) (k l : I) (h : i.ε k l ≠ 0) :
    ¬ ∃ f : Carrier i →+* Carrier i, (∀ k, f (X i k) = X i k) ∧
      f (qRoot i) = ((qRoot i)⁻¹ : (Carrier i)ˣ) := by
  rintro ⟨f, hX, hq⟩
  have hXu : ∀ k, Units.map (f : Carrier i →* Carrier i) (X i k) = X i k := fun k =>
    Units.ext (hX k)
  have hqu : Units.map (f : Carrier i →* Carrier i) (qRoot i) = (qRoot i)⁻¹ :=
    Units.ext hq
  have h1 := congrArg (Units.map (f : Carrier i →* Carrier i)) (X_mul_X i k l)
  rw [map_mul, map_mul, map_zpow, map_mul, hXu, hXu, hqu, X_mul_X i k l, inv_zpow,
    ← zpow_neg] at h1
  have h2 : 2 * scaledSkew i k l = -(2 * scaledSkew i k l) :=
    qRoot_zpow_injective i (mul_right_cancel h1)
  exact h ((scaledSkew_eq_zero_iff i k l).mp (by omega))

/-- The involution must invert `q ^ (1 / D)`: if `ε k l ≠ 0` for some `k` and `l`, no ring
homomorphism to the opposite ring fixes every `X k` and `q ^ (1 / D)`. -/
theorem not_exists_ringHom_op_X_qRoot (i : Feed I) (k l : I) (h : i.ε k l ≠ 0) :
    ¬ ∃ f : Carrier i →+* (Carrier i)ᵐᵒᵖ,
      (∀ k, f (X i k) = op ((X i k : (Carrier i)ˣ) : Carrier i)) ∧
        f (qRoot i) = op ((qRoot i : (Carrier i)ˣ) : Carrier i) := by
  rintro ⟨f, hX, hq⟩
  let φ : (Carrier i)ˣ →* ((Carrier i)ˣ)ᵐᵒᵖ :=
    (Units.opEquiv : ((Carrier i)ᵐᵒᵖ)ˣ ≃* ((Carrier i)ˣ)ᵐᵒᵖ).toMonoidHom.comp
      (Units.map (f : Carrier i →* (Carrier i)ᵐᵒᵖ))
  have hφX : ∀ k, φ (X i k) = op (X i k) := fun k =>
    unop_injective (Units.ext (by simp [φ, hX]))
  have hφq : φ (qRoot i) = op (qRoot i) := unop_injective (Units.ext (by simp [φ, hq]))
  have h1 := congrArg φ (X_mul_X i k l)
  rw [map_mul, map_mul, map_zpow, map_mul, hφX, hφX, hφq, ← op_mul, ← op_mul, ← op_zpow,
    ← op_mul] at h1
  have h2 : X i l * X i k = X i k * X i l * qRoot i ^ (2 * scaledSkew i k l) := op_injective h1
  have hc0 : Commute (qRoot i) (X i l * X i k) := Units.ext (qRoot_central i _)
  have hc : Commute (qRoot i ^ (2 * scaledSkew i k l)) (X i l * X i k) := hc0.zpow_left _
  rw [X_mul_X i k l, mul_assoc, ← hc.eq, ← mul_assoc, ← zpow_add] at h2
  have h3 : 2 * scaledSkew i k l + 2 * scaledSkew i k l = 0 :=
    qRoot_zpow_injective i ((mul_eq_right.mp h2.symm).trans (zpow_zero _).symm)
  exact h ((scaledSkew_eq_zero_iff i k l).mp (by omega))

/-- The involution does not fix `q ^ (1 / D)`. -/
theorem star_qRoot_ne (i : Feed I) :
    starHom i (qRoot i) ≠ op ((qRoot i : (Carrier i)ˣ) : Carrier i) := by
  rw [star_qRoot]
  intro h
  have h1 : qRoot i ^ (-1 : ℤ) = qRoot i ^ (1 : ℤ) := by
    rw [zpow_neg_one, zpow_one]
    exact Units.ext (op_injective h)
  exact absurd (qRoot_zpow_injective i h1) (by norm_num)

/-- The involution sends the product `X k * X l` to `X l * X k`. -/
theorem star_X_mul_X (i : Feed I) (k l : I) :
    (starHom i ((X i k : Carrier i) * X i l)).unop = ((X i l * X i k : (Carrier i)ˣ) :
      Carrier i) := by
  rw [star_mul_rev, star_X, star_X, unop_op, unop_op, Units.val_mul]

/-- The involution fixes the product `X k * X l` exactly when `ε k l = 0`. -/
theorem star_X_mul_X_eq_iff (i : Feed I) (k l : I) :
    (starHom i ((X i k : Carrier i) * X i l)).unop = (X i k : Carrier i) * X i l ↔
      i.ε k l = 0 := by
  rw [star_X_mul_X, ← Units.val_mul, Units.val_inj, eq_comm, X_mul_X_comm_iff]

end Star

section Pair

variable {B : Type*} [Ring B]

/-- The ring of the pair `QuantumTorus i` has the presentation of the quantum torus algebra:
units `u k` and `t` of a ring such that `t` commutes with every `u k` and
`t ^ (-(D * ε̂ k l)) * u k * u l = t ^ (-(D * ε̂ l k)) * u l * u k` are the images of the `X k`
and of `q ^ (1 / D)` under exactly one ring homomorphism from it. -/
theorem fst_existsUnique_ringHom (i : Feed I) (u : I → Bˣ) (t : Bˣ) (ht : ∀ k, Commute t (u k))
    (hu : ∀ k l, t ^ (-scaledSkew i k l) * u k * u l = t ^ (-scaledSkew i l k) * u l * u k) :
    ∃! f : (QuantumTorus i).1 →+* B,
      (∀ k, f ((X i k : (Carrier i)ˣ) : Carrier i) = u k) ∧
        f ((qRoot i : (Carrier i)ˣ) : Carrier i) = t :=
  existsUnique_ringHom i u t ht hu

/-- The involution of the pair `QuantumTorus i` fixes every `X k`: `*X k = X k`. -/
theorem snd_X (i : Feed I) (k : I) :
    ((QuantumTorus i).2 ((X i k : (Carrier i)ˣ) : Carrier i)).unop =
      ((X i k : (Carrier i)ˣ) : Carrier i) :=
  congrArg unop (star_X i k)

/-- The involution of the pair `QuantumTorus i` sends `q ^ (1 / D)` to `q ^ (-1 / D)`. -/
theorem snd_qRoot (i : Feed I) :
    ((QuantumTorus i).2 ((qRoot i : (Carrier i)ˣ) : Carrier i)).unop =
      (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i) :=
  congrArg unop (star_qRoot i)

/-- The involution of the pair `QuantumTorus i` is of order two. -/
theorem snd_snd (i : Feed I) (x : Carrier i) :
    ((QuantumTorus i).2 ((QuantumTorus i).2 x).unop).unop = x :=
  star_star i x

/-- The involution of the pair `QuantumTorus i` is the only ring homomorphism from its ring to
the opposite ring that fixes every `X k` and sends `q ^ (1 / D)` to `q ^ (-1 / D)`. -/
theorem snd_unique (i : Feed I) (f : (QuantumTorus i).1 →+* ((QuantumTorus i).1)ᵐᵒᵖ)
    (hX : ∀ k, f ((X i k : (Carrier i)ˣ) : Carrier i) =
      op ((X i k : (Carrier i)ˣ) : Carrier i))
    (hq : f ((qRoot i : (Carrier i)ˣ) : Carrier i) =
      op (((qRoot i)⁻¹ : (Carrier i)ˣ) : Carrier i)) :
    f = (QuantumTorus i).2 :=
  star_unique i f hX hq

end Pair

section Examples

/-- The feed of type `B₂`: the matrix `ε` with rows `0, 2` and `-1, 0`, with `d = (1, 2)`, so
that `ε̂` has the rows `0, 1` and `-1, 0` and `D = 2`. -/
def b2 : Feed (Fin 2) where
  ε := !![0, 2; -1, 0]
  d := ![1, 2]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The feed with the matrix `ε` of rows `0, 1` and `-1, 0` and with `d = (2, 2)`, so that `ε̂`
has the rows `0, 1 / 2` and `-1 / 2, 0` and `D = 2`. -/
def half : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := ![2, 2]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> norm_num

/-- For the feed of type `B₂` the number `D` is `2`. -/
theorem lcmD_b2 : lcmD b2 = 2 := by
  rw [lcmD_eq_univ_lcm]
  rfl

/-- For the feed `half` the number `D` is `2`. -/
theorem lcmD_half : lcmD half = 2 := by
  rw [lcmD_eq_univ_lcm]
  rfl

/-- In the quantum torus algebra of the feed of type `B₂`, where `ε̂ 0 1 = 1`, the relation is
`X 0 * X 1 = q ^ 2 * (X 1 * X 0)` for `q = (q ^ (1 / D)) ^ D`. -/
theorem b2_X_mul_X :
    X b2 0 * X b2 1 = (qRoot b2 ^ lcmD b2) ^ (2 : ℤ) * (X b2 1 * X b2 0) := by
  rw [X_mul_X, ← zpow_natCast, ← zpow_mul, lcmD_b2, scaledSkew, lcmD_b2]
  rfl

/-- In the quantum torus algebra of the feed `half`, where `ε̂ 0 1 = 1 / 2`, the relation is
`X 0 * X 1 = q * (X 1 * X 0)` for `q = (q ^ (1 / D)) ^ D`. -/
theorem half_X_mul_X : X half 0 * X half 1 = qRoot half ^ lcmD half * (X half 1 * X half 0) := by
  rw [X_mul_X, ← zpow_natCast, lcmD_half, scaledSkew, lcmD_half]
  rfl

/-- In the quantum torus algebra of the feed `half` the relation is not the relation
`X 0 * X 1 = q ^ 2 * (X 1 * X 0)` of the feed with the same matrix `ε` and `d = (1, 1)`. -/
theorem half_X_mul_X_ne :
    X half 0 * X half 1 ≠ (qRoot half ^ lcmD half) ^ (2 : ℤ) * (X half 1 * X half 0) := by
  rw [half_X_mul_X, ← zpow_natCast, ← zpow_mul, lcmD_half]
  intro h
  have h1 := qRoot_zpow_injective half (mul_right_cancel h)
  norm_num at h1

/-- In the quantum torus algebra of the feed of type `B₂` the generators `X 0` and `X 1` do not
commute. -/
theorem b2_X_mul_X_ne : X b2 0 * X b2 1 ≠ X b2 1 * X b2 0 := fun h =>
  absurd ((X_mul_X_comm_iff b2 0 1).mp h) (by decide)

/-- In the quantum torus algebra of the feed of type `B₂` the involution sends `X 0 * X 1` to
`X 1 * X 0 = q⁻² * (X 0 * X 1)`, which is not `X 0 * X 1`. -/
theorem b2_star_X_mul_X :
    (starHom b2 ((X b2 0 : Carrier b2) * X b2 1)).unop =
        (((qRoot b2 ^ lcmD b2) ^ (-2 : ℤ) * (X b2 0 * X b2 1) : (Carrier b2)ˣ) :
          Carrier b2) ∧
      (starHom b2 ((X b2 0 : Carrier b2) * X b2 1)).unop ≠
        (X b2 0 : Carrier b2) * X b2 1 := by
  refine ⟨?_, fun h => absurd ((star_X_mul_X_eq_iff b2 0 1).mp h) (by decide)⟩
  rw [star_X_mul_X, b2_X_mul_X, ← mul_assoc, ← zpow_add]
  norm_num

/-- In the quantum torus algebra of the feed `half`, where `ε̂ 0 1 = 1 / 2`, the involution
sends `X 0 * X 1` to `X 1 * X 0 = q⁻¹ * (X 0 * X 1)`, and not to `q⁻² * (X 0 * X 1)`. -/
theorem half_star_X_mul_X :
    (starHom half ((X half 0 : Carrier half) * X half 1)).unop =
        (((qRoot half ^ lcmD half) ^ (-1 : ℤ) * (X half 0 * X half 1) : (Carrier half)ˣ) :
          Carrier half) ∧
      (starHom half ((X half 0 : Carrier half) * X half 1)).unop ≠
        (((qRoot half ^ lcmD half) ^ (-2 : ℤ) * (X half 0 * X half 1) : (Carrier half)ˣ) :
          Carrier half) := by
  have h1 : X half 1 * X half 0 = (qRoot half ^ lcmD half) ^ (-1 : ℤ) * (X half 0 * X half 1) := by
    rw [half_X_mul_X, ← mul_assoc, zpow_neg_one, inv_mul_cancel, one_mul]
  rw [star_X_mul_X]
  refine ⟨congrArg Units.val h1, fun h => ?_⟩
  have h2 := h1.symm.trans (Units.ext h)
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, lcmD_half] at h2
  have h3 := qRoot_zpow_injective half (mul_right_cancel h2)
  norm_num at h3

end Examples

end QuantumTorus

end Cluster.Feed
