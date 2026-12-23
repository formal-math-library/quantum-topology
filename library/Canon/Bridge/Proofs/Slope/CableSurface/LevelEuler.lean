import Canon.Other.Proofs.Lemmas.Knot.CableSurface.LevelEuler
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The Euler characteristic of the level sets in a cable space

A level set of `u ^ k` times the `m`-th power of the gap angle falls apart into those of the
exponents divided by their greatest common divisor. For coprime exponents it is the level set with
`m = 1` of the cable space in which the core coordinate has been replaced by an `m`-th root of it.

## Main results

* `Canon.CableSurface.hasEulerChar_levelMap`: for `k ≠ 0` and `m > 0` a level set has Euler
  characteristic `|k| (1 - q)`.
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ}

/-- The covering of the cable space by that of the parameters `(m p, q)`: the core coordinate is
raised to the power `m`. -/
def corePower (p : ℤ) (q m : ℕ) : C(space (m * p) q, space p q) :=
  ⟨fun x => ⟨(x.1.1 ^ m, x.1.2), x.2.1, by
    have h : orbitCoord p q (x.1.1 ^ m, x.1.2) = orbitCoord (m * p) q x.1 := by
      simp only [orbitCoord]
      rw [← zpow_natCast x.1.1, ← zpow_mul, mul_neg]
    rw [h]
    exact x.2.2⟩, by fun_prop⟩

theorem orbitCoord_corePower (m : ℕ) (x : space (m * p) q) :
    orbitCoord p q (corePower p q m x).1 = orbitCoord (m * p) q x.1 := by
  show (2 * x.1.2) ^ q * (((x.1.1 ^ m) ^ (-p) : Circle) : ℂ) = _
  rw [orbitCoord, ← zpow_natCast x.1.1, ← zpow_mul, mul_neg]

theorem gapAngle_corePower (m : ℕ) (x : space (m * p) q) :
    gapAngle p q (corePower p q m x) = gapAngle (m * p) q x :=
  congrArg unitDirection (Subtype.ext (congrArg gap (orbitCoord_corePower m x)))

/-- A level function after the covering is a power of one with `m = 1`. -/
theorem levelMap_corePower (k : ℤ) (m : ℕ) (x : space (m * p) q) :
    levelMap p q k m (corePower p q m x) = levelMap (m * p) q k 1 x ^ m := by
  show (x.1.1 ^ m) ^ k * gapAngle p q _ ^ (m : ℤ) = (x.1.1 ^ k * gapAngle _ q x ^ (1 : ℤ)) ^ m
  rw [gapAngle_corePower, zpow_one, mul_pow, zpow_natCast (gapAngle _ q x)]
  congr 1
  rw [← zpow_natCast x.1.1, ← zpow_natCast (x.1.1 ^ k), ← zpow_mul, ← zpow_mul]
  exact congrArg (x.1.1 ^ ·) (mul_comm (m : ℤ) k)

theorem isCompact_space (p : ℤ) (q : ℕ) : IsCompact (space p q) :=
  (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    (isClosed_space p q) fun _ hx => ⟨mem_univ _, mem_closedBall_zero_iff.2 hx.1⟩

/-- For coprime exponents a level set is one of those with `m = 1`. -/
theorem nonempty_levelHomeomorph {k : ℤ} {m : ℕ} (hm : 0 < m) (hkm : IsCoprime k (m : ℤ))
    (v : Circle) :
    Nonempty ((levelMap (m * p) q k 1 ⁻¹' {v}) ≃ₜ (levelMap p q k m ⁻¹' {v ^ m})) := by
  let φ : levelMap (m * p) q k 1 ⁻¹' {v} → levelMap p q k m ⁻¹' {v ^ m} := fun x =>
    ⟨corePower p q m x.1, show levelMap p q k m (corePower p q m x.1) = v ^ m by
      rw [levelMap_corePower, show levelMap (m * p) q k 1 x.1 = v from x.2]⟩
  obtain ⟨a, b, hab⟩ := hkm
  have key : ∀ η : Circle, η ^ m = 1 → (η ^ (-a)) ^ k = η⁻¹ := fun η hη => by
    have h : η ^ (b * m : ℤ) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, hη, one_zpow]
    rw [← zpow_mul, show -a * k = -1 + b * (m : ℤ) by linarith, zpow_add, h, mul_one, zpow_neg_one]
  have hinj : Function.Injective φ := by
    intro x y h
    have h0 : corePower p q m x.1 = corePower p q m y.1 := congrArg Subtype.val h
    have h' : (corePower p q m x.1).1 = (corePower p q m y.1).1 := congrArg Subtype.val h0
    have h1 : x.1.1.1 ^ m = y.1.1.1 ^ m := congrArg Prod.fst h'
    have h2 : x.1.1.2 = y.1.1.2 := (congrArg Prod.snd h' :)
    have hg : gapAngle (m * p) q x.1 = gapAngle (m * p) q y.1 := by
      rw [← gapAngle_corePower, ← gapAngle_corePower]
      rw [h0]
    have hx : x.1.1.1 ^ k * gapAngle (m * p) q x.1 ^ (1 : ℤ) = v := x.2
    have hy : y.1.1.1 ^ k * gapAngle (m * p) q y.1 ^ (1 : ℤ) = v := y.2
    rw [hg] at hx
    have h3 : x.1.1.1 ^ k = y.1.1.1 ^ k := mul_right_cancel (hx.trans hy.symm)
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ h2))
    have hx' : x.1.1.1 = (x.1.1.1 ^ k) ^ a * (x.1.1.1 ^ m) ^ b := by
      rw [← zpow_mul, ← zpow_natCast x.1.1.1, ← zpow_mul, ← zpow_add,
        show k * a + (m : ℤ) * b = 1 by linarith, zpow_one]
    have hy' : y.1.1.1 = (y.1.1.1 ^ k) ^ a * (y.1.1.1 ^ m) ^ b := by
      rw [← zpow_mul, ← zpow_natCast y.1.1.1, ← zpow_mul, ← zpow_add,
        show k * a + (m : ℤ) * b = 1 by linarith, zpow_one]
    rw [hx', hy', h1, h3]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨e⟩ := TorusLineFamily.exists_roots_equiv hm y.1.1.1
    set s := (e ⟨0, hm⟩).1
    have hs : s ^ m = y.1.1.1 := (e ⟨0, hm⟩).2
    set η := s ^ k * gapAngle p q y.1 / v
    have hη : η ^ m = 1 := by
      have hy : y.1.1.1 ^ k * gapAngle p q y.1 ^ (m : ℤ) = v ^ m := y.2
      rw [div_pow, mul_pow, ← zpow_natCast (s ^ k), ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
        hs, div_eq_one, ← zpow_natCast (gapAngle p q y.1), hy]
    set ζ := η ^ (-a)
    have hζm : ζ ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη, one_zpow]
    have horb : orbitCoord (m * p) q (s * ζ, y.1.1.2) = orbitCoord p q y.1.1 := by
      have e1 : (s * ζ) ^ (-((m : ℤ) * p)) = y.1.1.1 ^ (-p) := by
        rw [← mul_neg, zpow_mul, zpow_natCast, mul_pow, hζm, mul_one, hs]
      show (2 * y.1.1.2) ^ q * _ = (2 * y.1.1.2) ^ q * _
      rw [e1]
    let x : space (m * p) q := ⟨(s * ζ, y.1.1.2), y.1.2.1, by rw [horb]; exact y.1.2.2⟩
    have hφ : corePower p q m x = y.1 := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      show (s * ζ) ^ m = y.1.1.1
      rw [mul_pow, hζm, mul_one, hs]
    refine ⟨⟨x, ?_⟩, Subtype.ext hφ⟩
    show (s * ζ) ^ k * gapAngle (m * p) q x ^ (1 : ℤ) = v
    rw [zpow_one, ← gapAngle_corePower, hφ, mul_zpow, key η hη, mul_assoc, mul_comm η⁻¹,
      ← mul_assoc, ← div_eq_mul_inv, div_div_cancel]
  have : CompactSpace (levelMap (m * p) q k 1 ⁻¹' {v}) := by
    have := isCompact_iff_compactSpace.1 (isCompact_space (m * p) q)
    exact isCompact_iff_compactSpace.1
      (isClosed_singleton.preimage (levelMap (m * p) q k 1).continuous).isCompact
  exact ⟨(IsHomeomorph.homeomorph φ (isHomeomorph_iff_continuous_bijective.2
    ⟨((corePower p q m).continuous.comp continuous_subtype_val).subtype_mk _, hinj, hsurj⟩))⟩

/-- A level set of rate `k ≠ 0` has Euler characteristic `|k| (1 - q)`. -/
theorem hasEulerChar_levelMap (hq : 1 ≤ q) {k : ℤ} (hk : k ≠ 0) {m : ℕ} (hm : 0 < m)
    (v : Circle) : HasEulerChar (levelMap p q k m ⁻¹' {v}) (|k| * (1 - q)) := by
  classical
  set d := Int.gcd k m
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_left _ hk
  obtain ⟨k', hk'⟩ : (d : ℤ) ∣ k := Int.gcd_dvd_left _ _
  obtain ⟨m', hm'⟩ : d ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
  have hm0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · simp [hm', h] at hm
    · exact h
  have hk0 : k' ≠ 0 := by rintro rfl; simp [hk'] at hk
  have hco : IsCoprime k' (m' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h : Int.gcd ((d : ℤ) * k') ((d : ℤ) * m') = d := by
      rw [← hk', ← Nat.cast_mul, ← hm']
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hd (h.trans (mul_one d).symm)
  have hpow : ∀ x : space p q, levelMap p q k m x = levelMap p q k' m' x ^ d := fun x => by
    show x.1.1 ^ k * gapAngle p q x ^ (m : ℤ) =
      (x.1.1 ^ k' * gapAngle p q x ^ (m' : ℤ)) ^ d
    rw [mul_pow, ← zpow_natCast (x.1.1 ^ k'), ← zpow_natCast (gapAngle p q x ^ (m' : ℤ)),
      ← zpow_mul, ← zpow_mul, hk', hm', mul_comm (d : ℤ) k', Nat.cast_mul,
      mul_comm (d : ℤ) (m' : ℤ)]
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv hd v
  let A : Fin d → Set (levelMap p q k m ⁻¹' {v}) := fun i =>
    {x | levelMap p q k' m' x.1 = (r i).1}
  have hcl : ∀ i, IsClosed (A i) := fun i => isClosed_eq (by fun_prop) continuous_const
  have hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj =>
      hij (r.injective (Subtype.ext ((hi : _ = _).symm.trans hj)))
  have hcov : ∀ x : levelMap p q k m ⁻¹' {v}, ∃ i, x ∈ A i := fun x =>
    ⟨r.symm ⟨levelMap p q k' m' x.1, (hpow x.1).symm.trans x.2⟩, by simp [A]⟩
  have hA : ∀ i, IsOpen (A i) := fun i => by
    rw [show A i = (⋃ j : {j : Fin d // j ≠ i}, A j.1)ᶜ from Set.ext fun x => ?_]
    · exact (isClosed_iUnion_of_finite fun (j : {j : Fin d // j ≠ i}) => hcl j.1).isOpen_compl
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx j hj => Set.disjoint_left.1 (hdisj j.1 i j.2) hj hx, fun h => ?_⟩
      obtain ⟨j, hj⟩ := hcov x
      by_contra hi
      exact h ⟨j, fun e => hi (e ▸ hj)⟩ hj
  have hχ : ∀ i, HasEulerChar (A i) (|k'| * (1 - q)) := fun i => by
    obtain ⟨e'⟩ := TorusLineFamily.exists_roots_equiv hm0 (r i).1
    obtain ⟨φ⟩ := nonempty_levelHomeomorph (p := p) (q := q) hm0 hco (e' ⟨0, hm0⟩).1
    have h := (hasEulerChar_level (p := (m' : ℤ) * p) (v := (e' ⟨0, hm0⟩).1) hq hk0).of_homeomorph φ
    rw [(e' ⟨0, hm0⟩).2] at h
    exact h.of_homeomorph
      { toFun := fun x => ⟨⟨x.1, show levelMap p q k m x.1 = v by
            rw [hpow, show levelMap p q k' m' x.1 = (r i).1 from x.2, (r i).2]⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h := HasEulerChar.iUnion_sum A hA Finset.univ (fun i _ j _ hij => hdisj i j hij)
    (fun _ => |k'| * (1 - q)) fun i _ => hχ i
  have hu : (⋃ i ∈ (Finset.univ : Finset (Fin d)), A i) = univ :=
    eq_univ_of_forall fun x => by simpa using hcov x
  rw [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h.of_homeomorph (Homeomorph.Set.univ _) using 1
  rw [hk', abs_mul, Nat.abs_cast, mul_assoc]

end Canon.CableSurface

end
