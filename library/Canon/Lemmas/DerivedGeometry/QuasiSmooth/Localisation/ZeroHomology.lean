import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Algebra

/-!
# `H₀` of the algebra with an inverted cycle

The map `H₀(A) → H₀(algebra a)` is the localisation at the class of `a`: every class is an old one
times a power of the inverse, and an old class that dies is killed by a power of `[a]`.

* `DerivedGeometry.Localisation.isLocalization_zeroMap`: the statement.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)
  (G : FreeGenerators A)

include G in
/-- Every class of the localisation is an old one times a power of the inverse. -/
theorem exists_eq_mul_inverse_pow (h : (algebra a).zeroHomology) :
    ∃ (x : A.zeroHomology) (m : ℕ),
      h = zeroMap a x * (algebra a).toZeroHomology (inverse a) ^ m := by
  have h1 := mapZeroHomology_mul_inverse a G
  obtain ⟨r, hr, rfl⟩ := (generators a G).exists_classZero_eq h
  refine (generators a G).deg_induction
    (C := fun r => ∃ (x : A.zeroHomology) (m : ℕ), (generators a G).classZero r =
      zeroMap a x * (algebra a).toZeroHomology (inverse a) ^ m)
    ⟨1, 0, by simp⟩ ⟨0, 0, by simp⟩ ?_ (fun c r ⟨x, m, hx⟩ => ⟨c • x, m, by
      rw [map_smul, map_smul, hx, smul_mul_assoc]⟩) ?_ hr
  · rintro r r' ⟨x, m, hx⟩ ⟨x', m', hx'⟩
    refine ⟨x * A.toZeroHomology a ^ m' + x' * A.toZeroHomology a ^ m, m + m', ?_⟩
    have hpow : ∀ l : ℕ, zeroMap a (A.toZeroHomology a) ^ l *
        (algebra a).toZeroHomology (inverse a) ^ l = 1 := fun l => by
      rw [← mul_pow, h1, one_pow]
    rw [map_add (generators a G).classZero, hx, hx', map_add, map_mul, map_mul, map_pow, map_pow,
      pow_add, add_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_lhs => rw [← mul_one (zeroMap a x * _), ← hpow m']
      ring
    · conv_lhs => rw [← mul_one (zeroMap a x' * _), ← hpow m]
      ring
  · intro i hi r ⟨x, m, hx⟩
    rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
    · refine ⟨G.classZero (G.gen j) * x, m, ?_⟩
      rw [map_mul, hx, map_mul, gen_baseIndex, classZero_map _ G, mul_assoc]
    · refine ⟨x, m + 1, ?_⟩
      have hinv : (generators a G).classZero (inverse a).1 =
          (algebra a).toZeroHomology (inverse a) := congrArg (algebra a).toZeroHomology
        (Subtype.ext (DirectSum.decompose_of_mem_same _ (inverse a).2.1))
      rw [map_mul, hx, gen_inverseIndex, hinv, pow_succ]
      ring
    · rw [degree_inverterIndex] at hi
      omega

include G in
/-- An old class that dies in the localisation is killed by a power of the class of `a`. -/
theorem exists_pow_mul_eq_zero {x : A.zeroHomology} (hx : zeroMap a x = 0) :
    ∃ m : ℕ, A.toZeroHomology a ^ m * x = 0 := by
  obtain ⟨θ, hθ, -⟩ := exists_zeroHomology_hom a G
    (IsScalarTower.toAlgHom k A.zeroHomology (Localization.Away (A.toZeroHomology a)))
    (IsLocalization.Away.invSelf (A.toZeroHomology a)) (IsLocalization.Away.mul_invSelf _)
  have h : algebraMap A.zeroHomology (Localization.Away (A.toZeroHomology a)) x = 0 :=
    (DFunLike.congr_fun hθ x).symm.trans (by rw [AlgHom.comp_apply, hx, map_zero])
  obtain ⟨⟨-, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (A.toZeroHomology a)) _ x).1 h
  exact ⟨m, hm⟩

include G in
/-- **`H₀` of the localisation is the localisation of `H₀`** at the class of `a`. -/
theorem isLocalization_zeroMap :
    letI := (zeroMap a).toRingHom.toAlgebra
    IsLocalization.Away (A.toZeroHomology a) (algebra a).zeroHomology := by
  let := (zeroMap a).toRingHom.toAlgebra
  refine IsLocalization.Away.mk (A.toZeroHomology a) (isUnit_mapZeroHomology a G)
    (fun h => ?_) fun x y hxy => ?_
  · obtain ⟨x, m, rfl⟩ := exists_eq_mul_inverse_pow a G h
    refine ⟨m, x, ?_⟩
    show zeroMap a x * _ * zeroMap a (A.toZeroHomology a) ^ m = zeroMap a x
    rw [mul_assoc, ← mul_pow, mul_comm ((algebra a).toZeroHomology (inverse a)),
      mapZeroHomology_mul_inverse a G, one_pow, mul_one]
  · obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero a G (x := x - y)
      (by rw [map_sub, sub_eq_zero]; exact hxy)
    exact ⟨m, sub_eq_zero.1 ((mul_sub _ _ _).symm.trans hm)⟩

end DerivedGeometry.Localisation
