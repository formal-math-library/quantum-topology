import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Torsion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The compatible systems of roots of unity and the finite adeles

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.exists_isPrimitiveRoot`: an algebraically closed field of
  characteristic zero has a compatible system of primitive roots of unity.
* `ComplementaryLemmas.RationalHomology.twistEquiv`: the isomorphism `𝔸_f(1) ≅ 𝔸_f` that it gives.
* `ComplementaryLemmas.RationalHomology.exists_tmul_eq_iff_twistEquiv`: it maps `Ẑ(1)` onto `Ẑ`.
-/

universe u

open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

/-- An algebraically closed field of characteristic zero has a compatible system of primitive roots
of unity. -/
theorem exists_isPrimitiveRoot (M : Type u) [Field M] [IsAlgClosed M] [CharZero M] :
    ∃ ζ : rootsOfUnityLimit M, ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n := by
  let r (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hr (n : ℕ+) : IsPrimitiveRoot (r n) n := Complex.isPrimitiveRoot_exp n n.ne_zero
  have hr' (n k : ℕ+) : r (n * k : ℕ+) ^ (k : ℕ) = r n := by
    have hk : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    simp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  let F := algebraicClosure ℚ ℂ
  have hF (n : ℕ+) : r n ∈ F :=
    mem_algebraicClosure_iff.2 (((hr n).isIntegral n.pos).tower_top.isAlgebraic)
  have : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ ℂ
  let φ : F →ₐ[ℚ] M := IsAlgClosed.lift
  let s (n : ℕ+) : M := φ ⟨r n, hF n⟩
  have hs (n : ℕ+) : IsPrimitiveRoot (s n) n :=
    (IsPrimitiveRoot.of_map_of_injective (f := F.val) (hr n) F.val.injective).map_of_injective
      φ.injective
  have hs' (n k : ℕ+) : s (n * k) ^ (k : ℕ) = s n := by
    rw [← map_pow]
    exact congrArg φ (Subtype.ext (hr' n k))
  let u (n : ℕ+) : Mˣ := ((hs n).isUnit n.ne_zero).unit
  have hu (n : ℕ+) : IsPrimitiveRoot (u n) n := IsPrimitiveRoot.coe_units_iff.1 (hs n)
  exact ⟨⟨u, fun n => (hu n).mem_rootsOfUnity, fun n k => Units.ext (hs' n k)⟩, hu⟩

variable {M : Type u} [Field M] {ζ : rootsOfUnityLimit M}

/-- The powers of a compatible system of primitive roots of unity. -/
def powersMap (ζ : rootsOfUnityLimit M) : ℤ →+ Additive (rootsOfUnityLimit M) :=
  zmultiplesHom _ (.ofMul ζ)

theorem powersMap_apply (m : ℤ) (n : ℕ+) : (powersMap ζ m).toMul.1 n = ζ.1 n ^ m :=
  rfl

theorem isTorsionMap_powersMap (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n) :
    IsTorsionMap (powersMap ζ) := by
  refine ⟨fun x => ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨fun n => ?_, hx.2⟩⟩, fun n m hm => ?_,
    fun n x hx => ?_⟩
  · simpa using hx.1 1
  · have h := hx.2 1 n
    rw [one_mul, hx.1] at h
    exact (mem_rootsOfUnity _ _).2 h
  · obtain ⟨k, hk⟩ := ((hζ n).zpow_eq_one_iff_dvd m).1 hm
    exact ⟨k, hk⟩
  · obtain ⟨i, -, hi⟩ := (hζ n).eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).2 hx)
    exact ⟨i, by rw [powersMap_apply, zpow_natCast, hi]⟩

variable {K : Type} [Field K] {ζ : rootsOfUnityLimit (AlgebraicClosure K)}

/-- `𝔸_f(1) ≅ 𝔸_f` given by a compatible system of primitive roots of unity. -/
def twistEquiv (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n) : AdelicTwist K ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] :=
  (coordEquiv (Module.Basis.singleton Unit ℤ) (isTorsionMap_powersMap hζ).isLimit).trans
    (LinearEquiv.funUnique Unit ℚ 𝔸ᶠ[ℤ, ℚ])

/-- It maps `Ẑ(1)` onto `Ẑ`. -/
theorem exists_tmul_eq_iff_twistEquiv (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n)
    (z : AdelicTwist K) : (∃ ξ, 1 ⊗ₜ ξ = z) ↔ twistEquiv hζ z ∈ integralSubring :=
  (exists_tmul_eq_iff_forall _ _).trans ⟨fun h => h (), fun h _ => h⟩

/-- The residue class modulo `n` of the image of a system with component `ζ_n^m` is `m`. -/
theorem twistEquiv_sub_mem (hζ : ∀ n : ℕ+, IsPrimitiveRoot (ζ.1 n) n)
    {ξ : rootsOfUnityLimit (AlgebraicClosure K)} {n : ℕ+} {m : ℤ} (h : ξ.1 n = ζ.1 n ^ m) :
    twistEquiv hζ (1 ⊗ₜ .ofMul ξ) - m ∈ multiples n := by
  have h' := coord_sub_repr_mem (Module.Basis.singleton Unit ℤ) (isTorsionMap_powersMap hζ)
    (t := .ofMul ξ) (l := m) h ()
  rw [Module.Basis.singleton_repr] at h'
  refine (congrArg (· ∈ multiples n) ?_).mp h'
  exact congrArg (· - (m : 𝔸ᶠ[ℤ, ℚ])) (congrFun (coordEquiv_tmul _ _ _) ()).symm

end ComplementaryLemmas.RationalHomology
