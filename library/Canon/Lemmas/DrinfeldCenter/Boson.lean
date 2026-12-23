import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.BosonOfTrivialMugerCenter
import Canon.TensorCat.Integral

/-!
# A boson of prime order in the Drinfeld centre of a fusion category of dimension `p ^ a * q ^ b`

* `TensorCat.DrinfeldCenter.exists_isInvertible_prime_order_braiding_eq_id`: the Drinfeld centre
  of an integral fusion category of Frobenius–Perron dimension `p ^ a * q ^ b > 1`, over an
  algebraically closed field of characteristic zero, has an invertible object, not isomorphic
  to the unit object, of prime order, whose braiding with itself is the identity.

The centre is an integral braided fusion category of dimension `p ^ (2 a) * q ^ (2 b)` with
trivial Müger centre.  If it is pointed, a simple object over the unit object of the category
does it (`TensorCat.DrinfeldCenter.exists_boson_of_isPointed`); if not,
`TensorCat.exists_isInvertible_braiding_self_eq_id_of_hasTrivialMugerCenter` gives an invertible
object that braids trivially with itself, and a tensor power of it has prime order
(`TensorCat.exists_prime_order_boson`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **A boson of prime order in the Drinfeld centre.** The Drinfeld centre of an integral fusion
category of Frobenius–Perron dimension `p ^ a * q ^ b > 1`, for primes `p` and `q`, over an
algebraically closed field of characteristic zero, has an invertible object `g`, not isomorphic
to the unit object, of prime order `l`, whose braiding with itself is the identity. -/
theorem DrinfeldCenter.exists_isInvertible_prime_order_braiding_eq_id (hC : IsIntegral k C)
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hab : 0 < a + b)
    (h : FPdimCat k C = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    ∃ (g : DrinfeldCenter C) (l : ℕ), l.Prime ∧ IsInvertible g ∧
      IsEmpty (g ≅ 𝟙_ (DrinfeldCenter C)) ∧
      Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)) ∧
      (β_ g g).hom = 𝟙 (g ⊗ g) := by
  obtain ⟨-, hint⟩ := hC
  have hCf : IsFusion k C := inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  by_cases hpt : IsPointed (DrinfeldCenter C)
  · -- the pointed case
    have h1 : 1 < FPdimCat k C := by
      rw [h]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hpa : (1 : ℝ) ≤ (p : ℝ) ^ a := one_le_pow₀ hp1.le
      have hqb : (1 : ℝ) ≤ (q : ℝ) ^ b := one_le_pow₀ hq1.le
      rcases Nat.eq_zero_or_pos a with ha | ha
      · have hb : b ≠ 0 := by omega
        have : (1 : ℝ) < (q : ℝ) ^ b := one_lt_pow₀ hq1 hb
        nlinarith
      · have : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ hp1 ha.ne'
        nlinarith
    obtain ⟨g, l, hl, hg, hg1, hgl, hβ, -⟩ := DrinfeldCenter.exists_boson_of_isPointed k hpt h1
    exact ⟨g, l, hl, hg, hg1, hgl, hβ⟩
  · -- the centre is integral, of dimension `p ^ (2 a) * q ^ (2 b)`, with trivial Müger centre
    have hintZ : ∀ X : DrinfeldCenter C, ∃ n : ℤ, FPdim X = n := fun X => by
      obtain ⟨ab, hab'⟩ := IsLocallyFinite.abelian (k := k) (C := C)
      subst hab'
      have h1 : PreservesFiniteLimits (DrinfeldCenter.forget C) :=
        preservesFiniteLimits_of_isSemisimple k _
      have h2 : PreservesFiniteColimits (DrinfeldCenter.forget C) :=
        preservesFiniteColimits_of_isSemisimple k _
      obtain ⟨n, hn⟩ := hint ((DrinfeldCenter.forget C).obj X)
      exact ⟨n, by rw [← hn, FrobeniusPerron.FPdim_map_obj k k (DrinfeldCenter.forget C) X]⟩
    have hM : HasTrivialMugerCenter (DrinfeldCenter C) :=
      DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hCf
    have hdim : FPdimCat k (DrinfeldCenter C) = (p : ℝ) ^ (2 * a) * (q : ℝ) ^ (2 * b) := by
      rw [DrinfeldCenter.FPdimCat_eq_sq k, h]
      ring
    obtain ⟨g, hg, hg1, hβ⟩ :=
      exists_isInvertible_braiding_self_eq_id_of_hasTrivialMugerCenter k hintZ hM hpt p q
        (2 * a) (2 * b) hp hq hdim
    exact exists_prime_order_boson k hg hg1 hβ

end TensorCat
