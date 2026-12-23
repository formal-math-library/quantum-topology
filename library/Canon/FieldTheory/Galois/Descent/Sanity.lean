import Canon.FieldTheory.Galois.Descent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for semilinear actions and their invariants

The Galois group acting on `L` and, coordinatewise, on `L^ι` gives semilinear actions whose
invariants are `k` and `k^ι`; for `ℂ/ℝ` the invariants of complex conjugation are the real
numbers, a real but not a complex subspace. The trivial action of `Gal(ℂ/ℝ)` on `ℂ` is not
semilinear.
-/

namespace SemilinearAction.Sanity

section General

variable {G L W : Type*} [Monoid G] [Semiring L] [MulSemiringAction G L] [AddCommMonoid W]
  [Module L W]

/-- A semilinear action is determined by its action map `g, w ↦ g w`. -/
theorem eq_of_act_eq (ρ ρ' : SemilinearAction G L W)
    (h : ∀ (g : G) (w : W), ρ.act g w = ρ'.act g w) : ρ = ρ' := by
  cases ρ
  cases ρ'
  congr 1
  exact MonoidHom.ext fun g => AddMonoidHom.ext fun w => h g w

/-- A map `f : G → W → W` is the action map of a semilinear action exactly when the identity
acts trivially, `g h` acts as `g` after `h`, each `g` is additive, and `g (ℓ w) = (g ℓ) (g w)`. -/
theorem exists_act_eq_iff (f : G → W → W) :
    (∃ ρ : SemilinearAction G L W, ∀ (g : G) (w : W), ρ.act g w = f g w) ↔
      (∀ w : W, f 1 w = w) ∧ (∀ (g h : G) (w : W), f (g * h) w = f g (f h w)) ∧
        (∀ (g : G) (v w : W), f g (v + w) = f g v + f g w) ∧
          ∀ (g : G) (ℓ : L) (w : W), f g (ℓ • w) = (g • ℓ) • f g w := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun w => ?_, fun g h w => ?_, fun g v w => ?_, fun g ℓ w => ?_⟩
    · rw [← hρ, map_one]
      rfl
    · rw [← hρ, ← hρ, ← hρ, map_mul]
      rfl
    · rw [← hρ, ← hρ, ← hρ, map_add]
    · rw [← hρ, ← hρ, ρ.map_smul]
  · rintro ⟨h1, h2, h3, h4⟩
    have h0 : ∀ g : G, f g 0 = 0 := fun g => by
      have h := h4 g 0 0
      rwa [zero_smul, smul_zero, zero_smul] at h
    exact ⟨{ act := { toFun := fun g => { toFun := f g, map_zero' := h0 g, map_add' := h3 g }
                      map_one' := AddMonoidHom.ext fun w => h1 w
                      map_mul' := fun g h => AddMonoidHom.ext fun w => h2 g h w }
             map_smul := fun g ℓ w => h4 g ℓ w }, fun _ _ => rfl⟩

/-- Membership in the invariants: fixed by every element of `G`. -/
theorem mem_invariants_iff (k : Type*) [CommSemiring k] [Algebra k L] [SMulCommClass G k L]
    [Module k W] [IsScalarTower k L W] (ρ : SemilinearAction G L W) (w : W) :
    w ∈ ρ.invariants k ↔ ∀ g : G, ρ.act g w = w :=
  Iff.rfl

end General

/-- The action of `G` on `L` itself, `g, x ↦ g x`, is semilinear. -/
def regular (G L : Type*) [Monoid G] [Semiring L] [MulSemiringAction G L] :
    SemilinearAction G L L where
  act := DistribMulAction.toAddMonoidEnd G L
  map_smul := fun g ℓ w => smul_mul' g ℓ w

/-- The coordinatewise action of `G` on `L^ι` is semilinear. -/
def coordinatewise (G L ι : Type*) [Monoid G] [Semiring L] [MulSemiringAction G L] :
    SemilinearAction G L (ι → L) where
  act := DistribMulAction.toAddMonoidEnd G (ι → L)
  map_smul := fun g ℓ v => funext fun i => smul_mul' g ℓ (v i)

section GaloisGroup

variable (k L : Type*) [Field k] [Field L] [Algebra k L] {W : Type*} [AddCommGroup W]
  [Module L W] [Module k W] [IsScalarTower k L W]

/-- For a field extension `L/k` with automorphism group `G` (the Galois group when `L/k` is
Galois) and an `L`-vector space `W` with a semilinear action of `G`, a vector lies in `W^G`
exactly when every element of `G` fixes it. -/
theorem mem_invariants_galois_iff (ρ : SemilinearAction (L ≃ₐ[k] L) L W) (w : W) :
    w ∈ ρ.invariants k ↔ ∀ σ : L ≃ₐ[k] L, ρ.act σ w = w :=
  Iff.rfl

/-- The `k`-vector space structure of `W^G` is that of `W`. -/
theorem coe_smul_add_invariants (ρ : SemilinearAction (L ≃ₐ[k] L) L W) (c : k)
    (v w : ρ.invariants k) : ((c • v + w : ρ.invariants k) : W) = c • (v : W) + (w : W) :=
  rfl

/-- The invariants are the fixed points of the action `g, w ↦ g w` of the group on the set `W`. -/
theorem coe_invariants_eq_fixedPoints (ρ : SemilinearAction (L ≃ₐ[k] L) L W) :
    (ρ.invariants k : Set W) =
      @MulAction.fixedPoints (L ≃ₐ[k] L) W _ (MulAction.compHom W ρ.act) :=
  rfl

end GaloisGroup

section Galois

variable (k L : Type*) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

/-- The invariants of the Galois group acting on `L` are the ground field: `L^G = k`. -/
theorem mem_invariants_regular_iff (x : L) :
    x ∈ (regular (L ≃ₐ[k] L) L).invariants k ↔ x ∈ Set.range (algebraMap k L) :=
  (IsGalois.mem_range_algebraMap_iff_fixed x).symm

/-- The invariants of the coordinatewise action of the Galois group on `L^ι` are the vectors
with all coordinates in the ground field: `(L^ι)^G = k^ι`. -/
theorem mem_invariants_coordinatewise_iff {ι : Type*} (v : ι → L) :
    v ∈ (coordinatewise (L ≃ₐ[k] L) L ι).invariants k ↔
      ∀ i, v i ∈ Set.range (algebraMap k L) := by
  simp only [IsGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h i σ => congrFun (h σ) i, fun h σ => funext fun i => h i σ⟩

end Galois

section Complex

/-- `ℂ/ℝ` is a finite Galois extension. -/
theorem isGalois_real_complex : FiniteDimensional ℝ ℂ ∧ IsGalois ℝ ℂ := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  exact ⟨inferInstance, inferInstance⟩

/-- The Galois group of `ℂ/ℝ` acting on `ℂ` by `σ, w ↦ σ w` is a semilinear action. -/
theorem exists_semilinearAction_complex :
    ∃ ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ ℂ, ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) (w : ℂ), ρ.act σ w = σ w :=
  ⟨regular (ℂ ≃ₐ[ℝ] ℂ) ℂ, fun _ _ => rfl⟩

/-- The trivial action of the Galois group of `ℂ/ℝ` on `ℂ` is not semilinear: complex conjugation
moves the scalar `i`. -/
theorem not_exists_semilinearAction_trivial :
    ¬ ∃ ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ ℂ, ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) (w : ℂ), ρ.act σ w = w := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.map_smul Complex.conjAe Complex.I 1
  rw [hρ, hρ, smul_eq_mul, mul_one, AlgEquiv.smul_def, Complex.conjAe_coe, Complex.conj_I] at h
  have h' := congrArg Complex.im h
  norm_num at h'

/-- A semilinear action need not be linear: complex conjugation sends `i · 1` to `-i`, which is
not `i` times the image of `1`. -/
theorem act_conj_I_smul_one :
    (regular (ℂ ≃ₐ[ℝ] ℂ) ℂ).act Complex.conjAe (Complex.I • (1 : ℂ)) = -Complex.I ∧
      Complex.I • (regular (ℂ ≃ₐ[ℝ] ℂ) ℂ).act Complex.conjAe (1 : ℂ) = Complex.I ∧
        -Complex.I ≠ Complex.I := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · change Complex.conjAe (Complex.I • (1 : ℂ)) = -Complex.I
    rw [smul_eq_mul, mul_one, Complex.conjAe_coe, Complex.conj_I]
  · change Complex.I • Complex.conjAe (1 : ℂ) = Complex.I
    rw [map_one, smul_eq_mul, mul_one]
  · have h' := congrArg Complex.im h
    norm_num at h'

/-- For any semilinear action of the Galois group of `ℂ/ℝ` on `ℂ` that is `σ, w ↦ σ w`, the
invariants are the real numbers. -/
theorem mem_invariants_complex_iff (ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ ℂ)
    (hρ : ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) (w : ℂ), ρ.act σ w = σ w) (z : ℂ) :
    z ∈ ρ.invariants ℝ ↔ z.im = 0 := by
  constructor
  · intro h
    have h1 := h Complex.conjAe
    rw [hρ, Complex.conjAe_coe] at h1
    exact Complex.conj_eq_iff_im.mp h1
  · intro h σ
    rw [hρ]
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [h])⟩
    exact σ.commutes r

/-- `i` is not invariant under the Galois group of `ℂ/ℝ`, so the invariants, which contain
`1`, are not closed under multiplication by complex scalars. -/
theorem I_smul_one_notMem_invariants (ρ : SemilinearAction (ℂ ≃ₐ[ℝ] ℂ) ℂ ℂ)
    (hρ : ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) (w : ℂ), ρ.act σ w = σ w) :
    (1 : ℂ) ∈ ρ.invariants ℝ ∧ Complex.I • (1 : ℂ) ∉ ρ.invariants ℝ := by
  rw [mem_invariants_complex_iff ρ hρ, mem_invariants_complex_iff ρ hρ]
  norm_num

end Complex

end SemilinearAction.Sanity
