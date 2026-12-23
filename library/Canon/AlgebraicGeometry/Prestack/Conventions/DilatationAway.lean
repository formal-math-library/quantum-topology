import Canon.AlgebraicGeometry.Prestack.Conventions.ReesBlowup
import Mathlib.RingTheory.Localization.BaseChange

universe u

open scoped TensorProduct

namespace Ideal

variable {A : Type u} [CommRing A]

/-- The map `A_f → B_{φ(f)}` induced by `φ : A → B` sends `a/1` to `φ(a)/1`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394 (the local sections; compatibility with localisation is implied
by ⸤quasi-coherent⸥, not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem awayMap_algebraMap {B : Type u} [CommRing B] (φ : A →+* B) (f a : A) :
    Localization.awayMap φ f (algebraMap A _ a) = algebraMap B _ (φ a) := by
  unfold Localization.awayMap IsLocalization.Away.map
  exact IsLocalization.map_eq _ _

/-- The map `A_f → B_{φ(f)}` sends `1/f` to `1/φ(f)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem awayMap_invSelf {B : Type u} [CommRing B] (φ : A →+* B) (f : A) :
    Localization.awayMap φ f (IsLocalization.Away.invSelf f) =
      IsLocalization.Away.invSelf (φ f) := by
  have h1 : algebraMap B (Localization.Away (φ f)) (φ f) *
      Localization.awayMap φ f (IsLocalization.Away.invSelf f) = 1 := by
    rw [← awayMap_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away (φ f)) (φ f)
  linear_combination (IsLocalization.Away.invSelf (φ f) : Localization.Away (φ f)) * h1 -
    Localization.awayMap φ f (IsLocalization.Away.invSelf f) * h2

/-- Base change of the affine blow-up algebra: `φ : A → B` carries `A[I/f]` into
`B[φ(I)B/φ(f)]` along `A_f → B_{φ(f)}`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem awayMap_mem_dilatation {B : Type u} [CommRing B] (φ : A →+* B) {I : Ideal A} {f : A}
    {x : Localization.Away f} (hx : x ∈ I.dilatation f) :
    Localization.awayMap φ f x ∈ (I.map φ).dilatation (φ f) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, awayMap_algebraMap, awayMap_invSelf]
    exact Algebra.subset_adjoin ⟨φ a, Ideal.mem_map_of_mem φ ha, rfl⟩
  | algebraMap r =>
    rw [awayMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

variable (I : Ideal A) (f g : A)

/-- The localisation map of the affine blow-up algebra away from `g`:
`A[I/f] → A_g[I·A_g/f]`, the restriction of `A_f → (A_g)_f`, `a/fⁿ ↦ (a/1)/fⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def dilatationAwayMap :
    I.dilatation f →ₐ[A] (I.map (algebraMap A (Localization.Away g))).dilatation
      (algebraMap A (Localization.Away g) f) where
  toRingHom := ((Localization.awayMap (algebraMap A (Localization.Away g)) f).comp
      (I.dilatation f).val.toRingHom).codRestrict _ fun x => awayMap_mem_dilatation _ x.2
  commutes' a := by
    apply Subtype.ext
    change Localization.awayMap _ f (algebraMap A _ a) = _
    rw [awayMap_algebraMap]
    rfl

/-- The localisation map sends `x ∈ A[I/f] ⊆ A_f` to its image under `A_f → (A_g)_f`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem coe_dilatationAwayMap (x : I.dilatation f) :
    (dilatationAwayMap I f g x : Localization.Away (algebraMap A (Localization.Away g) f)) =
      Localization.awayMap (algebraMap A (Localization.Away g)) f x :=
  rfl

/-- Every element of `A_g[I·A_g/f]` is, after multiplication by a power of `g`, the image of an
element of `A[I/f]`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_pow_mul_eq_awayMap_of_mem_dilatation
    {y : Localization.Away (algebraMap A (Localization.Away g) f)}
    (hy : y ∈ (I.map (algebraMap A (Localization.Away g))).dilatation
      (algebraMap A (Localization.Away g) f)) :
    ∃ x ∈ I.dilatation f, ∃ n : ℕ,
      algebraMap (Localization.Away g) (Localization.Away (algebraMap A (Localization.Away g) f))
          (algebraMap A (Localization.Away g) g) ^ n * y =
        Localization.awayMap (algebraMap A (Localization.Away g)) f x := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, h⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) (Localization.Away g)).mp hj
    refine ⟨algebraMap A _ a * IsLocalization.Away.invSelf f,
      Algebra.subset_adjoin ⟨a, ha, rfl⟩, n, ?_⟩
    dsimp only at h ⊢
    rw [map_mul, awayMap_algebraMap, awayMap_invSelf, ← h]
    simp only [map_mul, map_pow]
    ring
  | algebraMap r =>
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) r
    refine ⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a, n, ?_⟩
    dsimp only at h
    rw [awayMap_algebraMap, ← h]
    simp only [map_mul, map_pow]
    ring
  | add y w _ _ hy hw =>
    obtain ⟨x, hx, n, h1⟩ := hy
    obtain ⟨z, hz, m, h2⟩ := hw
    refine ⟨algebraMap A _ (g ^ m) * x + algebraMap A _ (g ^ n) * z,
      add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hx)
        (mul_mem (Subalgebra.algebraMap_mem _ _) hz), n + m, ?_⟩
    rw [map_add, map_mul, map_mul, awayMap_algebraMap, awayMap_algebraMap]
    simp only [map_pow]
    rw [pow_add]
    linear_combination
      algebraMap (Localization.Away g) (Localization.Away (algebraMap A (Localization.Away g) f))
          (algebraMap A (Localization.Away g) g) ^ m * h1 +
        algebraMap (Localization.Away g) (Localization.Away (algebraMap A (Localization.Away g) f))
          (algebraMap A (Localization.Away g) g) ^ n * h2
  | mul y w _ _ hy hw =>
    obtain ⟨x, hx, n, h1⟩ := hy
    obtain ⟨z, hz, m, h2⟩ := hw
    refine ⟨x * z, mul_mem hx hz, n + m, ?_⟩
    rw [map_mul, pow_add]
    linear_combination
      (algebraMap (Localization.Away g) (Localization.Away (algebraMap A (Localization.Away g) f))
          (algebraMap A (Localization.Away g) g) ^ m * w) * h1 +
        Localization.awayMap (algebraMap A (Localization.Away g)) f x * h2

/-- An element of `A_f` that dies in `(A_g)_f` is killed by a power of `g`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem exists_pow_mul_eq_zero_of_awayMap_eq_zero {x : Localization.Away f}
    (hx : Localization.awayMap (algebraMap A (Localization.Away g)) f x = 0) :
    ∃ n : ℕ, algebraMap A (Localization.Away f) g ^ n * x = 0 := by
  obtain ⟨m, a, hxa⟩ := IsLocalization.Away.surj f x
  have h0 : algebraMap (Localization.Away g)
      (Localization.Away (algebraMap A (Localization.Away g) f))
      (algebraMap A (Localization.Away g) a) = 0 := by
    rw [← awayMap_algebraMap, ← hxa, map_mul, hx, zero_mul]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (algebraMap A (Localization.Away g) f)) _ _).mp h0
  dsimp only at hk
  rw [← map_pow, ← map_mul] at hk
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) (Localization.Away g) _).mp hk
  dsimp only at hj
  refine ⟨j, ?_⟩
  have hu : IsUnit (algebraMap A (Localization.Away f) f ^ (m + k)) :=
    (IsLocalization.Away.algebraMap_isUnit f).pow _
  refine (hu.mul_left_eq_zero).mp ?_
  have h1 : algebraMap A (Localization.Away f) (g ^ j * (f ^ k * a)) = 0 := by
    rw [hj, map_zero]
  rw [map_mul, map_mul, map_pow, map_pow, ← hxa] at h1
  rw [pow_add]
  linear_combination h1

/-- **The affine blow-up algebra commutes with localisation.** The map
`A[I/f] → A_g[I·A_g/f]` is the localisation of the `A`-module `A[I/f]` away from `g`: the
affine charts of the blow-up restrict to the charts over `D(g)`. Total in `(I, f, g)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394 (`Dil^E_I(O_Z)` is a quasi-coherent sheaf of algebras; that its
affine sections localise is implied there, not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem isLocalizedModule_dilatation_away :
    IsLocalizedModule (Submonoid.powers g) (dilatationAwayMap I f g).toLinearMap := by
  refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · obtain ⟨_, n, rfl⟩ := s
    rw [Module.End.isUnit_iff]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (IsLocalization.Away.invSelf g : Localization.Away g) ^ n • y, ?_, ?_⟩
    · intro y
      change (IsLocalization.Away.invSelf g : Localization.Away g) ^ n • ((g ^ n : A) • y) = y
      rw [← algebraMap_smul (Localization.Away g) (g ^ n : A) y, smul_smul, map_pow, ← mul_pow,
        mul_comm, IsLocalization.Away.mul_invSelf, one_pow, one_smul]
    · intro y
      change (g ^ n : A) • ((IsLocalization.Away.invSelf g : Localization.Away g) ^ n • y) = y
      rw [← algebraMap_smul (Localization.Away g) (g ^ n : A), smul_smul, map_pow, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow, one_smul]
  · obtain ⟨x, hx, n, h⟩ := exists_pow_mul_eq_awayMap_of_mem_dilatation I f g y.2
    refine ⟨(⟨x, hx⟩, ⟨g ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change (g ^ n : A) • (y : Localization.Away (algebraMap A (Localization.Away g) f)) = _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (Localization.Away g) _ (g ^ n),
      map_pow, map_pow, h]
    rfl
  · have h' := congrArg Subtype.val h
    change Localization.awayMap _ f x₁ = Localization.awayMap _ f x₂ at h'
    obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_awayMap_eq_zero f g
      (x := (x₁ : Localization.Away f) - x₂) (by rw [map_sub, h', sub_self])
    refine ⟨⟨g ^ n, n, rfl⟩, Subtype.ext ?_⟩
    change (g ^ n : A) • (x₁ : Localization.Away f) = (g ^ n : A) • (x₂ : Localization.Away f)
    rw [Algebra.smul_def, Algebra.smul_def, map_pow]
    linear_combination hn

/-- The tensor form of the localisation: `A_g ⊗_A A[I/f] ≃ A_g[I·A_g/f]` as `A_g`-modules,
`r ⊗ x ↦ r · x`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def dilatationAwayTensorEquiv :
    Localization.Away g ⊗[A] I.dilatation f ≃ₗ[Localization.Away g]
      (I.map (algebraMap A (Localization.Away g))).dilatation
        (algebraMap A (Localization.Away g) f) :=
  haveI := isLocalizedModule_dilatation_away I f g
  (IsLocalizedModule.isBaseChange (Submonoid.powers g) (Localization.Away g)
    (dilatationAwayMap I f g).toLinearMap).equiv

/-- The tensor form sends `r ⊗ x` to `r` times the image of `x`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.5, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem dilatationAwayTensorEquiv_tmul (r : Localization.Away g) (x : I.dilatation f) :
    dilatationAwayTensorEquiv I f g (r ⊗ₜ x) = r • dilatationAwayMap I f g x :=
  IsBaseChange.equiv_tmul _ _ _

end Ideal
