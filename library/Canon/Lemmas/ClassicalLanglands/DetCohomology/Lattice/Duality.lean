import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Chart
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Pairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.BaseChange

/-!
# Duality for the two-term complexes of two pairs of charts

Two overlap modules `M`, `M'` with charts for `t`, `t'` are dual when a bilinear form on them
vanishes far out along `t`, represents every functional that does, and makes each chart of `M'`
the orthogonal of the corresponding chart of `M`; for a curve over the base this is the residue of
the evaluation of `E` against `E^∨ ⊗ ω`. The induced pairing of the two Čech complexes is then
perfect, so it identifies their determinant lines.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.ChartDuality.isPerfect`.
-/

open Polynomial Matrix
open DetCohomology hiding detLine
open scoped LaurentPolynomial

universe u v

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M M' M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M₀] [Module R M₀] [Module R[X] M₀]
  [IsScalarTower R R[X] M₀] [AddCommGroup M₁] [Module R M₁] [Module R[X] M₁]
  [IsScalarTower R R[X] M₁] [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]
  {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'} {j' : N₁ →ₗ[R] M'}

/-- A functional on `M` that vanishes far out along `t` in both directions. -/
def IsBounded (t : M ≃ₗ[R] M) (f : M →ₗ[R] R) : Prop :=
  ∀ m, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| → f ((t ^ i) m) = 0

/-- A form that makes `M'` the bounded dual of `M` and the charts of `M'` the orthogonals of
those of `M`. -/
structure ChartDuality (t : M ≃ₗ[R] M) (ι : M₀ →ₗ[R] M) (ι' : M₁ →ₗ[R] M) (j : N₀ →ₗ[R] M')
    (j' : N₁ →ₗ[R] M') where
  /-- The form. -/
  B : M →ₗ[R] M' →ₗ[R] R
  bounded : ∀ n, IsBounded t (B.flip n)
  nondegenerate : ∀ n, (∀ m, B m n = 0) → n = 0
  exists_rep : ∀ f, IsBounded t f → ∃ n, ∀ m, f m = B m n
  perp₀ : ∀ n, (∀ p, B (ι p) n = 0) ↔ n ∈ LinearMap.range j
  perp₁ : ∀ n, (∀ p, B (ι' p) n = 0) ↔ n ∈ LinearMap.range j'
  injective₀ : Function.Injective j
  injective₁ : Function.Injective j'

/-- In a finite projective chart every functional agrees on any finite set with a bounded
functional of the overlap. -/
theorem IsChart.exists_bounded_extend [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    (h : IsChart t ι) (f : M₀ →ₗ[R] R) {n : ℕ} (x : Fin n → M₀) :
    ∃ g : M →ₗ[R] R, IsBounded t g ∧ ∀ i, g (ι (x i)) = f (x i) := by
  classical
  obtain ⟨r, s, e, -, -, hse⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] M₀
  choose ψ hψι hψt using fun k ↦ h.exists_extend ((LinearMap.proj k).comp e)
  let D := Finset.univ.sup fun ki : Fin r × Fin n ↦ (e (x ki.2) ki.1).natDegree
  let c : ℤ → (R[T;T⁻¹] →ₗ[R] R) := fun l ↦
    { toFun := fun q ↦ q.coeff l
      map_add' := fun a b ↦ by simp
      map_smul' := fun a b ↦ by simp }
  let g : M →ₗ[R] R := ∑ k, ∑ l ∈ Finset.range (D + 1),
    f ((X : R[X]) ^ l • s (Pi.single k 1)) • (c (l : ℤ)).comp (ψ k)
  have hpow : ∀ (k : Fin r) (i : ℤ) (m : M),
      ψ k ((t ^ i) m) = LaurentPolynomial.T i * ψ k m := by
    intro k i
    have hneg : ∀ m, ψ k (t.symm m) = LaurentPolynomial.T (-1) * ψ k m := hψt k
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro m
      have := hneg ((t ^ ((i : ℤ) + 1)) m)
      rw [add_comm (i : ℤ), zpow_add, zpow_one, LinearEquiv.mul_apply,
        LinearEquiv.symm_apply_apply, ih] at this
      rw [add_comm (i : ℤ), zpow_add, zpow_one, LinearEquiv.mul_apply, LaurentPolynomial.T_add,
        mul_assoc, this, ← mul_assoc, ← LaurentPolynomial.T_add]
      simp
    | pred i ih =>
      intro m
      rw [sub_eq_add_neg, add_comm (-(i : ℤ)), zpow_add, _root_.zpow_neg_one, LinearEquiv.mul_apply,
        show (t⁻¹ : M ≃ₗ[R] M) = t.symm from rfl, hneg, ih, ← mul_assoc, ← LaurentPolynomial.T_add]
  refine ⟨g, fun m ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (Finset.univ.biUnion fun k ↦ (ψ k m).coeff.support).finite_toSet.image
      (fun l : ℤ ↦ |l|) |>.bddAbove
    refine ⟨(b + D + 1).toNat, fun i hi ↦ ?_⟩
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, hpow]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hz : (ψ k m).coeff ((l : ℤ) - i) = 0 := by
      by_contra hne
      have := hb ⟨(l : ℤ) - i, by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]
        exact ⟨k, by simp, by simpa using hne⟩, rfl⟩
      change |(l : ℤ) - i| ≤ b at this
      have hl' : (l : ℤ) ≤ D := by exact_mod_cast Finset.mem_range_succ_iff.1 hl
      rcases abs_cases ((l : ℤ) - i) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
        rcases abs_cases i with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;> omega
    have : c (l : ℤ) (LaurentPolynomial.T i * ψ k m) = (ψ k m).coeff ((l : ℤ) - i) := by
      show (LaurentPolynomial.T i * ψ k m).coeff (l : ℤ) = _
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
    rw [this, hz, smul_zero]
  · have hx : x i = ∑ k, e (x i) k • s (Pi.single k 1) := by
      conv_lhs => rw [← LinearMap.id_apply (R := R[X]) (x i), ← hse, LinearMap.comp_apply,
        pi_eq_sum_univ' (e (x i)), map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
    conv_rhs => rw [hx, map_sum]
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, hψι]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : (e (x i) k).natDegree < D + 1 := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun ki : Fin r × Fin n ↦ (e (x ki.2) ki.1).natDegree)
        (Finset.mem_univ (k, i)))
    conv_rhs => rw [(e (x i) k).as_sum_range' _ hd, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    show _ • (Polynomial.toLaurent ((LinearMap.proj k).comp e (x i))).coeff (l : ℤ) = _
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul,
      ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul, f.map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm]
    congr 1
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _

/-- The pairing of the Čech complexes of dual pairs of charts. -/
def ChartDuality.pairing (P : ChartDuality t ι ι' j j') :
    Pairing (ι.coprod ι') (j.coprod j') where
  β := P.B.comp (ι.comp (LinearMap.fst R M₀ M₁))
  γ := -P.B.compl₂ (j'.comp (LinearMap.snd R N₀ N₁))
  compat := fun m n ↦ by
    have h₀ : P.B (ι m.1) (j n.1) = 0 := (P.perp₀ _).2 ⟨_, rfl⟩ m.1
    have h₁ : P.B (ι' m.2) (j' n.2) = 0 := (P.perp₁ _).2 ⟨_, rfl⟩ m.2
    simp [h₀, h₁]

/-- A form matrix acts as the form. -/
theorem formMatrix_mulVec {m n : ℕ} {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P]
    [Module R Q] (B : P →ₗ[R] Q →ₗ[R] R) (f : (Fin m → R) →ₗ[R] P) (g : (Fin n → R) →ₗ[R] Q)
    (y : Fin n → R) (i : Fin m) :
    (formMatrix B f g *ᵥ y) i = B (f (Pi.single i 1)) (g y) := by
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp [formMatrix, mulVec, dotProduct, mul_comm]

/-- Pairing a vector with the image of another as a functional. -/
theorem dotProduct_eq_sum_single {m : ℕ} (f : (Fin m → R) →ₗ[R] R) (x : Fin m → R) :
    f x = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [dotProduct, mul_comm]

/-- The pairing of the Čech complexes of dual pairs of finite projective charts is perfect. -/
theorem ChartDuality.isPerfect [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    [Module.Finite R[X] M₁] [Module.Projective R[X] M₁] [Module.Projective R M]
    (P : ChartDuality t ι ι' j j') (h : IsChart t ι) (h' : IsChart t.symm ι')
    (a : Res (ι.coprod ι')) (b : Res (j.coprod j')) :
    P.pairing.IsPerfect := by
  classical
  refine Pairing.IsPerfect.of_exists a b (TwoTerm.Hom.isQuis_of_bijective ?_)
  obtain ⟨s⟩ := Approx.exists_splitting a.2
  have hperp₀ : ∀ p q, P.B (ι p) (j q) = 0 := fun p q ↦ (P.perp₀ _).2 ⟨q, rfl⟩ p
  have hperp₁ : ∀ p q, P.B (ι' p) (j' q) = 0 := fun p q ↦ (P.perp₁ _).2 ⟨q, rfl⟩ p
  have hbdd : ∀ f : M →ₗ[R] R, ∀ n₀ n₁ : M',
      (∀ p, f (ι p) = P.B (ι p) n₀) → (∀ p, f (ι' p) = P.B (ι' p) n₁) → IsBounded t f := by
    intro f n₀ n₁ hf₀ hf₁ m
    obtain ⟨N₂, hN₂⟩ := h.exists_zpow_mem m
    obtain ⟨N₃, hN₃⟩ := h'.exists_zpow_mem m
    obtain ⟨N₄, hN₄⟩ := P.bounded n₀ m
    obtain ⟨N₅, hN₅⟩ := P.bounded n₁ m
    refine ⟨N₂.toNat + N₃.toNat + N₄ + N₅, fun i hi ↦ ?_⟩
    rcases abs_cases i with ⟨e, _⟩ | ⟨e, _⟩
    · obtain ⟨p, hp⟩ := hN₂ i (by omega)
      rw [← hp, hf₀, hp]
      exact hN₄ i (by omega)
    · obtain ⟨p, hp⟩ := hN₃ (-i) (by omega)
      rw [show (t.symm ^ (-i) : M ≃ₗ[R] M) = t ^ i from by
        rw [show t.symm = t⁻¹ from rfl, _root_.inv_zpow', neg_neg]] at hp
      rw [← hp, hf₁, hp]
      exact hN₅ i (by omega)
  have hlift : ∀ φ : (Fin a.1.cx.rk₁ → R) →ₗ[R] R, ∀ p,
      φ (s.s₁ ((ι.coprod ι') p)) = φ (a.1.cx.d *ᵥ s.r₀ p) := fun φ p ↦ by
    rw [sub_eq_zero.1 (s.left₁ p)]
  refine ⟨fun y hy hy' ↦ ?_, fun φ hφ ↦ ?_, fun y w hyw ↦ ?_, fun φ ↦ ?_⟩
  · simp only [Approx.ofHom, toLin'_apply, Pairing.toHom] at hy hy'
    have hn : j (b.1.ψ₀ y).1 + j' (b.1.ψ₀ y).2 = 0 := by
      have := b.1.comm y
      rwa [hy, map_zero] at this
    have hz : ∀ m, P.B m (j' (b.1.ψ₀ y).2) = 0 := by
      intro m
      obtain ⟨z, p, rfl⟩ := a.2.surj₁ m
      have hγ : P.B (a.1.ψ₁ z) (j' (b.1.ψ₀ y).2) = 0 := by
        have hcomp : (P.B.flip (j' (b.1.ψ₀ y).2)).comp a.1.ψ₁ = 0 := ext_single fun i ↦ by
          have := congr_fun hy' i
          rw [formMatrix_mulVec] at this
          simpa [ChartDuality.pairing] using this
        simpa using LinearMap.congr_fun hcomp z
      rw [map_add, LinearMap.add_apply, hγ, zero_add, LinearMap.coprod_apply, map_add,
        LinearMap.add_apply, hperp₁, add_zero, eq_neg_of_add_eq_zero_right hn, map_neg, hperp₀,
        neg_zero]
    have h₂ : (b.1.ψ₀ y).2 = 0 := P.injective₁ ((P.nondegenerate _ hz).trans (map_zero _).symm)
    have h₁ : (b.1.ψ₀ y).1 = 0 :=
      P.injective₀ (by rw [map_zero]; simpa [h₂] using hn)
    exact b.2.inj₀ y hy (Prod.ext h₁ h₂)
  · simp only [Approx.ofHom, toLin'_apply, Pairing.toHom] at hφ ⊢
    let Φ := dotProductBilin R R φ
    have hΦ : ∀ x, Φ (a.1.cx.d *ᵥ x) = 0 := fun x ↦ by
      show φ ⬝ᵥ (a.1.cx.d *ᵥ x) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, hφ, zero_dotProduct]
    let f : M →ₗ[R] R := Φ.comp s.s₁
    have hf : ∀ p, f ((ι.coprod ι') p) = 0 := fun p ↦ (hlift Φ p).trans (hΦ _)
    have hf₀ : ∀ p, f (ι p) = 0 := fun p ↦ by simpa using hf (p, 0)
    have hf₁ : ∀ p, f (ι' p) = 0 := fun p ↦ by simpa using hf (0, p)
    obtain ⟨n, hn⟩ := P.exists_rep f
      (hbdd f 0 0 (fun p ↦ by simp [hf₀]) fun p ↦ by simp [hf₁])
    obtain ⟨n₀, hn₀⟩ := (P.perp₀ n).1 fun p ↦ by rw [← hn, hf₀]
    obtain ⟨n₁, hn₁⟩ := (P.perp₁ n).1 fun p ↦ by rw [← hn, hf₁]
    obtain ⟨y, hy, hy'⟩ := b.2.surj₀ (n₀, -n₁) (by simp [hn₀, hn₁])
    refine ⟨y, hy, funext fun i ↦ ?_⟩
    rw [formMatrix_mulVec, hy']
    have : f (a.1.ψ₁ (Pi.single i 1)) = φ i := by
      show Φ _ = _
      rw [eq_sub_of_add_eq' (s.right₁ (Pi.single i 1)), map_sub, hΦ, sub_zero]
      simp [Φ]
    rw [← this, hn, ← hn₁]
    simp [ChartDuality.pairing]
  · simp only [Approx.ofHom, toLin'_apply, Pairing.toHom, Matrix.neg_mulVec] at hyw ⊢
    let W := dotProductBilin R R w
    let μ : M₀ × M₁ →ₗ[R] R := -(P.pairing.β.flip (b.1.ψ₁ y))
    have hμ : ∀ x, μ (a.1.ψ₀ x) = W (a.1.cx.d *ᵥ x) := by
      refine LinearMap.congr_fun (ext_single (f := μ.comp a.1.ψ₀)
        (g := W.comp (toLin' a.1.cx.d)) fun i ↦ ?_)
      have := congr_fun hyw i
      rw [Pi.neg_apply, formMatrix_mulVec] at this
      simp only [LinearMap.comp_apply, toLin'_apply, μ, LinearMap.neg_apply, LinearMap.flip_apply]
      rw [this]
      show _ = w ⬝ᵥ _
      rw [dotProduct_mulVec, ← mulVec_transpose]
      simp
    let f : M →ₗ[R] R := W.comp s.s₁ - μ.comp s.s₀
    have hf : ∀ p, f ((ι.coprod ι') p) = μ p := fun p ↦ by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hlift, ← hμ,
        ← map_sub, s.left₀]
    have hf₀ : ∀ p, f (ι p) = P.B (ι p) (-b.1.ψ₁ y) := fun p ↦ by
      simpa [μ, ChartDuality.pairing] using hf (p, 0)
    have hf₁ : ∀ p, f (ι' p) = 0 := fun p ↦ by
      simpa [μ, ChartDuality.pairing] using hf (0, p)
    obtain ⟨n, hn⟩ := P.exists_rep f (hbdd f _ 0 hf₀ fun p ↦ by simp [hf₁])
    obtain ⟨n₁, hn₁⟩ := (P.perp₁ n).1 fun p ↦ by rw [← hn, hf₁]
    obtain ⟨n₀, hn₀⟩ := (P.perp₀ (b.1.ψ₁ y + n)).1 fun p ↦ by
      rw [map_add, ← hn, hf₀, map_neg, add_neg_cancel]
    exact b.2.inj₁ y (n₀, -n₁) (by simp [hn₀, hn₁])
  · simp only [Approx.ofHom, toLin'_apply, Pairing.toHom, Matrix.neg_mulVec]
    let Φ := dotProductBilin R R φ
    let μ : M₀ × M₁ →ₗ[R] R := Φ.comp s.r₀
    obtain ⟨f₀, hf₀, hf₀'⟩ := h.exists_bounded_extend (μ.comp (LinearMap.inl R M₀ M₁))
      fun i ↦ (a.1.ψ₀ (Pi.single i 1)).1
    obtain ⟨f₁, hf₁, hf₁'⟩ := h'.exists_bounded_extend (μ.comp (LinearMap.inr R M₀ M₁))
      fun i ↦ (a.1.ψ₀ (Pi.single i 1)).2
    have hf₁b : IsBounded t f₁ := fun m ↦ by
      obtain ⟨N, hN⟩ := hf₁ m
      refine ⟨N, fun i hi ↦ ?_⟩
      have := hN (-i) (by rwa [abs_neg])
      rwa [show (t.symm ^ (-i) : M ≃ₗ[R] M) = t ^ i from by
        rw [show t.symm = t⁻¹ from rfl, _root_.inv_zpow', neg_neg]] at this
    obtain ⟨n₀, hn₀⟩ := P.exists_rep f₀ hf₀
    obtain ⟨n₁, hn₁⟩ := P.exists_rep f₁ hf₁b
    obtain ⟨y, p, hyp⟩ := b.2.surj₁ (-(n₀ - n₁))
    let Ψ : (Fin a.1.cx.rk₁ → R) →ₗ[R] R :=
      f₁.comp a.1.ψ₁ + Φ.comp s.r₁ + (P.pairing.γ.flip p).comp a.1.ψ₁
    refine ⟨y, fun i ↦ Ψ (Pi.single i 1), funext fun i ↦ ?_⟩
    set x : Fin a.1.cx.rk₀ → R := Pi.single i 1
    have hcol : (a.1.cx.dᵀ *ᵥ fun k ↦ Ψ (Pi.single k 1)) i = Ψ (a.1.cx.d *ᵥ x) := by
      rw [dotProduct_eq_sum_single Ψ, dotProduct_mulVec, ← mulVec_transpose]
      simp [x]
    rw [Pi.add_apply, Pi.neg_apply, formMatrix_mulVec, hcol]
    have hψ₁ : a.1.ψ₁ (a.1.cx.d *ᵥ x) = ι (a.1.ψ₀ x).1 + ι' (a.1.ψ₀ x).2 := by
      rw [← a.1.comm, LinearMap.coprod_apply]
    have hμ : μ (a.1.ψ₀ x) = P.B (ι (a.1.ψ₀ x).1) n₀ + P.B (ι' (a.1.ψ₀ x).2) n₁ := by
      rw [← hn₀, ← hn₁, hf₀' i, hf₁' i]
      simp [x, ← map_add]
    have hφ : φ i = μ (a.1.ψ₀ x) + Φ (s.r₁ (a.1.cx.d *ᵥ x)) := by
      show φ i = Φ _ + _
      rw [← map_add, s.retr]
      simp [Φ, x]
    have hp : P.B (ι (a.1.ψ₀ x).1) ((j.coprod j') p) = P.B (ι (a.1.ψ₀ x).1) (j' p.2) := by
      simp [hperp₀]
    have hy : P.B (ι (a.1.ψ₀ x).1) (b.1.ψ₁ y) + P.B (ι (a.1.ψ₀ x).1) ((j.coprod j') p) =
        -(P.B (ι (a.1.ψ₀ x).1) n₀ - P.B (ι (a.1.ψ₀ x).1) n₁) := by
      rw [← map_add, ← map_sub, ← map_neg, hyp]
    simp only [Ψ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      ChartDuality.pairing, hψ₁, LinearMap.neg_apply, LinearMap.compl₂_apply, map_add, hperp₁,
      LinearMap.fst_apply, LinearMap.snd_apply, hn₁] at *
    linear_combination hφ + hμ + hy - hp

end ClassicalLanglands.DetCohomology.Lattice
