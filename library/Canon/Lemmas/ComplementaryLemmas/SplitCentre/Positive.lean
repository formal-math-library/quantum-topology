/-
The split component is central, diagonalisable and without compact part.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.Linear

/-!
# The elements of the split component

For a linear group `G` over `ℚ` with split component `A`:

* `exists_eigenvalues`: the elements of `A` have rational eigenspaces and positive real eigenvalues.
* `splitComponent_le_center`: `A` is central in `G(ℝ)`.
* `splitComponent_inf_eq_bot`: `A` meets every compact subgroup of `G(ℝ)` in the identity.
-/

open CategoryTheory AlgebraicGroup LaurentPolynomial Matrix
open scoped TensorProduct

namespace ComplementaryLemmas.SplitCentre

variable {N : ℕ} {G : LinearAlgebraicGroup N}

/-- Complete orthogonal idempotents that commute with each other have complete orthogonal
products. -/
theorem completeOrthogonalIdempotents_mul {R ι κ : Type*} [Ring R] [Fintype ι] [Fintype κ]
    {e : ι → R} {f : κ → R} (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) (h : ∀ i j, Commute (e i) (f j)) :
    CompleteOrthogonalIdempotents fun x : ι × κ => e x.1 * f x.2 := by
  classical
  refine ⟨OrthogonalIdempotents.iff_mul_eq.2 fun x y => ?_, ?_⟩
  · rw [(h y.1 x.2).symm.mul_mul_mul_comm, he.mul_eq, hf.mul_eq]
    simp only [Prod.ext_iff, ite_and]
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, he.complete, hf.complete, mul_one]

/-- Combinations of orthogonal idempotents multiply by their coefficients. -/
theorem sum_smul_mul_sum_smul {S R ι : Type*} [CommRing S] [Ring R] [Algebra S R] [Fintype ι]
    {e : ι → R} (he : OrthogonalIdempotents e) (r q : ι → S) :
    (∑ i, r i • e i) * ∑ i, q i • e i = ∑ i, (r i * q i) • e i := by
  classical
  simp [Finset.sum_mul_sum, he.mul_eq, smul_smul, mul_comm]

/-- A rational matrix that commutes with `G` commutes with the weight projections of every
cocharacter of `G`. -/
theorem commute_weight_of_commute {s : Finset ℤ} {P : s → Matrix (Fin N) (Fin N) ℚ}
    (hP : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Aˣ), ∃ g : G.points A,
      (g : GL (Fin N) A).val = ∑ i : s, ((a ^ (i : ℤ) : Aˣ) : A) • (P i).map (algebraMap ℚ A))
    {M : Matrix (Fin N) (Fin N) ℚ} (hM : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A),
      Commute (M.map (algebraMap ℚ A)) (g : GL (Fin N) A).val) (i : s) : Commute (P i) M := by
  let z : Multiplicative ℤ →* (ℚ[T;T⁻¹])ˣ :=
    (Units.map (AddMonoidAlgebra.of ℚ ℤ)).comp toUnits.toMonoidHom
  have hz (i : ℤ) : ((z (.ofAdd 1) ^ i : (ℚ[T;T⁻¹])ˣ) : ℚ[T;T⁻¹]) = T i := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  obtain ⟨g, hg⟩ := hP ℚ[T;T⁻¹] (z (.ofAdd 1))
  have := (hM ℚ[T;T⁻¹] g).symm
  simp only [hg, hz] at this
  exact commute_weight this i

/-- **The split component is diagonalisable with positive eigenvalues.** Its elements are the sums
`∑ rᵢ Eᵢ` for complete orthogonal rational idempotents `Eᵢ` that commute with `G` and positive real
`rᵢ`. -/
theorem exists_eigenvalues {g : G.points ℝ} (hg : g ∈ G.splitComponent) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → Matrix (Fin N) (Fin N) ℚ) (r : ι → ℝ),
      CompleteOrthogonalIdempotents E ∧ (∀ i, 0 < r i) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A) (i : ι),
        Commute ((E i).map (algebraMap ℚ A)) (g : GL (Fin N) A).val) ∧
      (g : GL (Fin N) ℝ).val = ∑ i, r i • (E i).map (algebraMap ℚ ℝ) := by
  suffices h : ∃ (ι : Type) (_ : Fintype ι) (E : ι → Matrix (Fin N) (Fin N) ℚ) (r : ι → ℝ),
      CompleteOrthogonalIdempotents E ∧ (∀ i, 0 < r i) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A) (i : ι),
        Commute ((E i).map (algebraMap ℚ A)) (g : GL (Fin N) A).val) ∧
      (∀ M : Matrix (Fin N) (Fin N) ℚ, (∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A),
        Commute (M.map (algebraMap ℚ A)) (g : GL (Fin N) A).val) → ∀ i, Commute (E i) M) ∧
      (g : GL (Fin N) ℝ).val = ∑ i, r i • (E i).map (algebraMap ℚ ℝ) by
    obtain ⟨ι, _, E, r, hE, hr, hc, -, h⟩ := h
    exact ⟨ι, _, E, r, hE, hr, hc, h⟩
  obtain ⟨x, hx, rfl⟩ := hg
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, t, ht, rfl⟩ := hx
    obtain ⟨s, P, hP, hc, hv⟩ := exists_weights_central c
    exact ⟨s, inferInstance, P, fun i => ((t ^ (i : ℤ) : ℝˣ) : ℝ), hP,
      fun i => (Units.mem_posSubgroup _).1 (zpow_mem ((Units.mem_posSubgroup t).2 ht) (i : ℤ)), hc,
      fun M hM => commute_weight_of_commute (fun A _ _ a => ⟨_, hv A a⟩) hM, hv ℝ t⟩
  | one =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1,
      CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ => one_pos, ?_, ?_, ?_⟩
    · simp
    · simp
    · rw [map_one]
      simp
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, E, r, hE, hr, hc, hd, h⟩ := hx
    obtain ⟨κ, _, F, q, hF, hq, hc', hd', h'⟩ := hy
    refine ⟨ι × κ, inferInstance, _, fun x => r x.1 * q x.2,
      completeOrthogonalIdempotents_mul hE hF fun i j => hd _ (fun A _ _ g => hc' A g j) i,
      fun x => mul_pos (hr _) (hq _), fun A _ _ g x => ?_,
      fun M hM x => (hd M hM _).mul_left (hd' M hM _), ?_⟩
    · rw [Matrix.map_mul]
      exact (hc A g _).mul_left (hc' A g _)
    · rw [map_mul, Subgroup.coe_mul, Units.val_mul, h, h', Finset.sum_mul_sum,
        Fintype.sum_prod_type]
      simp only [smul_mul_smul_comm, Matrix.map_mul]
  | inv x _ hx =>
    obtain ⟨ι, _, E, r, hE, hr, hc, hd, h⟩ := hx
    refine ⟨ι, _, E, fun i => (r i)⁻¹, hE, fun i => inv_pos.2 (hr i), hc, hd, ?_⟩
    refine (congrArg (fun g : G.points ℝ => g.1.val) (map_inv (G.pointsMap
      (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] ℝ)) (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom) x)).trans
        (Units.inv_eq_of_mul_eq_one_right ?_)
    have hE' := hE.map (algebraMap ℚ ℝ).mapMatrix
    rw [h]
    refine (sum_smul_mul_sum_smul hE'.toOrthogonalIdempotents r _).trans ?_
    simp_rw [mul_inv_cancel₀ (hr _).ne', one_smul]
    exact hE'.complete

/-- The split component is central in `G(ℝ)`. -/
theorem splitComponent_le_center : G.splitComponent ≤ Subgroup.center (G.points ℝ) := by
  intro g hg
  obtain ⟨ι, _, E, r, -, -, hc, h⟩ := exists_eigenvalues hg
  refine Subgroup.mem_center_iff.2 fun x => Subtype.ext (Units.ext ?_)
  change x.1.val * g.1.val = g.1.val * x.1.val
  rw [h]
  exact (Commute.sum_left _ _ _ fun i _ => (hc ℝ x i).smul_left _).symm

/-- An element of a compact group of real matrices has no positive eigenvalue above one. -/
theorem le_one_of_mul_eq_smul {K : Subgroup (G.points ℝ)} (hK : IsCompact (K : Set (G.points ℝ)))
    {g : G.points ℝ} (hg : g ∈ K) {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ≠ 0) {r : ℝ}
    (h : (g : GL (Fin N) ℝ).val * M = r • M) : r ≤ 1 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, M x y ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  have hpow (n : ℕ) : (g ^ n : G.points ℝ).1.val * M = r ^ n • M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, Units.val_mul, mul_assoc, h, mul_smul_comm, ih, smul_smul,
        pow_succ']
  obtain ⟨C, hC⟩ :=
    (hK.image (f := fun g => (g.1.val * M) x y) (by fun_prop)).isBounded.exists_norm_le
  by_contra! h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖M x y‖) h1
  have := hC _ (Set.mem_image_of_mem _ (pow_mem hg n))
  rw [hpow, Matrix.smul_apply, norm_smul, ← le_div_iff₀ (norm_pos_iff.2 hxy)] at this
  exact ((le_abs_self _).trans this).not_gt hn

/-- **The split component meets every compact subgroup trivially.** -/
theorem splitComponent_inf_eq_bot {K : Subgroup (G.points ℝ)}
    (hK : IsCompact (K : Set (G.points ℝ))) : G.splitComponent ⊓ K = ⊥ := by
  classical
  rw [eq_bot_iff]
  rintro g ⟨hg, hgK⟩
  obtain ⟨ι, _, E, r, hE, hr, -, h⟩ := exists_eigenvalues hg
  have hE' : CompleteOrthogonalIdempotents fun i => (E i).map (algebraMap ℚ ℝ) := by
    simpa [Function.comp_def] using hE.map (algebraMap ℚ ℝ).mapMatrix
  have h1 (i : ι) : g.1.val * (E i).map (algebraMap ℚ ℝ) = r i • (E i).map (algebraMap ℚ ℝ) := by
    simp [h, Finset.sum_mul, hE'.mul_eq]
  have h2 (i : ι) :
      (g⁻¹).1.val * (E i).map (algebraMap ℚ ℝ) = (r i)⁻¹ • (E i).map (algebraMap ℚ ℝ) := by
    rw [eq_inv_smul_iff₀ (hr i).ne', ← mul_smul_comm, ← h1, ← mul_assoc, ← Units.val_mul,
      ← Subgroup.coe_mul, inv_mul_cancel]
    simp
  refine Subtype.ext (Units.ext (h.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    hE'.complete)))
  by_cases h0 : (E i).map (algebraMap ℚ ℝ) = 0
  · simp [h0]
  · rw [(le_one_of_mul_eq_smul hK hgK h0 (h1 i)).antisymm ((inv_le_one₀ (hr i)).1
      (le_one_of_mul_eq_smul hK (inv_mem hgK) h0 (h2 i))), one_smul]

end ComplementaryLemmas.SplitCentre
