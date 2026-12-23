/-
The space of the torus at a root of unity of odd order.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.WRT.CliffordSpan
import Canon.Lemmas.WRT.EmptyVector

/-!
# The space of the torus at a root of unity of odd order

Let `A` be a root of unity in a field such that `A²` has the odd order `N ≥ 3`; so `A` has the
order `N` or `2 N`.  Let `v_n` be the vector of the core of the solid torus bounded by the Clifford
torus, coloured by the Chebyshev polynomial `S_n`.  Then `v_(N-1) = 0` and `v_(N-2-n) = v_n`, and
`v_0, …, v_((N-3)/2)` form a basis of the space of the torus, which has dimension `(N - 1) / 2`.
The polynomial `T_N` of the operator of a meridian or of a longitude is `-2`.  Shifting the colour
by `N` changes the sign, `v_(n+N) = -v_n`.

## Main results

* `Checks.TorusSpace.colour_sub_two_sub`: the colours `N - 2 - n` and `n` agree.
* `Checks.TorusSpace.exists_basis`: the basis.
* `Checks.TorusSpace.finrank_eq`, `Checks.TorusSpace.exists_splitting_finrank_eq`: the dimension
  of the space.
* `Checks.TorusSpace.aeval_C_longitude`, `Checks.TorusSpace.aeval_C_meridian`: the polynomial
  `T_N` of the two operators.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Skein Set

namespace Checks.TorusSpace

open WRT Export.CliffordTorus

/-- The endomorphism `2` doubles. -/
theorem two_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (v : V) :
    (2 : Module.End K V) v = v + v := by
  rw [← one_add_one_eq_two, LinearMap.add_apply, Module.End.one_apply]

variable {K : Type*} [Field K] {A : Kˣ} (s : HeegaardSplitting Surface.torusOrientation 1)

/-- The pairing with the empty link of the second solid torus, on the coloured cores. -/
theorem exists_pairing (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) :
    ∃ ψ : BHMVSpace s K A →ₗ[K] SkeinModule s.orientation K A,
      (∀ v, ψ (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 1 0)) v) =
        (-((A : K) * A + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K))) • ψ v) ∧
      (∀ n : ℤ, ψ (colour s A n) =
        (Chebyshev.S K n).eval (-((A : K) * A + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K))) •
          ψ (BHMVSpace.ofLink s K A ∅)) ∧
      ∀ v, (∀ x, ψ (skeinOperator s K A x v) = 0) → v = 0 := by
  obtain ⟨ψ, hψL, hψ⟩ := exists_sphereClass s hl hb (A := A)
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  refine ⟨ψ, hψL, fun n => ?_, hψ⟩
  rw [colour, ← hρ]
  exact MeridianRecursion.map_apply_aeval ρ ψ (fun u => by rw [hρ]; exact hψL u) _ _

variable {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) (hA : IsPrimitiveRoot ((A : K) ^ 2) N)

include h3 hA in
/-- The parameter is no fourth root of unity. -/
theorem pow_four_ne_one : (A : K) ^ 4 ≠ 1 := fun h => by
  have h1 : ((A : K) ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact h
  have := Nat.le_of_dvd two_pos (hA.dvd_of_pow_eq_one _ h1)
  omega

include hA in
/-- The parameter has an order that divides `2 N`. -/
theorem pow_two_mul : A ^ (2 * N) = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, pow_mul, hA.pow_eq_one, Units.val_one])

include h3 hA in
/-- The squares of the parameter and of its inverse differ. -/
theorem sub_ne_zero' : (A : K) * A - ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K) ≠ 0 := fun h =>
  pow_four_ne_one h3 hA (by
    have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
    linear_combination ((A : K) ^ 2) * h + ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab)

variable (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
include hl hb hN h3 hA

/-- The colours `N - 2 - n` and `n` have one vector. -/
theorem colour_sub_two_sub (n : ℤ) : colour s A ((N : ℤ) - 2 - n) = colour s A n := by
  have hA4 := pow_four_ne_one h3 hA
  have hd := sub_ne_zero' h3 hA
  obtain ⟨ψ, hψL, hcol, hψ⟩ := exists_pairing s hl hb (A := A)
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  set q : K := (A : K) * A with hq
  set p : K := ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K) with hp
  have hqp : q * p = 1 := by
    linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab
  have hqN : q ^ N = 1 := by
    rw [hq, ← sq]
    exact hA.pow_eq_one
  have hpN : p ^ N = 1 := by
    have h : (q * p) ^ N = 1 := by rw [hqp, one_pow]
    rwa [mul_pow, hqN, one_mul] at h
  have hval1 : (Chebyshev.S K ((N : ℤ) - 1)).eval (-(q + p)) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have e := sub_mul_eval_S hqp m
    rw [hqN, hpN, sub_self, mul_zero, mul_eq_zero] at e
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    exact e.resolve_left hd
  have hval2 : (Chebyshev.S K ((N : ℤ) - 2)).eval (-(q + p)) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    have hm : Odd m := by
      rw [Nat.odd_add] at hN
      exact hN.2 even_two
    have e := sub_mul_eval_S hqp m
    have e1 : q ^ (m + 1) = p := by
      have h : q ^ (m + 1) * q = 1 := by rw [← pow_succ]; exact hqN
      linear_combination p * h - q ^ (m + 1) * hqp
    have e2 : p ^ (m + 1) = q := by
      have h : p ^ (m + 1) * p = 1 := by rw [← pow_succ]; exact hpN
      linear_combination q * h - p ^ (m + 1) * hqp
    rw [e1, e2, hm.neg_one_pow] at e
    rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring]
    exact mul_left_cancel₀ hd (by rw [e]; ring)
  set d : ℤ → BHMVSpace s K A := fun n => colour s A n - colour s A ((N : ℤ) - 2 - n) with hdd
  have hdrec : ∀ n, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 1 0)) (d n) = d (n + 1) + d (n - 1) := by
    intro n
    simp only [hdd]
    rw [map_sub, longitude_colour, longitude_colour,
      show (N : ℤ) - 2 - (n + 1) = N - 2 - n - 1 by ring,
      show (N : ℤ) - 2 - (n - 1) = N - 2 - n + 1 by ring]
    abel
  set W := Submodule.span K (range d)
  have hW : ∀ x, ∀ v ∈ W, skeinOperator s K A x v ∈ W := by
    refine skeinOperator_mem s hA4 (fun v hv => ?_) fun v hv => ?_
    · refine (Submodule.span_le (p := W.comap _)).2 ?_ hv
      rintro _ ⟨n, rfl⟩
      have e1 : A ^ (2 * ((N : ℤ) - 2 - n + 1)) = A ^ (-(2 * (n + 1))) := by
        rw [show 2 * ((N : ℤ) - 2 - n + 1) = -(2 * (n + 1)) + ((2 * N : ℕ) : ℤ) by push_cast; ring,
          zpow_add, zpow_natCast, pow_two_mul hA, mul_one]
      have e2 : A ^ (-(2 * ((N : ℤ) - 2 - n + 1))) = A ^ (2 * (n + 1)) := by
        rw [zpow_neg, e1, zpow_neg, inv_inv]
      simp only [hdd, SetLike.mem_coe, Submodule.mem_comap]
      rw [map_sub, meridian_colour s hl hb, meridian_colour s hl hb, e1, e2,
        add_comm ((A ^ (-(2 * (n + 1))) : Kˣ) : K), ← smul_sub]
      exact W.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)
    · refine (Submodule.span_le (p := W.comap _)).2 ?_ hv
      rintro _ ⟨n, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [hdrec]
      exact W.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have h0 : ψ (d (-1)) = 0 := by
    simp only [hdd]
    rw [map_sub, colour_neg_one, map_zero, show (N : ℤ) - 2 - -1 = N - 1 by ring, hcol, hval1,
      zero_smul, sub_zero]
  have h1 : ψ (d 0) = 0 := by
    simp only [hdd]
    rw [map_sub, sub_zero, hcol, hcol, hval2, Chebyshev.S_zero, eval_one, sub_self]
  have hψd : ∀ n, ψ (d n) = 0 := fun n => by
    have h := MeridianRecursion.eq_zero_of_rec
      (L := (-(q + p)) • (1 : Module.End K (SkeinModule s.orientation K A)))
      (d := fun m => ψ (d (m - 1))) (fun m => by
        show (-(q + p)) • ψ (d (m - 1)) = _
        rw [← hψL, hdrec, map_add, show m - 1 + 1 = m + 1 - 1 by ring])
      (by simpa using h0) (by simpa using h1) (n + 1)
    simpa using h
  have hWψ : W ≤ LinearMap.ker ψ := Submodule.span_le.2 (by
    rintro _ ⟨n, rfl⟩
    exact hψd n)
  exact (sub_eq_zero.1 (hψ _ fun x => hWψ (hW x _ (Submodule.subset_span ⟨n, rfl⟩)))).symm

/-- The colour `N - 1` is zero. -/
theorem colour_sub_one : colour s A ((N : ℤ) - 1) = 0 := by
  have h := colour_sub_two_sub s hN h3 hA hl hb (-1)
  rwa [show (N : ℤ) - 2 - -1 = N - 1 by ring, colour_neg_one] at h

/-- Adding `N` to the colour changes the sign. -/
theorem colour_add (n : ℤ) : colour s A (n + N) = -colour s A n := by
  have h := colour_sub_two_sub s hN h3 hA hl hb (-n - 2)
  rwa [show (N : ℤ) - 2 - (-n - 2) = n + N by ring, colour_neg_sub_two] at h

/-- The colours `0, …, (N - 3) / 2` span the space. -/
theorem span_colour_eq_top :
    Submodule.span K (range fun i : Fin ((N - 1) / 2) => colour s A (i : ℕ)) = ⊤ := by
  have hA4 := pow_four_ne_one h3 hA
  have hsub := colour_sub_two_sub s hN h3 hA hl hb
  set W := Submodule.span K (range fun i : Fin ((N - 1) / 2) => colour s A (i : ℕ))
  obtain ⟨d, hd⟩ := hN
  have hcol : ∀ j : ℤ, -1 ≤ j → j ≤ d → colour s A j ∈ W := by
    intro j h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [colour_neg_one]
      exact zero_mem _
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [← hsub, show (N : ℤ) - 2 - d = ((d - 1 : ℕ) : ℤ) by omega]
      exact Submodule.subset_span ⟨⟨d - 1, by omega⟩, rfl⟩
    · lift j to ℕ using (by omega)
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  refine eq_top_of_invariant s hl hb hA4 ?_ (fun w hw => ?_) fun w hw => ?_
  · rw [← colour_zero s]
    exact hcol 0 (by omega) (by omega)
  · refine (Submodule.span_le (p := W.comap _)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [meridian_colour s hl hb]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine (Submodule.span_le (p := W.comap _)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [longitude_colour]
    exact add_mem (hcol _ (by omega) (by omega)) (hcol _ (by omega) (by omega))

/-- The colours `0, …, N - 2` are not zero. -/
theorem colour_ne_zero {n : ℕ} (hn : n + 1 < N) : colour s A (n : ℤ) ≠ 0 := by
  obtain ⟨ψ, -, hcol, hψ⟩ := exists_pairing s hl hb (A := A)
  have hspan := span_colour_eq_top s hN h3 hA hl hb
  have hψ0 : ψ (BHMVSpace.ofLink s K A ∅) ≠ 0 := fun h => by
    have hker : LinearMap.ker ψ = ⊤ := by
      rw [← top_le_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      rw [hcol, h, smul_zero]
    exact s.mk_mk_empty_ne_zero K A (hψ _ fun x => LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top))
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have hqp : (A : K) * A * (((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) = 1 := by
    linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab
  intro h
  have e := hcol n
  rw [h, map_zero, eq_comm, smul_eq_zero] at e
  have e1 := sub_mul_eval_S hqp n
  rw [e.resolve_right hψ0, mul_zero, eq_comm, mul_eq_zero] at e1
  have e2 := sub_eq_zero.1 (e1.resolve_left (pow_ne_zero _ (by norm_num)))
  have e3 : ((A : K) ^ 2) ^ (2 * (n + 1)) = 1 := by
    have h1 : ((A : K) * A) ^ (n + 1) * ((A : K) * A) ^ (n + 1) = 1 := by
      nth_rewrite 2 [e2]
      rw [← mul_pow, hqp, one_pow]
    rw [← h1]
    ring
  have := Nat.le_of_dvd n.succ_pos
    ((Nat.coprime_two_right.2 hN).dvd_of_dvd_mul_left (hA.dvd_of_pow_eq_one _ e3))
  omega

/-- The colours `0, …, (N - 3) / 2` are linearly independent: the meridian has different
eigenvalues on them. -/
theorem linearIndependent_colour :
    LinearIndependent K fun i : Fin ((N - 1) / 2) => colour s A (i : ℕ) := by
  have key : ∀ m : ℕ, ((A ^ (2 * ((m : ℤ) + 1)) : Kˣ) : K) = ((A : K) ^ 2) ^ (m + 1) := fun m => by
    rw [show 2 * ((m : ℤ) + 1) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, pow_mul]
  have key' : ∀ m : ℕ,
      ((A ^ (-(2 * ((m : ℤ) + 1))) : Kˣ) : K) * ((A : K) ^ 2) ^ (m + 1) = 1 := fun m => by
    rw [← key, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]
  refine Module.End.eigenvectors_linearIndependent'
    (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 0 1)))
    (fun i : Fin ((N - 1) / 2) => -(((A ^ (2 * (((i : ℕ) : ℤ) + 1)) : Kˣ) : K) +
      ((A ^ (-(2 * (((i : ℕ) : ℤ) + 1))) : Kˣ) : K))) (fun i j hij => ?_) _
    fun i => ⟨Module.End.mem_eigenspace_iff.2 (meridian_colour s hl hb _),
      colour_ne_zero s hN h3 hA hl hb (by have := i.2; omega)⟩
  have hi := i.2
  have hj := j.2
  have h1 := neg_injective hij
  simp only [key] at h1
  have hfac : (((A : K) ^ 2) ^ ((i : ℕ) + 1) - ((A : K) ^ 2) ^ ((j : ℕ) + 1)) *
      (((A : K) ^ 2) ^ ((i : ℕ) + 1 + ((j : ℕ) + 1)) - 1) = 0 := by
    rw [pow_add]
    linear_combination
      ((A : K) ^ 2) ^ ((i : ℕ) + 1) * ((A : K) ^ 2) ^ ((j : ℕ) + 1) * h1 -
        ((A : K) ^ 2) ^ ((j : ℕ) + 1) * key' i + ((A : K) ^ 2) ^ ((i : ℕ) + 1) * key' j
  rcases mul_eq_zero.1 hfac with h | h
  · have := hA.pow_inj (by omega) (by omega) (sub_eq_zero.1 h)
    exact Fin.ext (by omega)
  · have := Nat.le_of_dvd (by omega) (hA.dvd_of_pow_eq_one _ (sub_eq_zero.1 h))
    omega

/-- **The basis of the space of the torus**: the colours `0, …, (N - 3) / 2`. -/
theorem exists_basis :
    ∃ b : Module.Basis (Fin ((N - 1) / 2)) K (BHMVSpace s K A),
      ∀ i, b i = colour s A (i : ℕ) :=
  ⟨Module.Basis.mk (linearIndependent_colour s hN h3 hA hl hb)
    (span_colour_eq_top s hN h3 hA hl hb).ge, fun _ => Module.Basis.mk_apply _ _ _⟩

/-- **The dimension of the space of the torus** is `(N - 1) / 2`. -/
theorem finrank_eq : Module.finrank K (BHMVSpace s K A) = (N - 1) / 2 := by
  obtain ⟨b, -⟩ := exists_basis s hN h3 hA hl hb
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The polynomial `T_N` of the operator of the longitude is `-2`. -/
theorem aeval_C_longitude :
    aeval (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 1 0)))
      (Chebyshev.C K N) = -2 := by
  have key : ∀ (k : ℕ) (n : ℤ),
      aeval (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 1 0)))
        (Chebyshev.C K k) (colour s A n) = colour s A (n + k) + colour s A (n - k) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      intro n
      rw [Nat.cast_zero, Chebyshev.C_zero, add_zero, sub_zero, map_ofNat, two_apply]
    | one =>
      intro n
      rw [Nat.cast_one, Chebyshev.C_one, aeval_X, longitude_colour]
    | more k ih0 ih1 =>
      intro n
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; rfl, Chebyshev.C_add_two, map_sub,
        map_mul, aeval_X, LinearMap.sub_apply, Module.End.mul_apply,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, ih1, ih0, map_add,
        longitude_colour, longitude_colour,
        show n + ((k + 1 : ℕ) : ℤ) + 1 = n + (k + 2) by push_cast; ring,
        show n + ((k + 1 : ℕ) : ℤ) - 1 = n + k by push_cast; ring,
        show n - ((k + 1 : ℕ) : ℤ) + 1 = n - k by push_cast; ring,
        show n - ((k + 1 : ℕ) : ℤ) - 1 = n - (k + 2) by push_cast; ring]
      abel
  refine LinearMap.ext_on_range (span_colour_eq_top s hN h3 hA hl hb) fun i => ?_
  have h := colour_add s hN h3 hA hl hb (((i : ℕ) : ℤ) - N)
  rw [sub_add_cancel] at h
  rw [key, colour_add s hN h3 hA hl hb, ← neg_neg (colour s A (((i : ℕ) : ℤ) - N)), ← h,
    LinearMap.neg_apply, two_apply, neg_add]

/-- The polynomial `T_N` of the operator of the meridian is `-2`. -/
theorem aeval_C_meridian :
    aeval (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 0 1)))
      (Chebyshev.C K N) = -2 := by
  refine LinearMap.ext_on_range (span_colour_eq_top s hN h3 hA hl hb) fun i => ?_
  have hu : ∀ k : ℤ, ((A ^ (2 * k) : Kˣ) : K) ^ N = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show 2 * k * (N : ℤ) = ((2 * N : ℕ) : ℤ) * k by push_cast; ring, zpow_mul, zpow_natCast,
      pow_two_mul hA, one_zpow, Units.val_one]
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (meridian_colour s hl hb _),
    Chebyshev.C_eval_neg, Chebyshev.eval_C_add_of_mul_eq_one (by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]), hu,
    ← mul_neg, hu,
    hN.neg_one_pow, neg_one_mul, neg_smul, add_smul, one_smul, LinearMap.neg_apply, two_apply]

omit s hN h3 hA hl hb in
/-- The splitting along the Clifford torus has a space of dimension `(N - 1) / 2` at every root of
unity of odd order `N ≥ 3`, and of order `2 N`, in every field. -/
theorem exists_splitting_finrank_eq :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, ∀ (K : Type) [Field K] (A : Kˣ) (N : ℕ),
      Odd N → 3 ≤ N → IsPrimitiveRoot (A : K) N ∨ IsPrimitiveRoot (A : K) (2 * N) →
        Module.finrank K (BHMVSpace s K A) = (N - 1) / 2 := by
  obtain ⟨s, hl, hb⟩ := Clifford.exists_splitting
  refine ⟨s, fun K _ A N hN h3 hA => finrank_eq s hN h3 ?_ hl hb⟩
  rcases hA with hA | hA
  · exact hA.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
  · exact hA.pow (by omega) rfl

end Checks.TorusSpace

end
