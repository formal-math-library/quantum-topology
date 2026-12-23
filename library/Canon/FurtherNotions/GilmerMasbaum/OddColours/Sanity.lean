/-
Tests for the spaces of the SO(3) theory over the ring of its integers with the prime inverted.
-/
import Canon.FurtherNotions.GilmerMasbaum.OddColours
import Canon.WRT.IntegralLattice.Sanity

/-!
# Tests for `FurtherNotions.GilmerMasbaum.localizedRing` and `localizedForm`

* The ring consists of the numbers that a power of `p` carries into `O_p`; it lies in the field of
  fractions of `O_p`.  At an odd prime it contains the inverse of `h = 1 - ζ`, so it is `O_p[1/h]`,
  and it does not contain `1/2`.
* The module holds the vector of every 3-manifold and lies between the lattice and the space over
  the field of fractions, which it spans; its elements are those that a power of `p` carries to a
  combination over `O_p` of vectors of 3-manifolds.
* At an odd prime vectors of it which are independent over `O_p[1/p]` are independent over `ℂ`, and
  it is the universal construction over `O_p[1/p]`: the formal combinations of 3-manifolds with
  coefficients in this ring modulo those that are zero in the complex space.
* At `p = 5` it holds the vector of the 3-sphere, which is not in the lattice of the empty surface;
  at `p = 3` half of the vector of the empty manifold is in the space over the field of fractions
  but not in it.
-/

namespace FurtherNotions.GilmerMasbaum.OddColoursSanity

open WRT WRT.PointStateSpace BordismB Set

noncomputable section

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-! ### The ring -/

/-- Property. The ring contains `O_p` and the inverse of `p`. -/
theorem integralRing_le : integralRing p A ≤ localizedRing p A ∧ (p : ℂ)⁻¹ ∈ localizedRing p A :=
  ⟨fun _ hx => Subring.subset_closure (mem_insert_of_mem _ hx),
    Subring.subset_closure (mem_insert _ _)⟩

/-- Value. The ring consists of the numbers that some power of `p` carries into `O_p`. -/
theorem mem_localizedRing_iff (hp : p ≠ 0) {x : ℂ} :
    x ∈ localizedRing p A ↔ ∃ n : ℕ, (p : ℂ) ^ n * x ∈ integralRing p A := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hpm : ∀ n : ℕ, (p : ℂ) ^ n ∈ integralRing p A := fun n => pow_mem (natCast_mem _ p) n
  refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => ?_⟩
  · unfold localizedRing at hx
    induction hx using Subring.closure_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      exacts [⟨1, by rw [pow_one, mul_inv_cancel₀ hp']; exact one_mem _⟩, ⟨0, by simpa using hy⟩]
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      refine ⟨m + n, ?_⟩
      rw [show (p : ℂ) ^ (m + n) * (y + z) =
        (p : ℂ) ^ n * ((p : ℂ) ^ m * y) + (p : ℂ) ^ m * ((p : ℂ) ^ n * z) by ring]
      exact add_mem (mul_mem (hpm n) hm) (mul_mem (hpm m) hn)
    | neg y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨m, by rw [mul_neg]; exact neg_mem hm⟩
    | mul y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      refine ⟨m + n, ?_⟩
      rw [show (p : ℂ) ^ (m + n) * (y * z) = ((p : ℂ) ^ m * y) * ((p : ℂ) ^ n * z) by ring]
      exact mul_mem hm hn
  · rw [show x = (p : ℂ)⁻¹ ^ n * ((p : ℂ) ^ n * x) by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp', one_pow, one_mul]]
    exact mul_mem (pow_mem integralRing_le.2 n) (integralRing_le.1 hn)

/-- Property. The ring lies in the field of fractions of `O_p`. -/
theorem localizedRing_le_coefficientField :
    (localizedRing p A : Set ℂ) ⊆ coefficientField p A := by
  refine fun x hx => (Subring.closure_le (t := (coefficientField p A).toSubring)).2 ?_ hx
  rintro y (rfl | hy)
  · show (p : ℂ)⁻¹ ∈ coefficientField p A
    exact inv_mem (natCast_mem _ p)
  · exact Subfield.subset_closure hy

/-- Property. At a prime `p` and a primitive `2p`-th root of unity `A` the ring contains the inverse
of `h = 1 - ζ`, `ζ = A²`, so it is `O_p[1/h]`. -/
theorem inv_one_sub_sq_mem (hp : p.Prime) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (1 - (A : ℂ) ^ 2)⁻¹ ∈ localizedRing p A := by
  obtain ⟨hζ, hmem⟩ := IntegralRingSanity.sq_mem p A hp.pos hA
  have : Fact p.Prime := ⟨hp⟩
  set ζ := (A : ℂ) ^ 2
  have h1 : (1 - ζ) ≠ 0 := sub_ne_zero.2 fun h => hp.one_lt.ne' (hζ.unique (h ▸ .one))
  have hprod : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    rw [← Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p),
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun μ _ => by simp
  have hζm : ζ ∈ primitiveRoots p ℂ := (mem_primitiveRoots hp.pos).2 hζ
  rw [← Finset.mul_prod_erase _ _ hζm] at hprod
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hinv : (1 - ζ)⁻¹ = (p : ℂ)⁻¹ * ∏ μ ∈ (primitiveRoots p ℂ).erase ζ, (1 - μ) := by
    rw [← hprod] at hp' ⊢
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hp'), mul_one]
  rw [hinv]
  refine mul_mem integralRing_le.2 (integralRing_le.1 (prod_mem fun μ hμ => ?_))
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one
    ((mem_primitiveRoots hp.pos).1 (Finset.mem_of_mem_erase hμ)).pow_eq_one
  exact sub_mem (one_mem _) (pow_mem hmem i)

/-- Anti-example. For odd `p` the ring does not contain `1/2`, so it is not the field of
fractions. -/
theorem half_notMem (hp : Odd p) : (1 / 2 : ℂ) ∉ localizedRing p A := fun h => by
  obtain ⟨n, hn⟩ := (mem_localizedRing_iff hp.pos.ne').1 h
  obtain ⟨k, hk⟩ := hp.pow (n := n)
  refine IntegralRingSanity.half_not_mem p A ?_
  have hk' : ((p : ℂ) ^ n) = 2 * k + 1 := by exact_mod_cast hk
  have : (1 / 2 : ℂ) = (p : ℂ) ^ n * (1 / 2) - k := by rw [hk']; ring
  rw [this]
  exact sub_mem hn (natCast_mem _ k)

/-! ### The module -/

/-- Property. The module holds the vector of every 3-manifold, also with closed components. -/
theorem mk_mem_localizedForm {P : BandedPoints S} (F : PointFilling P) :
    PointStateSpace.mk p A F ∈ localizedForm p A P :=
  Submodule.subset_span ⟨F, rfl⟩

/-- Property. The lattice lies in the module, and the module in the space over the field of
fractions, which it spans. -/
theorem lattice_subset_localizedForm (P : BandedPoints S) :
    (lattice p A P : Set (PointStateSpace p A P)) ⊆ localizedForm p A P ∧
      (localizedForm p A P : Set (PointStateSpace p A P)) ⊆ rationalForm p A P ∧
      Submodule.span (coefficientField p A) (localizedForm p A P : Set (PointStateSpace p A P)) =
        rationalForm p A P := by
  have h : (localizedForm p A P : Set (PointStateSpace p A P)) ⊆ rationalForm p A P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      exact Submodule.smul_mem _ (⟨r.1, localizedRing_le_coefficientField r.2⟩ :
        coefficientField p A) hx
  refine ⟨fun x hx => ?_, h, le_antisymm (Submodule.span_le.2 h)
    (Submodule.span_mono (Submodule.subset_span (R := localizedRing p A)))⟩
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨F, -, rfl⟩ := hx; exact mk_mem_localizedForm F
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    exact Submodule.smul_mem _ (⟨r.1, integralRing_le.1 r.2⟩ : localizedRing p A) hx

/-- Value. The elements of the module are the vectors that some power of `p` carries to a
combination with coefficients in `O_p` of vectors of 3-manifolds. -/
theorem mem_localizedForm_iff (hp : p ≠ 0) (P : BandedPoints S) {x : PointStateSpace p A P} :
    x ∈ localizedForm p A P ↔
      ∃ n : ℕ, (p : ℂ) ^ n • x ∈
        Submodule.span (integralRing p A) (range (PointStateSpace.mk p A (P := P))) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hpow : ∀ (n : ℕ) {y : PointStateSpace p A P},
      y ∈ Submodule.span (integralRing p A) (range (PointStateSpace.mk p A (P := P))) →
      (p : ℂ) ^ n • y ∈
        Submodule.span (integralRing p A) (range (PointStateSpace.mk p A (P := P))) := fun n y hy =>
    Submodule.smul_mem _ (⟨(p : ℂ) ^ n, pow_mem (natCast_mem _ p) n⟩ : integralRing p A) hy
  refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using Submodule.subset_span hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨m + n, ?_⟩
      rw [smul_add, pow_add, mul_smul, smul_comm, mul_smul]
      exact add_mem (hpow n hm) (hpow m hn)
    | smul r x _ hx =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := (mem_localizedRing_iff hp).1 r.2
      refine ⟨n + m, ?_⟩
      rw [show (p : ℂ) ^ (n + m) • r • x = ((p : ℂ) ^ n * r) • (p : ℂ) ^ m • x by
        rw [pow_add, show r • x = (r : ℂ) • x from rfl, smul_smul, smul_smul]
        congr 1
        ring]
      exact Submodule.smul_mem _ (⟨_, hn⟩ : integralRing p A) hm
  · have hsub : ∀ y ∈ Submodule.span (integralRing p A) (range (PointStateSpace.mk p A (P := P))),
        y ∈ localizedForm p A P := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul r y _ hy =>
        exact Submodule.smul_mem _ (⟨r.1, integralRing_le.1 r.2⟩ : localizedRing p A) hy
    have h := Submodule.smul_mem _ (⟨(p : ℂ)⁻¹ ^ n, pow_mem integralRing_le.2 n⟩ :
      localizedRing p A) (hsub _ hn)
    rwa [show (⟨(p : ℂ)⁻¹ ^ n, pow_mem integralRing_le.2 n⟩ : localizedRing p A) • (p : ℂ) ^ n • x =
      (p : ℂ)⁻¹ ^ n • (p : ℂ) ^ n • x from rfl, smul_smul, ← mul_pow, inv_mul_cancel₀ hp', one_pow,
      one_smul] at h

/-- Property. At an odd prime and a primitive `2p`-th root of unity vectors of the module which are
independent over `O_p[1/p]` are independent over `ℂ`, on every surface with points. -/
theorem linearIndependent_localizedForm (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (P : BandedPoints S) {ι : Type*}
    {v : ι → PointStateSpace p A P} (hv : ∀ i, v i ∈ localizedForm p A P)
    (h : LinearIndependent (localizedRing p A) v) : LinearIndependent ℂ v := by
  refine IntegralLatticeSanity.linearIndependent_rationalForm hp hp2 hA P
    (fun i => (lattice_subset_localizedForm P).2.1 (hv i)) ?_
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  have hden : ∀ x : coefficientField p A, ∃ d ∈ integralRing p A, d ≠ 0 ∧
      d * (x : ℂ) ∈ integralRing p A := fun x => by
    obtain ⟨y, hy, z, hz, hx⟩ := (IntegralRingSanity.mem_coefficientField_iff p A x).1 x.2
    by_cases h0 : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← hx, h0, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h0, by rw [← hx, mul_div_cancel₀ _ h0]; exact hy⟩
  choose d hd hd0 hdx using hden
  have hD : ∀ j ∈ s, (∏ k ∈ s, d (c k)) * (c j : ℂ) ∈ localizedRing p A := fun j hj => by
    rw [← Finset.prod_erase_mul _ _ hj, mul_assoc]
    exact integralRing_le.1 (mul_mem (prod_mem fun k _ => hd _) (hdx _))
  have hD0 : ∏ k ∈ s, d (c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hd0 _
  have := h s (fun j => if hj : j ∈ s then ⟨_, hD j hj⟩ else 0) (by
    have e := congrArg ((∏ k ∈ s, d (c k)) • ·) hc
    simp only [smul_zero, Finset.smul_sum] at e
    refine (Finset.sum_congr rfl fun j hj => ?_).trans e
    rw [dif_pos hj]
    show ((∏ k ∈ s, d (c k)) * (c j : ℂ)) • v j = (∏ k ∈ s, d (c k)) • (c j : ℂ) • v j
    exact mul_smul _ _ _) i hi
  rw [dif_pos hi] at this
  exact Subtype.ext ((mul_eq_zero.1 (congrArg Subtype.val this)).resolve_left hD0)

/-- Characterisation. The module is the universal construction over `O_p[1/p]`: the formal
combinations of 3-manifolds with coefficients in this ring, modulo those that vanish in the complex
space, that is up to turnbacks those that the invariant `θ_p` cannot tell from zero after gluing. -/
theorem exists_equiv_universal (P : BandedPoints S) :
    ∃ (K : Submodule (localizedRing p A) (PointFilling P →₀ localizedRing p A))
      (e : ((PointFilling P →₀ localizedRing p A) ⧸ K) ≃ₗ[localizedRing p A] localizedForm p A P),
      (∀ a, a ∈ K ↔ a.mapRange ((↑) : localizedRing p A → ℂ) rfl ∈
        pointKernel p A P ⊔ turnbackSpan P) ∧
      ∀ F, (e (Submodule.Quotient.mk (Finsupp.single F 1)) : PointStateSpace p A P) =
        PointStateSpace.mk p A F := by
  let φ : (PointFilling P →₀ localizedRing p A) →ₗ[localizedRing p A] PointStateSpace p A P :=
    Finsupp.linearCombination _ (PointStateSpace.mk p A (P := P))
  let q : (PointFilling P →₀ ℂ) →ₗ[ℂ] PointStateSpace p A P :=
    (pointKernel p A P ⊔ turnbackSpan P).mkQ
  have hrange : LinearMap.range φ = localizedForm p A P := Finsupp.range_linearCombination _
  have hφ : ∀ a, φ a = q (a.mapRange ((↑) : localizedRing p A → ℂ) rfl) := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.mapRange_zero, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapRange_add fun _ _ => rfl, map_add]
    | single F r =>
      rw [Finsupp.mapRange_single, ← mul_one (r : ℂ), ← smul_eq_mul, ← Finsupp.smul_single,
        map_smul]
      exact Finsupp.linearCombination_single _ _ _
  refine ⟨LinearMap.ker φ, φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange), fun a => ?_,
    fun F => ?_⟩
  · rw [LinearMap.mem_ker, hφ]
    exact Submodule.Quotient.mk_eq_zero _
  · exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-! ### Values -/

/-- Example. At `p = 5` the vector of the 3-sphere lies in the module of the empty surface, but not
in its lattice. -/
theorem exists_notMem_lattice_five (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ∃ x ∈ localizedForm 5 A (BandedPoints.empty ExtendedSurface.empty),
      x ∉ lattice 5 A (BandedPoints.empty ExtendedSurface.empty) := by
  obtain ⟨F, -, -, hF⟩ := IntegralLatticeSanity.exists_notMem_lattice_five hA
  exact ⟨_, mk_mem_localizedForm F, hF⟩

/-- Anti-example. At `p = 3` half of the vector `v` of the empty manifold is in the space over the
field of fractions but not in the module, and a third of it is in the module but not in the
lattice. -/
theorem exists_half_notMem_three (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ v ∈ localizedForm 3 A (BandedPoints.empty ExtendedSurface.empty),
      (1 / 2 : ℂ) • v ∈ rationalForm 3 A (BandedPoints.empty ExtendedSurface.empty) ∧
      (1 / 2 : ℂ) • v ∉ localizedForm 3 A (BandedPoints.empty ExtendedSurface.empty) ∧
      (1 / 3 : ℂ) • v ∈ localizedForm 3 A (BandedPoints.empty ExtendedSurface.empty) ∧
      (1 / 3 : ℂ) • v ∉ lattice 3 A (BandedPoints.empty ExtendedSurface.empty) := by
  obtain ⟨φ, F, -, hone, h01⟩ := IntegralLatticeSanity.exists_functional_three hA
  have hloc : ∀ x ∈ localizedForm 3 A (BandedPoints.empty ExtendedSurface.empty),
      φ x ∈ localizedRing 3 A := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G, rfl⟩ := hx
      rcases h01 G with h | h <;> rw [h]
      exacts [zero_mem _, one_mem _]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [show r • x = (r : ℂ) • x from rfl, map_smul]
      exact mul_mem r.2 hx
  have hv := mk_mem_localizedForm (p := 3) (A := A) F
  refine ⟨_, hv, ?_, fun h => ?_, ?_, fun h => ?_⟩
  · exact Submodule.smul_mem _ (⟨1 / 2, IntegralRingSanity.half_mem_coefficientField 3 A⟩ :
      coefficientField 3 A) ((lattice_subset_localizedForm _).2.1 hv)
  · have := hloc _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact half_notMem (by decide) this
  · exact Submodule.smul_mem _ (⟨1 / 3, by
      simpa using (integralRing_le (p := 3) (A := A)).2⟩ : localizedRing 3 A) hv
  · have := IntegralLatticeSanity.apply_mem_integralRing φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    have h3 := IntegralRingSanity.isIntegral_of_mem 3 A this
    have h1 : IsIntegral ℤ (algebraMap ℚ ℂ (1 / 3)) := by simpa using h3
    rw [isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at h1
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    have h2 : (3 * y : ℤ) = (1 : ℤ) := by
      have : ((3 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast
        rw [show (y : ℚ) = algebraMap ℤ ℚ y from rfl, hy]
        norm_num
      exact_mod_cast this
    omega

end

end FurtherNotions.GilmerMasbaum.OddColoursSanity
