/-
The ladder along `F_i` in the integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.TensorCrystal
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The ladder along `F_i` in `V(λ)`

The single-index step of Kashiwara's construction of the global bases, in the module `V(λ)`.
Write `A = ℚ[q, q⁻¹]`, `V_A` for the rational form of `V(λ)`, `L` for the crystal lattice, and
suppose that the invariant `QuantumGroup.IntegrableModule.RootForm.GlobalInv C n r` holds up to height
`r`.  In a weight `λ - ξ` of height `r + 1`, the vectors `F_i^(c) g`, for `c ≥ 1` and `g` a member
of the global basis of weight `λ - ξ + c α_i` with `ẽ_i g ∈ q L` and `f̃_i ^ c g ∉ q L`, span the
part of weight `λ - ξ` of `Σ_{s ≥ 1} F_i^(s) V_A` over `A`, and `F_i^(c) g` is congruent to
`f̃_i ^ c g` modulo the deeper ones.  The triangular lemma then shows that no nonzero vector of
that part lies in `q L` with bar image in `L`.

## Main results

* `Crystal.IsCrystalBasis.eq_of_pow_lower_sub_mem`: in a crystal basis, the strings through two
  highest elements do not meet.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.dividedPower_smul_mem_lowerForm_succ`: if
  `ẽ_i g ∈ q L` and `f̃_i ^ s g ∈ q L` then `F_i^(s) g` lies in `Σ_{t > s} F_i^(t) V_A`.
* `QuantumGroup.IntegrableModule.RootForm.GlobalInv.eq_zero_of_mem_lowerForm`: in height `r + 1`, a
  vector of `Σ_{s ≥ 1} F_i^(s) V_A` that lies in `q L` and whose bar image lies in `L` is zero.
-/

namespace Crystal

open QuantumGroup

open scoped Pointwise

section Chain

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module ℚ V] {ω ι : Type*}
  {W : ω → Submodule (RatFunc ℚ) V} {e f : ι → Module.End (RatFunc ℚ) V}
  {L : Submodule regularAtZero V} {B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)}

omit [Module ℚ V] in
/-- The powers of a linear operator that preserves `L` preserve `q L`. -/
theorem pow_apply_mem_X_smul {T : Module.End (RatFunc ℚ) V} (hT : ∀ x ∈ L, T x ∈ L) (k : ℕ)
    {x : V} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • L) : (T ^ k) x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  induction k with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact apply_mem_X_smul T hT ih

/-- In a crystal basis: if `f_i ^ k` does not send `x`, with class in `B`, into `q L`, then the
class of `f_i ^ k x` lies in `B` and `e_i ^ k f_i ^ k x ≡ x` modulo `q L`. -/
theorem IsCrystalBasis.mk_pow_lower (hB : IsCrystalBasis W e f L B) (i : ι) {x : V} (hx : x ∈ L)
    (hxB : (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B) (k : ℕ)
    (hk : (f i ^ k) x ∉ (RatFunc.X : RatFunc ℚ) • L) :
    (f i ^ k) x ∈ L ∧
      (Submodule.Quotient.mk ((f i ^ k) x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B ∧
      (e i ^ k) ((f i ^ k) x) - x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, sub_self]
    exact ⟨hx, hxB, zero_mem _⟩
  | succ k ih =>
    have hk' : (f i ^ k) x ∉ (RatFunc.X : RatFunc ℚ) • L := fun hcon => hk (by
      rw [pow_succ', Module.End.mul_apply]
      exact apply_mem_X_smul (f i) (hB.stable_f i) hcon)
    obtain ⟨h1, h2, h3⟩ := ih hk'
    have h4 : (f i ^ (k + 1)) x = f i ((f i ^ k) x) := by rw [pow_succ', Module.End.mul_apply]
    have h5 : (f i ^ (k + 1)) x ∈ L := by
      rw [h4]
      exact hB.stable_f i _ h1
    have h6 : (Submodule.Quotient.mk ((f i ^ (k + 1)) x) :
        V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B := by
      rcases hB.f_basis i _ h1 h2 with h | h
      · rwa [h4]
      · exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h) (by rwa [← h4])
    refine ⟨h5, h6, ?_⟩
    have h7 := (hB.f_eq_iff i _ h1 _ h5 h2 h6).mp (by rw [h4])
    rw [Submodule.Quotient.eq] at h7
    have h8 := pow_apply_mem_X_smul (hB.stable_e i) k h7
    rw [map_sub, ← Module.End.mul_apply, ← pow_succ] at h8
    have := add_mem h8 h3
    rwa [sub_add_sub_cancel] at this

/-- In a crystal basis, let `x`, `y` have classes in `B` and be sent into `q L` by `e_i`.  If
`f_i ^ c x` and `f_i ^ c' y` are congruent modulo `q L` and not in `q L`, then `c = c'` and `x`,
`y` are congruent modulo `q L`. -/
theorem IsCrystalBasis.eq_of_pow_lower_sub_mem (hB : IsCrystalBasis W e f L B) (i : ι) {x y : V}
    (hx : x ∈ L) (hxB : (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B)
    (hy : y ∈ L) (hyB : (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B)
    (hex : e i x ∈ (RatFunc.X : RatFunc ℚ) • L) (hey : e i y ∈ (RatFunc.X : RatFunc ℚ) • L)
    {c c' : ℕ} (hc : (f i ^ c) x ∉ (RatFunc.X : RatFunc ℚ) • L)
    (hc' : (f i ^ c') y ∉ (RatFunc.X : RatFunc ℚ) • L)
    (h : (f i ^ c) x - (f i ^ c') y ∈ (RatFunc.X : RatFunc ℚ) • L) :
    c = c' ∧ x - y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have key : ∀ {x y : V}, x ∈ L →
      (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B → y ∈ L →
      (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B →
      e i x ∈ (RatFunc.X : RatFunc ℚ) • L → ∀ {c c' : ℕ}, c ≤ c' →
      (f i ^ c) x ∉ (RatFunc.X : RatFunc ℚ) • L → (f i ^ c') y ∉ (RatFunc.X : RatFunc ℚ) • L →
      (f i ^ c) x - (f i ^ c') y ∈ (RatFunc.X : RatFunc ℚ) • L →
      c = c' ∧ x - y ∈ (RatFunc.X : RatFunc ℚ) • L := by
    intro x y hx hxB hy hyB hex c c' hcc hc hc' h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcc
    have hz0 : (f i ^ c) ((f i ^ d) y) ∉ (RatFunc.X : RatFunc ℚ) • L := by
      rwa [← Module.End.mul_apply, ← pow_add]
    have hzd : (f i ^ d) y ∉ (RatFunc.X : RatFunc ℚ) • L := fun hcon =>
      hz0 (pow_apply_mem_X_smul (hB.stable_f i) c hcon)
    obtain ⟨hz1, hz2, -⟩ := hB.mk_pow_lower i hy hyB d hzd
    obtain ⟨-, -, a1⟩ := hB.mk_pow_lower i hx hxB c hc
    obtain ⟨-, -, a2⟩ := hB.mk_pow_lower i hz1 hz2 c hz0
    have a3 := pow_apply_mem_X_smul (hB.stable_e i) c h
    rw [← Module.End.mul_apply (f i ^ c) (f i ^ d), ← pow_add] at a2
    rw [map_sub] at a3
    have a4 : x - (f i ^ d) y ∈ (RatFunc.X : RatFunc ℚ) • L := by
      have := add_mem (sub_mem a3 a1) a2
      convert this using 1
      abel
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, Module.End.one_apply] at a4
      exact ⟨rfl, a4⟩
    · exfalso
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hzd' : (f i ^ d') y ∉ (RatFunc.X : RatFunc ℚ) • L := fun hcon => hzd (by
        rw [pow_succ', Module.End.mul_apply]
        exact apply_mem_X_smul (f i) (hB.stable_f i) hcon)
      obtain ⟨b1, b2, -⟩ := hB.mk_pow_lower i hy hyB d' hzd'
      have b3 : (f i ^ (d' + 1)) y = f i ((f i ^ d') y) := by
        rw [pow_succ', Module.End.mul_apply]
      have b4 := (hB.f_eq_iff i _ b1 _ hz1 b2 hz2).mp (by rw [b3])
      rw [Submodule.Quotient.eq] at b4
      have b5 := apply_mem_X_smul (e i) (hB.stable_e i) a4
      rw [map_sub] at b5
      apply hzd'
      have := sub_mem (sub_mem hex b5) b4
      convert this using 1
      abel
  rcases le_total c c' with hcc | hcc
  · exact key hx hxB hy hyB hex hcc hc hc' h
  · have h' : (f i ^ c') y - (f i ^ c) x ∈ (RatFunc.X : RatFunc ℚ) • L := by
      rw [← neg_sub]
      exact neg_mem h
    obtain ⟨e1, e2⟩ := key hy hyB hx hxB hey hcc hc' hc h'
    refine ⟨e1.symm, ?_⟩
    rw [← neg_sub]
    exact neg_mem e2

end Chain

end Crystal

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero)

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### Powers of `f̃_i` along a string -/

/-- `f̃_i ^ c (θ_i^(m) • u) = θ_i^(c + m) • u` when `u` is a weight vector killed by `E_i`. -/
theorem kashiwaraF_pow_dividedPower_smul (i : I) (c m : ℕ) {μ : I →₀ ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n μ) (hE : opE C n i u = 0) :
    (kashiwaraF C n i ^ c)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (c + m) • u := by
  induction c with
  | zero => rw [pow_zero, Module.End.one_apply, zero_add]
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    have e : c + 1 + m = c + m + 1 := by omega
    rw [e]
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (c + m) • u = 0
    · rw [h0, map_zero, dividedPower_eq_inv_smul, smul_assoc, pow_succ', mul_smul,
        ← qFactorial_smul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (c + m)),
        smul_assoc, h0, smul_zero, smul_zero, smul_zero]
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      exact kashiwaraF_dividedPower_smul C n i hml hE hK

/-- For `x` of weight `λ - η`, the difference `θ_i^(c) • x - f̃_i ^ c x` is a combination of
vectors `θ_i^(s) • u` with `s > c` and `u` a weight vector, of total weight `λ - η - c α_i`. -/
theorem dividedPower_smul_sub_kashiwaraF_pow_mem (i : I) (c : ℕ) {η : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) c • x - (kashiwaraF C n i ^ c) x ∈
      Submodule.span (RatFunc ℚ) {z | ∃ (s : ℕ) (μ : I →₀ ℕ) (u : IntegrableModule.RootForm C n), c < s ∧
        u ∈ weightSpace C n μ ∧ μ + Finsupp.single i s = η + Finsupp.single i c ∧
        z = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) s • u} := by
  refine Submodule.span_induction (p := fun x _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) c • x - (kashiwaraF C n i ^ c) x ∈
      Submodule.span (RatFunc ℚ) {z | ∃ (s : ℕ) (μ : I →₀ ℕ) (u : IntegrableModule.RootForm C n), c < s ∧
        u ∈ weightSpace C n μ ∧ μ + Finsupp.single i s = η + Finsupp.single i c ∧
        z = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) s • u}) ?_ ?_ ?_ ?_
    (weightSpace_le_span_weightStrings C n i η hx)
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    rw [kashiwaraF_pow_dividedPower_smul C n i c m hu hE, ← mul_smul,
      dividedPower_mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (c + m)),
      smul_assoc]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [add_zero, qBinomial_self, one_smul, sub_self]
      exact zero_mem _
    · have h2 : qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (c + m) c •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) (c + m) • u) -
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) (c + m) • u =
          (qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (c + m) c - 1) •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) (c + m) • u) := by
        rw [sub_smul, one_smul]
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c + m, μ, u, by omega, hu, ?_, rfl⟩)
      rw [← hμ, add_comm c m, Finsupp.single_add, add_assoc]
  · simp
  · intro a b _ _ ha hb
    have h3 := add_mem ha hb
    rw [smul_add, map_add]
    convert h3 using 1
    abel
  · intro a b _ hb
    have h3 := Submodule.smul_mem _ a hb
    rw [smul_comm, map_smul]
    rwa [smul_sub] at h3

/-! ### Short strings -/

variable {C n}

/-- Let `g` be a vector of weight `λ - η`, not in `q L(λ)`, with `ẽ_i g` in `q L(λ)`.  If
`f̃_i ^ s g` lies in `q L(λ)`, then `⟨h_i, λ - η⟩ < s`. -/
theorem LoopOutput.weight_lt_of_kashiwaraF_pow_mem (h : LoopOutput C) (i : I) {η : I →₀ ℕ}
    {g : IntegrableModule.RootForm C n} (hgη : g ∈ weightSpace C n η)
    (hg0 : g ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hgE : kashiwaraE C n i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) {s : ℕ}
    (hs : (kashiwaraF C n i ^ s) g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    (n i : ℤ) - η.sum (fun j c => (c : ℤ) * C.cartan i j) < s := by
  obtain ⟨u, hu⟩ := exists_isString C n i hgη
  have hu0η : u 0 ∈ weightSpace C n η := by
    have h1 := hu.mem_weightSpace 0
    rwa [Finsupp.single_zero, tsub_zero] at h1
  have hE0 := hu.raise_eq_zero 0
  have hA : ∀ j, 1 ≤ j → ∀ y ∈ crystalLattice C n,
      y ∈ weightSpace C n (η - Finsupp.single i j) → kashiwaraE C n i y ∈ crystalLattice C n :=
    fun j _ y hy _ => (h.basis n).stable_e i y hy
  have hxa : (RatFunc.X : RatFunc ℚ)⁻¹ • (kashiwaraE C n i ^ 1) g ∈ crystalLattice C n := by
    rw [pow_one]
    exact (Crystal.mem_X_smul_iff _ _).mp hgE
  have hk : ∀ k : ℕ, 1 ≤ k → (RatFunc.X : RatFunc ℚ)⁻¹ •
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (k : ℤ) (u k) ∈ crystalLattice C n := by
    intro k hk
    have h1 := hu.smul_dividedPowerInt_mem (RatFunc.X : RatFunc ℚ)⁻¹ 1 hA hxa hk (Nat.zero_le k)
    rwa [Nat.cast_zero, sub_zero] at h1
  have hsum : g - u 0 = ∑ k ∈ Finset.range (η i),
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (((k + 1 : ℕ) : ℤ)) (u (k + 1)) := by
    conv_lhs => rw [hu.sum_eq, Finset.sum_range_succ']
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, add_sub_cancel_right]
  have htail : (RatFunc.X : RatFunc ℚ)⁻¹ • (g - u 0) ∈ crystalLattice C n := by
    rw [hsum, Finset.smul_sum]
    exact Submodule.sum_mem _ fun k _ => hk (k + 1) (by omega)
  have htailE : (RatFunc.X : RatFunc ℚ)⁻¹ • kashiwaraE C n i (g - u 0) ∈ crystalLattice C n := by
    rw [map_sub, kashiwaraE_apply_of_mem_weightSpace C n i hu0η hE0, sub_zero]
    exact (Crystal.mem_X_smul_iff _ _).mp hgE
  have hpart := (loopInv C η.degree).smul_mem_stringPart i (Nat.le_succ _) (sub_mem hgη hu0η) _
    htail htailE
  have hsub : g - Crystal.dividedPowerInt
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) ((0 : ℕ) : ℤ)
        (u 0) ∈ (RatFunc.X : RatFunc ℚ) •
      Crystal.stringPart (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) (crystalLattice C n) := by
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply]
    exact (Crystal.mem_X_smul_iff _ _).mpr hpart
  have hu00 : u 0 ≠ 0 := by
    intro h0
    apply hg0
    rw [h0, sub_zero] at htail
    exact (Crystal.mem_X_smul_iff _ _).mpr htail
  obtain ⟨-, m, -, hK⟩ := hu.torus 0 hu00
  have h12 := (isSl2 C n i).pow_mem_X_smul_iff
    (fun y hy => by
      rw [IntegrableModule.RootForm.raiseTilde_eq]
      exact (h.basis n).stable_e i y hy)
    (fun y hy => by
      rw [IntegrableModule.RootForm.lowerTilde_eq]
      exact kashiwaraF_mem_crystalLattice C n i hy) (Nat.zero_le m) hE0 hK hsub hg0
  rw [IntegrableModule.RootForm.raiseTilde_eq, IntegrableModule.RootForm.lowerTilde_eq] at h12
  obtain ⟨-, h2⟩ := h12
  have h3 : m < 0 + s := (h2 s).mp hs
  have hK' := opK_eq_val_zpow_of_mem_weightSpace C n i hu0η
  have hml : (m : ℤ) = (n i : ℤ) - η.sum fun j c => (c : ℤ) * C.cartan i j := by
    by_contra hne
    have h4 : ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
          ((n i : ℤ) - η.sum fun j c => (c : ℤ) * C.cartan i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        u 0 = 0 := by
      rw [sub_smul, ← hK, ← hK', sub_self]
    rcases smul_eq_zero.mp h4 with h5 | h5
    · have h6 : (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
          ((m : ℤ) - ((n i : ℤ) - η.sum fun j c => (c : ℤ) * C.cartan i j)) = 1 := by
        rw [zpow_sub, mul_inv_eq_one]
        exact Units.ext (sub_eq_zero.mp h5)
      exact LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i _ (sub_ne_zero.mpr hne) h6
    · exact hu00 h5
  rw [← hml]
  exact_mod_cast (by omega : m < s)

/-- Let `g` be a vector of the rational form of weight `λ - η`, not in `q L(λ)`, with `ẽ_i g`
in `q L(λ)`.  If `f̃_i ^ s g` lies in `q L(λ)`, then `θ_i^(s) • g` lies in
`Σ_{t ≥ s + 1} F_i^(t) V_A`. -/
theorem LoopOutput.dividedPower_smul_mem_lowerForm_succ (h : LoopOutput C) (i : I)
    {η : I →₀ ℕ} {g : IntegrableModule.RootForm C n} (hgr : g ∈ rationalForm C n)
    (hgη : g ∈ weightSpace C n η)
    (hg0 : g ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hgE : kashiwaraE C n i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) {s : ℕ}
    (hs : (kashiwaraF C n i ^ s) g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) s • g ∈ lowerForm C n i (s + 1) := by
  have hlt := h.weight_lt_of_kashiwaraF_pow_mem i hgη hg0 hgE hs
  have hw := dividedPower_theta_smul_mem_weightSpace C n i s hgη
  have hr : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) s • g ∈ rationalForm C n :=
    smul_mem_dividedPowerSpan C n _
      (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i s) hgr
  have hsum : ((η + Finsupp.single i s).sum fun j c => (c : ℤ) * C.cartan i j) =
      (η.sum fun j c => (c : ℤ) * C.cartan i j) + (s : ℤ) * 2 := by
    rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
      (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
      Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), C.cartan_diag]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) =
      (s : ℤ) * 2 - ((n i : ℤ) - η.sum fun j c => (c : ℤ) * C.cartan i j) :=
    ⟨((s : ℤ) * 2 - ((n i : ℤ) - η.sum fun j c => (c : ℤ) * C.cartan i j)).toNat,
      Int.toNat_of_nonneg (by omega)⟩
  refine lowerForm_anti C n i (by omega : s + 1 ≤ k)
    (mem_lowerForm_of_mem_weightSpace C n i (by omega) hr hw ?_)
  rw [hsum, hk]
  ring

/-! ### The ladder -/

variable (C n)

/-- The index set of the ladder along `F_i` in weight `λ - ξ`: the pairs `(c, g)` of a depth
`c ≥ 1` and a member `g` of the global basis of weight `λ - ξ + c α_i` with `ẽ_i g` in `q L(λ)`
and `f̃_i ^ c g` not in `q L(λ)`. -/
def lowerIndex (i : I) (ξ : I →₀ ℕ) : Set (ℕ × IntegrableModule.RootForm C n) :=
  {p | 1 ≤ p.1 ∧ p.2 ∈ globalBasis C n ∧
    (∃ η : I →₀ ℕ, η + Finsupp.single i p.1 = ξ ∧ p.2 ∈ weightSpace C n η) ∧
    kashiwaraE C n i p.2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
    (kashiwaraF C n i ^ p.1) p.2 ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n}

/-- The vector `θ_i^(c) • g` attached to a pair `(c, g)` of the ladder. -/
noncomputable def lowerProduct (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C n i ξ) :
    IntegrableModule.RootForm C n :=
  dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (LusztigAlgebraB.theta C i) j.1.1 • j.1.2

variable {C n}

/-- In weight `λ - ξ` of height `r + 1`, every vector `θ_i^(s) • y` with `s ≥ 1` and `y` in the
rational form is a combination over `ℚ[q, q⁻¹]` of the vectors of the ladder of depth at least
`s`. -/
theorem GlobalInv.dividedPower_smul_mem_span (h : LoopOutput C) {r : ℕ} (hV : GlobalInv C n r)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (s : ℕ) (hs : 1 ≤ s) {η : I →₀ ℕ}
    (hη : η + Finsupp.single i s = ξ) {y : IntegrableModule.RootForm C n} (hy : y ∈ rationalForm C n)
    (hyη : y ∈ weightSpace C n η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • y ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (lowerProduct C n i ξ '' {j | s ≤ j.1.1}) := by
  suffices H : ∀ (m s : ℕ), 1 ≤ s → ∀ {η : I →₀ ℕ}, η + Finsupp.single i s = ξ →
      ∀ {y : IntegrableModule.RootForm C n}, y ∈ rationalForm C n → y ∈ weightSpace C n η → ξ i - s = m →
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) s • y ∈
        Submodule.span (laurentSubalgebra ℚ ℚ) (lowerProduct C n i ξ '' {j | s ≤ j.1.1}) from
    H _ s hs hη hy hyη rfl
  clear hs hη hy hyη s η y
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih => ?_
  intro s hs η hη y hy hyη hm
  have hdeg : η.degree ≤ r := by
    have h1 := congrArg Finsupp.degree hη
    rw [map_add, Finsupp.degree_single, hξ] at h1
    omega
  -- deeper vectors, by the induction hypothesis
  have hdeep : ∀ (t : ℕ), s < t → ∀ z ∈ lowerForm C n i t, z ∈ weightSpace C n ξ →
      z ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (lowerProduct C n i ξ '' {j | s ≤ j.1.1}) := by
    intro t ht z hz hzξ
    refine (Submodule.span_le.mpr ?_ : lowerFormPart C n i t ξ ≤ _)
      (mem_lowerFormPart C n i hz hzξ)
    rintro _ ⟨s', η', y', hs', hη', hy', hyη', rfl⟩
    have hlt : ξ i - s' < m := by
      have h1 := congrArg (fun ν : I →₀ ℕ => ν i) hη'
      have h2 := congrArg (fun ν : I →₀ ℕ => ν i) hη
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1 h2
      omega
    have h2 := ih _ hlt s' (by omega) hη' hy' hyη' rfl
    have hsub : {j : lowerIndex C n i ξ | s' ≤ j.1.1} ⊆ {j | s ≤ j.1.1} := fun j hj =>
      le_trans (by omega : s ≤ s') hj
    exact Submodule.span_mono (Set.image_mono hsub) h2
  have hy' := hV.span η hdeg y hy hyη
  refine Submodule.span_induction (p := fun y _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • y ∈
      Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C n i ξ '' {j | s ≤ j.1.1})) ?_ ?_ ?_ ?_ hy'
  · rintro g ⟨hg, hgη⟩
    have hgξ : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • g ∈ weightSpace C n ξ := by
      have h1 := dividedPower_theta_smul_mem_weightSpace C n i s hgη
      rwa [hη] at h1
    rcases hV.lower η hdeg g hg hgη i with hE | hL
    · by_cases hF : (kashiwaraF C n i ^ s) g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
      · exact hdeep (s + 1) (Nat.lt_succ_self s) _
          (h.dividedPower_smul_mem_lowerForm_succ i hg.1 hgη
            (mk_mem_crystalImage_iff.mp (mk_mem_crystalImage_of_mem_globalBasis hg)).1 hE hF) hgξ
      · exact Submodule.subset_span ⟨⟨(s, g), hs, hg, ⟨η, hη, hgη⟩, hE, hF⟩, le_refl s, rfl⟩
    · refine hdeep (s + 1) (Nat.lt_succ_self s) _ ?_ hgξ
      have hL' : ∀ z ∈ lowerForm C n i 1,
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) s • z ∈ lowerForm C n i (s + 1) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨s', hs', y', hy', rfl⟩ := hz
          rw [← mul_smul,
            dividedPower_mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (s + s')),
            smul_assoc]
          exact Submodule.smul_mem _
            (⟨_, qBinomial_mem _ _ (qUnit_mem_laurentSubalgebra C i)
              (qUnit_inv_mem_laurentSubalgebra C i) (s + s') s⟩ : laurentSubalgebra ℚ ℚ)
            (dividedPower_theta_smul_mem_lowerForm C n i (by omega) hy')
        | zero =>
          rw [smul_zero]
          exact zero_mem _
        | add a b _ _ ha hb =>
          rw [smul_add]
          exact add_mem ha hb
        | smul a b _ hb =>
          rw [smul_comm]
          exact Submodule.smul_mem _ a hb
      exact hL' g hL
  · rw [smul_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [smul_comm]
    exact Submodule.smul_mem _ a hb

/-- In weight `λ - ξ` of height `r + 1`, every vector `θ_i^(s) • u` with `s ≥ 1` and `u` a
weight vector is a combination over `ℚ(q)` of the vectors of the ladder of depth at least `s`. -/
theorem GlobalInv.dividedPower_smul_mem_span_field (h : LoopOutput C) {r : ℕ}
    (hV : GlobalInv C n r) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (s : ℕ) (hs : 1 ≤ s)
    {η : I →₀ ℕ} (hη : η + Finsupp.single i s = ξ) {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • u ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C n i ξ '' {j | s ≤ j.1.1}) := by
  refine Submodule.span_induction (p := fun u _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) s • u ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C n i ξ '' {j | s ≤ j.1.1})) ?_ ?_ ?_ ?_
    (weightSpace_le_span_wordVector C n η hu)
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := hV.dividedPower_smul_mem_span h i hξ s hs hη
      (smul_vector_mem_dividedPowerSpan C n (laurentSubalgebra ℚ ℚ)
        (LusztigAlgebraB.mk_word_mem_integralForm C (laurentSubalgebra ℚ ℚ) w))
      (hw ▸ wordVector_mem_weightSpace C n w)
    exact Submodule.span_le_restrictScalars (laurentSubalgebra ℚ ℚ) (RatFunc ℚ) _ h1
  · rw [smul_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [smul_comm]
    exact Submodule.smul_mem _ a hb

/-- The vector `θ_i^(c) • g` of the ladder differs from `f̃_i ^ c g` by a combination over
`ℚ(q)` of deeper vectors of the ladder. -/
theorem GlobalInv.lowerProduct_sub_mem (h : LoopOutput C) {r : ℕ} (hV : GlobalInv C n r) (i : I)
    {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (j : lowerIndex C n i ξ) :
    lowerProduct C n i ξ j - (kashiwaraF C n i ^ j.1.1) j.1.2 ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C n i ξ '' {j' | j.1.1 < j'.1.1}) := by
  obtain ⟨-, -, ⟨η, hη, hgη⟩, -, -⟩ := j.2
  refine (Submodule.span_le.mpr ?_) (dividedPower_smul_sub_kashiwaraF_pow_mem C n i j.1.1 hgη)
  rintro _ ⟨s, μ, u, hs, hu, hμ, rfl⟩
  have h1 := hV.dividedPower_smul_mem_span_field h i hξ s (by omega) (hμ.trans hη) hu
  have hsub : {j' : lowerIndex C n i ξ | s ≤ j'.1.1} ⊆ {j' | j.1.1 < j'.1.1} := fun j' hj' =>
    lt_of_lt_of_le hs hj'
  exact Submodule.span_mono (Set.image_mono hsub) h1

/-- Two pairs of the ladder with `f̃_i ^ c g ≡ f̃_i ^ c' g'` modulo `q L(λ)` are equal. -/
theorem GlobalInv.eq_of_kashiwaraF_pow_sub_mem (h : LoopOutput C) {r : ℕ} (hV : GlobalInv C n r)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (j j' : lowerIndex C n i ξ)
    (hjj' : (kashiwaraF C n i ^ j.1.1) j.1.2 - (kashiwaraF C n i ^ j'.1.1) j'.1.2 ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) : j = j' := by
  obtain ⟨⟨c, g⟩, hc, hg, ⟨η, hη, hgη⟩, hgE, hgF⟩ := j
  obtain ⟨⟨c', g'⟩, hc', hg', ⟨η', hη', hgη'⟩, hgE', hgF'⟩ := j'
  simp only at hjj' hη hη' hgη hgη' hgE hgE' hgF hgF'
  obtain ⟨rfl, h1⟩ := (h.basis n).eq_of_pow_lower_sub_mem i hg.2.1
    (mk_mem_crystalImage_of_mem_globalBasis hg) hg'.2.1
    (mk_mem_crystalImage_of_mem_globalBasis hg') hgE hgE' hgF hgF' hjj'
  have hηη' : η = η' := add_right_cancel (hη.trans hη'.symm)
  subst hηη'
  have hdeg : η.degree ≤ r := by
    have h2 := congrArg Finsupp.degree hη
    rw [map_add, Finsupp.degree_single, hξ] at h2
    omega
  have h2 := hV.inj η hdeg (g - g') (sub_mem hg.1 hg'.1) (sub_mem hgη hgη') h1
    (by rw [map_sub, hg.2.2.1, hg'.2.2.1]; exact sub_mem hg.2.1 hg'.2.1)
  rw [sub_eq_zero] at h2
  subst h2
  rfl

/-- **The ladder along `F_i`.**  In weight `λ - ξ` of height `r + 1`, a combination over
`ℚ[q, q⁻¹]` of vectors `θ_i^(s) • y` with `s ≥ 1` and `y` in the rational form that lies in
`q L(λ)` and whose bar image lies in `L(λ)` is zero. -/
theorem GlobalInv.eq_zero_of_mem_lowerForm (h : LoopOutput C) {r : ℕ} (hV : GlobalInv C n r)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ lowerForm C n i 1) (hxξ : x ∈ weightSpace C n ξ)
    (hxq : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hxb : bar C n x ∈ crystalLattice C n) : x = 0 := by
  have hd : ∀ j : lowerIndex C n i ξ, j.1.1 ≤ r + 1 := by
    intro j
    obtain ⟨-, -, ⟨η, hη, -⟩, -, -⟩ := j.2
    have h1 := congrArg Finsupp.degree hη
    rw [map_add, Finsupp.degree_single, hξ] at h1
    omega
  have hT : ∀ j : lowerIndex C n i ξ,
      bar C n (lowerProduct C n i ξ j) = lowerProduct C n i ξ j := by
    intro j
    rw [lowerProduct, bar_smul_of_algebra, LusztigAlgebraB.bar_dividedPower_theta, j.2.2.1.2.2.1]
  obtain ⟨G, -, hG2, hG3, hG4, hG5⟩ := Crystal.exists_triangular (crystalLattice C n)
    (bar C n) (fun a x => bar_smul C n a x) (fun j : lowerIndex C n i ξ => j.1.1)
    (r + 1) hd (lowerProduct C n i ξ) (fun j => (kashiwaraF C n i ^ j.1.1) j.1.2) hT
    (fun j => kashiwaraF_pow_mem_crystalLattice C n i _ j.2.2.1.2.1)
    (hV.lowerProduct_sub_mem h i hξ)
  have hGB : ∀ j, (Submodule.Quotient.mk (G j) : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n := by
    intro j
    have h1 : (Submodule.Quotient.mk (G j) : IntegrableModule.RootForm C n ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk ((kashiwaraF C n i ^ j.1.1) j.1.2) :=
      (Submodule.Quotient.eq _).mpr (hG4 j)
    rw [h1]
    exact ((h.basis n).mk_pow_lower i j.2.2.1.2.1
      (mk_mem_crystalImage_of_mem_globalBasis j.2.2.1) j.1.1 j.2.2.2.2.2).2.1
  have hspan : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) := by
    rw [hG5]
    refine (Submodule.span_le.mpr ?_ : lowerFormPart C n i 1 ξ ≤ _)
      (mem_lowerFormPart C n i hx hxξ)
    rintro _ ⟨s, η, y, hs, hη, hy, hyη, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range _ _)
      (hV.dividedPower_smul_mem_span h i hξ s hs hη hy hyη)
  have hinj : Function.Injective (fun j : lowerIndex C n i ξ =>
      (⟨Submodule.Quotient.mk (G j), hGB j⟩ : crystalImage C n)) := by
    intro j j' hjj'
    have h1 : (Submodule.Quotient.mk (G j) : IntegrableModule.RootForm C n ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = Submodule.Quotient.mk (G j') :=
      congrArg Subtype.val hjj'
    rw [Submodule.Quotient.eq] at h1
    refine hV.eq_of_kashiwaraF_pow_sub_mem h i hξ j j' ?_
    have h2 := sub_mem (add_mem h1 (hG4 j')) (hG4 j)
    convert h2 using 1
    abel
  exact Crystal.eq_zero_of_mem_span (crystalLattice C n) (bar C n)
    (fun a x => bar_smul C n a x) G hG3 hG2 ((h.basis n).basis_indep.comp _ hinj) hspan hxq hxb

end IntegrableModule.RootForm

end QuantumGroup
