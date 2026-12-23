import Canon.Lemmas.ClassicalLanglands.LineModule.Homology
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The support of the cohomology of a symbol on the projective line

The complex of a coherent sheaf on the cotangent bundle of the projective line has no homology over
points where the sheaf does not meet the zero section, and no cohomology in the top degree over
points where it meets the zero section in finitely many points only.

## Main results

* `Polynomial.exists_mul_add_mul_eq_C`: polynomials that are coprime at a prime ideal.
* `Module.notMem_support_of_forall_exists_smul_mem`: the lemma of Nakayama at a prime ideal.
* `LineSheaf.FormMap.notMem_support_homology`
* `LineSheaf.FormMap.notMem_support_coker`
-/

noncomputable section

open Polynomial Submodule

/-- Polynomials in endomorphisms that correspond under a linear map. -/
theorem LinearMap.apply_aeval {S Q Q' : Type*} [CommRing S] [AddCommGroup Q] [Module S Q]
    [AddCommGroup Q'] [Module S Q'] {f : Q →ₗ[S] Q'} {a : Module.End S Q} {b : Module.End S Q'}
    (h : ∀ x, f (a x) = b (f x)) (g : S[X]) (x : Q) : f (aeval a g x) = aeval b g (f x) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [aeval_monomial, LinearMap.apply_end_pow h]

/-- Let a polynomial be constant modulo a prime ideal, and let the leading coefficient of another
one be outside this ideal. Then they generate a constant outside the ideal. -/
theorem Polynomial.exists_mul_add_mul_eq_C {S : Type*} [CommRing S] {p : Ideal S} [p.IsPrime]
    {f g : S[X]} {s : S} (hs : s ∉ p) (hf : f - C s ∈ p.map C) {n : ℕ} (hg : g.natDegree ≤ n)
    (hn : g.coeff n ∉ p) : ∃ s' ∉ p, ∃ u v, f * u + g * v = C s' := by
  obtain ⟨u, v, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree + 1) (n := n) f g
    (Nat.le_succ _) hg (.inl (Nat.succ_ne_zero _))
  refine ⟨_, fun h1 => ?_, u, v, h⟩
  have h2 : f.map (Ideal.Quotient.mk p) = C (Ideal.Quotient.mk p s) := by
    ext i
    have h3 := Ideal.mem_map_C_iff.1 hf i
    rw [coeff_sub, ← Ideal.Quotient.eq] at h3
    rw [coeff_map, h3, ← map_C, coeff_map]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← resultant_map_map, h2, resultant_C_left, coeff_map] at h1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hs hn
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hn)) (pow_ne_zero _ hs) h1

/-- Elements of a ring with two generators `t` and `x`, up to multiples of `x`. -/
theorem Polynomial.exists_eq_aeval_add_mul {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    {t x : T} (h : Algebra.adjoin S {t, x} = ⊤) (a : T) : ∃ (f : S[X]) (r : T),
      a = aeval t f + x * r := by
  induction (h ▸ Algebra.mem_top : a ∈ Algebra.adjoin S {t, x}) using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact ⟨X, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap s => exact ⟨C s, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, r, rfl⟩ := ha
    obtain ⟨g, q, rfl⟩ := hb
    exact ⟨f + g, r + q, by rw [map_add]; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f, r, rfl⟩ := ha
    obtain ⟨g, q, rfl⟩ := hb
    exact ⟨f * g, aeval t f * q + r * (aeval t g + x * q), by rw [map_mul]; ring⟩

/-- Let no point of the support of a module lie over a prime ideal and be a zero of `x`. Then a
polynomial in `t` that is constant modulo this ideal is a multiple of `x` on the module. -/
theorem Polynomial.exists_aeval_sub_mul_mem_annihilator {S T Q : Type*} [CommRing S] [CommRing T]
    [Algebra S T] [AddCommGroup Q] [Module T Q] [Module.Finite T Q] {t x : T}
    (h : Algebra.adjoin S {t, x} = ⊤) (p : PrimeSpectrum S)
    (hp : ∀ q ∈ Module.support T Q, x ∈ q.asIdeal → q.comap (algebraMap S T) ≠ p) :
    ∃ s ∉ p.asIdeal, ∃ f : S[X], f - C s ∈ p.asIdeal.map C ∧ ∃ r : T,
      aeval t f - x * r ∈ Module.annihilator T Q := by
  obtain ⟨I, hI⟩ : ∃ I, I = Module.annihilator T Q ⊔ Ideal.span {x} ⊔
    p.asIdeal.map (algebraMap S T) := ⟨_, rfl⟩
  obtain ⟨s, hs, h1⟩ : ∃ s ∉ p.asIdeal, algebraMap S T s ∈ I := by
    by_contra! h1
    obtain ⟨q, hq, hIq, hd⟩ := Ideal.exists_le_prime_disjoint I
      (p.asIdeal.primeCompl.map (algebraMap S T)) (Set.disjoint_right.2 (by
        rintro _ ⟨s, hs, rfl⟩
        exact h1 s hs))
    rw [hI] at hIq
    refine hp ⟨q, hq⟩
      (Module.mem_support_iff_of_finite.2 ((le_sup_left.trans le_sup_left).trans hIq))
      (hIq (Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))))
      (PrimeSpectrum.ext (le_antisymm (fun s hs => ?_) ?_))
    · by_contra hs'
      exact Set.disjoint_right.1 hd ⟨s, hs', rfl⟩ hs
    · exact Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hIq)
  have h2 (z : T) (hz : z ∈ p.asIdeal.map (algebraMap S T)) :
      ∃ g ∈ p.asIdeal.map C, ∃ r : T, z = aeval t g + x * r := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨C s, Ideal.mem_map_of_mem C hs, 0, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add z z' _ _ h2 h3 =>
      obtain ⟨g, hg, r, rfl⟩ := h2
      obtain ⟨g', hg', r', rfl⟩ := h3
      exact ⟨g + g', add_mem hg hg', r + r', by rw [map_add]; ring⟩
    | smul a z _ h2 =>
      obtain ⟨g, hg, r, rfl⟩ := h2
      obtain ⟨f, q, rfl⟩ := exists_eq_aeval_add_mul h a
      exact ⟨f * g, Ideal.mul_mem_left _ f hg, aeval t f * r + q * (aeval t g + x * r), by
        rw [map_mul, smul_eq_mul]
        ring⟩
  rw [hI] at h1
  obtain ⟨_, hy, z, hz, h3⟩ := Submodule.mem_sup.1 h1
  obtain ⟨y, hy, _, hx, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
  obtain ⟨g, hg, q, rfl⟩ := h2 z hz
  refine ⟨s, hs, C s - g, by simpa using hg, r + q, ?_⟩
  have h4 : y + x * r + (aeval t g + x * q) - aeval t g - x * (r + q) = y := by ring
  rwa [map_sub, aeval_C, ← h3, h4]

/-- Polynomials in `t` which are multiples of `x` on a module. -/
theorem Polynomial.aeval_apply_eq {S T Q : Type*} [CommRing S] [CommRing T] [Algebra S T]
    [AddCommGroup Q] [Module S Q] [Module T Q] [IsScalarTower S T Q] {t x r : T}
    {τ σ : Module.End S Q} (hτ : ∀ y, τ y = t • y) (hσ : ∀ y, σ y = x • y) {f : S[X]}
    (h : aeval t f - x * r ∈ Module.annihilator T Q) (a : Q) : aeval τ f a = σ (r • a) := by
  have h1 := Module.mem_annihilator.1 h a
  rw [sub_smul, sub_eq_zero] at h1
  rw [hσ, smul_smul, ← h1, show τ = Algebra.lsmul S S Q t from LinearMap.ext hτ,
    aeval_algHom_apply]
  rfl

/-- A polynomial that is not zero modulo a prime ideal has a first coefficient outside it. -/
theorem Polynomial.exists_eq_add_X_pow_mul {S : Type*} [CommRing S] {p : Ideal S} {g : S[X]}
    (hg : g ∉ p.map C) : ∃ q ∈ p.map C, ∃ c ∉ p, ∃ (k : ℕ) (f : S[X]),
      g = q + X ^ k * (C c + X * f) := by
  classical
  have h : ∃ k, g.coeff k ∉ p := by
    by_contra! h
    exact hg (Ideal.mem_map_C_iff.2 h)
  obtain ⟨k, hk, hk'⟩ : ∃ k, g.coeff k ∉ p ∧ ∀ i < k, g.coeff i ∈ p :=
    ⟨Nat.find h, Nat.find_spec h, fun i hi => not_not.1 (Nat.find_min h hi)⟩
  have hq (i : ℕ) : (∑ j ∈ Finset.range k, monomial j (g.coeff j)).coeff i =
      if i < k then g.coeff i else 0 := by
    simp [finsetSum_coeff, coeff_monomial]
  obtain ⟨g', hg'⟩ : X ^ k ∣ g - ∑ j ∈ Finset.range k, monomial j (g.coeff j) :=
    X_pow_dvd_iff.2 fun i hi => by rw [coeff_sub, hq, if_pos hi, sub_self]
  refine ⟨∑ j ∈ Finset.range k, monomial j (g.coeff j), Ideal.mem_map_C_iff.2 fun i => ?_,
    g.coeff k, hk, k, divX g', ?_⟩
  · rw [hq]
    split_ifs with hi
    · exact hk' i hi
    · exact zero_mem _
  · have h1 : g'.coeff 0 = g.coeff k := by
      have h2 := congrArg (coeff · k) hg'
      simp only [coeff_sub, hq, lt_irrefl, if_false, sub_zero] at h2
      rw [h2, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    rw [← h1, add_comm (C _), mul_comm X, divX_mul_X_add, ← hg']
    ring

/-- **The lemma of Nakayama** at a prime ideal. -/
theorem Module.notMem_support_of_forall_exists_smul_mem {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] {p : PrimeSpectrum S}
    (h : ∀ m : M, ∃ s ∉ p.asIdeal, s • m ∈ p.asIdeal • (⊤ : Submodule S M)) :
    p ∉ Module.support S M := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add z z' h1 h2 => rw [h1, h2, add_zero]
  | tmul a m =>
    obtain ⟨s, hs, h1⟩ := h m
    have h2 (r : S) (hr : r ∈ p.asIdeal) (b : p.asIdeal.ResidueField) : r • b = 0 := by
      rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 hr, zero_mul]
    have h3 (a : p.asIdeal.ResidueField) (y : M) (hy : y ∈ p.asIdeal • (⊤ : Submodule S M)) :
        a ⊗ₜ[S] y = 0 := by
      induction hy using Submodule.smul_induction_on' with
      | smul r hr y _ => rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', h2 r hr,
          TensorProduct.zero_tmul]
      | add y _ z _ h3 h4 => rw [TensorProduct.tmul_add, h3, h4, add_zero]
    have h4 := h3 ((algebraMap S p.asIdeal.ResidueField s)⁻¹ * a) _ h1
    rwa [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_inv_cancel_left₀
      (mt Ideal.algebraMap_residueField_eq_zero.1 hs)] at h4

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] (L : LineSheaf S N₀ N₁ N)

/-- Sections over a chart of a sheaf with empty fibre over a prime ideal. -/
theorem exists_smul_eq_zero {p : Ideal S} [p.IsPrime] {f₀ f₁ : S[X]} {s₀ s₁ : S} (hs₀ : s₀ ∉ p)
    (hf₀ : f₀ - C s₀ ∈ p.map C) (hs₁ : s₁ ∉ p) (hf₁ : f₁ - C s₁ ∈ p.map C)
    (h₀ : ∀ a, aeval L.coord₀ f₀ a = 0) (h₁ : ∀ b, aeval L.coord₁ f₁ b = 0) (a : N₀) :
    ∃ s ∉ p, s • a = 0 := by
  obtain ⟨j, b, hb⟩ := L.exists_res₁ (L.res₀ a)
  obtain ⟨d, hd⟩ : ∃ d, d = f₁.natDegree := ⟨_, rfl⟩
  have h2 : L.res₀ (aeval L.coord₀ (reflect d f₁) a) =
      (L.coord ^ (d + j)) (L.res₁ (aeval L.coord₁ f₁ b)) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reflect_le.trans (by simp [hd]) :
      (reflect d f₁).natDegree ≤ d)), aeval_eq_sum_range' (Nat.lt_succ_of_le hd.ge),
      ← Finset.sum_range_reflect, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul, coeff_reflect,
      revAt_le (by omega), L.res₀_pow_coord₀, ← hb]
    rw [show d.succ - 1 - i = d - i by omega, Nat.sub_sub_self hi, ← L.pow_coord_res₁ i b,
      ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_add, ← pow_add,
      show d - i + j + i = d + j by omega]
  rw [h₁, map_zero, map_zero] at h2
  obtain ⟨l, hl⟩ := L.exists_coord₀ _ h2
  have h3 : (reflect d f₁).natDegree ≤ d := natDegree_reflect_le.trans (by simp [hd])
  obtain ⟨s, hs, u, v, h4⟩ := exists_mul_add_mul_eq_C (g := X ^ l * reflect d f₁) (n := l + d) hs₀
    hf₀ (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le l) h3)) fun h4 => hs₁ (by
      rw [add_comm, coeff_X_pow_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self] at h4
      have h5 := Ideal.mem_map_C_iff.1 hf₁ 0
      rw [coeff_sub, coeff_C_zero] at h5
      simpa using sub_mem h4 h5)
  refine ⟨s, hs, ?_⟩
  have h5 : s • a = aeval L.coord₀ (C s) a := by simp
  rw [h5, ← h4, mul_comm f₀, mul_comm (X ^ l * _), map_add, map_mul, map_mul, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.mul_apply, h₀, map_zero, map_mul, Module.End.mul_apply,
    map_pow, aeval_X, hl, map_zero, add_zero]

/-- Sections over both charts of a sheaf with empty fibre over a prime ideal. -/
theorem exists_smul_eq_zero_inter {p : Ideal S} [p.IsPrime] {f₀ f₁ : S[X]} {s₀ s₁ : S}
    (hs₀ : s₀ ∉ p) (hf₀ : f₀ - C s₀ ∈ p.map C) (hs₁ : s₁ ∉ p) (hf₁ : f₁ - C s₁ ∈ p.map C)
    (h₀ : ∀ a, aeval L.coord₀ f₀ a = 0) (h₁ : ∀ b, aeval L.coord₁ f₁ b = 0) (c : N) :
    ∃ s ∉ p, s • c = 0 := by
  obtain ⟨i, a, h⟩ := L.exists_res₀ c
  obtain ⟨s, hs, h2⟩ := L.exists_smul_eq_zero hs₀ hf₀ hs₁ hf₁ h₀ h₁ a
  exact ⟨s, hs, (L.coord ^ i).injective (by rw [map_smul, ← h, ← map_smul, h2, map_zero, map_zero])⟩

namespace FormMap

variable {L} (ξ : L.FormMap) (hξ : ∀ y, ξ.op (L.coord y) = L.coord (ξ.op y))
  {T₀ T₁ : Type*} [CommRing T₀] [Algebra S T₀] [Module T₀ N₀] [IsScalarTower S T₀ N₀]
  [CommRing T₁] [Algebra S T₁] [Module T₁ N₁] [IsScalarTower S T₁ N₁]
  [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] {t₀ x₀ : T₀} {t₁ x₁ : T₁}
  (h₀ : Algebra.adjoin S {t₀, x₀} = ⊤) (ht₀ : ∀ y, L.coord₀ y = t₀ • y)
  (hx₀ : ∀ y, ξ.op₀ y = x₀ • y)
  (h₁ : Algebra.adjoin S {t₁, x₁} = ⊤) (ht₁ : ∀ y, L.coord₁ y = t₁ • y)
  (hx₁ : ∀ y, ξ.op₁ y = x₁ • y)

include hξ h₀ ht₀ hx₀ h₁ ht₁ hx₁

/-- **No cohomology where the fibre is empty.** -/
theorem notMem_support_homology (p : PrimeSpectrum S)
    (hp₀ : ∀ q ∈ Module.support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) ≠ p)
    (hp₁ : ∀ q ∈ Module.support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) ≠ p) :
    p ∉ Module.support S (ξ.d.Homology ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  obtain ⟨s₀, hs₀, f₀, hf₀, r₀, hr₀⟩ := exists_aeval_sub_mul_mem_annihilator h₀ p hp₀
  obtain ⟨s₁, hs₁, f₁, hf₁, r₁, hr₁⟩ := exists_aeval_sub_mul_mem_annihilator h₁ p hp₁
  have k₀ := aeval_apply_eq ht₀ hx₀ hr₀
  have k₁ := aeval_apply_eq ht₁ hx₁ hr₁
  have c₀ (a : N₀ ⧸ LinearMap.range ξ.op₀) : aeval h.cokernel.coord₀ f₀ a = 0 := by
    obtain ⟨a, rfl⟩ := mkQ_surjective _ a
    refine (LinearMap.apply_aeval (f := mkQ _) (a := L.coord₀) (fun _ => rfl) f₀ a).symm.trans ?_
    rw [k₀]
    exact (Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  have c₁ (b : N₁ ⧸ LinearMap.range ξ.op₁) : aeval h.cokernel.coord₁ f₁ b = 0 := by
    obtain ⟨b, rfl⟩ := mkQ_surjective _ b
    refine (LinearMap.apply_aeval (f := mkQ _) (a := L.coord₁) (fun _ => rfl) f₁ b).symm.trans ?_
    rw [k₁]
    exact (Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  have d₀ (a : LinearMap.ker ξ.op₀) : aeval h.kernel.coord₀ f₀ a = 0 := by
    refine Subtype.ext ((LinearMap.apply_aeval (f := Submodule.subtype _) (b := L.coord₀)
      (fun _ => rfl) f₀ a).trans ((k₀ _).trans ?_))
    rw [hx₀, smul_comm, ← hx₀]
    exact (congrArg (r₀ • ·) a.2).trans (smul_zero r₀)
  have d₁ (b : LinearMap.ker ξ.op₁) : aeval h.kernel.coord₁ f₁ b = 0 := by
    refine Subtype.ext ((LinearMap.apply_aeval (f := Submodule.subtype _) (b := L.coord₁)
      (fun _ => rfl) f₁ b).trans ((k₁ _).trans ?_))
    rw [hx₁, smul_comm, ← hx₁]
    exact (congrArg (r₁ • ·) b.2).trans (smul_zero r₁)
  refine Module.notMem_support_iff'.2 fun z => ?_
  obtain ⟨⟨⟨a, b, c⟩, hz⟩, rfl⟩ := mkQ_surjective _ z
  obtain ⟨q₀, hq₀, e₀⟩ := h.cokernel.exists_smul_eq_zero hs₀ hf₀ hs₁ hf₁ c₀ c₁ (mkQ _ a)
  obtain ⟨q₁, hq₁, e₁⟩ := h.cokernel.flip.exists_smul_eq_zero hs₁ hf₁ hs₀ hf₀ c₁ c₀ (mkQ _ b)
  obtain ⟨α, hα⟩ := (Quotient.mk_eq_zero (LinearMap.range ξ.op₀)).1 e₀
  obtain ⟨β, hβ⟩ := (Quotient.mk_eq_zero (LinearMap.range ξ.op₁)).1 e₁
  obtain ⟨c', hc'⟩ : ∃ c', (q₀ * q₁) • (a, b, c) - ξ.d (q₁ • α, q₀ • β) = (0, 0, c') :=
    ⟨_, Prod.ext (by simp [hα, smul_smul, mul_comm]) (Prod.ext (by simp [hβ, smul_smul]) rfl)⟩
  have hc : ξ.op c' = 0 := by
    have h2 := congrArg ξ.e hc'
    rw [map_sub, map_smul, LinearMap.mem_ker.1 hz, ← LinearMap.comp_apply, ξ.e_comp_d] at h2
    simpa using h2.symm
  obtain ⟨q, hq, e⟩ := h.kernel.exists_smul_eq_zero_inter hs₀ hf₀ hs₁ hf₁ d₀ d₁ ⟨c', hc⟩
  refine ⟨q * (q₀ * q₁), ?_, (Quotient.mk_eq_zero _).2 ⟨q • (q₁ • α, q₀ • β), ?_⟩⟩
  · exact fun h3 => (p.2.mem_or_mem h3).elim hq fun h3 => (p.2.mem_or_mem h3).elim hq₀ hq₁
  · have h3 : q • ((q₀ * q₁) • (a, b, c) - ξ.d (q₁ • α, q₀ • β)) = 0 := by
      rw [hc']
      exact Prod.ext (smul_zero q) (Prod.ext (smul_zero q) (congrArg Subtype.val e))
    rw [smul_sub, sub_eq_zero, smul_smul] at h3
    exact (map_smul ξ.d _ _).trans h3.symm

omit h₁ [Module.Finite T₁ N₁] [Algebra S T₁] [IsScalarTower S T₁ N₁] in
/-- **No cohomology in the top degree where the fibre is finite.** -/
theorem notMem_support_coker (p : PrimeSpectrum S) {g : S[X]} (hg : g ∉ p.asIdeal.map C) {a : T₀}
    (hga : aeval t₀ g + a * x₀ ∈ Module.annihilator T₀ N₀) :
    p ∉ Module.support S (N ⧸ LinearMap.range ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  have := ξ.finite_coker hξ h₀ ht₀ hx₀ ht₁ hx₁
  obtain ⟨q, hq, c, hc, k, f, rfl⟩ := exists_eq_add_X_pow_mul hg
  refine Module.notMem_support_of_forall_exists_smul_mem fun m => ?_
  obtain ⟨y, rfl⟩ := mkQ_surjective _ m
  obtain ⟨W, hW⟩ : ∃ W, W = p.asIdeal • (⊤ : Submodule S N) ⊔ LinearMap.range ξ.op := ⟨_, rfl⟩
  have h2 (i : ℕ) (w : N) (hw : (L.coord ^ i) w ∈ W) : w ∈ W := by
    have h3 : W ≤ W.comap (L.coord ^ i).symm.toLinearMap := by
      rw [hW]
      refine sup_le ((smul_top_le_comap_smul_top _ _).trans (comap_mono le_sup_left)) ?_
      rintro _ ⟨v, rfl⟩
      refine mem_sup_right ⟨(L.coord ^ i).symm v, (L.coord ^ i).injective ?_⟩
      rw [← h.op_pow, LinearEquiv.apply_symm_apply]
      exact ((L.coord ^ i).apply_symm_apply _).symm
    exact ((L.coord ^ i).symm_apply_apply w) ▸ h3 hw
  have ht (j : ℕ) (b : N₀) : (L.coord ^ j) (L.res₀ b) = L.res₀ (t₀ ^ j • b) := by
    rw [← L.res₀_pow_coord₀, show L.coord₀ = Algebra.lsmul S S N₀ t₀ from LinearMap.ext ht₀,
      ← map_pow]
    rfl
  have h3 (b : N₀) : L.res₀ ((algebraMap S T₀ c + t₀ * aeval t₀ f) • b) ∈ W := by
    refine h2 k _ ?_
    have h4 : aeval t₀ q • b ∈ p.asIdeal • (⊤ : Submodule S N₀) := by
      rw [aeval_eq_sum_range, Finset.sum_smul]
      refine sum_mem fun j _ => ?_
      rw [smul_assoc]
      exact smul_mem_smul (Ideal.mem_map_C_iff.1 hq j) trivial
    have h5 := Module.mem_annihilator.1 hga b
    rw [map_add, map_mul, map_pow, map_add, aeval_C, aeval_X, map_mul, aeval_X, add_smul, add_smul,
      mul_smul, mul_comm a, mul_smul x₀, ← hx₀] at h5
    have h6 : aeval t₀ q • b + ξ.op₀ (a • b) =
        -(t₀ ^ k • (algebraMap S T₀ c + t₀ * aeval t₀ f) • b) := by
      rw [eq_neg_iff_add_eq_zero, ← h5]
      abel
    rw [ht, ← neg_mem_iff, ← map_neg, ← h6, map_add, ξ.res₀_op₀, hW]
    exact add_mem_sup (smul_top_le_comap_smul_top _ _ h4) ⟨_, rfl⟩
  obtain ⟨i, b, hb⟩ := L.exists_res₀ y
  refine ⟨c ^ i, fun hi => hc (p.2.mem_of_pow_mem i hi), ?_⟩
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (algebraMap S T₀ c) (-(t₀ * aeval t₀ f)) i
  have h4 : c ^ i • y - L.res₀ ((-aeval t₀ f) ^ i • b) ∈ W := by
    refine h2 i _ ?_
    have h5 := h3 (r • b)
    rw [smul_smul, ← sub_neg_eq_add, ← hr, sub_smul, map_sub, ← map_pow, algebraMap_smul, map_smul,
      hb, ← mul_neg, mul_pow, mul_smul, ← ht] at h5
    rwa [map_sub, map_smul]
  rw [hW] at h4
  obtain ⟨w, hw, _, ⟨v, rfl⟩, h5⟩ := mem_sup.1 h4
  have h6 : mkQ (LinearMap.range ξ.e) (c ^ i • y) = mkQ _ w := by
    refine (Submodule.Quotient.eq _).2 ⟨((-aeval t₀ f) ^ i • b, 0, -v), ?_⟩
    rw [ξ.e_apply, map_zero, map_zero, map_zero, zero_sub, map_neg, neg_neg,
      eq_sub_iff_add_eq.2 h5]
    abel
  rw [← map_smul, h6]
  exact smul_top_le_comap_smul_top _ (mkQ _) hw

end FormMap

end LineSheaf
