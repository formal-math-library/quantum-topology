/-
Lattices do not see more than the powers of a parameter.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Admissible
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Parameter
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartChange

/-!
# Change of a parameter

Let `S → S'` carry a parameter `f` over `R` to a parameter over `R`, as for the expansion of the
functions near a section in powers of a local coordinate.  Then lattices for `(S, S[1/f])` are
those for `(S', S'[1/f])`, and so are admissible ones.

## Main results

* `Algebra.IsParameter.isChartChange`: the functions on every multiple of `f` stay the same.
* `Algebra.IsParameter.exists_mapLattice_eq`, `Algebra.IsParameter.eq_of_mapLattice_eq`: lattices
  correspond.
* `Algebra.IsParameter.isAdmissible_of_mapLattice`: admissibility descends.
-/

noncomputable section

open HopfAlgebra BeilinsonDrinfeldGrassmannian

namespace Algebra.IsParameter

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
  [Algebra S S'] [IsScalarTower R S S'] {f : S} (hf : IsParameter R f)
  (hf' : IsParameter R (algebraMap S S' f))
include hf hf'

/-- The value on the section is kept. -/
theorem constant_algebraMap (s : S) : hf'.constant (algebraMap S S' s) = hf.constant s := by
  obtain ⟨q, hq⟩ := hf.exists_eq_constant_add s
  have h1 : algebraMap S S' s =
      algebraMap R S' (hf.constant s) + algebraMap S S' f * algebraMap S S' q := by
    rw [IsScalarTower.algebraMap_apply R S S', ← map_mul, ← map_add, ← hq]
  obtain ⟨q', hq'⟩ := hf'.exists_eq_constant_add (algebraMap S S' s)
  refine hf'.bijective.1 (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
    ⟨algebraMap S S' q - q', ?_⟩))
  linear_combination h1.symm.trans hq'

/-- The divided part is kept. -/
theorem divided_algebraMap (s : S) :
    hf'.divided (algebraMap S S' s) = algebraMap S S' (hf.divided s) := by
  refine sub_eq_zero.1 (hf'.regular _ ?_)
  have h1 := hf'.constant_add_divided (algebraMap S S' s)
  have h2 := congrArg (algebraMap S S') (hf.constant_add_divided s)
  rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply] at h2
  rw [constant_algebraMap hf hf'] at h1
  linear_combination h1 - h2

/-- The Taylor coefficients are kept. -/
theorem coeffs_algebraMap (m : ℕ) (s : S) :
    hf'.coeffs m (algebraMap S S' s) = hf.coeffs m s := by
  have key : ∀ j, (hf'.divided ^ j) (algebraMap S S' s) =
      algebraMap S S' ((hf.divided ^ j) s) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, divided_algebraMap hf hf', pow_succ',
        Module.End.mul_apply]
  funext j
  simp [coeffs, key, constant_algebraMap hf hf']

/-- **A change of parameter keeps the functions on every multiple.** -/
theorem isChartChange : IsChartChange S' f := by
  refine ⟨fun e b ↦ ?_, fun e a ha ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hf'.exists_truncation_add e b
    refine ⟨taylor e f (hf'.coeffs e b), q, ?_⟩
    conv_lhs => rw [hq]
    congr 1
    simp [truncation, taylor_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  · obtain ⟨c, hc⟩ := ha
    have h0 : hf.coeffs e a = 0 := by
      rw [← coeffs_algebraMap hf hf', hc, hf'.coeffs_pow_mul]
    obtain ⟨q, hq⟩ := hf.exists_truncation_add e a
    exact ⟨q, by rw [hq, truncation, LinearMap.comp_apply, h0, map_zero, zero_add]⟩

variable {n : ℕ} {k K K' : Type*} [Field k] [CommRing K] [CommRing K'] [Algebra k K]
  [Algebra k K'] [Algebra S K] [Algebra S' K'] [IsLocalization.Away f K]
  [IsLocalization.Away (algebraMap S S' f) K'] [FaithfulSMul S K] [FaithfulSMul S' K']
  [Algebra R K] [IsScalarTower R S K] [Algebra R K'] [IsScalarTower R S' K']
  {ψ : K →ₐ[k] K'} (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s))
include hψ

/-- A submodule in a band whose image is a lattice is a lattice. -/
theorem isFrameLattice_of_mapLattice {N : ℕ} {Λ : Submodule S (Fin n → K)} (h : InBand f N Λ)
    (hΛ' : IsFrameLattice (mapLattice S' ψ Λ)) : IsFrameLattice Λ := by
  have hc := isChartChange hf hf'
  have h' := inBand_mapLattice (ψ := ψ) hψ h
  obtain ⟨_, _⟩ := hΛ'.projective_bandQuotient hf' h'
  let F : (Fin n → K) →ₗ[R] Fin n → K' :=
    { toFun := fun w ↦ ψ ∘ w
      map_add' := fun a b ↦ funext fun i ↦ map_add ψ (a i) (b i)
      map_smul' := fun r a ↦ funext fun i ↦ by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R S K, hψ,
          IsScalarTower.algebraMap_apply R S' K', ← IsScalarTower.algebraMap_apply R S S'] }
  have hupper : ∀ w ∈ upperBound K f n N, F w ∈ upperBound K' (algebraMap S S' f) n N := by
    intro w hw i
    obtain ⟨r, hr⟩ := hw i
    refine ⟨algebraMap S S' r, ?_⟩
    show _ = _ * ψ (w i)
    rw [← hψ, hr, map_mul, hψ, map_pow]
  let U : upperBound K f n N →ₗ[R] upperBound K' (algebraMap S S' f) n N :=
    { toFun := fun w ↦ ⟨F w, hupper _ w.2⟩
      map_add' := fun a b ↦ Subtype.ext (F.map_add (a : Fin n → K) b)
      map_smul' := fun r a ↦ Subtype.ext (F.map_smul r (a : Fin n → K)) }
  let π := (Submodule.mkQ ((mapLattice S' ψ Λ).comap
    (upperBound K' (algebraMap S S' f) n N).subtype)).restrictScalars R ∘ₗ U
  let θ : BandQuotient f N Λ →ₗ[R] BandQuotient (algebraMap S S' f) N (mapLattice S' ψ Λ) :=
    (((Λ.comap (upperBound K f n N).subtype).restrictScalars R).liftQ π fun w hw ↦
      (Submodule.Quotient.mk_eq_zero _).2 (comp_mem_mapLattice ψ hw)) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap
  have hθmk : ∀ w : upperBound K f n N, θ (Submodule.Quotient.mk w) = π w := fun w ↦ rfl
  have hθ : Function.Bijective θ := by
    refine ⟨(injective_iff_map_eq_zero θ).2 fun y hy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hθmk] at hy
      exact (Submodule.Quotient.mk_eq_zero _).2
        (hc.mem_of_comp_mem hψ h
          (show ψ ∘ (w : Fin n → K) ∈ mapLattice S' ψ Λ from
            (Submodule.Quotient.mk_eq_zero ((mapLattice S' ψ Λ).comap
              (upperBound K' (algebraMap S S' f) n N).subtype) (x := U w)).1 hy))
    · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      choose r hr using (mem_upperBound (f := algebraMap S S' f)).1 hx
      choose a c hac using fun i ↦ hc.exists_add_pow_mul (2 * N) (r i)
      refine ⟨Submodule.Quotient.mk ⟨divPow K f n N a, range_divPow (K := K) f (n := n) N ▸
        LinearMap.mem_range_self _ a⟩, ?_⟩
      rw [hθmk]
      refine (Submodule.Quotient.eq _).2 ?_
      show ψ ∘ divPow K f n N a - x ∈ mapLattice S' ψ Λ
      have he : ψ ∘ divPow K f n N a - x =
          fun i ↦ algebraMap S' K' (algebraMap S S' f ^ N * -c i) := funext fun i ↦ by
        refine (isUnit_algebraMap_pow (algebraMap S S' f) N).mul_left_cancel ?_
        have hd := congrArg ψ (pow_mul_divPow (K := K) f N a i)
        simp only [map_mul, hψ, map_pow] at hd
        rw [Pi.sub_apply, Function.comp_apply, mul_sub, ← hr i, hac i, map_pow, hd]
        simp only [map_add, map_mul, map_pow, map_neg]
        ring
      rw [he]
      exact h'.lower fun i ↦ -c i
  let e := LinearEquiv.ofBijective θ hθ
  have : Module.Projective R (BandQuotient f N Λ) := .of_equiv e.symm
  have : Module.Finite R (BandQuotient f N Λ) := .equiv e.symm
  exact isFrameLattice_of_projective_bandQuotient hf h

/-- **Every lattice after the change comes from one before.** -/
theorem exists_mapLattice_eq {Λ' : Submodule S' (Fin n → K')} (hΛ' : IsFrameLattice Λ') :
    ∃ Λ : Submodule S (Fin n → K), IsFrameLattice Λ ∧ mapLattice S' ψ Λ = Λ' := by
  obtain ⟨N, hN⟩ := hΛ'.exists_inBand (algebraMap S S' f)
  obtain ⟨Λ, hΛ, rfl⟩ := (isChartChange hf hf').exists_mapLattice_eq hψ hN
  exact ⟨Λ, isFrameLattice_of_mapLattice hf hf' hψ hΛ hΛ', rfl⟩

omit [FaithfulSMul S K] [Algebra R K] [IsScalarTower R S K] [Algebra R K'] [IsScalarTower R S' K']
  [IsLocalization.Away (algebraMap S S' f) K'] in
/-- **The image determines the lattice.** -/
theorem eq_of_mapLattice_eq {Λ₁ Λ₂ : Submodule S (Fin n → K)} (h₁ : IsFrameLattice Λ₁)
    (h₂ : IsFrameLattice Λ₂) (he : mapLattice S' ψ Λ₁ = mapLattice S' ψ Λ₂) : Λ₁ = Λ₂ := by
  obtain ⟨N₁, hN₁⟩ := h₁.exists_inBand f
  obtain ⟨N₂, hN₂⟩ := h₂.exists_inBand f
  exact (isChartChange hf hf').mapLattice_injective hψ hN₁ hN₂ he

omit [FaithfulSMul S K] [Algebra R K] [IsScalarTower R S K] [Algebra R K'] [IsScalarTower R S' K']
  [IsLocalization.Away (algebraMap S S' f) K'] in
/-- An element of `K` with integral image is integral. -/
theorem mem_range_of_map_mem {x : K} (hx : ψ x ∈ (algebraMap S' K').range) :
    x ∈ (algebraMap S K).range := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨⟨s, _, J, rfl⟩, hJ⟩ := IsLocalization.surj (Submonoid.powers f) x
  have hdvd : algebraMap S S' f ^ J ∣ algebraMap S S' s := by
    refine ⟨b, FaithfulSMul.algebraMap_injective S' K' ?_⟩
    have h := congrArg ψ hJ
    simp only [map_mul, hψ, ← hb, map_pow] at h
    rw [map_mul, map_pow, ← h]
    ring
  obtain ⟨a, rfl⟩ := (isChartChange hf hf').pow_dvd J s hdvd
  refine ⟨a, (isUnit_algebraMap_pow f J).mul_left_cancel ?_⟩
  rw [← map_mul, ← hJ, mul_comm]

variable [Algebra k S] [IsScalarTower k S K] [Algebra k S'] [IsScalarTower k S' K']
  {H : Type*} [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ) {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
include hμ hc

omit [FaithfulSMul S K] [Algebra R K] [IsScalarTower R S K] [Algebra R K'] [IsScalarTower R S' K']
  [IsLocalization.Away (algebraMap S S' f) K'] in
/-- **A lattice with admissible image is admissible.** -/
theorem isAdmissible_of_mapLattice {Λ : Submodule S (Fin n → K)} (hΛ : IsFrameLattice Λ)
    (h : IsAdmissible k c (mapLattice S' ψ Λ)) : IsAdmissible k c Λ := by
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hΛ
  have hψ' : ∀ s : S, ψ (algebraMap S K s) ∈ (algebraMap S' K').range := fun s ↦ ⟨_, (hψ s).symm⟩
  exact (isAdmissible_iff hv hφ hres hμ hc).2 fun w hw ↦ mem_range_of_map_mem hf hf' hψ
    ((isAdmissible_mapLattice_iff hv hφ hres hμ hc hψ').1 h w hw)

end Algebra.IsParameter

end
