import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Canon.RepresentationTheory.GeometricLanglands.Oper.Action
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The action of the automorphisms of the formal disc on formal coordinates

An automorphism `φ` of `R((t))` in `Aut O(R)` restricts to `R⟦t⟧`, and sends the parameter `t` to
`a₀ + a₁ t + ⋯` with `a₀` nilpotent and `a₁` a unit.  Hence `φ ∘ α` is a formal coordinate when `α`
is one, with a centre infinitesimally close to that of `α`.

## Main results

* `AlgebraicGeometry.coordAutSMul`: the action of `Aut O(R)` on the formal coordinates.
* `ComplementaryLemmas.FormalCoordinate.centre`: the centre of a formal coordinate, its value at `t = 0`.
* `ComplementaryLemmas.FormalCoordinate.infinitesimallyClose_centre`: `Aut O(R)` moves the centre by
  nilpotents.
* `ComplementaryLemmas.FormalCoordinate.not_forall_map_eq`: no ring under `R((t))` but the zero ring
  identifies a formal coordinate with its centre.
-/

noncomputable section

open scoped LaurentSeries PowerSeries

universe u

namespace LaurentSeries

variable {R : Type u} [CommRing R]

/-- A power series has no negative coefficients as a Laurent series. -/
theorem ofPowerSeries_coeff_neg (f : R⟦X⟧) {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ R f).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  simp only [Nat.castOrderEmbedding_apply] at hi
  omega

/-- A Laurent series with no negative coefficients lies in `R[[t]]`. -/
theorem ofPowerSeries_mk_coeff {x : R⸨X⸩} (hx : ∀ i < 0, x.coeff i = 0) :
    HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => x.coeff n) = x := by
  ext i
  rcases lt_or_ge i 0 with hi | hi
  · rw [ofPowerSeries_coeff_neg _ hi, hx i hi]
  · lift i to ℕ using hi
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- The restriction `R[[t]] → R[[t]]` of `φ ∈ Aut O(R)`. -/
def coordAutPowerSeries (φ : coordAut R) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  have key : ∀ f : R⟦X⟧, HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n =>
      ((φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R f)).coeff n) =
      (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R f) := fun f =>
    ofPowerSeries_mk_coeff (φ.2.1.1 _ fun _ hi => ofPowerSeries_coeff_neg f hi)
  { toFun := fun f => PowerSeries.mk fun n =>
      ((φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R f)).coeff n
    map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by rw [key, map_one, map_one]
    map_mul' := fun f g => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      rw [key, map_mul, map_mul, map_mul, key, key]
    map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by rw [key, map_zero, map_zero]
    map_add' := fun f g => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      rw [key, map_add, map_add, map_add, key, key]
    commutes' := fun r => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      rw [key]
      exact (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).commutes r }

/-- `coordAutPowerSeries φ` is `φ` on `R[[t]] ⊆ R((t))`. -/
theorem ofPowerSeries_coordAutPowerSeries (φ : coordAut R) (f : R⟦X⟧) :
    HahnSeries.ofPowerSeries ℤ R (coordAutPowerSeries φ f) =
      (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R f) :=
  ofPowerSeries_mk_coeff ((φ.2.1.1 _ fun _ hi => ofPowerSeries_coeff_neg f hi))

/-- The `t`-coefficient of a product: `(fg)₁ = f₀ g₁ + f₁ g₀`. -/
theorem powerSeries_coeff_one_mul (f g : R⟦X⟧) : PowerSeries.coeff 1 (f * g) =
    PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- For an `R`-algebra endomorphism `ψ` of `R[[t]]`, `(ψ f)₁ ≡ (ψ t)₁ f₁` modulo `(ψ t)₀`. -/
theorem powerSeries_coeff_one_algHom (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧) (f : R⟦X⟧) :
    ∃ r, PowerSeries.coeff 1 (ψ f) =
      PowerSeries.coeff 1 (ψ PowerSeries.X) * PowerSeries.coeff 1 f +
        PowerSeries.constantCoeff (ψ PowerSeries.X) * r := by
  set g := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f
  set g' := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) g
  have hf := PowerSeries.eq_X_mul_shift_add_const f
  have hg := PowerSeries.eq_X_mul_shift_add_const g
  refine ⟨PowerSeries.coeff 1 (ψ g) + PowerSeries.coeff 1 (ψ PowerSeries.X) *
    PowerSeries.constantCoeff (ψ g'), ?_⟩
  have h1 : PowerSeries.coeff 1 f = PowerSeries.constantCoeff g := by
    simp only [PowerSeries.constantCoeff_mk, zero_add, g]
  have hC : ∀ c, ψ (PowerSeries.C c) = PowerSeries.C c := fun c => by
    rw [PowerSeries.C_eq_algebraMap, AlgHom.commutes]
  have hcg : PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (ψ PowerSeries.X) *
      PowerSeries.constantCoeff (ψ g') + PowerSeries.constantCoeff g := by
    conv_lhs => rw [hg]
    rw [map_add, map_mul, hC, map_add, map_mul, PowerSeries.constantCoeff_C]
  conv_lhs => rw [hf]
  rw [map_add, map_mul, hC, map_add, powerSeries_coeff_one_mul, PowerSeries.coeff_C,
    if_neg one_ne_zero, add_zero, hcg, h1]
  ring

/-- For `φ ∈ Aut O(R)`, the constant term `a₀` of `φ(t) = a₀ + a₁ t + ⋯` is nilpotent. -/
theorem coordAut_isNilpotent_constantCoeff (φ : coordAut R) :
    IsNilpotent (PowerSeries.constantCoeff (coordAutPowerSeries φ PowerSeries.X)) := by
  obtain ⟨m, hm⟩ := φ.2.1.2 1
  refine ⟨m.toNat, ?_⟩
  have h := hm (HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ m.toNat)) (fun i hi => by
    rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.coeff_single_of_ne]
    have := Int.self_le_toNat m
    omega) 0 (by norm_num)
  rw [← ofPowerSeries_coordAutPowerSeries] at h
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (coordAutPowerSeries φ (PowerSeries.X ^ m.toNat)) 0
  rw [Nat.cast_zero] at h0
  rwa [h0, map_pow, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] at h

/-- For `φ ∈ Aut O(R)`, the `t`-coefficient `a₁` of `φ(t) = a₀ + a₁ t + ⋯` is a unit. -/
theorem coordAut_isUnit_coeff_one (φ : coordAut R) :
    IsUnit (PowerSeries.coeff 1 (coordAutPowerSeries φ PowerSeries.X)) := by
  obtain ⟨r, hr⟩ := powerSeries_coeff_one_algHom (coordAutPowerSeries φ⁻¹)
    (coordAutPowerSeries φ PowerSeries.X)
  have hX : coordAutPowerSeries φ⁻¹ (coordAutPowerSeries φ PowerSeries.X) = PowerSeries.X :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      rw [ofPowerSeries_coordAutPowerSeries, ofPowerSeries_coordAutPowerSeries]
      exact (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩).symm_apply_apply _
  rw [hX, PowerSeries.coeff_one_X] at hr
  have hu : IsUnit (1 - PowerSeries.constantCoeff (coordAutPowerSeries φ⁻¹ PowerSeries.X) * r) :=
    ((Commute.all _ r).isNilpotent_mul_right
      (coordAut_isNilpotent_constantCoeff φ⁻¹)).isUnit_one_sub
  have he : PowerSeries.coeff 1 (coordAutPowerSeries φ⁻¹ PowerSeries.X) *
      PowerSeries.coeff 1 (coordAutPowerSeries φ PowerSeries.X) =
      1 - PowerSeries.constantCoeff (coordAutPowerSeries φ⁻¹ PowerSeries.X) * r := by
    linear_combination -hr
  exact isUnit_of_mul_isUnit_right (he ▸ hu)

end LaurentSeries

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {R : Type u}
  [CommRing R] [Algebra k R]

/-- `X^(R)` is stable under `Aut O(R)`: `φ ∘ α^*` is again a formal coordinate. -/
theorem comp_mem_formalCoordinates (φ : LaurentSeries.coordAut R)
    (α : formalCoordinates k B R) :
    ((LaurentSeries.coordAutPowerSeries φ).restrictScalars k).comp α.1 ∈
      formalCoordinates k B R := by
  set ψ := LaurentSeries.coordAutPowerSeries φ
  set J := Ideal.span (Set.range fun b => PowerSeries.coeff 1 (ψ (α.1 b)))
  obtain ⟨u, hu⟩ := LaurentSeries.coordAut_isUnit_coeff_one φ
  have hle : (⊤ : Ideal R) ≤ J ⊔ Ideal.span {PowerSeries.constantCoeff (ψ PowerSeries.X)} := by
    rw [← α.2, Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨r, hr⟩ := LaurentSeries.powerSeries_coeff_one_algHom ψ (α.1 b)
    have he : PowerSeries.coeff 1 (α.1 b) = ↑u⁻¹ * (PowerSeries.coeff 1 (ψ (α.1 b)) -
        PowerSeries.constantCoeff (ψ PowerSeries.X) * r) := by
      rw [hr, ← hu, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change PowerSeries.coeff 1 (α.1 b) ∈ J ⊔ _
    rw [he]
    refine Ideal.mul_mem_left _ _ (sub_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨b, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle Submodule.mem_top)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have hunit : IsUnit y := by
    rw [eq_sub_of_add_eq hyz]
    exact ((Commute.all _ _).isNilpotent_mul_left
      (LaurentSeries.coordAut_isNilpotent_constantCoeff φ)).isUnit_one_sub
  exact Ideal.eq_top_of_isUnit_mem _ hy hunit

variable (k B R) in
/-- The action `α^* ↦ φ ∘ α^*` of `Aut O(R)` on `X^(R)`. -/
def coordAutSMul (φ : LaurentSeries.coordAut R) (α : formalCoordinates k B R) :
    formalCoordinates k B R :=
  ⟨_, comp_mem_formalCoordinates φ α⟩

/-- `φ • α^* = φ ∘ α^*` in `R((t))`. -/
theorem ofPowerSeries_coordAutSMul (φ : LaurentSeries.coordAut R)
    (α : formalCoordinates k B R) (b : B) :
    HahnSeries.ofPowerSeries ℤ R ((coordAutSMul k B R φ α).1 b) =
      (φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R (α.1 b)) :=
  LaurentSeries.ofPowerSeries_coordAutPowerSeries φ (α.1 b)

/-- The identity of `Aut O(R)` fixes `X^(R)`. -/
theorem coordAutSMul_one (α : formalCoordinates k B R) : coordAutSMul k B R 1 α = α :=
  Subtype.ext <| AlgHom.ext fun b => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <|
    ofPowerSeries_coordAutSMul 1 α b

/-- `α^* ↦ φ ∘ α^*` is a left action. -/
theorem coordAutSMul_mul (φ ψ : LaurentSeries.coordAut R) (α : formalCoordinates k B R) :
    coordAutSMul k B R (φ * ψ) α = coordAutSMul k B R φ (coordAutSMul k B R ψ α) :=
  Subtype.ext <| AlgHom.ext fun b => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [ofPowerSeries_coordAutSMul, ofPowerSeries_coordAutSMul, ofPowerSeries_coordAutSMul]
    rfl

end AlgebraicGeometry

namespace ComplementaryLemmas.FormalCoordinate

open AlgebraicGeometry

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The centre `B → R` of a formal coordinate `α^* : B → R⟦t⟧`: its value at `t = 0`. -/
def centre (α : formalCoordinates k B R) : B →ₐ[k] R :=
  { (PowerSeries.constantCoeff (R := R)).comp α.1.toRingHom with
    commutes' := fun c => by
      change PowerSeries.constantCoeff (α.1 (algebraMap k B c)) = _
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }

/-- `Aut O(R)` moves the centre of a formal coordinate by nilpotents. -/
theorem infinitesimallyClose_centre (φ : LaurentSeries.coordAut R) (α : formalCoordinates k B R) :
    MeromorphicJets.InfinitesimallyClose (centre (coordAutSMul k B R φ α)) (centre α) := fun b => by
  have h := PowerSeries.eq_X_mul_shift_add_const (α.1 b)
  set g := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) (α.1 b)
  have hC : LaurentSeries.coordAutPowerSeries φ
      (PowerSeries.C (PowerSeries.constantCoeff (α.1 b))) =
        PowerSeries.C (PowerSeries.constantCoeff (α.1 b)) :=
    (LaurentSeries.coordAutPowerSeries φ).commutes _
  have e : centre (coordAutSMul k B R φ α) b - centre α b =
      PowerSeries.constantCoeff (LaurentSeries.coordAutPowerSeries φ PowerSeries.X) *
        PowerSeries.constantCoeff (LaurentSeries.coordAutPowerSeries φ g) := by
    change PowerSeries.constantCoeff (LaurentSeries.coordAutPowerSeries φ (α.1 b)) - _ = _
    rw [h, map_add, map_mul, map_add, map_mul, hC, PowerSeries.constantCoeff_C]
    exact add_sub_cancel_right _ _
  rw [e]
  exact (Commute.all _ _).isNilpotent_mul_right
    (LaurentSeries.coordAut_isNilpotent_constantCoeff φ)

/-- No map from `R((t))` to a nontrivial ring identifies a formal coordinate with its centre: the
coefficients of `t` generate the unit ideal, and `t` is invertible in `R((t))`. -/
theorem not_forall_map_eq (α : formalCoordinates k B R) {K : Type*} [CommRing K] [Nontrivial K]
    (θ : R⸨X⸩ →+* K) :
    ¬ ∀ b, θ (HahnSeries.ofPowerSeries ℤ R (α.1 b)) =
      θ (HahnSeries.ofPowerSeries ℤ R (PowerSeries.C (centre α b))) := by
  intro h
  let θ' : R⟦X⟧ →+* K := θ.comp (HahnSeries.ofPowerSeries ℤ R)
  have hX : IsUnit (θ' PowerSeries.X) := by
    have : IsUnit (HahnSeries.ofPowerSeries ℤ R PowerSeries.X) := by
      rw [HahnSeries.ofPowerSeries_X]
      exact ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩, rfl⟩
    exact this.map θ
  have hJ : (⊤ : Ideal R) ≤ (RingHom.ker θ').map (PowerSeries.constantCoeff (R := R)) := by
    rw [← α.2, Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    refine (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).2
      ⟨PowerSeries.mk fun p => PowerSeries.coeff (p + 1) (α.1 b), ?_, by simp⟩
    have h1 := PowerSeries.eq_X_mul_shift_add_const (α.1 b)
    have h2 : θ' (α.1 b) = θ' (PowerSeries.C (centre α b)) := h b
    rw [RingHom.mem_ker, ← hX.mul_right_eq_zero, ← map_mul]
    rw [h1, map_add] at h2
    exact add_eq_right.1 h2
  obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).1
    (hJ (Submodule.mem_top (x := (1 : R))))
  have : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.2 (hf1 ▸ isUnit_one)
  exact not_isUnit_zero ((RingHom.mem_ker.1 hf) ▸ this.map θ')

end ComplementaryLemmas.FormalCoordinate
