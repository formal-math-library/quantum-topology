/-
Objects of Temperley–Lieb type in a unitary braided fusion category: the path basis with the
braiding, density, and braiding universality.
-/
import Canon.Lemmas.BraidRep.SmallRank.KauffmanForm
import Canon.Lemmas.BraidRep.SmallRank.Loop
import Canon.Lemmas.BraidRep.SmallRank.PathBasisDense
import Canon.Lemmas.BraidRep.SmallRank.TLParity

/-!
# Objects of Temperley–Lieb type are braiding universal

Let `V` be an object of Temperley–Lieb type at `r ≥ 5` with the family `W 1, …, W (r - 1)` in a
unitary braided fusion category (`BraidRep.SmallRank.IsTLType`).

The braiding of `V` with itself is `a + a⁻¹ U` with `a = ζ A` or `a = ζ A⁻¹`, where
`A = kauffmanA r` is the number of the path model and `ζ⁴ = 1`, and the loop of `V` is
`ζ² · 2 cos(π/r)` (`IsTLType.exists_braiding_eq_kauffmanA` in
`Canon.Lemmas.BraidRep.SmallRank.KauffmanForm`).

* `IsTLType.exists_pathBasis`: the path basis together with the braiding. The spaces
  `Hom(W ℓ, V^{⊗(n+1)})` with `n + ℓ` even have bases indexed by the walks of the path model
  in which the cap-cups act by `ζ²` times the Temperley–Lieb matrices.
* `IsTLType.isBraidingUniversal`: `V` is braiding universal.
* `isBraidingUniversal_fibonacci`, `isBraidingUniversal_a15Half_one`,
  `isBraidingUniversal_a17Half_one`, `isBraidingUniversal_a13_one`,
  `isBraidingUniversal_a13_two`, `isBraidingUniversal_fibFib_one`,
  `isBraidingUniversal_fibFib_two`: the seven objects of Temperley–Lieb type of the unitary
  braided fusion categories with the fusion rules of `Canon.FusionRules.SmallRank`.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat JonesRep

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {r : ℕ} {V : C} {W : ℕ → C}

namespace IsTLType

variable [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

/-- **The path basis with the braiding**, for an object `V` of Temperley–Lieb type at `r ≥ 4`
with the family `W 1, …, W (r - 1)` in a unitary braided fusion category. There are an exact
pairing of `V` with itself, a fourth root of unity `ζ` and `a = ζ A` or `a = ζ A⁻¹`, for the
number `A = kauffmanA r` of the path model, such that the braiding of `V` with itself is
`a + a⁻¹ U`, the loop of `V` is `ζ² · 2 cos(π/r)`, and for `n + ℓ` even the morphisms
`W ℓ ⟶ V^{⊗(n+1)}` have a basis indexed by the walks of `n + 1` steps from `1` to `ℓ` in which
composition with the cap-cup on the strands `i, i + 1` is `ζ²` times the matrix of the
Temperley–Lieb generator of the path model at the sites `k, k + 1, k + 2`, where
`k + 1 + i = n`. -/
theorem exists_pathBasis (h : IsTLType r V W) (hr : 4 ≤ r) :
    ∃ (_ : ExactPairing V V) (ζ a : ℂ), ζ ^ 4 = 1 ∧
      (a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹) ∧
      (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V) ∧
      η_ V V ≫ ε_ V V = (ζ ^ 2 * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C) ∧
      ∀ (n ℓ : ℕ), 0 < ℓ → ℓ < r → (n + ℓ) % 2 = 0 →
        ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
          ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
            e v ≫ BraidRep.tl V n i =
              ζ ^ 2 • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨p⟩ := h.nonempty_exactPairing ℂ (by omega : 3 ≤ r)
  let := p
  obtain ⟨ζ, a, h4, ha, hβ, hloop⟩ := h.exists_braiding_eq_kauffmanA hr
  refine ⟨p, ζ, a, h4, ha, hβ, hloop, fun n ℓ h0 hl hpar => ?_⟩
  exact PathBasis.exists_linearEquiv_comp_tl_of_sign_of_parity (σ := ζ ^ 2)
    (by rw [← pow_add]; exact h4) hloop h.isParitySimpleFamily h.unit h.fusion n h0 hl
    (by omega)

/-- **An object of Temperley–Lieb type is braiding universal**: `V` of Temperley–Lieb type at
`r ≥ 5` other than `6` and `10` in a unitary braided fusion category. -/
theorem isBraidingUniversal (h : IsTLType r V W) (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) :
    IsBraidingUniversal V := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  obtain ⟨p, ζ, a, h4, ha, hβ, -, he⟩ := h.exists_pathBasis (by omega : 4 ≤ r)
  let := p
  refine isBraidingUniversal_of_linearEquiv_comp_tl h5 h6 h10 h4 ha.symm hβ W
    (h.simple 2 (by omega) (by omega)) (fun n Y hY => ?_)
    (fun n ℓ h0 hl hpar => he n ℓ h0 hl (by omega))
  have := hY
  rcases h.exists_iso_or_forall_eq_zero (by omega : 2 ≤ r) Y (n + 1) with
    ⟨ℓ, h0, hl, hpar, hi⟩ | hzero
  · exact Or.inl ⟨ℓ, h0, hl, by omega, hi⟩
  · exact Or.inr hzero

end IsTLType

section SmallRank

variable [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

/-- In a unitary braided fusion category with the Fibonacci fusion rules the object `τ` is
braiding universal. -/
theorem isBraidingUniversal_fibonacci {L : Fin 2 → C}
    (h : HasFusionRules ℂ FusionRules.fibonacci L) : IsBraidingUniversal (L 1) :=
  (isTLType_fibonacci h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 5)_{1/2}` the object
`α` is braiding universal. -/
theorem isBraidingUniversal_a15Half_one {L : Fin 3 → C}
    (h : HasFusionRules ℂ FusionRules.a15Half L) : IsBraidingUniversal (L 1) :=
  (isTLType_a15Half h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 7)_{1/2}` the object
`α` is braiding universal. -/
theorem isBraidingUniversal_a17Half_one {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.a17Half L) : IsBraidingUniversal (L 1) :=
  (isTLType_a17Half h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 3)` the object of spin
`1/2` is braiding universal. -/
theorem isBraidingUniversal_a13_one {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.a13 L) : IsBraidingUniversal (L 1) :=
  (isTLType_a13 h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 3)` the object of spin
`1` is braiding universal. -/
theorem isBraidingUniversal_a13_two {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.a13 L) : IsBraidingUniversal (L 2) :=
  (isTLType_a13_two h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `Fib × Fib` the object
`τ × 1` is braiding universal. -/
theorem isBraidingUniversal_fibFib_one {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.fibFib L) : IsBraidingUniversal (L 1) :=
  (isTLType_fibFib_one h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

/-- In a unitary braided fusion category with the fusion rules of `Fib × Fib` the object
`1 × τ` is braiding universal. -/
theorem isBraidingUniversal_fibFib_two {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.fibFib L) : IsBraidingUniversal (L 2) :=
  (isTLType_fibFib_two h).isBraidingUniversal (by norm_num) (by norm_num) (by norm_num)

end SmallRank

end BraidRep.SmallRank
