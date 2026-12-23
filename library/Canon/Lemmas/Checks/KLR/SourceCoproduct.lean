import Canon.KLR.ParameterPolynomials
import Canon.KLR.StrandAddition
import Canon.KLR.TensorProductK0
import Canon.Lemmas.Crystal.WeightLatticeSl2
import Canon.Lemmas.FurtherNotions.TensorBar.TwoFactors
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.QuantumGroup.LatticeTwistedShapovalov

/-!
# The coproduct in Webster's theorem on tensor products

Webster's Theorem 4.38 sends the class of the projective module of a Stendhal triple to its standard
vector, for which the operators `F_i` act on a tensor product, and the Euler form to the twisted
Shapovalov form. Here it is shown that this fails for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`: for
`𝔰𝔩₂` and `V(1) ⊗ V(1)` the standard vector `F (v ⊗ v)` has the norm `3 - q⁻²`, and the
coefficients of the Euler form of a projective module with itself are dimensions. In
`KLR.TensorProductAlgebra.exists_addEquiv_k0_piTensorIntegralForm` the bar-conjugate coproduct
`F_i ⊗ K_i + 1 ⊗ F_i` stands in its place.

## Main results

* `Checks.TensorProductK0.not_exists_eulerForm_eq`: the theorem is false for the coproduct
  `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.
-/

open scoped TensorProduct DirectSum

namespace Checks.TensorProductK0

open KLR KLR.TensorProductAlgebra QuantumGroup QuantumGroup.IntegrableModule

/-- For `𝔰𝔩₂` and two red strands of weight `1` with one black strand on their right, the standard
vector formed with the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` has the norm `3 - q⁻²`. -/
theorem norm_standardVector_sl2 (h1 : WeightLattice.sl2.IsDominant (1 : ℤ))
    (s : StendhalTriple (fun (_ : Fin 2) i => (WeightLattice.sl2.coroot i (1 : ℤ)).toNat)
      ({0} : Multiset (Fin 1))) (hs : ∀ m, (s.kappa m).val = 0) :
    let p := standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1) s
    twistedShapovalov WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1) p p =
      3 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 h1,
    a = _ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 h1,
    b = _ := ⟨_, rfl⟩
  obtain ⟨haa, hab, hba, hbb⟩ : twistedShapovalov WeightLattice.sl2 _ _ a a = 1 ∧
      twistedShapovalov WeightLattice.sl2 _ _ a b = 0 ∧
      twistedShapovalov WeightLattice.sl2 _ _ b a = RatFunc.X - RatFunc.X⁻¹ ∧
      twistedShapovalov WeightLattice.sl2 _ _ b b = 1 :=
    (FurtherNotions.TensorBar.two_sl2_twist h1 ha hb).1
  have hp : standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1) s =
      (RatFunc.X : RatFunc ℚ)⁻¹ • a + b := by
    rw [ha, hb, uq_F_smul_eq_opF]
    refine (RootForm.standardVector_singleton_right (CartanDatum.typeA 1) _ 0 s (hs 0)
      (hs 1)).trans ?_
    rw [RootForm.piTensorF_tprod_vector_two]
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
    rw [hd, hc, mul_one, pow_one]
    rfl
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  simp only [hp, map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, haa,
    hab, hba, hbb, smul_eq_mul, RingHom.id_apply, map_inv₀, ratFuncBar_X]
  field_simp
  ring

/-- **The coproduct of the standard vectors.** For `𝔰𝔩₂`, the weights `(1, 1)`, every field and
every choice of parameters there is no map from the Grothendieck group to the integral form of
`V(1) ⊗ V(1)` that takes the classes of the projective modules of the Stendhal triples to the
standard vectors formed with the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` and the Euler form to the twisted
Shapovalov form. -/
theorem not_exists_eulerForm_eq {k : Type*} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]
    (h1 : WeightLattice.sl2.IsDominant (1 : ℤ)) :
    let C := CartanDatum.typeA 1
    let n := fun (_ : Fin 2) (i : Fin 1) => (WeightLattice.sl2.coroot i (1 : ℤ)).toNat
    let 𝒜 := fun ν : Multiset (Fin 1) => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let V := ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 (1 : ℤ) h1
    ¬ ∃ (B : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+ (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+
        LaurentSeries ℤ)
      (η : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →
        piTensorIntegralForm WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) fun _ => h1),
      K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q n B ∧
      (∀ (ν : Multiset (Fin 1)) (s : StendhalTriple n ν),
        (η (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
            (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
          standardVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1) s) ∧
      ∀ x y : ⨁ ν, KTheory.GradedK0 (𝒜 ν),
        (B x y).map (Int.castRingHom ℚ) =
          ((latticeTwistedShapovalov WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1)
            (η x) (η y) : RatFunc ℚ) : LaurentSeries ℚ) := by
  intro C n 𝒜 V
  rintro ⟨B, η, hB, hp, hη⟩
  let s : StendhalTriple n ({0} : Multiset (Fin 1)) :=
    ⟨KLRAlgebra.Seq.single 0, OrderHom.const _ 0⟩
  let P := projModule C.pairing (fun i => (C.d i : ℤ)) Q n s
  let x := DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) {0} (KTheory.SplitK0.of P)
  have h := hη x x
  have h' : latticeTwistedShapovalov WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) (fun _ => h1)
      (η x) (η x) = 3 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ :=
    (congrArg₂ (fun v w => twistedShapovalov WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
      (fun _ => h1) v w) (hp {0} s) (hp {0} s)).trans (norm_standardVector_sl2 h1 s fun _ => rfl)
  rw [h'] at h
  have h2 := congrArg (fun f => HahnSeries.coeff f (-2)) h
  have h3 : ((3 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ : RatFunc ℚ) : LaurentSeries ℚ).coeff (-2) =
      -1 := by
    have h4 : (3 : LaurentSeries ℚ) = HahnSeries.C 3 := (map_ofNat HahnSeries.C 3).symm
    rw [map_sub, map_inv₀, map_pow, RatFunc.coe_X, HahnSeries.single_pow, one_pow,
      HahnSeries.inv_single, inv_one, map_ofNat, h4, HahnSeries.coeff_sub, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne (by decide)]
    norm_num
  have h4 := (hB.2 {0} P.1 P.1 P.2 P.2 (-2)).2
  have h5 : ((Module.finrank k (P.1⟦(-2 : ℤ)⟧ ⟶ P.1) : ℤ) : ℚ) = -1 := by
    rw [← h4, ← h3]
    exact h2
  have h6 : (0 : ℚ) ≤ ((Module.finrank k (P.1⟦(-2 : ℤ)⟧ ⟶ P.1) : ℤ) : ℚ) := by positivity
  linarith

end Checks.TensorProductK0
