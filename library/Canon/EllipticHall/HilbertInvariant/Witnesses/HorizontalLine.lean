/-
The horizontal line of the elliptic Hall algebra for independent parameters.
-/
import Canon.EllipticHall.MacdonaldRepresentation.Witnesses.HorizontalLine
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists

/-!
# The horizontal line for independent parameters

The representation over the algebraic closure, where the parameters have square roots, extends the
one over the given field, so the horizontal line acts by multiplications over every field.

## Main results

* `EllipticHall.HilbertInvariantTests.apply_map`: the representation over a larger field.
* `EllipticHall.HilbertInvariantTests.apply_horizontal`: `(q^(-m) - 1) u_(m,0)` multiplies by
  `p_m`.
-/

noncomputable section

namespace EllipticHall.HilbertInvariantTests

open FurtherTheory HallAlgebra MvPolynomial SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}
  {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The representation over a larger field extends the one over the smaller field. -/
theorem apply_map {L : Type*} [Field L] [Algebra K L] [CharZero L]
    (hqt : AlgebraicIndependent ℚ ![q, t]) (h : IsMacdonaldRepresentation q t ρ)
    {ρ' : nonnegative (algebraMap K L q) (algebraMap K L t) →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (h' : IsMacdonaldRepresentation (algebraMap K L q) (algebraMap K L t) ρ') (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) (f : MvPolynomial ℕ K) :
    ρ' (nonnegativeU _ _ x hx) (MvPolynomial.map (algebraMap K L) f) =
      MvPolynomial.map (algebraMap K L) (ρ (nonnegativeU q t x hx) f) := by
  have hα := alpha_ne_zero hqt
  obtain ⟨b, hbc, hbu⟩ := exists_ringHom_hallAlgebra (L := L) q t (hα 1 one_pos)
  obtain ⟨B, hB⟩ := exists_macdonaldBasis hqt
  set j := MvPolynomial.map (σ := ℕ) (algebraMap K L)
  have hjs : ∀ (c : K) f, j (c • f) = algebraMap K L c • j f := fun c f => by
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
  have hle := adjoin_vertical_horizontal q t hα
  have key : ∀ a (ha : a ∈ Algebra.adjoin K (u q t '' {x | (x : ℤ × ℤ).1 = 0 ∨
      (x : ℤ × ℤ) = (1, 0)})), ∃ a' : nonnegative (algebraMap K L q) (algebraMap K L t),
      (a' : HallAlgebra _ _) = b a ∧ ∀ f, ρ' a' (j f) = j (ρ ⟨a, hle.le ha⟩ f) := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      have hx0 : 0 ≤ (x : ℤ × ℤ).1 := by
        rcases hx with e | e <;> rw [e]
        exact zero_le_one
      have hU : ∀ h, (⟨u q t x, h⟩ : nonnegative q t) = nonnegativeU q t x hx0 := fun _ =>
        Subtype.ext (coe_nonnegativeU h.not_root x hx0).symm
      refine ⟨nonnegativeU _ _ x hx0, by rw [hbu, coe_nonnegativeU h'.not_root], fun f => ?_⟩
      rw [hU]
      rcases hx with e | e
      · induction (B.span_eq ▸ Submodule.mem_top : f ∈ Submodule.span K (Set.range B)) using
          Submodule.span_induction with
        | mem f hf =>
          obtain ⟨μ, rfl⟩ := hf
          rw [h'.vertical _ x hx0 (Prod.ext e rfl) μ _
            (isMacdonaldFunction_map hqt ((hB μ _).2 rfl)),
            h.vertical _ x hx0 (Prod.ext e rfl) μ _ ((hB μ _).2 rfl), hjs]
          simp [verticalEigenvalue, j]
        | zero => simp
        | add f g _ _ hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
        | smul c f _ hf => rw [hjs, map_smul, hf, map_smul, hjs]
      · have e1 := h'.horizontal x hx0 e (j f)
        have e2 := congrArg j (h.horizontal x hx0 e f)
        rw [hjs, map_mul, map_powerSum_ringHom, ← e1, map_sub, map_inv₀, map_one] at e2
        refine (smul_right_injective _ (sub_ne_zero.2 fun e => h'.not_root 1 one_pos ?_) e2).symm
        rw [pow_one, inv_eq_one.1 e]
    | algebraMap c =>
      refine ⟨algebraMap L _ (algebraMap K L c), (hbc c).symm, fun f => ?_⟩
      rw [AlgHom.commutes, Module.algebraMap_end_apply, ← hjs]
      have e : (⟨algebraMap K _ c, hle.le (Subalgebra.algebraMap_mem _ c)⟩ : nonnegative q t) =
        algebraMap K _ c := Subtype.ext (Subalgebra.coe_algebraMap _ c).symm
      rw [e, AlgHom.commutes, Module.algebraMap_end_apply]
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha, ha'⟩ := ihx
      obtain ⟨a', hb, hb'⟩ := ihy
      refine ⟨a + a', by rw [Subalgebra.coe_add, ha, hb, map_add], fun f => ?_⟩
      rw [map_add, LinearMap.add_apply, ha', hb', ← map_add, ← LinearMap.add_apply, ← map_add,
        AddMemClass.mk_add_mk]
    | mul x y hx hy ihx ihy =>
      obtain ⟨a, ha, ha'⟩ := ihx
      obtain ⟨a', hb, hb'⟩ := ihy
      refine ⟨a * a', by rw [Subalgebra.coe_mul, ha, hb, map_mul], fun f => ?_⟩
      rw [map_mul, Module.End.mul_apply, hb', ha', ← Module.End.mul_apply, ← map_mul,
        MulMemClass.mk_mul_mk]
  have hmem : u q t x ∈ nonnegative q t :=
    coe_nonnegativeU h.not_root x hx ▸ (nonnegativeU q t x hx).2
  obtain ⟨a, ha, hf⟩ := key (u q t x) (hle.ge hmem)
  have e1 : a = nonnegativeU _ _ x hx :=
    Subtype.ext (by rw [ha, hbu, coe_nonnegativeU h'.not_root])
  have e2 : (⟨u q t x, hmem⟩ : nonnegative q t) = nonnegativeU q t x hx :=
    Subtype.ext (coe_nonnegativeU h.not_root x hx).symm
  rw [← e1, hf, e2]

/-- **The horizontal line multiplies**: for independent parameters `(q^(-m) - 1) u_(m,0)` multiplies
by `p_m`. -/
theorem apply_horizontal (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q t ρ) {m : ℕ} (hm : 0 < m) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) (he : (x : ℤ × ℤ) = ((m : ℤ), 0)) (g : MvPolynomial ℕ K) :
    (q⁻¹ ^ m - 1) • ρ (nonnegativeU q t x hx) g = powerSum K m * g := by
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := exists_sqrt hqt
  obtain ⟨ρ', h', -⟩ := existsUnique_isMacdonaldRepresentation
    (algebraicIndependent_algebraMap (L := AlgebraicClosure K) hqt)
  refine MvPolynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective ?_
  have e := MacdonaldRepresentationTests.horizontal_line f hfr hfv (by simp [hr]) (by simp [hv]) h'
    hm x he (((algebraMap K (AlgebraicClosure K) q)⁻¹ ^ m - 1) • nonnegativeU _ _ x hx)
    (by rw [Subalgebra.coe_smul, coe_nonnegativeU h'.not_root])
    (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g)
  rw [map_smul, LinearMap.smul_apply, apply_map hqt h h'] at e
  rw [map_mul, map_powerSum_ringHom, ← e, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  simp

end EllipticHall.HilbertInvariantTests

end
