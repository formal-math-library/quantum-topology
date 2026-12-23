/-
The weights of the root lattice in the fundamental alcove have no transparent weight but zero.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.CharacterMatrix
import Canon.Other.Proofs.QuantumGroup.ConnectionIndex

/-!
# Root lattice colours at a level prime to the index

Let all symmetrisers of a simple datum be one and let `s` be a root of unity of order `2 ℓ L`,
with `ℓ` prime to the index of the root lattice `Q`.  A multiple `ℓ • t` moves every weight into
`Q`, and its character is a constant on the orbits of the Weyl group and on `Q`.  So a weight of
`Q` in the alcove that pairs with all others of `Q` as zero does would give a column of the
invertible matrix of alternating sums proportional to that of zero.

## Main statements

* `Canon.CartanDatum.IsNormalisedSimple.exists_alternatingCharacter_ne`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] {s : kˣ} {ℓ : ℕ}

/-- A multiple by `ℓ` pairs with a simple root as a trivial weight does. -/
theorem IsFiniteType.monodromyCharacter_smul_root (h : D.IsFiniteType) {i₀ : I}
    (hi₀ : D.d i₀ = 1) (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (t : I → ℤ)
    (j : I) :
    D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd (D.weightLattice.root j)) = 1 := by
  simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    weightExponent_zsmul_left, h.weightExponent_root hi₀, symmetriserGcd_eq_one i₀ hi₀,
    Units.val_eq_one]
  rw [hs.zpow_eq_one_iff_dvd]
  exact ⟨(D.d j : ℤ) * t j, by push_cast; ring⟩

/-- A multiple by `ℓ` pairs trivially with the root lattice. -/
theorem IsFiniteType.monodromyCharacter_smul_of_mem (h : D.IsFiniteType) {i₀ : I}
    (hi₀ : D.d i₀ = 1) (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (t : I → ℤ)
    {q : I → ℤ} (hq : q ∈ LinearMap.range D.weightLattice.rootHom) :
    D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd q) = 1 := by
  obtain ⟨u, rfl⟩ := hq
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, ofAdd_zero, map_one]
  | add a b ha hb => rw [map_add, monodromyCharacter_add, ha, hb, one_mul]
  | single j c =>
    rw [RootDatum.rootHom_single, monodromyCharacter_comm, monodromyCharacter,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, weightExponent_zsmul_left,
      weightExponent_comm]
    have e := h.monodromyCharacter_smul_root hi₀ hs t j
    simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      Units.val_eq_one] at e
    rw [Units.val_eq_one, show 2 * ((D.symmetriserGcd : ℤ) *
      (c * D.weightExponent ((ℓ : ℤ) • t) (D.weightLattice.root j))) =
      (2 * ((D.symmetriserGcd : ℤ) * D.weightExponent ((ℓ : ℤ) • t) (D.weightLattice.root j))) * c
      by ring, zpow_mul, e, one_zpow]

omit [Fintype I] in
/-- The Weyl group moves a weight within its class modulo the root lattice. -/
theorem map_sub_mem_range_rootHom {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (x : I → ℤ) :
    w x - x ∈ LinearMap.range D.weightLattice.rootHom := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    refine ⟨-Finsupp.single j (D.weightLattice.coroot j x), ?_⟩
    rw [map_neg, RootDatum.rootHom_single, RootDatum.reflection_apply]
    abel
  | one => simp
  | mul a b _ _ ha hb =>
    rw [LinearEquiv.mul_apply, show a (b x) - x = (a (b x) - b x) + (b x - x) by abel]
    exact add_mem (ha _) (hb _)
  | inv a _ ha =>
    have := neg_mem (ha (a⁻¹ x))
    rwa [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id, neg_sub] at this

/-- A multiple by `ℓ` scales the alternating sums at `x` by its character at `x`. -/
theorem IsFiniteType.alternatingCharacter_add_smul (h : D.IsFiniteType) {i₀ : I}
    (hi₀ : D.d i₀ = 1) (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)))
    (x y t : I → ℤ) :
    D.alternatingCharacter s (y + (ℓ : ℤ) • t) x =
      D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd x) * D.alternatingCharacter s y x := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [alternatingCharacter, alternatingCharacter, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd (w.1 x)) =
      D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd x) := by
    conv_lhs => rw [← sub_add_cancel (w.1 x) x, monodromyCharacter_add,
      h.monodromyCharacter_smul_of_mem hi₀ hs t (map_sub_mem_range_rootHom w.2 x), one_mul]
  rw [monodromyCharacter_add_left, e]
  ring

variable [CharZero k]

/-- **No weight of the root lattice in the alcove but zero is transparent among them**, when the
level is prime to the index of the root lattice. -/
theorem IsNormalisedSimple.exists_alternatingCharacter_ne (hD : D.IsNormalisedSimple)
    {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ) (hℓ0 : 0 < ℓ)
    (hN : Nat.Coprime ℓ D.connectionIndex)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)))
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) {a : I → ℕ}
    (haA : (fun i => (a i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    (haQ : (fun i => (a i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom) (ha : a ≠ 0) :
    ∃ b : I → ℕ, (fun i => (b i : ℤ)) ∈ D.fundamentalAlcove ℓ ∧
      (fun i => (b i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom ∧
      D.alternatingCharacter s ((fun i => (b i : ℤ)) + D.weylVector)
          ((fun i => (a i : ℤ)) + D.weylVector) *
          D.alternatingCharacter s D.weylVector D.weylVector ≠
        D.alternatingCharacter s ((fun i => (b i : ℤ)) + D.weylVector) D.weylVector *
          D.alternatingCharacter s D.weylVector ((fun i => (a i : ℤ)) + D.weylVector) := by
  classical
  by_contra hcon
  push Not at hcon
  have h : D.IsFiniteType := hD.1.1
  set ρ := D.weylVector
  set μ : I → ℤ := fun i => (a i : ℤ) with hμ
  set Q := LinearMap.range D.weightLattice.rootHom
  set φ := D.alternatingCharacter s
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  have hA : ∀ n, n ∈ A ↔ (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ := fun n => Iff.rfl
  let _ : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  have hM := hD.isUnit_alternatingCharacter_alcove hi₀ hℓ hℓ0 hs hA
  have hρρ : φ ρ ρ ≠ 0 := hD.alternatingCharacter_weylVector_ne_zero hi₀ hℓ hℓ0 hs hA h0
  have key : ∀ c : I → ℕ, φ ((fun i => (c i : ℤ)) + ρ) (μ + ρ) * φ ρ ρ =
      φ ((fun i => (c i : ℤ)) + ρ) ρ * φ ρ (μ + ρ) := by
    intro c
    obtain ⟨u, v, huv⟩ : IsCoprime (ℓ : ℤ) (D.connectionIndex : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hN
    set x : I → ℤ := fun i => (c i : ℤ)
    set t : I → ℤ := -(u • x)
    have hy : x + (ℓ : ℤ) • t ∈ Q := by
      have e : x + (ℓ : ℤ) • t = v • (D.connectionIndex • x) := by
        funext i
        simp only [t, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, zsmul_eq_mul, nsmul_eq_mul,
          smul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_natCast]
        linear_combination (x i) * huv.symm
      rw [e]
      exact Q.smul_mem v (AddSubgroup.nsmul_index_mem Q.toAddSubgroup x)
    set κ := D.monodromyCharacter s ((ℓ : ℤ) • t) (.ofAdd ρ)
    have hκ : κ ≠ 0 := Units.ne_zero _
    have hρ' : φ (x + ρ + (ℓ : ℤ) • t) ρ = κ * φ (x + ρ) ρ :=
      h.alternatingCharacter_add_smul hi₀ hs _ _ _
    have hμ' : φ (x + ρ + (ℓ : ℤ) • t) (μ + ρ) = κ * φ (x + ρ) (μ + ρ) := by
      show D.alternatingCharacter s _ _ = _
      rw [h.alternatingCharacter_add_smul hi₀ hs, monodromyCharacter_add,
        h.monodromyCharacter_smul_of_mem hi₀ hs t haQ, one_mul]
    suffices hY : φ (x + ρ + (ℓ : ℤ) • t) (μ + ρ) * φ ρ ρ =
        φ (x + ρ + (ℓ : ℤ) • t) ρ * φ ρ (μ + ρ) by
      rw [hρ', hμ', mul_assoc, mul_assoc] at hY
      exact mul_left_cancel₀ hκ hY
    set y := x + ρ + (ℓ : ℤ) • t with hydef
    rcases hD.alternatingCharacter_eq_zero_or_exists hi₀ hℓ hℓ0 hs y with hz | ⟨n, hn, w, hw, hwy⟩
    · simp [φ, h.alternatingCharacter_comm y, hz]
    · set z : I → ℤ := (fun i => (n i : ℤ)) + ρ
      have hval : ∀ p, φ y p = ((LinearEquiv.det w : ℤ) : k) * φ z p := fun p => by
        show D.alternatingCharacter s _ _ = _ * D.alternatingCharacter s _ _
        rw [h.alternatingCharacter_comm y, h.alternatingCharacter_comm z,
          ← add_sub_cancel (w z) y, h.alternatingCharacter_add_right p _ hwy,
          h.alternatingCharacter_apply_right p z hw]
      have htriv : y - w z ∈ Q := by
        rw [h.trivialWeights_eq_affineTranslations hi₀
          (fun j => (hD.1.d_dvd_lacingNumber hi₀ j).trans hℓ) hs] at hwy
        refine (AddSubgroup.closure_le (K := Q.toAddSubgroup)).2 ?_ hwy
        rintro _ ⟨j, rfl⟩
        exact Q.smul_mem _ ⟨Finsupp.single j 1, by rw [RootDatum.rootHom_single, one_smul]⟩
      have hnQ : (fun i => (n i : ℤ)) ∈ Q := by
        have e : (fun i => (n i : ℤ)) = (x + (ℓ : ℤ) • t) - (y - w z) - (w z - z) := by
          simp only [hydef, z]
          abel
        rw [e]
        exact sub_mem (sub_mem hy htriv) (map_sub_mem_range_rootHom hw z)
      rw [hval, hval, mul_assoc, mul_assoc]
      exact congrArg _ (hcon n hn hnQ)
  set b₀ : A := ⟨0, by
    show (fun i => ((0 : I → ℕ) i : ℤ)) ∈ D.fundamentalAlcove ℓ
    simpa using! h0⟩
  set bμ : A := ⟨a, haA⟩
  set M : Matrix A A k := Matrix.of fun p q : A =>
    φ ((fun i => (p.1 i : ℤ)) + ρ) ((fun i => (q.1 i : ℤ)) + ρ)
  have h0' : (fun i => ((b₀.1) i : ℤ)) + ρ = ρ := by funext i; simp [b₀]
  have hvec : M.mulVec (Pi.single bμ (φ ρ ρ)) = M.mulVec (Pi.single b₀ (φ ρ (μ + ρ))) := by
    funext p
    simp only [Matrix.mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Matrix.col_apply, M, Matrix.of_apply, h0']
    exact key p.1
  have := congrFun (Matrix.mulVec_injective_of_isUnit hM hvec) bμ
  have hne : bμ ≠ b₀ := fun e => ha (congrArg Subtype.val e)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact hρρ this

end Canon.CartanDatum

end
