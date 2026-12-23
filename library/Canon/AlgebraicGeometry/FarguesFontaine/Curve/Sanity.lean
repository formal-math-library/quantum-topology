import Canon.AlgebraicGeometry.FarguesFontaine.Curve
import Canon.NumberTheory.PAdicHodge.Isocrystal.Slope

universe u

open WittVector TensorProduct
open scoped Isocrystal

noncomputable section

namespace FarguesFontaineCurveSanity

open FarguesFontaine

section PeriodRing

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : (p : R) = 0)

/-- Degenerate: `Σ (-1)^{n+1} (n-1)! y_n = 0` when every `y_n`, `n ≥ 1`, vanishes (`log 1 = 0`). -/
theorem logSeries_eq_zero {S : Type u} [CommRing S] (y : ℕ → S) (hy : ∀ n, y (n + 1) = 0) :
    logSeries p y = 0 := by
  apply AdicCompletion.mk_zero_of
  refine ⟨0, fun n _ => ⟨n, le_rfl, n, le_rfl, ?_⟩⟩
  show (∑ j ∈ Finset.range (p * n), (-1) ^ j * (j.factorial : S) * y (j + 1)) ∈ _
  simp only [hy, mul_zero, Finset.sum_const_zero]
  exact Submodule.zero_mem _

/-- Characterisation: the series is `y₁ - 1! y₂ + 2! y₃ - ⋯`; with `y₁ = y₂ = 1` and every other
`y_n = 0` (in `ℤ`) it is `1 - 1 = 0`. -/
theorem logSeries_one_sub_one :
    logSeries p (S := ℤ) (fun n => if n = 1 ∨ n = 2 then 1 else 0) = 0 := by
  apply AdicCompletion.mk_zero_of
  refine ⟨1, fun n hn => ⟨n, le_rfl, n, le_rfl, ?_⟩⟩
  show (∑ j ∈ Finset.range (p * n),
    (-1) ^ j * (j.factorial : ℤ) * (if j + 1 = 1 ∨ j + 1 = 2 then 1 else 0)) ∈ _
  have h2 : 2 ≤ p * n := by have := (Fact.out : p.Prime).two_le; nlinarith
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr h2) fun j _ hj => by
    rw [Finset.mem_range] at hj; rw [if_neg (by omega), mul_zero]]
  simp only [smul_eq_mul, Ideal.mul_top, Int.reduceNeg, Nat.add_eq_right, Nat.reduceEqDiff, mul_ite,
    mul_one, mul_zero, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_ne_one,
    or_false, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, one_ne_zero, or_true, pow_one,
    Nat.factorial_one, add_neg_cancel, zero_mem]

/-- Characterisation: `t = log [ε]` is invertible in `B_crys` (`B_crys = B_crys⁺[1/t]`). -/
theorem isUnit_algebraMap_logTeichmuller (ε : PreTilt R p)
    (hε : fontaineTheta R p (teichmuller p ε) = 1) :
    IsUnit (algebraMap _ (BCrys p R hp ε hε) (logTeichmuller p R hp ε hε)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := BCrys p R hp ε hε)
    ((p : ACrysCompatible R p hp) * logTeichmuller p R hp ε hε)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

set_option hygiene false in
local notation "𝔇" => CompatibleDividedPowerEnvelope (RingHom.ker (fontaineTheta R p)) p
  (RingHom.mem_ker.mpr ((map_natCast _ p).trans hp))

/-- `γ_n([1] - 1) = γ_n(0) = 0` for `n ≥ 1`. -/
theorem dpow_teichmullerSubOne_one (h1 : fontaineTheta R p (teichmuller p (1 : PreTilt R p)) = 1)
    (n : ℕ) :
    (CompatibleDividedPowerEnvelope.dpow (n + 1) (teichmullerSubOne p R 1 h1) : 𝔇) = 0 := by
  rw [show teichmullerSubOne p R 1 h1 = 0 from
    Subtype.ext (show teichmuller p (1 : PreTilt R p) - 1 = 0 by rw [map_one, sub_self])]
  exact congrArg (Ideal.Quotient.mk _) (DividedPowerAlgebra.dp_null_of_ne_zero n.succ_ne_zero)

/-- Degenerate (decided): `ε = 1` gives `t = log [1] = 0`, as `[1] - 1 = 0` and `γ_n(0) = 0`,
`n ≥ 1`. -/
theorem logTeichmuller_one (h1 : fontaineTheta R p (teichmuller p (1 : PreTilt R p)) = 1) :
    logTeichmuller p R hp 1 h1 = 0 :=
  logSeries_eq_zero p (S := 𝔇)
    (fun n => CompatibleDividedPowerEnvelope.dpow n (teichmullerSubOne p R 1 h1))
    (dpow_teichmullerSubOne_one p R hp h1)

/-- Degenerate (decided): for `ε = 1`, `B_crys = A_crys[1/(pt)]` is the zero ring (`t = 0`), hence
so is `B_e = B_crys^{φ=1}`. -/
theorem bCrys_subsingleton_one (h1 : fontaineTheta R p (teichmuller p (1 : PreTilt R p)) = 1) :
    Subsingleton (BCrys p R hp 1 h1) :=
  IsLocalization.subsingleton
    (M := Submonoid.powers ((p : ACrysCompatible R p hp) * logTeichmuller p R hp 1 h1))
    ⟨1, by simp only [pow_one, logTeichmuller_one p R hp h1, mul_zero]⟩

end PeriodRing

section Bundles

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)
  (hσ : ∀ a, σR (algebraMap K(p, k) R a) = algebraMap K(p, k) R (φ(p, k) a))

variable (p k R) in
/-- The coordinate map `R ⊗_L L → R`, `r ⊗ v ↦ r v`, on `R ⊗ E(L, p^m σ)`. -/
def tensorOneDim (m : ℤ) :
    R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k m →ₗ[K(p, k)] R :=
  TensorProduct.lift (LinearMap.mk₂ K(p, k)
    (fun (r : R) (v : WittVector.StandardOneDimIsocrystal p k m) => r * algebraMap K(p, k) R v)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun r v w => (congrArg (r * ·) (map_add (algebraMap K(p, k) R) v w)).trans (mul_add _ _ _))
    (fun c r v => show r * algebraMap K(p, k) R (c * @id K(p, k) v) =
        c • (r * algebraMap K(p, k) R v) by
      rw [map_mul, Algebra.smul_def]; exact mul_left_comm _ _ _))

/-- `O(n)` for `n ∈ ℤ` is the line bundle `O(n) = lineBundle n`: the coordinate map
`R ⊗ L → R` intertwines the Frobenius of `lineBundle n` with that of `O(n)` (`φ = p^{-n} σ_R`). -/
theorem slopeBundle_intCast_frob (n : ℤ)
    (x : R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-n)) (i : Fin (n : ℚ).den) :
    tensorOneDim p k R (-n) ((lineBundle σR hσ n).frob x) =
      (slopeBundle p k σR n).frob (fun _ => tensorOneDim p k R (-n) x) i := by
  have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp (i.isLt.trans_eq (Rat.den_intCast n))
  show _ = slopeFrobenius p k σR _ _ i
  simp only [slopeFrobenius_apply, hi, ↓reduceIte, Rat.num_intCast]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul r v =>
    show σR r * algebraMap K(p, k) R ((p : K(p, k)) ^ (-n) * φ(p, k) (@id K(p, k) v)) =
      algebraMap K(p, k) R ((p : K(p, k)) ^ (-n)) * σR (r * algebraMap K(p, k) R (@id K(p, k) v))
    simp only [map_mul, hσ]
    ring
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- Characterisation: `O(λ) ≅ E(M_{-λ})` as `φ`-modules, `M_{-λ} = SimpleIsocrystal p k (-λ)`,
through the coordinates `R ⊗ K^h ≃ R^h`, `r ⊗ v ↦ (v_i r)_i`. -/
theorem slopeBundle_iso_ofIsocrystal (s : ℚ) :
    ∃ e : (R ⊗[K(p, k)] SimpleIsocrystal p k (-s)) ≃ₗ[R] (Fin s.den → R),
      ∀ x, e ((ofIsocrystal σR hσ (SimpleIsocrystal p k (-s))).frob x) =
        (slopeBundle p k σR s).frob (e x) := by
  refine ⟨TensorProduct.piScalarRight K(p, k) R R (Fin s.den), fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => erw [AddEquiv.map_zero, LinearEquiv.map_zero, AddEquiv.map_zero]
  | tmul r v =>
    funext i
    erw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, TensorProduct.piScalarRightHom_tmul]
    dsimp only
    rw [Algebra.smul_def]
    show _ = slopeFrobenius p k σR s (fun j => v j • r) i
    rw [slopeFrobenius_apply, Algebra.smul_def, map_mul, hσ, ← mul_assoc, ← map_mul]
    rfl
  | add x y hx hy =>
    erw [AddEquiv.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add, AddEquiv.map_add]
    rfl

omit [PerfectRing k p] in
/-- Characterisation: away from `e_{h-1} ↦ e_0` the Frobenius of `O(λ)` is untwisted,
`φ(x)_i = σ_R(x_{i-1})` for `i ≠ 0`. -/
theorem slopeBundle_frob_of_ne_zero (s : ℚ) (x : Fin s.den → R) (i : Fin s.den)
    (hi : (i : ℕ) ≠ 0) : (slopeBundle p k σR s).frob x i = σR (x ((finRotate _).symm i)) := by
  show slopeFrobenius p k σR s x i = _
  rw [slopeFrobenius_apply, if_neg hi, zpow_zero, map_one, one_mul]

omit [PerfectRing k p] in
/-- Characterisation: `O(λ)` is semistable of slope `λ` (`O(λ) ≅ O(λ)¹`). -/
theorem slopeBundle_isSemistableOfSlope (s : ℚ) :
    (slopeBundle p k σR s).IsSemistableOfSlope p k s :=
  ⟨1, (LinearEquiv.funUnique (Fin 1) R (Fin s.den → R)).symm, fun _ _ => rfl⟩

/-- The zero bundle `0 = R⁰`. -/
def zeroBundle : PhiModule σR (Fin 0 → R) where
  finite := inferInstance
  projective := inferInstance
  frob := AddEquiv.refl _
  frob_smul _ _ := Subsingleton.elim _ _

omit [PerfectRing k p] in
/-- Degenerate: the zero bundle is semistable of every slope (`0 = O(λ)⁰`). -/
theorem zeroBundle_isSemistableOfSlope (s : ℚ) : (zeroBundle σR).IsSemistableOfSlope p k s :=
  ⟨0, LinearEquiv.ofSubsingleton _ _, fun _ i => i.elim0⟩

end Bundles

end FarguesFontaineCurveSanity
