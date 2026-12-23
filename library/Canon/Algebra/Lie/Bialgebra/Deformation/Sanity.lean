import Canon.Algebra.Lie.Bialgebra.Deformation
import Canon.Algebra.Lie.UniversalEnveloping
import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Lemmas.Algebra.Lie.Bialgebra.CanonicalDerivation
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u v

open TensorProduct

namespace LieBialgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The zero cocommutator is a Lie bialgebra structure on every Lie algebra. -/
def zeroBialgebra : LieBialgebra R L where
  cobracket := 0
  cobracket_mem_span _ := Submodule.zero_mem _
  coJacobi := by simp
  cocycle := map_zero _

/-- The canonical form `⟨(x, ξ), (y, η)⟩ = ξ y + η x` on `g ⊕ g*`. -/
def pairing (a b : L × Module.Dual R L) : R := a.2 b.1 + b.2 a.1

/-- `ζ ((η ⊗ id) t) = ⟨η ⊗ ζ, t⟩`. -/
theorem contract_apply (η ζ : Module.Dual R L) (t : L ⊗[R] L) :
    ζ (TensorProduct.lid R L (η.rTensor L t)) = TensorProduct.dualDistrib R L L (η ⊗ₜ ζ) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The cocommutator takes values in skew tensors, so `⟨ξ ⊗ η, δ z⟩ = -⟨η ⊗ ξ, δ z⟩`. -/
theorem dualDistrib_cobracket_swap (B : LieBialgebra R L) (ξ η : Module.Dual R L) (z : L) :
    TensorProduct.dualDistrib R L L (ξ ⊗ₜ η) (B.cobracket z) =
      -TensorProduct.dualDistrib R L L (η ⊗ₜ ξ) (B.cobracket z) := by
  suffices ∀ t ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
      TensorProduct.dualDistrib R L L (ξ ⊗ₜ η) t = -TensorProduct.dualDistrib R L L (η ⊗ₜ ξ) t from
    this _ (B.cobracket_mem_span z)
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, b, rfl⟩ := ht
    simp only [map_sub, TensorProduct.dualDistrib_apply]
    ring
  | zero => simp
  | add s t _ _ hs ht => simp only [map_add, hs, ht]; ring
  | smul c t _ ht => simp only [map_smul, ht, smul_neg]

/-- If `δ x = a ∧ b = a ⊗ b - b ⊗ a` then `D x = 2 [a, b]`.
Catalogue: qt-con-the-canonical-bialgebra-derivation-d-of-a-lie-bialgebra. -/
theorem derivation_of_cobracket_eq_wedge (B : LieBialgebra R L) (x a b : L)
    (h : B.cobracket x = a ⊗ₜ b - b ⊗ₜ a) : B.derivation x = (2 : R) • ⁅a, b⁆ := by
  simp only [derivation, LinearMap.comp_apply, h, map_sub, LieModuleHom.coe_toLinearMap,
    LieModule.toModuleHom_apply]
  rw [← lie_skew a b, two_smul]
  abel

/-- On an abelian Lie algebra `D = 0` for every Lie bialgebra structure.
Catalogue: qt-con-the-canonical-bialgebra-derivation-d-of-a-lie-bialgebra. -/
theorem derivation_eq_zero_of_isLieAbelian [IsLieAbelian L] (B : LieBialgebra R L) :
    B.derivation = 0 := by
  ext x
  simp only [derivation, LinearMap.comp_apply, LinearMap.zero_apply]
  induction B.cobracket x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using LieModule.IsTrivial.trivial a b
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]

variable (R L) in
/-- The degenerate case `δ = 0` of the double: the transposed bracket on `g*` vanishes.
Catalogue: qt-def-drinfeld-double-of-a-lie-bialgebra. -/
theorem dualBracket_zeroBialgebra : (zeroBialgebra R L).dualBracket = 0 := by
  ext ξ η x
  simp only [dualBracket, zeroBialgebra, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, LinearMap.lcomp_apply, LinearMap.zero_apply, map_zero]

/-- A 1-cochain of the double that does not vanish on `g*` is not in the kernel complex.
Catalogue: qt-def-der-i-g-the-bialgebra-deformation-cohomology-of-a-lie-bialge. -/
theorem not_mem_deformationCochains_of_dual (x : L) (ξ : Module.Dual R L) (h : ξ x ≠ 0) :
    (fun v : Fin 1 → L × Module.Dual R L => (v 0).2 x) ∉ deformationCochains R L 1 := by
  intro hm
  have hd := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hm).2
  exact h (by simpa [LinearMap.funLeft_apply] using congrFun hd fun _ => ξ)

/-- A 1-cochain of the double that does not vanish on `g` is not in the kernel complex.
Catalogue: qt-def-der-i-g-the-bialgebra-deformation-cohomology-of-a-lie-bialge. -/
theorem not_mem_deformationCochains_of_lie (x : L) (ξ : Module.Dual R L) (h : ξ x ≠ 0) :
    (fun v : Fin 1 → L × Module.Dual R L => ξ (v 0).1) ∉ deformationCochains R L 1 := by
  intro hm
  have hg := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 hm).1).2
  exact h (by simpa [LinearMap.funLeft_apply] using congrFun hg fun _ => x)

variable (R L) in
/-- The 2-cochain `((x, ξ), (y, η)) ↦ ξ y - η x` of the double `g ⊕ g*`. -/
def skewPairing : (L × Module.Dual R L) [⋀^Fin 2]→ₗ[R] R where
  toFun v := (v 0).2 (v 1).1 - (v 1).2 (v 0).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j h hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- The distinct elements of `Fin 3` (for `Function.update` in `cartanForm`). -/
theorem fin3_ne : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1 ∧
    (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

variable (R L) in
/-- The 3-form `ξ [y, z] - η [x, z] + ζ [x, y]` of `g ⊕ g*`, which is `⟨[a, b], c⟩` for
`δ = 0`. -/
def cartanForm : (L × Module.Dual R L) [⋀^Fin 3]→ₗ[R] R where
  toFun v := (v 0).2 ⁅(v 1).1, (v 2).1⁆ - (v 1).2 ⁅(v 0).1, (v 2).1⁆ + (v 2).2 ⁅(v 0).1, (v 1).1⁆
  map_update_add' v i x y := by
    obtain ⟨h10, h20, h21, h01, h02, h12⟩ := fin3_ne
    fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne h10, Function.update_of_ne h20, Function.update_of_ne h21,
      Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h12,
      Prod.fst_add, Prod.snd_add, add_lie, lie_add, map_add, LinearMap.add_apply] <;> ring
  map_update_smul' v i c x := by
    obtain ⟨h10, h20, h21, h01, h02, h12⟩ := fin3_ne
    fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne h10, Function.update_of_ne h20, Function.update_of_ne h21,
      Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h12,
      Prod.smul_fst, Prod.smul_snd, smul_lie, lie_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals rw [← lie_skew _ (v 1).1, map_neg, add_neg_cancel]

/-- The value of `skewPairing`. -/
theorem skewPairing_apply (v : Fin 2 → L × Module.Dual R L) :
    skewPairing R L v = (v 0).2 (v 1).1 - (v 1).2 (v 0).1 := rfl

/-- The value of `cartanForm`. -/
theorem cartanForm_apply (v : Fin 3 → L × Module.Dual R L) :
    cartanForm R L v =
      (v 0).2 ⁅(v 1).1, (v 2).1⁆ - (v 1).2 ⁅(v 0).1, (v 2).1⁆ + (v 2).2 ⁅(v 0).1, (v 1).1⁆ := rfl

/-- `ξ y - η x` is a 2-cochain of the kernel complex. -/
theorem skewPairing_mem_deformationCochains : ⇑(skewPairing R L) ∈ deformationCochains R L 2 := by
  refine ⟨⟨⟨skewPairing R L, rfl⟩, ?_⟩, ?_⟩ <;>
    exact LinearMap.mem_ker.2 (funext fun v => by
      simp [skewPairing_apply, LinearMap.funLeft_apply])

end LieBialgebra

namespace LieAlgebra

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- In degree one, `(dω)(x₀, x₁) = -ω([x₀, x₁])` (Mathlib's `d₁₂` with trivial coefficients).
Catalogue: qt-def-der-i-g-the-bialgebra-deformation-cohomology-of-a-lie-bialge. -/
theorem ceDifferential_one_apply (β : V →ₗ[R] V →ₗ[R] V) (ω : (Fin 1 → V) → R)
    (x : Fin 2 → V) : ceDifferential β 1 ω x = -ω (fun _ => β (x 0) (x 1)) := by
  have h : ∀ f : Fin 0 → V, (Fin.cons (β (x 0) (x 1)) f : Fin 1 → V) = fun _ => β (x 0) (x 1) :=
    fun f => funext fun k => by fin_cases k; rfl
  simp [ceDifferential, h]

end LieAlgebra

section Sanity

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The 2-cochain `((x, ξ), (y, η)) ↦ ξ y - η x` on the double of `ℚ`. -/
def sanityForm : (ℚ × Module.Dual ℚ ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ where
  toFun v := (v 0).2 (v 1).1 - (v 1).2 (v 0).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by
    have hl : ∀ (f : Module.Dual ℚ ℚ) (a b : ℚ), f (a * b) = a * f b := fun f a b => f.map_smul a b
    fin_cases i <;> simp [hl] <;> ring
  map_eq_zero_of_eq' v i j h hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- The symmetric form `⟨(x, ξ), (y, η)⟩ = ξ y + η x` on the double of `ℚ` is bilinear and
vanishes on `g²` and `(g*)²`, but is not alternating, so it is not a kernel 2-cochain.
Catalogue: qt-def-der-i-g-the-bialgebra-deformation-cohomology-of-a-lie-bialge. -/
theorem not_mem_deformationCochains_pairing :
    (fun v : Fin 2 → ℚ × Module.Dual ℚ ℚ => LieBialgebra.pairing (v 0) (v 1)) ∉
      LieBialgebra.deformationCochains ℚ ℚ 2 := by
  rintro ⟨⟨⟨f, hf⟩, -⟩, -⟩
  have h := congrFun hf ![(1, LinearMap.id), (1, LinearMap.id)]
  rw [f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)] at h
  norm_num [LieBialgebra.pairing] at h

/-- In `gl₂(ℚ)`, the `(0, 0)` entry of `[E₀₁, E₁₀]` is `1`. -/
theorem entry_lie_single_single :
    Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)
      ⁅Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ), Matrix.single 1 0 1⁆ ≠ 0 := by
  simp [Ring.lie_def]

end Sanity

namespace LieAlgebra

variable {R : Type u} (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `T_λ (u ⊗ x) = (u + λ) ⊗ x`: the shift moves the spectral parameter by `+λ`.
Catalogue: qt-def-shift-automorphism-t-of-the-loop-bialgebra-a-u. -/
theorem loopShift_X_tmul (c : R) (x : L) :
    loopShift R L c (Polynomial.X ⊗ₜ x) = (Polynomial.X + Polynomial.C c) ⊗ₜ x := by
  simp [loopShift, Polynomial.taylor_X]

/-- `T_0 = id`.
Catalogue: qt-def-shift-automorphism-t-of-the-loop-bialgebra-a-u. -/
theorem loopShift_zero : loopShift R L 0 = LinearMap.id := by
  rw [loopShift, Polynomial.taylor_zero', LinearMap.rTensor_id]

/-- `T_λ ∘ T_μ = T_{λ + μ}`.
Catalogue: qt-def-shift-automorphism-t-of-the-loop-bialgebra-a-u. -/
theorem loopShift_comp (c d : R) :
    loopShift R L c ∘ₗ loopShift R L d = loopShift R L (c + d) := by
  rw [loopShift, loopShift, loopShift, ← LinearMap.rTensor_comp]
  congr 1
  exact LinearMap.ext fun f => Polynomial.taylor_taylor f c d

end LieAlgebra

namespace LieAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

open ExteriorAlgebra

/-- For an abelian Lie algebra the zero bracket is a Schouten bracket.
Catalogue: qt-def-schouten-bracket. -/
theorem isSchoutenBracket_zero [IsLieAbelian L] : IsSchoutenBracket R (0 :
    ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L) :=
  ⟨fun x y => by simp [LieModule.IsTrivial.trivial x y], fun _ _ _ _ _ _ => by simp,
    fun _ _ _ _ _ _ _ => by simp⟩

/-- If `[x, y] ≠ 0` the zero bracket is not a Schouten bracket.
Catalogue: qt-def-schouten-bracket. -/
theorem not_isSchoutenBracket_zero (x y : L) (h : ⁅x, y⁆ ≠ 0) : ¬ IsSchoutenBracket R (0 :
    ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L) := fun hb => by
  have := hb.1 x y
  simp only [LinearMap.zero_apply] at this
  exact h ((ι_eq_zero_iff _).1 this.symm)

/-- `ι x ∈ ∧¹g`. -/
theorem ι_mem_exteriorPower_one' (x : L) : ι R x ∈ ⋀[R]^1 L := by
  rw [exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ x

/-- A Schouten bracket acts on `∧²g` through `g` as an even derivation:
`{x, y ∧ z} = [x, y] ∧ z + y ∧ [x, z]`.
Catalogue: qt-def-schouten-bracket. -/
theorem IsSchoutenBracket.ι_ι_mul {b : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R]
    ExteriorAlgebra R L} (hb : IsSchoutenBracket R b) (x y z : L) :
    b (ι R x) (ι R y * ι R z) = ι R ⁅x, y⁆ * ι R z + ι R y * ι R ⁅x, z⁆ := by
  rw [hb.2.2 1 1 _ (ι_mem_exteriorPower_one' x) _ (ι_mem_exteriorPower_one' y), hb.1, hb.1]
  norm_num

/-- A Schouten bracket is symmetric on `∧²g`: `{a, c} = {c, a}` for `a, c ∈ ∧²g`.
Catalogue: qt-def-schouten-bracket. -/
theorem IsSchoutenBracket.symm_two {b : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R]
    ExteriorAlgebra R L} (hb : IsSchoutenBracket R b) (a c : ExteriorAlgebra R L)
    (ha : a ∈ ⋀[R]^2 L) (hc : c ∈ ⋀[R]^2 L) : b a c = b c a := by
  rw [hb.2.1 2 2 a ha c hc]
  norm_num

/-- `θ_x` kills scalars. -/
theorem exteriorAd_algebraMap (x : L) (r : R) :
    exteriorAd R L x (algebraMap R (ExteriorAlgebra R L) r) = 0 := by
  simp only [exteriorAd, LinearMap.flip_apply]
  erw [CliffordAlgebra.foldr'_algebraMap]
  simp

/-- `θ_x 1 = 0`. -/
theorem exteriorAd_one (x : L) : exteriorAd R L x 1 = 0 := by
  simpa using exteriorAd_algebraMap (R := R) x 1

/-- `θ_x (m ∧ a) = [x, m] ∧ a + m ∧ θ_x a`. -/
theorem exteriorAd_ι_mul (x m : L) (a : ExteriorAlgebra R L) :
    exteriorAd R L x (ι R m * a) = ι R ⁅x, m⁆ * a + ι R m * exteriorAd R L x a := by
  simp only [exteriorAd, LinearMap.flip_apply]
  erw [CliffordAlgebra.foldr'_ι_mul]
  simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LieModule.toEnd_apply_apply]
  rw [← lie_skew, map_neg, neg_mul, neg_neg]

/-- `θ_x m = [x, m]`. -/
theorem exteriorAd_ι (x m : L) : exteriorAd R L x (ι R m) = ι R ⁅x, m⁆ := by
  simpa [exteriorAd_one] using exteriorAd_ι_mul (R := R) x m 1

/-- `θ_x` is an even derivation of `∧•g`. -/
theorem exteriorAd_mul (x : L) (c e : ExteriorAlgebra R L) :
    exteriorAd R L x (c * e) = exteriorAd R L x c * e + c * exteriorAd R L x e := by
  induction c using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, exteriorAd_algebraMap, zero_mul, zero_add,
      ← Algebra.smul_def]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | ι_mul a m ha =>
    erw [mul_assoc, exteriorAd_ι_mul, exteriorAd_ι_mul, ha]
    simp only [mul_add, add_mul, mul_assoc]
    abel

theorem involute_mul_ι (c : ExteriorAlgebra R L) (z : L) :
    CliffordAlgebra.involute c * ι R z = ι R z * c := by
  induction c using CliffordAlgebra.left_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | ι_mul a m ha =>
    erw [map_mul, CliffordAlgebra.involute_ι, mul_assoc, ha, ← mul_assoc, ← mul_assoc]
    have h := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) z m)
    erw [h]
    simp only [neg_mul]

/-- `{r, c} = 0` for a scalar `r`. -/
theorem schoutenBracket_algebraMap (r : R) :
    schoutenBracket R L (algebraMap R (ExteriorAlgebra R L) r) = 0 := by
  erw [schoutenBracket, CliffordAlgebra.foldr'_algebraMap, smul_zero]

/-- The defining recursion `{m ∧ b, c} = m ∧ {b, c} + b̂ ∧ θ_m c`. -/
theorem schoutenBracket_ι_mul (m : L) (b c : ExteriorAlgebra R L) :
    schoutenBracket R L (ι R m * b) c =
      ι R m * schoutenBracket R L b c + CliffordAlgebra.involute b * exteriorAd R L m c := by
  erw [schoutenBracket, CliffordAlgebra.foldr'_ι_mul]
  rfl

/-- `{m, c} = θ_m c`. -/
theorem schoutenBracket_ι (m : L) (c : ExteriorAlgebra R L) :
    schoutenBracket R L (ι R m) c = exteriorAd R L m c := by
  have := schoutenBracket_ι_mul (R := R) m 1 c
  rw [mul_one] at this
  rw [this]
  have h1 := schoutenBracket_algebraMap (R := R) (L := L) 1
  rw [map_one] at h1
  simp [h1]

/-- `{a, 1} = 0`. -/
theorem schoutenBracket_apply_one (a : ExteriorAlgebra R L) : schoutenBracket R L a 1 = 0 := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => rw [schoutenBracket_algebraMap, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | ι_mul a m ha => erw [schoutenBracket_ι_mul, ha, exteriorAd_one]; simp

/-- `{a, m} = -θ_m a`. -/
theorem schoutenBracket_apply_ι (a : ExteriorAlgebra R L) (m : L) :
    schoutenBracket R L a (ι R m) = -exteriorAd R L m a := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [schoutenBracket_algebraMap, exteriorAd_algebraMap, LinearMap.zero_apply, neg_zero]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, neg_add]
  | ι_mul a n ha =>
    rw [schoutenBracket_ι_mul, ha, exteriorAd_ι, involute_mul_ι, exteriorAd_ι_mul]
    rw [← lie_skew n m, map_neg, neg_mul, mul_neg]
    abel

/-- `θ_x` preserves `∧^l g`. -/
theorem exteriorAd_mem (x : L) {l : ℕ} {c : ExteriorAlgebra R L} (hc : c ∈ ⋀[R]^l L) :
    exteriorAd R L x c ∈ ⋀[R]^l L := by
  induction hc using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [exteriorAd_algebraMap]; exact zero_mem _
  | add a b i _ _ iha ihb => rw [map_add]; exact add_mem iha ihb
  | mem_mul m hm i a ha iha =>
    obtain ⟨y, rfl⟩ := hm
    rw [exteriorAd_ι_mul, exteriorPower, pow_succ']
    exact add_mem (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ha)
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) iha)

theorem involute_of_mem_exteriorPower {l : ℕ} {c : ExteriorAlgebra R L} (hc : c ∈ ⋀[R]^l L) :
    CliffordAlgebra.involute c = (-1 : ℤ) ^ l • c := by
  induction hc using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, pow_zero, one_smul]
  | add a b i _ _ iha ihb => rw [map_add, iha, ihb, smul_add]
  | mem_mul m hm i a ha iha =>
    obtain ⟨y, rfl⟩ := hm
    rw [map_mul, iha]
    erw [CliffordAlgebra.involute_ι]
    rw [pow_succ', neg_one_mul, neg_smul, neg_mul, mul_smul_comm, ← smul_neg]

/-- `z ∧ c = (-1)^l c ∧ z` for `c ∈ ∧^l g`. -/
theorem ι_mul_of_mem_exteriorPower (z : L) {l : ℕ} {c : ExteriorAlgebra R L} (hc : c ∈ ⋀[R]^l L) :
    ι R z * c = (-1 : ℤ) ^ l • (c * ι R z) := by
  rw [← involute_mul_ι, involute_of_mem_exteriorPower hc, smul_mul_assoc]

/-- Graded commutativity `a ∧ c = (-1)^{pq} c ∧ a` on `∧^p g × ∧^q g`. -/
theorem mul_comm_of_mem_exteriorPower {p q : ℕ} {a c : ExteriorAlgebra R L} (ha : a ∈ ⋀[R]^p L)
    (hc : c ∈ ⋀[R]^q L) : a * c = (-1 : ℤ) ^ (p * q) • (c * a) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Algebra.commutes, zero_mul, pow_zero, one_smul]
  | add a b i _ _ iha ihb => rw [add_mul, mul_add, iha, ihb, smul_add]
  | mem_mul m hm i a ha iha =>
    obtain ⟨y, rfl⟩ := hm
    rw [mul_assoc, iha, mul_smul_comm, ← mul_assoc, ι_mul_of_mem_exteriorPower y hc, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_add, Nat.succ_mul, add_comm (i * q)]

/-- `(-1)^(n + 2k) = (-1)^n`. -/
theorem neg_one_pow_add_two_mul (n k : ℕ) : (-1 : ℤ) ^ (n + 2 * k) = (-1) ^ n := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The graded Leibniz rule of `schoutenBracket` in the second argument. -/
theorem schoutenBracket_mul_right {k l : ℕ} {a c : ExteriorAlgebra R L} (ha : a ∈ ⋀[R]^k L)
    (hc : c ∈ ⋀[R]^l L) (e : ExteriorAlgebra R L) :
    schoutenBracket R L a (c * e) =
      schoutenBracket R L a c * e + (-1 : ℤ) ^ ((k + 1) * l) • (c * schoutenBracket R L a e) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp only [schoutenBracket_algebraMap, LinearMap.zero_apply, zero_mul,
      mul_zero, smul_zero, add_zero]
  | add a b i _ _ iha ihb =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, smul_add, iha, ihb]
    abel
  | mem_mul m hm i x hx ihx =>
    obtain ⟨y, rfl⟩ := hm
    rw [schoutenBracket_ι_mul, schoutenBracket_ι_mul, schoutenBracket_ι_mul, ihx,
      exteriorAd_mul, involute_of_mem_exteriorPower hx]
    have h1 : ι R y * (c * schoutenBracket R L x e) =
        (-1 : ℤ) ^ l • (c * (ι R y * schoutenBracket R L x e)) := by
      rw [← mul_assoc, ι_mul_of_mem_exteriorPower y hc, smul_mul_assoc, mul_assoc]
    have h2 : x * (c * exteriorAd R L y e) =
        (-1 : ℤ) ^ (i * l) • (c * (x * exteriorAd R L y e)) := by
      rw [← mul_assoc, mul_comm_of_mem_exteriorPower hx hc, smul_mul_assoc, mul_assoc]
    rw [show (i + 1) * l = i * l + l by ring, pow_add,
      show (i.succ + 1) * l = i * l + 2 * l by rw [Nat.succ_eq_add_one]; ring,
      neg_one_pow_add_two_mul]
    have hρ : (-1 : ℤ) ^ l * (-1) ^ l = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc, h1, h2,
      smul_smul, hρ, mul_one]
    rw [mul_comm ((-1 : ℤ) ^ i)]
    abel

/-- The graded symmetry of `schoutenBracket`. -/
theorem schoutenBracket_symm {k l : ℕ} {a c : ExteriorAlgebra R L} (ha : a ∈ ⋀[R]^k L)
    (hc : c ∈ ⋀[R]^l L) :
    schoutenBracket R L a c = -((-1 : ℤ) ^ ((k + 1) * (l + 1)) • schoutenBracket R L c a) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [schoutenBracket_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul,
      schoutenBracket_apply_one, LinearMap.zero_apply, smul_zero, smul_zero, neg_zero]
  | add a b i _ _ iha ihb =>
    rw [map_add, LinearMap.add_apply, iha, ihb, map_add, smul_add, neg_add]
  | mem_mul m hm i x hx ihx =>
    obtain ⟨y, rfl⟩ := hm
    rw [schoutenBracket_ι_mul, ihx, involute_of_mem_exteriorPower hx,
      schoutenBracket_mul_right hc (ι_mem_exteriorPower_one' y) x, schoutenBracket_apply_ι,
      smul_mul_assoc, mul_comm_of_mem_exteriorPower hx (exteriorAd_mem y hc)]
    rw [show (i + 1) * (l + 1) = i * l + i + l + 1 by ring,
      show (i.succ + 1) * (l + 1) = (i * l + i) + 2 * (l + 1) by rw [Nat.succ_eq_add_one]; ring,
      neg_one_pow_add_two_mul, mul_one]
    simp only [pow_add, pow_one, mul_neg, neg_mul, mul_smul_comm]
    module

/-- The constructed bracket is a Schouten bracket, for every Lie algebra over every commutative ring
(in particular for non-abelian `g`, where the zero map is not one).
Catalogue: qt-def-schouten-bracket. -/
theorem isSchoutenBracket_schoutenBracket : IsSchoutenBracket R (schoutenBracket R L) :=
  ⟨fun x y => by rw [schoutenBracket_ι, exteriorAd_ι],
    fun _ _ _ ha _ hc => schoutenBracket_symm ha hc,
    fun _ _ _ ha _ hc e => schoutenBracket_mul_right ha hc e⟩

end LieAlgebra

section RungOneAgreement

attribute [local instance 100] LieRing.ofAssociativeRing

open PowerSeries

namespace LieBialgebra

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Agreement of the Hopf algebra `U g` of `Canon.RingTheory.HopfAlgebra.Drinfeld.Basic` with
Drinfeld §1: `Δ` is the algebra map determined by `Δ x = x ⊗ 1 + 1 ⊗ x` on `g` (through
`primitiveLieHom`), `ε x = 0`, the antipode of the `HopfAlgebra` instance is `antipode` with
`S x = -x`, and `U g` is cocommutative.
Catalogue: qt-con-hopf-algebra-structure-on-the-universal-enveloping-algebra. -/
theorem uea_hopfAlgebra_agreement (x : L) :
    UniversalEnvelopingAlgebra.primitiveLieHom R L x =
        UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x ∧
      UniversalEnvelopingAlgebra.comulAlgHom R L (UniversalEnvelopingAlgebra.ι R x) =
        UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x ∧
      Coalgebra.comul (R := R) (UniversalEnvelopingAlgebra.ι R x) =
        UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x ∧
      Coalgebra.counit (R := R) (UniversalEnvelopingAlgebra.ι R x) = 0 ∧
      (HopfAlgebra.antipode R : UniversalEnvelopingAlgebra R L →ₗ[R] _) =
        UniversalEnvelopingAlgebra.antipode R L ∧
      HopfAlgebra.antipode R (UniversalEnvelopingAlgebra.ι R x) =
        -UniversalEnvelopingAlgebra.ι R x ∧
      Coalgebra.IsCocomm R (UniversalEnvelopingAlgebra R L) := by
  refine ⟨rfl, UniversalEnvelopingAlgebra.lift_ι_apply R _ x,
    UniversalEnvelopingAlgebra.lift_ι_apply R _ x,
    UniversalEnvelopingAlgebra.lift_ι_apply R (0 : L →ₗ⁅R⁆ R) x, rfl, ?_, inferInstance⟩
  change (MulOpposite.opLinearEquiv R).symm (UniversalEnvelopingAlgebra.lift R
    (UniversalEnvelopingAlgebra.antipodeLieHom R L) (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Agreement of `LieHom.IsUniversalEnveloping` with the construction of the sources: the quotient
`U L` of the tensor algebra `T L` (the quotient map is surjective) by the relations
`x ⊗ y - y ⊗ x - [x, y]` has the universal property through `ι`.
Catalogue: qt-con-universal-enveloping-algebra-2. -/
theorem uea_isUniversalEnveloping_agreement :
    LieHom.IsUniversalEnveloping
        (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) ∧
      Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) ∧
      ∀ x y : L, UniversalEnvelopingAlgebra.mkAlgHom R L
        (TensorAlgebra.ι R x * TensorAlgebra.ι R y - TensorAlgebra.ι R y * TensorAlgebra.ι R x -
          TensorAlgebra.ι R ⁅x, y⁆) = 0 := by
  refine ⟨fun B _ _ φ => ⟨UniversalEnvelopingAlgebra.lift R φ,
      (UniversalEnvelopingAlgebra.lift R).symm_apply_apply φ,
      fun ψ hψ => (UniversalEnvelopingAlgebra.lift R).symm_apply_eq.mp hψ⟩,
    RingCon.mkₐ_surjective _, fun x y => ?_⟩
  rw [map_sub, map_sub, map_mul, map_mul]
  change UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
    UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x -
      UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ = 0
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_self]

/-- Agreement of `DeformationQuantization` with the example of Drinfeld §2: `A₀[[h]]` with its
unchanged commutative multiplication is a quantization of `A₀`, the reduction `A → A / hA ≅ A₀`
being the constant coefficient, and the Poisson bracket it induces (`InducesBracket`) is zero.
Catalogue: qt-def-quantization-deformation-quantization. -/
theorem trivial_deformationQuantization_agreement (k : Type u) (A₀ : Type v) [CommRing k]
    [CommRing A₀] [Algebra k A₀] :
    ∃ Q : DeformationQuantization k A₀ A₀⟦X⟧,
      (∀ a : A₀⟦X⟧, Q.reduction a = constantCoeff a) ∧
      Q.InducesBracket
        { bracket := 0
          bracket_self := fun _ => rfl
          jacobi := fun _ _ _ => by simp
          leibniz := fun _ _ _ => by simp } := by
  have hX (c : A₀⟦X⟧) : (X : k⟦X⟧) • c = X * c := by
    rw [Algebra.smul_def, algebraMap_apply'', map_X]
  refine ⟨{ reduction := constantCoeff
            reduction_algebraMap := fun f => by
              rw [algebraMap_apply'', ← coeff_zero_eq_constantCoeff_apply, coeff_map,
                coeff_zero_eq_constantCoeff_apply]
            reduction_surjective := fun a => ⟨C a, constantCoeff_C a⟩
            reduction_eq_zero_iff := fun a => by
              simp only [hX, ← X_dvd_iff, Dvd.dvd]
            topologicallyFree := ⟨LinearEquiv.refl _ _⟩ }, fun _ => rfl, ?_⟩
  intro a b c h
  rw [mul_comm, sub_self, hX, eq_comm, ← mul_zero X] at h
  have hc : c = 0 := X_mul_cancel h
  simp [hc]

end LieBialgebra

end RungOneAgreement

namespace LieBialgebra

section CanonicalDerivation

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Property. `D` is a derivation of the Lie bracket, `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`, for every
Lie bialgebra over a commutative ring: the cocycle condition of `δ` and the Jacobi identity. -/
theorem derivation_lie (B : LieBialgebra R L) (x y : L) :
    B.derivation ⁅x, y⁆ = ⁅B.derivation x, y⁆ + ⁅x, B.derivation y⁆ :=
  toModuleHom_cobracket_lie B x y

/-- Property. `D` is a coderivation of the cobracket, `δ (D x) = (D ⊗ 1 + 1 ⊗ D) (δ x)`, for
every Lie bialgebra over a commutative ring: the cocycle condition, skew-symmetry and co-Jacobi. -/
theorem cobracket_derivation (B : LieBialgebra R L) (x : L) :
    B.cobracket (B.derivation x) =
      B.derivation.rTensor L (B.cobracket x) + B.derivation.lTensor L (B.cobracket x) :=
  cobracket_toModuleHom_cobracket B x

end CanonicalDerivation

section AffineExample

open AffineDerivationExample AffineDerivationExample.AffineLie

/-- For the standard structure `D a = 2 a₂ y`, with `a₂` the coordinate of `a` along
`y`. -/
theorem derivation_standard_apply (a : AffineLie) :
    standard.derivation a = (2 * a.snd) • y := by
  rw [derivation, LinearMap.comp_apply, standard_cobracket_apply, map_smul, toModuleHom_wedge,
    smul_smul, mul_comm]

/-- For the coboundary structure `D a = 2 a₁ y`, with `a₁` the coordinate of `a` along
`x`. -/
theorem derivation_jordanian_apply (a : AffineLie) :
    jordanian.derivation a = (2 * a.fst) • y := by
  rw [derivation, LinearMap.comp_apply, jordanian_cobracket_apply, map_smul, toModuleHom_wedge,
    smul_smul, mul_comm]

/-- Example. On the two-dimensional Lie algebra with basis `x`, `y` and `⁅x, y⁆ = y`, the
cobracket `δ x = 0`, `δ y = x ⊗ y - y ⊗ x` is a Lie bialgebra structure with `D x = 0` and
`D y = 2 y`: here `D = 2 ad x` is not zero. -/
theorem derivation_standard_affine :
    ⁅x, y⁆ = y ∧ standard.cobracket x = 0 ∧ standard.cobracket y = x ⊗ₜ y - y ⊗ₜ x ∧
      standard.derivation x = 0 ∧ standard.derivation y = (2 : ℚ) • y ∧
      standard.derivation = (2 : ℚ) • LieModule.toEnd ℚ AffineLie AffineLie x ∧
      standard.derivation ≠ 0 := by
  have hy : standard.derivation y = (2 : ℚ) • y := by
    rw [derivation_standard_apply, snd_y, mul_one]
  refine ⟨lie_x_y, by rw [standard_cobracket_apply, snd_x, zero_smul],
    by rw [standard_cobracket_apply, snd_y, one_smul, wedge],
    by rw [derivation_standard_apply, snd_x, mul_zero, zero_smul], hy,
    LinearMap.ext fun a => ?_, fun h => ?_⟩
  · rw [derivation_standard_apply]
    exact ext (by simp) (by simp)
  · rw [h, LinearMap.zero_apply] at hy
    exact smul_ne_zero two_ne_zero y_ne_zero hy.symm

/-- Example. On the same Lie algebra the coboundary cobracket `δ x = x ⊗ y - y ⊗ x`, `δ y = 0`
has `D x = 2 y` and `D y = 0`: here `D = -2 ad y`, another nonzero derivation. -/
theorem derivation_jordanian_affine :
    jordanian.cobracket x = x ⊗ₜ y - y ⊗ₜ x ∧ jordanian.cobracket y = 0 ∧
      jordanian.derivation x = (2 : ℚ) • y ∧ jordanian.derivation y = 0 ∧
      jordanian.derivation = (-2 : ℚ) • LieModule.toEnd ℚ AffineLie AffineLie y ∧
      jordanian.derivation ≠ standard.derivation := by
  have hx : jordanian.derivation x = (2 : ℚ) • y := by
    rw [derivation_jordanian_apply, fst_x, mul_one]
  refine ⟨by rw [jordanian_cobracket_apply, fst_x, one_smul, wedge],
    by rw [jordanian_cobracket_apply, fst_y, zero_smul], hx,
    by rw [derivation_jordanian_apply, fst_y, mul_zero, zero_smul],
    LinearMap.ext fun a => ?_, fun h => ?_⟩
  · rw [derivation_jordanian_apply]
    exact ext (by simp) (by simp)
  · rw [h, derivation_standard_apply, snd_x, mul_zero, zero_smul] at hx
    exact smul_ne_zero two_ne_zero y_ne_zero hx.symm

end AffineExample

end LieBialgebra
