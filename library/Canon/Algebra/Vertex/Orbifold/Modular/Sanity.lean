import Canon.Algebra.Vertex.Orbifold.Modular
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

open Complex Orbifold
open scoped Real UpperHalfPlane

noncomputable section

/-- Test blocks `B_{g,h}(τ) = 3^h (τ + τ⁻¹)`; `τ + τ⁻¹` is odd under `τ ↦ -1/τ`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
def sBlocks (_g h : Multiplicative ℤ) (τ : ℍ) : ℂ :=
  (3 : ℂ) ^ Multiplicative.toAdd h * ((τ : ℂ) + (τ : ℂ)⁻¹)

/-- Test blocks `B_{g,h}(τ) = 3^h e^{πiτ}`; `e^{πiτ}` changes sign under `τ ↦ τ + 1`.
Catalogue: qt-def-modular-t-transformation-phase-g-of-a-twisted-sector. -/
def tBlocks (_g h : Multiplicative ℤ) (τ : ℍ) : ℂ :=
  (3 : ℂ) ^ Multiplicative.toAdd h * cexp (π * I * τ)

/-- `3^n ≠ 0` in `ℂ`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
lemma three_zpow_ne_zero (n : ℤ) : (3 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ three_ne_zero

/-- The unit `-3^n`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
def negThreePow (n : ℤ) : ℂˣ := Units.mk0 (-(3 : ℂ) ^ n) (neg_ne_zero.2 (three_zpow_ne_zero n))

/-- The character `h ↦ 9^h` of `N_g ⊆ Multiplicative ℤ`.
Catalogue: qt-def-charge-conjugation-action-on-twisted-chiral-blocks. -/
def nineChar (g : Multiplicative ℤ) : Subgroup.centralizer ({g} : Set (Multiplicative ℤ)) →* ℂˣ :=
  (zpowersHom ℂˣ (Units.mk0 9 (by norm_num))).comp (Subgroup.centralizer _).subtype

/-- `S τ = -1/τ`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]

/-- `T τ = τ + 1`.
Catalogue: qt-def-modular-t-transformation-phase-g-of-a-twisted-sector. -/
lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = 1 + τ := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]

/-- Under `T = !![1, 1; 0, 1]` the pair `(g, h)` goes to `(g, gh)`.
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
theorem modularRelabel_T {G : Type*} [Group G] (g h : G) :
    modularRelabel ModularGroup.T (g, h) = (g, g * h) := by
  simp [modularRelabel, ModularGroup.coe_T]

/-- Under `-1` (charge conjugation) the pair `(g, h)` goes to `(g⁻¹, h⁻¹)`.
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
theorem modularRelabel_neg_one {G : Type*} [Group G] (g h : G) :
    modularRelabel (-1) (g, h) = (g⁻¹, h⁻¹) := by
  simp [modularRelabel]

/-- Under Mathlib's `S = !![0, -1; 1, 0]` the pair `(g, h)` goes to `(h, g⁻¹)`: the relabelling of
the printed (5.52), `S : {}_h□_g → σ(g|h) {}_{g⁻¹}□_h` (Dijkgraaf's thesis, p. 73), in the
module's order `B g h = {}_h□_g`.
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
theorem modularRelabel_S {G : Type*} [Group G] (g h : G) :
    modularRelabel ModularGroup.S (g, h) = (h, g⁻¹) := by
  simp [modularRelabel, ModularGroup.coe_S]

/-- The blocks `3^h e^{πiτ}` transform under `T` with the factor `-3^{-g}`.
Catalogue: qt-con-modular-transformation-of-the-twisted-blocks-z-g-h. -/
theorem transformsUnder_T_tBlocks :
    TransformsUnder tBlocks ModularGroup.T fun g _ => -(3 : ℂ) ^ (-Multiplicative.toAdd g) := by
  intro g h _ τ
  rw [modularRelabel_T]
  simp only [tBlocks, coe_T_smul, toAdd_mul, mul_add, Complex.exp_add, mul_one,
    Complex.exp_pi_mul_I, zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0), zpow_neg]
  field_simp [three_zpow_ne_zero]

/-- The blocks `3^h (τ + τ⁻¹)` have `S`-phase `σ(g|h) = -3^{g+h}`: the right-hand block of the
printed law (5.52) is `B_{h,g⁻¹} = 3^{-g} (τ + τ⁻¹)`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
theorem isSPhase_sBlocks :
    IsSPhase sBlocks fun g h => negThreePow (Multiplicative.toAdd g + Multiplicative.toAdd h) := by
  intro g h _ τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  simp only [sBlocks, coe_S_smul, negThreePow, Units.val_mk0, inv_neg, inv_inv, toAdd_inv,
    zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0), zpow_neg]
  field_simp [three_zpow_ne_zero]
  ring

/-- The `S`-phase is the factor of transformation under Mathlib's `ModularGroup.S` itself: the
printed law (5.52) relabels `(g, h)` to `(h, g⁻¹) = modularRelabel ModularGroup.S (g, h)`.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
theorem isSPhase_iff_transformsUnder_S {G : Type*} [Group G] (B : G → G → ℍ → ℂ)
    (σ : G → G → ℂˣ) :
    IsSPhase B σ ↔ TransformsUnder B ModularGroup.S fun g h => (σ g h : ℂ) := by
  simp only [IsSPhase, TransformsUnder, modularRelabel_S]

/-- Applying the `S`-law twice (`S² = C` fixes `τ`) gives the charge-conjugation law with
`c_g(h) = σ(g|h) σ(h|g⁻¹)`, the phase of (5.59) in Dijkgraaf's thesis, p. 74.
Catalogue: qt-def-modular-s-transformation-phase-g-h-of-a-twisted-chiral-block. -/
theorem IsSPhase.apply_eq {G : Type*} [Group G] {B : G → G → ℍ → ℂ} {σ : G → G → ℂˣ}
    (hB : IsSPhase B σ) (g h : G) (hgh : Commute g h) (τ : ℍ) :
    B g h τ = σ g h * σ h g⁻¹ * B g⁻¹ h⁻¹ τ := by
  have hSS : ModularGroup.S • ModularGroup.S • τ = τ :=
    UpperHalfPlane.ext (by rw [coe_S_smul, coe_S_smul, inv_neg, neg_neg, inv_inv])
  conv_lhs => rw [← hSS]
  rw [hB g h hgh, hB h g⁻¹ hgh.symm.inv_right, mul_assoc]

/-- The blocks `3^h e^{πiτ}` at `c = 0` have `T`-phase `τ(g|h) = -3^{-g}`.
Catalogue: qt-def-modular-t-transformation-phase-g-of-a-twisted-sector. -/
theorem isTPhase_tBlocks : IsTPhase tBlocks 0 fun g _ => negThreePow (-Multiplicative.toAdd g) := by
  intro g h _ τ
  simp only [tBlocks, coe_T_smul, negThreePow, Units.val_mk0, toAdd_mul, mul_add, Complex.exp_add,
    mul_one, Complex.exp_pi_mul_I, zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0), zpow_neg, mul_zero,
    zero_div, Complex.exp_zero, one_mul]
  field_simp [three_zpow_ne_zero]

/-- At `c = 12` the prefactor `e^{-2πic/24} = -1` absorbs the sign: `τ(g|h) = 3^{-g}`.
Catalogue: qt-def-modular-t-transformation-phase-g-of-a-twisted-sector. -/
theorem isTPhase_tBlocks_twelve :
    IsTPhase tBlocks 12 fun g _ => Units.mk0 _ (three_zpow_ne_zero (-Multiplicative.toAdd g)) := by
  intro g h _ τ
  have e : cexp (-2 * π * I * 12 / 24) = -1 := by
    rw [show -2 * π * I * 12 / 24 = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [e]
  simp only [tBlocks, coe_T_smul, Units.val_mk0, toAdd_mul, mul_add, Complex.exp_add,
    mul_one, Complex.exp_pi_mul_I, zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0), zpow_neg]
  field_simp [three_zpow_ne_zero]

/-- The blocks `3^h (τ + τ⁻¹)` have charge-conjugation phase `c_g(h) = 9^h`.
Catalogue: qt-def-charge-conjugation-action-on-twisted-chiral-blocks. -/
theorem isChargeConjugationPhase_sBlocks : IsChargeConjugationPhase sBlocks nineChar := by
  intro g h τ
  simp only [sBlocks, nineChar, MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply,
    Subgroup.coe_subtype, Units.val_zpow_eq_zpow_val, Units.val_mk0, toAdd_inv, zpow_neg]
  rw [show (9 : ℂ) = 3 * 3 by norm_num, mul_zpow]
  field_simp [three_zpow_ne_zero]

/-- The charge-conjugation law forces `c_g(h) = 9^h` for these blocks: `c ≡ 1` is not one.
Catalogue: qt-def-charge-conjugation-action-on-twisted-chiral-blocks. -/
theorem not_isChargeConjugationPhase_sBlocks_one :
    ¬ IsChargeConjugationPhase sBlocks fun _ => 1 := by
  intro hC
  have := hC 1 ⟨Multiplicative.ofAdd 1, Subgroup.mem_centralizer_singleton_iff.2 (by simp)⟩
    ⟨2 * I, by simp⟩
  simp only [sBlocks, MonoidHom.one_apply, Units.val_one, one_mul, toAdd_inv, toAdd_ofAdd,
    zpow_one, zpow_neg] at this
  have h2 : (2 * I : ℂ) + (2 * I)⁻¹ ≠ 0 := by
    rw [mul_inv, Complex.inv_I, show (2 : ℂ) * I + 2⁻¹ * -I = (3 / 2) * I by ring]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have := mul_right_cancel₀ h2 this
  norm_num at this

/-- The gauge-fixed `ℤ_N` phase satisfies the cocycle condition `δ₁δ₂σ = 1` (5.54).
Catalogue: qt-def-coboundary-operators-1-2-on-and-the-cocycle-condition-1-2-1. -/
theorem isModularCocycle_cyclicCocycle (N : ℕ) [NeZero N] (k : ℤ) :
    IsModularCocycle (cyclicCocycle N k) := by
  intro h₁ h₂ g₁ g₂ _ _ _ _
  have key : ∀ a b : Multiplicative (ZMod N),
      ((Multiplicative.toAdd (a * b)).val : ℂ) = (Multiplicative.toAdd a).val +
        (Multiplicative.toAdd b).val -
        N * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / N : ℕ) := by
    intro a b
    have := Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) N
    rw [toAdd_mul, ZMod.val_add, eq_sub_iff_add_eq]
    exact_mod_cast this
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  apply Units.ext
  simp only [coboundary₁, coboundary₂, cyclicCocycle, Units.val_div_eq_div_val, Units.val_mul,
    Units.val_mk0, Units.val_one, Nat.cast_mul, key, ← Complex.exp_add, ← Complex.exp_sub]
  rw [Complex.exp_eq_one_iff]
  refine ⟨k * (((Multiplicative.toAdd h₁).val + (Multiplicative.toAdd h₂).val) / N : ℕ) *
    (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) / N : ℕ), ?_⟩
  field_simp
  simp only [Int.cast_mul, Int.cast_natCast]
  ring

/-- `σ(a|b) = 2^{a²b²}` on `Multiplicative ℤ` fails the cocycle condition: `δ₁δ₂σ(1,1|1,1) = 16`.
Catalogue: qt-def-coboundary-operators-1-2-on-and-the-cocycle-condition-1-2-1. -/
theorem not_isModularCocycle_sq :
    ¬ IsModularCocycle fun a b : Multiplicative ℤ =>
      (Units.mk0 (2 : ℚ) two_ne_zero) ^
        (Multiplicative.toAdd a ^ 2 * Multiplicative.toAdd b ^ 2) := by
  intro h
  have := congrArg Units.val (h (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (Commute.all _ _)
    (Commute.all _ _) (Commute.all _ _) (Commute.all _ _))
  simp only [coboundary₁, coboundary₂, Units.val_div_eq_div_val, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one, toAdd_mul, toAdd_ofAdd] at this
  norm_num at this

/-- The sign representation-free test: `G = ℤ/2`, trivial labels, `σ(g|h) = -1` exactly at
`g = h = ` the generator; then `S_{[g],[g]} = σ(g|g)/|G| = -1/2`.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
def signPhase (g h : Multiplicative (ZMod 2)) : ℚˣ :=
  if Multiplicative.toAdd g = 1 ∧ Multiplicative.toAdd h = 1 then -1 else 1

/-- For the trivial group the orbifold `S`-matrix is `1`.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
theorem orbifoldSMatrix_unit (A : ConjClasses Unit) :
    orbifoldSMatrix (fun _ _ => 1) A A (fun _ => Representation.trivial ℚ _ ℚ)
      (fun _ => Representation.trivial ℚ _ ℚ) = 1 := by
  have hA : ConjClasses.mk () = A := by
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective A
    rfl
  simp [orbifoldSMatrix, hA, Representation.character, Commute.refl]

/-- For `G = ℤ/2` with trivial labels and `signPhase`, `S_{[g],[g]} = -1/2` at the generator.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
theorem orbifoldSMatrix_signPhase :
    orbifoldSMatrix signPhase (ConjClasses.mk (.ofAdd 1)) (ConjClasses.mk (.ofAdd 1))
      (fun _ => Representation.trivial ℚ _ ℚ) (fun _ => Representation.trivial ℚ _ ℚ) = -1 / 2 := by
  have hmk : ∀ x : Multiplicative (ZMod 2), ConjClasses.mk x = ConjClasses.mk (.ofAdd 1) ↔
      x = .ofAdd 1 := fun x => by rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  unfold orbifoldSMatrix
  rw [Fintype.sum_eq_single (.ofAdd 1), Fintype.sum_eq_single (.ofAdd 1),
    dif_pos ⟨rfl, rfl, Commute.refl _⟩]
  · norm_num [Representation.character, signPhase]
  all_goals intro x hx
  all_goals first
    | exact Finset.sum_eq_zero fun y _ => dif_neg fun hc => hx ((hmk x).1 hc.1)
    | exact dif_neg fun hc => hx ((hmk x).1 hc.2.1)

/-- A phase on `ℤ/3` that tells `h` from `h⁻¹`: `σ(g|h) = 2` exactly at `h = ` the generator.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
def thirdPhase (_g h : Multiplicative (ZMod 3)) : ℚˣ :=
  if Multiplicative.toAdd h = 1 then Units.mk0 2 two_ne_zero else 1

/-- For `G = ℤ/3` with trivial labels and `thirdPhase`, `S_{[g],[g]} = σ(g|g)/|G| = 2/3` at the
generator `g`: the phase is taken at `(g, h)`, as (5.62) prints it; taken at `(g, h⁻¹)` the entry
would be `1/3`.
Catalogue: qt-con-modular-s-matrix-of-the-orbifold-model-in-the-one-loop-chara. -/
theorem orbifoldSMatrix_thirdPhase :
    orbifoldSMatrix thirdPhase (ConjClasses.mk (.ofAdd 1)) (ConjClasses.mk (.ofAdd 1))
      (fun _ => Representation.trivial ℚ _ ℚ) (fun _ => Representation.trivial ℚ _ ℚ) = 2 / 3 := by
  have hmk : ∀ x : Multiplicative (ZMod 3), ConjClasses.mk x = ConjClasses.mk (.ofAdd 1) ↔
      x = .ofAdd 1 := fun x => by rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  unfold orbifoldSMatrix
  rw [Fintype.sum_eq_single (.ofAdd 1), Fintype.sum_eq_single (.ofAdd 1),
    dif_pos ⟨rfl, rfl, Commute.refl _⟩]
  · norm_num [Representation.character, thirdPhase]
  all_goals intro x hx
  all_goals first
    | exact Finset.sum_eq_zero fun y _ => dif_neg fun hc => hx ((hmk x).1 hc.1)
    | exact dif_neg fun hc => hx ((hmk x).1 hc.2.1)

/-- `R'_g = σ(g|·)⁻¹ R_g` is projective with 2-cocycle `(δ₂σ)(g|h₁, h₂)⁻¹` (5.80)-(5.81).
Catalogue: qt-con-redefinition-of-the-stabilizer-representation-to-trivialize. -/
theorem redefinedRep_mul {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (σ : G → G → kˣ) (g : G) (ρ : Representation k (Subgroup.centralizer ({g} : Set G)) V)
    (h₁ h₂ : Subgroup.centralizer ({g} : Set G)) :
    redefinedRep σ g ρ h₁ * redefinedRep σ g ρ h₂ =
      (((coboundary₂ σ g ((h₁ : G), (h₂ : G)))⁻¹ : kˣ) : k) • redefinedRep σ g ρ (h₁ * h₂) := by
  simp only [redefinedRep, smul_mul_smul_comm, ← map_mul, smul_smul]
  congr 1
  simp only [coboundary₂, Subgroup.coe_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val,
    Units.val_mul]
  field_simp

/-- With `σ ≡ 1` the redefinition is the identity: `R' = R`.
Catalogue: qt-con-redefinition-of-the-stabilizer-representation-to-trivialize. -/
theorem redefinedRep_one {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] (g : G)
    (ρ : Representation k (Subgroup.centralizer ({g} : Set G)) V) (h) :
    redefinedRep (fun _ _ => 1) g ρ h = ρ h := by
  simp [redefinedRep]

namespace ComplementaryLemmas.TwistFields

variable {G k A : Type*} [Group G] [Field k] [Ring A] [Algebra k A] (T : NonlocalTwistFields k G A)

/-- `G` acts on the chiral algebra by true symmetries: untwisted operators have no phase.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_one (h₁ h₂ : G) : T.phase 1 h₁ h₂ = 1 := by
  have h := T.act_act 1 h₁ h₂ 1 T.one_mem
  simp only [map_one] at h
  have h0 : (1 : A) ≠ 0 := fun h0 => T.φ_ne_zero 1 (by rw [← mul_one (T.φ 1), h0, mul_zero])
  have h' : ((T.phase 1 h₁ h₂ : k) - 1) • (1 : A) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right h0))

/-- The phases are forced by the action: if every `h` acts trivially, then `c_g(h₁, h₂) = 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_eq_one (hT : ∀ h, T.act h = AlgHom.id k A) (g h₁ h₂ : G) : T.phase g h₁ h₂ = 1 := by
  have h := T.act_act g h₁ h₂ _ (T.φ_mem g)
  simp only [hT, AlgHom.id_apply] at h
  have h' : ((T.phase g h₁ h₂ : k) - 1) • T.φ g = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (T.φ_ne_zero g)))

/-- The trivial group has no twist: every model over it satisfies the chiral-triple requirement.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem isChiralTriple_of_subsingleton [Subsingleton G] : T.IsChiralTriple := by
  intro _ _ h₁ h₂ _ _ _ _
  rw [Subsingleton.elim h₁ 1, Subsingleton.elim h₂ 1, mul_one, T.act_one, AlgHom.id_apply]

/-- No element of `G` destroys an operator: it acts by an injective map.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem act_injective (h : G) : Function.Injective (T.act h) := by
  classical
  have hI : DirectSum.IsInternal T.sector :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨T.iSupIndep_sector, T.iSup_sector⟩
  have key : ((T.act h⁻¹).toLinearMap ∘ₗ (T.act h).toLinearMap) ∘ₗ
      DirectSum.coeLinearMap T.sector = DirectSum.coeLinearMap T.sector ∘ₗ
        DirectSum.lmap fun g => (T.phase g h⁻¹ h : k) • LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun g => LinearMap.ext fun x => ?_
    simpa [T.act_one] using T.act_act g h⁻¹ h x x.2
  have hinj : Function.Injective (DirectSum.coeLinearMap T.sector ∘ₗ DirectSum.lmap fun g =>
      (T.phase g h⁻¹ h : k) • (LinearMap.id : T.sector g →ₗ[k] T.sector g)) :=
    hI.injective.comp ((DirectSum.lmap_injective _).2 fun g =>
      smul_right_injective _ (T.phase g h⁻¹ h).ne_zero)
  rw [← key] at hinj
  exact Function.Injective.of_comp (Function.Injective.of_comp_right
    (f := T.act h⁻¹ ∘ T.act h) (g := DirectSum.coeLinearMap T.sector) hinj hI.surjective)

/-- `h · A_g = A_{hgh⁻¹}` for the `g`-twisted operators `A_g`, as for the twisted sectors of states.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem map_act_sector (g h : G) :
    (T.sector g).map (T.act h).toLinearMap = T.sector (h * g * h⁻¹) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => T.act_mem g h x hx) fun x hx => ?_
  have h1 : T.act h⁻¹ x ∈ T.sector g := by
    simpa [mul_assoc] using T.act_mem (h * g * h⁻¹) h⁻¹ x hx
  refine ⟨((T.phase (h * g * h⁻¹) h h⁻¹)⁻¹ : kˣ) • T.act h⁻¹ x, Submodule.smul_mem _ _ h1, ?_⟩
  rw [AlgHom.toLinearMap_apply, Units.smul_def, map_smul, T.act_act _ h h⁻¹ x hx, mul_inv_cancel,
    T.act_one, AlgHom.id_apply, smul_smul, Units.inv_mul, one_smul]

/-- Every element of `G` acts by an automorphism of the operator algebra.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem act_bijective (h : G) : Function.Bijective (T.act h) := by
  refine ⟨act_injective T h, (LinearMap.range_eq_top (f := (T.act h).toLinearMap)).1 ?_⟩
  refine eq_top_iff.2 (T.iSup_sector.symm.trans_le (iSup_le fun g => ?_))
  have h1 := map_act_sector T (h⁻¹ * g * h) h
  rw [show h * (h⁻¹ * g * h) * h⁻¹ = g by group] at h1
  exact h1 ▸ LinearMap.map_le_range

/-- The phases obey the cocycle law that the associativity of `G` asks of a projective action.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_cocycle (g h₁ h₂ h₃ : G) :
    T.phase (h₃ * g * h₃⁻¹) h₁ h₂ * T.phase g (h₁ * h₂) h₃ =
      T.phase g h₁ (h₂ * h₃) * T.phase g h₂ h₃ := by
  have h1 := T.act_act _ h₁ h₂ _ (T.act_mem g h₃ _ (T.φ_mem g))
  rw [T.act_act g h₂ h₃ _ (T.φ_mem g), T.act_act g (h₁ * h₂) h₃ _ (T.φ_mem g), map_smul,
    T.act_act g h₁ _ _ (T.φ_mem g), smul_smul, smul_smul, mul_assoc h₁, eq_comm, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero, map_eq_zero_iff _ (act_injective T _)] at h1
  refine Units.ext ((sub_eq_zero.1 (h1.resolve_right (T.φ_ne_zero g))).trans ?_)
  rw [Units.val_mul, mul_comm]

/-- If the products `φ_{g₁} φ_{g₂} φ_{(g₁g₂)⁻¹}` lie in the chiral algebra, then the common
centralizer of `g₁`, `g₂` acts on them without a phase, as the source concludes.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem isChiralTriple_of_mem
    (hT : ∀ g₁ g₂, T.φ g₁ * T.φ g₂ * T.φ (g₁ * g₂)⁻¹ ∈ T.sector 1) : T.IsChiralTriple :=
  fun g₁ g₂ h₁ h₂ _ _ _ _ => by
    rw [T.act_act 1 h₁ h₂ _ (hT g₁ g₂), phase_one, Units.val_one, one_smul]

/-- The law (5.82) of the phases, from the requirement on the products of twist fields.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_mul_phase_mul_phase (hT : T.IsChiralTriple) {g₁ g₂ h₁ h₂ : G} (h₁₁ : Commute g₁ h₁)
    (h₁₂ : Commute g₁ h₂) (h₂₁ : Commute g₂ h₁) (h₂₂ : Commute g₂ h₂)
    (hφ : T.φ g₁ * T.φ g₂ * T.φ (g₁ * g₂)⁻¹ ≠ 0) :
    T.phase g₁ h₁ h₂ * T.phase g₂ h₁ h₂ * T.phase (g₁ * g₂)⁻¹ h₁ h₂ = 1 := by
  have h := hT g₁ g₂ h₁ h₂ h₁₁ h₁₂ h₂₁ h₂₂
  simp only [map_mul, T.act_act _ h₁ h₂ _ (T.φ_mem _), smul_mul_smul_comm] at h
  rw [← map_mul, ← map_mul, ← sub_eq_zero] at h
  nth_rw 2 [← one_smul k (T.act _ _)] at h
  rw [← sub_smul, smul_eq_zero, map_eq_zero_iff _ (act_injective T _)] at h
  exact Units.ext (sub_eq_zero.1 (h.resolve_right hφ))

/-- Twist fields `φ_g = v g` that form a basis of the operator algebra, with the multiples of
`φ_1 = 1` as chiral algebra and `h · φ_g = u(g, h) φ_{hgh⁻¹}`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def ofBasis (v : Module.Basis G k A) (hv : v 1 = 1) (act : G → A →ₐ[k] A) (u : G → G → kˣ)
    (hact : ∀ g h, act h (v g) = (u g h : k) • v (h * g * h⁻¹)) (hone : act 1 = AlgHom.id k A) :
    NonlocalTwistFields k G A where
  sector g := k ∙ v g
  iSupIndep_sector := v.linearIndependent.iSupIndep_span_singleton
  iSup_sector := by rw [← Submodule.span_range_eq_iSup, v.span_eq]
  one_mem := hv ▸ Submodule.mem_span_singleton_self _
  mul_mem g x hx y hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hv, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    exact ⟨Submodule.smul_mem _ _ hy, Submodule.smul_mem _ _ hy⟩
  φ := v
  φ_mem g := Submodule.mem_span_singleton_self _
  φ_ne_zero := v.ne_zero
  act := act
  act_mem g h x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hact]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  phase g h₁ h₂ := u g h₂ * u (h₂ * g * h₂⁻¹) h₁ / u g (h₁ * h₂)
  act_act g h₁ h₂ x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp only [map_smul, hact, smul_smul, mul_inv_rev, mul_assoc, Units.val_div_eq_div_val,
      Units.val_mul]
    congr 1
    field_simp
  act_one := hone

/-- The twist fields `φ_g = g` in the group algebra: `h` acts by conjugation, without phases.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def groupAlgebra (k G : Type*) [Field k] [Group G] :
    NonlocalTwistFields k G (MonoidAlgebra k G) :=
  ofBasis (MonoidAlgebra.basis G k) (by simp [MonoidAlgebra.one_def])
    (fun h => (MonoidAlgebra.domCongr k k (MulAut.conj h)).toAlgHom) (fun _ _ => 1)
    (fun g h => by simp) (AlgHom.ext fun x => by
      ext a
      simp [show (MulEquiv.symm (1 : MulAut G)) a = a from rfl])

/-- The products of twist fields in the group algebra lie in the chiral algebra.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem groupAlgebra_isChiralTriple : (groupAlgebra k G).IsChiralTriple :=
  isChiralTriple_of_mem _ fun g₁ g₂ => by
    have h : (groupAlgebra k G).φ g₁ * (groupAlgebra k G).φ g₂ * (groupAlgebra k G).φ (g₁ * g₂)⁻¹ =
        1 := by simp [groupAlgebra, ofBasis, MonoidAlgebra.one_def]
    exact h ▸ (groupAlgebra k G).one_mem

/-- The powers `1`, `X`, `X²` of the function `X` on three points with the values `0`, `1`, `-1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def threePowers (g : Multiplicative (ZMod 3)) : Fin 3 → ℚ := ![0, 1, -1] ^ (g.toAdd.val)

/-- The sum over the group of order three.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma sum_three (f : Multiplicative (ZMod 3) → ℚ) :
    ∑ g, f g = f (.ofAdd 0) + f (.ofAdd 1) + f (.ofAdd 2) :=
  Fin.sum_univ_three fun i : Fin 3 => f (.ofAdd (i : ZMod 3))

/-- The three powers are linearly independent.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma linearIndependent_threePowers : LinearIndependent ℚ threePowers := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (i : Fin 3) := congrFun hc i
  simp only [Finset.sum_apply, sum_three, Pi.smul_apply, threePowers, Pi.pow_apply, Pi.zero_apply,
    smul_eq_mul, toAdd_ofAdd] at h
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [v0, v1, v2] at h0 h1 h2
  intro i
  have : i = .ofAdd 0 ∨ i = .ofAdd 1 ∨ i = .ofAdd 2 := by revert i; decide
  rcases this with rfl | rfl | rfl
  · simpa using h0
  · linarith
  · linarith

/-- `X ↦ -X`, the exchange of the last two of the three points.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def flip : (Fin 3 → ℚ) →ₐ[ℚ] (Fin 3 → ℚ) :=
  AlgHom.pi fun i => Pi.evalAlgHom ℚ _ (Equiv.swap 1 2 i)

/-- `X ↦ -X` multiplies the powers `1`, `X`, `X²` by `1`, `-1`, `1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma flip_threePowers (g : Multiplicative (ZMod 3)) :
    flip (threePowers g) = (-1 : ℚ) ^ g.toAdd.val • threePowers g := by
  have h : flip ![0, 1, -1] = (-1 : ℚ) • ![0, 1, -1] := by
    ext i
    fin_cases i <;> simp [flip, Equiv.swap_apply_def]
  rw [threePowers, map_pow, h, smul_pow]

/-- Twist fields `1`, `X`, `X²` for the group of order three, on which the generator acts by
`X ↦ -X` and the other elements trivially.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def signModel : NonlocalTwistFields ℚ (Multiplicative (ZMod 3)) (Fin 3 → ℚ) :=
  ofBasis (basisOfLinearIndependentOfCardEqFinrank linearIndependent_threePowers (by simp))
    (by simp [threePowers]) (fun h => if h = .ofAdd 1 then flip else AlgHom.id ℚ _)
    (fun g h => if h = .ofAdd 1 then (-1) ^ g.toAdd.val else 1)
    (fun g h => by
      simp only [coe_basisOfLinearIndependentOfCardEqFinrank, mul_inv_cancel_comm]
      split_ifs
      · simp [flip_threePowers]
      · simp)
    (by rw [if_neg (by decide)])

/-- The chiral-triple requirement is not automatic: in `signModel` the product of the twist fields
`X`, `X`, `X` of the generator changes sign under the generator followed by its inverse.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem not_signModel_isChiralTriple : ¬ signModel.IsChiralTriple := by
  intro h
  have h1 := congrFun (h (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 2) (.all _ _) (.all _ _)
    (.all _ _) (.all _ _)) 1
  have h2 : signModel.act (.ofAdd 1) = flip := by simp [signModel, ofBasis]
  have h3 : signModel.act (.ofAdd 2) = AlgHom.id ℚ _ := by
    simp [signModel, ofBasis, show (2 : ZMod 3) ≠ 1 by decide]
  have h4 : signModel.φ (.ofAdd 1) = ![0, 1, -1] := by
    simp [signModel, ofBasis, threePowers, show (1 : ZMod 3).val = 1 from rfl]
  rw [show (.ofAdd 1 * .ofAdd 2 : Multiplicative (ZMod 3)) = 1 from rfl, signModel.act_one,
    show ((.ofAdd 1 * .ofAdd 1 : Multiplicative (ZMod 3))⁻¹) = .ofAdd 1 from rfl, h2, h3, h4] at h1
  have h5 : (![0, 1, -1] : Fin 3 → ℚ) 2 = -1 := rfl
  norm_num [flip, h5] at h1

end ComplementaryLemmas.TwistFields

section TrivialTorsion

/-- The trivial discrete torsion `t ≡ 1`.
Catalogue: qt-con-permutation-of-one-loop-characters-induced-by-discrete-torsi. -/
def trivialTorsion (G k : Type*) [Group G] [Field k] : DiscreteTorsion G k where
  t _ _ := 1
  exists_isMulCocycle₂ := ⟨1, fun _ _ _ => rfl, fun _ _ _ => (div_self' 1).symm⟩
  eq_one _ _ _ := rfl

end TrivialTorsion

/-- Trivial discrete torsion permutes nothing: `Π R = R`.
Catalogue: qt-con-permutation-of-one-loop-characters-induced-by-discrete-torsi. -/
theorem permLabel_trivialTorsion {G k R : Type*} [Group G] [Field k] [AddCommGroup R] [Module k R]
    (g : G) (ρ : Representation k (Subgroup.centralizer ({g} : Set G)) R) :
    (trivialTorsion G k).permLabel g ρ = ρ := by
  ext h x
  simp [DiscreteTorsion.permLabel, Representation.twistByChar, DiscreteTorsion.toChar,
    trivialTorsion]

/-- `Π` multiplies the character of the label by `ε(g, h)`: `χ_{Π R}(h) = ε(g, h) χ_R(h)`.
Catalogue: qt-con-permutation-of-one-loop-characters-induced-by-discrete-torsi. -/
theorem character_permLabel {G k R : Type*} [Group G] [Field k] [AddCommGroup R] [Module k R]
    (ε : DiscreteTorsion G k) (g : G) (ρ : Representation k (Subgroup.centralizer ({g} : Set G)) R)
    (h : Subgroup.centralizer ({g} : Set G)) :
    (ε.permLabel g ρ).character h = ε.t g h * ρ.character h := by
  change LinearMap.trace k R (((ε.toChar g h : kˣ) : k) • ρ h) = _
  rw [map_smul, smul_eq_mul]
  rfl

/-- For `N = 1` the gauge-fixed phase is trivial.
Catalogue: qt-con-gauge-fixed-form-of-the-cocycle-for-a-cyclic-orbifold-group. -/
theorem cyclicCocycle_one (k : ℤ) (a b : Multiplicative (ZMod 1)) : cyclicCocycle 1 k a b = 1 := by
  have hv : ∀ x : ZMod 1, x.val = 0 := fun x => by rw [Subsingleton.elim x 0, ZMod.val_zero]
  apply Units.ext
  simp [cyclicCocycle, hv]

/-- For `N = 2`, `k = 1`: `δ₁σ(1, 1|1) = e^{πi} = -1`, so `σ(·|1)` is not a character; the
source's phase is not a bicharacter (only `δ₁δ₂σ = 1` holds).
Catalogue: qt-con-gauge-fixed-form-of-the-cocycle-for-a-cyclic-orbifold-group. -/
theorem coboundary₁_cyclicCocycle_ne_one :
    coboundary₁ (cyclicCocycle 2 1) (.ofAdd 1, .ofAdd 1) (.ofAdd 1) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  simp only [coboundary₁, cyclicCocycle, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0,
    Units.val_one, toAdd_ofAdd, toAdd_mul] at h'
  rw [show ((1 : ZMod 2) + 1).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
    ← Complex.exp_add, ← Complex.exp_sub] at h'
  have key : cexp (π * I) = 1 := by
    convert h' using 2
    push_cast
    ring
  rw [Complex.exp_pi_mul_I] at key
  norm_num at key

section Shift
variable {d : ℕ} (Λ : EvenSelfDualLattice d)

/-- Vectors of an even self-dual lattice pair integrally.
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
lemma inner_int_of_mem {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Λ.carrier)
    (hq : q ∈ Λ.carrier) : ∃ n : ℤ, inner ℝ p q = n := by
  rw [← Λ.selfDual] at hp
  obtain ⟨n, hn⟩ := Submodule.mem_one.1 ((LinearMap.BilinForm.mem_dualSubmodule _).1 hp q hq)
  exact ⟨n, by simpa using hn.symm.trans (eq_intCast (algebraMap ℤ ℝ) n)⟩

/-- `β ∈ Λ` acts trivially on every twisted sector, so the action factors through `Λ'/Λ` and is
linear in the chosen representatives (5.101).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
theorem shiftAction_of_mem (α k : EuclideanSpace ℝ (Fin d)) (hk : k ∈ Λ.carrier) :
    Λ.shiftAction α k = 1 := by
  refine Finsupp.lhom_ext fun x v => ?_
  obtain ⟨n, hn⟩ := inner_int_of_mem Λ x.2 hk
  simp only [EvenSelfDualLattice.shiftAction, Finsupp.lsum_single, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Module.End.one_apply, hn]
  rw [show 2 * π * I * ((n : ℝ) : ℂ) = n * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_smul]

/-- The action is a true (non-projective) representation of the representatives:
`R_α(β + γ) = R_α(β) R_α(γ)`.
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
theorem shiftAction_add (α β γ : EuclideanSpace ℝ (Fin d)) :
    Λ.shiftAction α (β + γ) = Λ.shiftAction α β * Λ.shiftAction α γ := by
  refine Finsupp.lhom_ext fun x v => ?_
  simp only [EvenSelfDualLattice.shiftAction, Module.End.mul_apply, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, map_smul, smul_smul, inner_add_right]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The block depends on `β` only modulo `Λ` (5.101).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
theorem shiftBlock_add_right (α β k : EuclideanSpace ℝ (Fin d)) (hk : k ∈ Λ.carrier) (τ : ℍ) :
    Λ.shiftBlock α (β + k) τ = Λ.shiftBlock α β τ := by
  unfold EvenSelfDualLattice.shiftBlock
  congr 1
  refine tsum_congr fun p => ?_
  obtain ⟨n, hn⟩ := inner_int_of_mem Λ p.2 hk
  rw [inner_add_right, hn, show ∀ (a : ℂ) (b : ℝ), 2 * π * I * (a + ((b + (n : ℝ) : ℝ) : ℂ)) =
    2 * π * I * (a + b) + n * (2 * π * I) from fun a b => by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting `α` by `k ∈ Λ` multiplies the block by `e^{-2πi k·β}` (5.102).
Catalogue: qt-def-twisted-hilbert-space-and-chiral-blocks-d-of-the-shift-orbif. -/
theorem shiftBlock_add_left (α β k : EuclideanSpace ℝ (Fin d)) (hk : k ∈ Λ.carrier) (τ : ℍ) :
    Λ.shiftBlock (α + k) β τ =
      cexp (-(2 * π * I * (inner ℝ k β : ℝ))) * Λ.shiftBlock α β τ := by
  unfold EvenSelfDualLattice.shiftBlock
  conv_rhs => rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  conv_lhs => rw [← (Equiv.subRight (⟨k, hk⟩ : Λ.carrier)).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.subRight_apply, Submodule.coe_sub]
  rw [← Complex.exp_add, show (p : EuclideanSpace ℝ (Fin d)) - k + (α + k) = p + α by abel,
    inner_sub_left]
  congr 1
  push_cast
  ring

/-- For `Λ' = Λ` (trivial shift group) the shift-orbifold character `χ_0` is the
toroidal character of `Λ` itself, the untwisted block `₀⁰D`.
Catalogue: qt-def-characters-of-the-shift-orbifold-model-and-its-identificatio. -/
theorem shiftCharacter_self (τ : ℍ) : shiftCharacter Λ.carrier 0 τ = Λ.shiftBlock 0 0 τ := by
  unfold shiftCharacter EvenSelfDualLattice.shiftBlock
  rw [Λ.selfDual]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [add_zero, inner_zero_right]
  congr 1
  push_cast
  ring

end Shift

/-- The characters depend on `μ` only modulo `Λ'*`: `χ_{μ+k} = χ_μ` for `k ∈ Λ'*`.
Catalogue: qt-def-characters-of-the-shift-orbifold-model-and-its-identificatio. -/
theorem shiftCharacter_add_dual {d : ℕ} (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (μ k : EuclideanSpace ℝ (Fin d))
    (hk : k ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) Λ') (τ : ℍ) :
    shiftCharacter Λ' (μ + k) τ = shiftCharacter Λ' μ τ := by
  unfold shiftCharacter
  congr 1
  conv_rhs =>
    rw [← (Equiv.addRight (⟨k, hk⟩ : LinearMap.BilinForm.dualSubmodule _ Λ')).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.coe_addRight, Submodule.coe_add, add_assoc, add_comm k μ]

namespace S1Z2TwistModel

open MvPolynomial

/-- The oscillator Fock space: `Sum.inl k`, `Sum.inr k` are the `k`-th left and right creation
operators.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev Fock : Type := MvPolynomial (ℕ ⊕ ℕ) ℂ

/-- The untwisted sector `H₁` of `S¹/ℤ₂`: a Fock space in each momentum-winding sector `(n, m)`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev UntwistedSpace : Type := ℤ × ℤ →₀ Fock

/-- The `r`-twisted sector `H_r` of `S¹/ℤ₂`: a Fock space on the ground state `σᵢ` of each of the
two fixed points `i : Fin 2` of `φ ↦ -φ` on the circle.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev TwistedSpace : Type := Fin 2 →₀ Fock

/-- The state space `H₁ ⊕ H_r` of the non-local model, on which the twist fields act.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev Space : Type := UntwistedSpace × TwistedSpace

/-- The reflection `r`, the generator of `ℤ/2`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
abbrev refl₂ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Every element of `ℤ/2` is `1` or `r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma eq_one_or_eq_refl₂ (h : Multiplicative (ZMod 2)) : h = 1 ∨ h = refl₂ := by
  revert h; decide

/-- `r ≠ 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma refl₂_ne_one : refl₂ ≠ 1 := by decide

/-- `r² = 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma refl₂_mul_refl₂ : refl₂ * refl₂ = 1 := by decide

/-- `φ ↦ -φ` on oscillators: every creation operator to its negative.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def oscFlip : Fock ≃ₐ[ℂ] Fock :=
  AlgEquiv.ofAlgHom (aeval fun i => -X i) (aeval fun i => -X i)
    (algHom_ext fun i => by simp) (algHom_ext fun i => by simp)

/-- The oscillator flip fixes the Fock vacuum component.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma coeff_zero_oscFlip (p : Fock) : coeff 0 (oscFlip p) = coeff 0 p := by
  rw [← constantCoeff_eq]
  change constantCoeff (aeval (fun i => -X i) p) = constantCoeff p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i _ => simp

/-- The reflection `R₁(r)` on the untwisted sector: `(n, m) ↦ (-n, -m)`, oscillators negated.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def reflection : UntwistedSpace ≃ₗ[ℂ] UntwistedSpace :=
  (Finsupp.mapRange.linearEquiv oscFlip.toLinearEquiv).trans
    (Finsupp.domLCongr (Equiv.neg (ℤ × ℤ)))

/-- The true action `R_r(r)` of the reflection on the twisted sector: oscillators negated, the
fixed-point ground states `σᵢ` fixed.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistedReflection : TwistedSpace ≃ₗ[ℂ] TwistedSpace :=
  Finsupp.mapRange.linearEquiv oscFlip.toLinearEquiv

/-- Multiplication by a unit, applied.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma smulOfUnit_apply (u : ℂˣ) (x : TwistedSpace) : LinearEquiv.smulOfUnit u x = u • x := rfl

/-- The inverse of multiplication by a unit, applied.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma smulOfUnit_symm_apply (u : ℂˣ) (x : TwistedSpace) :
    (LinearEquiv.smulOfUnit u).symm x = u⁻¹ • x := rfl

/-- The lift `R'(h) = R₁(h) ⊕ σ(r|h)⁻¹ R_r(h)` of `h ∈ ℤ/2` to `H₁ ⊕ H_r`, with the twisted-sector
action redefined by the gauge-fixed `ℤ₂` phase `σ = cyclicCocycle 2 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def lift (h : Multiplicative (ZMod 2)) : Space ≃ₗ[ℂ] Space :=
  if h = 1 then LinearEquiv.refl ℂ Space
  else reflection.prodCongr
    (twistedReflection.trans (LinearEquiv.smulOfUnit (cyclicCocycle 2 1 refl₂ h)⁻¹))

/-- The untwisted vacuum `|0⟩`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def vacuum : Space := (Finsupp.single 0 1, 0)

/-- The twisted ground state `|σ₁⟩` of the first fixed point.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def groundState : Space := (0, Finsupp.single 0 1)

/-- The vacuum coordinate `⟨0|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def vacuumCoord : Space →ₗ[ℂ] ℂ :=
  lcoeff ℂ 0 ∘ₗ Finsupp.lapply 0 ∘ₗ LinearMap.fst ℂ UntwistedSpace TwistedSpace

/-- The ground-state coordinate `⟨σ₁|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def groundCoord : Space →ₗ[ℂ] ℂ :=
  lcoeff ℂ 0 ∘ₗ Finsupp.lapply 0 ∘ₗ LinearMap.snd ℂ UntwistedSpace TwistedSpace

/-- The component `|σ₁⟩⟨0|` of the twist field, `H₁ → H_r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistIn : Module.End ℂ Space := vacuumCoord.smulRight groundState

/-- The component `|0⟩⟨σ₁|` of the twist field, `H_r → H₁`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistOut : Module.End ℂ Space := groundCoord.smulRight vacuum

/-- The twist fields `φ₁ = 1` and `φ_r = |σ₁⟩⟨0| + |0⟩⟨σ₁|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def twistField (g : Multiplicative (ZMod 2)) : Module.End ℂ Space :=
  if g = 1 then 1 else twistIn + twistOut

/-- The action of `h` on operators: conjugation by the projective lift `R'(h)`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def act (h : Multiplicative (ZMod 2)) : Module.End ℂ Space →ₐ[ℂ] Module.End ℂ Space :=
  ((lift h).conjAlgEquiv ℂ).toAlgHom

/-- The phase `c_g(h₁, h₂) = (δ₂σ)(g|h₁, h₂)⁻¹` of the gauge-fixed `ℤ₂` phase `σ`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def phase (g h₁ h₂ : Multiplicative (ZMod 2)) : ℂˣ :=
  (coboundary₂ (cyclicCocycle 2 1) g (h₁, h₂))⁻¹

/-- `σ(1|h) = 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_one_left (h : Multiplicative (ZMod 2)) : cyclicCocycle 2 1 1 h = 1 := by
  ext; simp [cyclicCocycle]

/-- `σ(g|1) = 1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_one_right (g : Multiplicative (ZMod 2)) : cyclicCocycle 2 1 g 1 = 1 := by
  ext; simp [cyclicCocycle]

/-- `σ(r|r) = e^{2πi/4} = i`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma cyclicCocycle_refl₂ : (cyclicCocycle 2 1 refl₂ refl₂ : ℂ) = I := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [cyclicCocycle, Units.val_mk0, toAdd_ofAdd, h1]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- The phase on `φ₁` is trivial.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma phase_one (h₁ h₂ : Multiplicative (ZMod 2)) : phase 1 h₁ h₂ = 1 := by
  simp [phase, coboundary₂, cyclicCocycle_one_left]

/-- The phase on `φ_r` is `-1` at `(r, r)`: the action on `φ_r` is genuinely projective.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem phase_refl₂ : (phase refl₂ refl₂ refl₂ : ℂ) = -1 := by
  simp [phase, coboundary₂, refl₂_mul_refl₂, cyclicCocycle_one_right, cyclicCocycle_refl₂]

/-- Conjugating a rank-one operator `|v⟩⟨f|` gives `|e v⟩⟨f ∘ e⁻¹|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma conj_smulRight (e : Space ≃ₗ[ℂ] Space) (f : Space →ₗ[ℂ] ℂ) (v : Space) :
    e.conjAlgEquiv ℂ (f.smulRight v) = (f ∘ₗ e.symm.toLinearMap).smulRight (e v) :=
  LinearMap.ext fun x => by simp [LinearEquiv.conjAlgEquiv_apply]

/-- `R'(h)|0⟩ = |0⟩`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_vacuum (h : Multiplicative (ZMod 2)) : lift h vacuum = vacuum := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift]
  · simp [lift, vacuum, reflection, oscFlip]

/-- `R'(h)|σ₁⟩ = σ(r|h)⁻¹ |σ₁⟩`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_groundState (h : Multiplicative (ZMod 2)) :
    lift h groundState = ((cyclicCocycle 2 1 refl₂ h)⁻¹ : ℂˣ) • groundState := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift, cyclicCocycle_one_right]
  · simp [lift, groundState, twistedReflection, oscFlip, smulOfUnit_apply]

/-- `⟨0| R'(h)⁻¹ = ⟨0|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma vacuumCoord_lift_symm (h : Multiplicative (ZMod 2)) :
    vacuumCoord ∘ₗ (lift h).symm.toLinearMap = vacuumCoord := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift]
  · refine LinearMap.ext fun x => ?_
    have := coeff_zero_oscFlip (oscFlip.symm (x.1 0))
    simp only [AlgEquiv.apply_symm_apply] at this
    simp [lift, vacuumCoord, reflection, ← this]

/-- `⟨σ₁| R'(h)⁻¹ = σ(r|h) ⟨σ₁|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma groundCoord_lift_symm (h : Multiplicative (ZMod 2)) :
    groundCoord ∘ₗ (lift h).symm.toLinearMap = (cyclicCocycle 2 1 refl₂ h : ℂ) • groundCoord := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl
  · simp [lift, cyclicCocycle_one_right]
  · refine LinearMap.ext fun x => ?_
    have := coeff_zero_oscFlip (oscFlip.symm (x.2 0))
    simp only [AlgEquiv.apply_symm_apply] at this
    simp only [lift, refl₂_ne_one, if_false, LinearEquiv.prodCongr_symm, LinearEquiv.trans_symm,
      LinearEquiv.coe_coe, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.trans_apply, smulOfUnit_symm_apply, groundCoord, LinearMap.snd_apply,
      Finsupp.lapply_apply, lcoeff_apply, inv_inv, Units.smul_def, twistedReflection,
      Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
      map_smul, smul_eq_mul, LinearMap.smul_apply]
    exact congrArg _ this.symm

/-- `act h` is conjugation by `R'(h)`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_apply (h : Multiplicative (ZMod 2)) (f : Module.End ℂ Space) :
    act h f = (lift h).conjAlgEquiv ℂ f := rfl

/-- `h · |σ₁⟩⟨0| = σ(r|h)⁻¹ |σ₁⟩⟨0|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistIn (h : Multiplicative (ZMod 2)) :
    act h twistIn = ((cyclicCocycle 2 1 refl₂ h)⁻¹ : ℂˣ) • twistIn := by
  rw [act_apply, twistIn, conj_smulRight, vacuumCoord_lift_symm, lift_groundState]
  exact LinearMap.ext fun x => by simp [smul_comm _ (vacuumCoord x)]

/-- `h · |0⟩⟨σ₁| = σ(r|h) |0⟩⟨σ₁|`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistOut (h : Multiplicative (ZMod 2)) :
    act h twistOut = (cyclicCocycle 2 1 refl₂ h : ℂ) • twistOut := by
  rw [act_apply, twistOut, conj_smulRight, groundCoord_lift_symm, lift_vacuum]
  exact LinearMap.ext fun x => by simp [mul_smul]

/-- `|σ₁⟩ ≠ 0`, so `φ_r ≠ 0`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem groundState_ne_zero : groundState ≠ 0 := by
  simp [groundState, Prod.ext_iff]

/-- `|σ₁⟩⟨0|` squares to zero.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistIn_mul_self : twistIn * twistIn = 0 :=
  LinearMap.ext fun x => by simp [twistIn, vacuumCoord, groundState]

/-- `|0⟩⟨σ₁|` squares to zero.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistOut_mul_self : twistOut * twistOut = 0 :=
  LinearMap.ext fun x => by simp [twistOut, groundCoord, vacuum]

/-- `φ_r²` is invariant: `h · φ_r² = φ_r²` for every `h` (the phases `σ(r|h)^{∓1}` cancel).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_twistField_sq (h : Multiplicative (ZMod 2)) :
    act h ((twistIn + twistOut) * (twistIn + twistOut)) =
      (twistIn + twistOut) * (twistIn + twistOut) := by
  have hu : (cyclicCocycle 2 1 refl₂ h : ℂ) ≠ 0 := Units.ne_zero _
  rw [map_mul, map_add, act_twistIn, act_twistOut, Units.smul_def]
  simp only [add_mul, mul_add, smul_mul_smul_comm, twistIn_mul_self, twistOut_mul_self,
    smul_zero, zero_add, add_zero, Units.val_inv_eq_inv_val, inv_mul_cancel₀ hu,
    mul_inv_cancel₀ hu, one_smul]

end S1Z2TwistModel

namespace ComplementaryLemmas.S1Z2TwistModel

open _root_.S1Z2TwistModel

/-- The operator `γ` that is `1` on `H₁` and `-1` on `H_r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def parity : Space ≃ₗ[ℂ] Space := (LinearEquiv.refl ℂ _).prodCongr (LinearEquiv.neg ℂ)

/-- The sign in `γ f γ⁻¹ = ±f` for a `g`-twisted operator `f`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def sign (g : Multiplicative (ZMod 2)) : ℂ := if g = 1 then 1 else -1

/-- The `g`-twisted operators: those that keep `H₁` and `H_r` for `g = 1`, and those that exchange
the two for `g = r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def sector (g : Multiplicative (ZMod 2)) : Submodule ℂ (Module.End ℂ Space) :=
  Module.End.eigenspace (M := Module.End ℂ Space)
    (parity.conjAlgEquiv ℂ : Module.End ℂ Space ≃ₐ[ℂ] Module.End ℂ Space).toLinearMap (sign g)

/-- Membership in `sector g` is `γ f γ⁻¹ = ±f`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma mem_sector {g : Multiplicative (ZMod 2)} {f : Module.End ℂ Space} :
    f ∈ sector g ↔ parity.conjAlgEquiv ℂ f = sign g • f :=
  Module.End.mem_eigenspace_iff (M := Module.End ℂ Space)

/-- `R'(r)² = γ`: the lift of the reflection squares to `-1` on `H_r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_lift (x : Space) :
    S1Z2TwistModel.lift refl₂ (S1Z2TwistModel.lift refl₂ x) = parity x := by
  obtain ⟨a, b⟩ := x
  have h1 : (cyclicCocycle 2 1 refl₂ refl₂)⁻¹ • (cyclicCocycle 2 1 refl₂ refl₂)⁻¹ • b = -b := by
    rw [smul_smul, Units.smul_def]
    simp [cyclicCocycle_refl₂]
  have h2 (p : Fock) : oscFlip (oscFlip p) = p := oscFlip.left_inv p
  refine Prod.ext (Finsupp.ext fun n => ?_) ?_
  · simp [S1Z2TwistModel.lift, reflection, parity, h2]
  · have h3 : twistedReflection (twistedReflection b) = b := by
      ext i : 1
      simp [twistedReflection, h2]
    simp only [S1Z2TwistModel.lift, refl₂_ne_one, if_false, LinearEquiv.prodCongr_apply, parity,
      LinearEquiv.trans_apply, smulOfUnit_apply]
    rw [Units.smul_def _ (twistedReflection b), map_smul, h3, ← Units.smul_def, h1]
    rfl

/-- `R'(h)` keeps `H₁` and `H_r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma lift_parity (h : Multiplicative (ZMod 2)) (x : Space) :
    S1Z2TwistModel.lift h (parity x) = parity (S1Z2TwistModel.lift h x) := by
  rcases eq_one_or_eq_refl₂ h with rfl | rfl <;> simp [S1Z2TwistModel.lift, parity]

/-- Every operator is the sum of an untwisted and an `r`-twisted one.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma iSup_sector : ⨆ g, sector g = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨f', hf'⟩ : ∃ f', f' = parity.conjAlgEquiv ℂ f := ⟨_, rfl⟩
  have h : parity.conjAlgEquiv ℂ f' = f := by
    rw [hf']
    ext x <;> simp [LinearEquiv.conjAlgEquiv_apply, parity]
  have h1 : (1 / 2 : ℂ) • (f + f') ∈ sector 1 := by
    simp [mem_sector, sign, h, ← hf', add_comm]
  have h2 : (1 / 2 : ℂ) • (f - f') ∈ sector refl₂ := by
    rw [mem_sector, sign, if_neg refl₂_ne_one, map_smul, map_sub _ f, h, ← hf']
    module
  rw [show f = (1 / 2 : ℂ) • (f + f') + (1 / 2 : ℂ) • (f - f') by module]
  exact add_mem (Submodule.mem_iSup_of_mem _ h1) (Submodule.mem_iSup_of_mem _ h2)

/-- The two signs are different.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma sign_injective : Function.Injective sign := by
  intro g h hgh
  rcases eq_one_or_eq_refl₂ g with rfl | rfl <;> rcases eq_one_or_eq_refl₂ h with rfl | rfl <;>
    first | rfl | (simp only [sign, refl₂_ne_one, if_true, if_false] at hgh; norm_num at hgh)

/-- `φ_g` is `g`-twisted.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma twistField_mem (g : Multiplicative (ZMod 2)) : twistField g ∈ sector g := by
  rw [mem_sector]
  rcases eq_one_or_eq_refl₂ g with rfl | rfl
  · simp [twistField, sign]
  · ext x <;> simp [twistField, sign, LinearEquiv.conjAlgEquiv_apply, parity, twistIn, twistOut,
      vacuumCoord, groundCoord, vacuum, groundState]

/-- Composition of the action on twisted operators, with the phase `(δ₂σ)⁻¹`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_act_of_mem (g h₁ h₂ : Multiplicative (ZMod 2)) (x : Module.End ℂ Space)
    (hx : x ∈ sector g) : act h₁ (act h₂ x) = (phase g h₁ h₂ : ℂ) • act (h₁ * h₂) x := by
  have h0 : act 1 = AlgHom.id ℂ _ :=
    AlgHom.ext fun f => LinearMap.ext fun x => by simp [act, S1Z2TwistModel.lift]
  rcases eq_one_or_eq_refl₂ h₁ with rfl | rfl
  · simp [h0, phase, coboundary₂, cyclicCocycle_one_right]
  rcases eq_one_or_eq_refl₂ h₂ with rfl | rfl
  · simp [h0, phase, coboundary₂, cyclicCocycle_one_right]
  have h2 : act refl₂ (act refl₂ x) = parity.conjAlgEquiv ℂ x := by
    refine LinearMap.ext fun y => ?_
    have h3 : (S1Z2TwistModel.lift refl₂).symm ((S1Z2TwistModel.lift refl₂).symm y) =
        parity.symm y := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, lift_lift,
        LinearEquiv.apply_symm_apply]
    simp only [act_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, h3, lift_lift]
  have h4 : sign g = phase g refl₂ refl₂ := by
    rcases eq_one_or_eq_refl₂ g with rfl | rfl
    · simp [sign, phase_one]
    · rw [phase_refl₂, sign, if_neg refl₂_ne_one]
  rw [h2, mem_sector.1 hx, h4, refl₂_mul_refl₂, h0, AlgHom.id_apply]

/-- `h` carries `g`-twisted operators to `g`-twisted ones.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
lemma act_mem (g h : Multiplicative (ZMod 2)) (x : Module.End ℂ Space) (hx : x ∈ sector g) :
    act h x ∈ sector g := by
  have h1 : parity.conjAlgEquiv ℂ (act h x) = act h (parity.conjAlgEquiv ℂ x) := by
    refine LinearMap.ext fun y => ?_
    have h2 : (S1Z2TwistModel.lift h).symm (parity.symm y) =
        parity.symm ((S1Z2TwistModel.lift h).symm y) := by
      rw [LinearEquiv.symm_apply_eq, ← parity.injective.eq_iff, ← lift_parity]
      simp only [LinearEquiv.apply_symm_apply]
    simp only [act_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, h2, lift_parity]
  rw [mem_sector, h1, mem_sector.1 hx, map_smul]

end ComplementaryLemmas.S1Z2TwistModel

section S1Z2Witness

open S1Z2TwistModel

/-- The twist fields of the `c = 1` orbifold `S¹/ℤ₂` (Dijkgraaf's thesis, §5.4): `G = ℤ/2`,
`φ₁ = 1`, `φ_r = |σ₁⟩⟨0| + |0⟩⟨σ₁|` on `H₁ ⊕ H_r`, `h` acting by conjugation with the projective
lift `R'(h)`, phase `c_g(h₁, h₂) = (δ₂σ)(g|h₁, h₂)⁻¹` for the gauge-fixed `σ(a|b) = e^{2πiab/4}`
(5.108). Non-degenerate: `φ_r ≠ 0`, `r` acts non-trivially on it, and `c_r(r, r) = -1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
def s1Z2_prepWitness :
    NonlocalTwistFields ℂ (Multiplicative (ZMod 2)) (Module.End ℂ S1Z2TwistModel.Space) where
  sector := ComplementaryLemmas.S1Z2TwistModel.sector
  iSupIndep_sector := (Module.End.eigenspaces_iSupIndep (M := Module.End ℂ Space) _).comp
    ComplementaryLemmas.S1Z2TwistModel.sign_injective
  iSup_sector := ComplementaryLemmas.S1Z2TwistModel.iSup_sector
  one_mem := ComplementaryLemmas.S1Z2TwistModel.twistField_mem 1
  mul_mem g x hx y hy := by
    simp only [ComplementaryLemmas.S1Z2TwistModel.mem_sector] at hx hy ⊢
    simp [hx, hy, ComplementaryLemmas.S1Z2TwistModel.sign]
  φ := twistField
  φ_mem := ComplementaryLemmas.S1Z2TwistModel.twistField_mem
  φ_ne_zero g h := by
    have h1 := LinearMap.congr_fun h vacuum
    rcases eq_one_or_eq_refl₂ g with rfl | rfl
    · simp [twistField, vacuum, Prod.ext_iff] at h1
    · refine groundState_ne_zero (Eq.trans ?_ h1)
      simp [twistField, twistIn, twistOut, vacuumCoord, groundCoord, vacuum]
  act := act
  act_mem g h x hx := by
    rw [mul_inv_cancel_comm]
    exact ComplementaryLemmas.S1Z2TwistModel.act_mem g h x hx
  phase := phase
  act_act := ComplementaryLemmas.S1Z2TwistModel.act_act_of_mem
  act_one := AlgHom.ext fun f => LinearMap.ext fun x => by
    simp [S1Z2TwistModel.act, S1Z2TwistModel.lift]

/-- `φ_r` creates the twisted ground state from the vacuum: `φ_r |0⟩ = |σ₁⟩`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2_prepWitness_φ_vacuum : s1Z2_prepWitness.φ refl₂ vacuum = groundState := by
  simp [s1Z2_prepWitness, twistField, twistIn, twistOut, vacuumCoord, groundCoord, vacuum]

/-- The phase of the model is non-trivial: `c_r(r, r) = -1`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2_prepWitness_phase : (s1Z2_prepWitness.phase refl₂ refl₂ refl₂ : ℂ) = -1 :=
  phase_refl₂

/-- The reflection acts non-trivially on `φ_r`: `r · φ_r ≠ φ_r`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2_prepWitness_act_ne :
    s1Z2_prepWitness.act refl₂ (s1Z2_prepWitness.φ refl₂) ≠ s1Z2_prepWitness.φ refl₂ := by
  change act refl₂ (twistField refl₂) ≠ twistField refl₂
  rw [twistField, if_neg refl₂_ne_one, map_add, act_twistIn, act_twistOut, Units.smul_def,
    Units.val_inv_eq_inv_val, cyclicCocycle_refl₂, inv_I]
  intro h
  have := congrArg (fun f : Module.End ℂ Space => groundCoord (f vacuum)) h
  simp [twistIn, twistOut, vacuumCoord, groundCoord, vacuum, groundState] at this
  exact absurd (congrArg Complex.re this) (by norm_num)

/-- `h ↦ act h` is not a true action: `r · (r · φ_r) = -φ_r = -(1 · φ_r)`.
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2_prepWitness_act_act :
    s1Z2_prepWitness.act refl₂ (s1Z2_prepWitness.act refl₂ (s1Z2_prepWitness.φ refl₂)) =
      -s1Z2_prepWitness.act 1 (s1Z2_prepWitness.φ refl₂) := by
  rw [s1Z2_prepWitness.act_act _ _ _ _ (s1Z2_prepWitness.φ_mem _), refl₂_mul_refl₂,
    s1Z2_prepWitness_phase]
  exact neg_one_smul ℂ (M := Module.End ℂ Space) _

/-- The triple `φ_{g₁} φ_{g₂} φ_{(g₁g₂)⁻¹}` of the model transforms in a true representation, as
the source requires of the chiral algebra (5.82).
Catalogue: qt-con-non-local-twist-sector-creating-operators-g-and-the-induced. -/
theorem s1Z2_prepWitness_isChiralTriple : s1Z2_prepWitness.IsChiralTriple := by
  intro g₁ g₂ h₁ h₂ _ _ _ _
  change act h₁ (act h₂ (twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹)) =
    act (h₁ * h₂) (twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹)
  have hinv : refl₂⁻¹ = refl₂ := by decide
  have key : twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹ = 1 ∨
      twistField g₁ * twistField g₂ * twistField (g₁ * g₂)⁻¹ =
        (twistIn + twistOut) * (twistIn + twistOut) := by
    rcases eq_one_or_eq_refl₂ g₁ with rfl | rfl <;> rcases eq_one_or_eq_refl₂ g₂ with rfl | rfl <;>
      simp [twistField, refl₂_mul_refl₂, hinv]
  rcases key with e | e <;> rw [e]
  · simp only [map_one]
  · rw [act_twistField_sq, act_twistField_sq, act_twistField_sq]

end S1Z2Witness

/-- On the shift orbifold, where `R_α(β)` is the shift action
`|x⟩ ↦ e^{2πi (x - α)·β} |x⟩` on representatives and `σ(a|b) = e^{-2πi a·b}`, the redefined
action `σ(α|β)⁻¹ R_α(β)` is `|x⟩ ↦ e^{2πi x·β} |x⟩`, the chiral shift `φ ↦ φ + 2πβ` of (5.107).
The phase enters inverted: multiplying by `σ(β|α)` instead would give `e^{2πi (x - 2α)·β}`.
Catalogue: qt-con-redefinition-of-the-stabilizer-representation-to-trivialize. -/
theorem redefinedRep_shift {d : ℕ} (Λ : EvenSelfDualLattice d) {G : Type*} [Group G]
    (rep : G → EuclideanSpace ℝ (Fin d)) (σ : G → G → ℂˣ)
    (hσ : ∀ a b, (σ a b : ℂ) = cexp (-(2 * π * I * (inner ℝ (rep a) (rep b) : ℝ))))
    (g : G)
    (ρ : Representation ℂ (Subgroup.centralizer ({g} : Set G)) (Λ.TwistedStateSpace (rep g)))
    (hρ : ∀ h, ρ h = Λ.shiftAction (rep g) (rep h)) (h : Subgroup.centralizer ({g} : Set G))
    (x : {x : EuclideanSpace ℝ (Fin d) // x - rep g ∈ Λ.carrier})
    (v : MvPolynomial (Fin d × ℕ) ℂ) :
    redefinedRep σ g ρ h (Finsupp.single x v) =
      cexp (2 * π * I * (inner ℝ (x : EuclideanSpace ℝ (Fin d)) (rep h) : ℝ)) •
        Finsupp.single x v := by
  rw [redefinedRep, LinearMap.smul_apply, hρ, EvenSelfDualLattice.shiftAction,
    Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, smul_smul,
    Units.val_inv_eq_inv_val, hσ, ← Complex.exp_neg, neg_neg, ← Complex.exp_add, inner_sub_left]
  congr 2
  push_cast
  ring

