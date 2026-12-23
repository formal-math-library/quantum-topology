import Canon.Algebra.Vertex.Orbifold.TwistedSector
import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

open Module commutatorElement TensorProduct

noncomputable section

/-- `7` is prime.
Catalogue: qt-def-group-representation-isotypic-projector. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The identity character of `(ZMod 7)ˣ` on `ZMod 7`, `u · x = u x`.
Catalogue: qt-con-gauge-redefinition-of-twisted-sector-labels-by-a-one-dimensi. -/
def unitsRep : Representation (ZMod 7) (ZMod 7)ˣ (ZMod 7) :=
  Representation.twistByChar (MonoidHom.id _) (Representation.trivial _ _ _)

/-- `unitsRep u = u • id`.
Catalogue: qt-con-gauge-redefinition-of-twisted-sector-labels-by-a-one-dimensi. -/
lemma unitsRep_eq (u : (ZMod 7)ˣ) : unitsRep u = (u : ZMod 7) • LinearMap.id := rfl

/-- The trace of `unitsRep u` is `u`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
lemma trace_unitsRep (u : (ZMod 7)ˣ) : LinearMap.trace (ZMod 7) (ZMod 7) (unitsRep u) = u := by
  rw [unitsRep_eq, map_smul, LinearMap.trace_id, finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- All states untwisted: `H_1 = ZMod 7` with `unitsRep`, `H_g = 0` otherwise, `L₀ = 0`, `c = 24`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def unitsModel : Orbifold.GradedTwistedSectors (ZMod 7) (ZMod 7)ˣ (ZMod 7) where
  ρ := unitsRep
  sector g := if g = 1 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (by
      intro i
      by_cases hi : i = 1
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg (hi ▸ hj)).le)
      · exact disjoint_bot_left.mono_left (if_neg hi).le)
    (eq_top_iff.2 (le_iSup_of_le 1 (if_pos rfl).ge))
  map_sector g h := by
    rw [mul_inv_cancel_comm]
    split_ifs
    · rw [Submodule.map_top, LinearMap.range_eq_top]
      exact fun y => ⟨((h⁻¹ : (ZMod 7)ˣ) : ZMod 7) * y, by rw [unitsRep_eq, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]⟩
    · exact Submodule.map_bot _
  L₀ := 0
  c := 24
  commute_L₀ _ := Commute.zero_right _
  le_comap_L₀ _ _ _ := by simp only [Submodule.comap_zero, Submodule.mem_top]
  finiteDimensional _ _ := inferInstance
  iSup_eigenspace _ := le_antisymm (iSup_le fun _ => inf_le_left) (le_iSup_of_le 0 (le_inf le_rfl
    (by rw [Module.End.eigenspace_zero, LinearMap.ker_zero]; exact le_top)))

/-- `u` as an element of the centralizer of `1`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def cen (u : (ZMod 7)ˣ) : Subgroup.centralizer ({1} : Set (ZMod 7)ˣ) :=
  ⟨u, Subgroup.mem_centralizer_iff.2 fun _ _ => mul_comm _ _⟩

/-- `N_1` acts on each weight space of `unitsModel` by `u • id`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma weightRep_cen (μ : ZMod 7) (u : (ZMod 7)ˣ) :
    unitsModel.weightRep 1 μ (cen u) = (u : ZMod 7) • LinearMap.id :=
  LinearMap.ext fun _ => Subtype.ext rfl

/-- The vacuum weight space `L₀ = 0 = -1 + c/24` of `unitsModel` is everything.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma unitsModel_weightSpace :
    unitsModel.sector 1 ⊓ unitsModel.L₀.eigenspace (-1 + unitsModel.c / 24) = ⊤ := by
  have hμ : (-1 + unitsModel.c / 24 : ZMod 7) = 0 := by
    change (-1 + 24 / 24 : ZMod 7) = 0
    rw [div_self (by decide : (24 : ZMod 7) ≠ 0)]
    exact neg_add_cancel 1
  rw [hμ]
  exact eq_top_iff.2 fun x _ => by
    simp only [unitsModel, ↓reduceIte, Module.End.eigenspace_zero, LinearMap.ker_zero, le_refl,
      inf_of_le_left, Submodule.mem_top]

namespace Representation

/-- On the one-dimensional representation `u ↦ u` of `(ZMod 7)ˣ`, its own isotypic
projector is the identity (`(1/6) Σ_u u⁻¹ u = 1`; with `χ(h)` for `χ(h⁻¹)` it would be
`(1/6) Σ_u u² = 0`).
Catalogue: qt-def-group-representation-isotypic-projector. -/
theorem isotypicProjector_unitsRep_self : isotypicProjector unitsRep unitsRep 1 = 1 := by
  have hc : (Fintype.card (ZMod 7)ˣ : ZMod 7) = 6 := by rw [ZMod.card_units]; rfl
  have hterm : ∀ h : (ZMod 7)ˣ, (unitsRep.character h⁻¹ • unitsRep h) 1 = 1 := fun h => by
    rw [LinearMap.smul_apply, character, trace_unitsRep, unitsRep_eq, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one, Units.inv_mul]
  rw [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, finrank_self,
    Nat.cast_one, hc, smul_eq_mul]
  exact one_div_mul_cancel (by decide : (6 : ZMod 7) ≠ 0)

/-- Agreement: for the trivial one-dimensional representation the isotypic projector is Mathlib's
`averageMap`, the projector `P_g = (1/|N_g|) Σ_h h` onto invariant states.
Catalogue: qt-def-group-representation-isotypic-projector. -/
theorem isotypicProjector_trivial_eq_averageMap {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [Invertible (Fintype.card G : k)] (ρ : Representation k G V) :
    isotypicProjector (trivial k G k) ρ = ρ.averageMap := by
  have hχ : ∀ h, (trivial k G k).character h = 1 := fun h => by
    rw [character, trivial, MonoidHom.one_apply, LinearMap.trace_one, finrank_self, Nat.cast_one]
  rw [isotypicProjector, averageMap, GroupAlgebra.average, map_smul, map_sum]
  simp only [hχ, one_smul, asAlgebraHom_of, finrank_self, Nat.cast_one, one_div, invOf_eq_inv]

/-- Rotation by `2π/3` on `ℚ²`, `M = !![0, -1; 1, -1]`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
def rotMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, -1]

/-- `M² = !![-1, 1; -1, 0]`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
lemma rotMatrix_sq : rotMatrix ^ 2 = !![-1, 1; -1, 0] := by
  rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `M³ = 1`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
lemma rotMatrix_cube : rotMatrix ^ 3 = 1 := by
  rw [pow_succ, rotMatrix_sq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ℤ/3 → GL₂(ℚ)`, `n ↦ Mⁿ`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
def rotHom : Multiplicative (ZMod 3) →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun g := rotMatrix ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ rotMatrix_cube]

/-- The two-dimensional rational representation of `ℤ/3` by rotation (irreducible over `ℚ`,
since `M` has no rational eigenvalue, but splitting over `ℂ` into `ω` and `ω²`).
Catalogue: qt-def-group-representation-isotypic-projector. -/
def rotRep : Representation ℚ (Multiplicative (ZMod 3)) (Fin 2 → ℚ) where
  toFun g := Matrix.toLin' (rotHom g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' a b := by rw [map_mul, Matrix.toLin'_mul]; rfl

/-- `rotRep g = Mⁿ`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
lemma rotRep_apply (g : Multiplicative (ZMod 3)) :
    rotRep g = Matrix.toLin' (rotMatrix ^ (Multiplicative.toAdd g).val) := rfl

/-- The character of `rotRep` is the trace of `Mⁿ`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
lemma character_rotRep (g : Multiplicative (ZMod 3)) :
    rotRep.character g = (rotMatrix ^ (Multiplicative.toAdd g).val).trace := by
  rw [character, rotRep_apply,
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

/-- Test (the normalisation `d_a = dim R_a`, with `dim σ = 2`): for the rotation representation
of `ℤ/3` on `ℚ²` the formula `(d/|G|) Σ_h χ(h⁻¹) h` on `σ` itself is `2 • 1`
(`(2/3)(2 · 1 + (-1) M + (-1) M²) = 2`, as `1 + M + M² = 0`); without the factor `d = 2` it would
be `1`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
theorem isotypicProjector_rotRep_self : isotypicProjector rotRep rotRep = (2 : ℚ) • 1 := by
  have hsum : ∀ f : Multiplicative (ZMod 3) → Module.End ℚ (Fin 2 → ℚ),
      ∑ h, f h = f (.ofAdd 0) + f (.ofAdd 1) + f (.ofAdd 2) := fun f => by
    rw [← (Equiv.sum_comp Multiplicative.ofAdd f)]
    exact Fin.sum_univ_three _
  rw [isotypicProjector, hsum]
  simp only [character_rotRep, rotRep_apply, toAdd_inv, toAdd_ofAdd]
  have h0 : (0 : ZMod 3).val = 0 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  have hn1 : (-1 : ZMod 3).val = 2 := rfl
  have hn2 : (-2 : ZMod 3).val = 1 := rfl
  have hn0 : (-0 : ZMod 3).val = 0 := rfl
  rw [h0, h1, h2, hn1, hn2, hn0, rotMatrix_sq, pow_one, pow_zero, Module.finrank_fin_fun,
    Fintype.card_multiplicative, ZMod.card]
  apply LinearMap.toMatrix'.injective
  rw [show (1 : Module.End ℚ (Fin 2 → ℚ)) = LinearMap.id from rfl]
  simp only [map_smul, map_add, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix, Matrix.trace_fin_two] <;> norm_num

/-- `M` has no rational eigenvector (`x² + x + 1` has no rational root), so `rotRep` has no
invariant line: it is irreducible over `ℚ`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
theorem rotMatrix_no_eigenvector (v : Fin 2 → ℚ) (c : ℚ) (h : rotMatrix.mulVec v = c • v) :
    v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv0' : v 0 = v 1 + c * v 1 := by linarith
  rw [hv0'] at h0
  have key : v 1 * (c ^ 2 + c + 1) = 0 := by linear_combination -h0
  have hc : c ^ 2 + c + 1 ≠ 0 := by nlinarith [sq_nonneg (c + 1 / 2)]
  have hv1 : v 1 = 0 := (mul_eq_zero.1 key).resolve_right hc
  have hv0 : v 0 = 0 := by rw [hv0', hv1, mul_zero, add_zero]
  ext i; fin_cases i <;> simp [hv0, hv1]

/-- Non-instance (the generality note): on the representation `rotRep`, irreducible over `ℚ` but
not absolutely irreducible, the formula is not idempotent, so it is the isotypic projector only
for absolutely irreducible `σ`.
Catalogue: qt-def-group-representation-isotypic-projector. -/
theorem not_isIdempotentElem_isotypicProjector_rotRep :
    ¬ IsIdempotentElem (isotypicProjector rotRep rotRep) := by
  rw [isotypicProjector_rotRep_self]
  intro h
  have := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f (Pi.single 0 1) 0) h
  simp at this

/-- Characterisation: twisting by `ε` multiplies the character by `ε`.
Catalogue: qt-con-gauge-redefinition-of-twisted-sector-labels-by-a-one-dimensi. -/
theorem character_twistByChar {k G R : Type*} [Field k] [Group G] [AddCommGroup R] [Module k R]
    [FiniteDimensional k R] (ε : G →* kˣ) (σ : Representation k G R) (h : G) :
    (twistByChar ε σ).character h = ε h * σ.character h :=
  map_smul (LinearMap.trace k R) (ε h : k) (σ h)

/-- The gauge redefinitions form a group action: twisting by `ε⁻¹` undoes twisting by `ε`.
Catalogue: qt-con-gauge-redefinition-of-twisted-sector-labels-by-a-one-dimensi. -/
theorem twistByChar_inv {k G R : Type*} [Field k] [Group G] [AddCommGroup R] [Module k R]
    (ε : G →* kˣ) (σ : Representation k G R) : twistByChar ε⁻¹ (twistByChar ε σ) = σ := by
  ext h x
  change ((ε⁻¹ h : kˣ) : k) • ((ε h : k) • σ h x) = σ h x
  rw [smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul]

/-- Characterisation (trivial character): on a nonzero space, twisting by `ε` leaves `σ` unchanged
exactly when `ε = 1`; retuning by the trivial character is no relabelling, any other changes the
representation (Eq. (5.34)).
Catalogue: qt-con-gauge-redefinition-of-twisted-sector-labels-by-a-one-dimensi. -/
theorem twistByChar_eq_self_iff {k G R : Type*} [Field k] [Group G] [AddCommGroup R]
    [Module k R] [Nontrivial R] (ε : G →* kˣ) (σ : Representation k G R) :
    twistByChar ε σ = σ ↔ ε = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext g
    obtain ⟨x, hx⟩ := exists_ne (0 : R)
    have hg := congrArg (fun ρ : Representation k G R => ρ g (σ g⁻¹ x)) h
    change (ε g : k) • σ g (σ g⁻¹ x) = σ g (σ g⁻¹ x) at hg
    rw [self_inv_apply] at hg
    simpa only [MonoidHom.one_apply, Units.val_one] using
      smul_left_injective k hx (hg.trans (one_smul k x).symm)
  · subst h
    ext g x
    change ((1 : G →* kˣ) g : k) • σ g x = σ g x
    rw [MonoidHom.one_apply, Units.val_one, one_smul]

end Representation

namespace Orbifold.GradedTwistedSectors

/-- The vacuum of weight `0` contributes `h q^{-c/24}` to `Tr_{H_1} h q^{L₀ - c/24}`; for
`c = 24` the coefficient of `q^{-1}` is the eigenvalue `u` of the insertion.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
theorem holomorphicBlock_unitsModel (u : (ZMod 7)ˣ) :
    unitsModel.holomorphicBlock 1 (cen u) (-1) = u := by
  rw [holomorphicBlock, weightRep_cen, map_smul, LinearMap.trace_id, unitsModel_weightSpace,
    finrank_top, finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Characterisation: without insertion the block is the graded dimension, `Tr_{H_g} q^{L₀-c/24}`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
theorem holomorphicBlock_one {k G W : Type*} [Field k] [Group G] [DecidableEq G] [AddCommGroup W]
    [Module k W] (S : GradedTwistedSectors k G W) (g : G) (e : k) :
    S.holomorphicBlock g 1 e = finrank k ↥(S.sector g ⊓ S.L₀.eigenspace (e + S.c / 24)) := by
  have := S.finiteDimensional g (e + S.c / 24)
  rw [holomorphicBlock, map_one, LinearMap.trace_one]

/-- Non-instance: the vacuum (charge `u`) is not in the trivial multiplet, so the trivial
representation's one-loop character has no `q^{-1}` term.
Catalogue: qt-con-one-loop-character-of-a-twisted-a0-module. -/
theorem oneLoopCharacter_unitsModel_trivial :
    unitsModel.oneLoopCharacter 1 (Representation.trivial (ZMod 7) _ (ZMod 7)) (-1) = 0 := by
  have hbot : (Representation.linHom (Representation.trivial (ZMod 7) _ (ZMod 7))
      (unitsModel.weightRep 1 (-1 + unitsModel.c / 24))).invariants = ⊥ := by
    refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot _).2 (LinearMap.ext_ring (Subtype.ext ?_))
    have h := LinearMap.congr_fun ((Representation.mem_invariants _ f).1 hf (cen (-1))) 1
    rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Representation.trivial_apply, weightRep_cen] at h
    have h' : ((-1 : (ZMod 7)ˣ) : ZMod 7) * (f 1 : ZMod 7) = f 1 := congrArg Subtype.val h
    rw [Units.val_neg, Units.val_one] at h'
    have h2 : (2 : ZMod 7) * (f 1 : ZMod 7) = 0 := by linear_combination -h'
    exact (mul_eq_zero.1 h2).resolve_left (by decide)
  rw [oneLoopCharacter, Representation.multiplicitySpace, hbot, finrank_bot]

/-- The vacuum spans the multiplet of `unitsRep` restricted to `N_1` (charge `u`), so this
one-loop character has `q^{-1}`-coefficient `1`.
Catalogue: qt-con-one-loop-character-of-a-twisted-a0-module. -/
theorem oneLoopCharacter_unitsModel_unitsRep :
    unitsModel.oneLoopCharacter 1
      (unitsRep.comp (Subgroup.centralizer ({1} : Set (ZMod 7)ˣ)).subtype) (-1) = 1 := by
  have hρ : ∀ n : Subgroup.centralizer ({1} : Set (ZMod 7)ˣ),
      unitsModel.weightRep 1 (-1 + unitsModel.c / 24) n =
        ((n : (ZMod 7)ˣ) : ZMod 7) • LinearMap.id := fun n => weightRep_cen _ n
  have htop : Representation.multiplicitySpace
      (unitsRep.comp (Subgroup.centralizer ({1} : Set (ZMod 7)ˣ)).subtype)
      (unitsModel.weightRep 1 (-1 + unitsModel.c / 24)) = ⊤ := by
    refine eq_top_iff.2 fun f _ => (Representation.mem_invariants _ f).2 fun n => ?_
    refine LinearMap.ext fun x => ?_
    rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hρ,
      MonoidHom.comp_apply, unitsRep_eq]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul,
      Subgroup.coe_subtype, InvMemClass.coe_inv, Units.inv_mul, one_smul]
  rw [oneLoopCharacter, htop, finrank_top, Module.finrank_linearMap, finrank_self, one_mul,
    unitsModel_weightSpace, finrank_top, finrank_self]

/-- Characterisation (grading): in characteristic zero, a twisted sector whose block without
insertion vanishes is zero, because `H_g` is the sum of its `L₀`-weight spaces.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
theorem sector_eq_bot_of_holomorphicBlock_one {k G W : Type*} [Field k] [CharZero k] [Group G]
    [DecidableEq G] [AddCommGroup W] [Module k W] (S : GradedTwistedSectors k G W) (g : G)
    (h : ∀ e, S.holomorphicBlock g 1 e = 0) : S.sector g = ⊥ := by
  rw [← S.iSup_eigenspace g]
  refine iSup_eq_bot.2 fun μ => ?_
  have := S.finiteDimensional g μ
  have h' := h (μ - S.c / 24)
  rw [holomorphicBlock_one, sub_add_cancel, Nat.cast_eq_zero] at h'
  exact Submodule.finrank_eq_zero.1 h'

end Orbifold.GradedTwistedSectors

namespace Orbifold

/-- A multiplicity space on which the group acts trivially is all of `Hom(R, V)`.
Catalogue: qt-def-fusion-algebra-of-the-twisted-a0-representations-a-a. -/
lemma multiplicitySpace_eq_top {k H R V : Type*} [Field k] [Group H] [AddCommGroup R]
    [Module k R] [AddCommGroup V] [Module k V] (σ : Representation k H R)
    (ρ : Representation k H V) (h : ∀ n f, Representation.linHom σ ρ n f = f) :
    Representation.multiplicitySpace σ ρ = ⊤ :=
  eq_top_iff.2 fun f _ => (Representation.mem_invariants _ f).2 fun n => h n f

/-- Characterisation (eq. (5.36)): with trivial one-dimensional labels and trivial phases each
orbit `I^(i)` carries exactly one coupling, so the fusion coefficient is the class-algebra
coefficient `N_ABC`.
Catalogue: qt-def-fusion-algebra-of-the-twisted-a0-representations-a-a. -/
theorem fusionCoeff_trivial {k G : Type*} [Field k] [Group G] [Finite G]
    (A B C : ConjClasses G) :
    fusionCoeff A B C (fun _ => Representation.trivial k _ k)
      (fun _ => Representation.trivial k _ k) (fun _ => Representation.trivial k _ k)
      (fun _ _ => 1) = ConjClasses.interactionCount A B C := by
  calc _ = ∑ᶠ _ : MulAction.orbitRel.Quotient (ConjAct G) (ConjClasses.interactionSet A B C),
        1 := finsum_congr fun i => by
          rw [multiplicitySpace_eq_top _ _ fun n f => LinearMap.ext_ring (by
              change map LinearMap.id LinearMap.id (f (((1 : kˣ) : k) • (1 : k))) = f 1
              rw [map_id, Units.val_one, one_smul, LinearMap.id_apply]), finrank_top,
            Module.finrank_linearMap, Module.finrank_tensorProduct, finrank_self]
    _ = _ := by
      have := Fintype.ofFinite
        (MulAction.orbitRel.Quotient (ConjAct G) (ConjClasses.interactionSet A B C))
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ConjClasses.interactionCount, Nat.card_eq_fintype_card]

/-- The phase `ε^(i)(n) = n` of `(ZMod 7)ˣ` on every `N^(i)`.
Catalogue: qt-def-fusion-algebra-of-the-twisted-a0-representations-a-a. -/
def unitsPhase (g₁ g₂ : (ZMod 7)ˣ) :
    ↥(Subgroup.centralizer ({g₁} : Set (ZMod 7)ˣ) ⊓ Subgroup.centralizer {g₂}) →* (ZMod 7)ˣ :=
  Subgroup.subtype _

/-- Test (the phases matter): for `(ZMod 7)ˣ`, untwisted sectors and trivial labels, the phase
`ε^(i)(n) = n` leaves no twisted invariant tensor (`-1` acts by `-1`), while with `ε^(i) = 1` there
is a coupling.
Catalogue: qt-def-fusion-algebra-of-the-twisted-a0-representations-a-a. -/
theorem fusionCoeff_unitsPhase :
    fusionCoeff (ConjClasses.mk (1 : (ZMod 7)ˣ)) (ConjClasses.mk 1) (ConjClasses.mk 1)
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7))
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7))
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7)) unitsPhase = 0 ∧
      0 < fusionCoeff (ConjClasses.mk (1 : (ZMod 7)ˣ)) (ConjClasses.mk 1) (ConjClasses.mk 1)
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7))
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7))
        (fun _ => Representation.trivial (ZMod 7) _ (ZMod 7)) fun _ _ => 1 := by
  refine ⟨(finsum_congr fun i => ?_).trans finsum_zero, ?_⟩
  · have hbot : ∀ S : Submodule (ZMod 7) (ZMod 7 →ₗ[ZMod 7] ZMod 7 ⊗[ZMod 7] ZMod 7),
        S ≤ ⊥ → finrank (ZMod 7) S = 0 := fun S hS => by rw [le_bot_iff.1 hS, finrank_bot]
    refine hbot _ fun f hf => (Submodule.mem_bot _).2 ?_
    have hm : (-1 : (ZMod 7)ˣ) ∈ Subgroup.centralizer ({i.out.1.1} : Set (ZMod 7)ˣ) ⊓
        Subgroup.centralizer {i.out.1.2.1} :=
      Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _),
        Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)⟩
    have h := LinearMap.congr_fun ((Representation.mem_invariants _ f).1 hf ⟨-1, hm⟩) 1
    change TensorProduct.map LinearMap.id LinearMap.id
      (f ((((-1 : (ZMod 7)ˣ)⁻¹ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) = f 1 at h
    rw [TensorProduct.map_id, LinearMap.id_apply, inv_neg, inv_one, Units.val_neg, Units.val_one,
      neg_smul, one_smul, map_neg, neg_eq_iff_add_eq_zero, ← two_smul (ZMod 7)] at h
    refine LinearMap.ext_ring ?_
    calc f 1 = ((4 : ZMod 7) * 2) • f 1 := by rw [(by decide : (4 : ZMod 7) * 2 = 1), one_smul]
      _ = 0 := by rw [mul_smul, h, smul_zero]
  · rw [fusionCoeff_trivial]
    have : Nonempty (MulAction.orbitRel.Quotient (ConjAct (ZMod 7)ˣ)
        (ConjClasses.interactionSet (ConjClasses.mk (1 : (ZMod 7)ˣ)) (ConjClasses.mk 1)
          (ConjClasses.mk 1))) :=
      ⟨Quotient.mk'' ⟨(1, 1, 1), rfl, rfl, rfl, mul_one 1⟩⟩
    exact Nat.card_pos

end Orbifold

namespace Orbifold.DiscreteTorsion

variable {G k : Type*} [Group G] [Field k]

/-- Characterisation: the untwisted sector carries no phase, `t(1, h) = 1` (the vacuum is
invariant), as a consequence of (5.14) and (5.16).
Catalogue: qt-def-discrete-torsion. -/
theorem t_one_left (T : DiscreteTorsion G k) (h : G) : T.t 1 h = 1 := by
  have h1 : T.t h⁻¹ 1 = 1 := by
    have := T.map_mul h⁻¹ 1 1 (Commute.one_right _) (Commute.one_right _)
    rw [mul_one] at this
    simpa only [left_eq_mul] using this
  rw [T.symm h 1 (Commute.one_right h), h1]

/-- `H²(Bℤ₂, U(1)) = 0`, so every discrete torsion of `ℤ₂ = ℤˣ` is trivial.
Catalogue: qt-def-discrete-torsion. -/
theorem eq_one_of_units_int (T : DiscreteTorsion ℤˣ k) (g h : ℤˣ) : T.t g h = 1 := by
  have h1 : ∀ a : ℤˣ, T.t a 1 = 1 := fun a => by
    have := T.map_mul a 1 1 (Commute.one_right _) (Commute.one_right _)
    rw [mul_one] at this
    simpa only [left_eq_mul] using this
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
  · exact h1 1
  · rw [T.symm (-1) 1 (Commute.one_right _)]; exact h1 _
  · exact h1 (-1)
  · exact T.diag (-1)

/-- The sign `(-1)^a ∈ ℂˣ` of `a ∈ ℤ₂`.
Catalogue: qt-def-discrete-torsion. -/
def z2Sign (a : ZMod 2) : ℂˣ := if a = 0 then 1 else -1

/-- `z2Sign` is a character of `ℤ₂`.
Catalogue: qt-def-discrete-torsion. -/
lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [z2Sign, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- The alternating form `ω(g, h) = g₁ h₂ - g₂ h₁` on `ℤ₂ × ℤ₂`.
Catalogue: qt-def-discrete-torsion. -/
def z2Form (g h : Multiplicative (ZMod 2 × ZMod 2)) : ZMod 2 :=
  g.toAdd.1 * h.toAdd.2 - g.toAdd.2 * h.toAdd.1

/-- `ω` is bilinear, `ω(h, g) = ω(g⁻¹, h)` and `ω(g, g) = 0`.
Catalogue: qt-def-discrete-torsion. -/
lemma z2Form_mul : ∀ g h₁ h₂ : Multiplicative (ZMod 2 × ZMod 2),
    z2Form g (h₁ * h₂) = z2Form g h₁ + z2Form g h₂ := by decide

/-- See `z2Form_mul`.
Catalogue: qt-def-discrete-torsion. -/
lemma z2Form_symm : ∀ g h : Multiplicative (ZMod 2 × ZMod 2), z2Form h g = z2Form g⁻¹ h := by
  decide

/-- See `z2Form_mul`.
Catalogue: qt-def-discrete-torsion. -/
lemma z2Form_self : ∀ g : Multiplicative (ZMod 2 × ZMod 2), z2Form g g = 0 := by decide

/-- The phase of the cocycle `(-1)^{g₁ h₂}` is `(-1)^{g₁ h₂ - g₂ h₁}`.
Catalogue: qt-def-discrete-torsion. -/
lemma z2Sign_form (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    z2Sign (z2Form g h) =
      z2Sign (g.toAdd.1 * h.toAdd.2) / z2Sign (h.toAdd.1 * g.toAdd.2) := by
  rw [eq_div_iff_mul_eq', ← z2Sign_add]
  congr 1
  simp only [z2Form]
  ring

/-- Vafa's discrete torsion of `ℤ₂ × ℤ₂`, `t(g, h) = (-1)^{g₁ h₂ - g₂ h₁}`, the generator of
`H²(B(ℤ₂ × ℤ₂), U(1)) = ℤ₂`. It comes from the cocycle `c(g, h) = (-1)^{g₁ h₂}`.
Catalogue: qt-def-discrete-torsion. -/
def vafaZ2Z2 : DiscreteTorsion (Multiplicative (ZMod 2 × ZMod 2)) ℂ where
  t g h := z2Sign (z2Form g h)
  exists_isMulCocycle₂ := ⟨fun p => z2Sign (p.1.toAdd.1 * p.2.toAdd.2), fun g h l => by
      change z2Sign ((g * h).toAdd.1 * l.toAdd.2) * z2Sign (g.toAdd.1 * h.toAdd.2) =
        z2Sign (h.toAdd.1 * l.toAdd.2) * z2Sign (g.toAdd.1 * (h * l).toAdd.2)
      rw [← z2Sign_add, ← z2Sign_add]
      congr 1
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
      ring, fun g h _ => z2Sign_form g h⟩
  eq_one g h hgh := absurd (Commute.all g h) hgh

/-- Vafa's torsion is not trivial: `t(a, b) = -1` for the two generators `a, b` of `ℤ₂ × ℤ₂`.
Catalogue: qt-def-discrete-torsion. -/
theorem vafaZ2Z2_t_ne_one :
    vafaZ2Z2.t (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = -1 := by
  have h : z2Form (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) = 1 := by decide
  exact (congrArg z2Sign h).trans (if_neg one_ne_zero)

end Orbifold.DiscreteTorsion

namespace ComplementaryLemmas.DiscreteTorsion

open Orbifold

variable {G k : Type*} [Group G] [Field k]

/-- The phase does not change when both elements are conjugated by the same element. -/
theorem t_conj (T : DiscreteTorsion G k) (x g h : G) :
    T.t (x * g * x⁻¹) (x * h * x⁻¹) = T.t g h := by
  by_cases hgh : Commute g h
  · obtain ⟨c, hc, ht⟩ := T.exists_isMulCocycle₂
    rw [ht _ _ ((Commute.conj_iff x).2 hgh), ht g h hgh]
    exact div_swap_conj (c := fun a b => c (a, b)) hc hgh x
  · rw [T.eq_one _ _ hgh, T.eq_one _ _ (mt (Commute.conj_iff x).1 hgh)]

/-- The phase of a pair whose second element has finite order is a root of unity. -/
theorem t_pow_orderOf (T : DiscreteTorsion G k) (g h : G) : T.t g h ^ orderOf h = 1 := by
  by_cases hgh : Commute g h
  · have h1 : T.t g 1 = 1 := by
      simpa only [mul_one, left_eq_mul] using T.map_mul g 1 1 (.one_right g) (.one_right g)
    have key : ∀ n : ℕ, T.t g (h ^ n) = T.t g h ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, h1]
      | succ n ih => rw [pow_succ, T.map_mul g _ _ (hgh.pow_right n) hgh, ih, pow_succ]
    rw [← key, pow_orderOf_eq_one, h1]
  · rw [T.eq_one _ _ hgh, one_pow]

/-- For a finite group and `k = ℂ` the phases have absolute value one, as in the source. -/
theorem norm_t_eq_one [Finite G] (T : DiscreteTorsion G ℂ) (g h : G) : ‖(T.t g h : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := orderOf h) ?_ (orderOf_pos h).ne'
  rw [← Units.val_pow_eq_pow_val, t_pow_orderOf, Units.val_one]

open Classical in
/-- Every 2-cocycle `c` of `G` with values in `kˣ` gives a discrete torsion. -/
noncomputable def ofCocycle (c : G → G → kˣ)
    (hc : ∀ g h l, c (g * h) l * c g h = c h l * c g (h * l)) : DiscreteTorsion G k where
  t g h := if Commute g h then c g h / c h g else 1
  exists_isMulCocycle₂ := ⟨fun p => c p.1 p.2, hc, fun _ _ hgh => if_pos hgh⟩
  eq_one _ _ hgh := if_neg hgh

/-- The bicharacter of the group `{1, -1}` with values `±1`. -/
def signPair (a b : ℤˣ) : ℂˣ := if a = 1 then 1 else Units.map (Int.castRingHom ℂ) b

/-- `signPair` is multiplicative in the first variable. -/
lemma signPair_mul_left (a a' b : ℤˣ) : signPair (a * a') b = signPair a b * signPair a' b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or a' with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp [signPair]

/-- `signPair` is multiplicative in the second variable. -/
lemma signPair_mul_right (a b b' : ℤˣ) : signPair a (b * b') = signPair a b * signPair a b' := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [signPair]

/-- The discrete torsion of the group `S₃ × S₃`, which is not commutative: it comes from the cocycle
that is `-1` at `(g, h)` if the first component of `g` and the second one of `h` are odd. -/
noncomputable def permTorsion :
    DiscreteTorsion (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ℂ :=
  ofCocycle (fun g h => signPair g.1.sign h.2.sign) fun g h l => by
    rw [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, signPair_mul_left,
      signPair_mul_right]
    ac_rfl

/-- Two transpositions in different factors of `S₃ × S₃` commute and have the phase `-1`. -/
theorem permTorsion_t :
    permTorsion.t (Equiv.swap 0 1, 1) (1, Equiv.swap 0 1) = -1 := by
  have h : Commute ((Equiv.swap 0 1, 1) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))
      (1, Equiv.swap 0 1) := Prod.ext (by simp) (by simp)
  have h0 : (0 : Fin 3) ≠ 1 := by decide
  refine (if_pos h).trans ?_
  simp [signPair, Equiv.Perm.sign_swap h0, Units.ext_iff]

/-- The laws `map_mul`, `symm`, `diag` and `eq_one` alone do not make phases a discrete torsion:
there is a finite group with phases that obey them and come from no cocycle. -/
theorem exists_phase_ne_t : ∃ (G : Type) (_ : Group G) (_ : Finite G) (t : G → G → ℂˣ),
    (∀ g h₁ h₂, Commute g h₁ → Commute g h₂ → t g (h₁ * h₂) = t g h₁ * t g h₂) ∧
      (∀ g h, Commute g h → t h g = t g⁻¹ h) ∧ (∀ g, t g g = 1) ∧
        (∀ g h, ¬ Commute g h → t g h = 1) ∧ ∀ T : DiscreteTorsion G ℂ, T.t ≠ t := by
  have hζ := Complex.isPrimitiveRoot_exp 3 three_ne_zero
  obtain ⟨G, _, _, t, h₁, h₂, h₃, h₄, x, g, h, -, hne⟩ := exists_phase_not_conj_invariant
    (M := ℂˣ) (ζ := (hζ.isUnit three_ne_zero).unit) (Units.ext hζ.pow_eq_one)
    fun h => hζ.ne_one (by norm_num) (congrArg Units.val h)
  exact ⟨G, _, ‹_›, t, h₁, h₂, h₃, h₄, fun T hT => hne (hT ▸ t_conj T x g h)⟩

end ComplementaryLemmas.DiscreteTorsion

namespace Orbifold.IsHolomorphicSquareRoot

/-- `z ↦ z` is a holomorphic square root of `|z|²` on `ℂ`.
Catalogue: qt-con-chiral-twisted-sector-as-a-holomorphic-square-root-of-z-g-i. -/
theorem id_normSq : IsHolomorphicSquareRoot Set.univ (fun z : ℂ => ‖z‖ ^ 2) id :=
  ⟨isOpen_univ, differentiableOn_id, fun _ _ => rfl⟩

/-- Characterisation: a holomorphic square root is continuous (it is not just any phase choice).
Catalogue: qt-con-chiral-twisted-sector-as-a-holomorphic-square-root-of-z-g-i. -/
theorem continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {Z : E → ℝ} {F : E → ℂ} (h : IsHolomorphicSquareRoot U Z F) : ContinuousOn F U :=
  h.2.1.continuousOn

/-- Non-instance: a negative partition function has no holomorphic square root.
Catalogue: qt-con-chiral-twisted-sector-as-a-holomorphic-square-root-of-z-g-i. -/
theorem not_neg_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hU : U.Nonempty) (F : E → ℂ) : ¬ IsHolomorphicSquareRoot U (fun _ => -1) F := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := hU
  have h' : (-1 : ℝ) = ‖F x‖ ^ 2 := h x hx
  linarith [sq_nonneg ‖F x‖]

/-- Non-instance (complex-linearity): complex conjugation, although `|z̄|² = |z|²` and `z ↦ z̄` is
real differentiable, is not a holomorphic square root of `|z|²` on `ℂ`.
Catalogue: qt-con-chiral-twisted-sector-as-a-holomorphic-square-root-of-z-g-i. -/
theorem not_conj_normSq :
    ¬ IsHolomorphicSquareRoot Set.univ (fun z : ℂ => ‖z‖ ^ 2) (starRingEnd ℂ) := by
  rintro ⟨-, h, -⟩
  have hd : DifferentiableAt ℂ (starRingEnd ℂ) 0 := h.differentiableAt Filter.univ_mem
  have hL := (HasFDerivAt.restrictScalars ℝ hd.hasFDerivAt).unique
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hL
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hL
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_one] at hI h1
  have hlin := (fderiv ℂ (starRingEnd ℂ) 0).map_smul Complex.I 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, hI, h1, mul_one] at hlin
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hlin
  simp only [mul_eq_zero, two_ne_zero, Complex.I_ne_zero, or_self] at h2

end Orbifold.IsHolomorphicSquareRoot

namespace Orbifold

/-- Characterisation: genus-one twist data are exactly the commuting pairs `[g, h] = 1`.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
theorem mem_monodromyData_one {G : Type*} [Group G] (t : Fin 1 → G × G) :
    t ∈ monodromyData G 1 ↔ Commute (t 0).1 (t 0).2 := by
  change (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1 ↔ _
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    commutatorElement_eq_one_iff_commute]

/-- Genus-two twist data in `S₃` whose first pair does not commute.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
def s3Twist : Fin 2 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
  ![(Equiv.swap 0 1, Equiv.swap 0 2), (Equiv.swap 0 2, Equiv.swap 0 1)]

/-- `s3Twist` satisfies `⁅g₁, h₁⁆ ⁅g₂, h₂⁆ = 1`.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
lemma s3Twist_prod : (List.ofFn fun i => ⁅(s3Twist i).1, (s3Twist i).2⁆).prod = 1 := by decide

/-- At genus two the constraint is on the product only: a pair need not commute.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
theorem exists_monodromyData_two_not_commute :
    ∃ t ∈ monodromyData (Equiv.Perm (Fin 3)) 2, ¬ Commute (t 0).1 (t 0).2 :=
  ⟨s3Twist, s3Twist_prod, fun h => absurd h.eq (by decide)⟩

/-- The genus-one surface group is abelian on its generators: `a b = b a`.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
theorem surfaceGroup_one_commute :
    Commute (PresentedGroup.of (Sum.inl 0) : SurfaceGroup 1) (PresentedGroup.of (Sum.inr 0)) := by
  rw [← commutatorElement_eq_one_iff_commute]
  have hr : (List.ofFn fun i : Fin 1 => ⁅FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inl i),
      FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inr i)⁆).prod =
        ⁅FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inl 0),
          FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inr 0)⁆ := by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have h : (PresentedGroup.mk _ ⁅FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inl 0),
      FreeGroup.of (α := Fin 1 ⊕ Fin 1) (.inr 0)⁆ : SurfaceGroup 1) = 1 :=
    (congrArg (PresentedGroup.mk _) hr.symm).trans (PresentedGroup.one_of_mem (Set.mem_singleton _))
  rw [map_commutatorElement] at h
  exact h

/-- Non-instance: the genus-two surface group is not abelian; `a₁, b₁` map to non-commuting
transpositions under the monodromy of `s3Twist`.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
theorem not_surfaceGroup_two_commute :
    ¬ Commute (PresentedGroup.of (Sum.inl 0) : SurfaceGroup 2) (PresentedGroup.of (Sum.inr 0)) :=
  fun h => by
    have h' := (h.map (monodromyRep s3Twist s3Twist_prod)).eq
    rw [monodromyRep, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h'
    exact absurd h' (by decide)

/-- Conjugate twist data define the same flat bundle: `((0 1), 1) ∼ ((0 2), 1)` in `S₃`.
Catalogue: qt-con-monodromy-representation-of-1-g-into-a-finite-group-g-flat-g. -/
theorem flatBundle_conj :
    (Quotient.mk'' ⟨![(Equiv.swap 0 1, 1)], by change (List.ofFn _).prod = 1; decide⟩ :
      FlatBundle (Equiv.Perm (Fin 3)) 1) =
    Quotient.mk'' ⟨![(Equiv.swap 0 2, 1)], by change (List.ofFn _).prod = 1; decide⟩ :=
  Quotient.sound' ⟨ConjAct.toConjAct (Equiv.swap 1 2), Subtype.ext (by decide)⟩

/-- The integral lattice `ℤ ⊆ ℝ`.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
abbrev intLattice : Submodule ℤ ℝ := Submodule.span ℤ {1}

/-- `ℤ` is integral.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
lemma intLattice_integral : ∀ p ∈ intLattice, ∀ q ∈ intLattice, ∃ n : ℤ, inner ℝ p q = n := by
  intro p hp q hq
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hp
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hq
  exact ⟨b * a, by
    simp only [zsmul_eq_mul, mul_one, RCLike.inner_apply, map_intCast, Int.cast_mul]⟩

/-- In the shift orbifold of `ℤ` by `(⅓ℤ)/ℤ`, the shift `α = ⅓` acts on `|p = 1⟩` by
`e^{2πi/3}`, i.e. the phase `⅓ mod 1` (not `-⅓`).
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
theorem shiftPhase_third :
    shiftPhase (Submodule.span ℤ {(1 / 3 : ℝ)}) intLattice_integral
      (Submodule.Quotient.mk ⟨1 / 3, Submodule.mem_span_singleton_self _⟩)
      ⟨1, Submodule.mem_span_singleton_self _⟩ = ((1 / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  change ((inner ℝ (1 / 3 : ℝ) (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = _
  simp only [one_div, RCLike.inner_apply, map_inv₀, conj_trivial, one_mul]

/-- Characterisation: the self-dual `ℤ ⊆ ℝ` detects every shift of `(⅓ℤ)/ℤ`; the phase of `α` is
trivial on all momenta only for `α = 0` (the action of `Λ'/Λ` is faithful).
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
theorem shiftPhase_third_eq_zero_iff (α : Submodule.span ℤ {(1 / 3 : ℝ)} ⧸
      intLattice.comap (Submodule.span ℤ {(1 / 3 : ℝ)}).subtype) :
    shiftPhase _ intLattice_integral α = 0 ↔ α = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  induction α using Submodule.Quotient.induction_on with | _ x => ?_
  have h1 := congrFun h ⟨1, Submodule.mem_span_singleton_self _⟩
  change ((inner ℝ (x : ℝ) (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 at h1
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨n, ?_⟩)
  rw [Submodule.coe_subtype, hn]
  simp only [RCLike.inner_apply, conj_trivial, one_mul]

end Orbifold

namespace EvenSelfDualLattice

/-- The unit vector of `ℝ¹`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
abbrev e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- `‖e₀‖ = 1`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma norm_e₀ : ‖e₀‖ = 1 := by simp only [e₀, PiLp.norm_single, norm_one]

/-- Agreement: `selfDual`, stated with Mathlib's `dualSubmodule`, is the source's
`x ∈ Λ ↔ x·p ∈ ℤ ∀ p ∈ Λ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem mem_carrier_iff {d : ℕ} (Λ : EvenSelfDualLattice d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Λ.carrier ↔ ∀ p ∈ Λ.carrier, ∃ n : ℤ, inner ℝ x p = n := by
  have h : x ∈ Λ.carrier ↔
      x ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) Λ.carrier := by
    rw [Λ.selfDual]
  rw [h, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [innerₗ_apply_apply, Submodule.mem_one, algebraMap_int_eq, eq_intCast, eq_comm]

/-- Non-instance: `ℤ ⊆ ℝ¹` is self-dual but odd (`1² = 1`), so it is not an even self-dual lattice.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem not_int : ¬ ∃ Λ : EvenSelfDualLattice 1, Λ.carrier = Submodule.span ℤ {e₀} := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨n, hn⟩ := Λ.even e₀ (hΛ ▸ Submodule.mem_span_singleton_self _)
  rw [norm_e₀] at hn
  have : (1 : ℤ) = 2 * n := by exact_mod_cast (one_pow 2).symm.trans hn
  omega

/-- Non-instance: `2ℤ ⊆ ℝ¹` is even but not self-dual (`½` pairs integrally with it).
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem not_two_int : ¬ ∃ Λ : EvenSelfDualLattice 1,
    Λ.carrier = Submodule.span ℤ {(2 : ℝ) • e₀} := by
  rintro ⟨Λ, hΛ⟩
  have hi : ∀ (a : ℤ) (r : ℝ), inner ℝ (r • e₀) (a • (2 : ℝ) • e₀) = r * (a * 2) := fun a r => by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e₀]
    ring
  have hx : (1 / 2 : ℝ) • e₀ ∈ Λ.carrier := by
    refine (mem_carrier_iff Λ _).2 fun p hp => ?_
    rw [hΛ, Submodule.mem_span_singleton] at hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a, by rw [hi]; ring⟩
  rw [hΛ, Submodule.mem_span_singleton] at hx
  obtain ⟨a, ha⟩ := hx
  have h := congrArg (inner ℝ ((1 : ℝ) • e₀)) ha
  rw [hi, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e₀] at h
  have : (4 * a : ℝ) = 1 := by linarith
  have : (4 * a : ℤ) = 1 := by exact_mod_cast this
  omega

variable {d : ℕ} (Λ : EvenSelfDualLattice d)

/-- Characterisation: the oscillator `α^μ_{-1}|0⟩` has conformal weight `1`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem conformalWeight_oscillator (μ : Fin d) :
    Λ.conformalWeight 0 (Finsupp.single (μ, 0) 1) = 1 := by
  simp only [conformalWeight, ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, zero_add, mul_zero, Finsupp.sum_single_index, mul_one,
    Nat.cast_one]

/-- Characterisation: all conformal weights are integers (the theory is holomorphic), because
`Λ` is even.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem conformalWeight_integral (p : Λ.carrier) (m : Fin d × ℕ →₀ ℕ) :
    ∃ n : ℤ, Λ.conformalWeight p m = n := by
  obtain ⟨n, hn⟩ := Λ.even p p.2
  exact ⟨n + (m.sum fun x j => (x.2 + 1) * j : ℕ), by rw [conformalWeight, hn]; push_cast; ring⟩

/-- Characterisation: `L₀` acts on the basis state `(∏ α^μ_{-(n+1)}^{m(μ,n)}) e^p` by its conformal
weight `p²/2 + Σ (n+1) m(μ, n)`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma L₀_single_monomial (p : Λ.carrier) (m : Fin d × ℕ →₀ ℕ) :
    Λ.L₀ (Finsupp.single p (MvPolynomial.monomial m (1 : ℂ))) =
      (Λ.conformalWeight p m : ℂ) • Finsupp.single p (MvPolynomial.monomial m (1 : ℂ)) := by
  have h := Basis.constr_basis
    (Finsupp.basis fun _ : Λ.carrier => MvPolynomial.basisMonomials (Fin d × ℕ) ℂ) ℂ
    (fun x => (Λ.conformalWeight x.1 x.2 : ℂ) •
      Finsupp.single x.1 (MvPolynomial.monomial x.2 (1 : ℂ)))
    ⟨p, m⟩
  rwa [Finsupp.coe_basis, MvPolynomial.coe_basisMonomials] at h

/-- Characterisation (Fock factor): the zero-momentum oscillator state `α^μ_{-1} e^0` is an
`L₀`-eigenvector of weight `1`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem L₀_oscillator (μ : Fin d) :
    Λ.L₀ (Finsupp.single 0 (MvPolynomial.X (R := ℂ) (μ, 0))) =
      Finsupp.single 0 (MvPolynomial.X (μ, 0)) := by
  rw [MvPolynomial.X, L₀_single_monomial, conformalWeight_oscillator, Complex.ofReal_one,
    one_smul]

/-- Characterisation (Fock factor): for `d ≥ 1` the zero-momentum states of weight `1` (the
currents `α^μ_{-1} e^0`) are nonzero; with momentum states only, the zero-momentum space would
have weight `0` alone.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem eigenspace_one_inf_zeroMomentum_ne_bot (hd : 0 < d) :
    Λ.L₀.eigenspace 1 ⊓ LinearMap.range (Finsupp.lsingle (R := ℂ) (0 : Λ.carrier)) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨Finsupp.single 0 (MvPolynomial.X (R := ℂ) (⟨0, hd⟩, 0)),
    Submodule.mem_inf.2 ⟨?_, ⟨_, rfl⟩⟩, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, L₀_oscillator, one_smul]
  · exact Finsupp.single_ne_zero.2 (MvPolynomial.X_ne_zero _)

/-- Inhabitant: the zero lattice in `ℝ⁰` is even self-dual (the rank-zero, `c = 0` theory).
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem nonempty_zero : Nonempty (EvenSelfDualLattice 0) := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y => by ext i; exact i.elim0⟩
  exact ⟨{ carrier := ⊤
           isZLattice := ⟨Subsingleton.elim _ _⟩
           even := fun p _ => ⟨0, by rw [Subsingleton.elim p 0, norm_zero]; norm_num⟩
           selfDual := eq_top_iff.2 fun x _ y _ => by
             rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
             exact zero_mem _ }⟩

/-- The integral form `⟨p, q⟩ = p·q` on `Λ`: Mathlib's pairing `Λ* → Hom(Λ, ℤ)` on `Λ* = Λ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def intForm : LinearMap.BilinForm ℤ Λ.carrier :=
  (LinearMap.BilinForm.dualSubmoduleToDual (innerₗ _) Λ.carrier).comp
    (LinearEquiv.ofEq _ _ Λ.selfDual.symm).toLinearMap

/-- `⟨p, q⟩ = p·q`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma intForm_apply (p q : Λ.carrier) :
    (Λ.intForm p q : ℝ) = inner ℝ (p : EuclideanSpace ℝ (Fin d)) q := by
  have h := LinearMap.BilinForm.dualSubmoduleParing_spec (innerₗ (EuclideanSpace ℝ (Fin d)))
    ⟨(p : EuclideanSpace ℝ (Fin d)), Λ.selfDual.symm ▸ p.2⟩ q
  rwa [algebraMap_int_eq, eq_intCast, innerₗ_apply_apply] at h

/-- Agreement (ht-def-even-unimodular-lattice): `Λ` with the restricted inner product is a positive
definite even unimodular lattice in the sense of `LinearMap.BilinForm.IsPosDefEvenUnimodular`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem isPosDefEvenUnimodular_intForm : Λ.intForm.IsPosDefEvenUnimodular := by
  have := Λ.discrete
  have := Λ.isZLattice
  have hB : (innerₗ (EuclideanSpace ℝ (Fin d))).Nondegenerate :=
    ⟨fun x hx => inner_self_eq_zero.1 (hx x), fun y hy => inner_self_eq_zero.1 (hy y)⟩
  refine ⟨ZLattice.module_finite ℝ Λ.carrier, ZLattice.module_free ℝ Λ.carrier,
    ⟨fun p q => Int.cast_injective (α := ℝ) ?_⟩, fun p hp => ?_, fun p => ?_, ?_, ?_⟩
  · rw [RingHom.id_apply, intForm_apply, intForm_apply, real_inner_comm]
  · have h : (0 : ℝ) < Λ.intForm p p := by
      rw [intForm_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 fun h0 => hp (Subtype.ext h0)) 2
    exact_mod_cast h
  · obtain ⟨n, hn⟩ := Λ.even p p.2
    refine ⟨n, Int.cast_injective (α := ℝ) ?_⟩
    rw [intForm_apply, real_inner_self_eq_norm_sq, hn]
    push_cast
    ring
  · exact (LinearMap.BilinForm.dualSubmoduleToDual_injective _ hB _
      Λ.isZLattice.span_top).comp (LinearEquiv.injective _)
  · intro f
    let b := Module.Free.chooseBasis ℤ Λ.carrier
    let b' := b.ofZLatticeBasis ℝ Λ.carrier
    let x := ∑ i, f (b i) • LinearMap.BilinForm.dualBasis (innerₗ _) hB b' i
    have hx : x ∈ Λ.carrier := by
      rw [← Λ.selfDual, ← b.ofZLatticeBasis_span ℝ,
        LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨⟨x, hx⟩, b.ext fun j => Int.cast_injective (α := ℝ) ?_⟩
    have hj : ∀ i, inner ℝ (LinearMap.BilinForm.dualBasis (innerₗ _) hB b' i)
        (b j : EuclideanSpace ℝ (Fin d)) = if j = i then 1 else 0 := fun i => by
      rw [← b.ofZLatticeBasis_apply ℝ Λ.carrier j, ← innerₗ_apply_apply,
        LinearMap.BilinForm.apply_dualBasis_left]
    rw [intForm_apply]
    simp only [x, sum_inner, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hj, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The `E₈` condition on `x ∈ ℝ⁸` in terms of `m = 2x`: integral, of common parity, `4 ∣ Σ mᵢ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def IsE8 (x : EuclideanSpace ℝ (Fin 8)) : Prop :=
  ∃ m : Fin 8 → ℤ, (∀ i, 2 * x i = m i) ∧ (∀ i j, Even (m i - m j)) ∧ 4 ∣ ∑ i, m i

/-- The `E₈` lattice as a `ℤ`-submodule of `ℝ⁸`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def e8Carrier : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) where
  carrier := {x | IsE8 x}
  zero_mem' := ⟨0, fun i => by simp, fun i j => by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, he, hs⟩ ⟨n, hn, he', hs'⟩
    refine ⟨m + n, fun i => ?_, fun i j => ?_, ?_⟩
    · simp only [PiLp.add_apply, Pi.add_apply, Int.cast_add, mul_add, hm, hn]
    · rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact (he i j).add (he' i j)
    · simpa only [Pi.add_apply, Finset.sum_add_distrib] using dvd_add hs hs'
  smul_mem' := by
    rintro c x ⟨m, hm, he, hs⟩
    refine ⟨c • m, fun i => ?_, fun i j => ?_, ?_⟩
    · simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_mul, ← hm]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact (he i j).mul_left c
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hs c

/-- Membership in `e8Carrier`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma mem_e8Carrier {x : EuclideanSpace ℝ (Fin 8)} : x ∈ e8Carrier ↔ IsE8 x := Iff.rfl

/-- `4 ⟨x, y⟩ = Σ mᵢ nᵢ` for `m = 2x`, `n = 2y`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma four_inner (x y : EuclideanSpace ℝ (Fin 8)) (m n : Fin 8 → ℤ) (hm : ∀ i, 2 * x i = m i)
    (hn : ∀ i, 2 * y i = n i) : 4 * inner ℝ x y = ((∑ i, m i * n i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, ← hm, ← hn, RCLike.inner_apply, conj_trivial]
  ring

/-- Writing `mᵢ = m₀ + 2aᵢ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma exists_half_diff (m : Fin 8 → ℤ) (he : ∀ i j, Even (m i - m j)) :
    ∃ a : Fin 8 → ℤ, ∀ i, m i = m 0 + 2 * a i := by
  choose a ha using fun i => he i 0
  exact ⟨a, fun i => by linear_combination ha i⟩

/-- `E₈` is integral: `4 ∣ Σ mᵢ nᵢ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma four_dvd_sum_mul (m n : Fin 8 → ℤ) (he : ∀ i j, Even (m i - m j)) (hs : 4 ∣ ∑ i, m i)
    (he' : ∀ i j, Even (n i - n j)) (hs' : 4 ∣ ∑ i, n i) : 4 ∣ ∑ i, m i * n i := by
  obtain ⟨a, ha⟩ := exists_half_diff m he
  obtain ⟨b, hb⟩ := exists_half_diff n he'
  have h : ∑ i, m i * n i =
      ∑ i, (4 * (a i * b i) + m 0 * n i + n 0 * m i - m 0 * n 0) :=
    Finset.sum_congr rfl fun i _ => by rw [ha i, hb i]; ring
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine dvd_sub (dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs' _))
    (dvd_mul_of_dvd_right hs _)) ⟨2 * (m 0 * n 0), by rw [nsmul_eq_mul]; push_cast; ring⟩

/-- `E₈` is even: `8 ∣ Σ mᵢ²`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma eight_dvd_sum_sq (m : Fin 8 → ℤ) (he : ∀ i j, Even (m i - m j)) (hs : 4 ∣ ∑ i, m i) :
    8 ∣ ∑ i, m i * m i := by
  obtain ⟨a, ha⟩ := exists_half_diff m he
  have hsum : ∑ i, m i = 8 * m 0 + 2 * ∑ i, a i := by
    rw [Finset.sum_congr rfl fun i _ => ha i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨t, ht⟩ : 2 ∣ ∑ i, a i := by
    obtain ⟨c, hc⟩ := hs
    exact ⟨c - 2 * m 0, by linarith⟩
  obtain ⟨u, hu⟩ : 2 ∣ ∑ i, a i * (a i - 1) :=
    Finset.dvd_sum fun i _ => even_iff_two_dvd.1 (Int.even_mul_pred_self (a i))
  have h : ∑ i, m i * m i =
      ∑ i, (m 0 * m 0 + 4 * m 0 * a i + 4 * a i + 4 * (a i * (a i - 1))) :=
    Finset.sum_congr rfl fun i _ => by rw [ha i]; ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ht,
    hu, nsmul_eq_mul]
  exact ⟨m 0 * m 0 + m 0 * t + t + u, by push_cast; ring⟩

/-- Entries `2 fₖ` have even differences.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma even_two_mul_sub (f : Fin 8 → ℤ) (k l : Fin 8) :
    Even ((fun k => 2 * f k) k - (fun k => 2 * f k) l) :=
  ⟨f k - f l, by ring⟩

/-- The `E₈` test vectors `eᵢ - eⱼ`, `2eᵢ` and `(½, …, ½)`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma sub_single_mem (i j : Fin 8) :
    EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 ∈ e8Carrier := by
  refine ⟨fun k => 2 * ((Pi.single i 1 : Fin 8 → ℤ) k - (Pi.single j 1 : Fin 8 → ℤ) k),
    fun k => ?_,
    even_two_mul_sub fun k => (Pi.single i 1 : Fin 8 → ℤ) k - (Pi.single j 1 : Fin 8 → ℤ) k,
    ⟨0, ?_⟩⟩
  · simp only [PiLp.sub_apply, PiLp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, sub_self, mul_zero]

/-- See `sub_single_mem`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma single_two_mem (i : Fin 8) : EuclideanSpace.single i (2 : ℝ) ∈ e8Carrier := by
  refine ⟨fun k => 2 * (2 * (Pi.single i 1 : Fin 8 → ℤ) k), fun k => ?_,
    even_two_mul_sub fun k => 2 * (Pi.single i 1 : Fin 8 → ℤ) k, ⟨1, ?_⟩⟩
  · simp only [PiLp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
    norm_num

/-- The vector `(½, …, ½)`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def halfVec : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun _ => 1 / 2

/-- See `sub_single_mem`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma halfVec_mem : halfVec ∈ e8Carrier :=
  ⟨fun _ => 1, fun k => by simp [halfVec], fun k l => by simp, ⟨2, by simp⟩⟩

/-- The lattice `½ℤ⁸`, spanned by the basis `½eᵢ`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def halfBasis : Basis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)) :=
  (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.isUnitSMul (w := fun _ => 1 / 2)
    fun _ => isUnit_iff_ne_zero.2 (by norm_num)

/-- `E₈ ⊆ ½ℤ⁸`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
lemma e8Carrier_le : e8Carrier ≤ Submodule.span ℤ (Set.range halfBasis) := by
  rintro x ⟨m, hm, -, -⟩
  have hx : x = ∑ i, m i • halfBasis i := by
    ext k
    simp [halfBasis, Basis.isUnitSMul_apply, Pi.single_apply]
    linarith [hm k]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `E₈` is discrete, as a subgroup of `½ℤ⁸`.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
instance e8Carrier_discrete : DiscreteTopology e8Carrier :=
  DiscreteTopology.of_continuous_injective (f := Submodule.inclusion e8Carrier_le)
    (continuous_subtype_val.subtype_mk _) (Submodule.inclusion_injective _)

/-- Inhabitant: the `E₈` lattice `D₈⁺ ⊆ ℝ⁸`, the even self-dual lattice of rank `8` of the
holomorphic `E₈` level-one theory.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
def e8 : EvenSelfDualLattice 8 where
  carrier := e8Carrier
  isZLattice := ⟨by
    refine eq_top_iff.2 ((EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.span_eq.symm.le.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    have h : EuclideanSpace.single i (1 : ℝ) = (1 / 2 : ℝ) • EuclideanSpace.single i (2 : ℝ) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (single_two_mem i))⟩
  even := by
    rintro p ⟨m, hm, he, hs⟩
    obtain ⟨c, hc⟩ := eight_dvd_sum_sq m he hs
    refine ⟨c, ?_⟩
    have h := four_inner p p m m hm hm
    rw [real_inner_self_eq_norm_sq, hc] at h
    push_cast at h
    linarith
  selfDual := by
    refine le_antisymm (fun x hx => ?_) (fun x ⟨m, hm, he, hs⟩ p ⟨n, hn, he', hs'⟩ => ?_)
    · rw [LinearMap.BilinForm.mem_dualSubmodule] at hx
      have hint : ∀ p ∈ e8Carrier, ∃ z : ℤ, inner ℝ x p = z := fun p hp => by
        obtain ⟨z, hz⟩ := Submodule.mem_one.1 (hx p hp)
        exact ⟨z, by rw [← innerₗ_apply_apply, ← hz, algebraMap_int_eq, eq_intCast]⟩
      choose m hm using fun i => hint _ (single_two_mem i)
      have hm' : ∀ i, 2 * x i = m i := fun i => by
        rw [← hm i]
        simp [PiLp.inner_apply, PiLp.single_apply]
      refine ⟨m, hm', fun i j => ?_, ?_⟩
      · obtain ⟨z, hz⟩ := hint _ (sub_single_mem i j)
        refine ⟨z, Int.cast_injective (α := ℝ) ?_⟩
        rw [Int.cast_sub, Int.cast_add, ← hm', ← hm', ← hz, inner_sub_right]
        simp [PiLp.inner_apply, PiLp.single_apply]
        ring
      · obtain ⟨z, hz⟩ := hint _ halfVec_mem
        refine ⟨z, Int.cast_injective (α := ℝ) ?_⟩
        rw [Int.cast_sum, Int.cast_mul, ← hz, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hm', RCLike.inner_apply, conj_trivial]
        simp [halfVec]
        ring
    · obtain ⟨c, hc⟩ := four_dvd_sum_mul m n he hs he' hs'
      refine Submodule.mem_one.2 ⟨c, ?_⟩
      have h := four_inner x p m n hm hn
      rw [hc] at h
      rw [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast]
      push_cast at h ⊢
      linarith

/-- Inhabitant: `EvenSelfDualLattice 8` is nonempty, witnessed by `E₈` (`e8`), the momentum
lattice of the holomorphic `E₈` level-one theory.
Catalogue: qt-def-lattice-vertex-operator-algebra-even-self-dual-lattice-cft. -/
theorem nonempty_eight : Nonempty (EvenSelfDualLattice 8) := ⟨e8⟩

end EvenSelfDualLattice

namespace Orbifold.GradedTwistedSectors

open EvenSelfDualLattice

/-- Basis labels `(g, p, m)`: the state `(∏ α^μ_{-(n+1)}^{m(μ,n)}) e^{p + g e₀}` of `H_g`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
abbrev ShiftLabel : Type := Multiplicative (ZMod 2) × e8Carrier × (Fin 8 × ℕ →₀ ℕ)

/-- The total space `W = ⊕_g H_g`, with basis `ShiftLabel`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
abbrev ShiftSpace : Type := ShiftLabel →₀ ℂ

/-- The momentum `p + g e₀` of a basis state.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def shiftMomentum (i : ShiftLabel) : EuclideanSpace ℝ (Fin 8) :=
  (i.2.1 : EuclideanSpace ℝ (Fin 8)) + ((Multiplicative.toAdd i.1).val : ℝ) •
    EuclideanSpace.single 0 1

/-- The oscillator level `N = Σ (n+1) m(μ, n)`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def level (m : Fin 8 × ℕ →₀ ℕ) : ℕ := m.sum fun x j => (x.2 + 1) * j

/-- The conformal weight `(p + g e₀)²/2 + N` of a basis state.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def shiftWeight (i : ShiftLabel) : ℝ := ‖shiftMomentum i‖ ^ 2 / 2 + level i.2.2

open scoped Classical in
/-- The phase `e^{2πi e₀·(p + g e₀)} = e^{2πi p₀}`: `1` if `p₀ ∈ ℤ`, `-1` if `p₀ ∈ ½ + ℤ`.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
def shiftSign (i : ShiftLabel) : ℂ :=
  if ∃ n : ℤ, (i.2.1 : EuclideanSpace ℝ (Fin 8)) 0 = n then 1 else -1

/-- Pointwise scaling of coefficients.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma pointwise_apply (f : ShiftLabel → ℂ) (v : ShiftSpace) (i : ShiftLabel) :
    (f • v) i = f i * v i := by
  rw [Finsupp.coe_pointwise_smul]; rfl

/-- The operator acting diagonally by `f` on the basis.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def diag (f : ShiftLabel → ℂ) : Module.End ℂ ShiftSpace where
  toFun v := f • v
  map_add' x y := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.add_apply, mul_add]
  map_smul' c v := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- See `diag`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma diag_apply (f : ShiftLabel → ℂ) (v : ShiftSpace) (i : ShiftLabel) :
    diag f v i = f i * v i :=
  pointwise_apply f v i

/-- Diagonal operators commute.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma diag_commute (f f' : ShiftLabel → ℂ) : Commute (diag f) (diag f') :=
  LinearMap.ext fun v => Finsupp.ext fun i => by
    simp only [Module.End.mul_apply, diag_apply]
    ring

/-- Diagonal operators preserve supports.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma diag_mem_supported (f : ShiftLabel → ℂ) {s : Set ShiftLabel} {v : ShiftSpace}
    (hv : v ∈ Finsupp.supported ℂ ℂ s) : diag f v ∈ Finsupp.supported ℂ ℂ s :=
  (Finsupp.mem_supported' ℂ _).2 fun i hi => by
    rw [diag_apply, (Finsupp.mem_supported' ℂ _).1 hv i hi, mul_zero]

/-- An invertible diagonal operator maps `supported s` onto itself.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma map_diag_supported (f : ShiftLabel → ℂ) (hf : ∀ i, f i * f i = 1) (s : Set ShiftLabel) :
    (Finsupp.supported ℂ ℂ s).map (diag f) = Finsupp.supported ℂ ℂ s := by
  refine le_antisymm ?_ fun v hv => ⟨diag f v, diag_mem_supported f hv, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact diag_mem_supported f hv
  · ext i
    rw [diag_apply, diag_apply, ← mul_assoc, hf, one_mul]

/-- The eigenspaces of a diagonal operator.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma eigenspace_diag (f : ShiftLabel → ℂ) (μ : ℂ) :
    (diag f).eigenspace μ = Finsupp.supported ℂ ℂ {i | f i = μ} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Finsupp.mem_supported']
  refine ⟨fun h i hi => ?_, fun h => Finsupp.ext fun i => ?_⟩
  · have hi' := congrArg (· i) h
    simp only [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi'
    exact (mul_eq_mul_right_iff.1 hi').resolve_left hi
  · rw [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : f i = μ
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- `shiftSign² = 1`.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
lemma shiftSign_mul_self (i : ShiftLabel) : shiftSign i * shiftSign i = 1 := by
  unfold shiftSign
  split_ifs <;> norm_num

/-- The phase of `h ∈ ℤ₂` on a basis state.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
def shiftPhaseOf (h : Multiplicative (ZMod 2)) (i : ShiftLabel) : ℂ :=
  shiftSign i ^ (Multiplicative.toAdd h).val

/-- See `shiftPhaseOf`.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
lemma shiftPhaseOf_mul (a b : Multiplicative (ZMod 2)) (i : ShiftLabel) :
    shiftPhaseOf (a * b) i = shiftPhaseOf a i * shiftPhaseOf b i := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · simp [shiftPhaseOf]
  · simp [shiftPhaseOf]
  · simp [shiftPhaseOf]
  · rw [shiftPhaseOf, shiftPhaseOf, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 from rfl, toAdd_ofAdd,
      toAdd_ofAdd, ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, shiftSign_mul_self]

/-- The action of the shift group `ℤ₂` on `W`.
Catalogue: qt-con-shift-orbifold-asymmetric-shift-of-a-lattice-cft. -/
def shiftRep : Representation ℂ (Multiplicative (ZMod 2)) ShiftSpace where
  toFun h := diag (shiftPhaseOf h)
  map_one' := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (shiftPhaseOf 1) v i = v i
    simp [diag_apply, shiftPhaseOf]
  map_mul' a b := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (shiftPhaseOf (a * b)) v i = diag (shiftPhaseOf a) (diag (shiftPhaseOf b) v) i
    rw [diag_apply, diag_apply, diag_apply, shiftPhaseOf_mul, mul_assoc]

/-- The sector `H_g`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def shiftSector (g : Multiplicative (ZMod 2)) : Submodule ℂ ShiftSpace :=
  Finsupp.supported ℂ ℂ {i : ShiftLabel | i.1 = g}

/-- Finitely many `E₈` vectors of bounded norm.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma finite_e8_norm_le (R : ℝ) :
    {p : e8Carrier | ‖(p : EuclideanSpace ℝ (Fin 8))‖ ≤ R}.Finite := by
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      (e8Carrier.toAddSubgroup : Set (EuclideanSpace ℝ (Fin 8)))).Finite := by
    have : DiscreteTopology e8Carrier.toAddSubgroup := (inferInstance : DiscreteTopology e8Carrier)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall AddSubgroup.isClosed_of_discrete
  refine Set.Finite.of_finite_image (hfin.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨mem_closedBall_zero_iff.2 hp, p.2⟩

/-- Finitely many oscillator states of bounded level.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma finite_level_le (K : ℕ) : {m : Fin 8 × ℕ →₀ ℕ | level m ≤ K}.Finite := by
  classical
  let g : Fin 8 × ℕ →₀ ℕ := ∑ x ∈ Finset.univ ×ˢ Finset.range K, Finsupp.single x K
  refine (Set.finite_Icc 0 g).subset fun m hm => ⟨fun _ => Nat.zero_le _, fun x => ?_⟩
  by_cases hx : m x = 0
  · rw [hx]; exact Nat.zero_le _
  have hle : (x.2 + 1) * m x ≤ K := by
    refine le_trans ?_ hm
    exact Finset.single_le_sum (f := fun y => (y.2 + 1) * m y) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hx)
  have hlt : x.2 < K := by
    have := Nat.pos_of_ne_zero hx
    nlinarith
  have hg : g x = K := by
    simp only [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 hlt⟩)]
  rw [hg]
  nlinarith

/-- Finitely many basis states of each weight.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
lemma finite_shiftWeight_eq (μ : ℂ) : {i : ShiftLabel | (shiftWeight i : ℂ) = μ}.Finite := by
  refine ((Set.finite_univ (α := Multiplicative (ZMod 2))).prod ((finite_e8_norm_le
    (2 * μ.re + 2)).prod (finite_level_le ⌊μ.re⌋₊))).subset fun i hi => ?_
  have hr : shiftWeight i = μ.re := by rw [← hi, Complex.ofReal_re]
  have hN : (level i.2.2 : ℝ) ≤ μ.re := by
    rw [← hr, shiftWeight]; nlinarith [sq_nonneg ‖shiftMomentum i‖]
  have hq : ‖shiftMomentum i‖ ^ 2 ≤ 2 * μ.re := by
    rw [← hr, shiftWeight]; nlinarith [(level i.2.2).cast_nonneg (α := ℝ)]
  have hg : ‖((Multiplicative.toAdd i.1).val : ℝ) • EuclideanSpace.single (0 : Fin 8) (1 : ℝ)‖
      ≤ 1 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_natCast]
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt _)
  refine ⟨Set.mem_univ _, ?_, Nat.le_floor hN⟩
  change ‖(i.2.1 : EuclideanSpace ℝ (Fin 8))‖ ≤ 2 * μ.re + 2
  have h1 : (i.2.1 : EuclideanSpace ℝ (Fin 8)) = shiftMomentum i -
      ((Multiplicative.toAdd i.1).val : ℝ) • EuclideanSpace.single 0 1 := by
    rw [shiftMomentum, add_sub_cancel_right]
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  nlinarith [norm_nonneg (shiftMomentum i)]

/-- Inhabitant: the twisted sectors of the `ℤ₂` shift orbifold of the holomorphic `E₈` theory by
`α = e₀` (§5.4, eqs. (5.98)-(5.99)): `H_g` is spanned by the Fock states on momenta `p + g e₀`,
`p ∈ E₈`, with `L₀ = (p + g e₀)²/2 + N`, `c = 8`, and `ℤ₂` acting by the shift phase
`e^{2πi α·q}`.
Catalogue: qt-con-holomorphic-block-of-a-twisted-sector-with-a-group-element-i. -/
def e8ShiftSectors :
    Orbifold.GradedTwistedSectors ℂ (Multiplicative (ZMod 2)) ShiftSpace where
  ρ := shiftRep
  sector := shiftSector
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun g => Finsupp.disjoint_supported_supported
      (s := {i : ShiftLabel | i.1 = g}) (t := {i : ShiftLabel | i.1 ≠ g})
      (Set.disjoint_left.2 fun _ h1 h2 => h2 h1) |>.mono_right
        (iSup₂_le fun j hj => Finsupp.supported_mono fun i (hi : i.1 = j) => by
          rw [Set.mem_ofPred_eq, hi]; exact hj))
    (by
      refine eq_top_iff.2 ?_
      rw [← Finsupp.supported_univ, ← (Set.iUnion_eq_univ_iff (f := fun g :
        Multiplicative (ZMod 2) => {i : ShiftLabel | i.1 = g})).2 fun i => ⟨i.1, rfl⟩,
        Finsupp.supported_iUnion]
      exact le_rfl)
  map_sector g h := by
    rw [mul_inv_cancel_comm]
    exact map_diag_supported _ (fun i => by
      rw [shiftPhaseOf, ← mul_pow, shiftSign_mul_self, one_pow]) _
  L₀ := diag fun i => (shiftWeight i : ℂ)
  c := 8
  commute_L₀ h := diag_commute _ _
  le_comap_L₀ g _ hv := diag_mem_supported _ hv
  finiteDimensional g μ := by
    change FiniteDimensional ℂ ↥(shiftSector g ⊓ (diag fun i => (shiftWeight i : ℂ)).eigenspace μ)
    rw [eigenspace_diag, shiftSector, ← Finsupp.supported_inter]
    have : Finite ↥({i : ShiftLabel | i.1 = g} ∩ {i | (shiftWeight i : ℂ) = μ}) :=
      ((finite_shiftWeight_eq μ).subset Set.inter_subset_right).to_subtype
    exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp _).symm
  iSup_eigenspace g := by
    refine le_antisymm (iSup_le fun _ => inf_le_left) fun v hv => ?_
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem (shiftWeight i : ℂ)
      (Submodule.mem_inf.2 ⟨Finsupp.single_mem_supported ℂ _
        ((Finsupp.mem_supported ℂ v).1 hv hi), ?_⟩)
    change _ ∈ (diag fun i => (shiftWeight i : ℂ)).eigenspace _
    rw [eigenspace_diag]
    exact Finsupp.single_mem_supported ℂ _ rfl

end Orbifold.GradedTwistedSectors

