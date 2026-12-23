import Canon.Algebra.Lie.Loop.CentralExtension
import Canon.Algebra.Lie.Loop.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

set_option maxSynthPendingDepth 3

open LieModule.Cohomology LieAlgebra Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- The zero two-cocycle on the abelian Lie algebra `ℚ`: `ofTwoCocycle zeroCocycleQ = ℚ ⊕ ℚ𝟏`. -/
abbrev zeroCocycleQ : twoCocycle ℚ ℚ (TrivialLieModule ℚ ℚ ℚ) := 0

/-- The central coordinate `r` of `(x, r) ∈ ℚ ⊕ ℚ𝟏`. -/
def centralCoord (x : ofTwoCocycle zeroCocycleQ) : ℚ :=
  TrivialLieModule.equiv ℚ ℚ ℚ ((ofProd zeroCocycleQ).symm x).2

/-- Brackets in `ℚ ⊕ ℚ𝟏` (zero cocycle) have no central component. -/
theorem centralCoord_lie (x y : ofTwoCocycle zeroCocycleQ) : centralCoord ⁅x, y⁆ = 0 := by
  rw [centralCoord, bracket_ofTwoCocycle, Equiv.symm_apply_apply]
  simp [trivial_lie_zero]

/-- `ℚ` as a representation of `ℚ ⊕ ℚ𝟏` on which `(x, r)` acts by multiplication by `r`. -/
instance centralCharModule : LieRingModule (ofTwoCocycle zeroCocycleQ) ℚ where
  bracket x m := centralCoord x * m
  add_lie x y m := by simp [centralCoord, add_mul]
  lie_add x m n := mul_add _ _ _
  leibniz_lie x y m := by
    show centralCoord x * (centralCoord y * m) =
      centralCoord ⁅x, y⁆ * m + centralCoord y * (centralCoord x * m)
    rw [centralCoord_lie]
    ring

/-- On the representation where `(x, r)` acts by `r`, the central element `𝟏` acts by `1`: the
representation has level `1`. -/
theorem hasLevel_one_centralCharModule : HasLevel zeroCocycleQ ℚ 1 := fun m => by
  change centralCoord (ofTwoCocycle.central zeroCocycleQ) * m = 1 • m
  simp [centralCoord, ofTwoCocycle.central]

/-- The same representation does not have level `0`. -/
theorem not_hasLevel_zero_centralCharModule : ¬ HasLevel zeroCocycleQ ℚ 0 := fun h => by
  have h1 := h 1
  rw [hasLevel_one_centralCharModule 1] at h1
  simp at h1

/-- `𝟏` is central: the adjoint representation of any `L ⊕ R𝟏` has level `0`. -/
theorem hasLevel_zero_adjoint {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : twoCocycle R L (TrivialLieModule R L R)) : HasLevel c (ofTwoCocycle c) 0 := fun x => by
  rw [zero_smul]
  apply (ofProd c).symm.injective
  rw [bracket_ofTwoCocycle]
  simp [ofTwoCocycle.central, trivial_lie_zero]

open SpecialLinear

/-- Coordinates `x ↦ (x₀₁, x₁₀, x₀₀)` on `𝔰𝔩₂(ℚ)`, i.e. in the basis `e, f, h`. -/
def sl2Coords : sl (Fin 2) ℚ ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![(x : Matrix (Fin 2) (Fin 2) ℚ) 0 1, (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0,
    (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 2, v 0; v 1, -v 2], by
    change Matrix.trace !![v 2, v 0; v 1, -v 2] = 0
    rw [Matrix.trace_fin_two_of]; ring⟩
  left_inv x := by
    have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 := x.2
    rw [Matrix.trace_fin_two] at h
    have h11 : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by
      linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv v := by ext i; fin_cases i <;> simp

/-- `e = [[0, 1], [0, 0]]`. -/
def esl2 : sl (Fin 2) ℚ := sl2Coords.symm ![1, 0, 0]

/-- `f = [[0, 0], [1, 0]]`. -/
def fsl2 : sl (Fin 2) ℚ := sl2Coords.symm ![0, 1, 0]

/-- `h = [[1, 0], [0, -1]]`. -/
def hsl2 : sl (Fin 2) ℚ := sl2Coords.symm ![0, 0, 1]

/-- The normalized form has `κ₀(h, h) = 2`. -/
theorem normalizedForm_sl2_h_h : normalizedForm (Fin 2) ℚ hsl2 hsl2 = 2 := by
  simp [normalizedForm, hsl2, sl2Coords, Matrix.trace_fin_two]
  norm_num

/-- The normalized form has `κ₀(e, f) = 1`. -/
theorem normalizedForm_sl2_e_f : normalizedForm (Fin 2) ℚ esl2 fsl2 = 1 := by
  simp [normalizedForm, esl2, fsl2, sl2Coords, Matrix.trace_fin_two]

/-- The normalized form is Mathlib's trace form `LieModule.traceForm R (sl n R) (n → R)` of the
defining representation of `𝔰𝔩_n`. -/
theorem normalizedForm_eq_traceForm (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    normalizedForm n R = LieModule.traceForm R (sl n R) (n → R) := by
  ext x y
  simp only [normalizedForm, LieModule.traceForm_apply_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', Matrix.traceLinearMap_apply]
  have hx : LieModule.toEnd R (sl n R) (n → R) x = Matrix.toLin' (x : Matrix n n R) := by
    ext v i; rfl
  have hy : LieModule.toEnd R (sl n R) (n → R) y = Matrix.toLin' (y : Matrix n n R) := by
    ext v i; rfl
  rw [hx, hy, ← Matrix.toLin'_mul, LinearMap.trace_eq_matrix_trace R (Pi.basisFun R n),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rfl

/-- The Killing form of `𝔰𝔩₂(ℚ)` has `κ_Kil(h, h) = tr(ad h)² = 4 + 0 + 4 = 8`. -/
theorem killingForm_sl2_h_h : killingForm ℚ (sl (Fin 2) ℚ) hsl2 hsl2 = 8 := by
  rw [LieModule.traceForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℚ (Basis.ofEquivFun sl2Coords), Matrix.trace,
    Fin.sum_univ_three]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Basis.ofEquivFun_repr_apply,
    Basis.coe_ofEquivFun]
  simp [sl2Coords, hsl2, LieSubalgebra.coe_bracket, Ring.lie_def]
  norm_num

/-- `2` is invertible in `ℚ`. -/
instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- On `𝔰𝔩₂` the critical form is `κ_c = -2 κ₀` at `(h, h)`: the critical level is
`k = -h^∨ = -2`. -/
theorem criticalForm_sl2_h_h :
    criticalForm ℚ (sl (Fin 2) ℚ) hsl2 hsl2 = -2 * normalizedForm (Fin 2) ℚ hsl2 hsl2 := by
  rw [normalizedForm_sl2_h_h]
  simp only [criticalForm, LinearMap.smul_apply, killingForm_sl2_h_h, invOf_eq_inv, smul_eq_mul]
  norm_num

/-- The critical form is invariant, `κ_c([x, y], z) = -κ_c(y, [x, z])`. -/
theorem criticalForm_lieInvariant (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [Invertible (2 : R)] : (criticalForm R L).lieInvariant L := fun x y z => by
  have h : killingForm R L ⁅x, y⁆ z = -killingForm R L y ⁅x, z⁆ :=
    LieModule.traceForm_lieInvariant R L L x y z
  simp only [criticalForm, LinearMap.smul_apply, h, smul_neg]

/-- The double of the critical form is minus the Killing form. -/
theorem two_smul_criticalForm (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [Invertible (2 : R)] : (2 : R) • criticalForm R L = -killingForm R L := by
  rw [criticalForm, smul_smul, mul_neg, mul_invOf_self, neg_smul, one_smul]

/-- The Tate extension, of level `κ_Kil`, plus `κ'` has the level `-κ`, so its Baer negative has the
level `κ`. -/
theorem killingForm_add_tateComplementLevel {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Invertible (2 : R)] (κ : LinearMap.BilinForm R L) :
    killingForm R L + tateComplementLevel κ = -κ := by
  rw [tateComplementLevel, two_smul_criticalForm]
  abel

/-- The critical level is paired with itself, and the pairing is symmetric. -/
theorem tateComplementLevel_criticalForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Invertible (2 : R)] (κ : LinearMap.BilinForm R L) :
    tateComplementLevel (criticalForm R L) = criticalForm R L ∧
      tateComplementLevel (tateComplementLevel κ) = κ := by
  constructor
  · rw [tateComplementLevel, two_smul, neg_add_cancel_left]
  · simp only [tateComplementLevel]
    abel

/-- On `𝔰𝔩₂`, `κ' = 2κ_c = -κ_Kil` for `κ = 0`: `κ'(h, h) = -8`, the level `-4`. -/
theorem tateComplementLevel_zero_sl2_h_h :
    tateComplementLevel (0 : LinearMap.BilinForm ℚ (sl (Fin 2) ℚ)) hsl2 hsl2 = -8 ∧
      tateComplementLevel (0 : LinearMap.BilinForm ℚ (sl (Fin 2) ℚ)) hsl2 hsl2 =
        -4 * normalizedForm (Fin 2) ℚ hsl2 hsl2 := by
  have h : tateComplementLevel (0 : LinearMap.BilinForm ℚ (sl (Fin 2) ℚ)) hsl2 hsl2 = -8 := by
    rw [tateComplementLevel, two_smul_criticalForm, neg_zero, zero_add, LinearMap.neg_apply,
      LinearMap.neg_apply, killingForm_sl2_h_h]
  exact ⟨h, by rw [h, normalizedForm_sl2_h_h]; norm_num⟩

/-- `κ'` is again a level: for `κ` a symmetric invariant form, so is `κ' = -κ + 2κ_c` (the Killing
form is symmetric and invariant), so `L_{𝔟,κ'} = inducedLoopExtension 𝔟 κ' _` can be formed. -/
theorem tateComplementLevel_isSymm_and_lieInvariant {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Invertible (2 : R)] {κ : LinearMap.BilinForm R L}
    (hκ : κ.IsSymm ∧ κ.lieInvariant L) :
    (tateComplementLevel κ).IsSymm ∧ (tateComplementLevel κ).lieInvariant L := by
  refine ⟨LinearMap.BilinForm.isSymm_def.mpr fun x y => ?_, fun x y z => ?_⟩
  · have h : killingForm R L x y = killingForm R L y x := LieModule.traceForm_comm R L L x y
    simp only [tateComplementLevel, criticalForm, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, h, hκ.1.eq x y]
  · have h := criticalForm_lieInvariant R L x y z
    have hκ' : κ ⁅x, y⁆ z = -κ y ⁅x, z⁆ := hκ.2 x y z
    simp only [tateComplementLevel, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, h, hκ', smul_eq_mul]
    ring

/-- Degenerate case: on an abelian Lie algebra the Killing form vanishes, so `κ_c = 0` and
`κ' = -κ`. -/
theorem tateComplementLevel_eq_neg_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Invertible (2 : R)] [IsLieAbelian L] (κ : LinearMap.BilinForm R L) :
    tateComplementLevel κ = -κ := by
  have h : killingForm R L = 0 := LieModule.traceForm_eq_zero_of_isTrivial R L L
  simp [tateComplementLevel, criticalForm, h]

section Induced

variable {R L : Type*} [CommRing R] [IsAddTorsionFree R] [LieRing L] [LieAlgebra R L]
  (P : LieSubalgebra R L) (κ : LinearMap.BilinForm R L) (hκ : κ.IsSymm ∧ κ.lieInvariant L)

/-- The mode `a_n = a ⊗ tⁿ` of `a ∈ P` in the induced extension of `P[t, t⁻¹]`. -/
def inducedMode (a : P) (n : ℤ) : inducedLoopExtension P κ hκ :=
  ofProd _ (AddMonoidAlgebra.single n 1 ⊗ₜ[R] a, 0)

/-- In `𝔭̂_κ`, `[a_1, b_{-1}] = [a, b]_0 + κ(a, b) 𝟏`, with `κ` the level of `ĝ_κ`. -/
theorem inducedMode_lie_one_neg_one (a b : P) :
    ⁅inducedMode P κ hκ a 1, inducedMode P κ hκ b (-1)⁆ =
      inducedMode P κ hκ ⁅a, b⁆ 0 + κ a b • ofTwoCocycle.central _ := by
  apply (ofProd _).symm.injective
  rw [bracket_ofTwoCocycle]
  simp only [inducedMode, ofTwoCocycle.central, Equiv.symm_apply_apply, of_symm_add,
    of_symm_smul]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    rw [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  · simp only [Prod.snd_add, Prod.smul_snd, lie_zero, sub_zero, add_zero, zero_add]
    show (TrivialLieModule.equiv R (loopAlgebra R ℤ P) R).symm
      (LoopAlgebra.residuePairing R ℤ P (-κ.compl₁₂ P.incl.toLinearMap P.incl.toLinearMap)
        (AddMonoidAlgebra.single (1 : ℤ) (1 : R) ⊗ₜ[R] a)
        (AddMonoidAlgebra.single (-1 : ℤ) (1 : R) ⊗ₜ[R] b)) = _
    rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
      LoopAlgebra.toFinsupp_single_tmul, Finsupp.sum_single_index (by simp), neg_neg,
      Finsupp.single_eq_same]
    simp [← map_smul]

/-- If `κ` vanishes on `P` (e.g. `P = 𝔫`), the induced extension is split on modes:
`[a_1, b_{-1}] = [a, b]_0`. -/
theorem inducedMode_lie_of_isotropic (hP : ∀ a b : P, κ a b = 0) (a b : P) :
    ⁅inducedMode P κ hκ a 1, inducedMode P κ hκ b (-1)⁆ = inducedMode P κ hκ ⁅a, b⁆ 0 := by
  rw [inducedMode_lie_one_neg_one, hP, zero_smul, add_zero]

end Induced

section Baer

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- The Baer difference of an extension with itself is split: `L ⊕ M` with the bracket of `L`. -/
theorem canonicalBaerDifference_self_lie (c : twoCocycle R L M) (x y : L) :
    (⁅ofProd (c - c) (x, 0), ofProd (c - c) (y, 0)⁆ : canonicalBaerDifference c c) =
      ofProd (c - c) (⁅x, y⁆, 0) := by
  rw [bracket_ofTwoCocycle]
  simp

/-- For `𝔤'` split (cocycle `0`), `𝔤'^-_can` is `𝔤^-_can`: the bracket carries `cCan`. -/
theorem canonicalBaerDifference_zero_lie (c : twoCocycle R L M) (x y : L) :
    (⁅ofProd (c - 0) (x, 0), ofProd (c - 0) (y, 0)⁆ : canonicalBaerDifference c 0) =
      ofProd (c - 0) (⁅x, y⁆, (c : L →ₗ[R] L →ₗ[R] M) x y) := by
  rw [bracket_ofTwoCocycle]
  simp

end Baer

end LieAlgebra

namespace GroupExtension

/-- Inversion `ℤ → Aut(ℤ/3)`, `n ↦ (x ↦ x^{(-1)^n})`. -/
abbrev inversionAction : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 3)) :=
  zpowersHom (MulAut (Multiplicative (ZMod 3))) (MulEquiv.inv _)

/-- Non-instance: `ℤ/3 ⋊ ℤ`, with `ℤ` acting by inversion, is not a central extension of `ℤ`. -/
theorem not_isCentral_inversion :
    ¬ (SemidirectProduct.toGroupExtension inversionAction).IsCentral := fun h => by
  have h1 := Subgroup.mem_center_iff.mp (h ⟨Multiplicative.ofAdd (1 : ZMod 3), rfl⟩)
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
  have h2 := congrArg SemidirectProduct.left h1
  simp [SemidirectProduct.mul_left, SemidirectProduct.toGroupExtension_inl] at h2
  all_goals exact absurd h2 (by decide)

/-- The trivial extension `kˣ × G((t))` is a central extension `Ĝ` of the loop group. -/
theorem nonempty_loopGroupCentralExtension_trivial (k H : Type*) [CommRing k] [CommRing H]
    [HopfAlgebra k H] :
    Nonempty (HopfAlgebra.LoopGroupCentralExtension k H
      (kˣ ⋊[(1 : (WithConv (H →ₐ[k] LaurentSeries k))ˣ →* MulAut kˣ)]
        (WithConv (H →ₐ[k] LaurentSeries k))ˣ)) := by
  refine ⟨⟨SemidirectProduct.toGroupExtension _, ?_⟩⟩
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  ext <;> simp [SemidirectProduct.toGroupExtension_inl, mul_comm]

/-- With `Canon.Algebra.Lie.Loop.Basic` in scope (so `k((t))` carries the coefficientwise
`HahnSeries.instAlgebra`), a central extension of that `G(k((t)))` by `kˣ` builds a
`LoopGroupCentralExtension` whose extension is the given one. -/
theorem loopGroupCentralExtension_mk_toGroupExtension (k H E : Type*) [CommRing k] [CommRing H]
    [HopfAlgebra k H] [Group E] (S : GroupExtension kˣ E (WithConv (H →ₐ[k] LaurentSeries k))ˣ)
    (h : S.IsCentral) :
    (⟨S, h⟩ : HopfAlgebra.LoopGroupCentralExtension k H E).toGroupExtension = S :=
  rfl

end GroupExtension

namespace MonoidHom

variable {μ P Γ : Type*} [CommGroup μ] [Group P] [Group Γ] (φ : Γ →* P) (E : Type*)
  [MulAction (P →* μ) E]

/-- `G(K_S)^E` projects onto `G(K_S)`: `⟨g, e⟩ ↦ g`, `α ↦ 1`. -/
theorem exists_torsorExtension_proj : ∃ π : φ.torsorExtension (μ := μ) E →* Γ,
    (∀ g e, π (PresentedGroup.of (.inr (g, e))) = g) ∧
      ∀ a : μ, π (PresentedGroup.of (.inl a)) = 1 := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim (fun _ => 1) Prod.fst) ?_,
    fun g e => PresentedGroup.toGroup.of _, fun a => PresentedGroup.toGroup.of _⟩
  rintro r (⟨a, b, rfl⟩ | ⟨g₁, g₂, e, rfl⟩ | ⟨g, e, χ, rfl⟩ | ⟨a, g, e, rfl⟩) <;> simp

/-- `⟨g, χe⟩ = χ(φ g)⟨g, e⟩` in `G(K_S)^E`. -/
theorem torsorExtension_of_smul (g : Γ) (e : E) (χ : P →* μ) :
    (PresentedGroup.of (.inr (g, χ • e)) : φ.torsorExtension (μ := μ) E) =
      PresentedGroup.of (.inl (χ (φ g))) * PresentedGroup.of (.inr (g, e)) := by
  unfold PresentedGroup.of
  rw [← map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr (Or.inl ⟨g, e, χ, rfl⟩)))

/-- `μ` is central in `G(K_S)^E`: `α⟨g, e⟩ = ⟨g, e⟩α`. -/
theorem torsorExtension_commute (a : μ) (g : Γ) (e : E) :
    (PresentedGroup.of (.inl a) : φ.torsorExtension (μ := μ) E) * PresentedGroup.of (.inr (g, e)) =
      PresentedGroup.of (.inr (g, e)) * PresentedGroup.of (.inl a) := by
  unfold PresentedGroup.of
  rw [← map_mul, ← map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr (Or.inr ⟨a, g, e, rfl⟩)))

/-- `α ↦ (α)` is a homomorphism `μ →* G(K_S)^E`. -/
def torsorExtensionInl : μ →* φ.torsorExtension (μ := μ) E :=
  have hmul : ∀ a b : μ, (PresentedGroup.of (.inl (a * b)) : φ.torsorExtension (μ := μ) E) =
      PresentedGroup.of (.inl a) * PresentedGroup.of (.inl b) := fun a b => by
    unfold PresentedGroup.of
    rw [← map_mul]
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨a, b, rfl⟩)).symm
  { toFun a := PresentedGroup.of (.inl a)
    map_one' := by
      have h := hmul 1 1
      rw [mul_one] at h
      exact left_eq_mul.mp h
    map_mul' := hmul }

/-- Non-degeneracy: for the regular `Hom(P, μ)`-torsor `E = Hom(P, μ)`, `μ` injects into
`G(K_S)^E`: the group is an extension *by* `μ`. -/
theorem injective_torsorExtension_inl_regular :
    Function.Injective (fun a : μ =>
      (PresentedGroup.of (.inl a) : φ.torsorExtension (μ := μ) (P →* μ))) := by
  let f : μ ⊕ Γ × (P →* μ) → μ := Sum.elim _root_.id (fun p => p.2 (φ p.1))
  have hrel : ∀ r ∈ torsorExtensionRels (μ := μ) φ (P →* μ), FreeGroup.lift f r = 1 := by
    rintro r (⟨a, b, rfl⟩ | ⟨g₁, g₂, e, rfl⟩ | ⟨g, e, χ, rfl⟩ | ⟨a, g, e, rfl⟩) <;>
      simp only [f, map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        _root_.id, smul_eq_mul, MonoidHom.mul_apply] <;>
      (rw [mul_inv_eq_one]; try simp only [mul_comm])
  intro a b h
  simpa [f] using congrArg (PresentedGroup.toGroup hrel) h

/-- Degenerate case: for `E` empty there are no symbols `⟨g, e⟩`, and `G(K_S)^E` is `μ`. -/
theorem bijective_torsorExtension_inl_of_isEmpty [IsEmpty E] :
    Function.Bijective (torsorExtensionInl (μ := μ) φ E) := by
  let f : μ ⊕ Γ × E → μ := Sum.elim _root_.id (fun p => isEmptyElim p.2)
  have hrel : ∀ r ∈ torsorExtensionRels (μ := μ) φ E, FreeGroup.lift f r = 1 := by
    rintro r (⟨a, b, rfl⟩ | ⟨g₁, g₂, e, rfl⟩ | ⟨g, e, χ, rfl⟩ | ⟨a, g, e, rfl⟩)
    · simp [f]
    all_goals exact isEmptyElim e
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · simpa [f, torsorExtensionInl] using congrArg (PresentedGroup.toGroup hrel) h
  · refine PresentedGroup.generated_by _ (torsorExtensionInl (μ := μ) φ E).range ?_ x
    rintro (a | ⟨g, e⟩)
    · exact ⟨a, rfl⟩
    · exact isEmptyElim e

end MonoidHom

namespace GroupExtension

variable {ι k : Type*} [CommRing k] {G Et : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (Et i)]
  (S : ∀ i, GroupExtension kˣ (Et i) (G i)) (θ : ∀ i, G i →* Multiplicative (ZMod 2))

/-- `c ↦ (c)` is a homomorphism `kˣ →* superSum S θ`. -/
def superSumInl : kˣ →* superSum S θ :=
  have hmul : ∀ c d : kˣ, (PresentedGroup.of (.inl (c * d)) : superSum S θ) =
      PresentedGroup.of (.inl c) * PresentedGroup.of (.inl d) := fun c d => by
    unfold PresentedGroup.of
    rw [← map_mul]
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨c, d, rfl⟩)).symm
  { toFun c := PresentedGroup.of (.inl c)
    map_one' := by
      have h := hmul 1 1
      rw [mul_one] at h
      exact left_eq_mul.mp h
    map_mul' := hmul }

/-- The generator `(1)` is the identity of the super-sum. -/
theorem superSum_of_inl_one : (PresentedGroup.of (.inl 1) : superSum S θ) = 1 :=
  (superSumInl S θ).map_one

/-- The super-sum maps onto `∏ G_i`, `⟨i, x⟩ ↦ π_i(x)` in the `i`-th factor, `(c) ↦ 1`. -/
theorem exists_superSum_proj [DecidableEq ι] : ∃ π : superSum S θ →* (∀ i, G i),
    (∀ i (x : Et i), π (PresentedGroup.of (.inr ⟨i, x⟩)) = Pi.mulSingle i ((S i).rightHom x)) ∧
      ∀ c : kˣ, π (PresentedGroup.of (.inl c)) = 1 := by
  refine ⟨PresentedGroup.toGroup
    (f := Sum.elim (fun _ => 1) fun p => Pi.mulSingle p.1 ((S p.1).rightHom p.2)) ?_,
    fun i x => PresentedGroup.toGroup.of _, fun c => PresentedGroup.toGroup.of _⟩
  rintro r (⟨c, d, rfl⟩ | ⟨i, x, y, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, j, x, y, hij, rfl⟩)
  · simp
  · simp [Pi.mulSingle_mul]
  · simp [GroupExtension.rightHom_inl]
  · simp [(Pi.mulSingle_commute hij _ _).eq]

/-- For `i ≠ j` the symbols super-commute: `⟨i, x⟩⟨j, y⟩ = ⟨j, y⟩⟨i, x⟩ ((-1)^{θ_i(x) θ_j(y)})`. -/
theorem superSum_of_mul_of {i j : ι} (hij : i ≠ j) (x : Et i) (y : Et j) :
    (PresentedGroup.of (.inr ⟨i, x⟩) : superSum S θ) * PresentedGroup.of (.inr ⟨j, y⟩) =
      PresentedGroup.of (.inr ⟨j, y⟩) * PresentedGroup.of (.inr ⟨i, x⟩) *
        PresentedGroup.of (.inl ((-1) ^ (Multiplicative.toAdd (θ i ((S i).rightHom x)) *
          Multiplicative.toAdd (θ j ((S j).rightHom y))).val)) := by
  unfold PresentedGroup.of
  rw [← map_mul, ← map_mul, ← map_mul]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr (Or.inr ⟨i, j, x, y, hij, rfl⟩)))

/-- The copy of `𝔾_m` in `G̃_i` is identified with the generators `(c)`: `⟨i, c⟩ = (c)`. -/
theorem superSum_of_inr_inl (i : ι) (c : kˣ) :
    (PresentedGroup.of (.inr ⟨i, (S i).inl c⟩) : superSum S θ) = PresentedGroup.of (.inl c) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr (Or.inl ⟨i, c, rfl⟩)))

/-- The copies of `𝔾_m` in the `G̃_i` are identified in the super-sum. -/
theorem superSum_of_inl (i j : ι) (c : kˣ) :
    (PresentedGroup.of (.inr ⟨i, (S i).inl c⟩) : superSum S θ) =
      PresentedGroup.of (.inr ⟨j, (S j).inl c⟩) := by
  rw [superSum_of_inr_inl, superSum_of_inr_inl]

/-- The symbol `⟨i, 1⟩` is the identity of the super-sum. -/
theorem superSum_of_one (i : ι) :
    (PresentedGroup.of (.inr ⟨i, 1⟩) : superSum S θ) = 1 := by
  have h : (PresentedGroup.of (.inr ⟨i, 1⟩) : superSum S θ) * PresentedGroup.of (.inr ⟨i, 1⟩) =
      PresentedGroup.of (.inr ⟨i, 1 * 1⟩) := by
    unfold PresentedGroup.of
    rw [← map_mul]
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inl ⟨i, 1, 1, rfl⟩))
  rw [mul_one] at h
  exact mul_eq_left.mp h

/-- Degenerate case: for trivial `θ` (no odd symbols) the super-sum is the ordinary Baer sum,
and symbols from distinct indices commute. -/
theorem superSum_one_commute {i j : ι} (hij : i ≠ j) (x : Et i) (y : Et j) :
    (PresentedGroup.of (.inr ⟨i, x⟩) : superSum S (fun _ => 1)) *
        PresentedGroup.of (.inr ⟨j, y⟩) =
      PresentedGroup.of (.inr ⟨j, y⟩) * PresentedGroup.of (.inr ⟨i, x⟩) := by
  rw [superSum_of_mul_of S _ hij]
  simp [superSum_of_inl_one]

/-- Degenerate case: for the empty index set there are no symbols `⟨i, x⟩`, and the super-sum is
`𝔾_m`: `c ↦ (c)` is a bijection `kˣ → superSum S θ`. -/
theorem bijective_superSumInl_of_isEmpty [IsEmpty ι] :
    Function.Bijective (superSumInl S θ) := by
  let f : kˣ ⊕ (Σ i, Et i) → kˣ := Sum.elim _root_.id (fun p => isEmptyElim p.1)
  have hrel : ∀ r ∈ superSumRels S θ, FreeGroup.lift f r = 1 := by
    rintro r (⟨c, d, rfl⟩ | ⟨i, x, y, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, j, x, y, hij, rfl⟩)
    · simp [f]
    all_goals exact (IsEmpty.false i).elim
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · simpa [f, superSumInl] using congrArg (PresentedGroup.toGroup hrel) h
  · refine PresentedGroup.generated_by _ (superSumInl S θ).range ?_ x
    rintro (c | ⟨i, x⟩)
    · exact ⟨c, rfl⟩
    · exact (IsEmpty.false i).elim

/-- `ℤ/2`, multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The split extension `1 → ℚˣ → ℚˣ × ℤ/2 → ℤ/2 → 1`. -/
def prodZ2Extension : GroupExtension ℚˣ (ℚˣ × Z2) Z2 where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective := Prod.mk_left_injective 1
  range_inl_eq_ker_rightHom := by
    ext ⟨c, s⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨c, Prod.ext rfl h.symm⟩⟩
  rightHom_surjective s := ⟨(1, s), rfl⟩

/-- The generators of the model: `e_0 = diag(1, -1)`, `e_1 = [[0, 1], [1, 0]]`, with
`e_i² = 1` and `e_0 e_1 = -e_1 e_0`. -/
def superGen (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  if i = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]

/-- `e_i² = 1`. -/
theorem superGen_mul_self (i : Fin 2) : superGen i * superGen i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [superGen, Matrix.mul_apply]

/-- `e_i` as a unit. -/
def superGenUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨superGen i, superGen i, superGen_mul_self i, superGen_mul_self i⟩

/-- The model map on generators: `(c) ↦ c`, `⟨i, (c, s)⟩ ↦ c e_i^s`. -/
def superModel : ℚˣ ⊕ (Σ _ : Fin 2, ℚˣ × Z2) → (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  Sum.elim (Units.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom) fun p =>
    Units.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom p.2.1 *
      superGenUnit p.1 ^ (Multiplicative.toAdd p.2.2).val

/-- Non-degeneracy: in the super-sum of two copies of `ℚˣ × ℤ/2 → ℤ/2` with `θ_i = id` (every
symbol `⟨i, (c, 1)⟩` odd), `-1 ∈ ℚˣ` survives: `⟨0, -1⟩ ≠ 1`. Proved by the representation
`(c) ↦ c`, `⟨i, (c, s)⟩ ↦ c e_i^s` on `ℚ²`, which sends `-1` to `-I`. -/
theorem superSum_inl_neg_one_ne_one :
    (PresentedGroup.of (.inr ⟨0, prodZ2Extension.inl (-1)⟩) :
      superSum (fun _ : Fin 2 => prodZ2Extension) (fun _ => MonoidHom.id Z2)) ≠ 1 := by
  have hrel : ∀ r ∈ superSumRels (fun _ : Fin 2 => prodZ2Extension) (fun _ => MonoidHom.id Z2),
      FreeGroup.lift superModel r = 1 := by
    rintro r (⟨c, d, rfl⟩ | ⟨i, ⟨c, s⟩, ⟨d, t⟩, rfl⟩ | ⟨i, c, rfl⟩ |
      ⟨i, j, ⟨c, s⟩, ⟨d, t⟩, hij, rfl⟩)
    · simp [superModel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      simp only [superModel, Sum.elim_inr, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ZMod.val_add]
      generalize hm : (Multiplicative.toAdd s).val = m
      generalize hn : (Multiplicative.toAdd t).val = n
      have hm2 : m < 2 := hm ▸ ZMod.val_lt _
      have hn2 : n < 2 := hn ▸ ZMod.val_lt _
      apply Units.ext
      interval_cases m <;> interval_cases n <;> fin_cases i <;> ext a b <;> fin_cases a <;>
        fin_cases b <;>
        simp [superGenUnit, superGen, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal]
    · simp [superModel, prodZ2Extension]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      simp only [superModel, Sum.elim_inl, Sum.elim_inr, prodZ2Extension, MonoidHom.coe_snd,
        MonoidHom.id_apply, ZMod.val_mul]
      generalize hm : (Multiplicative.toAdd s).val = m
      generalize hn : (Multiplicative.toAdd t).val = n
      have hm2 : m < 2 := hm ▸ ZMod.val_lt _
      have hn2 : n < 2 := hn ▸ ZMod.val_lt _
      apply Units.ext
      interval_cases m <;> interval_cases n <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
        ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [superGenUnit, superGen, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal,
          mul_comm]
  intro h
  have h1 := congrArg (fun x => ((PresentedGroup.toGroup hrel x : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) :
    Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  rw [PresentedGroup.toGroup.of, map_one] at h1
  norm_num [superModel, prodZ2Extension, Matrix.algebraMap_eq_diagonal] at h1

end GroupExtension

namespace LoopGm

open HahnSeries LaurentPolynomial

/-- The Heisenberg group of a bimultiplicative pairing `β : Γ × Γ → A`: pairs `(a, g)` with
`(a, g)(b, h) = (a b β(g, h), g h)`. -/
@[ext]
structure Heis {A Γ : Type*} [CommGroup A] [CommGroup Γ] (β : Γ →* Γ →* A) where
  /-- The central coordinate. -/
  fst : A
  /-- The coordinate in `Γ`. -/
  snd : Γ

namespace Heis

variable {A Γ : Type*} [CommGroup A] [CommGroup Γ] {β : Γ →* Γ →* A}

instance : One (Heis β) := ⟨⟨1, 1⟩⟩

instance : Mul (Heis β) := ⟨fun x y => ⟨x.fst * y.fst * β x.snd y.snd, x.snd * y.snd⟩⟩

instance : Inv (Heis β) := ⟨fun x => ⟨x.fst⁻¹ * β x.snd x.snd, x.snd⁻¹⟩⟩

@[simp] theorem one_fst : (1 : Heis β).fst = 1 := rfl

@[simp] theorem one_snd : (1 : Heis β).snd = 1 := rfl

@[simp] theorem mul_fst (x y : Heis β) : (x * y).fst = x.fst * y.fst * β x.snd y.snd := rfl

@[simp] theorem mul_snd (x y : Heis β) : (x * y).snd = x.snd * y.snd := rfl

@[simp] theorem inv_fst (x : Heis β) : x⁻¹.fst = x.fst⁻¹ * β x.snd x.snd := rfl

@[simp] theorem inv_snd (x : Heis β) : x⁻¹.snd = x.snd⁻¹ := rfl

instance : Group (Heis β) where
  mul_assoc x y z := by
    ext <;> simp only [mul_fst, mul_snd, map_mul, MonoidHom.mul_apply] <;> ac_rfl
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp [mul_comm]

/-- `a ↦ (a, 1)`. -/
def inl : A →* Heis β where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

/-- `(a, g) ↦ g`. -/
def proj : Heis β →* Γ where
  toFun x := x.snd
  map_one' := rfl
  map_mul' _ _ := rfl

variable (β) in
/-- The extension `1 → A → Heis β → Γ → 1`. -/
def extension : GroupExtension A (Heis β) Γ where
  inl := inl
  rightHom := proj
  inl_injective _ _ h := congrArg fst h
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro h
      exact ⟨x.fst, Heis.ext rfl (MonoidHom.mem_ker.mp h).symm⟩
  rightHom_surjective g := ⟨⟨1, g⟩, rfl⟩

/-- `A` is central in `Heis β`. -/
theorem extension_isCentral : (extension β).IsCentral := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  ext <;> simp [extension, inl, mul_comm]

/-- If `β(g, h) ≠ β(h, g)` the extension does not split. -/
theorem isEmpty_splitting {g h : Γ} (hne : β g h ≠ β h g) : IsEmpty (extension β).Splitting := by
  refine ⟨fun s => hne ?_⟩
  have hs : ∀ x, (s.toMonoidHom x).snd = x := fun x => s.rightInverse_rightHom x
  have h1 := congrArg fst (map_mul s.toMonoidHom g h)
  have h2 := congrArg fst (map_mul s.toMonoidHom h g)
  rw [mul_comm h g, h1, mul_fst, mul_fst, hs, hs, mul_comm (s.toMonoidHom h).fst] at h2
  exact mul_left_cancel h2

end Heis

variable (k : Type*) [Field k]

/-- The loop group `𝔾_m((t)) = 𝔾_m(k((t)))`, `𝔾_m = Spec k[T, T⁻¹]`, as in the module. -/
abbrev Loop : Type _ := (WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k))ˣ

/-- Convolution is pointwise on the grouplikes `Tⁿ`. -/
theorem convMul_T (f g : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k)) (n : ℤ) :
    (f * g).ofConv (T n) = f.ofConv (T n) * g.ofConv (T n) := by
  rw [AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_T,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

theorem convOne_T (n : ℤ) :
    (1 : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k)).ofConv (T n) = 1 := by
  rw [AlgHom.convOne_def]
  simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_T, map_one]

/-- `φ ↦ φ(T)`: a point of `𝔾_m` is the image of the grouplike `T`. -/
def evalT : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries k) →* LaurentSeries k where
  toFun f := f.ofConv (T 1)
  map_one' := convOne_T k 1
  map_mul' f g := convMul_T k f g 1

theorem algHom_ext_T {f g : k[T;T⁻¹] →ₐ[k] LaurentSeries k} (h : ∀ n, f (T n) = g (T n)) :
    f = g :=
  (AddMonoidAlgebra.lift k (LaurentSeries k) ℤ).symm.injective
    (MonoidHom.ext fun x => h (Multiplicative.toAdd x))

/-- The point `T ↦ u` of `𝔾_m(k((t)))`. -/
def pointHom (u : (LaurentSeries k)ˣ) : k[T;T⁻¹] →ₐ[k] LaurentSeries k :=
  AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    ((Units.coeHom (LaurentSeries k)).comp (zpowersHom _ u))

theorem pointHom_T (u : (LaurentSeries k)ˣ) (n : ℤ) :
    pointHom k u (T n) = ((u ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) := by
  rw [pointHom, T, AddMonoidAlgebra.lift_single]
  simp [Algebra.smul_def]

theorem pointHom_mul (u v : (LaurentSeries k)ˣ) :
    WithConv.toConv (pointHom k u) * WithConv.toConv (pointHom k v) =
      WithConv.toConv (pointHom k (u * v)) := by
  apply WithConv.ofConv_injective
  refine algHom_ext_T k fun n => ?_
  rw [convMul_T]
  simp [pointHom_T, mul_zpow]

theorem pointHom_one : WithConv.toConv (pointHom k 1) = 1 := by
  apply WithConv.ofConv_injective
  refine algHom_ext_T k fun n => ?_
  rw [convOne_T]
  simp [pointHom_T]

/-- The point `T ↦ u` as a unit of the convolution monoid, i.e. an element of `𝔾_m((t))`. -/
def point (u : (LaurentSeries k)ˣ) : Loop k where
  val := WithConv.toConv (pointHom k u)
  inv := WithConv.toConv (pointHom k u⁻¹)
  val_inv := by rw [pointHom_mul, mul_inv_cancel, pointHom_one]
  inv_val := by rw [pointHom_mul, inv_mul_cancel, pointHom_one]

theorem evalT_point (u : (LaurentSeries k)ˣ) : Units.map (evalT k) (point k u) = u := by
  ext
  simp [point, evalT, pointHom_T]

/-- The order `v(f)` of a unit of `k((t))`. -/
def ord : (LaurentSeries k)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : LaurentSeries k).order
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr u.ne_zero)
      (leadingCoeff_ne_zero.mpr v.ne_zero))]
    rfl

/-- The leading coefficient of a unit of `k((t))`. -/
def lead : (LaurentSeries k)ˣ →* kˣ where
  toFun u := Units.mk0 (u : LaurentSeries k).leadingCoeff (leadingCoeff_ne_zero.mpr u.ne_zero)
  map_one' := Units.ext leadingCoeff_one
  map_mul' _ _ := Units.ext (leadingCoeff_mul _ _)

/-- `β(f, g) = lead(g)^{v(f)}` on `k((t))ˣ`; `β(f, g) / β(g, f) = b^m / a^n`. -/
def tamePairing : (LaurentSeries k)ˣ →* (LaurentSeries k)ˣ →* kˣ where
  toFun f := (zpowGroupHom (Multiplicative.toAdd (ord k f))).comp (lead k)
  map_one' := by ext; simp
  map_mul' f g := by ext; simp [zpow_add]

/-- The cocycle `β` on `𝔾_m((t))`, pulled back along `φ ↦ φ(T)`. -/
def tameCocycle : Loop k →* Loop k →* kˣ :=
  ((tamePairing k).comp (Units.map (evalT k))).compl₂ (Units.map (evalT k))

/-- The group `Ĝ`: the Heisenberg group of `tameCocycle`. -/
abbrev Hat : Type _ := Heis (A := kˣ) (Γ := Loop k) (tameCocycle k)

/-- The central extension `Ĝ` of `𝔾_m((t))` by `kˣ` with commutator the tame symbol up to sign:
the Heisenberg extension of `tameCocycle`. -/
def centralExtension :
    HopfAlgebra.LoopGroupCentralExtension k k[T;T⁻¹] (Hat k) :=
  ⟨Heis.extension _, Heis.extension_isCentral⟩

/-- The central extension `Ĝ` of the loop group `ℂ((t))ˣ = 𝔾_m(ℂ((t)))` of `𝔾_m` over `ℂ`: the
Heisenberg extension by `ℂˣ` whose commutator `⟨f, g⟩ = b^m / a^n` (`f = a tᵐ + …`,
`g = b tⁿ + …`) is the tame symbol up to the sign `(-1)^{mn}`; it does not split
(`not_split_centralExtensionComplex`).
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.1, unnumbered, p. 20. -/
def centralExtensionComplex :
    HopfAlgebra.LoopGroupCentralExtension ℂ ℂ[T;T⁻¹] (Hat ℂ) :=
  centralExtension ℂ

/-- The unit `t ∈ ℂ((t))ˣ`. -/
def tUnit : (LaurentSeries ℂ)ˣ :=
  Units.mk0 (single 1 1) (single_ne_zero one_ne_zero)

/-- The constant unit `2 ∈ ℂ((t))ˣ`. -/
def twoUnit : (LaurentSeries ℂ)ˣ :=
  Units.mk0 (single 0 2) (single_ne_zero two_ne_zero)

/-- `β(t, 2) = 2 ≠ 1 = β(2, t)`. -/
theorem tameCocycle_ne :
    tameCocycle ℂ (point ℂ tUnit) (point ℂ twoUnit) ≠
      tameCocycle ℂ (point ℂ twoUnit) (point ℂ tUnit) := by
  simp only [tameCocycle, MonoidHom.compl₂_apply, MonoidHom.comp_apply, evalT_point]
  intro h
  have h' := congrArg Units.val h
  simp [tamePairing, ord, lead, tUnit, twoUnit, order_single, leadingCoeff_of_single] at h'

/-- `Ĝ` over `ℂ` is not the split extension `ℂˣ × ℂ((t))ˣ`. -/
theorem not_split_centralExtensionComplex :
    IsEmpty (GroupExtension.Splitting centralExtensionComplex.toGroupExtension) :=
  Heis.isEmpty_splitting tameCocycle_ne

end LoopGm
