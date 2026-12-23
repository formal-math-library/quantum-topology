import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.FibonacciVacuum
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.FurtherTheorems.ForcedMeasurement.Overlap
import Canon.Lemmas.TensorCat.CStar.Conjugate.Spherical
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Unitary

/-!
# Tests for duals, states and charge projections

Every simple object has a unitary dual; its two loops are the quantum dimension, which is
positive and is the Frobenius–Perron dimension, so it is `1` for the vacuum; rescaling the two
coevaluations inversely gives no unitary dual. The inner product is Hermitian, linear in its
second variable and positive definite. The charge projections are orthogonal projections, sum to
the identity and, on a simple object, are the identity for its class and `0` for the others. On
two Fibonacci anyons the projection onto `τ` is a rank-one projection. Three anyons `a`, `a*`, `a`,
the last two of them in the vacuum, give the outcome `e` for the first two with probability
`N_e d_e / d²`, and without multiplicities such probabilities are squared absolute values of the
coefficients between the two fusion bases.
-/

namespace Anyon.ChargeSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The identity of the unit object is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ C) ≠ 0 :=
  have := IsFusion.simple_unit ℂ C
  id_nonzero _

/-- An endomorphism of the unit object is its scalar. -/
theorem endScalar_unit_smul (f : 𝟙_ C ⟶ 𝟙_ C) : endScalar ℂ f • 𝟙 (𝟙_ C) = f :=
  endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) f

/-- Every simple object has a unitary dual. -/
theorem nonempty_unitaryDual (a : C) [Simple a] : Nonempty (UnitaryDual a) := by
  obtain ⟨b, ⟨p⟩⟩ := IsMultitensor.exists_rightDual ℂ a
  obtain ⟨q, d, -, h1, h2⟩ := exists_exactPairing_normalized p
  exact ⟨⟨b, q.coevaluation', dagger q.evaluation',
    by rw [dagger_dagger]; exact q.evaluation_coevaluation',
    by rw [dagger_dagger]; exact q.coevaluation_evaluation',
    by rw [dagger_dagger, h1, h2]⟩⟩

/-- The exact pairing of a unitary dual, with evaluation the adjoint of `coev'`. -/
@[reducible] def pairing (p : UnitaryDual a) : ExactPairing a p.dual where
  coevaluation' := p.coev
  evaluation' := dagger p.coev'
  coevaluation_evaluation' := p.zigzag_dual
  evaluation_coevaluation' := p.zigzag

/-- The other zigzag identities: `coev'` and the adjoint of `coev` make `a` a dual of `a*`. -/
theorem zigzag_adjoint (p : UnitaryDual a) :
    p.coev' ▷ p.dual ≫ (α_ p.dual a p.dual).hom ≫ p.dual ◁ dagger p.coev =
      (λ_ p.dual).hom ≫ (ρ_ p.dual).inv := by
  have h := congrArg dagger p.zigzag_dual
  simp only [dagger_comp, dagger_dagger, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryFusion.dagger_rightUnitor, IsUnitaryFusion.dagger_leftUnitor_inv,
    Category.assoc] at h
  exact h

/-- The loop `coev† ∘ coev` is the quantum dimension, a real number. -/
theorem coev_loop (p : UnitaryDual a) :
    p.coev ≫ dagger p.coev = (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have hc : starRingEnd ℂ (endScalar ℂ (p.coev ≫ dagger p.coev)) =
      endScalar ℂ (p.coev ≫ dagger p.coev) := conj_daggerInner p.coev p.coev
  rw [UnitaryDual.dim, Complex.conj_eq_iff_re.1 hc, endScalar_unit_smul]

/-- The other loop is the same number. -/
theorem coev'_loop (p : UnitaryDual a) :
    p.coev' ≫ dagger p.coev' = (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← p.balanced, coev_loop]

/-- The quantum dimension is positive. -/
theorem dim_pos (p : UnitaryDual a) : 0 < p.dim := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  have h0 : p.coev ≠ 0 :=
    letI := pairing p
    CategoryTheory.Semisimple.coevaluation_ne_zero a p.dual (id_nonzero a)
  refine lt_of_le_of_ne (Complex.nonneg_iff.mp (daggerInner_self_nonneg p.coev)).1 fun h => h0 ?_
  refine IsUnitaryFusion.eq_zero_of_comp_dagger_self _ ?_
  rw [coev_loop, show p.dim = 0 from h.symm, Complex.ofReal_zero, zero_smul]

/-- The quantum dimension given by a unitary dual is the Frobenius–Perron dimension. -/
theorem dim_eq_FPdim (p : UnitaryDual a) : p.dim = FPdim a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨a', p₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace a
  have hid : rightTr (pairing p) (𝟙 a) = endScalar ℂ (p.coev ≫ dagger p.coev) := by
    change endScalar ℂ (p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev) = _
    rw [id_whiskerRight, Category.id_comp]
  have hp : rightTr (pairing p) = leftTr (pairing p) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a) x
    rw [← hc]
    change rightTr (pairing p) (c • 𝟙 a : End a) = leftTr (pairing p) (c • 𝟙 a : End a)
    rw [map_smul, map_smul]
    congr 1
    change endScalar ℂ (p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev) =
      endScalar ℂ (dagger (dagger p.coev') ≫ p.dual ◁ (𝟙 a) ≫ dagger p.coev')
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, dagger_dagger,
      p.balanced]
  have h := rightTr_eq_fpTrace_of_rightTr_eq_leftTr p₀ hR hL (pairing p) hp
  rw [h, fpTrace_id, coev_loop, endScalar_smul_id (k := ℂ) id_unit_ne_zero] at hid
  exact (Complex.ofReal_injective hid).symm

/-- The dimension of the vacuum is `1`. -/
theorem dim_unit [Simple (𝟙_ C)] (p : UnitaryDual (𝟙_ C)) : p.dim = 1 := by
  rw [dim_eq_FPdim, FrobeniusPerron.FPdim_unit ℂ]

/-- The dimension of an anyon is at least `1`, and it is `1` exactly for the abelian anyons, the
invertible simple objects. -/
theorem one_le_dim (p : UnitaryDual a) : 1 ≤ p.dim ∧ (p.dim = 1 ↔ IsInvertible a) := by
  rw [dim_eq_FPdim]
  exact ⟨FrobeniusPerron.one_le_FPdim ℂ a (Simple.not_isZero a),
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ a).symm⟩

/-- A dual with coevaluations rescaled inversely has two different loops, so it is no unitary
dual. -/
theorem no_rescaled_dual (p : UnitaryDual a) :
    (((2 : ℂ) • p.coev) ≫ dagger ((2 : ℂ) • p.coev)) ≠
      (((2 : ℂ)⁻¹ • p.coev') ≫ dagger ((2 : ℂ)⁻¹ • p.coev')) ∧
    ∀ q : UnitaryDual a, ¬ ∃ e : q.dual = p.dual,
      q.coev ≫ eqToHom (by rw [e]) = (2 : ℂ) • p.coev ∧
        q.coev' ≫ eqToHom (by rw [e]) = (2 : ℂ)⁻¹ • p.coev' := by
  have hne : (((2 : ℂ) • p.coev) ≫ dagger ((2 : ℂ) • p.coev)) ≠
      (((2 : ℂ)⁻¹ • p.coev') ≫ dagger ((2 : ℂ)⁻¹ • p.coev')) := by
    intro h
    simp only [DaggerCategory.dagger_smul, Linear.smul_comp, Linear.comp_smul, coev_loop,
      coev'_loop, smul_smul] at h
    have h1 := smul_id_injective ℂ id_unit_ne_zero h
    have hd : (p.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (dim_pos p).ne'
    simp only [map_inv₀, map_ofNat] at h1
    field_simp at h1
    norm_num at h1
  refine ⟨hne, ?_⟩
  rintro ⟨b, η, η', z, z', hb⟩ ⟨e, h1, h2⟩
  dsimp only at e
  subst e
  simp only [eqToHom_refl, Category.comp_id] at h1 h2
  subst h1 h2
  exact hne hb

/-! ### States -/

variable {t X : C} [Simple t]

/-- The defining equation `u† ∘ v = ⟨u, v⟩ · id_t`. -/
theorem comp_dagger_eq (u v : t ⟶ X) : v ≫ dagger u = stateInner u v • 𝟙 t :=
  comp_dagger_eq_daggerInner_smul v u

/-- The inner product is Hermitian. -/
theorem stateInner_conj (u v : t ⟶ X) : starRingEnd ℂ (stateInner u v) = stateInner v u :=
  conj_daggerInner v u

/-- The inner product is linear in its second variable. -/
theorem stateInner_smul_right (c : ℂ) (u v : t ⟶ X) :
    stateInner u (c • v) = c * stateInner u v :=
  daggerInner_smul_left c v u

/-- The inner product is conjugate-linear in its first variable. -/
theorem stateInner_smul_left (c : ℂ) (u v : t ⟶ X) :
    stateInner (c • u) v = starRingEnd ℂ c * stateInner u v :=
  daggerInner_smul_right c v u

/-- The identity is a unit state of a simple object. -/
theorem isUnitState_id : IsUnitState (𝟙 t) := by
  unfold IsUnitState stateNormSq stateInner daggerInner
  rw [DaggerCategory.dagger_id, Category.comp_id, endScalar_id (k := ℂ) (id_nonzero t), Complex.one_re]

/-- `⟨id, i · id⟩ = i`, not `-i`. -/
theorem stateInner_id_I_smul : stateInner (𝟙 t) (Complex.I • 𝟙 t) = Complex.I := by
  rw [stateInner_smul_right]
  unfold stateInner daggerInner
  rw [DaggerCategory.dagger_id, Category.comp_id, endScalar_id (k := ℂ) (id_nonzero t), mul_one]

/-- The squared norm is the inner product of a state with itself, and is not negative. -/
theorem stateInner_self (v : t ⟶ X) :
    stateInner v v = (stateNormSq v : ℂ) ∧ 0 ≤ stateNormSq v := by
  have h := Complex.nonneg_iff.mp (daggerInner_self_nonneg v)
  refine ⟨?_, h.1⟩
  exact Complex.ext (by simp [stateNormSq]) (by simp [stateInner, ← h.2])

/-- The squared norm vanishes only on the zero state. -/
theorem stateNormSq_eq_zero_iff (v : t ⟶ X) : stateNormSq v = 0 ↔ v = 0 := by
  rw [← Complex.ofReal_inj, ← (stateInner_self v).1, Complex.ofReal_zero]
  exact daggerInner_self_eq_zero_iff v

/-- A scalar multiplies the squared norm by its squared absolute value. -/
theorem stateNormSq_smul (c : ℂ) (v : t ⟶ X) :
    stateNormSq (c • v) = Complex.normSq c * stateNormSq v := by
  have h : stateInner (c • v) (c • v) = (Complex.normSq c : ℂ) * stateInner v v := by
    rw [stateInner_smul_right, stateInner_smul_left, ← mul_assoc, Complex.mul_conj]
  unfold stateNormSq
  rw [h]
  simp

/-- The zero state and twice the identity are not unit states. -/
theorem not_isUnitState : ¬ IsUnitState (0 : t ⟶ X) ∧ ¬ IsUnitState ((2 : ℂ) • 𝟙 t) := by
  constructor
  · intro h
    rw [IsUnitState, (stateNormSq_eq_zero_iff (0 : t ⟶ X)).2 rfl] at h
    exact zero_ne_one h
  · intro h
    have h1 : stateNormSq (𝟙 t) = 1 := isUnitState_id
    rw [IsUnitState, stateNormSq_smul, h1] at h
    norm_num at h

omit [Simple t] in
/-- The normalised pair `coev / √d`, which is no unitary, is a unit state of the two anyons. -/
theorem isUnitState_pair (p : UnitaryDual a) :
    IsUnitState ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) := by
  unfold IsUnitState stateNormSq stateInner daggerInner
  rw [show ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) = p.unitPair from rfl,
    UnitaryDual.unitPair_isometry, endScalar_id (k := ℂ) id_unit_ne_zero, Complex.one_re]

/-! ### Charge projections -/

variable (X)

/-- Projections onto different charges are orthogonal. -/
theorem chargeProj_comp_of_ne {c d : SimpleClass C} (h : d ≠ c) :
    chargeProj d X ≫ chargeProj c X = 0 := by
  conv_lhs => arg 1; rw [chargeProj_eq_sum]
  rw [Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Category.assoc, comp_chargeProj_of_ne h, Limits.comp_zero]

/-- The charge projections sum to the identity. -/
theorem sum_chargeProj [Fintype (SimpleClass C)] : ∑ c, chargeProj c X = 𝟙 X := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun i => ?_
  rw [Preadditive.comp_sum, Category.comp_id,
    Finset.sum_eq_single (d.cls i) (fun c _ hc => comp_chargeProj_of_ne (Ne.symm hc) _)
      (fun h => absurd (Finset.mem_univ _) h), comp_chargeProj]

/-- A simple object is all of its own charge. -/
theorem chargeProj_out_self (c : SimpleClass C) : chargeProj c c.out = 𝟙 c.out := by
  refine (chargeProj_unique c (𝟙 c.out) (fun f => Category.comp_id f) fun d hd f => ?_).symm
  rw [SimpleClass.hom_out_eq_zero_of_ne hd f, Limits.zero_comp]

/-- A simple object has no other charge. -/
theorem chargeProj_out_of_ne {c d : SimpleClass C} (h : d ≠ c) : chargeProj c d.out = 0 := by
  have := comp_chargeProj_of_ne h (𝟙 d.out)
  rwa [Category.id_comp] at this

/-- The charge projection vanishes exactly when there is no state of that charge. -/
theorem chargeProj_eq_zero_iff (c : SimpleClass C) :
    chargeProj c X = 0 ↔ ∀ f : c.out ⟶ X, f = 0 := by
  refine ⟨fun h f => by rw [← comp_chargeProj c f, h, Limits.comp_zero], fun h => ?_⟩
  exact (chargeProj_unique c 0 (fun f => by rw [h f, Limits.zero_comp])
    (fun d _ f => Limits.comp_zero)).symm

omit [Simple t] in
/-- On a dual pair the vacuum projection is `coev ∘ coev† / d`. -/
theorem chargeProj_unit_pair (p : UnitaryDual a) :
    chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual) =
      ((p.dim⁻¹ : ℝ) : ℂ) • (dagger p.coev ≫ p.coev) := by
  rw [chargeProj_unit_eq p.exactPairing p.unitPair_isometry, UnitaryDual.unitPair,
    DaggerCategory.dagger_smul, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (dim_pos p).le]

omit [Simple t] in
/-- A pair created from the vacuum is found with total charge `1` and with no other, and a state
of another total charge of the two anyons is never found with total charge `1`. -/
theorem chargeProj_pair_channels (p : UnitaryDual a) (c : SimpleClass C)
    (hc : c ≠ SimpleClass.unit ℂ C) (f : c.out ⟶ a ⊗ p.dual) :
    p.coev ≫ chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual) = p.coev ∧
      p.coev ≫ chargeProj c (a ⊗ p.dual) = 0 ∧
      f ≫ chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual) = 0 := by
  have h : p.coev ≫ chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual) = p.coev := by
    rw [chargeProj_unit_pair, Linear.comp_smul, ← Category.assoc, coev_loop, Linear.smul_comp,
      Category.id_comp, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (dim_pos p).ne',
      Complex.ofReal_one, one_smul]
  exact ⟨h, by rw [← h, Category.assoc, chargeProj_comp_of_ne _ hc.symm, Limits.comp_zero],
    comp_chargeProj_of_ne hc f⟩

omit [Simple t] in
/-- A charge projection is an orthogonal projection, also on a composite of several anyons. -/
theorem chargeProj_orthogonal (c : SimpleClass C) (x y : C) :
    dagger (chargeProj c (x ⊗ y)) = chargeProj c (x ⊗ y) ∧
      chargeProj c (x ⊗ y) ≫ chargeProj c (x ⊗ y) = chargeProj c (x ⊗ y) :=
  ⟨dagger_chargeProj c _, chargeProj_comp_self c _⟩

/-- When two anyons fuse to the charge `c` in one way only, with unit state `v` of that channel,
the charge projection is the rank-one projection `v ∘ v†`, and it is the only endomorphism fixing
that channel and killing the others. -/
theorem chargeProj_rank_one (c : SimpleClass C) (a b : C) (v : c.out ⟶ a ⊗ b)
    (hv : IsUnitState v) (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ b) = 1) :
    chargeProj c (a ⊗ b) = dagger v ≫ v ∧
      ∀ q : a ⊗ b ⟶ a ⊗ b, v ≫ q = v →
        (∀ d : SimpleClass C, d ≠ c → ∀ f : d.out ⟶ a ⊗ b, f ≫ q = 0) →
          q = dagger v ≫ v := by
  have hvv : v ≫ dagger v = 𝟙 c.out := by
    rw [comp_dagger_eq, (stateInner_self v).1, show stateNormSq v = 1 from hv, Complex.ofReal_one,
      one_smul]
  have hv0 : v ≠ 0 := fun h => id_nonzero c.out (by rw [← hvv, h, Limits.zero_comp])
  have huniq : ∀ q : a ⊗ b ⟶ a ⊗ b, v ≫ q = v →
      (∀ d : SimpleClass C, d ≠ c → ∀ f : d.out ⟶ a ⊗ b, f ≫ q = 0) →
        q = chargeProj c (a ⊗ b) := by
    intro q h2 h3
    refine chargeProj_unique c q (fun f => ?_) h3
    obtain ⟨z, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 h1 f
    rw [Linear.smul_comp, h2]
  have heq : dagger v ≫ v = chargeProj c (a ⊗ b) := by
    refine huniq _ (by rw [← Category.assoc, hvv, Category.id_comp]) fun d hd f => ?_
    rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hd (f ≫ dagger v), Limits.zero_comp]
  exact ⟨heq.symm, fun q h2 h3 => (huniq q h2 h3).trans heq.symm⟩

section Probability

/-! ### Probabilities of the outcomes -/

variable (p : UnitaryDual a)

omit [Simple t] in
/-- Of three anyons `a`, `a*`, `a`, the last two of them in the vacuum, the first two are found with
total charge `e` with probability `N_e d_e / d²`. -/
theorem chargeProj_probability (e : SimpleClass C) :
    let Ψ : a ⟶ a ⊗ (p.dual ⊗ a) := (ρ_ a).inv ≫ a ◁ p.unitPair'
    stateInner Ψ (Ψ ≫ (α_ a p.dual a).inv ≫ chargeProj e (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom) =
      (Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) * FPdim e.out / p.dim ^ 2 : ℝ) := by
  intro Ψ
  refine smul_id_injective ℂ (id_nonzero a) ?_
  beta_reduce
  rw [← comp_dagger_eq]
  exact (Category.assoc _ _ _).trans (FurtherTheorems.ForcedMeasurement.vacuumBehind_expectation p e)

omit [Simple t] in
/-- When `a` and `a*` fuse to the charge `e` in one way at most, let `f` be the unit state of the
anyons `a`, `a*`, `a` in which the first two have the charge `e`. In a state `g` the charge `e` is
found with probability `|⟨f, g⟩|²`. For the states `g` in which the last two have a definite charge
these are the squared absolute values of the F-symbols. -/
theorem chargeProj_probability_eq_normSq {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {f : a ⟶ a ⊗ (p.dual ⊗ a)}
    (hf : f ≫ (α_ a p.dual a).inv ≫ chargeProj e (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom = f)
    (hf1 : IsUnitState f) (g : a ⟶ a ⊗ (p.dual ⊗ a)) :
    stateInner g (g ≫ (α_ a p.dual a).inv ≫ chargeProj e (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom) =
      (Complex.normSq (stateInner f g) : ℂ) := by
  have h1 : f ≫ dagger f = 𝟙 a := by
    rw [comp_dagger_eq, (stateInner_self f).1, show stateNormSq f = 1 from hf1, Complex.ofReal_one,
      one_smul]
  have h := FurtherTheorems.ForcedMeasurement.comp_atFirst_chargeProj p he hf h1 g
  refine (congrArg (stateInner g) h).trans ?_
  rw [stateInner_smul_right, ← stateInner_conj f g, Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

omit [Simple t] in
/-- In a state with the definite charge `e` of the first two anyons, the last two are found in the
vacuum with probability `d_e / d²`. -/
theorem chargeProj_probability_vacuum {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {f : a ⟶ a ⊗ (p.dual ⊗ a)}
    (hf : f ≫ (α_ a p.dual a).inv ≫ chargeProj e (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom = f)
    (hf1 : IsUnitState f) :
    stateInner f (f ≫ a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a)) =
      (FPdim e.out / p.dim ^ 2 : ℝ) := by
  have h1 : f ≫ dagger f = 𝟙 a := by
    rw [comp_dagger_eq, (stateInner_self f).1, show stateNormSq f = 1 from hf1, Complex.ofReal_one,
      one_smul]
  let Ψ := FurtherTheorems.ForcedMeasurement.vacuumBehind p
  have h : f ≫ dagger Ψ ≫ Ψ = stateInner Ψ f • Ψ := by
    rw [← Category.assoc, comp_dagger_eq, Linear.smul_comp, Category.id_comp]
  rw [FurtherTheorems.ForcedMeasurement.whiskerLeft_chargeProj_unit, h, stateInner_smul_right,
    ← stateInner_conj f Ψ, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact congrArg _ (FurtherTheorems.ForcedMeasurement.norm_daggerInner_vacuumBehind_sq p he hf h1)

end Probability

end Anyon.ChargeSanity

namespace Anyon.ChargeSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- A real example: in the complex Fibonacci category the anyon `τ` has a unitary dual, and its
dimension is not `1`. -/
theorem fibonacci_dim :
    Nonempty (UnitaryDual (Fib.obj complexDatum 1)) ∧
      ∀ p : UnitaryDual (Fib.obj complexDatum 1), p.dim ≠ 1 :=
  ⟨nonempty_unitaryDual _, fun p h =>
    not_exists_int_FPdim_obj_one complexDatum ⟨1, by rw [← dim_eq_FPdim p, h, Int.cast_one]⟩⟩

/-- The dimension of the Fibonacci anyon is the golden ratio. -/
theorem fibonacci_dim_eq (p : UnitaryDual (Fib.obj complexDatum 1)) : p.dim = Real.goldenRatio :=
  (dim_eq_FPdim p).trans (GrothendieckRing.perronEigenvalue_mk_fib_one complexDatum)

/-- The Fibonacci anyon has positive dimension. -/
theorem fibonacci_dim_pos : ∀ p : UnitaryDual (Fib.obj complexDatum 1), 0 < p.dim :=
  fun p => dim_pos p

/-- The vacuum of the Fibonacci category has dimension `1` for every unitary dual. -/
theorem fibonacci_dim_unit : ∀ [Simple (𝟙_ (Fib complexDatum))]
    (p : UnitaryDual (𝟙_ (Fib complexDatum))), p.dim = 1 :=
  fun p => dim_unit p

/-- The identity of the Fibonacci anyon has inner product `1` with itself. -/
theorem fibonacci_inner :
    stateInner (𝟙 (Fib.obj complexDatum 1)) (𝟙 (Fib.obj complexDatum 1)) = 1 := by
  rw [(stateInner_self _).1, show stateNormSq (𝟙 (Fib.obj complexDatum 1)) = 1 from isUnitState_id,
    Complex.ofReal_one]

/-- The identity of the Fibonacci anyon has squared norm `1`. -/
theorem fibonacci_normSq : stateNormSq (𝟙 (Fib.obj complexDatum 1)) = 1 :=
  isUnitState_id

/-- Twice the identity of the Fibonacci anyon has squared norm `4`. -/
theorem fibonacci_normSq_two_smul : stateNormSq ((2 : ℂ) • 𝟙 (Fib.obj complexDatum 1)) = 4 := by
  rw [stateNormSq_smul, fibonacci_normSq]
  norm_num

/-- In the Fibonacci category `⟨id, i · id⟩ = i`, not `-i`. -/
theorem fibonacci_inner_I :
    stateInner (𝟙 (Fib.obj complexDatum 1)) (Complex.I • 𝟙 (Fib.obj complexDatum 1)) = Complex.I :=
  stateInner_id_I_smul

/-- Twice the identity of the Fibonacci anyon is not a unit state. -/
theorem fibonacci_not_isUnitState :
    ¬ IsUnitState ((2 : ℂ) • 𝟙 (Fib.obj complexDatum 1)) :=
  (not_isUnitState (t := Fib.obj complexDatum 1) (X := Fib.obj complexDatum 1)).2

/-- Each charge of the Fibonacci category is measured with certainty on itself. -/
theorem fibonacci_chargeProj :
    ∀ c : SimpleClass (Fib complexDatum), chargeProj c c.out = 𝟙 c.out :=
  fun c => chargeProj_out_self c

/-- On two Fibonacci anyons the projection onto the charge `τ` is the rank-one
projection onto the channel `τ ⊗ τ → τ`, neither `0` nor the identity. -/
theorem fibonacci_chargeProj_tau_tau :
    chargeProj (SimpleClass.mk (Fib.obj complexDatum 1))
        (Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1) =
      (Fib.realization complexDatum).w 1 1 1 ≫ (Fib.realization complexDatum).v 1 1 1 ∧
    chargeProj (SimpleClass.mk (Fib.obj complexDatum 1))
        (Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1) ≠ 0 ∧
    chargeProj (SimpleClass.mk (Fib.obj complexDatum 1))
        (Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1) ≠ 𝟙 _ := by
  let R := Fib.realization complexDatum
  let c : SimpleClass (Fib complexDatum) := SimpleClass.mk (Fib.obj complexDatum 1)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (Fib.obj complexDatum 1)
  have h111 : R.v 1 1 1 ≫ R.w 1 1 1 = 𝟙 (R.X 1) := R.v_w 1 1 1 (by decide)
  have h110 : R.v 1 1 0 ≫ R.w 1 1 0 = 𝟙 (R.X 0) := R.v_w 1 1 0 (by decide)
  have h01 : R.v 1 1 0 ≫ R.w 1 1 1 = 0 := R.hom_eq_zero 0 1 (by decide) _
  have hsum : R.w 1 1 0 ≫ R.v 1 1 0 + R.w 1 1 1 ≫ R.v 1 1 1 = 𝟙 _ :=
    (Fin.sum_univ_two _).symm.trans (R.sum_w_v 1 1)
  have hP : chargeProj c (R.X 1 ⊗ R.X 1) = R.w 1 1 1 ≫ R.v 1 1 1 := by
    refine (chargeProj_unique c _ (fun f => ?_) fun d hd f => ?_).symm
    · have h0 : f ≫ R.w 1 1 0 = 0 := (cancel_epi e.inv).1
        ((R.hom_eq_zero 1 0 (by decide) (e.inv ≫ f ≫ R.w 1 1 0)).trans Limits.comp_zero.symm)
      conv_rhs => rw [← Category.comp_id f, ← hsum, Preadditive.comp_add, ← Category.assoc, h0,
        Limits.zero_comp, zero_add]
    · have h : f ≫ R.w 1 1 1 = 0 := (cancel_mono e.inv).1
        ((SimpleClass.hom_out_eq_zero_of_ne hd ((f ≫ R.w 1 1 1) ≫ e.inv)).trans
          Limits.zero_comp.symm)
      rw [← Category.assoc, h, Limits.zero_comp]
  refine ⟨hP, fun h => ?_, fun h => ?_⟩
  · have h2 : R.w 1 1 1 ≫ R.v 1 1 1 = (0 : R.X 1 ⊗ R.X 1 ⟶ R.X 1 ⊗ R.X 1) := hP.symm.trans h
    have h3 : 𝟙 (R.X 1) = 0 := by
      calc 𝟙 (R.X 1) = R.v 1 1 1 ≫ (R.w 1 1 1 ≫ R.v 1 1 1) ≫ R.w 1 1 1 := by
            rw [Category.assoc, h111, Category.comp_id, h111]
        _ = 0 := by rw [h2, Limits.zero_comp, Limits.comp_zero]
    exact one_ne_zero ((R.coeff_id 1).symm.trans ((congrArg (R.coeff 1) h3).trans (R.coeff_zero 1)))
  · have h2 : R.w 1 1 1 ≫ R.v 1 1 1 = 𝟙 (R.X 1 ⊗ R.X 1) := hP.symm.trans h
    have h3 : 𝟙 (R.X 0) = 0 := by
      rw [← h110, ← Category.id_comp (R.w 1 1 0), ← h2, Category.assoc, ← Category.assoc, h01,
        Limits.zero_comp]
    exact one_ne_zero ((R.coeff_id 0).symm.trans ((congrArg (R.coeff 0) h3).trans (R.coeff_zero 0)))

/-- A measurement of the charge of Fibonacci anyons finds the vacuum or `τ` and nothing else: on
every object the two projections add up to the identity. -/
theorem fibonacci_chargeProj_add : ∀ X : Fib complexDatum,
    chargeProj (SimpleClass.unit ℂ (Fib complexDatum)) X +
      chargeProj (SimpleClass.mk (Fib.obj complexDatum 1)) X = 𝟙 X := fun X => by
  let e := (Fib.hasFusionRules complexDatum).simpleClassEquiv
  have : Fintype (SimpleClass (Fib complexDatum)) := Fintype.ofEquiv _ e
  have h : e 0 = SimpleClass.unit ℂ (Fib complexDatum) :=
    Quotient.sound (Fib.hasFusionRules complexDatum).unit_iso
  rw [← sum_chargeProj X, ← e.sum_comp, Fin.sum_univ_two, h]
  rfl

/-- The vacuum projection vanishes on the Fibonacci anyon. -/
theorem fibonacci_chargeProj_unit_tau :
    chargeProj (SimpleClass.unit ℂ (Fib complexDatum)) (Fib.obj complexDatum 1) = 0 :=
  Fib.chargeProj_unit_tau (Iso.refl _)

end Anyon.ChargeSanity
