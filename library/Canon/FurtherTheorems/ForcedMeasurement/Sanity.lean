/-
Tests of the F-symbols of an anyon model.
-/
import Canon.Anyon.Invariants
import Canon.Anyon.MeasurementOnly.Measurement
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.FSymbol
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.Checks.ForcedMeasurement
import Canon.FurtherTheorems.ForcedMeasurement

/-!
# Tests of the F-symbols of an anyon model

* Basis vectors of the states of two anyons exist exactly when no fusion multiplicity exceeds one,
  and they are unique up to phases. The charge projection is `|a, b; c⟩⟨a, b; c|`.
* The F-symbols are the coefficients of the F-move, which is unitary and satisfies the pentagon
  equation. Their moduli do not depend on the basis vectors, and their squares are probabilities.
* Values: `|[F^{a a* a}_a]_{00}| = 1 / d_a`, and for the Fibonacci anyon
  `[F^{τττ}_τ]_{ττ} = -1 / φ`.
-/

namespace FurtherTheorems.ForcedMeasurement.Sanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C]

/-- There are basis vectors exactly when no fusion multiplicity exceeds one. -/
theorem nonempty_pairBasis_iff : Nonempty (PairBasis C) ↔
    ∀ a b c : C, Simple a → Simple b → Simple c → fusionCoeff ℂ a b c ≤ 1 := by
  constructor
  · rintro ⟨B⟩ a b c _ _ _
    refine finrank_le_one (B.ket a b c) fun u => ?_
    obtain ⟨z, hz⟩ := B.exists_eq_smul_ket a b c u
    exact ⟨z, hz.symm⟩
  · intro h
    obtain ⟨v, hv⟩ := exists_unit_vectors h
    exact ⟨⟨v, fun a b c ha hb hc h => (hv a b c ha hb hc).1 h,
      fun a b c ha hb hc u => (hv a b c ha hb hc).2 u⟩⟩

variable (B : PairBasis C)

/-- A unit state of two anyons is a phase times the basis vector. -/
theorem eq_phase_smul_ket {a b c : C} [Simple a] [Simple b] [Simple c] {v : c ⟶ a ⊗ b}
    (hv : IsUnitState v) : ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • B.ket a b c := by
  have h0 : fusionCoeff ℂ a b c ≠ 0 := fun h => by
    rw [isUnitState_iff, eq_zero_of_fusionCoeff h v, Limits.zero_comp] at hv
    exact id_nonzero c hv.symm
  exact exists_phase hv (B.isUnitState_ket a b c h0) (B.exists_eq_smul_ket a b c v)

/-- The projection onto the charge `c` of the anyons `a`, `b` is `|a, b; c⟩⟨a, b; c|`. -/
theorem chargeProj_eq (a b : C) [Simple a] [Simple b] (c : SimpleClass C) :
    chargeProj c (a ⊗ b) = dagger (B.ket a b c.out) ≫ B.ket a b c.out := by
  refine (chargeProj_unique c _ (fun f => ?_) fun d hd f => ?_).symm
  · by_cases h : fusionCoeff ℂ a b c.out = 0
    · rw [eq_zero_of_fusionCoeff h f, Limits.zero_comp]
    · obtain ⟨z, rfl⟩ := B.exists_eq_smul_ket a b c.out f
      rw [Linear.smul_comp, ← Category.assoc, isUnitState_iff.1 (B.isUnitState_ket a b c.out h),
        Category.id_comp]
  · rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hd (f ≫ dagger _), Limits.zero_comp]

/-- The class `u` occurs in the product of the classes `s` and `t`. -/
def Fuses (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [IsFusion ℂ C] (s t u : SimpleClass C) : Prop :=
  fusionCoeff ℂ s.out t.out u.out ≠ 0

/-- The fusion rules of a model and the basis vectors of pairs, as a realisation of
multiplicity-free fusion rules. -/
noncomputable def realization [Fintype (SimpleClass C)] :
    FSymbol.Realization ℂ C (S := SimpleClass C) (Fuses C) where
  X s := s.out
  v s t u := B.ket s.out t.out u.out
  w s t u := dagger (B.ket s.out t.out u.out)
  coeff s f := endScalar ℂ f
  v_eq_zero s t u h := eq_zero_of_fusionCoeff (not_not.1 h) _
  w_eq_zero s t u h := by rw [eq_zero_of_fusionCoeff (not_not.1 h) (B.ket _ _ _), map_zero]
  v_w s t u h := isUnitState_iff.1 (B.isUnitState_ket _ _ _ h)
  sum_w_v s t := by simp_rw [← chargeProj_eq B, sum_chargeProj]
  hom_eq_zero s t h f := SimpleClass.hom_out_eq_zero_of_ne h f
  eq_coeff_smul s f :=
    (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ s.out) f).symm
  coeff_smul_id s c := endScalar_smul_id (k := ℂ) (id_nonzero _) c

/-- The F-symbols of this realisation are those of the basis vectors. -/
theorem fSymbol_realization [Fintype (SimpleClass C)] (s t u v x y : SimpleClass C) :
    (realization B).fSymbol s t u v x y = B.fSymbol s.out t.out u.out v.out x.out y.out := by
  have h : (B.ket x.out u.out v.out ≫ B.ket s.out t.out x.out ▷ u.out ≫
      (α_ s.out t.out u.out).hom) ≫ dagger (B.ket s.out y.out v.out ≫
        s.out ◁ B.ket t.out u.out y.out) =
      B.ket x.out u.out v.out ≫ B.ket s.out t.out x.out ▷ u.out ≫ (α_ s.out t.out u.out).hom ≫
        s.out ◁ dagger (B.ket t.out u.out y.out) ≫ dagger (B.ket s.out y.out v.out) := by
    simp [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft]
  exact congrArg (endScalar ℂ) h.symm

open Classical in
/-- The F-symbols satisfy the pentagon equation. -/
theorem pentagon_fSymbol [Fintype (SimpleClass C)] :
    Anyon.Pentagon (Fuses C) fun s t u v x y =>
      B.fSymbol s.out t.out u.out v.out x.out y.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h : (realization B).fSymbol = fun s t u v x y =>
      B.fSymbol s.out t.out u.out v.out x.out y.out := by
    funext s t u v x y
    exact fSymbol_realization B s t u v x y
  rw [← h]
  exact (pentagon_iff_fSymbol_pentagon (realization B).fSymbol_supported).2
    (realization B).fSymbol_pentagon

/-- The F-symbols of the inverse F-move are the conjugates of the F-symbols. -/
theorem fSymbolInv_realization [Fintype (SimpleClass C)] (s t u v x y : SimpleClass C) :
    (realization B).fSymbolInv s t u v y x =
      star (B.fSymbol s.out t.out u.out v.out x.out y.out) := by
  have h : B.ket s.out y.out v.out ≫ s.out ◁ B.ket t.out u.out y.out ≫
      (α_ s.out t.out u.out).inv ≫ dagger (B.ket s.out t.out x.out) ▷ u.out ≫
        dagger (B.ket x.out u.out v.out) =
      dagger ((B.ket x.out u.out v.out ≫ B.ket s.out t.out x.out ▷ u.out ≫
        (α_ s.out t.out u.out).hom) ≫ dagger (B.ket s.out y.out v.out ≫
          s.out ◁ B.ket t.out u.out y.out)) := by
    simp [dagger_comp, dagger_dagger, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_associator]
  exact (congrArg (endScalar ℂ) h).trans ((realization B).coeff_dagger v _)

open Classical in
/-- The F-moves are unitary. -/
theorem unitary_fSymbol [Fintype (SimpleClass C)] :
    Anyon.Unitary (Fuses C) fun s t u v x y =>
      B.fSymbol s.out t.out u.out v.out x.out y.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hI := (realization B).fSymbol_isInverse
  have hS := (realization B).fSymbol_supported
  simp only [FSymbol.IsInverse, FSymbol.Supported, fSymbol_realization, fSymbolInv_realization]
    at hI hS
  have h0 : ∀ s t u v x y : SimpleClass C, ¬(Fuses C s y v ∧ Fuses C t u y) →
      B.fSymbol s.out t.out u.out v.out x.out y.out = 0 := fun s t u v x y h =>
    by_contra fun hne => h ⟨(hS s t u v x y hne).2.2.2, (hS s t u v x y hne).2.2.1⟩
  have h1 : ∀ s t u v x y : SimpleClass C, ¬(Fuses C s t x ∧ Fuses C x u v) →
      B.fSymbol s.out t.out u.out v.out x.out y.out = 0 := fun s t u v x y h =>
    by_contra fun hne => h ⟨(hS s t u v x y hne).1, (hS s t u v x y hne).2.1⟩
  refine ⟨fun a b c u e h h' => ?_, fun a b c u e e' hne _ _ _ _ => ?_,
    fun a b c u f h h' => ?_, fun a b c u f f' hne _ _ _ _ => ?_⟩
  · refine (Finset.sum_congr rfl fun f _ => ?_).trans ((hI.1 a b c u e e).trans
      (if_pos ⟨rfl, h, h'⟩))
    split_ifs with hf
    · rfl
    · rw [h0 _ _ _ _ _ _ hf, zero_mul]
  · refine (Finset.sum_congr rfl fun f _ => ?_).trans ((hI.1 a b c u e e').trans
      (if_neg fun h => hne h.1))
    split_ifs with hf
    · rfl
    · rw [h0 _ _ _ _ _ _ hf, zero_mul]
  · refine (Finset.sum_congr rfl fun e _ => ?_).trans ((hI.2 a b c u f f).trans
      (if_pos ⟨rfl, h', h⟩))
    split_ifs with he
    · rfl
    · rw [h1 _ _ _ _ _ _ he, mul_zero]
  · refine (Finset.sum_congr rfl fun e _ => ?_).trans ((hI.2 a b c u f f').trans
      (if_neg fun h => hne h.1))
    split_ifs with he
    · rfl
    · rw [h1 _ _ _ _ _ f' he, mul_zero]

/-- The modulus of an F-symbol does not depend on the choice of the unit vectors. -/
theorem norm_fSymbol {a b c d e f : C} [Simple a] [Simple b] [Simple c] [Simple d] [Simple e]
    [Simple f] {v₁ : d ⟶ a ⊗ f} {v₂ : f ⟶ b ⊗ c} {v₃ : d ⟶ e ⊗ c} {v₄ : e ⟶ a ⊗ b}
    (h₁ : IsUnitState v₁) (h₂ : IsUnitState v₂) (h₃ : IsUnitState v₃) (h₄ : IsUnitState v₄) :
    ‖stateInner (v₁ ≫ a ◁ v₂) (v₃ ≫ v₄ ▷ c ≫ (α_ a b c).hom)‖ = ‖B.fSymbol a b c d e f‖ := by
  obtain ⟨z₁, n₁, rfl⟩ := eq_phase_smul_ket B h₁
  obtain ⟨z₂, n₂, rfl⟩ := eq_phase_smul_ket B h₂
  obtain ⟨z₃, n₃, rfl⟩ := eq_phase_smul_ket B h₃
  obtain ⟨z₄, n₄, rfl⟩ := eq_phase_smul_ket B h₄
  rw [stateInner_smul, norm_mul, norm_mul, RCLike.norm_conj, norm_mul, norm_mul, n₁, n₂, n₃, n₄,
    mul_one, mul_one, one_mul]
  rfl

/-- The F-symbol is the component, in the tree with inner charge `e`, in which the last two anyons
have the charge `f`. -/
theorem tree_comp_dagger {a b c d e f : C} [Simple a] [Simple b] [Simple c] [Simple d] [Simple f] :
    (B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom) ≫ a ◁ dagger (B.ket b c f) =
      B.fSymbol a b c d e f • B.ket a f d := by
  have hF : B.fSymbol a b c d e f = daggerInner ((B.ket e c d ≫ B.ket a b e ▷ c ≫
      (α_ a b c).hom) ≫ a ◁ dagger (B.ket b c f)) (B.ket a f d) := by
    rw [PairBasis.fSymbol, stateInner, daggerInner, dagger_comp,
      IsUnitaryFusion.dagger_whiskerLeft, ← Category.assoc]
    rfl
  rw [hF]
  generalize (B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom) ≫ a ◁ dagger (B.ket b c f) = w
  by_cases h : fusionCoeff ℂ a f d = 0
  · rw [eq_zero_of_fusionCoeff h w, eq_zero_of_fusionCoeff h (B.ket a f d), smul_zero]
  · obtain ⟨z, hz⟩ := B.exists_eq_smul_ket a f d w
    rw [hz, daggerInner_smul_left, daggerInner, isUnitState_iff.1 (B.isUnitState_ket _ _ _ h),
      endScalar_id (k := ℂ) (id_nonzero d), mul_one]

/-- The **F-move**: the tree in which the first two anyons have the charge `e` is the sum of the
F-symbols times the trees in which the last two have the charge `f`. -/
theorem fMove [Fintype (SimpleClass C)] (a b c d e : C) [Simple a] [Simple b] [Simple c]
    [Simple d] :
    B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom =
      ∑ f : SimpleClass C, B.fSymbol a b c d e f.out •
        (B.ket a f.out d ≫ a ◁ B.ket b c f.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h : ∀ w : d ⟶ a ⊗ (b ⊗ c), w = ∑ f : SimpleClass C, w ≫ a ◁ chargeProj f (b ⊗ c) :=
    fun w => by rw [← Preadditive.comp_sum, ← whiskerLeft_sum, sum_chargeProj, whiskerLeft_id,
      Category.comp_id]
  refine (h _).trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [chargeProj_eq B, whiskerLeft_comp, ← Category.assoc, tree_comp_dagger, Linear.smul_comp]

/-- If the first anyon is the vacuum, the F-move has one term. -/
theorem fMove_unit {b c d : C} [Simple (𝟙_ C)] [Simple b] [Simple c] [Simple d] :
    B.ket b c d ≫ B.ket (𝟙_ C) b b ▷ c ≫ (α_ (𝟙_ C) b c).hom =
      B.fSymbol (𝟙_ C) b c d b d • (B.ket (𝟙_ C) d d ≫ 𝟙_ C ◁ B.ket b c d) := by
  rw [← Linear.smul_comp, ← tree_comp_dagger]
  generalize B.ket b c d ≫ B.ket (𝟙_ C) b b ▷ c ≫ (α_ (𝟙_ C) b c).hom = w
  have key : (w ≫ (λ_ (b ⊗ c)).hom) ≫ dagger (B.ket b c d) ≫ B.ket b c d =
      w ≫ (λ_ (b ⊗ c)).hom := by
    by_cases h : fusionCoeff ℂ b c d = 0
    · rw [eq_zero_of_fusionCoeff h (w ≫ _), Limits.zero_comp]
    · obtain ⟨z, hz⟩ := B.exists_eq_smul_ket b c d (w ≫ (λ_ (b ⊗ c)).hom)
      rw [hz, Linear.smul_comp, ← Category.assoc, isUnitState_iff.1 (B.isUnitState_ket _ _ _ h),
        Category.id_comp]
  rw [← cancel_mono (λ_ (b ⊗ c)).hom, ← key]
  simp

/-- A measurement of the last two anyons gives the charge `f` with probability `|[F^{abc}_d]_{ef}|²`
if the first two have the charge `e`. -/
theorem outcomeProbability_eq {a b c d e : C} [Simple a] [Simple b] [Simple c] [Simple d]
    (f : SimpleClass C) :
    outcomeProbability stateInner (fun φ => φ ≫ a ◁ chargeProj f (b ⊗ c))
      (B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom) = ‖B.fSymbol a b c d e f.out‖ ^ 2 := by
  have hF := tree_comp_dagger B (a := a) (b := b) (c := c) (d := d) (e := e) (f := f.out)
  revert hF
  generalize B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom = v
  intro hF
  have hP : stateInner v (v ≫ a ◁ chargeProj f (b ⊗ c)) =
      daggerInner (v ≫ a ◁ dagger (B.ket b c f.out)) (v ≫ a ◁ dagger (B.ket b c f.out)) := by
    rw [stateInner, daggerInner, daggerInner, chargeProj_eq B, dagger_comp v,
      IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger, whiskerLeft_comp]
    simp only [Category.assoc]
  rw [outcomeProbability, hP, hF, daggerInner_smul_left, daggerInner_smul_right]
  by_cases h : fusionCoeff ℂ a f.out d = 0
  · have h0 := eq_zero_of_fusionCoeff h (B.ket a f.out d)
    simp [PairBasis.fSymbol, h0, stateInner, daggerInner, endScalar_zero]
  · rw [daggerInner, isUnitState_iff.1 (B.isUnitState_ket _ _ _ h),
      endScalar_id (k := ℂ) (id_nonzero d), mul_one, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

/-- The F-symbol of the vacuum, `|[F^{a a* a}_a]_{00}| = 1 / d_a`. -/
theorem norm_fSymbol_vacuum {a : C} [Simple a] (p : UnitaryDual a) :
    ‖B.fSymbol a p.dual a a (𝟙_ C) (𝟙_ C)‖ = 1 / p.dim := by
  have := IsFusion.simple_unit ℂ C
  have hd : Simple p.dual :=
    have := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual
  have h₁ : IsUnitState (ρ_ a).inv := isUnitState_iff.2 (by
    rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id])
  have h₃ : IsUnitState (λ_ a).inv := isUnitState_iff.2 (by
    rw [IsUnitaryFusion.dagger_leftUnitor_inv, Iso.inv_hom_id])
  rw [← norm_fSymbol B h₁ (isUnitState_iff.2 p.unitPair'_isometry) h₃
    (isUnitState_iff.2 p.unitPair_isometry)]
  have h : ((λ_ a).inv ≫ p.unitPair ▷ a ≫ (α_ a p.dual a).hom) ≫
      dagger ((ρ_ a).inv ≫ a ◁ p.unitPair') = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a := by
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv,
      ← p.unitPair_snake]
    simp only [Category.assoc]
  rw [stateInner, daggerInner, h, endScalar_smul_id (k := ℂ) (id_nonzero a), Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 p.dim_pos.le), one_div]

end General

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- The Fibonacci category has basis vectors. -/
theorem fib_nonempty : Nonempty (PairBasis (Fib complexDatum)) :=
  nonempty_pairBasis_iff.2 fib_fusionCoeff_le_one

/-- For the Fibonacci anyon `[F^{τττ}_τ]_{ττ} = -1 / φ`, with `φ` the golden ratio. -/
theorem fib_fSymbol (B : PairBasis (Fib complexDatum)) :
    B.fSymbol (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)
      (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) =
      ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) :=
  fib_stateInner (B.isUnitState_ket _ _ _ fib_fusionCoeff_tau)

/-- Two Fibonacci anyons `τ` in the vacuum, beside the vacuum: the F-move has one term. -/
theorem fib_fMove_unit [Simple (𝟙_ (Fib complexDatum))] (B : PairBasis (Fib complexDatum)) :
    B.ket (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (𝟙_ _) ≫
        B.ket (𝟙_ _) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) ▷ Fib.obj complexDatum 1 ≫
          (α_ (𝟙_ _) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom =
      B.fSymbol (𝟙_ _) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (𝟙_ _)
          (Fib.obj complexDatum 1) (𝟙_ _) •
        (B.ket (𝟙_ _) (𝟙_ _) (𝟙_ _) ≫
          𝟙_ _ ◁ B.ket (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (𝟙_ _)) :=
  fMove_unit B

end Fibonacci

end FurtherTheorems.ForcedMeasurement.Sanity
