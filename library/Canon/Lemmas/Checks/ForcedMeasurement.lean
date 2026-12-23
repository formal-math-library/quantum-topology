/-
Unit vectors that span the states of two anyons; the vectors of the Fibonacci category.
-/
import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.FSymbol.Orthonormal
import Canon.Lemmas.TensorCat.FusionRules
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Unit vectors for the states of two anyons

* `FurtherTheorems.ForcedMeasurement.exists_unit_vectors`: in a C*-fusion category without fusion
  multiplicities there are unit vectors that span the states of two anyons.
* `FurtherTheorems.ForcedMeasurement.fib_stateInner`: the overlap of two trees of three Fibonacci
  anyons.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace FurtherTheorems.ForcedMeasurement

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [IsFusion ℂ C]

/-- A state of a simple object is a unit state exactly when it is an isometry. -/
theorem isUnitState_iff [IsCStarFusion C] {t X : C} [Simple t] {v : t ⟶ X} :
    IsUnitState v ↔ v ≫ dagger v = 𝟙 t := by
  constructor
  · intro hv
    have h1 := Complex.nonneg_iff.mp (daggerInner_self_nonneg v)
    have h2 : daggerInner v v = 1 := Complex.ext hv (by simp [← h1.2])
    rw [comp_dagger_eq_daggerInner_smul, h2, one_smul]
  · intro hv
    rw [IsUnitState, stateNormSq, stateInner, daggerInner, hv, endScalar_id (k := ℂ) (id_nonzero t),
      Complex.one_re]

omit [DaggerCategory C] in
/-- There are no states of charge `c` if `c` does not occur in `a ⊗ b`. -/
theorem eq_zero_of_fusionCoeff {a b c : C} (h : fusionCoeff ℂ a b c = 0) (u : c ⟶ a ⊗ b) :
    u = 0 := by
  have : Module.Finite ℂ (c ⟶ a ⊗ b) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  exact Subsingleton.elim (h := Module.finrank_zero_iff.1 h) _ _

/-- Where no fusion multiplicity exceeds one, unit vectors span the states of two anyons. -/
theorem exists_unit_vectors [IsCStarFusion C]
    (h : ∀ a b c : C, Simple a → Simple b → Simple c → fusionCoeff ℂ a b c ≤ 1) :
    ∃ v : ∀ a b c : C, c ⟶ a ⊗ b, ∀ a b c, Simple a → Simple b → Simple c →
      (fusionCoeff ℂ a b c ≠ 0 → IsUnitState (v a b c)) ∧
        ∀ u : c ⟶ a ⊗ b, ∃ z : ℂ, u = z • v a b c := by
  have key : ∀ a b c : C, ∃ v : c ⟶ a ⊗ b, Simple a → Simple b → Simple c →
      (fusionCoeff ℂ a b c ≠ 0 → IsUnitState v) ∧ ∀ u : c ⟶ a ⊗ b, ∃ z : ℂ, u = z • v := by
    intro a b c
    by_cases hs : Simple a ∧ Simple b ∧ Simple c
    · obtain ⟨ha, hb, hc⟩ := hs
      obtain ⟨v, hv, hspan, -⟩ := exists_orthonormal_hom c (a ⊗ b)
      rcases Nat.eq_zero_or_pos (fusionCoeff ℂ a b c) with h0 | h0
      · exact ⟨0, fun _ _ _ => ⟨fun h1 => absurd h0 h1, fun u =>
          ⟨0, (eq_zero_of_fusionCoeff h0 u).trans (zero_smul ℂ _).symm⟩⟩⟩
      · have h1 : fusionCoeff ℂ a b c = 1 := le_antisymm (h a b c ha hb hc) h0
        refine ⟨v ⟨0, h0⟩, fun _ _ _ => ⟨fun _ => isUnitState_iff.2
          ((hv _ _).trans (if_pos rfl)), fun u => ⟨daggerInner u (v ⟨0, h0⟩), ?_⟩⟩⟩
        have h2 := hspan u
        rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (Module.finrank ℂ (c ⟶ a ⊗ b)))] at h2
        · rw [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp] at h2
          exact h2.symm
        · intro i _ hi
          refine absurd (Fin.ext ?_) hi
          have := i.isLt
          change i.val < fusionCoeff ℂ a b c at this
          simp
          omega
        · intro h3
          exact absurd (Finset.mem_univ _) h3
    · exact ⟨0, fun ha hb hc => absurd ⟨ha, hb, hc⟩ hs⟩
  choose v hv using key
  exact ⟨v, hv⟩

/-- Of two states, one a unit state that spans, the other a unit state too, one is a phase times
the other. -/
theorem exists_phase [IsCStarFusion C] {t X : C} [Simple t] {v w : t ⟶ X} (hv : IsUnitState v)
    (hw : IsUnitState w) (h : ∃ z : ℂ, v = z • w) : ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • w := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_, hz⟩
  have h1 := isUnitState_iff.1 hv
  rw [hz, dagger_smul, Linear.smul_comp, Linear.comp_smul, isUnitState_iff.1 hw, smul_smul] at h1
  have h2 := smul_id_injective ℂ (id_nonzero t) (h1.trans (one_smul ℂ _).symm)
  rw [Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h2

/-- Multiples of the vectors multiply the overlap of two trees. -/
theorem stateInner_smul {a b c d e f : C} [Simple d] (z₁ z₂ z₃ z₄ : ℂ)
    (v₁ : d ⟶ a ⊗ f) (v₂ : f ⟶ b ⊗ c) (v₃ : d ⟶ e ⊗ c) (v₄ : e ⟶ a ⊗ b) :
    stateInner ((z₁ • v₁) ≫ a ◁ (z₂ • v₂)) ((z₃ • v₃) ≫ (z₄ • v₄) ▷ c ≫ (α_ a b c).hom) =
      starRingEnd ℂ (z₁ * z₂) * (z₃ * z₄) *
        stateInner (v₁ ≫ a ◁ v₂) (v₃ ≫ v₄ ▷ c ≫ (α_ a b c).hom) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul, stateInner, daggerInner_smul_left, daggerInner_smul_right, map_mul]
  ring

/-- A tree made of unit vectors is not zero. -/
theorem tree_ne_zero [IsCStarFusion C] {a b c d e : C} [Simple d] [Simple e] {v : d ⟶ e ⊗ c}
    {w : e ⟶ a ⊗ b} (hv : IsUnitState v) (hw : IsUnitState w) :
    v ≫ w ▷ c ≫ (α_ a b c).hom ≠ 0 := fun h0 => by
  have h : v ≫ (w ≫ dagger w) ▷ c ≫ dagger v = 0 := by
    have h1 : v ≫ w ▷ c = 0 := by
      rw [← cancel_mono (α_ a b c).hom, Category.assoc, h0, Limits.zero_comp]
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc, h1, Limits.zero_comp]
  rw [isUnitState_iff.1 hw, id_whiskerRight, Category.id_comp, isUnitState_iff.1 hv] at h
  exact id_nonzero d h

end General

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau FusionMat.Obj.fintype

/-- The fusion multiplicities of the Fibonacci category are at most one. -/
theorem fib_fusionCoeff_le_one (a b c : Fib complexDatum) (_ : Simple a) (_ : Simple b)
    (_ : Simple c) : fusionCoeff ℂ a b c ≤ 1 := by
  obtain ⟨s, ⟨e⟩⟩ := (Fib.realization complexDatum).exists_iso_of_simple
    (Fib.realization_generates complexDatum) a
  obtain ⟨t, ⟨e'⟩⟩ := (Fib.realization complexDatum).exists_iso_of_simple
    (Fib.realization_generates complexDatum) b
  obtain ⟨u, ⟨e''⟩⟩ := (Fib.realization complexDatum).exists_iso_of_simple
    (Fib.realization_generates complexDatum) c
  rw [← fusionCoeff_congr ℂ e e' e'', FSymbol.Realization.fusionCoeff_eq]
  split_ifs <;> omega

/-- Two Fibonacci anyons `τ` can have the charge `τ`. -/
theorem fib_fusionCoeff_tau : fusionCoeff ℂ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)
    (Fib.obj complexDatum 1) ≠ 0 := by
  have h := (Fib.realization complexDatum).fusionCoeff_eq 1 1 1
  rw [if_pos (by decide)] at h
  exact fun h0 => zero_ne_one (h0.symm.trans h)

/-- Two Fibonacci anyons `τ` can be in the vacuum. -/
theorem fib_fusionCoeff_unit : fusionCoeff ℂ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)
    (𝟙_ (Fib complexDatum)) ≠ 0 := by
  have h := (Fib.realization complexDatum).fusionCoeff_eq 1 1 0
  rw [if_pos (by decide)] at h
  exact fun h0 => zero_ne_one (h0.symm.trans h)

/-- The vacuum and the Fibonacci anyon `τ` have the charge `τ`. -/
theorem fib_fusionCoeff_unit_left : fusionCoeff ℂ (𝟙_ (Fib complexDatum)) (Fib.obj complexDatum 1)
    (Fib.obj complexDatum 1) ≠ 0 := by
  have h := (Fib.realization complexDatum).fusionCoeff_eq 0 1 1
  rw [if_pos (by decide)] at h
  exact fun h0 => zero_ne_one (h0.symm.trans h)

/-- The vacuum and the Fibonacci anyon `τ` are not in the vacuum. -/
theorem fib_fusionCoeff_unit_tau : fusionCoeff ℂ (𝟙_ (Fib complexDatum)) (Fib.obj complexDatum 1)
    (𝟙_ (Fib complexDatum)) = 0 := by
  have h := (Fib.realization complexDatum).fusionCoeff_eq 0 1 0
  rwa [if_neg (by decide)] at h

/-- The Fibonacci anyon `τ` is not the vacuum. -/
theorem fib_tau_ne_unit : Fib.obj complexDatum 1 ≠ 𝟙_ (Fib complexDatum) := fun h =>
  absurd ((Fib.realization complexDatum).eq_of_nonempty_iso (s := 1) (t := 0) ⟨eqToIso h⟩)
    (by decide)

open Classical in
/-- The dual basis vectors of the Fibonacci category are the adjoints of its basis vectors. -/
theorem fib_isOrthonormal : (Fib.realization complexDatum).IsOrthonormal := by
  intro s t u
  refine FusionMat.hom_ext fun p i => ?_
  change (if p.2.2 = u ∧ fusion s t u then (1 : ℂ) else 0) =
    starRingEnd ℂ (if p.2.2 = u ∧ fusion s t u then 1 else 0)
  split_ifs <;> simp

/-- The entry `F^{τττ}_τ(1, 1)` is the inverse of the golden ratio. -/
theorem complexDatum_a : complexDatum.a = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  refine zeta_invPhi.trans (congrArg _ ?_)
  rw [Real.cos_pi_div_five, Real.inv_goldenRatio, Real.goldenConj]
  ring

/-- The overlap of the two trees of three Fibonacci anyons `τ` with total charge `τ` and inner
charge `τ`, all four vertices being the unit vector `v`. -/
theorem fib_stateInner {v : Fib.obj complexDatum 1 ⟶
      Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1} (hv : IsUnitState v) :
    stateInner (v ≫ Fib.obj complexDatum 1 ◁ v) (v ≫ v ▷ Fib.obj complexDatum 1 ≫
      (α_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom) =
      ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  let R := Fib.realization complexDatum
  let τ := Fib.obj complexDatum 1
  let w : τ ⟶ τ ⊗ τ := R.v 1 1 1
  have hw : IsUnitState w := isUnitState_iff.2 (by
    change R.v 1 1 1 ≫ dagger (R.v 1 1 1) = _
    rw [← fib_isOrthonormal]
    exact R.v_w 1 1 1 (by decide))
  obtain ⟨z, hz, rfl⟩ := exists_phase hv hw ⟨_, R.eq_coeff_smul_v v⟩
  rw [stateInner_smul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_mul, hz]
  have h : (w ≫ w ▷ τ ≫ (α_ τ τ τ).hom) ≫ dagger (w ≫ τ ◁ w) = R.fSymbol 1 1 1 1 1 1 • 𝟙 τ := by
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, FSymbol.Realization.fSymbol,
      fib_isOrthonormal]
    refine Eq.trans ?_ (R.eq_coeff_smul 1 _)
    simp only [Category.assoc]
    rfl
  rw [stateInner, daggerInner, h, endScalar_smul_id (k := ℂ) (id_nonzero τ),
    Fib.realization_fSymbol, Complex.ofReal_neg, ← complexDatum_a]
  simp [fSymbol, fusion]

end Fibonacci

end FurtherTheorems.ForcedMeasurement
