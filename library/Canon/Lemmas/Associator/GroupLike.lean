import Canon.Associator.Drinfeld
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Group-like series over a commutative ring

A series `Φ` in noncommuting variables is group-like when `Δ Φ = (Φ ⊗ 1) (1 ⊗ Φ)` in the
completion of the tensor square, so the group-like series are closed under products and
inverses and under substitution of linear forms for the variables. Over a commutative
`ℚ`-algebra they are exactly the exponentials of the series all of whose terms are primitive.

## Main results

* `Associator.isGroupLike_iff_comulSeries_eq`: the reformulation in the completed tensor square.
* `Associator.IsGroupLike.mul`, `Associator.IsGroupLike.of_mul_eq_one`: products and inverses.
* `Associator.IsGroupLike.map_lift`: substitution of linear forms.
* `Associator.isGroupLike_iff_exists_eq_exp`: group-like series are exponentials of primitive
  ones.
* `Associator.coe_map_lift_eq_eval`: `Associator.eval` is the substitution into the completion of
  a graded algebra.
-/

open TensorProduct

namespace Associator

variable {k : Type*} [CommRing k] {X : Type*}

/-- The coproduct of a series, taken term by term, in the completed tensor square. -/
noncomputable def comulSeries (k : Type*) [CommRing k] (X : Type*) :
    GradedCompletion (FreeAlgebra.gradedPart k X) →ₐ[k] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule k (FreeAlgebra k X ⊗[k] FreeAlgebra k X))) :=
  GradedCompletion.map (freeComul k X) fun _ _ _ => Submodule.mem_top

/-- The series `Φ ⊗ 1`, taken term by term, in the completed tensor square. -/
noncomputable def leftSeries (k : Type*) [CommRing k] (X : Type*) :
    GradedCompletion (FreeAlgebra.gradedPart k X) →ₐ[k] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule k (FreeAlgebra k X ⊗[k] FreeAlgebra k X))) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft fun _ _ _ => Submodule.mem_top

/-- The series `1 ⊗ Φ`, taken term by term, in the completed tensor square. -/
noncomputable def rightSeries (k : Type*) [CommRing k] (X : Type*) :
    GradedCompletion (FreeAlgebra.gradedPart k X) →ₐ[k] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule k (FreeAlgebra k X ⊗[k] FreeAlgebra k X))) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight fun _ _ _ => Submodule.mem_top

variable {Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k X)}

/-- The series `Φ ⊗ 1` and `1 ⊗ Ψ` commute. -/
theorem commute_leftSeries_rightSeries (Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart k X)) :
    Commute (leftSeries k X Φ) (rightSeries k X Ψ) := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [leftSeries, rightSeries, GradedCompletion.component_map, Prod.fst_swap, Prod.snd_swap,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A series is group-like exactly when its constant term is `1` and its coproduct is
`(Φ ⊗ 1) (1 ⊗ Φ)`. -/
theorem isGroupLike_iff_comulSeries_eq :
    IsGroupLike Φ ↔ GradedCompletion.component (FreeAlgebra.gradedPart k X) 0 Φ = 1 ∧
      comulSeries k X Φ = leftSeries k X Φ * rightSeries k X Φ := by
  have key : ∀ d, GradedCompletion.component _ d (leftSeries k X Φ * rightSeries k X Φ) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component (FreeAlgebra.gradedPart k X) p.1 Φ ⊗ₜ[k]
          GradedCompletion.component (FreeAlgebra.gradedPart k X) p.2 Φ := fun d => by
    rw [GradedCompletion.component_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [leftSeries, rightSeries, GradedCompletion.component_map,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, GradedCompletion.ext fun d => ?_⟩
    rw [comulSeries, GradedCompletion.component_map, h d, key]
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun d => ?_⟩
    rw [← key, ← h, comulSeries, GradedCompletion.component_map]

/-- A product of group-like series is group-like. -/
theorem IsGroupLike.mul (hΦ : IsGroupLike Φ) (hΨ : IsGroupLike Ψ) : IsGroupLike (Φ * Ψ) := by
  rw [isGroupLike_iff_comulSeries_eq] at hΦ hΨ ⊢
  refine ⟨by rw [GradedCompletion.component_zero_mul, hΦ.1, hΨ.1, one_mul], ?_⟩
  rw [map_mul, hΦ.2, hΨ.2, map_mul, map_mul, mul_assoc, mul_assoc,
    ← mul_assoc (rightSeries k X Φ), ← (commute_leftSeries_rightSeries Ψ Φ).eq, mul_assoc]

/-- An inverse of a group-like series is group-like. -/
theorem IsGroupLike.of_mul_eq_one (hΦ : IsGroupLike Φ) (h : Φ * Ψ = 1) (h' : Ψ * Φ = 1) :
    IsGroupLike Ψ := by
  rw [isGroupLike_iff_comulSeries_eq] at hΦ ⊢
  refine ⟨?_, ?_⟩
  · have h0 := congrArg (GradedCompletion.component (FreeAlgebra.gradedPart k X) 0) h
    rwa [GradedCompletion.component_zero_mul, hΦ.1, one_mul,
      GradedCompletion.component_zero_one] at h0
  · have h1 : comulSeries k X Ψ * (leftSeries k X Φ * rightSeries k X Φ) = 1 := by
      rw [← hΦ.2, ← map_mul, h', map_one]
    have h2 : (leftSeries k X Φ * rightSeries k X Φ) *
        (leftSeries k X Ψ * rightSeries k X Ψ) = 1 := by
      rw [mul_assoc, ← mul_assoc (rightSeries k X Φ), ← (commute_leftSeries_rightSeries Ψ Φ).eq,
        mul_assoc, ← map_mul (rightSeries k X), h, map_one, mul_one, ← map_mul, h, map_one]
    exact left_inv_eq_right_inv h1 h2

/-- An algebra map out of the free algebra that sends every variable to a linear form keeps the
degree. -/
theorem lift_mem_gradedPart {Y : Type*} {ℓ : X → FreeAlgebra k Y}
    (hℓ : ∀ x, ℓ x ∈ FreeAlgebra.gradedPart k Y 1) :
    ∀ d, ∀ a ∈ FreeAlgebra.gradedPart k X d,
      FreeAlgebra.lift k ℓ a ∈ FreeAlgebra.gradedPart k Y d := by
  intro d a ha
  have h : FreeAlgebra.lift k ℓ a ∈
      (FreeAlgebra.gradedPart k X d).map (FreeAlgebra.lift k ℓ).toLinearMap := ⟨a, ha, rfl⟩
  rw [FreeAlgebra.gradedPart, Submodule.map_pow, Submodule.map_span] at h
  rw [FreeAlgebra.gradedPart]
  refine pow_le_pow_left' (Submodule.span_le.2 ?_) d h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have h1 := hℓ x
  rw [FreeAlgebra.gradedPart, pow_one] at h1
  simpa using h1

/-- A linear form is primitive. -/
theorem freeComul_of_mem_gradedPart_one {a : FreeAlgebra k X}
    (ha : a ∈ FreeAlgebra.gradedPart k X 1) : freeComul k X a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a := by
  rw [FreeAlgebra.gradedPart, pow_one] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    simp [freeComul]
  | zero => simp
  | add a b _ _ iha ihb =>
    rw [map_add, iha, ihb, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | smul r a _ iha =>
    rw [map_smul, iha, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- A group-like series stays group-like when linear forms are put for the variables. -/
theorem IsGroupLike.map_lift {Y : Type*} {ℓ : X → FreeAlgebra k Y}
    (hℓ : ∀ x, ℓ x ∈ FreeAlgebra.gradedPart k Y 1) (hΦ : IsGroupLike Φ) :
    IsGroupLike (GradedCompletion.map (FreeAlgebra.lift k ℓ) (lift_mem_gradedPart hℓ) Φ) := by
  have hD : (freeComul k Y).comp (FreeAlgebra.lift k ℓ) =
      (Algebra.TensorProduct.map (FreeAlgebra.lift k ℓ) (FreeAlgebra.lift k ℓ)).comp
        (freeComul k X) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, freeComul_of_mem_gradedPart_one (hℓ x)]
    simp [freeComul]
  refine ⟨?_, fun d => ?_⟩
  · rw [GradedCompletion.component_map, hΦ.component_zero, map_one]
  · simp only [GradedCompletion.component_map]
    have h := DFunLike.congr_fun hD (GradedCompletion.component (FreeAlgebra.gradedPart k X) d Φ)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hΦ.comul_component d, map_sum] at h
    rw [h]
    rfl

/-- Over a commutative `ℚ`-algebra a series is group-like exactly when it is the exponential of
a series without constant term all of whose terms are primitive. -/
theorem isGroupLike_iff_exists_eq_exp [Algebra ℚ k] :
    IsGroupLike Φ ↔ ∃ f : GradedCompletion (FreeAlgebra.gradedPart k X),
      GradedCompletion.component (FreeAlgebra.gradedPart k X) 0 f = 0 ∧
      (∀ d, freeComul k X (GradedCompletion.component (FreeAlgebra.gradedPart k X) d f) =
        GradedCompletion.component (FreeAlgebra.gradedPart k X) d f ⊗ₜ[k] 1 +
          1 ⊗ₜ[k] GradedCompletion.component (FreeAlgebra.gradedPart k X) d f) ∧
      Φ = GradedCompletion.exp f := by
  constructor
  · intro h
    rw [isGroupLike_iff_comulSeries_eq] at h
    refine ⟨GradedCompletion.log Φ, GradedCompletion.component_zero_log Φ, fun d => ?_,
      (GradedCompletion.exp_log h.1).symm⟩
    have e : comulSeries k X (GradedCompletion.log Φ) =
        leftSeries k X (GradedCompletion.log Φ) + rightSeries k X (GradedCompletion.log Φ) := by
      have e1 : comulSeries k X (GradedCompletion.log Φ) =
          GradedCompletion.log (comulSeries k X Φ) := GradedCompletion.map_log _ _ Φ
      have e2 : leftSeries k X (GradedCompletion.log Φ) =
          GradedCompletion.log (leftSeries k X Φ) := GradedCompletion.map_log _ _ Φ
      have e3 : rightSeries k X (GradedCompletion.log Φ) =
          GradedCompletion.log (rightSeries k X Φ) := GradedCompletion.map_log _ _ Φ
      rw [e1, e2, e3, h.2]
      refine GradedCompletion.log_mul ?_ ?_ (commute_leftSeries_rightSeries Φ Φ)
      · rw [leftSeries, GradedCompletion.component_map, h.1, map_one]
      · rw [rightSeries, GradedCompletion.component_map, h.1, map_one]
    simpa only [comulSeries, leftSeries, rightSeries, map_add, GradedCompletion.component_map,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
      using congrArg (GradedCompletion.component _ d) e
  · rintro ⟨f, hf0, hf, rfl⟩
    rw [isGroupLike_iff_comulSeries_eq]
    refine ⟨GradedCompletion.component_zero_exp f, ?_⟩
    have e : comulSeries k X f = leftSeries k X f + rightSeries k X f := by
      refine GradedCompletion.ext fun d => ?_
      simp only [comulSeries, leftSeries, rightSeries, map_add, GradedCompletion.component_map,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, hf d]
    have e1 : comulSeries k X (GradedCompletion.exp f) =
        GradedCompletion.exp (comulSeries k X f) := GradedCompletion.map_exp _ _ f
    have e2 : leftSeries k X (GradedCompletion.exp f) =
        GradedCompletion.exp (leftSeries k X f) := GradedCompletion.map_exp _ _ f
    have e3 : rightSeries k X (GradedCompletion.exp f) =
        GradedCompletion.exp (rightSeries k X f) := GradedCompletion.map_exp _ _ f
    rw [e1, e2, e3, e]
    refine GradedCompletion.exp_add ?_ ?_ (commute_leftSeries_rightSeries f f)
    · rw [leftSeries, GradedCompletion.component_map, hf0, map_zero]
    · rw [rightSeries, GradedCompletion.component_map, hf0, map_zero]

variable {S : Type*} [Ring S] [Algebra k S] (𝒜 : ℕ → Submodule k S) [SetLike.GradedMonoid 𝒜]

/-- Putting elements of degree one for the variables keeps the degree. -/
theorem lift_mem_graded {g : X → S} (hg : ∀ x, g x ∈ 𝒜 1) :
    ∀ d, ∀ a ∈ FreeAlgebra.gradedPart k X d, FreeAlgebra.lift k g a ∈ 𝒜 d := by
  intro d a ha
  rw [FreeAlgebra.gradedPart] at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
  | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
    have hm' : FreeAlgebra.lift k g m ∈ 𝒜 1 := by
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        simpa using hg i
      | zero => simp
      | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
      | smul r y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ r ihy
    rw [map_mul, Nat.succ_eq_add_one, add_comm]
    exact SetLike.mul_mem_graded hm' ih

/-- For elements `a`, `b` of degree one of a graded algebra, `Associator.eval Φ a b` is the image
of `Φ` under the map of completions induced by the substitution of `a`, `b` for the variables. -/
theorem coe_map_lift_eq_eval {a b : S} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    ((GradedCompletion.map (FreeAlgebra.lift k ![a, b])
        (lift_mem_graded 𝒜 fun x => by fin_cases x <;> simp [ha, hb]) Φ : GradedCompletion 𝒜) :
      PowerSeries S) = eval Φ a b := by
  refine PowerSeries.ext fun d => ?_
  rw [eval, PowerSeries.coeff_map]
  exact GradedCompletion.component_map (FreeAlgebra.lift k ![a, b])
    (lift_mem_graded 𝒜 fun x => by fin_cases x <;> simp [ha, hb]) d Φ

end Associator
