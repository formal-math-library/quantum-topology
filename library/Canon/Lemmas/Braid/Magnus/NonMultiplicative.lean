import Canon.Lemmas.Braid.Magnus.Combing
import Canon.Lemmas.Braid.PureGenerators
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.ChordDiagram.Horizontal

/-!
# The Magnus expansion of pure braids is not multiplicative

On at least three strands there are pure braids `β`, `γ` whose Magnus expansions do not
multiply to the expansion of `β * γ`. For `β = (A 0 1)⁻¹` and `γ = A 0 2` on three strands, the
combed form of `β * γ` has the free factor `(x₀ x₁) x₀ (x₀ x₁)⁻¹`, so that with `a = u₀₁`,
`b = u₁₂`, `c = u₀₂` multiplicativity would give `(1 + a)(1 + c)(1 + b)(1 + c) =
(1 + c)(1 + a)(1 + c)(1 + b)`; the terms of degree three of the two sides differ, as a
representation of the algebra of horizontal chord diagrams by matrices shows. Adding straight
strands gives examples on more strands.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The terms of `1 + a` for a homogeneous element `a` of degree one. -/
theorem component_one_add_ofHomogeneous (a : 𝒜 1) (d : ℕ) :
    component 𝒜 d (1 + ofHomogeneous 𝒜 1 a) =
      if d = 0 then 1 else if d = 1 then (a : A) else 0 := by
  rw [map_add, component_one, component_ofHomogeneous]
  rcases d with _ | _ | d <;> simp

/-- Multiplying a series on the left by `1 + a`, for a homogeneous element `a` of degree one,
adds to each term the product of `a` and the preceding term. -/
theorem component_one_add_ofHomogeneous_mul (a : 𝒜 1) (y : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d ((1 + ofHomogeneous 𝒜 1 a) * y) =
      component 𝒜 d y + if d = 0 then 0 else (a : A) * component 𝒜 (d - 1) y := by
  have hm : ((ofHomogeneous 𝒜 1 a : GradedCompletion 𝒜) : PowerSeries A) = C (a : A) * X := by
    change monomial 1 (a : A) = _
    rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [add_mul, one_mul, map_add]
  congr 1
  change coeff d (((ofHomogeneous 𝒜 1 a : GradedCompletion 𝒜) : PowerSeries A) *
    (y : PowerSeries A)) = _
  rw [hm, mul_assoc, coeff_C_mul]
  rcases d with _ | d
  · rw [if_pos rfl, coeff_zero_X_mul, mul_zero]
  · rw [if_neg (Nat.succ_ne_zero d), coeff_succ_X_mul]
    rfl

/-- The terms of degree three of a product `(1 + p)(1 + q)(1 + r)(1 + s)` with `p`, `q`, `r`,
`s` homogeneous of degree one. -/
theorem component_three_one_add_mul (p q r s : 𝒜 1) :
    component 𝒜 3 ((1 + ofHomogeneous 𝒜 1 p) * ((1 + ofHomogeneous 𝒜 1 q) *
      ((1 + ofHomogeneous 𝒜 1 r) * (1 + ofHomogeneous 𝒜 1 s)))) =
      (p : A) * q * r + p * q * s + p * r * s + q * r * s := by
  simp only [component_one_add_ofHomogeneous_mul, component_one_add_ofHomogeneous,
    OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.add_one_sub_one, mul_zero, add_zero,
    one_ne_zero, zero_add, mul_one]
  simp only [mul_add, mul_assoc]
  abel

end GradedCompletion

namespace ChordDiagram.HorizontalAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The map that adds a bare last strand is injective: deleting the last strand undoes it. -/
theorem inclSucc_injective : Function.Injective (inclSucc k n) := by
  have h : (restrict k Fin.castSucc (Fin.castSucc_injective n)).comp (inclSucc k n) =
      AlgHom.id k (HorizontalAlgebra k n) := by
    refine algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    change restrict k Fin.castSucc (Fin.castSucc_injective n) (inclSucc k n (chord k i j hij)) =
      chord k i j hij
    rw [inclSucc_chord, restrict_chord]
  exact Function.LeftInverse.injective (g := restrict k Fin.castSucc (Fin.castSucc_injective n))
    fun x => AlgHom.congr_fun h x

/-- The extension to the completions of the map that adds a bare last strand is injective. -/
theorem inclSuccCompletion_injective : Function.Injective (inclSuccCompletion k n) := by
  intro x y h
  refine GradedCompletion.ext fun d => inclSucc_injective ?_
  rw [← component_inclSuccCompletion, ← component_inclSuccCompletion, h]

/-- The extension of `strandFree k j` to the completions sends the Magnus expansion `1 + X_i`
of a generator to `1 + u_ij`. -/
theorem strandFreeCompletion_magnus_of (j : Fin n) (i : Fin j) :
    strandFreeCompletion k j (FreeGroup.magnus k (Fin j) (FreeGroup.of i)).val =
      1 + GradedCompletion.ofHomogeneous (gradedPart k n) 1
        ⟨chord k (Fin.castLE j.isLt.le i) j (Fin.ne_of_lt (Fin.lt_def.mpr i.isLt)),
          chord_mem_gradedPart_one _ _ _⟩ := by
  rw [FreeGroup.magnus_of, map_add, map_one]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [component_strandFreeCompletion, FreeGroup.magnusVar,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact strandFree_ι k j i
  · exact map_zero _

end ChordDiagram.HorizontalAlgebra

namespace Braid

open BraidGroup Combing ChordDiagram ChordDiagram.HorizontalAlgebra GradedCompletion

variable (R : Type*) [CommRing R]

/-- Adding a straight last strand to a pure braid adds a bare last strand to the diagrams of
its Magnus expansion. -/
theorem magnus_inclSucc {m : ℕ} (p : ↥(PureBraidGroup m)) :
    magnus R (m + 1) (PureBraidGroup.inclSucc m p) =
      inclSuccCompletion R m (magnus R m p) := by
  have h : PureBraidGroup.inclSucc m p = (combing m).symm (SemidirectProduct.inr p) :=
    Subtype.ext (combing_symm_inr m p).symm
  rw [h]
  change magnus R (m + 1) ((combing m).symm ⟨1, p⟩) = _
  rw [magnus_combing_symm, map_one, Units.val_one, map_one, one_mul]

/-- If `Q` has the two-sided inverse `A` and `P * Q = Q * X`, then `A * P = X * A`. -/
private theorem mul_eq_mul_of_mul_eq_mul {M : Type*} [Monoid M] (A P Q X : M)
    (h : P * Q = Q * X) (hAQ : A * Q = 1) (hQA : Q * A = 1) : A * P = X * A :=
  calc A * P = A * P * (Q * A) := by rw [hQA, mul_one]
    _ = A * (P * Q) * A := by simp only [mul_assoc]
    _ = A * (Q * X) * A := by rw [h]
    _ = (A * Q) * X * A := by simp only [mul_assoc]
    _ = X * A := by rw [hAQ, one_mul]

/-- On three strands the Magnus expansion is not multiplicative. -/
theorem exists_magnus_mul_ne_three [Nontrivial R] :
    ∃ β γ : ↥(PureBraidGroup 3), magnus R 3 (β * γ) ≠ magnus R 3 β * magnus R 3 γ := by
  -- the braid `q = (A 0 1)⁻¹` on two strands and the letters of the free group of the last strand
  let q : ↥(PureBraidGroup 2) := (combing 1).symm ⟨(FreeGroup.of 0)⁻¹, 1⟩
  have hq : (q : BraidGroup 2) = (PureBraidGroup.A 0 1)⁻¹ := by
    have h := combing_symm_inl 1 ((FreeGroup.of 0)⁻¹)
    rw [map_inv (freeToBraid 1), freeToBraid_of_eq_A] at h
    exact h
  let x0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let x1 : FreeGroup (Fin 2) := FreeGroup.of 1
  have hmul : (combing 2).symm ⟨1, q⟩ * (combing 2).symm ⟨x0, 1⟩ =
      (combing 2).symm ⟨(x0 * x1) * x0 * (x0 * x1)⁻¹, q⟩ := by
    rw [← map_mul]
    congr 1
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left]
      change 1 * pureArtin 2 q x0 = _
      rw [one_mul, pureArtin_apply, hq]
      exact PureBraidGroup.artin_A_inv_left (by decide)
    · rw [SemidirectProduct.mul_right]
      exact mul_one q
  refine ⟨(combing 2).symm ⟨1, q⟩, (combing 2).symm ⟨x0, 1⟩, ?_⟩
  rw [hmul]
  intro h
  -- the expansions of the three braids
  have hq2 : magnus R 2 q = strandFreeCompletion R (Fin.last 1)
      (FreeGroup.magnus R (Fin 1) (FreeGroup.of 0)⁻¹).val := by
    rw [magnus_combing_symm, magnus_one, map_one, mul_one]
  have hβγ : magnus R 3 ((combing 2).symm ⟨x0 * x1 * x0 * (x0 * x1)⁻¹, q⟩) =
      strandFreeCompletion R (Fin.last 2)
          (FreeGroup.magnus R (Fin 2) (x0 * x1 * x0 * (x0 * x1)⁻¹)).val *
        strandFreeCompletion R (Fin.last 1).castSucc
          (FreeGroup.magnus R (Fin 1) (FreeGroup.of 0)⁻¹).val := by
    rw [magnus_combing_symm, hq2, inclSuccCompletion_strandFreeCompletion]
  have hβ : magnus R 3 ((combing 2).symm ⟨1, q⟩) =
      strandFreeCompletion R (Fin.last 1).castSucc
        (FreeGroup.magnus R (Fin 1) (FreeGroup.of 0)⁻¹).val := by
    rw [magnus_combing_symm, hq2, inclSuccCompletion_strandFreeCompletion,
      map_one (FreeGroup.magnus R (Fin 2)), Units.val_one, map_one, one_mul]
  have hγ : magnus R 3 ((combing 2).symm ⟨x0, 1⟩) =
      strandFreeCompletion R (Fin.last 2) (FreeGroup.magnus R (Fin 2) x0).val := by
    rw [magnus_combing_symm, magnus_one, map_one, mul_one]
  rw [hβγ, hβ, hγ] at h
  -- the series `1 + u`, for the three generators `u`
  let Φ : FreeGroup (Fin 2) → GradedCompletion (gradedPart R 3) := fun w =>
    strandFreeCompletion R (Fin.last 2) (FreeGroup.magnus R (Fin 2) w).val
  let Ψ : FreeGroup (Fin 1) → GradedCompletion (gradedPart R 3) := fun w =>
    strandFreeCompletion R (Fin.last 1).castSucc (FreeGroup.magnus R (Fin 1) w).val
  have hΦ : ∀ a b, Φ (a * b) = Φ a * Φ b := fun a b => by
    change strandFreeCompletion R (Fin.last 2) (FreeGroup.magnus R (Fin 2) (a * b)).val = _
    rw [map_mul, Units.val_mul, map_mul]
  have hΨ : ∀ a b, Ψ (a * b) = Ψ a * Ψ b := fun a b => by
    change strandFreeCompletion R (Fin.last 1).castSucc
      (FreeGroup.magnus R (Fin 1) (a * b)).val = _
    rw [map_mul, Units.val_mul, map_mul]
  have hΨ1 : Ψ 1 = 1 := by
    change strandFreeCompletion R (Fin.last 1).castSucc
      (FreeGroup.magnus R (Fin 1) 1).val = _
    rw [map_one, Units.val_one, map_one]
  have h' : Φ (x0 * x1 * x0 * (x0 * x1)⁻¹) * Ψ (FreeGroup.of 0)⁻¹ =
      Ψ (FreeGroup.of 0)⁻¹ * Φ x0 := h
  have hAQ : Ψ (FreeGroup.of 0) * Ψ (FreeGroup.of 0)⁻¹ = 1 := by
    rw [← hΨ, mul_inv_cancel, hΨ1]
  have hQA : Ψ (FreeGroup.of 0)⁻¹ * Ψ (FreeGroup.of 0) = 1 := by
    rw [← hΨ, inv_mul_cancel, hΨ1]
  have h1 : Ψ (FreeGroup.of 0) * Φ (x0 * x1 * x0 * (x0 * x1)⁻¹) = Φ x0 * Ψ (FreeGroup.of 0) :=
    mul_eq_mul_of_mul_eq_mul _ _ _ _ h' hAQ hQA
  have h2 : Ψ (FreeGroup.of 0) * (Φ x0 * Φ x1 * Φ x0) =
      Φ x0 * Ψ (FreeGroup.of 0) * (Φ x0 * Φ x1) := by
    have e : Φ (x0 * x1 * x0 * (x0 * x1)⁻¹) * (Φ x0 * Φ x1) = Φ x0 * Φ x1 * Φ x0 := by
      rw [← hΦ, ← hΦ, ← hΦ]
      exact congrArg Φ (by group)
    rw [← e, ← mul_assoc, h1]
  have hA : Ψ (FreeGroup.of 0) = 1 + ofHomogeneous (gradedPart R 3) 1
      ⟨chord R 0 1 (by decide), chord_mem_gradedPart_one _ _ _⟩ :=
    strandFreeCompletion_magnus_of (k := R) (Fin.last 1).castSucc (0 : Fin 1)
  have hC : Φ x0 = 1 + ofHomogeneous (gradedPart R 3) 1
      ⟨chord R 0 2 (by decide), chord_mem_gradedPart_one _ _ _⟩ :=
    strandFreeCompletion_magnus_of (k := R) (Fin.last 2) (0 : Fin 2)
  have hB : Φ x1 = 1 + ofHomogeneous (gradedPart R 3) 1
      ⟨chord R 1 2 (by decide), chord_mem_gradedPart_one _ _ _⟩ :=
    strandFreeCompletion_magnus_of (k := R) (Fin.last 2) (1 : Fin 2)
  rw [hA, hC, hB] at h2
  simp only [mul_assoc] at h2
  have h3 := congrArg (component (gradedPart R 3) 3) h2
  rw [component_three_one_add_mul, component_three_one_add_mul] at h3
  -- a representation by matrices tells the two sides apart
  let E : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  let F : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1
  have hE : Commute E (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right E
  have hF : Commute F (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right F
  let T : HorizontalAlgebra R 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
    liftFamily (threeStrandFamily E F (-E - F)) (threeStrandFamily_comm _ _ _)
      (threeStrandFamily_mul_add hE hF)
      (fun a b c d hab hcd h1 h2 h3 h4 =>
        (not_four_distinct_fin_three a b c d hab hcd h1 h2 h3 h4).elim)
  have h01 : T (chord R 0 1 (by decide)) = E := liftFamily_chord _ _ _ _ 0 1 _
  have h12 : T (chord R 1 2 (by decide)) = F := liftFamily_chord _ _ _ _ 1 2 _
  have h02 : T (chord R 0 2 (by decide)) = -E - F := liftFamily_chord _ _ _ _ 0 2 _
  have h4 := congrArg T h3
  simp only [map_add, map_mul, h01, h12, h02] at h4
  have h5 := congrFun (congrFun h4 0) 1
  simp [E, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at h5

/-- On at least three strands the Magnus expansion of pure braids is not multiplicative: there
are pure braids `β`, `γ` with `M (β * γ) ≠ M β * M γ`. -/
theorem exists_magnus_mul_ne [Nontrivial R] (m : ℕ) (hm : 3 ≤ m) :
    ∃ β γ : ↥(PureBraidGroup m), magnus R m (β * γ) ≠ magnus R m β * magnus R m γ := by
  induction m, hm using Nat.le_induction with
  | base => exact exists_magnus_mul_ne_three R
  | succ m _ ih =>
    obtain ⟨β, γ, h⟩ := ih
    refine ⟨PureBraidGroup.inclSucc m β, PureBraidGroup.inclSucc m γ, fun h' => h ?_⟩
    rw [← map_mul, magnus_inclSucc, magnus_inclSucc, magnus_inclSucc, ← map_mul] at h'
    exact inclSuccCompletion_injective h'

end Braid
