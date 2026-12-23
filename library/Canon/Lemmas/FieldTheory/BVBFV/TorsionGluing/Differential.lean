/-
The differential and the identification of a gluing on classes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Sequence

/-!
# The differential and the identification on classes

On the residual fields of two pieces the differential of the seam is, up to signs, the connecting
map of the sequence of the gluing and its transpose, and a compatible identification is
restriction on one component, with the other component determined by the pairings.

## Main results

* `BVBFV.IsGluingSequence.exists_differential_residualA`, `exists_differential_residualB`.
* `BVBFV.IsGluingSequence.identification_residualA`, `identification_residualB`.
-/

open scoped Manifold ContDiff
open Manifold Module AlgebraicTopology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A Koszul sign has absolute value one. -/
theorem abs_koszulSign (g h : ℤ) : |koszulSign ℝ g h| = 1 := by
  rcases Int.units_eq_one_or (g * h).negOnePow with e | e <;> simp [koszulSign, e]

theorem abs_seamSign (n q p : ℕ) : |seamSign n q p| = 1 := by
  simp [seamSign]

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}

/-- The pairing of a class `a` with a class `b`, in this order. -/
theorem IsResidualPairing.apply_classes_symm {P : PolarisedManifold n}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) {p q : ℕ} (x : P.cohomologyA p) (y : P.cohomologyB q) :
    b (1 - p) ((n : ℤ) - 1 - q) (residualA P p x) (residualB P q y) =
      (-1) ^ (1 + n * (1 + p)) * classPairing P p q y x :=
  (hb.1 _ _ _ _).trans (hb.apply_classes x y)

/-- Two vectors of the pieces with the same pairings with all classes are equal. -/
theorem eq_of_pairForm_classes (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {g : ℤ} {v v' : PairResidual P₁ P₂ g}
    (hA₁ : ∀ (p : ℕ) x, pairForm b₁ b₂ g (1 - p) v (residualA P₁ p x, 0) =
      pairForm b₁ b₂ g (1 - p) v' (residualA P₁ p x, 0))
    (hB₁ : ∀ (q : ℕ) y, pairForm b₁ b₂ g ((n : ℤ) - 1 - q) v (residualB P₁ q y, 0) =
      pairForm b₁ b₂ g ((n : ℤ) - 1 - q) v' (residualB P₁ q y, 0))
    (hA₂ : ∀ (p : ℕ) x, pairForm b₁ b₂ g (1 - p) v (0, residualA P₂ p x) =
      pairForm b₁ b₂ g (1 - p) v' (0, residualA P₂ p x))
    (hB₂ : ∀ (q : ℕ) y, pairForm b₁ b₂ g ((n : ℤ) - 1 - q) v (0, residualB P₂ q y) =
      pairForm b₁ b₂ g ((n : ℤ) - 1 - q) v' (0, residualB P₂ q y)) : v = v' := by
  refine sub_eq_zero.1 ((isOddSymplectic_pairForm hb₁.isOddSymplectic
    hb₂.isOddSymplectic).eq_zero_of_forall fun h w => ?_)
  have h₁ := residual_ext P₁ (X := fun _ => ℝ)
    (f := fun h => (pairForm b₁ b₂ g h v).comp (LinearMap.inl ℝ _ _))
    (f' := fun h => (pairForm b₁ b₂ g h v').comp (LinearMap.inl ℝ _ _)) hA₁ hB₁
  have h₂ := residual_ext P₂ (X := fun _ => ℝ)
    (f := fun h => (pairForm b₁ b₂ g h v).comp (LinearMap.inr ℝ _ _))
    (f' := fun h => (pairForm b₁ b₂ g h v').comp (LinearMap.inr ℝ _ _)) hA₂ hB₂
  have e₁ : pairForm b₁ b₂ g h v (w.1, 0) = pairForm b₁ b₂ g h v' (w.1, 0) :=
    LinearMap.congr_fun (congrFun h₁ h) w.1
  have e₂ : pairForm b₁ b₂ g h v (0, w.2) = pairForm b₁ b₂ g h v' (0, w.2) :=
    LinearMap.congr_fun (congrFun h₂ h) w.2
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    show w = (w.1, 0) + (0, w.2) by simp, map_add, map_add, e₁, e₂]

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P)

/-- The form of the seam on a `b₂` and an `a₁`. -/
theorem seamBilin_residualB_residualA (p q : ℕ) (y : P₂.cohomologyB q)
    (x : P₁.cohomologyA p) :
    G.seamBilin ((n : ℤ) - 1 - q) (1 - p) (0, residualB P₂ q y) (residualA P₁ p x, 0) =
      seamSign n q p * G.classSeamPairing p q y x := by
  rw [seamBilin_apply, G.seamLinear_eq_zero (g := 1 - (p : ℤ)) fun p' q' _ _ _ => by simp,
    mul_zero, add_zero, G.seamLinear_apply (q := q) (p := p) (by ring) (by ring)]
  exact congrArg₂ (fun y x => seamSign n q p * G.classSeamPairing p q y x)
    (componentB_residualB P₂ q y) (componentA_residualA P₁ p x)

/-- The form of the seam does not see two classes `a₁`. -/
theorem seamBilin_residualA_residualA (p p' : ℕ) (x : P₁.cohomologyA p)
    (x' : P₁.cohomologyA p') :
    G.seamBilin (1 - p) (1 - p') (residualA P₁ p x, 0) (residualA P₁ p' x', 0) = 0 := by
  rw [seamBilin_apply, G.seamLinear_eq_zero fun p' q' _ _ _ => by simp,
    G.seamLinear_eq_zero fun p' q' _ _ _ => by simp, mul_zero, add_zero]

/-- The form of the seam does not see two classes `b₂`. -/
theorem seamBilin_residualB_residualB (q q' : ℕ) (y : P₂.cohomologyB q)
    (y' : P₂.cohomologyB q') :
    G.seamBilin ((n : ℤ) - 1 - q) ((n : ℤ) - 1 - q') (0, residualB P₂ q y)
      (0, residualB P₂ q' y') = 0 := by
  rw [seamBilin_apply, G.seamLinear_eq_zero fun p' q' _ _ _ => by simp,
    G.seamLinear_eq_zero fun p' q' _ _ _ => by simp, mul_zero, add_zero]

end BoundaryGluing

variable {G : BoundaryGluing P₁ P₂ P}
  {a : ∀ q, relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q}
  {b' : ∀ q, relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q}
  {δ : ∀ q, relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) (q + 1)}
  {aR : ∀ q, P₂.cohomologyA q →ₗ[ℝ] P.cohomologyA q}
  {bR : ∀ q, P.cohomologyA q →ₗ[ℝ] P₁.cohomologyA q}
  {δR : ∀ q, P₁.cohomologyA q →ₗ[ℝ] P₂.cohomologyA (q + 1)}
  (hG : IsGluingSequence G a b' δ aR bR δR)
  (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)

include hDQ in
theorem pairForm_differential {g k h : ℤ} (hk : k = g - 1) (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    pairForm b₁ b₂ k h (D g k v) w = G.seamBilin g h v w := by
  subst hk
  exact hDQ g h v w

namespace IsGluingSequence

include hG hb₁ hb₂ hDQ in
/-- **The differential on `a₁`** is the connecting map, up to sign. -/
theorem exists_differential_residualA {j : ℕ} (hj : j ≤ n) : ∃ c : ℝ, |c| = 1 ∧
    ∀ x, D (1 - j) (1 - (j + 1 : ℕ)) (residualA P₁ j x, 0) =
      c • ((0, residualA P₂ (j + 1) (δR j x)) : PairResidual P₁ P₂ (1 - (j + 1 : ℕ))) := by
  obtain ⟨c₀, hc₀, hcon⟩ := hG.connecting j (n - j) (by omega)
  set s : ℝ := (-1) ^ (1 + n * (1 + (j + 1)))
  have hs : s * s = 1 := by rw [← mul_pow]; norm_num
  have hc2 : c₀ * c₀ = 1 := by rw [← abs_mul_abs_self, hc₀, one_mul]
  refine ⟨koszulSign ℝ (1 - (j : ℤ)) ((n : ℤ) - 1 - (n - j : ℕ)) * seamSign n (n - j) j * s * c₀,
    by simp [abs_mul, abs_koszulSign, abs_seamSign, s, hc₀], fun x => ?_⟩
  refine eq_of_pairForm_classes hb₁ hb₂ (fun p x' => ?_) (fun q y => ?_) (fun p x' => ?_)
    fun q y => ?_ <;>
    rw [pairForm_differential hDQ (by push_cast; ring), map_smul, LinearMap.smul_apply,
      pairForm_apply, smul_eq_mul]
  · rw [G.seamBilin_residualA_residualA]
    simp
  · rw [G.seamBilin_eq_zero_of_seamPart (Or.inr rfl)]
    simp
  · rw [G.seamBilin_eq_zero_of_seamPart (Or.inr rfl)]
    rw [hb₂.apply_eq_zero (Or.inr ⟨rfl, rfl⟩)]
    simp
  · simp only [map_zero, zero_add]
    rw [hb₂.apply_classes_symm,
      G.seamBilin_symm (1 - j) ((n : ℤ) - 1 - q), G.seamBilin_residualB_residualA]
    by_cases hq : q = n - j
    · subst hq
      rw [hcon]
      linear_combination (-(koszulSign ℝ (1 - (j : ℤ)) ((n : ℤ) - 1 - (n - j : ℕ))) *
        seamSign n (n - j) j * G.classSeamPairing j (n - j) y x) * (c₀ * c₀ * hs + hc2)
    · rw [G.classSeamPairing_eq_zero (by omega), classPairing_eq_zero P₂ (by omega)]
      simp

include hG hb₁ hb₂ hDQ in
/-- **The differential on `b₂`** is the transpose of the connecting map, up to sign. -/
theorem exists_differential_residualB {j q q' : ℕ} (hq : q + (j + 1) = n + 1)
    (hq' : q' + j = n + 1) : ∃ c : ℝ, |c| = 1 ∧
    ∀ y w, (∀ x, classPairing P₁ j q' w x = classPairing P₂ (j + 1) q y (δR j x)) →
      D ((n : ℤ) - 1 - q) ((n : ℤ) - 1 - q') (0, residualB P₂ q y) =
        c • ((residualB P₁ q' w, 0) : PairResidual P₁ P₂ ((n : ℤ) - 1 - q')) := by
  obtain ⟨c₀, hc₀, hcon⟩ := hG.connecting j q hq
  set s : ℝ := (-1) ^ (1 + n * (1 + j))
  have hs : s * s = 1 := by rw [← mul_pow]; norm_num
  have hc2 : c₀ * c₀ = 1 := by rw [← abs_mul_abs_self, hc₀, one_mul]
  refine ⟨seamSign n q j * s * c₀, by simp [abs_mul, abs_seamSign, s, hc₀],
    fun y w hw => ?_⟩
  refine eq_of_pairForm_classes hb₁ hb₂ (fun p x' => ?_) (fun m y' => ?_) (fun p x' => ?_)
    fun m y' => ?_ <;>
    rw [pairForm_differential hDQ (by omega), map_smul, LinearMap.smul_apply, pairForm_apply,
      smul_eq_mul]
  · simp only [map_zero, add_zero]
    rw [hb₁.apply_classes,
      G.seamBilin_residualB_residualA]
    by_cases hp : p = j
    · subst hp
      rw [hw, hcon]
      linear_combination (-seamSign n q p * G.classSeamPairing p q y x') *
        (c₀ * c₀ * hs + hc2)
    · rw [G.classSeamPairing_eq_zero (by omega), classPairing_eq_zero P₁ (by omega)]
      simp
  · rw [G.seamBilin_eq_zero_of_seamPart (Or.inr rfl)]
    rw [hb₁.apply_eq_zero (Or.inl ⟨rfl, rfl⟩)]
    simp
  · rw [G.seamBilin_eq_zero_of_seamPart (Or.inr rfl)]
    simp
  · rw [G.seamBilin_residualB_residualB]
    simp

section identification

variable {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)

include hG hΦ in
/-- A compatible identification on a class `a`. -/
theorem identification_residualA (p : ℕ) (x : P.cohomologyA p) :
    Φ (1 - p) (residualA P p x) =
      ((residualA P₁ p (bR p x), residualA P₂ p (componentA P₂ p (Φ (1 - p) (residualA P p x)).2)) :
        PairResidual P₁ P₂ (1 - p)) := by
  obtain ⟨h₁, h₂⟩ := hΦ.2.1 (1 - p) (residualA P p x) rfl
  obtain ⟨resA, rA, hres, hr⟩ := G.exists_restrictionA p
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  refine Prod.ext (Prod.ext (funext fun k => ?_) h₁) (Prod.ext (funext fun k => ?_) h₂)
  · obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
    refine ((hΦ.2.2.2.1 p α (resA α) (hres α)).1.trans ?_).trans
      (componentA_residualA P₁ p _).symm
    exact (hG.restriction p α (resA α) (hres α)).symm
  · obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
    exact (componentA_residualA P₂ p _).symm

include hΦ in
/-- A compatible identification on a class `b`. -/
theorem identification_residualB (q : ℕ) (y : P.cohomologyB q) :
    Φ ((n : ℤ) - 1 - q) (residualB P q y) =
      ((residualB P₁ q (componentB P₁ q (Φ _ (residualB P q y)).1),
        residualB P₂ q (componentB P₂ q (Φ _ (residualB P q y)).2)) :
        PairResidual P₁ P₂ ((n : ℤ) - 1 - q)) := by
  obtain ⟨h₁, h₂⟩ := hΦ.2.2.1 ((n : ℤ) - 1 - q) (residualB P q y) rfl
  refine Prod.ext (Prod.ext h₁ (funext fun k => ?_)) (Prod.ext h₂ (funext fun k => ?_))
  · obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
    exact (componentB_residualB P₁ q _).symm
  · obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
    exact (componentB_residualB P₂ q _).symm

include hG hΦ in
/-- The `b₂` of a class on `M` is the transpose of extension. -/
theorem classPairing_componentB_identification {p q : ℕ} (hpq : q + p = n + 1)
    (y : P.cohomologyB q) (x : P₂.cohomologyA p) :
    classPairing P₂ p q (componentB P₂ q (Φ _ (residualB P q y)).2) x =
      classPairing P p q y (aR p x) := by
  obtain ⟨resB, rB, hres, hr⟩ := G.exists_restrictionB q
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  rw [(hΦ.2.2.2.2 q β (resB β) (hres β)).1]
  exact (hG.adjoint p q hpq β (resB β) (hres β) x).symm

include hG hb hb₁ hb₂ hΦ in
/-- The pairings of the two components add up. -/
theorem classPairing_identification_add {p q : ℕ} (x : P.cohomologyA p) (y : P.cohomologyB q) :
    classPairing P₁ p q (componentB P₁ q (Φ _ (residualB P q y)).1) (bR p x) +
      classPairing P₂ p q (componentB P₂ q (Φ _ (residualB P q y)).2)
        (componentA P₂ p (Φ _ (residualA P p x)).2) = classPairing P p q y x := by
  have h := hΦ.1 _ _ (residualB P q y) (residualA P p x)
  rw [identification_residualA hG hΦ, identification_residualB hΦ, pairForm_apply,
    hb₁.apply_classes, hb₂.apply_classes, hb.apply_classes, ← mul_add] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h

include hG hb hb₁ hb₂ hΦ in
/-- The `a₂` of an extended class is that class, up to classes with zero extension. -/
theorem extension_componentA_identification {p : ℕ} (hp : p ≤ n + 1) (x : P₂.cohomologyA p) :
    aR p (componentA P₂ p (Φ _ (residualA P p (aR p x))).2) = aR p x := by
  refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
  have hker : bR p (aR p x) = 0 :=
    LinearMap.mem_ker.1 (hG.exact_glued_real p ▸ LinearMap.mem_range_self _ x)
  have h := classPairing_identification_add hG hb₁ hb₂ hb hΦ (aR p x) y
  rw [hker, map_zero, zero_add, classPairing_componentB_identification hG hΦ (by omega)] at h
  rw [map_sub, h, sub_self]

end identification

end IsGluingSequence

end BVBFV
