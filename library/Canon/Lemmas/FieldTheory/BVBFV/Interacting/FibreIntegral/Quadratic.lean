/-
The form of the seam as a quadratic function of residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# The quadratic function of the seam

The form of the seam, read on every component in the coordinates of dual bases, is a quadratic
function of the variables of a glued state before reduction.  The image of a compatible
identification lies in its radical, so on the image and some lines it is the quadratic function
of the lines alone.

## Main definitions

* `BVBFV.seamMatrix`: the form of the seam in coordinates.
* `BVBFV.seamQuadratic`: the quadratic function.

## Main results

* `BVBFV.BoundaryGluing.seamBilin_identification`: the image is in the radical.
* `BVBFV.sum_seamMatrix_identificationMatrix`: the same in coordinates.
* `BVBFV.comap_seamQuadratic`: its restriction.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  (G : BoundaryGluing P₁ P₂ P)

/-- **The image of a compatible identification is in the radical of the form of the seam.** -/
theorem BoundaryGluing.seamBilin_identification (gf₁ : GaugeFixing P₁) (gf₂ : GaugeFixing P₂)
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {g h : ℤ} (x : ResidualFields P g)
    (w : PairResidual P₁ P₂ h) :
    G.seamBilin g h (Φ g x) w = 0 := by
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ gf₁ gf₂
  have hQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w :=
    fun g h v w => (hD.2 g h v w).trans (G.seamForm_eq gf₁ gf₂ g h v w)
  rw [← hQ, G.differential_identification hb₁ hb₂ hQ hΦ, map_zero, LinearMap.zero_apply]

variable (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) {c : ResidualBases gf} {ι : Type}

open Classical in
/-- The form of the seam in residual coordinates, on every component. -/
def seamMatrix (y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) : ℝ :=
  if y.2.1 = y'.2.1 then
    G.seamBilin (pairVector c₁ c₂ (y.1, y.2.2)).1 (pairVector c₁ c₂ (y'.1, y'.2.2)).1
      (pairVector c₁ c₂ (y.1, y.2.2)).2 (pairVector c₁ c₂ (y'.1, y'.2.2)).2
  else 0

/-- The quadratic function `(i/ħ) ½ ∑ S y y' z_y z_{y'}` of the form of the seam. -/
def seamQuadratic : List (gluedVariables c₁ c₂ G ι).Point → StateRing
  | [⟨Sum.inl y, x⟩, ⟨Sum.inl y', x'⟩] =>
      constantCoefficient
        (Complex.I * ((show ℝ from x) * (show ℝ from x') * seamMatrix G c₁ c₂ y y' : ℝ)) (-1)
  | _ => 0

/-- The quadratic function vanishes on lists of another length. -/
theorem seamQuadratic_eq_zero {l : List (gluedVariables c₁ c₂ G ι).Point} (h : l.length ≠ 2) :
    seamQuadratic G c₁ c₂ l = 0 := by
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨⟨_ | _, _⟩, _ | ⟨_, _⟩⟩⟩ <;> first | rfl | simp at h

variable {c₁ c₂}

/-- The quadratic function is even. -/
theorem twist_seamQuadratic (a : ℤ) :
    twist a (seamQuadratic G c₁ c₂ (ι := ι)) = seamQuadratic G c₁ c₂ := by
  classical
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [twist, seamQuadratic_eq_zero G c₁ c₂ hl, mul_zero]
  obtain ⟨⟨i, x⟩, ⟨j, x'⟩, rfl⟩ := List.length_eq_two.1 hl
  rcases i with y | y <;> rcases j with y' | y'
  rotate_left
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _
  by_cases hS : seamMatrix G c₁ c₂ y y' = 0
  · simp [twist, seamQuadratic, hS, constantCoefficient, hbarMonomial]
  have hi : y.2.1 = y'.2.1 := by
    by_contra hne
    exact hS (if_neg hne)
  rw [seamMatrix, if_pos hi] at hS
  have hdeg := G.add_eq_zero_of_seamBilin_ne_zero hS
  rw [← pairVector_degree c₁ c₂ y.2.1, ← pairVector_degree c₁ c₂ y'.2.1] at hdeg
  have hl₀ : GradedSpace.listDegree (gluedVariables c₁ c₂ G ι)
      [⟨Sum.inl y, x⟩, ⟨Sum.inl y', x'⟩] = 0 := by
    simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact hdeg
  rw [twist, hl₀, koszulSign, mul_zero, Int.negOnePow_zero]
  simp

section Radical

variable [Fintype ι]

/-- **The rows of the matrix of an identification are in the radical.** -/
theorem sum_seamMatrix_identificationMatrix (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (x : Bool × ι × c.gaugeData.Res)
    (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    ∑ y', identificationMatrix c₁ c₂ c ι Φ x y' * seamMatrix G c₁ c₂ y' y = 0 ∧
      ∑ y', identificationMatrix c₁ c₂ c ι Φ x y' * seamMatrix G c₁ c₂ y y' = 0 := by
  classical
  rw [identificationMatrix_eq hb₁ hb₂ hΦ x]
  constructor <;> rw [sum_componentCoordinates_mul]
  · by_cases hi : x.2.1 = y.2.1
    · simp only [seamMatrix, if_pos hi]
      refine Eq.trans ?_ (G.seamBilin_identification gf₁ gf₂ hb₁ hb₂ hΦ
        (c.coordinateVector (x.1, x.2.2)).2 (pairVector c₁ c₂ (y.1, y.2.2)).2)
      exact (sum_pairRead_smul (c₁ := c₁) (c₂ := c₂) hb₁ hb₂
        (fun g => (G.seamBilin g _).flip (pairVector c₁ c₂ (y.1, y.2.2)).2) _).symm
    · simp [seamMatrix, hi]
  · by_cases hi : y.2.1 = x.2.1
    · simp only [seamMatrix, if_pos hi]
      refine Eq.trans ?_ ((G.seamBilin_symm _ _ (pairVector c₁ c₂ (y.1, y.2.2)).2
        (Φ _ (c.coordinateVector (x.1, x.2.2)).2)).trans (by
          rw [G.seamBilin_identification gf₁ gf₂ hb₁ hb₂ hΦ, mul_zero]))
      exact (sum_pairRead_smul (c₁ := c₁) (c₂ := c₂) hb₁ hb₂
        (fun g => G.seamBilin _ g (pairVector c₁ c₂ (y.1, y.2.2)).2) _).symm
    · simp [seamMatrix, hi]

variable {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}
  {M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}

/-- **The restriction of the quadratic function**: for homogeneous rows `M` in the radical it is
the quadratic function of the lines. -/
theorem comap_seamQuadratic
    (hM : ∀ x y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x → M x y = 0)
    (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    (hrad : ∀ x y, ∑ y', M x y' * seamMatrix G c₁ c₂ y' y = 0 ∧
      ∑ y', M x y' * seamMatrix G c₁ c₂ y y' = 0)
    (hq : ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y') :
    comap (reductionMap G c₁ c₂ c ι de e M) (seamQuadratic G c₁ c₂) =
      seriesQuadratic de q _ := by
  classical
  set L := reductionMap G c₁ c₂ c ι de e M with hL
  have hlen : ∀ l, ∀ k ∈ L.choices l, k.length = l.length := by
    intro l
    induction l with
    | nil => simp [GradedMap.choices]
    | cons x l ih =>
      intro k hk
      simp only [GradedMap.choices, List.mem_flatMap, List.mem_map] at hk
      obtain ⟨y, -, k', hk', rfl⟩ := hk
      simp [ih k' hk']
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [comap, List.sum_eq_zero]
    · rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨⟨_ | _, _⟩, _ | ⟨_, _⟩⟩⟩ <;> first | rfl | simp at hl
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      exact seamQuadratic_eq_zero G c₁ c₂ (by rw [hlen l k hk]; exact hl)
  obtain ⟨⟨i, x⟩, ⟨j, x'⟩, rfl⟩ := List.length_eq_two.1 hl
  simp only [comap_cons, comap_nil, insertion]
  have hpair : ∀ (v v' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) (d d' : ℤ),
      (∀ y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ d → v y = 0) →
      (∀ y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ d' → v' y = 0) →
      ∀ t t' : ℝ,
      (∑ y ∈ Finset.univ.filter (fun y =>
          coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y = d),
        ∑ y' ∈ Finset.univ.filter (fun y' =>
          coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' = d'),
          constantCoefficient
            (Complex.I * (v y * t * (v' y' * t') * seamMatrix G c₁ c₂ y y' : ℝ)) (-1)) =
        constantCoefficient (Complex.I *
          (t * t' * ∑ y, ∑ y', v y * v' y' * seamMatrix G c₁ c₂ y y' : ℝ)) (-1) := by
    intro v v' d d' hv hv' t t'
    rw [Finset.sum_filter_of_ne fun y _ hy => by_contra fun h => hy (by
      simp [hv y h, constantCoefficient, hbarMonomial])]
    simp only [Finset.mul_sum, constantCoefficient, hbarMonomial, Complex.ofReal_sum, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter_of_ne fun y' _ hy => by_contra fun h => hy (by simp [hv' y' h])]
    refine Finset.sum_congr rfl fun y' _ => ?_
    push_cast
    ring_nf
  have hz : ∀ {x : Bool × ι × c.gaugeData.Res}
      {v : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ},
      ∑ y, ∑ y', M x y * v y' * seamMatrix G c₁ c₂ y y' = 0 ∧
      ∑ y, ∑ y', v y * M x y' * seamMatrix G c₁ c₂ y y' = 0 := by
    intro x v
    constructor
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y' _ => ?_
      simp only [mul_comm (M x _) (v y'), mul_assoc, ← Finset.mul_sum, (hrad x y').1, mul_zero]
    · refine Finset.sum_eq_zero fun y _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, (hrad x y).2, mul_zero]
  rcases i with (a | a) | r <;> rcases j with (a' | a') | s <;>
    simp only [hL, GradedMap.apply, reductionMap, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_map_toList] <;>
    simp only [seamQuadratic, seriesQuadratic, Finset.sum_const_zero]
  · refine (hpair (M a) (M a') _ _ (hM a) (hM a') x x').trans ?_
    simp [hz.1, constantCoefficient, hbarMonomial]
  · refine (hpair (M a) (e s) _ _ (hM a) (he s) x x').trans ?_
    simp [hz.1, constantCoefficient, hbarMonomial]
  · refine (hpair (e r) (M a') _ _ (he r) (hM a') x x').trans ?_
    simp [hz.2, constantCoefficient, hbarMonomial]
  · refine (hpair (e r) (e s) _ _ (he r) (he s) x x').trans ?_
    exact congrArg (fun u => constantCoefficient
      (Complex.I * ((show ℝ from x) * (show ℝ from x') * u : ℝ)) (-1)) (hq r s).symm

end Radical

end BVBFV
