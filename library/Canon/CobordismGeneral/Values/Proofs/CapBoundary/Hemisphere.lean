import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Stereographic
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves

/-!
# The lower hemisphere and the tilted cap

On the lower hemisphere of the unit sphere of `ℝⁿ⁺²`, read in stereographic coordinates, two
sliced values meet: that of the slice of the standard minimum, with the point of the sphere as
direction, and the tilt of the framed cap in these coordinates, with the differential of the last
time completed by the height `-1` as direction.  They are the ends of a path of sliced values
whose directions are off the upper pole, and off both poles away from the minimum.

## Main definitions

* `CobordismGeneral.Values.bentDirection`, `bentPart`: the path of values.
* `CobordismGeneral.Values.hemisphereMember`: the lower hemisphere with these values.

## Main results

* `CobordismGeneral.Values.bentDirection_zero`, `bentDirection_one`: the two ends.
* `CobordismGeneral.Values.bentDirection_mem`: where the directions lie.
* `CobordismGeneral.Values.hemisphereMember_one`: the end is the tilt of the cap.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow (Patches MovingGrid)
open CobordismGeneral.Slices (slicedType LastTimes)
open CobordismLow.Opens (value mapValue)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The factor `2 / (1 + |y|²)` of stereographic coordinates. -/
def stereoFactor (y : Fin (n + 1) → ℝ) : ℝ := 2 / (1 + squareSum y)

/-- The factor is positive. -/
theorem stereoFactor_pos (y : Fin (n + 1) → ℝ) : 0 < stereoFactor y :=
  div_pos two_pos (by linarith [squareSum_nonneg y])

/-- The mixing factor of the path, positive throughout. -/
def bentMix (y : Fin (n + 1) → ℝ) (τ : ℝ) : ℝ := (1 - τ) + τ * stereoFactor y

/-- The mixing factor is positive. -/
theorem bentMix_pos (y : Fin (n + 1) → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < bentMix y τ := by
  have h := stereoFactor_pos y
  rw [bentMix]
  nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 h.le, mul_nonneg (sub_nonneg.2 hτ.2) h.le]

/-- The directions of the path. -/
def bentDirection (y : Fin (n + 1) → ℝ) (τ : ℝ) : Fin (n + 1 + 1) → ℝ :=
  Fin.snoc ((bentMix y τ * stereoFactor y) • y)
    ((1 - τ) * squareSum y * stereoFactor y - 1)

/-- The tangential parts of the path, in stereographic coordinates. -/
def bentPart (y : Fin (n + 1) → ℝ) (τ : ℝ) : Fin (n + 1 + 1) → Fin (n + 1) → ℝ :=
  Fin.snoc (fun a ↦ Pi.single a 1 - ((1 - τ) * stereoFactor y * y a) • y)
    ((stereoFactor y * bentMix y τ) • y)

/-- At the start the direction is the point of the sphere. -/
theorem bentDirection_zero (y : Fin (n + 1) → ℝ) :
    bentDirection y 0 = Fin.snoc (capScale 1 (squareSum y) • y) (capHeight 1 (squareSum y)) := by
  have h : (1 : ℝ) + squareSum y ≠ 0 := by linarith [squareSum_nonneg y]
  refine congrArg₂ Fin.snoc ?_ ?_
  · simp [bentMix, stereoFactor, capScale]
  · simp only [stereoFactor, capHeight, sub_zero, one_mul, sub_self, zero_mul, zero_add]
    field_simp
    ring

/-- At the end the direction is the differential of the last time, completed by `-1`. -/
theorem bentDirection_one (y : Fin (n + 1) → ℝ) :
    bentDirection y 1 = Fin.snoc ((2 * capSlope 1 (squareSum y)) • y) (-1) := by
  have h : (1 : ℝ) + squareSum y ≠ 0 := by linarith [squareSum_nonneg y]
  refine congrArg₂ Fin.snoc ?_ ?_
  · congr 1
    simp only [bentMix, stereoFactor, capSlope, sub_self, zero_add, one_mul]
    field_simp
  · simp

/-- At the end the tangential parts are the vectors of the coordinates and their combination with
the direction. -/
theorem bentPart_one (y : Fin (n + 1) → ℝ) :
    bentPart y 1 = Fin.snoc (fun a ↦ Pi.single a 1) ((2 * capSlope 1 (squareSum y)) • y) := by
  have h : (1 : ℝ) + squareSum y ≠ 0 := by linarith [squareSum_nonneg y]
  refine congrArg₂ Fin.snoc ?_ ?_
  · funext a
    simp
  · congr 1
    simp only [bentMix, stereoFactor, capSlope, sub_self, zero_add, one_mul]
    field_simp

/-- **The directions are off the upper pole, and off both poles away from the minimum.** -/
theorem bentDirection_mem (y : Fin (n + 1) → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (bentDirection y τ (Fin.last (n + 1)) < 0 ∨
        ∃ j : Fin (n + 1), bentDirection y τ j.castSucc ≠ 0) ∧
      (y ≠ 0 → ∃ j : Fin (n + 1), bentDirection y τ j.castSucc ≠ 0) := by
  have key : y ≠ 0 → ∃ j : Fin (n + 1), bentDirection y τ j.castSucc ≠ 0 := fun hy ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
    exact ⟨j, by simpa [bentDirection] using
      ⟨⟨(bentMix_pos y hτ).ne', (stereoFactor_pos y).ne'⟩, hj⟩⟩
  refine ⟨?_, key⟩
  by_cases hy : y = 0
  · left
    simp [bentDirection, hy, squareSum]
  · exact Or.inr (key hy)

/-- A direction of the path is not zero. -/
theorem bentDirection_ne_zero (y : Fin (n + 1) → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    bentDirection y τ ≠ 0 := fun h ↦ by
  rcases (bentDirection_mem y hτ).1 with h' | ⟨j, hj⟩
  · simp [h] at h'
  · simp [h] at hj

/-- A combination of the tangential parts. -/
theorem sum_smul_bentPart (y : Fin (n + 1) → ℝ) (τ : ℝ) (c : Fin (n + 1 + 1) → ℝ) :
    ∑ j, c j • bentPart y τ j = (fun a : Fin (n + 1) ↦ c a.castSucc) +
      (stereoFactor y * (bentMix y τ * c (Fin.last (n + 1)) -
        (1 - τ) * ((fun a : Fin (n + 1) ↦ c a.castSucc) ⬝ᵥ y))) • y := by
  have hsingle : ∑ a : Fin (n + 1), c a.castSucc • (Pi.single a 1 : Fin (n + 1) → ℝ) =
      fun a ↦ c a.castSucc := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ a : Fin (n + 1), c a.castSucc * ((1 - τ) * stereoFactor y * y a) =
      (1 - τ) * stereoFactor y * ((fun a : Fin (n + 1) ↦ c a.castSucc) ⬝ᵥ y) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [Fin.sum_univ_castSucc]
  simp only [bentPart, Fin.snoc_castSucc, Fin.snoc_last, smul_sub, Finset.sum_sub_distrib,
    smul_smul, ← Finset.sum_smul, hsingle, hsum]
  module

/-- The value of the path at a point, pushed along a linear map. -/
def bentValue (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Ambient (n + 1)) (y : Fin (n + 1) → ℝ) (τ : I) :
    (slicedType (n + 1)).Value :=
  (fun j ↦ L (bentPart y (τ : ℝ) j),
    ⟨bentDirection y (τ : ℝ), bentDirection_ne_zero y τ.2⟩)

/-- The values are admissible on the image of an injective map. -/
theorem isAdmissible_bentValue {L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Ambient (n + 1)}
    (hL : Injective L) (y : Fin (n + 1) → ℝ) (τ : I) :
    (slicedType (n + 1)).IsAdmissible (LinearMap.range L) (bentValue L y τ) := by
  set t : ℝ := (τ : ℝ)
  have hm : bentMix y t ≠ 0 := (bentMix_pos y τ.2).ne'
  have hs := (stereoFactor_pos y).ne'
  have hmem : ∀ j, L (bentPart y t j) ∈
      Submodule.span ℝ (range fun j ↦ L (bentPart y t j)) := fun j ↦
    Submodule.subset_span (mem_range_self j)
  refine ⟨le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ⟨_, rfl⟩)) ?_, ?_,
    fun c hc ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    have hy : L y ∈ Submodule.span ℝ (range fun j ↦ L (bentPart y t j)) := by
      have := Submodule.smul_mem _ (stereoFactor y * bentMix y t)⁻¹ (hmem (Fin.last (n + 1)))
      rwa [← map_smul, bentPart, Fin.snoc_last, inv_smul_smul₀ (mul_ne_zero hs hm)] at this
    have hv : v = ∑ a, v a • (bentPart y t a.castSucc +
        ((1 - t) * stereoFactor y * y a) • y) := by
      funext i
      simp [bentPart, Finset.sum_apply, Pi.single_apply]
    change L v ∈ Submodule.span ℝ (range fun j ↦ L (bentPart y t j))
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_smul, map_add, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem _) (Submodule.smul_mem _ _ hy))
  · change ∑ j, bentDirection y t j • L (bentPart y t j) = 0
    simp only [← map_smul, ← map_sum]
    refine (congrArg L ((sum_smul_bentPart y t _).trans ?_)).trans (map_zero L)
    simp only [bentDirection, Fin.snoc_castSucc, Fin.snoc_last, dotProduct, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    funext i
    simp only [squareSum, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · change ∑ j, c j • L (bentPart y t j) = 0 at hc
    have h0 : ∑ j, c j • bentPart y t j = 0 := hL (by
      rw [map_sum, map_zero]
      simpa only [map_smul] using hc)
    rw [sum_smul_bentPart] at h0
    set κ := -(stereoFactor y * (bentMix y t * c (Fin.last (n + 1)) -
      (1 - t) * ((fun a : Fin (n + 1) ↦ c a.castSucc) ⬝ᵥ y)))
    have hc' : (fun a : Fin (n + 1) ↦ c a.castSucc) = κ • y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    have hdot : (fun a : Fin (n + 1) ↦ c a.castSucc) ⬝ᵥ y = κ * squareSum y := by
      rw [hc', smul_dotProduct, smul_eq_mul, squareSum]
    refine ⟨κ / (bentMix y t * stereoFactor y), funext fun j ↦ ?_⟩
    change c j = κ / (bentMix y t * stereoFactor y) * bentDirection y t j
    induction j using Fin.lastCases with
    | last =>
      have hκ : κ = -(stereoFactor y * (bentMix y t * c (Fin.last (n + 1)) -
          (1 - t) * (κ * squareSum y))) := by rw [← hdot]
      clear_value κ
      simp only [bentDirection, Fin.snoc_last]
      field_simp
      linear_combination hκ
    | cast a =>
      simp only [bentDirection, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      rw [congrFun hc' a, Pi.smul_apply, smul_eq_mul]
      field_simp

/-- The lower hemisphere in stereographic coordinates, the parameter free for values. -/
abbrev hemispherePatches (n : ℕ) : Patches I (n + 1) 1 where
  num := 1
  coords := n + 1
  label _ := 0
  dom _ := {q | (q.1, (1 : I)) ∈ (capPatches n).dom (0 : Fin 1)}
  param _ q := (capPatches n).param (0 : Fin 1) (q.1, 1)
  frame _ _ j := Pi.single j 1

/-- The lower hemisphere is placed. -/
theorem isPlaced_hemisphere (n : ℕ) : (hemispherePatches n).IsPlaced (capGrid n) where
  isOpen _ := ((isPlaced_cap n).isOpen (0 : Fin 1)).preimage (by fun_prop)
  smooth i := by
    let g : (Fin (n + 1) → ℝ) × ℝ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun z ↦
      (capScale 1 (squareSum z.1) • z.1,
        Pi.single (Fin.last n) (capHeight 1 (squareSum z.1)))
    have hS : ContDiff ℝ ∞ fun z : (Fin (n + 1) → ℝ) × ℝ ↦ squareSum z.1 := by
      unfold squareSum dotProduct
      fun_prop
    have hne : ∀ z : (Fin (n + 1) → ℝ) × ℝ, (1 : ℝ) + squareSum z.1 ≠ 0 := fun z ↦ by
      have := squareSum_nonneg z.1
      linarith
    have hg : ContDiff ℝ ∞ g :=
      ((contDiff_const.add (contDiff_const.mul (contDiff_const.div (contDiff_const.add hS)
        hne))).smul contDiff_fst).prodMk
      ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff.comp
        ((contDiff_const.mul (hS.sub contDiff_const)).add
          (contDiff_const.mul ((hS.sub contDiff_const).div (contDiff_const.add hS) hne))))
    exact IsSmoothAlongFibres.of_contDiff_param hg continuous_subtype_val _
  continuousOn_frame _ := continuousOn_const
  inj {s i i' v v'} h h' e :=
    (isPlaced_cap n).inj (s := (1 : I)) (i := i) (i' := i') (u := v) (u' := v') h h' e
  injective_deriv {_ q} _ := injective_deriv_cap (q.1, 1)
  frame_indep {i q} hq := (isPlaced_cap n).frame_indep (i := i) (q := (q.1, (1 : I))) hq
  mem_span {i q} hq := (isPlaced_cap n).mem_span (i := i) (q := (q.1, (1 : I))) hq
  proper i K hK hKD := by
    have hc : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ (capTimes (q.1, (1 : I)), q.2) :=
      ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        (continuous_capHeight.comp (continuous_fst.prodMk continuous_const))).prodMk
          continuous_snd
    refine ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) 2).prod isCompact_univ).of_isClosed_subset
      ?_ fun q hq ↦ ⟨?_, mem_univ _⟩
    · convert hK.isClosed.preimage hc using 1
      ext q
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(capTimes_mem_span_iff (q.1, (1 : I))).1 (hKD _ h), h⟩⟩
    · exact mem_closedBall_zero_iff.2 (norm_lt_two (q := (q.1, (1 : I))) hq.1).le
  bounded i := ((isPlaced_cap n).bounded i).subset (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1, 1), hq, rfl⟩)
  regular {i q} hq r j hj w :=
    (isPlaced_cap n).regular (i := i) (q := (q.1, (1 : I))) hq r j hj w

/-- The push of the coordinates onto the hemisphere. -/
def hemispherePush (q : (Fin (n + 1) → ℝ) × I) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] Ambient (n + 1) :=
  (inclLinear (n + 1) (n + 1)).toLinearMap.comp
    ((hemispherePatches n).deriv (0 : Fin 1) q).toLinearMap

/-- The factor of the vectors on the path: that of the slice of the sphere at the start, one at
the end. -/
def bentScale (y : Fin (n + 1) → ℝ) (τ : ℝ) : ℝ := (1 - τ) * ((1 + squareSum y) / 2) + τ

/-- The factor is positive. -/
theorem bentScale_pos (y : Fin (n + 1) → ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < bentScale y τ := by
  have h := squareSum_nonneg y
  rw [bentScale]
  nlinarith [hτ.1, hτ.2, mul_nonneg (sub_nonneg.2 hτ.2) h]

/-- The value at a point of the hemisphere. -/
def hemisphereValue (q : (Fin (n + 1) → ℝ) × I) : (slicedType (n + 1)).Value :=
  bentValue (bentScale q.1 (q.2 : ℝ) • hemispherePush q) q.1 q.2

/-- The path of values on the hemisphere is continuous. -/
theorem continuousOn_hemisphereValue :
    ContinuousOn (hemisphereValue (n := n)) ((hemispherePatches n).dom (0 : Fin 1)) := by
  have hS : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ squareSum q.1 := by
    unfold squareSum dotProduct
    fun_prop
  have hF : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ stereoFactor q.1 :=
    continuous_const.div (continuous_const.add hS) fun q ↦ by
      linarith [squareSum_nonneg q.1]
  have hM : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ bentMix q.1 (q.2 : ℝ) :=
    (continuous_const.sub (by fun_prop)).add ((by fun_prop : Continuous fun q :
      (Fin (n + 1) → ℝ) × I ↦ (q.2 : ℝ)).mul hF)
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦ ?_) (Continuous.continuousOn ?_)
  · have hτ : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ (q.2 : ℝ) := by fun_prop
    have hl : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ bentScale q.1 (q.2 : ℝ) :=
      ((continuous_const.sub hτ).mul ((continuous_const.add hS).div_const 2)).add hτ
    refine hl.continuousOn.smul
      (g := fun q ↦ hemispherePush q (bentPart q.1 (q.2 : ℝ) j)) ?_
    refine (inclLinear (n + 1) (n + 1)).continuous.comp_continuousOn
      ((((isPlaced_hemisphere n).smooth (0 : Fin 1)).fibreDeriv
        ((isPlaced_hemisphere n).isOpen (0 : Fin 1))).continuousOn.clm_apply
          (Continuous.continuousOn ?_))
    induction j using Fin.lastCases with
    | last =>
      simp only [bentPart, Fin.snoc_last]
      exact (hF.mul hM).smul continuous_fst
    | cast a =>
      simp only [bentPart, Fin.snoc_castSucc]
      exact continuous_const.sub ((((continuous_const.sub (by fun_prop)).mul hF).mul
        (by fun_prop)).smul continuous_fst)
  · refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    induction j using Fin.lastCases with
    | last =>
      simp only [bentDirection, Fin.snoc_last]
      exact (((continuous_const.sub (by fun_prop)).mul hS).mul hF).sub continuous_const
    | cast a =>
      simp only [bentDirection, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      exact (hM.mul hF).mul (by fun_prop)

/-- **The lower hemisphere with the path of values.** -/
def hemisphereMember {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (slicedType (n + 1))) 1 (boxLen n) a :=
  patchField (isPlaced_hemisphere n)
    (v := fun _ ↦ hemisphereValue)
    (fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact continuousOn_hemisphereValue)
    (fun i q _ ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hL : Injective (hemispherePush q) :=
        (LeftInverse.injective projLinear_inclLinear).comp (injective_deriv_cap (q.1, 1))
      have hc := (bentScale_pos q.1 q.2.2).ne'
      rw [← LinearMap.range_comp]
      change (slicedType (n + 1)).IsAdmissible (LinearMap.range (hemispherePush q)) _
      rw [← LinearMap.range_smul _ (bentScale q.1 (q.2 : ℝ)) hc]
      exact isAdmissible_bentValue ((smul_right_injective _ hc).comp hL) q.1 q.2) g

variable {a b : SimplexCategory}

/-- The value of the hemisphere at a point of its coordinates. -/
theorem value_hemisphereMember (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (hemisphereMember (n := n) g).family.total) {u : Fin (n + 1) → ℝ}
    (hu : (u, g p.1.2) ∈ (hemispherePatches n).dom (0 : Fin 1))
    (he : (hemispherePatches n).point (0 : Fin 1) (u, g p.1.2) = p.1.1) :
    value (hemisphereMember g) p = hemisphereValue (u, g p.1.2) :=
  value_patchField (isPlaced_hemisphere n) _ _ g p hu he

/-- The hemisphere is natural in the simplex of parameters. -/
theorem hemisphereMember_comp_map (g : C(Canon.TopologicalSimplex a.len, I)) (f : b ⟶ a) :
    hemisphereMember (n := n) (g.comp (Canon.TopologicalSimplex.map f)) =
      (hemisphereMember g).reindex some (fun _ ↦ OrderHom.id) f :=
  patchField_comp_map (isPlaced_hemisphere n) _ _ g f

/-- **The hemisphere lies over the lower half.** -/
theorem value_hemisphereMember_mem (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (hemisphereMember (n := n) g).family.total) :
    (value (hemisphereMember g) p).2 ∈ halfTimes n (-1) := by
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_hemisphere n).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [value_hemisphereMember g p hu he]
  exact (bentDirection_mem u (g p.1.2).2).1.imp (fun h ↦ by
    change 0 < (-1 : ℝ) * bentDirection u _ (Fin.last (n + 1))
    linarith) id

/-- **The hemisphere lies off the axis away from the minimum.** -/
theorem value_hemisphereMember_mem_offAxis (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (hemisphereMember (n := n) g).family.total) (h : p.1.1.2 (Fin.last n) ≠ -1) :
    (value (hemisphereMember g) p).2 ∈ offAxis n := by
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_hemisphere n).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [value_hemisphereMember g p hu he]
  refine (bentDirection_mem u (g p.1.2).2).2 fun hu0 ↦ h ?_
  rw [← he, hu0]
  change capTimes ((0 : Fin (n + 1) → ℝ), (1 : I)) (Fin.last n) = -1
  simp [capHeight, squareSum]

/-- **At the end the hemisphere is the tilt of the cap.** -/
theorem hemisphereMember_one (h : (-1 : ℝ) ≠ 0) :
    hemisphereMember (n := n) (a := a) (ContinuousMap.const _ 1) =
      mapValue (tiltValue (-1) h) (capMember (ContinuousMap.const _ 1)) fun p ↦
        isAdmissible_tiltValue_value (-1) h _ p := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · change p ∈ (hemispherePatches n).piece _ (fun i ↦ (hemispherePatches n).label i = β) ↔
      p ∈ (capPatches n).piece _ (fun i ↦ (capPatches n).label i = β)
    rw [Patches.mem_piece_iff, Patches.mem_piece_iff]
    exact Iff.rfl
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_cap n).mem_total_family_iff _ p).1 hp'
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (value_hemisphereMember _ ⟨p, hp⟩ hu he).trans ?_
  change _ = tiltValue (-1) h (value (capMember (n := n) (ContinuousMap.const _ 1)) ⟨p, hp'⟩)
  rw [show value (capMember (n := n) (ContinuousMap.const _ 1)) ⟨p, hp'⟩ = capFrame (u, 1) from
    value_patchField (isPlaced_cap n) _ _ _ ⟨p, hp'⟩ hu he]
  have hlast : ∀ a : Fin (n + 1), (capFrame (u, (1 : I)) a).2 (Fin.last n) =
      2 * capSlope 1 (squareSum u) * u a := fun a ↦ by
    rw [capFrame, deriv_cap]
    simp [inclLinear]
    ring
  refine Prod.ext ?_ (Subtype.ext ?_)
  · funext j
    change (bentScale u ((1 : I) : ℝ) • hemispherePush (u, 1)) (bentPart u ((1 : I) : ℝ) j) = _
    rw [Set.Icc.coe_one, bentPart_one, show bentScale u 1 = 1 by simp [bentScale], one_smul]
    induction j using Fin.lastCases with
    | cast a =>
      simp only [Fin.snoc_castSucc]
      exact (Fin.snoc_castSucc (α := fun _ ↦ Ambient (n + 1)) _ (capFrame (u, 1)) a).symm
    | last =>
      simp only [Fin.snoc_last]
      refine Eq.trans ?_ (Fin.snoc_last (α := fun _ ↦ Ambient (n + 1)) _ (capFrame (u, 1))).symm
      have hv : (2 * capSlope 1 (squareSum u)) • u =
          ∑ a, (capFrame (u, (1 : I)) a).2 (Fin.last n) • (Pi.single a 1 : Fin (n + 1) → ℝ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply, hlast]
      rw [hv, map_sum]
      simp only [map_smul, inv_neg, inv_one, neg_neg, one_smul]
      rfl
  · change bentDirection u ((1 : I) : ℝ) = tiltVector (-1) (capFrame (u, 1))
    rw [Set.Icc.coe_one, bentDirection_one]
    funext j
    induction j using Fin.lastCases with
    | cast a => simp [hlast]
    | last => simp

end CobordismGeneral.Values
