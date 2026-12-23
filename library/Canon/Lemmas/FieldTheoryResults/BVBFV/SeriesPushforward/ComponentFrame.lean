/-
Frames of isotropic subspaces that are the same for every component.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamLines
import Canon.Lemmas.FieldTheoryResults.BVBFV.CohomologicalPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.LagrangianSpan
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ReducedCoordinates

/-!
# Frames of isotropic subspaces

Isotropic subspaces of the coordinates of one component, with coordinates of their reduced space,
give an isotropic subspace of the coordinates of all components.  It is a Lagrangian subspace of the
orthogonal of the reduced space and has a Lagrangian frame.

## Main results

* `FieldTheoryResults.BVBFV.isSymplecticEmbedding_of_dual`: dual families give a symplectic embedding.
* `FieldTheoryResults.BVBFV.exists_componentFrame`: the frame.
-/

open BVBFV QuantisationTheory.BVBFV
open scoped Matrix

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {Q : Bool → ρ' → ρ → ℝ} {T : Bool → Submodule ℝ (ρ → ℝ)}

omit [Fintype ρ] in
/-- The image of a vector under a matrix that is the same for every component. -/
theorem vecMul_componentMatrix_apply (M : Bool → ρ' → ρ → ℝ) (v : Bool × ι × ρ' → ℝ)
    (y : Bool × ι × ρ) : (v ᵥ* Matrix.of (componentMatrix ι M)) y =
      ((fun x => v (y.1, y.2.1, x)) ᵥ* Matrix.of (M y.1)) y.2.2 := by
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (sum_componentVector_mul y.1 y.2.1 (fun t => M y.1 t y.2.2) v) |>.trans
      (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  rw [componentVector_apply, mul_comm]
  by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
  · rw [if_pos h, ← h.1]
    exact congrArg (· * _) (if_pos h)
  · rw [if_neg h]
    exact congrArg (· * _) (if_neg h)

omit [Fintype ρ] in
/-- The image of a subspace that is the same for every component. -/
theorem map_componentSubspace (M : Bool → ρ' → ρ → ℝ) (K : Bool → Submodule ℝ (ρ' → ℝ)) :
    (componentSubspace ι K).map (Matrix.of (componentMatrix ι M)).vecMulLinear =
      componentSubspace ι fun b => (K b).map (Matrix.of (M b)).vecMulLinear := by
  ext w
  rw [StatementNotions.BVBFV.mem_componentSubspace]
  constructor
  · rintro ⟨v, hv, rfl⟩ b i
    exact ⟨_, (StatementNotions.BVBFV.mem_componentSubspace v).1 hv b i,
      funext fun r => (vecMul_componentMatrix_apply M v (b, i, r)).symm⟩
  · intro h
    choose v hv hv' using h
    exact ⟨fun x => v x.1 x.2.1 x.2.2, (StatementNotions.BVBFV.mem_componentSubspace _).2 hv,
      funext fun y => (vecMul_componentMatrix_apply M _ y).trans (congrFun (hv' y.1 y.2.1) y.2.2)⟩

/-- **Dual homogeneous families give a symplectic embedding.** -/
theorem isSymplecticEmbedding_of_dual [DecidableEq ρ']
    (hQ : ∀ b x r, deg r ≠ deg' x → Q b x r = 0)
    (hdual : ∀ x y, Q true x ⬝ᵥ Q false y = if x = y then 1 else 0) :
    IsSymplecticEmbedding n deg deg' (componentMatrix ι Q) := by
  have hdual' : ∀ k x y, ∑ r, Q k x r * Q (!k) y r = if x = y then 1 else 0 := by
    rintro (_ | _) x y
    · exact (dotProduct_comm _ _).trans ((hdual y x).trans (if_congr eq_comm rfl rfl))
    · exact hdual x y
  have hrow : ∀ x y, pairingForm deg n (componentMatrix ι Q x) (componentMatrix ι Q y) =
      pairingMatrix n deg' x y := by
    rintro ⟨k, i, x⟩ ⟨k', j, y⟩
    refine Eq.trans ?_ (Matrix.of_apply ..).symm
    rw [pairingForm_apply, componentMatrix_eq, componentMatrix_eq,
      coordinatePairing_componentVector, sum_pairingSign_mul (hQ k x)]
    by_cases hk : k' = !k
    · subst hk
      rw [hdual']
      by_cases hi : i = j
      · by_cases hx : x = y <;> simp [hi, hx, eq_comm (a := y)]
      · simp [hi, eq_comm (a := j)]
    · have hk' : k = k' := by cases k <;> cases k' <;> simp_all
      simp [hk']
  refine ⟨fun x y h => ?_, fun v w => ?_⟩
  · rw [componentMatrix_eq]
    exact FurtherTheorems.BVBFVGluing.componentVector_eq_zero_of_degree x.1 x.2.1 (hQ x.1 x.2.2) y h
  · refine Eq.trans ?_ (pairingMatrix_apply_pairing n deg' v w)
    show pairingForm deg n _ _ = _
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hrow,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

omit [Fintype ρ] [Fintype ρ'] in
/-- A vector is the sum of its parts in the kinds of fields of the components. -/
theorem sum_componentVector (w : Bool × ι × ρ → ℝ) :
    ∑ k, ∑ i, componentVector k i (fun r => w (k, i, r)) = w := by
  classical
  funext y
  simp only [Finset.sum_apply, componentVector_apply]
  rw [Finset.sum_eq_single y.1 (fun b _ hb => Finset.sum_eq_zero fun i _ => if_neg fun h =>
      hb h.1.symm) (by simp), Finset.sum_eq_single y.2.1 (fun i _ hi => if_neg fun h =>
      hi h.2.symm) (by simp), if_pos ⟨rfl, rfl⟩]

omit [Fintype ρ'] in
/-- The vectors orthogonal to a homogeneous vector in one kind of fields of one component. -/
theorem coordinatePairing_componentVector_eq_zero_iff (k : Bool) (i : ι) {p : ℕ} {v : ρ → ℝ}
    (hv : ∀ r, deg r ≠ p → v r = 0) (w : Bool × ι × ρ → ℝ) :
    coordinatePairing n deg (componentVector k i v) w = 0 ↔ v ⬝ᵥ (fun r => w (!k, i, r)) = 0 := by
  classical
  have hsign : QuantisationTheory.BVBFV.pairingSign n p ≠ 0 := fun h => by
    simpa [h] using QuantisationTheory.BVBFV.pairingSign_mul_self n p
  have h : coordinatePairing n deg (componentVector k i v) w =
      QuantisationTheory.BVBFV.pairingSign n p * v ⬝ᵥ fun r => w (!k, i, r) := by
    rw [dotProduct, ← sum_pairingSign_mul hv, coordinatePairing, Finset.sum_eq_single i
      (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [componentVector_apply, hl]) (by simp)]
    cases k <;> simp [componentVector_apply, QuantisationTheory.BVBFV.pairingSign]
  rw [h, mul_eq_zero_iff_left hsign]

/-- **The frame of an isotropic subspace** that is the same for every component, for coordinates of
its reduced space.  Every line lies in one kind of fields. -/
theorem exists_componentFrame [DecidableEq ρ']
    (hT : ∀ b, ∀ v ∈ T b, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ T b)
    (hiso : ∀ v ∈ T true, ∀ w ∈ T false, v ⬝ᵥ w = 0)
    (hQ : ∀ b x r, deg r ≠ deg' x → Q b x r = 0)
    (hdual : ∀ x y, Q true x ⬝ᵥ Q false y = if x = y then 1 else 0)
    (horth : ∀ b x, ∀ v ∈ T (!b), Q b x ⬝ᵥ v = 0)
    (hmax : ∀ b v, (∀ w ∈ T (!b), v ⬝ᵥ w = 0) → (∀ x, v ⬝ᵥ Q (!b) x = 0) → v ∈ T b) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × ρ → ℝ) (k : Fin m → Bool),
      IsLagrangianFrame n deg (componentMatrix ι Q) (componentSubspace ι T) de e f ∧
        ∀ r y, y.1 ≠ k r → e r y = 0 := by
  classical
  choose a d v hv hspan using fun b => exists_homogeneousFamily (hT b)
  let u : (b : Bool) × ι × Fin (a b) → Bool × ι × ρ → ℝ := fun x =>
    componentVector x.1 x.2.1 (v x.1 x.2.2)
  let du : (b : Bool) × ι × Fin (a b) → ℤ := fun x =>
    if x.1 then 1 - (d x.1 x.2.2 : ℤ) else (d x.1 x.2.2 : ℤ) - 2
  let φ := Fintype.equivFin ((b : Bool) × ι × Fin (a b))
  have hvT : ∀ b l, v b l ∈ T b := fun b l => hspan b ▸ Submodule.subset_span ⟨l, rfl⟩
  have hpart : ∀ (k k' : Bool) (i i' : ι) (a : ρ → ℝ),
      (fun r => componentVector k i a (k', i', r)) = if k' = k ∧ i' = i then a else 0 :=
    fun k k' i i' a => by
      split_ifs with h <;> exact funext fun r => by simp [componentVector_apply, h]
  have hu : Submodule.span ℝ (Set.range u) = componentSubspace ι T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
    · rintro _ ⟨⟨b, i, l⟩, rfl⟩
      refine (StatementNotions.BVBFV.mem_componentSubspace _).2 fun b' i' => ?_
      rw [hpart]
      split_ifs with h
      · rw [h.1]
        exact hvT b l
      · exact Submodule.zero_mem _
    · rw [← sum_componentVector w]
      refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun i _ => ?_
      have hle : (T b).map (componentVector b i) ≤ Submodule.span ℝ (Set.range u) := by
        rw [← hspan b, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨b, i, l⟩, rfl⟩
      exact hle ⟨_, (StatementNotions.BVBFV.mem_componentSubspace w).1 hw b i, rfl⟩
  have hrange : Set.range (u ∘ φ.symm) = Set.range u := φ.symm.surjective.range_comp u
  have hiso' : ∀ b, ∀ v ∈ T b, ∀ w ∈ T (!b), v ⬝ᵥ w = 0 := by
    rintro (_ | _) v hv w hw
    · exact (dotProduct_comm _ _).trans (hiso w hw v hv)
    · exact hiso v hv w hw
  have hpair : ∀ b i l w, coordinatePairing n deg (u ⟨b, i, l⟩) w = 0 ↔
      v b l ⬝ᵥ (fun r => w (!b, i, r)) = 0 := fun b i l w =>
    coordinatePairing_componentVector_eq_zero_iff b i (hv b l) w
  have h := exists_isLagrangianFrame (u := u ∘ φ.symm) (du := du ∘ φ.symm)
    (isSymplecticEmbedding_of_dual (n := n) (ι := ι) hQ hdual)
    (fun r => FurtherTheorems.BVBFVGluing.componentVector_eq_zero_of_degree _ _ (hv _ _))
    (fun r x => ?_) (fun r s => ?_) fun w hw hw' => ?_
  · obtain ⟨m, c, f, hf⟩ := h
    rw [hrange, hu] at hf
    exact ⟨m, _, _, f, fun r => (φ.symm (c r)).1, hf, fun r y hy =>
      (componentVector_apply _ _ _ y).trans (if_neg fun h => hy h.1)⟩
  · rw [Function.comp_apply, hpair, componentMatrix_eq, hpart]
    split_ifs with h
    · rw [dotProduct_comm]
      exact horth _ _ _ (by rw [← h.1, Bool.not_not]; exact hvT _ _)
    · exact dotProduct_zero _
  · rw [Function.comp_apply, hpair, Function.comp_apply, hpart]
    split_ifs with h
    · exact hiso' _ _ (hvT _ _) _ (by rw [h.1]; exact hvT _ _)
    · exact dotProduct_zero _
  · rw [hrange, hu, StatementNotions.BVBFV.mem_componentSubspace]
    refine fun b i => hmax b _ (fun z hz => ?_) fun x => ?_
    · rw [← hspan] at hz
      refine Submodule.span_induction ?_ (dotProduct_zero _)
        (fun y z _ _ hy hz => by rw [dotProduct_add, hy, hz, add_zero])
        (fun c y _ hy => by rw [dotProduct_smul, hy, smul_zero]) hz
      rintro _ ⟨l, rfl⟩
      have h := hw' (φ ⟨!b, i, l⟩)
      rw [Function.comp_apply, φ.symm_apply_apply, coordinatePairing_symm, hpair, Bool.not_not] at h
      rwa [dotProduct_comm]
    · have h := hw (!b, i, x)
      rw [componentMatrix_eq, coordinatePairing_symm,
        coordinatePairing_componentVector_eq_zero_iff _ _ (hQ _ _), Bool.not_not] at h
      rwa [dotProduct_comm]

end FieldTheoryResults.BVBFV
