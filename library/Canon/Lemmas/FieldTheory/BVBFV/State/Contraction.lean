/-
The BV bracket of the effective action with itself, on two fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.State.Action

/-!
# Contracting two effective actions over the residual fields

A field `y` gives on the residual fields of each degree the linear form `v ↦ S (v, y)`, which the
BV pairing represents by a residual vector.  The value of the effective action on this vector and
a second field `x` is the contraction of two copies of the action over one pair of conjugate
residual fields.

## Main results

* `BVBFV.residualContraction_symm`
* `BVBFV.residualContraction_inr_inl`: on a field on `∂₂M` and one on `∂₁M` it is the sum over dual bases
  of the products of the boundary integrals of their representatives.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)

/-- The sign of an exchange as a natural power. -/
theorem koszulSign_eq_pow {a b : ℤ} {m : ℕ} (h : Even (a * b - m)) :
    koszulSign ℝ a b = (-1) ^ m := by
  rw [koszulSign, (Int.negOnePow_eq_iff _ _).2 h]
  simp [Int.negOnePow_def]

/-- The effective action changes by the Koszul sign when its two arguments change places. -/
theorem effectiveAction_swap (x y : (stateFields P).Point) :
    effectiveAction G [x, y] =
      koszulSign ℝ ((stateFields P).degree x.1) ((stateFields P).degree y.1) *
        effectiveAction G [y, x] :=
  (effectiveAction_mem G).2.2 [] [] x y

/-- The effective action joins only fields whose degrees add up to zero. -/
theorem effectiveAction_pair_eq_zero (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 0) :
    effectiveAction G [x, y] = 0 :=
  hasDegree_effectiveAction G _ (by simpa [GradedSpace.listDegree] using h)

/-- The effective action has no term of two residual fields. -/
theorem effectiveAction_residual_residual {g h : ℤ} (v : ResidualFields P g)
    (w : ResidualFields P h) :
    effectiveAction G [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) w] = 0 := by
  simp [effectiveAction, orderedAction, leftPoint]

/-- The component of a class of `H(M, ∂₁M)` as residual field. -/
theorem residualA_fst (k : ℕ) (a : P.cohomologyA k) (h : (k : ℤ) = 1 - (1 - (k : ℤ))) :
    (residualA P k a).1 ⟨k, h⟩ = a :=
  Pi.single_eq_same _ _

/-- The component of a class of `H(M, ∂₂M)` as residual field. -/
theorem residualB_snd (k : ℕ) (b : P.cohomologyB k)
    (h : (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (k : ℤ))) : (residualB P k b).2 ⟨k, h⟩ = b :=
  Pi.single_eq_same _ _

/-- The term of the effective action in a class of `H(M, ∂₂M)` and a field on `∂₁M`. -/
theorem effectiveAction_residualB_inl {k q : ℕ} (b : P.cohomologyB k)
    (α : formsOn P P.aPart q) :
    effectiveAction G [leftPoint (boundaryFields P) (residualB P k b), ⟨Sum.inr (Sum.inl q), α⟩] =
      (-1) ^ (n + 1) * (-1) ^ (k * (1 + q)) * boundaryWedgeIntegral
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k b).1.1) α.1 := by
  simp only [effectiveAction, orderedAction, leftPoint, mul_zero, add_zero]
  refine (finsum_eq_single _ ⟨k, by ring⟩
    fun l hl => absurd (Subsingleton.elim l _) hl).trans ?_
  simp only [residualB_snd]

/-- The term of the effective action in a field on `∂₂M` and a class of `H(M, ∂₁M)`. -/
theorem effectiveAction_inr_residualA {k p : ℕ} (β : formsOn P P.bPart p)
    (a : P.cohomologyA k) :
    effectiveAction G [⟨Sum.inr (Sum.inr p), β⟩, leftPoint (boundaryFields P) (residualA P k a)] =
      (-1) ^ n * (-1) ^ (p * (1 + k)) * boundaryWedgeIntegral β.1
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k a).1.1) := by
  simp only [effectiveAction, orderedAction, leftPoint, mul_zero, add_zero]
  refine (finsum_eq_single _ ⟨k, by ring⟩
    fun l hl => absurd (Subsingleton.elim l _) hl).trans ?_
  simp only [residualA_fst]

/-- The term of the effective action in two boundary fields. -/
theorem effectiveAction_inr_inl {p q : ℕ} (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) :
    effectiveAction G [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
      (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
        boundaryKernelIntegral G.propagator β.1 α.1 := by
  simp [effectiveAction, orderedAction]

/-- A residual field without component in `H(M, ∂₂M)` does not meet the fields on `∂₁M`. -/
theorem effectiveAction_residual_inl_of_compB {g : ℤ} {q : ℕ} (v : ResidualFields P g)
    (h : ∀ k, compB P g k v = 0) (α : formsOn P P.aPart q) :
    effectiveAction G [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inl q), α⟩] = 0 := by
  simp only [effectiveAction, orderedAction, leftPoint, mul_zero, add_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have hk := h k.1
  rw [compB, dif_pos k.2] at hk
  change v.2 k = 0 at hk
  rw [hk, ← zero_smul ℝ (0 : P.cohomologyB k.1), boundaryWedgeIntegral_repB_smul, zero_mul,
    mul_zero]

/-- A residual field without component in `H(M, ∂₁M)` does not meet the fields on `∂₂M`. -/
theorem effectiveAction_residual_inr_of_compA {g : ℤ} {q : ℕ} (v : ResidualFields P g)
    (h : ∀ k, compA P g k v = 0) (β : formsOn P P.bPart q) :
    effectiveAction G [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inr q), β⟩] = 0 := by
  rw [effectiveAction_swap]
  simp only [effectiveAction, orderedAction, leftPoint, mul_zero, add_zero]
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun k => ?_)
  have hk := h k.1
  rw [compA, dif_pos k.2] at hk
  change v.1 k = 0 at hk
  rw [hk, ← zero_smul ℝ (0 : P.cohomologyA k.1), boundaryWedgeIntegral_repA_smul, zero_mul,
    mul_zero]

/-- The linear form `v ↦ S (v, y)` on the residual fields of degree `g`. -/
def actionForm (g : ℤ) (y : (stateFields P).Point) : ResidualFields P g →ₗ[ℝ] ℝ where
  toFun v := effectiveAction G [leftPoint (boundaryFields P) v, y]
  map_add' v v' := (effectiveAction_mem G).1 [] [y] (Sum.inl ⟨g⟩) v v'
  map_smul' c v := (effectiveAction_mem G).2.1 [] [y] (Sum.inl ⟨g⟩) c v

@[simp]
theorem actionForm_apply (g : ℤ) (y : (stateFields P).Point) (v : ResidualFields P g) :
    actionForm G g y v = effectiveAction G [leftPoint (boundaryFields P) v, y] :=
  rfl

variable (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ)

/-- The value of the effective action on a field and the vector which represents
`v ↦ S (v, y)` on the residual fields of degree `g`. -/
def residualContraction (g : ℤ) (x y : (stateFields P).Point) : ℝ :=
  effectiveAction G [leftPoint (boundaryFields P) (dualVector b g (actionForm G g y)), x]

variable {b}

/-- Any vector which represents the form computes the contraction. -/
theorem residualContraction_eq (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1)
    (x y : (stateFields P).Point) (u : ResidualFields P h)
    (hu : ∀ v, b g h v u = actionForm G g y v) :
    residualContraction G b g x y = effectiveAction G [leftPoint (boundaryFields P) u, x] := by
  obtain rfl : h = -1 - g := by omega
  have e : dualVector b g (actionForm G g y) = u :=
    sub_eq_zero.1 (hb.eq_zero_of_pairing hgh fun v => by
      rw [map_sub, hb.pairing_dualVector, hu, sub_self])
  rw [residualContraction, e]

/-- The contraction vanishes where the form does. -/
theorem residualContraction_eq_zero_of_form (hb : IsOddSymplectic b) (g : ℤ)
    (x y : (stateFields P).Point) (h : ∀ v, actionForm G g y v = 0) :
    residualContraction G b g x y = 0 := by
  rw [residualContraction_eq G hb (h := -1 - g) (by ring) x y 0 fun v => by rw [map_zero, h]]
  exact (actionForm G (-1 - g) x).map_zero

/-- The contraction takes place in the degree opposite to that of the second field. -/
theorem residualContraction_eq_zero_of_degree (hb : IsOddSymplectic b) {g : ℤ}
    (x y : (stateFields P).Point) (h : g + (stateFields P).degree y.1 ≠ 0) :
    residualContraction G b g x y = 0 :=
  residualContraction_eq_zero_of_form G hb g x y fun _ => effectiveAction_pair_eq_zero G _ _ h

/-- A residual field is not contracted. -/
theorem residualContraction_residual_right (hb : IsOddSymplectic b) (g : ℤ) {h : ℤ}
    (x : (stateFields P).Point) (w : ResidualFields P h) :
    residualContraction G b g x (leftPoint (boundaryFields P) w) = 0 :=
  residualContraction_eq_zero_of_form G hb g x _ fun _ => effectiveAction_residual_residual G _ _

/-- The contraction with a residual field vanishes. -/
theorem residualContraction_residual_left (g : ℤ) {h : ℤ} (w : ResidualFields P h)
    (y : (stateFields P).Point) :
    residualContraction G b g (leftPoint (boundaryFields P) w) y = 0 :=
  effectiveAction_residual_residual G _ _

/-- **The contraction is symmetric.** -/
theorem residualContraction_symm (hb : IsOddSymplectic b) {g h : ℤ} (hgh : g + h = -1)
    (x y : (stateFields P).Point) : residualContraction G b g x y = residualContraction G b h y x := by
  obtain ⟨u, hu⟩ := hb.exists_pairing_eq hgh (actionForm G g y)
  obtain ⟨w, hw⟩ := hb.exists_pairing_eq (show h + g = -1 by omega) (actionForm G h x)
  rw [residualContraction_eq G hb hgh x y u hu, residualContraction_eq G hb (by omega) y x w hw,
    ← actionForm_apply, ← actionForm_apply, ← hw, ← hu, hb.2.2.2.1]

/-- A vector of degree zero pairing with all classes of `H(M, ∂₁M)` has no component in
`H(M, ∂₂M)`. -/
theorem compB_eq_zero_of_pairing (hb : IsResidualPairing P b) {h : ℤ} (u : ResidualFields P h)
    (hu : ∀ (p : ℕ) x, b (1 - (p : ℤ)) h (residualA P p x) u = 0) (q : ℕ) :
    compB P h q u = 0 := by
  obtain rfl := hb.eq_residualPairing P
  by_cases hq : q ≤ n + 1
  · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
    refine eq_zero_of_classPairing_right P (p := p) (by omega) _ fun x => ?_
    have e := hu p x
    rw [hb.1, residualPairing_residualA P u hp] at e
    simpa using e
  · exact P.cohomologyB_eq_zero (by omega) _

/-- A vector pairing to zero with all classes of `H(M, ∂₂M)` has no component in
`H(M, ∂₁M)`. -/
theorem compA_eq_zero_of_pairing (hb : IsResidualPairing P b) {h : ℤ} (u : ResidualFields P h)
    (hu : ∀ (q : ℕ) y, b ((n : ℤ) - 1 - q) h (residualB P q y) u = 0) (p : ℕ) :
    compA P h p u = 0 := by
  obtain rfl := hb.eq_residualPairing P
  by_cases hp : p ≤ n + 1
  · refine eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_
    have e := hu (n + 1 - p) y
    rw [hb.1, residualPairing_residualB P u (Nat.sub_le _ _),
      show n + 1 - (n + 1 - p) = p by omega] at e
    simpa using e
  · exact P.cohomologyA_eq_zero (by omega) _

/-- Two fields on `∂₁M` are not contracted. -/
theorem residualContraction_inl_inl (hb : IsResidualPairing P b) (g : ℤ) {q q' : ℕ}
    (α : formsOn P P.aPart q) (α' : formsOn P P.aPart q') :
    residualContraction G b g ⟨Sum.inr (Sum.inl q), α⟩ ⟨Sum.inr (Sum.inl q'), α'⟩ = 0 := by
  have ho := hb.isOddSymplectic P
  refine effectiveAction_residual_inl_of_compB G _ (compB_eq_zero_of_pairing hb _ fun p x => ?_) α
  by_cases hp : 1 - (p : ℤ) = g
  · subst hp
    rw [ho.pairing_dualVector, actionForm_apply]
    exact effectiveAction_residual_inl_of_compB G _ (fun k => compB_residualA P p k x) α'
  · rw [hb.2.1 _ _ (by omega)]
    rfl

/-- Two fields on `∂₂M` are not contracted. -/
theorem residualContraction_inr_inr (hb : IsResidualPairing P b) (g : ℤ) {q q' : ℕ}
    (β : formsOn P P.bPart q) (β' : formsOn P P.bPart q') :
    residualContraction G b g ⟨Sum.inr (Sum.inr q), β⟩ ⟨Sum.inr (Sum.inr q'), β'⟩ = 0 := by
  have ho := hb.isOddSymplectic P
  refine effectiveAction_residual_inr_of_compA G _ (compA_eq_zero_of_pairing hb _ fun k y => ?_) β
  by_cases hk : (n : ℤ) - 1 - k = g
  · subst hk
    rw [ho.pairing_dualVector, actionForm_apply]
    exact effectiveAction_residual_inr_of_compA G _ (fun p => compA_residualB P k p y) β'
  · rw [hb.2.1 _ _ (by omega)]
    rfl

/-- Representatives of dual bases give conjugate residual fields. -/
theorem pairing_residualB_residualA (hb : IsResidualPairing P b) {j k : ℕ}
    (x : P.cohomologyA j) (z : P.cohomologyB k) :
    b ((n : ℤ) - 1 - k) (1 - (j : ℤ)) (residualB P k z) (residualA P j x) =
      (-1) ^ (1 + n * (1 + j)) * P.wedgeIntegral (G.repB k z).1.1 (G.repA j x).1.1 := by
  have h := hb.2.2.2.2 j k (G.repA j x) (G.repB k z)
  rwa [G.classA_repA, G.classB_repB] at h

/-- The residual vector that represents the form given by a field on `∂₁M`, in dual bases. -/
theorem pairing_sum_residualA (hb : IsResidualPairing P b) {j k q : ℕ} (hj : j = q + 1)
    (hk : j + k = n + 1) {r : ℕ} (eA : Basis (Fin r) ℝ (P.cohomologyA j))
    (eB : Basis (Fin r) ℝ (P.cohomologyB k))
    (hdual : ∀ i l, P.wedgeIntegral (G.repB k (eB i)).1.1 (G.repA j (eA l)).1.1 =
      if i = l then 1 else 0)
    (α : formsOn P P.aPart q) (v : ResidualFields P ((n : ℤ) - 1 - k)) :
    b ((n : ℤ) - 1 - k) (1 - (j : ℤ)) v (∑ i, ((-1 : ℝ) ^ (1 + n * (1 + j)) *
        effectiveAction G [leftPoint (boundaryFields P) (residualB P k (eB i)),
          ⟨Sum.inr (Sum.inl q), α⟩]) • residualA P j (eA i)) =
      actionForm G ((n : ℤ) - 1 - k) ⟨Sum.inr (Sum.inl q), α⟩ v := by
  set u : ResidualFields P (1 - (j : ℤ)) := ∑ i, ((-1 : ℝ) ^ (1 + n * (1 + j)) *
    effectiveAction G [leftPoint (boundaryFields P) (residualB P k (eB i)),
      ⟨Sum.inr (Sum.inl q), α⟩]) • residualA P j (eA i) with hu
  have hA : ∀ (p : ℕ) x, b (1 - (p : ℤ)) (1 - (j : ℤ)) (residualA P p x) u =
      actionForm G (1 - (p : ℤ)) ⟨Sum.inr (Sum.inl q), α⟩ (residualA P p x) := by
    intro p x
    rw [hu, map_sum, Finset.sum_eq_zero fun i _ => by rw [map_smul, hb.2.2.1, smul_zero],
      actionForm_apply]
    exact (effectiveAction_residual_inl_of_compB G _ (fun l => compB_residualA P p l x) α).symm
  have hB : ∀ (l : ℕ) z, b ((n : ℤ) - 1 - l) (1 - (j : ℤ)) (residualB P l z) u =
      actionForm G ((n : ℤ) - 1 - l) ⟨Sum.inr (Sum.inl q), α⟩ (residualB P l z) := by
    intro l z
    by_cases hl : l = k
    · subst hl
      refine LinearMap.congr_fun
        (f := ((b ((n : ℤ) - 1 - l) (1 - (j : ℤ))).flip u).comp (residualB P l))
        (g := (actionForm G ((n : ℤ) - 1 - l) ⟨Sum.inr (Sum.inl q), α⟩).comp (residualB P l))
        (eB.ext fun i => ?_) z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, hu, map_sum,
        Finset.sum_eq_single i, map_smul, pairing_residualB_residualA G hb, hdual, if_pos rfl,
        smul_eq_mul, actionForm_apply]
      · rw [mul_one, mul_comm, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
      · intro i' _ hi
        rw [map_smul, pairing_residualB_residualA G hb, hdual, if_neg hi.symm, mul_zero,
          smul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    · rw [hb.2.1 _ _ (by omega), LinearMap.zero_apply, LinearMap.zero_apply, actionForm_apply]
      refine (effectiveAction_pair_eq_zero G _ _ ?_).symm
      show (n : ℤ) - 1 - l + (1 - (q : ℤ)) ≠ 0
      omega
  exact LinearMap.congr_fun (congrFun (residual_ext P (X := fun _ => ℝ)
    (f := fun g => (b g (1 - (j : ℤ))).flip u)
    (f' := fun g => actionForm G g ⟨Sum.inr (Sum.inl q), α⟩) hA hB) ((n : ℤ) - 1 - k)) v

/-- The sign of the contraction of two boundary fields. -/
theorem residualContraction_sign {m p q j k : ℕ} (hj : j = q + 1) (hk : k = p + 1) (hm : p + q + 1 = m) :
    (-1 : ℝ) ^ (1 + m * (1 + j)) * ((-1) ^ (m + 1) * (-1) ^ (k * (1 + q))) *
      ((-1) ^ q * ((-1) ^ m * (-1) ^ (p * (1 + j)))) = (-1) ^ (1 + p * (m + 1)) := by
  subst hj hk hm
  simp only [← pow_add]
  refine neg_one_pow_congr ?_
  by_cases hp : Even p <;> by_cases hq : Even q <;>
    simp [Nat.even_add, Nat.even_mul, hp, hq]

/-- The term of the effective action in a class of `H(M, ∂₁M)` before a field on `∂₂M`. -/
theorem effectiveAction_residualA_inr {p q j : ℕ} (hj : j = q + 1) (hpq : p + q + 1 = n)
    (β : formsOn P P.bPart p) (a : P.cohomologyA j) :
    effectiveAction G [leftPoint (boundaryFields P) (residualA P j a), ⟨Sum.inr (Sum.inr p), β⟩] =
      (-1) ^ q * ((-1) ^ n * (-1) ^ (p * (1 + j)) * boundaryWedgeIntegral β.1
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA j a).1.1)) := by
  have hsign : koszulSign ℝ (1 - (j : ℤ)) ((n : ℤ) - 1 - p) = (-1) ^ q :=
    koszulSign_eq_pow (by
      rw [show (1 - (j : ℤ)) * ((n : ℤ) - 1 - p) - q = -((q : ℤ) * (q + 1)) by
        rw [hj, ← hpq]; push_cast; ring]
      exact (Int.even_mul_succ_self _).neg)
  have e : effectiveAction G [leftPoint (boundaryFields P) (residualA P j a),
      ⟨Sum.inr (Sum.inr p), β⟩] = koszulSign ℝ (1 - (j : ℤ)) ((n : ℤ) - 1 - p) *
        effectiveAction G [⟨Sum.inr (Sum.inr p), β⟩,
          leftPoint (boundaryFields P) (residualA P j a)] := effectiveAction_swap G _ _
  rw [e, hsign, effectiveAction_inr_residualA]

/-- The contraction of two boundary fields in dual bases of one degree. -/
theorem residualContraction_inr_inl_degree (hb : IsResidualPairing P b) {p q j k : ℕ} (hj : j = q + 1)
    (hk : k = p + 1) (hpq : p + q + 1 = n) (β : formsOn P P.bPart p) (α : formsOn P P.aPart q)
    {r : ℕ} (eA : Basis (Fin r) ℝ (P.cohomologyA j)) (eB : Basis (Fin r) ℝ (P.cohomologyB k))
    (hdual : ∀ i l, P.wedgeIntegral (G.repB k (eB i)).1.1 (G.repA j (eA l)).1.1 =
      if i = l then 1 else 0) :
    residualContraction G b ((q : ℤ) - 1) ⟨Sum.inr (Sum.inr p), β⟩ ⟨Sum.inr (Sum.inl q), α⟩ =
      (-1) ^ (1 + p * (n + 1)) * ∑ i,
        boundaryWedgeIntegral β.1
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA j (eA i)).1.1) *
          boundaryWedgeIntegral
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (eB i)).1.1) α.1 := by
  rw [show (q : ℤ) - 1 = (n : ℤ) - 1 - k by omega,
    residualContraction_eq G (hb.isOddSymplectic P) (h := 1 - (j : ℤ)) (by omega) _ _ _
      (pairing_sum_residualA G hb hj (by omega) eA eB hdual α),
    ← actionForm_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, actionForm_apply, smul_eq_mul,
    effectiveAction_residualA_inr G hj hpq β (eA i), effectiveAction_residualB_inl]
  linear_combination (boundaryWedgeIntegral β.1
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA j (eA i)).1.1) *
    boundaryWedgeIntegral (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (eB i)).1.1)
      α.1) * residualContraction_sign hj hk hpq

/-- **The contraction of a field on `∂₂M` with one on `∂₁M`.** -/
theorem residualContraction_inr_inl (hb : IsResidualPairing P b) {p q : ℕ} (hpq : p + q + 1 = n)
    (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) {r : Fin (n + 2) → ℕ}
    (eA : ∀ k : Fin (n + 2), Basis (Fin (r k)) ℝ (P.cohomologyA k))
    (eB : ∀ k : Fin (n + 2), Basis (Fin (r k)) ℝ (P.cohomologyB (n + 1 - k)))
    (hdual : ∀ k i j, P.wedgeIntegral (G.repB _ (eB k i)).1.1 (G.repA _ (eA k j)).1.1 =
      if i = j then 1 else 0) :
    residualContraction G b ((q : ℤ) - 1) ⟨Sum.inr (Sum.inr p), β⟩ ⟨Sum.inr (Sum.inl q), α⟩ =
      (-1) ^ (1 + p * (n + 1)) * ∑ k : Fin (n + 2), ∑ i,
        boundaryWedgeIntegral β.1
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (eA k i)).1.1) *
          boundaryWedgeIntegral
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB _ (eB k i)).1.1) α.1 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2), (k : ℕ) = q + 1 := ⟨⟨q + 1, by omega⟩, rfl⟩
  rw [Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun i _ => by
      rw [boundaryWedgeIntegral_eq_zero_of_degree β.1 _
        (fun e => hl (Fin.ext (show (l : ℕ) = (k : ℕ) by omega))), zero_mul])
    (fun h => absurd (Finset.mem_univ k) h)]
  exact residualContraction_inr_inl_degree G hb hk (by omega) hpq β α (eA k) (eB k) (hdual k)

end BVBFV
