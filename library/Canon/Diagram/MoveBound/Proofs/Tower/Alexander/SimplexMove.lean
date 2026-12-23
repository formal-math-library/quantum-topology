/-
Moving some facets of a simplex across it to the others.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Lemmas.ThreeDIndex.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# The move across a simplex

The facets of a simplex opposite to some of its vertices are carried onto the other facets by a
homeomorphism with boundedly many pieces which moves only points of a thin wedge round the simplex.
The wedge avoids any finitely many polytopes that meet the simplex only in the rim of these facets.

## Main definitions

* `LowDimensionalTopology.Tower.shiftLength`, `LowDimensionalTopology.Tower.facetFloor`.

## Main results

* `LowDimensionalTopology.Tower.exists_simplexMove`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The length of the shift at heights `u` and `r` above the two sides of the wedge of slope `k`. -/
def shiftLength (k u r : ℝ) : ℝ :=
  max 0 (min (k * u + r) (u / k + r))

/-- Shifting one way is undone by shifting the other way. -/
theorem shiftLength_swap {k : ℝ} (hk : 1 < k) (u r : ℝ) :
    shiftLength k (r - shiftLength k u r) (u + shiftLength k u r) = shiftLength k u r := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have e₁ : k * r + u = k * (u / k + r) := by field_simp; ring
  have e₂ : r / k + u = (k * u + r) / k := by field_simp; ring
  rcases le_or_gt (min (k * u + r) (u / k + r)) 0 with h | h
  · have hs : shiftLength k u r = 0 := max_eq_left h
    rw [hs, sub_zero, add_zero, shiftLength]
    refine max_eq_left ?_
    rw [e₁, e₂]
    rcases min_le_iff.1 h with h | h
    · exact min_le_iff.2 (.inr (div_nonpos_of_nonpos_of_nonneg h hk0.le))
    · exact min_le_iff.2 (.inl (mul_nonpos_of_nonneg_of_nonpos hk0.le h))
  · have hs : shiftLength k u r = min (k * u + r) (u / k + r) := max_eq_right h.le
    have hu : u / k ≤ k * u ↔ 0 ≤ u := by
      rw [div_le_iff₀ hk0]
      constructor <;> intro h' <;> nlinarith [mul_lt_mul_of_pos_left hk hk0]
    rw [hs]
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    rcases le_total 0 u with h0 | h0
    · have hmin : min (k * u + r) (u / k + r) = u / k + r := min_eq_right (by linarith [hu.2 h0])
      rw [hmin, shiftLength, show k * (r - (u / k + r)) + (u + (u / k + r)) = u / k + r by
        field_simp; ring, min_eq_left, max_eq_right h2.le]
      rw [show (r - (u / k + r)) / k + (u + (u / k + r)) = u / k + r + u * (1 - 1 / k ^ 2) by
        field_simp; ring]
      have : 0 ≤ u * (1 - 1 / k ^ 2) := mul_nonneg h0 (sub_nonneg.2 (by
        rw [div_le_one (by positivity)]; nlinarith))
      linarith
    · have hmin : min (k * u + r) (u / k + r) = k * u + r := by
        refine min_eq_left ?_
        rcases h0.lt_or_eq with h' | h'
        · linarith [lt_of_not_ge fun hle => h'.not_ge (hu.1 hle)]
        · simp [h']
      rw [hmin, shiftLength, show (r - (k * u + r)) / k + (u + (k * u + r)) = k * u + r by
        field_simp; ring, min_eq_right, max_eq_right h1.le]
      rw [show k * (r - (k * u + r)) + (u + (k * u + r)) = k * u + r + u * (1 - k ^ 2) by ring]
      have : 0 ≤ u * (1 - k ^ 2) := mul_nonneg_of_nonpos_of_nonpos h0 (by nlinarith)
      linarith

/-- Inside the wedge no weighted sum of the heights with weights of ratio below the slope is
non-positive, so the shift vanishes where one is. -/
theorem shiftLength_eq_zero {k a b u r : ℝ} (ha : 0 < a) (hb : 0 < b) (hka : b < k * a)
    (hkb : a < k * b) (h : a * u + b * r ≤ 0) : shiftLength k u r = 0 := by
  have hk : 1 < k := by nlinarith
  have hk0 : 0 < k := zero_lt_one.trans hk
  refine max_eq_left (le_of_not_gt fun hlt => ?_)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  have e : (k - 1 / k) * (a * u + b * r) =
      (a - b / k) * (k * u + r) + (b * k - a) * (u / k + r) := by
    field_simp; ring
  have hk2 : 0 < k - 1 / k := by
    have : 1 / k < 1 := (div_lt_one hk0).2 hk
    linarith
  nlinarith [mul_pos (sub_pos.2 ((div_lt_iff₀ hk0).2 (by linarith) : b / k < a)) h1,
    mul_pos (sub_pos.2 (by linarith : a < b * k)) h2,
    mul_nonpos_of_nonneg_of_nonpos hk2.le h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- If the points of a polytope in a simplex all lie in a facet opposite to a vertex in `Q`, some
non-negative weights of the coordinates, not all zero on `Q`, are non-positive on the polytope. -/
theorem exists_weights (b : AffineBasis ι ℝ E) {Q : Finset ι} (hQ : Q.Nonempty) (t : Finset E)
    (h : ∀ x ∈ convexHull ℝ (t : Set E), (∀ i, 0 ≤ b.coord i x) → ∃ q ∈ Q, b.coord q x = 0) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ 0 < ∑ q ∈ Q, a q ∧
      ∀ x ∈ convexHull ℝ (t : Set E), ∑ i, a i * b.coord i x ≤ 0 := by
  classical
  let gen : E ⊕ ι → ι → ℝ := Sum.elim (fun y i => b.coord i y) fun j => -Pi.single j 1
  rcases ThreeDIndex.mem_cone_or_exists_neg (K := ℝ) (t.disjSum Finset.univ) gen
      (fun i => if i ∈ Q then 1 else 0) with ⟨c, hc, hv⟩ | ⟨φ, hφ, hneg⟩
  · exfalso
    have hi : ∀ i, (∑ y ∈ t, c (.inl y) * b.coord i y) - c (.inr i) = if i ∈ Q then 1 else 0 :=
      fun i => by
        have := congrFun hv i
        simpa [Finset.sum_disjSum, gen, Pi.single_apply, sub_eq_add_neg] using this
    have hct : ∀ y ∈ t, 0 ≤ c (.inl y) := fun y hy => hc _ (by simpa using hy)
    have hcr : ∀ i, 0 ≤ c (.inr i) := fun i => hc _ (by simp)
    obtain ⟨q, hq⟩ := hQ
    have hM : 0 < ∑ y ∈ t, c (.inl y) := by
      refine (Finset.sum_nonneg hct).lt_of_ne fun h0 => ?_
      have h0' := (Finset.sum_eq_zero_iff_of_nonneg hct).1 h0.symm
      have := hi q
      rw [if_pos hq, Finset.sum_eq_zero fun y hy => by rw [h0' y hy, zero_mul]] at this
      linarith [hcr q]
    have hx := t.centerMass_mem_convexHull (s := (t : Set E)) hct hM (z := id) fun y hy => hy
    set x := t.centerMass (fun y => c (.inl y)) id
    have hcoord : ∀ i, b.coord i x = ((if i ∈ Q then 1 else 0) + c (.inr i)) /
        ∑ y ∈ t, c (.inl y) := fun i => by
      have hw : ∑ y ∈ t, c (.inl y) / ∑ z ∈ t, c (.inl z) = 1 := by
        rw [← Finset.sum_div, div_self hM.ne']
      have hx' : x = t.affineCombination ℝ id fun y => c (.inl y) / ∑ z ∈ t, c (.inl z) := by
        rw [t.affineCombination_eq_linear_combination _ _ hw]
        simp [x, Finset.centerMass, Finset.smul_sum, smul_smul, div_eq_inv_mul]
      rw [hx', t.map_affineCombination _ _ hw, t.affineCombination_eq_linear_combination _ _ hw,
        ← hi i, sub_add_cancel, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [div_mul_eq_mul_div]
    obtain ⟨q', hq', hzero⟩ := h x hx fun i => by
      rw [hcoord]
      exact div_nonneg (add_nonneg (by split_ifs <;> norm_num) (hcr i)) hM.le
    rw [hcoord, if_pos hq', div_eq_zero_iff] at hzero
    rcases hzero with h0 | h0 <;> linarith [hcr q']
  · have hφi : ∀ w : ι → ℝ, φ w = ∑ i, w i * φ (Pi.single i 1) := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [map_sum]
    refine ⟨fun i => -φ (Pi.single i 1), fun i => ?_, ?_, fun x hx => ?_⟩
    · simpa [gen] using hφ (.inr i) (by simp)
    · rw [hφi] at hneg
      simpa [Finset.sum_ite_mem, Finset.sum_neg_distrib, ite_mul] using hneg
    · let F : E →ᵃ[ℝ] ℝ := φ.toAffineMap.comp (AffineMap.pi fun i => b.coord i)
      have hF : ∀ y, F y = ∑ i, b.coord i y * φ (Pi.single i 1) := fun y => hφi _
      have hsub : convexHull ℝ (t : Set E) ⊆ F ⁻¹' Ici 0 := by
        refine convexHull_min (fun y hy => ?_) ((convex_Ici 0).affine_preimage F)
        rw [mem_preimage, mem_Ici, hF]
        refine (hφ (.inl y) (by simpa using hy)).trans_eq ?_
        exact hφi _
      have := hsub hx
      simp only [mem_preimage, mem_Ici, hF] at this
      simp only [neg_mul, Finset.sum_neg_distrib, Left.neg_nonpos_iff]
      simpa [mul_comm] using this

/-- The scaled least coordinate at some vertices: the height along the axis above the facets
opposite to them. -/
def facetFloor (b : AffineBasis ι ℝ E) {Q : Finset ι} (hQ : Q.Nonempty) (x : E) : ℝ :=
  Q.inf' hQ fun q => (Q.card : ℝ) * b.coord q x

omit [Fintype ι] [DecidableEq ι] in
/-- The height is at most the sum of the coordinates. -/
theorem facetFloor_le_sum (b : AffineBasis ι ℝ E) {Q : Finset ι} (hQ : Q.Nonempty) (x : E) :
    facetFloor b hQ x ≤ ∑ q ∈ Q, b.coord q x := by
  have h := Q.card_nsmul_le_sum (fun q => (Q.card : ℝ) * b.coord q x) (facetFloor b hQ x)
    fun q hq => Finset.inf'_le _ hq
  rw [nsmul_eq_mul, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast hQ.card_pos)

/-- **The move across a simplex.**  The facets opposite to the vertices in `Q` go onto the others,
by at most `2 |Q| |Qᶜ| + 1` affine pieces, fixing given polytopes that meet the simplex only in the
rim of these facets. -/
theorem exists_simplexMove [FiniteDimensional ℝ E] (b : AffineBasis ι ℝ E) {Q P : Finset ι}
    (hQ : Q.Nonempty) (hP : P.Nonempty) (hPQ : P = Qᶜ) (𝒳 : Finset (Finset E))
    (hX : ∀ t ∈ 𝒳, ∀ x ∈ convexHull ℝ (t : Set E), (∀ i, 0 ≤ b.coord i x) →
      (∃ q ∈ Q, b.coord q x = 0) ∧ ∃ p ∈ P, b.coord p x = 0) :
    ∃ h : E ≃ₜ E, HasPieces (2 * (Q.card * P.card) + 1) h ∧
      Bornology.IsBounded {x | h x ≠ x} ∧ (∀ t ∈ 𝒳, EqOn h id (convexHull ℝ (t : Set E))) ∧
      h '' {x | (∀ i, 0 ≤ b.coord i x) ∧ ∃ q ∈ Q, b.coord q x = 0} =
        {x | (∀ i, 0 ≤ b.coord i x) ∧ ∃ p ∈ P, b.coord p x = 0} := by
  classical
  set u := facetFloor b hQ with hu
  set r := facetFloor b hP with hr
  -- weights, hence a slope
  have hwt : ∀ t ∈ 𝒳, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ x ∈ convexHull ℝ (t : Set E), α * u x + β * r x ≤ 0 := fun t ht => by
    obtain ⟨a, ha, haQ, hat⟩ := exists_weights b hQ t fun x hx h0 => (hX t ht x hx h0).1
    obtain ⟨a', ha', haP, hat'⟩ := exists_weights b hP t fun x hx h0 => (hX t ht x hx h0).2
    refine ⟨(∑ q ∈ Q, (a q + a' q)) / Q.card, (∑ p ∈ P, (a p + a' p)) / P.card,
      div_pos (haQ.trans_le (Finset.sum_le_sum fun q _ => by linarith [ha' q]))
        (by exact_mod_cast hQ.card_pos),
      div_pos (haP.trans_le (Finset.sum_le_sum fun q _ => by linarith [ha q]))
        (by exact_mod_cast hP.card_pos), fun x hx => ?_⟩
    have hle : ∀ {S : Finset ι} (hS : S.Nonempty),
        (∑ q ∈ S, (a q + a' q)) / S.card * facetFloor b hS x ≤
          ∑ q ∈ S, (a q + a' q) * b.coord q x := fun {S} hS => by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hS.card_pos), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (ha q) (ha' q))
      exact (Finset.inf'_le _ hq).trans (mul_comm _ _).le
    refine le_trans (add_le_add (hle hQ) (hle hP)) ?_
    rw [hPQ, Finset.sum_add_sum_compl]
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [hat x hx, hat' x hx]
  choose! α β hα hβ hαβ using hwt
  obtain ⟨k, hk, hkt⟩ : ∃ k : ℝ, 1 < k ∧ ∀ t ∈ 𝒳, β t < k * α t ∧ α t < k * β t := by
    refine ⟨2 + ∑ t ∈ 𝒳, (|β t / α t| + |α t / β t|), ?_, fun t ht => ?_⟩
    · have : 0 ≤ ∑ t ∈ 𝒳, (|β t / α t| + |α t / β t|) := Finset.sum_nonneg fun t _ => by positivity
      linarith
    · have := Finset.single_le_sum (f := fun t => |β t / α t| + |α t / β t|)
        (fun t _ => by positivity) ht
      constructor
      · rw [← div_lt_iff₀ (hα t ht)]
        linarith [le_abs_self (β t / α t), abs_nonneg (α t / β t)]
      · rw [← div_lt_iff₀ (hβ t ht)]
        linarith [le_abs_self (α t / β t), abs_nonneg (β t / α t)]
  have hk0 : 0 < k := zero_lt_one.trans hk
  -- the axis
  set v : E := ((Q.card : ℝ) * P.card)⁻¹ • ∑ q ∈ Q, ∑ p ∈ P, (b q - b p) with hv
  have hlin : ∀ i x (s : ℝ), b.coord i (x + s • v) =
      b.coord i x + s * if i ∈ Q then (Q.card : ℝ)⁻¹ else -(P.card : ℝ)⁻¹ := fun i x s => by
    have h1 : (b.coord i).linear v = if i ∈ Q then (Q.card : ℝ)⁻¹ else -(P.card : ℝ)⁻¹ := by
      have hd : ∀ j l, (b.coord i).linear (b j - b l) =
          (if i = j then 1 else 0) - if i = l then 1 else 0 := fun j l => by
        rw [← vsub_eq_sub, AffineMap.linearMap_vsub]
        simp [b.coord_apply]
      have hQc : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
      have hPc : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
      rw [hv, map_smul, map_sum, Finset.sum_congr rfl fun q _ =>
        (map_sum (b.coord i).linear (fun p => b q - b p) P).trans
          (Finset.sum_congr rfl fun p _ => hd q p)]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul,
        smul_eq_mul]
      by_cases hi : i ∈ Q
      · rw [if_pos hi, if_neg (show i ∉ P by simp [hPQ, hi])]
        simp [hi]
        field_simp
      · rw [if_pos (show i ∈ P by simp [hPQ, hi]), if_neg hi]
        simp [hi]
        field_simp
    rw [show x + s • v = s • v +ᵥ x from (add_comm _ _).trans rfl, AffineMap.map_vadd]
    rw [map_smul, h1, vadd_eq_add, smul_eq_mul, add_comm]
  have hshift : ∀ x (s : ℝ), u (x + s • v) = u x + s ∧ r (x + s • v) = r x - s := fun x s => by
    have hmap : ∀ {S : Finset ι} (hS : S.Nonempty) (d : ℝ) (f : ι → ℝ),
        (S.inf' hS fun q => f q + d) = S.inf' hS f + d := fun {S} hS d f => by
      obtain ⟨q, hq, he⟩ := S.exists_mem_eq_inf' hS f
      exact le_antisymm ((Finset.inf'_le (fun q => f q + d) hq).trans_eq (by rw [he]))
        (Finset.le_inf' hS _ fun j hj => add_le_add (Finset.inf'_le f hj) le_rfl)
    constructor
    · rw [hu, facetFloor, facetFloor, ← hmap]
      refine Finset.inf'_congr hQ rfl fun q hq => ?_
      rw [hlin, if_pos hq, mul_add, ← mul_assoc, mul_comm (Q.card : ℝ) s, mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hQ.card_pos.ne'), mul_one]
    · rw [hr, facetFloor, facetFloor, sub_eq_add_neg, ← hmap]
      refine Finset.inf'_congr hP rfl fun q hq => ?_
      rw [hlin, if_neg (by simpa [hPQ] using hq), mul_add, ← mul_assoc, mul_comm (P.card : ℝ) s,
        mul_assoc, mul_neg, mul_inv_cancel₀ (by exact_mod_cast hP.card_pos.ne'), mul_neg, mul_one]
  let σ : E → ℝ := fun x => shiftLength k (u x) (r x)
  let τ : E → ℝ := fun x => shiftLength k (r x) (u x)
  have hur : Continuous u ∧ Continuous r :=
    ⟨Continuous.finset_inf'_apply _ fun i _ =>
      continuous_const.mul (b.coord i).continuous_of_finiteDimensional,
     Continuous.finset_inf'_apply _ fun i _ =>
      continuous_const.mul (b.coord i).continuous_of_finiteDimensional⟩
  let h : E ≃ₜ E :=
    { toFun := fun x => x + σ x • v
      invFun := fun y => y + (-τ y) • v
      left_inv := fun x => by
        obtain ⟨h1, h2⟩ := hshift x (σ x)
        show x + σ x • v + (-shiftLength k (r (x + σ x • v)) (u (x + σ x • v))) • v = x
        rw [h1, h2, shiftLength_swap hk, neg_smul, add_neg_cancel_right]
      right_inv := fun y => by
        obtain ⟨h1, h2⟩ := hshift y (-τ y)
        show y + (-τ y) • v + shiftLength k (u (y + (-τ y) • v)) (r (y + (-τ y) • v)) • v = y
        rw [h1, h2, sub_neg_eq_add, ← sub_eq_add_neg, shiftLength_swap hk, neg_smul,
          neg_add_cancel_right]
      continuous_toFun := continuous_id.add ((continuous_const.max
        (((continuous_const.mul hur.1).add hur.2).min
          ((hur.1.div_const k).add hur.2))).smul continuous_const)
      continuous_invFun := continuous_id.add (((continuous_const.max
        (((continuous_const.mul hur.2).add hur.1).min
          ((hur.2.div_const k).add hur.1))).neg).smul continuous_const) }
  refine ⟨h, ?_, ?_, fun t ht x hx => ?_, ?_⟩
  · let idx := Option (Bool × {q // q ∈ Q} × {p // p ∈ P})
    have hcard : Fintype.card idx = 2 * (Q.card * P.card) + 1 := by simp [idx]
    let f : idx → E →ᵃ[ℝ] ℝ := fun o => o.elim 0 fun z =>
      (if z.1 then k else 1 / k) • (Q.card : ℝ) • b.coord z.2.1.1 + (P.card : ℝ) • b.coord z.2.2.1
    refine ⟨fun j => AffineMap.id ℝ E + (LinearMap.toSpanSingleton ℝ E v).toAffineMap.comp
      (f ((Fintype.equivFinOfCardEq hcard).symm j)), fun x _ => ?_⟩
    obtain ⟨q, hq, hqx⟩ := Q.exists_mem_eq_inf' hQ fun q => (Q.card : ℝ) * b.coord q x
    obtain ⟨p, hp, hpx⟩ := P.exists_mem_eq_inf' hP fun q => (P.card : ℝ) * b.coord q x
    have key : ∃ o, σ x = f o x := by
      rcases max_choice 0 (min (k * u x + r x) (u x / k + r x)) with h0 | h0
      · exact ⟨none, h0.trans (by simp [f])⟩
      rcases min_choice (k * u x + r x) (u x / k + r x) with h1 | h1
      · exact ⟨some (true, ⟨q, hq⟩, ⟨p, hp⟩), (h0.trans h1).trans (by
          simp [f, hu, hr, facetFloor, hqx, hpx])⟩
      · exact ⟨some (false, ⟨q, hq⟩, ⟨p, hp⟩), (h0.trans h1).trans (by
          simp [f, hu, hr, facetFloor, hqx, hpx, div_eq_inv_mul])⟩
    obtain ⟨o, ho⟩ := key
    exact ⟨Fintype.equivFinOfCardEq hcard o, by
      show x + σ x • v = _
      simp [ho]⟩
  · -- the wedge is bounded
    set c : ℝ := 1 / (k - 1)
    refine Bornology.IsBounded.subset ?_ (show {x | h x ≠ x} ⊆
      (fun x i => b.coord i x) ⁻¹' Icc (fun _ => -c) fun _ => 1 + Fintype.card ι * c from ?_)
    · let T : E →ᵃ[ℝ] (ι → ℝ) := AffineMap.pi fun i => b.coord i
      have hinj : Injective T := fun x y hxy => b.ext_elem fun i => congrFun hxy i
      obtain ⟨g, hg⟩ := T.linear.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 ((AffineMap.linear_injective_iff T).2 hinj))
      have hcomp := ((isCompact_Icc (a := fun _ : ι => -c)
        (b := fun _ => 1 + Fintype.card ι * c)).image
        (g.continuous_of_finiteDimensional.comp (continuous_id.sub
          (continuous_const (y := T 0))))).isBounded
      refine hcomp.subset fun x hx => ⟨T x, hx, ?_⟩
      have : T x - T 0 = T.linear x := by simp [congrFun T.decomp x]
      show g (T x - T 0) = x
      rw [this]
      exact LinearMap.congr_fun hg x
    · intro x hx
      have hs : σ x ≠ 0 := fun h0 => hx (by show x + σ x • v = x; simp [h0])
      have hpos : 0 < min (k * u x + r x) (u x / k + r x) :=
        lt_of_not_ge fun h0 => hs (max_eq_left h0)
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hpos
      have h2' : 0 < u x + k * r x := by
        have := mul_pos hk0 h2
        rwa [mul_add, mul_div_cancel₀ _ hk0.ne'] at this
      have hw : u x + r x ≤ 1 := by
        refine (add_le_add (facetFloor_le_sum b hQ x) (facetFloor_le_sum b hP x)).trans_eq ?_
        rw [hPQ, Finset.sum_add_sum_compl, b.sum_coord_apply_eq_one]
      have hc : 0 < c := by positivity
      have hlow : -c ≤ u x ∧ -c ≤ r x := by
        constructor <;> rw [neg_le, le_div_iff₀ (sub_pos.2 hk)] <;> nlinarith
      have hlo : ∀ i, -c ≤ b.coord i x := fun i => by
        have key : ∀ {S : Finset ι} (hS : S.Nonempty), i ∈ S → -c ≤ facetFloor b hS x →
            -c ≤ b.coord i x := fun {S} hS hi hle => by
          have := hle.trans (Finset.inf'_le _ hi)
          have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
          rcases le_total 0 (b.coord i x) with h | h
          · linarith
          · nlinarith
        by_cases hi : i ∈ Q
        · exact key hQ hi hlow.1
        · exact key hP (by simp [hPQ, hi]) hlow.2
      refine ⟨hlo, fun i => ?_⟩
      have hsum := b.sum_coord_apply_eq_one (k := ℝ) x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
      have : -((Fintype.card ι : ℝ) * c) ≤ ∑ j ∈ Finset.univ.erase i, b.coord j x := by
        refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (-c) fun j _ => hlo j)
        rw [nsmul_eq_mul]
        have : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
          exact_mod_cast Finset.card_le_univ _
        nlinarith
      linarith
  · show x + σ x • v = x
    rw [show σ x = 0 from shiftLength_eq_zero (hα t ht) (hβ t ht) (hkt t ht).1 (hkt t ht).2
      (hαβ t ht x hx), zero_smul, add_zero]
  · have hfl : ∀ {S : Finset ι} (hS : S.Nonempty) x, (∀ i, 0 ≤ b.coord i x) →
        ((∃ q ∈ S, b.coord q x = 0) ↔ facetFloor b hS x = 0) := fun {S} hS x h0 => by
      constructor
      · rintro ⟨q, hq, hz⟩
        exact le_antisymm ((Finset.inf'_le _ hq).trans (by simp [hz]))
          (Finset.le_inf' hS _ fun j _ => mul_nonneg (Nat.cast_nonneg _) (h0 j))
      · intro hz
        obtain ⟨q, hq, hqx⟩ := S.exists_mem_eq_inf' hS fun q => (S.card : ℝ) * b.coord q x
        refine ⟨q, hq, ?_⟩
        rw [facetFloor, hqx, mul_eq_zero] at hz
        exact hz.resolve_left (by exact_mod_cast hS.card_pos.ne')
    have hnn : ∀ x, (∀ i, 0 ≤ b.coord i x) ↔ 0 ≤ u x ∧ 0 ≤ r x := fun x => by
      refine ⟨fun h0 => ⟨Finset.le_inf' _ _ fun q _ => mul_nonneg (Nat.cast_nonneg _) (h0 q),
        Finset.le_inf' _ _ fun q _ => mul_nonneg (Nat.cast_nonneg _) (h0 q)⟩, fun h0 i => ?_⟩
      by_cases hi : i ∈ Q
      · exact nonneg_of_mul_nonneg_right (h0.1.trans (Finset.inf'_le _ hi))
          (by exact_mod_cast hQ.card_pos)
      · exact nonneg_of_mul_nonneg_right
          (h0.2.trans (Finset.inf'_le _ (show i ∈ P by simp [hPQ, hi])))
          (by exact_mod_cast hP.card_pos)
    have hside : ∀ s : ℝ, 0 ≤ s → shiftLength k 0 s = s := fun s hs => by
      simp [shiftLength, hs]
    ext y
    constructor
    · rintro ⟨x, ⟨h0, hq⟩, rfl⟩
      have hux : u x = 0 := (hfl hQ x h0).1 hq
      have hrx : 0 ≤ r x := ((hnn x).1 h0).2
      have hs : σ x = r x := by show shiftLength k (u x) (r x) = _; rw [hux, hside _ hrx]
      obtain ⟨h1, h2⟩ := hshift x (σ x)
      have hnn' : ∀ i, 0 ≤ b.coord i (x + σ x • v) := (hnn _).2
        ⟨by rw [h1, hux, hs]; linarith, by rw [h2, hs, sub_self]⟩
      exact ⟨hnn', (hfl hP _ hnn').2 (h2.trans (by rw [hs, sub_self]))⟩
    · rintro ⟨h0, hp⟩
      have hry : r y = 0 := (hfl hP y h0).1 hp
      have huy : 0 ≤ u y := ((hnn y).1 h0).1
      have hs : τ y = u y := by show shiftLength k (r y) (u y) = _; rw [hry, hside _ huy]
      obtain ⟨h1, h2⟩ := hshift y (-τ y)
      have hnn' : ∀ i, 0 ≤ b.coord i (y + (-τ y) • v) := (hnn _).2
        ⟨by rw [h1, hs, add_neg_cancel], by rw [h2, hry, hs]; linarith⟩
      exact ⟨h.symm y, ⟨hnn', (hfl hQ _ hnn').2 (h1.trans (by rw [hs, add_neg_cancel]))⟩,
        h.apply_symm_apply y⟩

end LowDimensionalTopology.Tower
