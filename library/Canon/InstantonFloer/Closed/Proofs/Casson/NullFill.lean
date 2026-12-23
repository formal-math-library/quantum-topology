/-
A loop of surface tuples filled by irreducible tuples with two more handles.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.PadTwo
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.System
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Filling a rectangle after two stabilisations

Let the four edges of a square carry continuously differentiable paths of tuples in `SU(2)` on
which the product of the commutators is `1`.  Each member misses a point of the sphere, so it
extends to the square by linear interpolation of Cayley coordinates, and the product of the
commutators of the extension misses a point as well.  Two more handles take the inverse of this
product by an explicit section of the commutator of quaternions, and a collar joins the values of
the section to given irreducible values of the two handles on the edges.  So the square is filled
by irreducible tuples with product `1`, although the loop of the old tuples alone need not be.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_irreducibleFill`
-/

noncomputable section

open Set Topology Quaternion Module
open Canon.CassonHeegaard
open scoped ContDiff Quaternion commutatorElement

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-! ### Quaternions -/

/-- The direction of a quaternion is continuous away from zero. -/
theorem continuousAt_ofQuaternion {q : ℍ[ℝ]} (hq : q ≠ 0) : ContinuousAt ofQuaternion q := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine ContinuousAt.congr (f := fun z => quaternionEntries (unitize z)) ?_ ?_
  · exact (LinearMap.continuous_of_finiteDimensional quaternionEntries).continuousAt.comp
      (contDiffAt_unitize hq).continuousAt
  · filter_upwards [isOpen_ne.mem_nhds hq] with z hz
    funext r c
    rw [← toQuaternion_ofQuaternion hz]
    exact quaternionEntries_toQuaternion _ r c

/-- The direction of a continuous family of non-zero quaternions is continuous. -/
theorem continuous_ofQuaternion {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => ofQuaternion (f x) :=
  continuous_iff_continuousAt.2 fun x =>
    (continuousAt_ofQuaternion (h0 x)).comp hf.continuousAt

/-- The element `1` is the direction of `1`. -/
theorem ofQuaternion_one : ofQuaternion 1 = 1 := by
  rw [← map_one toQuaternion, ofQuaternion_toQuaternion]

/-- Only `1` has real part `1` among the quaternions of `SU(2)`. -/
theorem re_toQuaternion_lt_one {A : SUTwoGroup} (h : A ≠ 1) : (toQuaternion A).re < 1 := by
  have hn : normSq (toQuaternion A) = 1 := by rw [normSq_eq_norm_mul_self, norm_toQuaternion,
    one_mul]
  rw [normSq_def'] at hn
  by_contra! hge
  refine h (toQuaternion_injective ?_)
  have h1 : (toQuaternion A).re ^ 2 ≥ 1 := by nlinarith
  have hI : (toQuaternion A).imI = 0 := by nlinarith
  have hJ : (toQuaternion A).imJ = 0 := by nlinarith
  have hK : (toQuaternion A).imK = 0 := by nlinarith
  have hR : (toQuaternion A).re = 1 := by nlinarith
  rw [map_one]
  ext <;> simp [hR, hI, hJ, hK]

/-- The square of `1 - u` for a unit quaternion `u`. -/
theorem one_sub_mul_self {u : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    (1 - u) * (1 - u) = -((2 * (1 - u.re)) • u) := by
  have hn : normSq u = 1 := by rw [normSq_eq_norm_mul_self, hu, one_mul]
  rw [normSq_def'] at hn
  ext <;> simp <;> nlinarith

/-- A quaternion with positive real part is not zero. -/
theorem ne_zero_of_re_pos {q : ℍ[ℝ]} (h : 0 < q.re) : q ≠ 0 := by
  rintro rfl
  simp at h

/-- **The Cayley coordinate**: the square of a multiple of `1 - u` points to `-u`. -/
theorem ofQuaternion_neg_sq {A : SUTwoGroup} (hA : A ≠ 1) {c : ℝ} (hc : c ≠ 0) :
    ofQuaternion (-((c • (1 - toQuaternion A)) * (c • (1 - toQuaternion A)))) = A := by
  have hlt := re_toQuaternion_lt_one hA
  have hpos : 0 < c * c * (2 * (1 - (toQuaternion A).re)) :=
    mul_pos (mul_self_pos.2 hc) (by linarith)
  have he : -((c • (1 - toQuaternion A)) * (c • (1 - toQuaternion A))) =
      (c * c * (2 * (1 - (toQuaternion A).re))) • toQuaternion A := by
    rw [smul_mul_smul_comm, one_sub_mul_self (norm_toQuaternion A), smul_neg, neg_neg, smul_smul]
  rw [he]
  refine toQuaternion_injective ?_
  rw [toQuaternion_ofQuaternion (smul_ne_zero hpos.ne' (toQuaternion_ne_zero A)),
    unitize_smul hpos, unitize_of_norm_eq_one (norm_toQuaternion A)]

/-! ### The section of the commutator -/

/-- The unit `i`. -/
def quatI : ℍ[ℝ] := imQuaternion ![1, 0, 0]

/-- The unit `-j`, which is `i * k`. -/
def quatNegJ : ℍ[ℝ] := imQuaternion ![0, -1, 0]

/-- The unit `k`. -/
def quatK : ℍ[ℝ] := imQuaternion ![0, 0, 1]

/-- An imaginary quaternion which turns `i * star v` to `-(v * i)`. -/
def turnAxis (v : ℍ[ℝ]) : ℍ[ℝ] := imQuaternion ![-v.imK, v.re, 0]

/-- The first element over `v`. -/
def firstFactor (v : ℍ[ℝ]) : SUTwoGroup := ofQuaternion (v * quatI)

/-- The second element over `v`. -/
def secondFactor (v : ℍ[ℝ]) : SUTwoGroup := ofQuaternion (quatI * turnAxis v)

/-- The unit `i` is not zero. -/
theorem quatI_ne_zero : quatI ≠ 0 := fun h => by
  simpa [quatI] using congrArg QuaternionAlgebra.imI h

/-- The axis is not zero where the real part is positive. -/
theorem turnAxis_ne_zero {v : ℍ[ℝ]} (hv : 0 < v.re) : turnAxis v ≠ 0 := fun h =>
  hv.ne' (by simpa [turnAxis] using congrArg QuaternionAlgebra.imJ h)

/-- The two elements are continuous where the real part is positive. -/
theorem continuous_factors {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]} (hf : Continuous f)
    (h0 : ∀ x, 0 < (f x).re) :
    Continuous (fun x => firstFactor (f x)) ∧ Continuous fun x => secondFactor (f x) := by
  have ht : Continuous turnAxis := by
    refine (LinearMap.continuous_of_finiteDimensional imQuaternion).comp
      (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_imK.neg, continuous_re, continuous_const]
  exact ⟨continuous_ofQuaternion (hf.mul continuous_const) fun x =>
      mul_ne_zero (ne_zero_of_re_pos (h0 x)) quatI_ne_zero,
    continuous_ofQuaternion (continuous_const.mul (ht.comp hf)) fun x =>
      mul_ne_zero quatI_ne_zero (turnAxis_ne_zero (h0 x))⟩

/-- The commutator of the two elements is the direction of `-v²`. -/
theorem toQuaternion_commutator_factors {v : ℍ[ℝ]} (hv : 0 < v.re) :
    toQuaternion ⁅firstFactor v, secondFactor v⁆ = -((normSq v)⁻¹ • (v * v)) := by
  have key : v * quatI * (quatI * turnAxis v) * star (v * quatI) * star (quatI * turnAxis v) =
      -(normSq (turnAxis v) • (v * v)) := by
    ext <;> simp [quatI, turnAxis, normSq_def'] <;> ring
  have ha : v * quatI ≠ 0 := mul_ne_zero (ne_zero_of_re_pos hv) quatI_ne_zero
  have hb : quatI * turnAxis v ≠ 0 := mul_ne_zero quatI_ne_zero (turnAxis_ne_zero hv)
  have hI : normSq quatI = 1 := by simp [quatI, normSq_def']
  have hna : ‖v * quatI‖ * ‖v * quatI‖ = normSq v := by
    rw [← normSq_eq_norm_mul_self, map_mul, hI, mul_one]
  have hnb : ‖quatI * turnAxis v‖ * ‖quatI * turnAxis v‖ = normSq (turnAxis v) := by
    rw [← normSq_eq_norm_mul_self, map_mul, hI, one_mul]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, toQuaternion_inv, toQuaternion_inv,
    firstFactor, secondFactor, toQuaternion_ofQuaternion ha, toQuaternion_ofQuaternion hb,
    unitize, unitize, Quaternion.star_smul, Quaternion.star_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, key, smul_neg, smul_smul]
  congr 2
  have h1 : normSq v ≠ 0 := Quaternion.normSq_ne_zero.2 (ne_zero_of_re_pos hv)
  have h2 : normSq (turnAxis v) ≠ 0 := Quaternion.normSq_ne_zero.2 (turnAxis_ne_zero hv)
  have h3 := norm_ne_zero_iff.2 ha
  have h4 := norm_ne_zero_iff.2 hb
  rw [← hna, ← hnb]
  field_simp

/-- The two elements do not commute. -/
theorem not_commute_factors {v : ℍ[ℝ]} (hv : 0 < v.re) :
    ¬Commute (firstFactor v) (secondFactor v) := fun h => by
  have e := toQuaternion_commutator_factors hv
  rw [commutatorElement_eq_one_iff_commute.2 h, map_one] at e
  have hn : normSq v ≠ 0 := Quaternion.normSq_ne_zero.2 (ne_zero_of_re_pos hv)
  have h' := congrArg QuaternionAlgebra.re e
  simp only [re_one, re_neg, re_smul, re_mul, smul_eq_mul] at h'
  field_simp at h'
  rw [normSq_def'] at h'
  nlinarith

/-- **The section**: over `1 - w` the commutator is `w`. -/
theorem commutator_factors {A : SUTwoGroup} (hA : A ≠ 1) :
    ⁅firstFactor (1 - toQuaternion A), secondFactor (1 - toQuaternion A)⁆ = A := by
  have hlt := re_toQuaternion_lt_one hA
  have hre : 0 < (1 - toQuaternion A).re := by simpa using hlt
  have hns : normSq (1 - toQuaternion A) = 2 * (1 - (toQuaternion A).re) := by
    have hn : normSq (toQuaternion A) = 1 := by rw [normSq_eq_norm_mul_self, norm_toQuaternion,
      one_mul]
    rw [normSq_def'] at hn
    simp [normSq_def']
    nlinarith
  refine toQuaternion_injective ?_
  rw [toQuaternion_commutator_factors hre, one_sub_mul_self (norm_toQuaternion A), hns, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-! ### Values of the two new handles -/

/-- Values of two handles. -/
def quad (A B C D : SUTwoGroup) : SUTwoTuple (Fin 2 × Fin 2) :=
  fun q => ![![A, B], ![C, D]] q.1 q.2

/-- The irreducible values of two handles with product of commutators `1`. -/
def handlePairs : Set (SUTwoTuple (Fin 2 × Fin 2)) :=
  {b | relatorValue b = 1 ∧ IsIrreducibleTuple b}

/-- The product of the commutators of two handles. -/
theorem relatorValue_two (b : SUTwoTuple (Fin 2 × Fin 2)) :
    relatorValue b = ⁅b (0, 0), b (0, 1)⁆ * ⁅b (1, 0), b (1, 1)⁆ := by
  simp [relatorValue, Canon.SurfaceWord.orientableWord, List.ofFn_succ, map_commutatorElement]

/-- A continuous family of values of two handles. -/
theorem continuous_quad {X : Type*} [TopologicalSpace X] {A B C D : X → SUTwoGroup}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous fun x => quad (A x) (B x) (C x) (D x) := by
  refine continuous_pi fun q => ?_
  obtain ⟨i, s⟩ := q
  fin_cases i <;> fin_cases s <;> simpa [quad]

/-- Four values are in `handlePairs` with product `1` and two of them not commuting. -/
theorem quad_mem_handlePairs {A B C D : SUTwoGroup} (hr : ⁅A, B⁆ * ⁅C, D⁆ = 1)
    (hi : ¬Commute A B ∨ ¬Commute A C ∨ ¬Commute A D) : quad A B C D ∈ handlePairs := by
  refine ⟨by rw [relatorValue_two]; simpa [quad] using hr, (isIrreducibleTuple_iff _).2 ?_⟩
  rcases hi with h | h | h
  exacts [⟨(0, 0), (0, 1), by simpa [quad] using h⟩, ⟨(0, 0), (1, 0), by simpa [quad] using h⟩,
    ⟨(0, 0), (1, 1), by simpa [quad] using h⟩]

/-- A continuous family on the unit interval joins its ends. -/
theorem joinedIn_quad {A B C D : ℝ → SUTwoGroup} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, quad (A s) (B s) (C s) (D s) ∈ handlePairs) :
    JoinedIn handlePairs (quad (A 0) (B 0) (C 0) (D 0)) (quad (A 1) (B 1) (C 1) (D 1)) :=
  JoinedIn.ofLine (continuous_quad hA hB hC hD).continuousOn rfl rfl (image_subset_iff.2 h)

/-- The quaternions commuting with one which is not real are the span of it and `1`. -/
theorem commute_iff_mem_span {α₀ α β : ℍ[ℝ]} (h : α₀ * β ≠ β * α₀) :
    α * β = β * α ↔ α ∈ Submodule.span ℝ ({1, β} : Set ℍ[ℝ]) := by
  refine ⟨fun hc => Submodule.mem_span_pair.2 ?_, fun hm => ?_⟩
  · set n := β.imI ^ 2 + β.imJ ^ 2 + β.imK ^ 2 with hn
    have hn0 : n ≠ 0 := fun h0 => h (by
      have h1 : β.imI = 0 := by nlinarith [sq_nonneg β.imI, sq_nonneg β.imJ, sq_nonneg β.imK]
      have h2 : β.imJ = 0 := by nlinarith [sq_nonneg β.imI, sq_nonneg β.imJ, sq_nonneg β.imK]
      have h3 : β.imK = 0 := by nlinarith [sq_nonneg β.imI, sq_nonneg β.imJ, sq_nonneg β.imK]
      ext <;> simp [h1, h2, h3] <;> ring)
    set c := (α.imI * β.imI + α.imJ * β.imJ + α.imK * β.imK) / n with hc'
    have e1 := congrArg QuaternionAlgebra.imI hc
    have e2 := congrArg QuaternionAlgebra.imJ hc
    have e3 := congrArg QuaternionAlgebra.imK hc
    simp only [imI_mul, imJ_mul, imK_mul] at e1 e2 e3
    refine ⟨α.re - c * β.re, c, ?_⟩
    ext <;> simp [hc']
    all_goals field_simp
    all_goals rw [hn]
    · linear_combination (β.imK / 2) * e2 - (β.imJ / 2) * e3
    · linear_combination (β.imI / 2) * e3 - (β.imK / 2) * e1
    · linear_combination (β.imJ / 2) * e1 - (β.imI / 2) * e2
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hm
    simp [add_mul, mul_add]

/-- The span of two quaternions has dimension at most two. -/
theorem finrank_span_pair_le (β : ℍ[ℝ]) :
    finrank ℝ (Submodule.span ℝ ({1, β} : Set ℍ[ℝ])) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({1, β} : Finset ℍ[ℝ])
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  exact h.trans Finset.card_le_two

/-- The quaternions not commuting with one which is not real are connected by paths. -/
theorem isPathConnected_not_commute {α₀ β : ℍ[ℝ]} (h : α₀ * β ≠ β * α₀) :
    IsPathConnected {α : ℍ[ℝ] | α * β ≠ β * α} := by
  set S := Submodule.span ℝ ({1, β} : Set ℍ[ℝ]) with hS
  have he : {α : ℍ[ℝ] | α * β ≠ β * α} = (S : Set ℍ[ℝ])ᶜ := by
    ext α
    exact not_congr (commute_iff_mem_span h)
  rw [he]
  refine isPathConnected_compl_of_one_lt_codim ?_
  rw [← finrank_eq_rank]
  have h1 := S.finrank_quotient_add_finrank
  have h2 : finrank ℝ S ≤ 2 := finrank_span_pair_le β
  have h3 : finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four
  exact_mod_cast (show 1 < finrank ℝ (ℍ[ℝ] ⧸ S) by omega)

/-- Two pairs of directions with one common member are joined. -/
theorem joinedIn_slot {α α' β : ℍ[ℝ]} (h : α * β ≠ β * α) (h' : α' * β ≠ β * α') :
    JoinedIn handlePairs (quad (ofQuaternion α) 1 (ofQuaternion β) 1)
        (quad (ofQuaternion α') 1 (ofQuaternion β) 1) ∧
      JoinedIn handlePairs (quad (ofQuaternion β) 1 (ofQuaternion α) 1)
        (quad (ofQuaternion β) 1 (ofQuaternion α') 1) := by
  have hne : ∀ {a b : ℍ[ℝ]}, a * b ≠ b * a → a ≠ 0 ∧ b ≠ 0 := fun hab =>
    ⟨fun h0 => hab (by simp [h0]), fun h0 => hab (by simp [h0])⟩
  have hnc : ∀ {a b : ℍ[ℝ]}, a * b ≠ b * a → ¬Commute (ofQuaternion a) (ofQuaternion b) :=
    fun hab hc => hab ((commute_ofQuaternion_iff (hne hab).1 (hne hab).2).1 hc)
  have hj := (isPathConnected_not_commute h).joinedIn α h α' h'
  have hco : ContinuousOn ofQuaternion {a : ℍ[ℝ] | a * β ≠ β * a} := fun a ha =>
    (continuousAt_ofQuaternion (hne ha).1).continuousWithinAt
  refine ⟨(hj.map_continuousOn (f := fun a => quad (ofQuaternion a) 1 (ofQuaternion β) 1) ?_).mono
      (image_subset_iff.2 fun a ha =>
        quad_mem_handlePairs (by simp) (Or.inr (Or.inl (hnc ha)))),
    (hj.map_continuousOn (f := fun a => quad (ofQuaternion β) 1 (ofQuaternion a) 1) ?_).mono
      (image_subset_iff.2 fun a ha =>
        quad_mem_handlePairs (by simp) (Or.inr (Or.inl fun hc => hnc ha hc.symm)))⟩
  · exact (continuous_quad (A := id) continuous_id continuous_const continuous_const
      continuous_const).comp_continuousOn hco
  · exact (continuous_quad (C := id) continuous_const continuous_const continuous_id
      continuous_const).comp_continuousOn hco

/-- Any two non-commuting first members with second members `1` lead to `(i, 1, -j, 1)`. -/
theorem joinedIn_standard {α β : ℍ[ℝ]} (h : α * β ≠ β * α) :
    JoinedIn handlePairs (quad (ofQuaternion α) 1 (ofQuaternion β) 1)
      (quad (ofQuaternion quatI) 1 (ofQuaternion quatNegJ) 1) := by
  have hIJ : quatI * quatNegJ ≠ quatNegJ * quatI := fun e => by
    have := congrArg QuaternionAlgebra.imK e
    norm_num [quatI, quatNegJ] at this
  obtain ⟨α', h1, h2⟩ : ∃ α', α' * β ≠ β * α' ∧ α' * quatNegJ ≠ quatNegJ * α' := by
    by_cases ha : α * quatNegJ = quatNegJ * α
    · by_cases hb : quatI * β = β * quatI
      · refine ⟨α + quatI, fun e => h ?_, fun e => hIJ ?_⟩
        · simpa [add_mul, mul_add, hb] using e
        · simpa [add_mul, mul_add, ha] using e
      · exact ⟨quatI, hb, hIJ⟩
    · exact ⟨α, h, ha⟩
  exact ((joinedIn_slot h h1).1.trans (joinedIn_slot h1.symm h2.symm).2).trans
    (joinedIn_slot h2 hIJ).1

/-- The values `(i, 1, -j, 1)` lead to the values of the section over `1`. -/
theorem joinedIn_standard_factors :
    JoinedIn handlePairs (quad (ofQuaternion quatI) 1 (ofQuaternion quatNegJ) 1)
      (quad (firstFactor 1) (secondFactor 1) (secondFactor 1) (firstFactor 1)) := by
  set u : ℍ[ℝ] → ℝ → ℍ[ℝ] := fun q s => (1 - s) • 1 + s • q with hu
  have hK : ∀ s, u quatK s ≠ 0 := fun s e => by
    have e1 := congrArg QuaternionAlgebra.re e
    have e2 := congrArg QuaternionAlgebra.imK e
    simp [hu, quatK] at e1 e2
    linarith
  have hJ : ∀ s, u quatNegJ s ≠ 0 := fun s e => by
    have e1 := congrArg QuaternionAlgebra.re e
    have e2 := congrArg QuaternionAlgebra.imJ e
    simp [hu, quatNegJ] at e1 e2
    linarith
  have hcK : Continuous fun s => ofQuaternion (u quatK s) :=
    continuous_ofQuaternion (by fun_prop) hK
  have hcJ : Continuous fun s => ofQuaternion (u quatNegJ s) :=
    continuous_ofQuaternion (by fun_prop) hJ
  have hJne : quatNegJ ≠ 0 := by simpa [hu] using hJ 1
  have hKne : quatK ≠ 0 := by simpa [hu] using hK 1
  set i := ofQuaternion quatI
  set j := ofQuaternion quatNegJ
  set k := ofQuaternion quatK
  have hjc : ∀ s, Commute j (ofQuaternion (u quatNegJ s)) := fun s =>
    (commute_ofQuaternion_iff hJne (hJ s)).2 (by simp [hu, add_mul, mul_add])
  have hkc : ∀ s t, Commute (ofQuaternion (u quatK s)) (ofQuaternion (u quatK t)) := fun s t =>
    (commute_ofQuaternion_iff (hK s) (hK t)).2 (by simp [hu, add_mul, mul_add]; module)
  have hij : ¬Commute i j := fun hc => by
    have := congrArg QuaternionAlgebra.imK ((commute_ofQuaternion_iff quatI_ne_zero hJne).1 hc)
    norm_num [quatI, quatNegJ] at this
  have hik : ¬Commute i k := fun hc => by
    have := congrArg QuaternionAlgebra.imJ ((commute_ofQuaternion_iff quatI_ne_zero hKne).1 hc)
    simp [quatI, quatK] at this
    norm_num at this
  have hu0 : ∀ q, u q 0 = 1 := fun q => by simp [hu]
  have hu1 : ∀ q, u q 1 = q := fun q => by simp [hu]
  have hprod : i * k = j := by
    refine toQuaternion_injective ?_
    rw [map_mul, toQuaternion_ofQuaternion quatI_ne_zero, toQuaternion_ofQuaternion hKne,
      toQuaternion_ofQuaternion hJne]
    have hn : ∀ q : ℍ[ℝ], normSq q = 1 → unitize q = q := fun q hq => unitize_of_norm_eq_one
      (by rw [normSq_eq_norm_mul_self] at hq; nlinarith [norm_nonneg q])
    rw [hn _ (by simp [quatI, normSq_def']), hn _ (by simp [quatK, normSq_def']),
      hn _ (by simp [quatNegJ, normSq_def'])]
    ext <;> simp [quatI, quatK, quatNegJ]
  have hcomm : ∀ {a b c : SUTwoGroup}, Commute b c → ⁅a, b⁆ * ⁅b, a * c⁆ = 1 := fun {a b c} hc => by
    have e : ⁅b, a * c⁆ = ⁅b, a⁆ := by
      rw [commutatorElement_def, commutatorElement_def,
        show b * (a * c) * b⁻¹ * (a * c)⁻¹ = b * a * (c * b⁻¹ * c⁻¹) * a⁻¹ from by group,
        show c * b⁻¹ * c⁻¹ = b⁻¹ from by rw [hc.symm.inv_right.eq, mul_inv_cancel_right]]
    rw [e, ← commutatorElement_inv b a, inv_mul_cancel]
  have s1 : JoinedIn handlePairs (quad i 1 j 1) (quad i 1 j j) := by
    simpa [hu0, hu1, ofQuaternion_one] using joinedIn_quad (A := fun _ => i) (B := fun _ => 1)
      (C := fun _ => j) (D := fun s => ofQuaternion (u quatNegJ s)) continuous_const
      continuous_const continuous_const hcJ fun s _ => quad_mem_handlePairs
        (by simp [commutatorElement_eq_one_iff_commute.2 (hjc s)]) (Or.inr (Or.inl hij))
  have s2 : JoinedIn handlePairs (quad i 1 1 j) (quad i 1 j j) := by
    simpa [hu0, hu1, ofQuaternion_one] using joinedIn_quad (A := fun _ => i) (B := fun _ => 1)
      (C := fun s => ofQuaternion (u quatNegJ s)) (D := fun _ => j) continuous_const
      continuous_const hcJ continuous_const fun s _ => quad_mem_handlePairs
        (by simp [commutatorElement_eq_one_iff_commute.2 (hjc s).symm]) (Or.inr (Or.inr hij))
  have s3 : JoinedIn handlePairs (quad i 1 1 j) (quad i k k j) := by
    simpa [hu0, hu1, ofQuaternion_one] using joinedIn_quad (A := fun _ => i)
      (B := fun s => ofQuaternion (u quatK s)) (C := fun s => ofQuaternion (u quatK s))
      (D := fun _ => j) continuous_const hcK hcK continuous_const fun s _ => quad_mem_handlePairs
        (by rw [← hprod]; exact hcomm (by simpa [hu1] using hkc s 1)) (Or.inr (Or.inr hij))
  have s4 : JoinedIn handlePairs (quad i k k i) (quad i k k j) := by
    simpa [hu0, hu1, ofQuaternion_one, show i * ofQuaternion quatK = j from hprod] using
      joinedIn_quad (A := fun _ => i)
      (B := fun _ => k) (C := fun _ => k) (D := fun s => i * ofQuaternion (u quatK s))
      continuous_const continuous_const continuous_const (continuous_const.mul hcK)
      fun s _ => quad_mem_handlePairs (hcomm (by simpa [hu1] using hkc 1 s)) (Or.inl hik)
  have e1 : firstFactor 1 = i := by rw [firstFactor, one_mul]
  have e2 : secondFactor 1 = k := by
    show ofQuaternion _ = ofQuaternion _
    congr 1
    ext <;> simp [quatI, turnAxis, quatK]
  rw [e1, e2]
  exact ((s1.trans s2.symm).trans s3).trans s4.symm

/-- The values of the two handles over two quaternions. -/
def sectionPairs (v w : ℍ[ℝ]) : SUTwoTuple (Fin 2 × Fin 2) :=
  quad (firstFactor v) (secondFactor v) (secondFactor w) (firstFactor w)

/-- Every start leads to the values of the section over one quaternion with positive real
part. -/
theorem joinedIn_sectionPairs {b : SUTwoTuple (Fin 2 × Fin 2)} (hb : IsIrreducibleTuple b)
    (h0 : b (0, 1) = 1) (h1 : b (1, 1) = 1) {v : ℍ[ℝ]} (hv : 0 < v.re) :
    JoinedIn handlePairs (sectionPairs v v) b := by
  have hab : ¬Commute (b (0, 0)) (b (1, 0)) := fun hc => by
    obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff _).1 hb
    apply hij
    obtain ⟨a, s⟩ := i
    obtain ⟨c, r⟩ := j
    fin_cases a <;> fin_cases s <;> fin_cases c <;> fin_cases r <;>
      simp [h0, h1, hc, hc.symm]
  have eb : b = quad (b (0, 0)) 1 (b (1, 0)) 1 := by
    funext ⟨a, s⟩
    fin_cases a <;> fin_cases s <;> simp [quad, h0, h1]
  have hq : toQuaternion (b (0, 0)) * toQuaternion (b (1, 0)) ≠
      toQuaternion (b (1, 0)) * toQuaternion (b (0, 0)) := fun e =>
    hab (toQuaternion_injective (by rwa [map_mul, map_mul]))
  have j1 := (joinedIn_standard hq).trans joinedIn_standard_factors
  rw [ofQuaternion_toQuaternion, ofQuaternion_toQuaternion, ← eb] at j1
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((1 - s) • v + s • (1 : ℍ[ℝ])).re := fun s hs => by
    simp only [re_add, re_smul, re_one, smul_eq_mul, mul_one]
    nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) hv.le]
  have hline : ContinuousOn (fun s : ℝ => sectionPairs ((1 - s) • v + s • 1)
      ((1 - s) • v + s • 1)) (Icc 0 1) := by
    obtain ⟨hf, hs⟩ := continuous_factors (X := Icc (0 : ℝ) 1)
      (f := fun s => (1 - (s : ℝ)) • v + (s : ℝ) • (1 : ℍ[ℝ])) (by fun_prop)
      fun s => hre s s.2
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_quad hf hs hs hf)
  refine (JoinedIn.ofLine hline (by simp) (by simp; rfl) (image_subset_iff.2 fun s hs => ?_)).trans
    j1.symm
  refine quad_mem_handlePairs ?_ (Or.inl (not_commute_factors (hre s hs)))
  rw [← commutatorElement_inv (firstFactor _) (secondFactor _), mul_inv_cancel]

/-! ### Filling the old members -/

/-- A member of a path of tuples with continuously differentiable entries, as a quaternion. -/
theorem contDiff_toQuaternion_member {ι : Type*} [Fintype ι] {x : ℝ → SUTwoTuple ι}
    (hx : ContDiff ℝ 1 fun t => entries (x t)) (j : ι) :
    ContDiff ℝ 1 fun t => toQuaternion (x t j) := by
  have h : ∀ c, ContDiff ℝ 1 fun t => entries (x t) j 0 c := fun c =>
    contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 hx j) 0) c
  exact rowQuaternion.toContinuousLinearMap.contDiff.comp ((h 0).prodMk (h 1))

/-- A set of dimension less than four misses a ray. -/
theorem exists_forall_smul_notMem {s : Set ℍ[ℝ]} (hs : dimH s < 4) :
    ∃ A : SUTwoGroup, ∃ r : ℝ, r • toQuaternion A ∉ s := by
  have h4 : finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four
  obtain ⟨q, hq0, hq⟩ := (dense_compl_of_dimH_lt_finrank (s := s) (by rw [h4]; exact_mod_cast hs))
    |>.inter_open_nonempty {z : ℍ[ℝ] | z ≠ 0} isOpen_ne ⟨1, one_ne_zero⟩
  refine ⟨ofQuaternion q, ‖q‖, ?_⟩
  rwa [toQuaternion_ofQuaternion hq0, unitize, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]

/-- The dimension of a range is at most that of the source. -/
theorem dimH_range_lt_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E < 4) {f : E → ℍ[ℝ]} (hf : ContDiff ℝ 1 f) :
    dimH (range f) < 4 :=
  hf.dimH_range_le.trans_lt (by exact_mod_cast hE)

/-- The interpolation of four edges, the right one constant. -/
def edgePatch (a b c : ℝ → ℍ[ℝ]) (z : ℝ × ℝ) : ℍ[ℝ] :=
  (1 - z.2) • a z.1 + z.2 • b z.1 + (1 - z.1) • c z.2 - ((1 - z.1) * (1 - z.2)) • a 0 -
    ((1 - z.1) * z.2) • b 0

/-- A continuously differentiable extension of four edges in `SU(2)`. -/
theorem exists_fillMember {x y γ : ℝ → SUTwoGroup}
    (hx : ContDiff ℝ 1 fun t => toQuaternion (x t)) (hy : ContDiff ℝ 1 fun t => toQuaternion (y t))
    (hγ : ContDiff ℝ 1 fun t => toQuaternion (γ t))
    (h0 : γ 0 = x 0) (h1 : γ 1 = y 0) (hx1 : x 1 = 1) (hy1 : y 1 = 1) :
    ∃ X : ℝ × ℝ → SUTwoGroup, ContDiff ℝ 1 (fun z => toQuaternion (X z)) ∧
      (∀ t, X (t, 0) = x t) ∧ (∀ t, X (t, 1) = y t) ∧ (∀ t, X (0, t) = γ t) ∧
      ∀ t, X (1, t) = 1 := by
  have h2 : finrank ℝ (ℝ × ℝ) < 4 := by simp
  have hcone : ∀ {f : ℝ → SUTwoGroup}, ContDiff ℝ 1 (fun t => toQuaternion (f t)) →
      ContDiff ℝ 1 fun z : ℝ × ℝ => z.1 • toQuaternion (f z.2) := fun hf =>
    contDiff_fst.smul (hf.comp contDiff_snd)
  obtain ⟨m, r, hm⟩ := exists_forall_smul_notMem
    (s := range (fun z : ℝ × ℝ => z.1 • toQuaternion (x z.2)) ∪
      range (fun z : ℝ × ℝ => z.1 • toQuaternion (y z.2)) ∪
      range (fun z : ℝ × ℝ => z.1 • toQuaternion (γ z.2)))
    (by rw [dimH_union, dimH_union]
        exact max_lt (max_lt (dimH_range_lt_four h2 (hcone hx)) (dimH_range_lt_four h2 (hcone hy)))
          (dimH_range_lt_four h2 (hcone hγ)))
  simp only [mem_union, mem_range, not_or, not_exists, Prod.forall] at hm
  have hmiss : ∀ {f : ℝ → SUTwoGroup}, (∀ a t, a • toQuaternion (f t) ≠ r • toQuaternion m) →
      ∀ t, m⁻¹ * f t ≠ 1 := fun hf t e => hf r t (by rw [← inv_mul_eq_one.1 e])
  have hmx := hmiss fun a t => hm.1.1 a t
  have hmy := hmiss fun a t => hm.1.2 a t
  have hmγ := hmiss fun a t => hm.2 a t
  set co : SUTwoGroup → ℍ[ℝ] := fun A =>
    (1 - (toQuaternion (m⁻¹ * A)).re)⁻¹ • (1 - toQuaternion (m⁻¹ * A)) with hco
  have hco1 : ∀ {A}, m⁻¹ * A ≠ 1 → (co A).re = 1 := fun {A} hA => by
    simp only [hco, re_smul, re_sub, re_one, smul_eq_mul]
    exact inv_mul_cancel₀ (by linarith [re_toQuaternion_lt_one hA])
  have hcd : ∀ {f : ℝ → SUTwoGroup}, ContDiff ℝ 1 (fun t => toQuaternion (f t)) →
      (∀ t, m⁻¹ * f t ≠ 1) → ContDiff ℝ 1 fun t => co (f t) := fun {f} hf hne => by
    have hmf : ContDiff ℝ 1 fun t => toQuaternion (m⁻¹ * f t) := by
      simpa only [map_mul] using contDiff_const.mul hf
    let reL : ℍ[ℝ] →ₗ[ℝ] ℝ :=
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ((contDiff_const.sub (reL.toContinuousLinearMap.contDiff.comp hmf)).inv fun t =>
      (sub_pos.2 (re_toQuaternion_lt_one (hne t))).ne').smul (contDiff_const.sub hmf)
  have hback : ∀ {A}, m⁻¹ * A ≠ 1 → m * ofQuaternion (-(co A * co A)) = A := fun {A} hA => by
    rw [hco, ofQuaternion_neg_sq hA (inv_ne_zero (sub_pos.2 (re_toQuaternion_lt_one hA)).ne'),
      mul_inv_cancel_left]
  set C := edgePatch (fun t => co (x t)) (fun t => co (y t)) (fun t => co (γ t)) with hC
  have hCre : ∀ z, (C z).re = 1 := fun z => by
    simp only [hC, edgePatch, re_sub, re_add, re_smul, smul_eq_mul, hco1 (hmx _), hco1 (hmy _),
      hco1 (hmγ _)]
    ring
  have hCne : ∀ z, C z ≠ 0 := fun z => ne_zero_of_re_pos (by rw [hCre z]; exact one_pos)
  have hsq : ∀ z, -(C z * C z) ≠ 0 := fun z => neg_ne_zero.2 (mul_ne_zero (hCne z) (hCne z))
  have hCd : ContDiff ℝ 1 C := by
    have ha := hcd hx hmx
    have hb := hcd hy hmy
    have hc := hcd hγ hmγ
    have hz : ∀ {f : ℝ × ℝ → ℝ} {q : ℍ[ℝ]}, ContDiff ℝ 1 f → ContDiff ℝ 1 fun z => f z • q :=
      fun hf => hf.smul contDiff_const
    have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
    have h2 : ContDiff ℝ 1 fun z : ℝ × ℝ => 1 - z.2 := contDiff_const.sub contDiff_snd
    exact ((((h2.smul (ha.comp contDiff_fst)).add (contDiff_snd.smul (hb.comp contDiff_fst))).add
      (h1.smul (hc.comp contDiff_snd))).sub (hz (h1.mul h2))).sub (hz (h1.mul contDiff_snd))
  refine ⟨fun z => m * ofQuaternion (-(C z * C z)), ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun z => toQuaternion (m * ofQuaternion (-(C z * C z)))) =
        fun z => toQuaternion m * (‖-(C z * C z)‖⁻¹ • -(C z * C z)) := by
      funext z
      rw [map_mul, toQuaternion_ofQuaternion (hsq z), unitize]
    rw [e]
    exact contDiff_const.mul (((hCd.mul hCd).neg.norm ℝ hsq).inv
      (fun z => norm_ne_zero_iff.2 (hsq z)) |>.smul (hCd.mul hCd).neg)
  all_goals intro t; dsimp only
  · rw [show C (t, 0) = co (x t) by simp [hC, edgePatch, h0], hback (hmx t)]
  · rw [show C (t, 1) = co (y t) by simp [hC, edgePatch, h1], hback (hmy t)]
  · rw [show C (0, t) = co (γ t) by simp [hC, edgePatch]; module, hback (hmγ t)]
  · rw [show C (1, t) = co (x 1) by
      simp [hC, edgePatch, hx1, hy1]; rw [← add_smul, sub_add_cancel, one_smul], hback (hmx 1),
      hx1]

/-- Values of words on a differentiable family are differentiable. -/
theorem contDiff_toQuaternion_lift {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → SUTwoTuple ι} (hX : ∀ j, ContDiff ℝ 1 fun z => toQuaternion (X z j))
    (w : FreeGroup ι) : ContDiff ℝ 1 fun z => toQuaternion (FreeGroup.lift (X z) w) := by
  have hs : ContDiff ℝ 1 (star : ℍ[ℝ] → ℍ[ℝ]) :=
    ({ toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul } :
      ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]).toContinuousLinearMap.contDiff
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contDiff_const
  | of i => simpa using hX i
  | inv_of i _ => simpa [toQuaternion_inv, Function.comp_def] using hs.comp (hX i)
  | mul v w hv hw => simpa [map_mul] using hv.mul hw

/-! ### The fill -/

/-- Two irreducible handles make the tuple irreducible. -/
theorem isIrreducibleTuple_padTwo (x : SUTwoTuple (Fin g × Fin 2))
    {b : SUTwoTuple (Fin 2 × Fin 2)} (hb : IsIrreducibleTuple b) :
    IsIrreducibleTuple (padTwo x b) := by
  obtain ⟨i, j, h⟩ := (isIrreducibleTuple_iff _).1 hb
  refine (isIrreducibleTuple_iff _).2 ⟨(![(Fin.last g).castSucc, Fin.last (g + 1)] i.1, i.2),
    (![(Fin.last g).castSucc, Fin.last (g + 1)] j.1, j.2), ?_⟩
  obtain ⟨a, s⟩ := i
  obtain ⟨c, r⟩ := j
  fin_cases a <;> fin_cases c <;> simpa using h

/-- **Filling after two stabilisations**: a rectangle of tuples with relation and trivial right
edge, its two new handles given along the edges, is filled by irreducible tuples with relation. -/
theorem exists_irreducibleFill (x y γ : ℝ → SUTwoTuple (Fin g × Fin 2))
    (p : ℝ → SUTwoTuple (Fin 2 × Fin 2))
    (hx : ContDiff ℝ 1 fun t => entries (x t)) (hy : ContDiff ℝ 1 fun t => entries (y t))
    (hγ : ContDiff ℝ 1 fun t => entries (γ t))
    (hxr : ∀ t, relatorValue (x t) = 1) (hyr : ∀ t, relatorValue (y t) = 1)
    (hγr : ∀ t, relatorValue (γ t) = 1)
    (h0 : γ 0 = x 0) (h1 : γ 1 = y 0) (hx1 : x 1 = 1) (hy1 : y 1 = 1)
    (hp : Continuous p) (hpr : ∀ τ, relatorValue (p τ) = 1)
    (hpi : ∀ τ, IsIrreducibleTuple (p τ)) (hp0 : p 0 (0, 1) = 1 ∧ p 0 (1, 1) = 1) :
    ∃ Γ : ℝ × ℝ → SUTwoTuple (Fin (g + 1 + 1) × Fin 2), ContinuousOn Γ (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        relatorValue (Γ z) = 1 ∧ IsIrreducibleTuple (Γ z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Γ (t, 0) = padTwo (x t) (p 0) ∧ Γ (t, 1) = padTwo (y t) (p 1)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, Γ (0, τ) = padTwo (γ τ) (p τ) ∧ Γ (1, τ) = padTwo 1 (p τ) := by
  -- the fill of the old members and its product of commutators
  choose X hXd hXb hXt hXl hXr using fun j => exists_fillMember
    (contDiff_toQuaternion_member hx j) (contDiff_toQuaternion_member hy j)
    (contDiff_toQuaternion_member hγ j) (congrFun h0 j) (congrFun h1 j) (congrFun hx1 j)
    (congrFun hy1 j)
  set Y : ℝ × ℝ → SUTwoTuple (Fin g × Fin 2) := fun z j => X j z with hY
  have hYc : Continuous Y := continuous_pi fun j =>
    (continuous_ofQuaternion (hXd j).continuous fun z => toQuaternion_ne_zero _).congr fun z =>
      ofQuaternion_toQuaternion (X j z)
  set h : ℝ × ℝ → SUTwoGroup := fun z => relatorValue (Y z) with hh
  have hhd : ContDiff ℝ 1 fun z => toQuaternion (h z) := contDiff_toQuaternion_lift hXd _
  have hedge : ∀ z : ℝ × ℝ, z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 → h z = 1 := by
    rintro ⟨t, τ⟩ (rfl | rfl | rfl | rfl) <;> simp only [hh, hY, hXl, hXr, hXb, hXt]
    exacts [hγr τ, (congrArg relatorValue hx1.symm).trans (hxr 1), hxr t, hyr t]
  -- a value missed by the product
  obtain ⟨k', r, hk⟩ := exists_forall_smul_notMem
    (s := range fun z : ℝ × (ℝ × ℝ) => z.1 • toQuaternion (h z.2))
    (dimH_range_lt_four (by simp) (contDiff_fst.smul (hhd.comp contDiff_snd)))
  have hk' : ∀ z, h z ≠ k' := fun z e => hk ⟨(r, z), by simp [e]⟩
  set k := k'⁻¹ with hkdef
  have hk1 : k ≠ 1 := fun e => hk' (0, 0) (by
    rw [hedge _ (Or.inl rfl), ← inv_inv k', ← hkdef, e, inv_one])
  have hhk : ∀ z, h z * k ≠ 1 := fun z e => hk' z (mul_inv_eq_one.1 e)
  -- the values of the section
  have hre : ∀ {A : SUTwoGroup}, A ≠ 1 → 0 < (1 - toQuaternion A).re := fun hA => by
    simpa using re_toQuaternion_lt_one hA
  set S : ℝ × ℝ → SUTwoTuple (Fin 2 × Fin 2) := fun z =>
    sectionPairs (1 - toQuaternion k) (1 - toQuaternion (h z * k)) with hS
  have hhc : Continuous fun z => 1 - toQuaternion (h z * k) := by
    simp only [map_mul]
    exact continuous_const.sub (hhd.continuous.mul continuous_const)
  have hSc : Continuous S := by
    obtain ⟨hf, hs⟩ := continuous_factors hhc fun z => hre (hhk z)
    exact continuous_quad continuous_const continuous_const hs hf
  have hSr : ∀ z, relatorValue (S z) = (h z)⁻¹ ∧ IsIrreducibleTuple (S z) := fun z => by
    refine ⟨?_, (isIrreducibleTuple_iff _).2
      ⟨(0, 0), (0, 1), by simpa [hS, sectionPairs, quad] using not_commute_factors (hre hk1)⟩⟩
    rw [relatorValue_two]
    simp only [hS, sectionPairs, quad, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [commutator_factors hk1, ← commutatorElement_inv (firstFactor _) (secondFactor _),
      commutator_factors (hhk z), _root_.mul_inv_rev, mul_inv_cancel_left]
  have hj := joinedIn_sectionPairs (hpi 0) hp0.1 hp0.2 (hre hk1)
  set π := hj.somePath.extend with hπ
  have hπm : ∀ s, π s ∈ handlePairs := fun s => hj.somePath_mem _
  -- the retraction of the collar onto the edges
  set d : ℝ × ℝ → ℝ := fun z => 2 * ‖z - (1 / 2, 1 / 2)‖ with hd
  set ret : ℝ × ℝ → ℝ × ℝ := fun z =>
    (1 / 2, 1 / 2) + (max (d z) (1 / 2))⁻¹ • (z - (1 / 2, 1 / 2)) with hret
  have hdc : Continuous d := by fun_prop
  have hretc : Continuous ret := continuous_const.add
    (((hdc.max continuous_const).inv₀ fun z => (lt_max_of_lt_right one_half_pos).ne').smul
      (by fun_prop))
  have hretedge : ∀ z, 1 / 2 ≤ d z → h (ret z) = 1 := fun z hz => hedge _ <| by
    have hn : ‖ret z - (1 / 2, 1 / 2)‖ = 1 / 2 := by
      rw [hret, add_sub_cancel_left, norm_smul, norm_inv, max_eq_left hz, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < d z), hd]
      simp only [hd] at hz
      have : ‖z - (1 / 2, 1 / 2)‖ ≠ 0 := fun h0 => by rw [h0] at hz; linarith
      field_simp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at hn
    rcases max_choice |(ret z).1 - 1 / 2| |(ret z).2 - 1 / 2| with e | e <;> rw [e] at hn <;>
      rcases (abs_eq (by norm_num)).1 hn with e' | e'
    exacts [Or.inr (Or.inl (by linarith)), Or.inl (by linarith),
      Or.inr (Or.inr (Or.inr (by linarith))), Or.inr (Or.inr (Or.inl (by linarith)))]
  set b : ℝ × ℝ → SUTwoTuple (Fin 2 × Fin 2) := fun z =>
    if d z ≤ 1 / 2 then S (ret z) else
      if d z ≤ 3 / 4 then π (4 * d z - 2) else p ((4 * d z - 3) * (ret z).2) with hb
  have hbc : Continuous b := by
    refine Continuous.if_le (hSc.comp hretc) (Continuous.if_le ?_ ?_ hdc continuous_const
      fun z hz => ?_) hdc continuous_const fun z hz => ?_
    · exact hj.somePath.continuous_extend.comp (by fun_prop)
    · exact hp.comp ((by fun_prop : Continuous fun z => 4 * d z - 3).mul
        (continuous_snd.comp hretc))
    · rw [show 4 * d z - 2 = 1 by linarith, show 4 * d z - 3 = 0 by linarith, zero_mul, hπ,
        Path.extend_one]
    · rw [if_pos (by linarith), show 4 * d z - 2 = 0 by linarith, hπ, Path.extend_zero]
      show sectionPairs _ (1 - toQuaternion (h (ret z) * k)) = _
      rw [hretedge z hz.ge, one_mul]
  refine ⟨fun z => padTwo (Y (ret z)) (b z),
    Continuous.continuousOn ?_, fun z _ => ?_, ?_⟩
  · refine continuous_pi fun ⟨i, s⟩ => ?_
    induction i using Fin.lastCases with
    | last => simpa [Function.comp_def] using (continuous_apply _).comp hbc
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa [Function.comp_def] using (continuous_apply _).comp hbc
      | cast i => simpa [Function.comp_def] using (continuous_apply (i, s)).comp (hYc.comp hretc)
  · rw [relatorValue_padTwo]
    rcases le_or_gt (d z) (1 / 2) with hz | hz
    · refine ⟨?_, isIrreducibleTuple_padTwo _ ?_⟩ <;> simp only [hb, if_pos hz]
      · rw [(hSr _).1]; exact mul_inv_cancel _
      · exact (hSr _).2
    · have hbm : b z ∈ handlePairs := by
        simp only [hb, if_neg hz.not_ge]
        split_ifs
        exacts [hπm _, ⟨hpr _, hpi _⟩]
      exact ⟨by rw [show relatorValue (Y (ret z)) = 1 from hretedge z hz.le, one_mul, hbm.1],
        isIrreducibleTuple_padTwo _ hbm.2⟩
  -- the edges
  have hfix : ∀ {z : ℝ × ℝ}, d z = 1 → ret z = z ∧ b z = p z.2 := fun {z} hz => by
    have hr : ret z = z := by
      simp only [hret, hz, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), inv_one, one_smul,
        add_sub_cancel]
    exact ⟨hr, by simp only [hb, hz, hr]; norm_num⟩
  have hd1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      d (t, 0) = 1 ∧ d (t, 1) = 1 ∧ d (0, t) = 1 ∧ d (1, t) = 1 := fun {t} ht => by
    have : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [hd, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num,
      max_eq_right this, max_eq_left this]
    norm_num
  refine ⟨fun t ht => ?_, fun τ hτ => ?_⟩
  · obtain ⟨e0, e1, -, -⟩ := hd1 ht
    obtain ⟨a0, c0⟩ := hfix e0
    obtain ⟨a1, c1⟩ := hfix e1
    simp only [a0, c0, a1, c1, hY, hXb, hXt]
    exact ⟨trivial, trivial⟩
  · obtain ⟨-, -, e0, e1⟩ := hd1 hτ
    obtain ⟨a0, c0⟩ := hfix e0
    obtain ⟨a1, c1⟩ := hfix e1
    simp only [a0, c0, a1, c1, hY, hXl, hXr]
    exact ⟨trivial, rfl⟩

end FarTopology.InstantonClosed.Casson

end
