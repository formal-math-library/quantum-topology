/-
Orthonormal frames of ordered bases of the Lorentzian space of Hermitian triples.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.OrderedTetrahedra
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Clifford

/-!
# Frames of ordered bases

An ordered basis whose first vector lies in the future cone has exactly one orthonormal frame
adapted to its flag. Exchanging two neighbours in the order changes the frame by the reflection in
the normalised difference of the two frames at the first exchanged place.

## Main results

* `FiniteTypeFoundations.SpinLift.isAdapted_frame`, `IsAdapted.unique`
* `FiniteTypeFoundations.SpinLift.frame_comp_adjacentSwap`
-/

noncomputable section

open Hyperbolic.SiteCells

namespace FiniteTypeFoundations.SpinLift

/-- The polar form separates vectors. -/
theorem eq_zero_of_forall_polar_eq_zero {x : Space} (h : ∀ y, polar x y = 0) : x = 0 := by
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  have h3 := h (0, 0, 1)
  have h4 := h (0, 0, Complex.I)
  simp [polar_apply] at h1 h2 h3 h4
  exact Prod.ext h2 (Prod.ext h1 (Complex.ext h3 h4))

/-- A nonzero vector orthogonal to a vector of the open cone is spacelike. -/
theorem quad_neg_of_polar_eq_zero {P x : Space} (hP : P ∈ future) (h : polar P x = 0)
    (hx : x ≠ 0) : quad x < 0 := by
  by_contra hq
  rw [not_lt, quad, sub_nonneg] at hq
  have hn := Complex.normSq_nonneg x.2.2
  rcases le_or_gt 0 x.1 with h1 | h1
  · rcases le_or_gt 0 x.2.1 with h2 | h2
    · exact (polar_pos hP ⟨h1, h2, by rw [quad]; linarith⟩ hx).ne' h
    · rcases h1.lt_or_eq with h1' | h1'
      · nlinarith
      · exact (polar_pos hP (y := -x) ⟨by simp [← h1'], by simp; linarith,
          by simp [quad]; linarith⟩ (neg_ne_zero.2 hx)).ne' (by rw [map_neg, h, neg_zero])
  · rcases le_or_gt x.2.1 0 with h2 | h2
    · exact (polar_pos hP (y := -x) ⟨by simp; linarith, by simp; linarith,
        by simp [quad]; linarith⟩ (neg_ne_zero.2 hx)).ne' (by rw [map_neg, h, neg_zero])
    · nlinarith

/-- Two different unit vectors of the open cone have a spacelike difference. -/
theorem quad_sub_neg {u w : Space} (hu : u ∈ future) (hu1 : quad u = 1) (hw : w ∈ future)
    (hw1 : quad w = 1) (hne : w ≠ u) : quad (u - w) < 0 := by
  set c := polar u w / 2
  have hc : 0 < c := by
    have := polar_pos hu (future_subset_causal hw) (fun e => zero_notMem_future (e ▸ hw))
    positivity
  have hperp : polar u (w - c • u) = 0 := by
    rw [map_sub, map_smul, polar_self, hu1, smul_eq_mul]
    ring
  have hx : quad (w - c • u) = 1 - c ^ 2 := by
    rw [sub_eq_add_neg, quad_add, ← neg_smul, quad_smul, hu1, hw1, map_smul, smul_eq_mul,
      polar_comm w u]
    ring
  have hq : quad (u - w) = 2 - 2 * c := by
    rw [sub_eq_add_neg, quad_add, map_neg, ← neg_one_smul ℝ w, quad_smul, hu1, hw1]
    ring
  rcases eq_or_ne (w - c • u) 0 with h0 | h0
  · refine absurd ?_ hne
    rw [sub_eq_zero] at h0
    have : c ^ 2 = 1 := by rw [h0, quad_smul, hu1] at hw1; linarith
    rw [h0, show c = 1 by nlinarith, one_smul]
  · have := quad_neg_of_polar_eq_zero hu hperp h0
    nlinarith

/-- The signature. -/
def eta (i : Fin 4) : ℝ := if i = 0 then 1 else -1

/-- An orthonormal frame with first vector in the future. -/
structure IsFrame (f : Fin 4 → Space) : Prop where
  future : f 0 ∈ future
  quad_eq : ∀ i, quad (f i) = eta i
  polar_eq_zero : ∀ i j, i ≠ j → polar (f i) (f j) = 0

namespace IsFrame

variable {f : Fin 4 → Space} (hf : IsFrame f)
include hf

/-- The pairing of a combination with a member of a frame. -/
theorem polar_sum (c : Fin 4 → ℝ) (j : Fin 4) :
    polar (∑ i, c i • f i) (f j) = c j * (2 * eta j) := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hi => by
    rw [map_smul, LinearMap.smul_apply, hf.polar_eq_zero i j hi, smul_zero]) (by simp),
    map_smul, LinearMap.smul_apply, polar_self, hf.quad_eq, smul_eq_mul]

/-- A frame spans. -/
theorem span_eq_top : Submodule.span ℝ (Set.range f) = ⊤ := by
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := hf.polar_sum c j
    rw [hc, map_zero, LinearMap.zero_apply] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact h
    · simp [eta] at h
      split at h <;> norm_num at h
  exact hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_space])

/-- A vector orthogonal to a frame is zero. -/
theorem eq_zero {x : Space} (h : ∀ i, polar x (f i) = 0) : x = 0 :=
  eq_zero_of_forall_polar_eq_zero fun y => by
    have : y ∈ Submodule.span ℝ (Set.range f) := hf.span_eq_top ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The expansion in a frame. -/
theorem eq_sum (x : Space) : x = ∑ i, (eta i * polar x (f i) / 2) • f i := by
  rw [← sub_eq_zero]
  refine hf.eq_zero fun j => ?_
  rw [map_sub, LinearMap.sub_apply, hf.polar_sum]
  unfold eta
  split <;> ring

end IsFrame

/-- A frame adapted to the flag of an ordered basis. -/
structure IsAdapted (v f : Fin 4 → Space) : Prop where
  isFrame : IsFrame f
  perp : ∀ r q, r < q → polar (f q) (v r) = 0
  pos : ∀ q, 0 < eta q * polar (f q) (v q)

namespace IsAdapted

variable {v f g : Fin 4 → Space} (hf : IsAdapted v f)
include hf

/-- A vector of the basis in its adapted frame: the part before it and its own part. -/
theorem polar_vertex (x : Space) (r : Fin 4) :
    polar x (v r) = ∑ i ∈ Finset.Iic r, eta i * polar (f i) (v r) / 2 * polar x (f i) := by
  conv_lhs => rw [hf.isFrame.eq_sum (v r)]
  rw [map_sum]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.Iic r)) fun i _ hi => ?_).symm.trans ?_
  · rw [map_smul, polar_comm (v r), hf.perp r i (not_le.1 fun h => hi (Finset.mem_Iic.2 h))]
    simp
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, polar_comm (v r)]

/-- A vector orthogonal to the first frame vectors is orthogonal to the vector of the basis. -/
theorem polar_vertex_eq_zero {x : Space} {r : Fin 4} (h : ∀ i, i ≤ r → polar x (f i) = 0) :
    polar x (v r) = 0 := by
  rw [hf.polar_vertex]
  exact Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_Iic.1 hi), mul_zero]

/-- A vector orthogonal to the first vectors of the basis is orthogonal to those of the frame. -/
theorem polar_frame_eq_zero {x : Space} {q : Fin 4} (h : ∀ i, i < q → polar x (v i) = 0) :
    ∀ r, r < q → polar x (f r) = 0 := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro hr
    have hz := h r hr
    rw [hf.polar_vertex, Finset.sum_eq_single r (fun i hi hne => by
      rw [ih i (lt_of_le_of_ne (Finset.mem_Iic.1 hi) hne)
        ((lt_of_le_of_ne (Finset.mem_Iic.1 hi) hne).trans hr), mul_zero])
      (fun hn => absurd (Finset.mem_Iic.2 le_rfl) hn)] at hz
    exact (mul_eq_zero.1 hz).resolve_left (by have := hf.pos r; positivity)

/-- **The adapted frame is unique.** -/
theorem unique (hg : IsAdapted v g) : g = f := by
  funext q
  have hc : ∀ i, i ≠ q → polar (g q) (f i) = 0 := fun i hi => by
    rcases hi.lt_or_gt with h | h
    · exact hf.polar_frame_eq_zero (fun j hj => hg.perp j q hj) i h
    · rw [polar_comm]
      exact hg.polar_frame_eq_zero (fun j hj => hf.perp j i hj) q h
  set c := eta q * polar (g q) (f q) / 2
  have he : g q = c • f q := by
    conv_lhs => rw [hf.isFrame.eq_sum (g q)]
    rw [Finset.sum_eq_single q (fun i _ hi => by rw [hc i hi]; simp) (by simp)]
  have h1 := hg.isFrame.quad_eq q
  have h2 := hg.pos q
  rw [he, quad_smul, hf.isFrame.quad_eq] at h1
  rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  have hcpos : 0 < c := by
    by_contra hn
    nlinarith [hf.pos q]
  have : c = 1 := by
    have : c ^ 2 = 1 := by
      unfold eta at h1
      split at h1 <;> linarith
    nlinarith
  rw [he, this, one_smul]

end IsAdapted

/-- The unit vector of a timelike vector. -/
def unitTime (x : Space) : Space := (√(quad x))⁻¹ • x

/-- The unit vector of a spacelike vector. -/
def unitSpace (x : Space) : Space := (√(-quad x))⁻¹ • x

/-- The unit vector of a spacelike vector has determinant minus one. -/
theorem quad_unitSpace {x : Space} (hx : quad x < 0) : quad (unitSpace x) = -1 := by
  rw [unitSpace, quad_smul, inv_pow, Real.sq_sqrt (by linarith)]
  field_simp
  rw [div_self hx.ne]

/-- A spacelike vector is a positive multiple of its unit vector. -/
theorem smul_unitSpace {x : Space} (hx : quad x < 0) : √(-quad x) • unitSpace x = x := by
  rw [unitSpace, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne', one_smul]

/-- The components of a vector off three unit vectors. -/
def residual (e₀ e₁ e₂ x : Space) : Space :=
  x - (polar x e₀ / 2) • e₀ + (polar x e₁ / 2) • e₁ + (polar x e₂ / 2) • e₂

/-- The adapted frame of an ordered basis. -/
def frame (v : Fin 4 → Space) : Fin 4 → Space :=
  let e₀ := unitTime (v 0)
  let e₁ := unitSpace (residual e₀ 0 0 (v 1))
  let e₂ := unitSpace (residual e₀ e₁ 0 (v 2))
  ![e₀, e₁, e₂, unitSpace (residual e₀ e₁ e₂ (v 3))]

/-- A frame vector depends on the vectors up to its place. -/
theorem frame_congr {v v' : Fin 4 → Space} {q : Fin 4} (h : ∀ r, r ≤ q → v r = v' r) :
    frame v q = frame v' q := by
  fin_cases q
  · simp [frame, h 0 le_rfl]
  · simp [frame, h 0 (by decide), h 1 le_rfl]
  · simp [frame, h 0 (by decide), h 1 (by decide), h 2 le_rfl]
  · simp [frame, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 le_rfl]

/-- **The adapted frame exists.** -/
theorem isAdapted_frame {v : Fin 4 → Space} (hli : LinearIndependent ℝ v) (h0 : v 0 ∈ future) :
    IsAdapted v (frame v) := by
  set e₀ := unitTime (v 0) with he₀
  set e₁ := unitSpace (residual e₀ 0 0 (v 1)) with he₁
  set e₂ := unitSpace (residual e₀ e₁ 0 (v 2)) with he₂
  set e₃ := unitSpace (residual e₀ e₁ e₂ (v 3)) with he₃
  let V : Fin 4 → Submodule ℝ Space := fun q => Submodule.span ℝ (v '' {r | r < q})
  have hV : ∀ r q, r < q → v r ∈ V q := fun r q h => Submodule.subset_span ⟨r, h, rfl⟩
  have hnot : ∀ q, v q ∉ V q := fun q => hli.notMem_span_image (lt_irrefl q)
  have hs := Real.sqrt_pos.2 h0.2
  have hv0 : v 0 = √(quad (v 0)) • e₀ := by
    rw [he₀, unitTime, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hf0 : e₀ ∈ future := smul_mem_future (inv_pos.2 hs) h0
  have hq0 : quad e₀ = 1 := by
    rw [he₀, unitTime, quad_smul, inv_pow, Real.sq_sqrt h0.2.le, inv_mul_cancel₀ h0.2.ne']
  have m0 : ∀ q, 0 < q → e₀ ∈ V q := fun q hq => Submodule.smul_mem _ _ (hV 0 q hq)
  -- the first spacelike vector
  have p1 : polar e₀ (residual e₀ 0 0 (v 1)) = 0 := by
    simp only [residual, map_sub, map_smul, polar_self, hq0, polar_comm (v 1) e₀,
      smul_eq_mul, smul_zero, add_zero]
    ring
  have n1 : quad (residual e₀ 0 0 (v 1)) < 0 := quad_neg_of_polar_eq_zero hf0 p1 fun e => hnot 1 (by
    simp only [residual, smul_zero, add_zero, sub_eq_zero] at e
    rw [e]
    exact Submodule.smul_mem _ _ (m0 1 (by decide)))
  have q1 := quad_unitSpace n1
  rw [← he₁] at q1
  have o01 : polar e₀ e₁ = 0 := by rw [he₁, unitSpace, map_smul, p1, smul_zero]
  have m1 : ∀ q, 1 < q → e₁ ∈ V q := fun q hq => Submodule.smul_mem _ _ (by
    simp only [residual, smul_zero, add_zero]
    exact Submodule.sub_mem _ (hV 1 q hq)
      (Submodule.smul_mem _ _ (m0 q (lt_trans (by decide) hq))))
  -- the second
  have p2 : polar e₀ (residual e₀ e₁ 0 (v 2)) = 0 ∧ polar e₁ (residual e₀ e₁ 0 (v 2)) = 0 := by
    simp only [residual, map_add, map_sub, map_smul, polar_self, hq0, q1, o01,
      polar_comm e₁ e₀, polar_comm (v 2) e₀, polar_comm (v 2) e₁, smul_eq_mul, smul_zero, add_zero,
      mul_zero]
    constructor <;> ring
  have n2 : quad (residual e₀ e₁ 0 (v 2)) < 0 :=
    quad_neg_of_polar_eq_zero hf0 p2.1 fun e => hnot 2 (by
      simp only [residual, smul_zero, add_zero] at e
      rw [add_eq_zero_iff_eq_neg, sub_eq_iff_eq_add] at e
      rw [e]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (m1 2 (by decide))))
        (Submodule.smul_mem _ _ (m0 2 (by decide))))
  have q2 := quad_unitSpace n2
  rw [← he₂] at q2
  have o02 : polar e₀ e₂ = 0 := by rw [he₂, unitSpace, map_smul, p2.1, smul_zero]
  have o12 : polar e₁ e₂ = 0 := by rw [he₂, unitSpace, map_smul, p2.2, smul_zero]
  have m2 : ∀ q, 2 < q → e₂ ∈ V q := fun q hq => Submodule.smul_mem _ _ (by
    simp only [residual, smul_zero, add_zero]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (hV 2 q hq)
      (Submodule.smul_mem _ _ (m0 q (lt_trans (by decide) hq))))
      (Submodule.smul_mem _ _ (m1 q (lt_trans (by decide) hq))))
  -- the third
  have p3 : polar e₀ (residual e₀ e₁ e₂ (v 3)) = 0 ∧ polar e₁ (residual e₀ e₁ e₂ (v 3)) = 0 ∧
      polar e₂ (residual e₀ e₁ e₂ (v 3)) = 0 := by
    simp only [residual, map_add, map_sub, map_smul, polar_self, hq0, q1, q2, o01, o02, o12,
      polar_comm e₁ e₀, polar_comm e₂ e₀, polar_comm e₂ e₁, polar_comm (v 3) e₀,
      polar_comm (v 3) e₁, polar_comm (v 3) e₂, smul_eq_mul, mul_zero]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have n3 : quad (residual e₀ e₁ e₂ (v 3)) < 0 :=
    quad_neg_of_polar_eq_zero hf0 p3.1 fun e => hnot 3 (by
      simp only [residual] at e
      rw [add_eq_zero_iff_eq_neg, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add] at e
      rw [e]
      exact Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ (m2 3 (by decide))))
        (Submodule.smul_mem _ _ (m1 3 (by decide)))) (Submodule.smul_mem _ _ (m0 3 (by decide))))
  have q3 := quad_unitSpace n3
  rw [← he₃] at q3
  have o03 : polar e₀ e₃ = 0 := by rw [he₃, unitSpace, map_smul, p3.1, smul_zero]
  have o13 : polar e₁ e₃ = 0 := by rw [he₃, unitSpace, map_smul, p3.2.1, smul_zero]
  have o23 : polar e₂ e₃ = 0 := by rw [he₃, unitSpace, map_smul, p3.2.2, smul_zero]
  have hframe : frame v = ![e₀, e₁, e₂, e₃] := rfl
  have hiso : IsFrame (frame v) := by
    refine ⟨hf0, fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [hframe, eta, hq0, q1, q2, q3]
    · fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [hframe, o01, o02, o03, o12, o13, o23, polar_comm e₁ e₀, polar_comm e₂ e₀,
          polar_comm e₂ e₁, polar_comm e₃ e₀, polar_comm e₃ e₁, polar_comm e₃ e₂]
  -- the basis in the frame
  have hv1 : v 1 = √(-quad (residual e₀ 0 0 (v 1))) • e₁ + (polar (v 1) e₀ / 2) • e₀ := by
    rw [he₁, smul_unitSpace n1]
    simp [residual]
  have hv2 : v 2 = √(-quad (residual e₀ e₁ 0 (v 2))) • e₂ + (polar (v 2) e₀ / 2) • e₀ -
      (polar (v 2) e₁ / 2) • e₁ := by
    rw [he₂, smul_unitSpace n2]
    simp only [residual, smul_zero, add_zero]
    abel
  have hv3 : v 3 = √(-quad (residual e₀ e₁ e₂ (v 3))) • e₃ + (polar (v 3) e₀ / 2) • e₀ -
      (polar (v 3) e₁ / 2) • e₁ - (polar (v 3) e₂ / 2) • e₂ := by
    rw [he₃, smul_unitSpace n3]
    simp only [residual]
    abel
  refine ⟨hiso, fun r q hrq => ?_, fun q => ?_⟩
  · fin_cases r <;> fin_cases q <;> simp at hrq <;> simp [hframe]
    · rw [hv0, map_smul, polar_comm e₁ e₀, o01, smul_zero]
    · rw [hv0, map_smul, polar_comm e₂ e₀, o02, smul_zero]
    · rw [hv0, map_smul, polar_comm e₃ e₀, o03, smul_zero]
    · rw [hv1, map_add, map_smul, map_smul, polar_comm e₂ e₁, o12, polar_comm e₂ e₀, o02]
      simp
    · rw [hv1, map_add, map_smul, map_smul, polar_comm e₃ e₁, o13, polar_comm e₃ e₀, o03]
      simp
    · rw [hv2, map_sub, map_add, map_smul, map_smul, map_smul, polar_comm e₃ e₂, o23,
        polar_comm e₃ e₁, o13, polar_comm e₃ e₀, o03]
      simp
  · fin_cases q <;> simp [hframe, eta]
    · rw [hv0, map_smul, polar_self, hq0, smul_eq_mul]
      positivity
    · rw [hv1, map_add, map_smul, map_smul, polar_comm e₁ e₀, o01, polar_self, q1]
      simpa using n1
    · rw [hv2, map_sub, map_add, map_smul, map_smul, map_smul, polar_comm e₂ e₁, o12,
        polar_comm e₂ e₀, o02, polar_self, q2]
      simpa using n2
    · rw [hv3, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
        polar_comm e₃ e₂, o23, polar_comm e₃ e₁, o13, polar_comm e₃ e₀, o03, polar_self, q3]
      simpa using n3

/-- An ordered basis whose first vector lies in the open cone. -/
structure IsGood (v : Fin 4 → Space) : Prop where
  linearIndependent : LinearIndependent ℝ v
  future : v 0 ∈ future

/-- The exchange of two neighbours. -/
abbrev adjacentSwap (p : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap p.castSucc p.succ

/-- The vector of the reflection that exchanges two neighbours. -/
def normal (v : Fin 4 → Space) (p : Fin 3) : Space :=
  unitSpace (frame v p.castSucc - frame (v ∘ adjacentSwap p) p.castSucc)

/-- The reflection does not change the polar form. -/
theorem polar_reflect {n : Space} (hn : quad n = -1) (x y : Space) :
    polar (reflect n x) (reflect n y) = polar x y := by
  simp only [reflect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, polar_self, hn,
    smul_eq_mul, polar_comm n y]
  ring

/-- The reflection is an involution. -/
theorem reflect_reflect {n : Space} (hn : quad n = -1) (x : Space) :
    reflect n (reflect n x) = x := by
  simp only [reflect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, polar_self, hn,
    smul_eq_mul]
  module

/-- The reflection that exchanges two vectors of one determinant. -/
theorem reflect_unitSpace_sub {a b : Space} (h : quad a = quad b) (hab : quad (a - b) < 0) :
    reflect (unitSpace (a - b)) a = b := by
  have hq : quad (a - b) = 2 * quad a - polar a b := by
    rw [sub_eq_add_neg, quad_add, map_neg, ← neg_one_smul ℝ b, quad_smul, ← h]
    ring
  have hp : polar a (a - b) = quad (a - b) := by
    rw [map_sub, polar_self, hq]
  rw [reflect, unitSpace, map_smul, hp, smul_eq_mul, smul_smul,
    show (√(-quad (a - b)))⁻¹ * quad (a - b) * (√(-quad (a - b)))⁻¹ = -1 by
      have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ -quad (a - b) by linarith)
      have hne := (Real.sqrt_pos.2 (show (0 : ℝ) < -quad (a - b) by linarith)).ne'
      field_simp
      linarith]
  module

/-- **The exchange of neighbours is a reflection of frames.** -/
theorem frame_comp_adjacentSwap {v : Fin 4 → Space} {p : Fin 3} (hv : IsGood v)
    (hv' : IsGood (v ∘ adjacentSwap p)) :
    quad (normal v p) = -1 ∧
      frame (v ∘ adjacentSwap p) = fun i => reflect (normal v p) (frame v i) := by
  have hf := isAdapted_frame hv.linearIndependent hv.future
  have hg := isAdapted_frame hv'.linearIndependent hv'.future
  set v' := v ∘ adjacentSwap p with hv'def
  set f := frame v
  set g := frame v'
  set i₀ := p.castSucc
  set i₁ := p.succ
  have hlt : i₀ < i₁ := Fin.castSucc_lt_succ
  have hv0 : v' i₀ = v i₁ := congrArg v (Equiv.swap_apply_left _ _)
  have hv1 : v' i₁ = v i₀ := congrArg v (Equiv.swap_apply_right _ _)
  have hother : ∀ r, r ≠ i₀ → r ≠ i₁ → v' r = v r := fun r h1 h2 =>
    congrArg v (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have hpre : ∀ r, r < i₀ → g r = f r := fun r hr => frame_congr fun s hs =>
    hother s (hs.trans_lt hr).ne (hs.trans_lt (hr.trans hlt)).ne
  have hab : ∀ r, r < i₀ → polar (g i₀) (f r) = 0 := fun r hr => by
    rw [← hpre r hr]
    exact hg.isFrame.polar_eq_zero _ _ hr.ne'
  have hne : g i₀ ≠ f i₀ := fun e => by
    have hz : polar (f i₁) (v' i₀) = 0 := hg.polar_vertex_eq_zero fun i hi => by
      rcases hi.lt_or_eq with hi | rfl
      · rw [hpre i hi]
        exact hf.isFrame.polar_eq_zero _ _ (hi.trans hlt).ne'
      · rw [e]
        exact hf.isFrame.polar_eq_zero _ _ hlt.ne'
    have := hf.pos i₁
    rw [hv0] at hz
    rw [hz, mul_zero] at this
    exact lt_irrefl _ this
  have hquad : quad (f i₀) = quad (g i₀) := by
    rw [hf.isFrame.quad_eq, hg.isFrame.quad_eq]
  have hqn : quad (f i₀ - g i₀) < 0 := by
    rcases eq_or_ne i₀ 0 with h0 | h0
    · rw [h0] at hne ⊢
      exact quad_sub_neg hf.isFrame.future ((hf.isFrame.quad_eq 0).trans (if_pos rfl))
        hg.isFrame.future ((hg.isFrame.quad_eq 0).trans (if_pos rfl)) hne
    · refine quad_neg_of_polar_eq_zero hf.isFrame.future ?_ (sub_ne_zero.2 hne.symm)
      rw [map_sub, hf.isFrame.polar_eq_zero 0 i₀ h0.symm, polar_comm, hab 0
        (Fin.pos_iff_ne_zero.2 h0), sub_zero]
  have hn : quad (normal v p) = -1 := quad_unitSpace hqn
  refine ⟨hn, ?_⟩
  set n := normal v p
  have hnf : ∀ x, polar x (f i₀) = 0 → polar x (g i₀) = 0 → reflect n x = x := fun x h1 h2 => by
    show x + polar x (unitSpace (f i₀ - g i₀)) • n = x
    rw [unitSpace, map_smul, map_sub, h1, h2]
    simp
  have hR : reflect n (f i₀) = g i₀ := reflect_unitSpace_sub hquad hqn
  have hR' : reflect n (g i₀) = f i₀ := by rw [← hR, reflect_reflect hn]
  have hfix : ∀ q, q ≠ i₀ → q ≠ i₁ → reflect n (f q) = f q := fun q h0 h1 => by
    refine hnf _ (hf.isFrame.polar_eq_zero q i₀ h0) ?_
    rcases h0.lt_or_gt with h | h
    · rw [polar_comm]
      exact hab q h
    · have hq : i₁ < q := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) h1.symm
      refine hg.polar_frame_eq_zero (q := q) (fun i hi => ?_) i₀ h
      refine hf.perp (adjacentSwap p i) q ?_
      rcases eq_or_ne i i₀ with rfl | hi0
      · rwa [adjacentSwap, Equiv.swap_apply_left]
      rcases eq_or_ne i i₁ with rfl | hi1
      · rwa [adjacentSwap, Equiv.swap_apply_right]
      · rwa [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  refine IsAdapted.unique ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun r q hrq => ?_, fun q => ?_⟩ hg
  · rcases eq_or_ne i₀ 0 with h0 | h0
    · rw [← h0, hR, h0]
      exact hg.isFrame.future
    · rw [hfix 0 h0.symm (lt_of_le_of_lt (Fin.zero_le _) hlt).ne]
      exact hf.isFrame.future
  · have := polar_reflect hn (f i) (f i)
    rw [polar_self, polar_self] at this
    rw [← hf.isFrame.quad_eq]
    linarith
  · rw [polar_reflect hn]
    exact hf.isFrame.polar_eq_zero i j hij
  · rcases eq_or_ne q i₀ with rfl | h0
    · rw [hR]
      exact hg.perp r _ hrq
    rcases eq_or_ne q i₁ with rfl | h1
    · refine hg.polar_vertex_eq_zero fun i hi => ?_
      rcases (hi.trans (Fin.le_castSucc_iff.2 hrq)).lt_or_eq with hi' | rfl
      · rw [hpre i hi', ← hfix i hi'.ne (hi'.trans hlt).ne, polar_reflect hn]
        exact hf.isFrame.polar_eq_zero _ _ (hi'.trans hlt).ne'
      · rw [← hR, polar_reflect hn]
        exact hf.isFrame.polar_eq_zero _ _ hlt.ne'
    rw [hfix q h0 h1]
    rcases h0.lt_or_gt with h | h
    · rw [hother r (hrq.trans h).ne (hrq.trans (h.trans hlt)).ne]
      exact hf.perp r q hrq
    · have hq : i₁ < q := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) h1.symm
      refine hf.perp (adjacentSwap p r) q ?_
      rcases eq_or_ne r i₀ with rfl | hi0
      · rwa [adjacentSwap, Equiv.swap_apply_left]
      rcases eq_or_ne r i₁ with rfl | hi1
      · rwa [adjacentSwap, Equiv.swap_apply_right]
      · rwa [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · rcases eq_or_ne q i₀ with rfl | h0
    · rw [hR]
      exact hg.pos _
    rcases eq_or_ne q i₁ with rfl | h1
    swap
    · rw [hfix q h0 h1, hother q h0 h1]
      exact hf.pos q
    have heta : eta i₁ = -1 := if_neg (lt_of_le_of_lt (Fin.zero_le _) hlt).ne'
    have h1 := hf.pos i₁
    rw [← hv0, hg.polar_vertex, Finset.sum_eq_single i₀ (fun i hi hne => by
      have hi' := lt_of_le_of_ne (Finset.mem_Iic.1 hi) hne
      rw [hpre i hi', hf.isFrame.polar_eq_zero i₁ i (hi'.trans hlt).ne', mul_zero])
      (fun hn => absurd (Finset.mem_Iic.2 le_rfl) hn), heta] at h1
    have h3 : polar (reflect n (f i₁)) (v' i₁) =
        eta i₀ * polar (f i₀) (v i₀) / 2 * polar (f i₁) (g i₀) := by
      rw [hv1, hf.polar_vertex, Finset.sum_eq_single i₀ (fun i hi hne => by
        have hi' := lt_of_le_of_ne (Finset.mem_Iic.1 hi) hne
        rw [← hfix i hi'.ne (hi'.trans hlt).ne, polar_reflect hn,
          hf.isFrame.polar_eq_zero i₁ i (hi'.trans hlt).ne', mul_zero])
        (fun hn => absurd (Finset.mem_Iic.2 le_rfl) hn)]
      congr 1
      conv_lhs => rw [← hR', polar_reflect hn]
    rw [h3, heta]
    have := hg.pos i₀
    have := hf.pos i₀
    nlinarith

end FiniteTypeFoundations.SpinLift

end
