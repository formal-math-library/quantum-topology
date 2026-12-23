import Canon.FoamCategories.Webster.Proofs.RedOrder.SingleDot

/-!
# The coefficients at the last strand modulo dots

The presentation of the diagrams by the last strand commutes with the dots of colours that occur
once: the dot of another colour acts on the coefficients from the left, and that of the colour of
the last strand raises the power of its dot. So the coefficients of a diagram that is a
combination of such dots are, up to relations, again such combinations.

## Main statements

* `FloerLinks.Webster.RedOrder.unit_mul_singleDot_of_ne`
* `FloerLinks.Webster.RedOrder.unit_mul_singleDot_self`
* `FloerLinks.Webster.RedOrder.exists_correction_of_mem_dotSpace`
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p) {S : Set I}

include h

/-- The dot of a colour other than that of the new strand is the one of the smaller algebra. -/
theorem unit_mul_singleDot_of_ne {i : I} (hp : p ≠ some i) :
    π.unit P * singleDot P Λ N i = π.hom P (singleDot P lam ν i) := by
  rw [singleDot, singleDot, map_sum, h.unit_eq, Finset.mul_sum]
  simp_rw [StendhalAlgebra.x_mul_e, ← mul_assoc, sum_ite_mul_e]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun z : Triple N L => z.1.getLast? = some p)
    (Finset.subset_univ _) (fun z _ hz => by
      rw [if_neg fun hh => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩), zero_mul])]
  refine (Finset.sum_bij (fun w _ => h.extend w) (fun w _ => ?_) (fun a _ b _ e => ?_)
    (fun z hz => ?_) fun w _ => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.getLast?_extend w⟩
  · exact h.extend_injective e
  · obtain ⟨w, hw⟩ := h.exists_extend (Finset.mem_filter.1 hz).2
    exact ⟨w, Finset.mem_univ _, hw⟩
  rw [if_pos (h.getLast?_extend w), map_mul, h.hom_e]
  by_cases hw : some i ∈ w.1
  · have hlt : w.1.idxOf (some i) < KLR.size ν + m := by
      rw [← w.length_eq]
      exact List.idxOf_lt_length_of_mem hw
    rw [h.hom_x hlt, h.extend_val, List.idxOf_append_of_mem hw, ← mul_assoc, ← StendhalAlgebra.x_mul_e,
      mul_assoc, h.unit_eq, e_mul_sum_ite, if_pos (h.getLast?_extend w)]
  · have hext : (h.extend w).1.idxOf (some i) = KLR.size N + L := by
      rw [h.extend_val, List.idxOf_append_of_notMem hw, List.idxOf_of_notMem (by simp [Ne.symm hp]),
        h.size_eq]
      simp
    rw [List.idxOf_of_notMem hw, StendhalAlgebra.x_out P lam (by simp), map_zero, mul_zero,
      hext, StendhalAlgebra.x_out P Λ le_rfl, mul_zero]

/-- The dot of the colour of the new strand, when it is the only one of its colour, is the dot
in the last position. -/
theorem unit_mul_singleDot_self {i : I} (hp : p = some i) (hi : ν i = 0) :
    π.unit P * singleDot P Λ N i = x P Λ N (KLR.size ν + m) * π.unit P := by
  rw [singleDot, h.unit_eq, Finset.mul_sum, Finset.mul_sum]
  simp_rw [StendhalAlgebra.x_mul_e, ← mul_assoc, sum_ite_mul_e]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · obtain ⟨w, rfl⟩ := h.exists_extend hz
    have hw : some i ∉ w.1 := List.count_eq_zero.1 ((count_some w i).trans hi)
    subst hp
    rw [h.extend_val, List.idxOf_append_of_notMem hw, List.idxOf_cons_self, add_zero,
      w.length_eq, StendhalAlgebra.x_mul_e]
  · rw [zero_mul, mul_zero]

/-- Evaluating coefficients absorbs the unit. -/
theorem ofStendhal_unit_mul_evalT (z : Triple N L)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ofStendhal P Λ N (π.unit P) * h.evalT P z G = h.evalT P z G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G G' hG hG' => rw [map_add, mul_add, hG, hG']
  | single c v =>
    rw [h.evalT_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨b, hb⟩ := TensorProductAlgebra.ofStendhal_surjective P lam (v d)
    rw [← mul_assoc, ← hb, π.quotientHom_ofStendhal P, ← map_mul (ofStendhal P Λ N),
      ← π.hom_one P, ← map_mul (π.hom P), one_mul]

/-- The dot of another colour, on the diagram of coefficients. -/
theorem singleDot_mul_evalT_of_ne {i : I} (hi : N i ≤ 1) (hp : p ≠ some i) (z : Triple N L)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ofStendhal P Λ N (singleDot P Λ N i) * h.evalT P z G =
      h.evalT P z (h.scale P z (ofStendhal P lam ν (singleDot P lam ν i)) G) := by
  rw [h.evalT_scale, π.quotientHom_ofStendhal P, ← unit_mul_singleDot_of_ne h hp, map_mul,
    (commute_ofStendhal_singleDot hi (ofStendhal P Λ N (π.unit P))).symm.eq, mul_assoc,
    ofStendhal_unit_mul_evalT h]

/-- The dot of the colour of the new strand, on the diagram of coefficients. -/
theorem singleDot_mul_evalT_self {i : I} (hi : N i ≤ 1) (hp : p = some i) (hν : ν i = 0)
    (z : Triple N L) (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ofStendhal P Λ N (singleDot P Λ N i) * h.evalT P z G =
      h.evalT P z (G.mapDomain Nat.succ) := by
  rw [h.evalT_shift]
  conv_lhs => rw [← ofStendhal_unit_mul_evalT h z G]
  rw [← mul_assoc, (commute_ofStendhal_singleDot hi (ofStendhal P Λ N (π.unit P))).eq, ← map_mul,
    unit_mul_singleDot_self h hp hν, map_mul, mul_assoc, ofStendhal_unit_mul_evalT h]

/-- The dot of a colour is a homogeneous map of coefficients. -/
theorem scale_mem_gradedCoeffs {i : I} (hi : ν i ≤ 1) {z : Triple N L} (g : h.Degrees P z)
    {r : h.lengths z → ℤ} {w : Triple ν m} {δ : ℤ}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g r w (δ - D.dot i i)) :
    h.scale P z (ofStendhal P lam ν (singleDot P lam ν i)) G ∈ h.gradedCoeffs g r w δ := by
  refine ⟨fun c d => ?_, fun hp c hc => funext fun d => by simp [AddsLastStrand.scale, hG.2 hp c hc]⟩
  have h1 := hG.1 c d
  rw [show δ - D.dot i i - c * g.dot - r d = δ - c * g.dot - r d - D.dot i i by ring] at h1
  simpa [AddsLastStrand.scale] using singleDot_mul_mem_corner hi h1

/-- The shift of the power of the dot is a homogeneous map of coefficients. -/
theorem mapDomain_succ_mem_gradedCoeffs (hp : p ≠ none) {z : Triple N L} (g : h.Degrees P z)
    {r : h.lengths z → ℤ} {w : Triple ν m} {δ : ℤ}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g r w (δ - g.dot)) :
    G.mapDomain Nat.succ ∈ h.gradedCoeffs g r w δ := by
  refine ⟨fun c d => ?_, fun h' => absurd h' hp⟩
  rcases c with _ | c
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    exact zero_mem _
  · rw [Finsupp.mapDomain_apply Nat.succ_injective]
    have := hG.1 c d
    rwa [show δ - g.dot - c * g.dot - r d = δ - (c + 1 : ℕ) * g.dot - r d by push_cast; ring]
      at this

/-- Coefficients of a homogeneous diagram that is a combination of dots differ by a family in
`K` from coefficients of zero, if `K` holds the homogeneous multiples of the dots. -/
theorem exists_correction_of_mem_dotSpace (hS : ∀ i ∈ S, N i ≤ 1) {z : Triple N L}
    (g : h.Degrees P z) {w : Triple ν m} {δ : ℤ}
    (K : Submodule k (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)))
    (hK : ∀ i ∈ S, ∀ a ∈ corner P Λ (h.extend w) z (δ - D.dot i i),
      ∃ G ∈ K, G ∈ h.gradedCoeffs g g.cycle w δ ∧
        h.evalT P z G = ofStendhal P Λ N (singleDot P Λ N i) * a)
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g g.cycle w δ) (hd : h.evalT P z G ∈ dotSpace P Λ N S) :
    ∃ G' ∈ K, G - G' ∈ h.gradedCoeffs g g.cycle w δ ∧ h.evalT P z (G - G') = 0 := by
  obtain ⟨a, ha, hsum⟩ := exists_eq_sum_of_mem_dotSpace hS (h.evalT_mem_corner g hG) hd
  choose f hfK hfG hfe using fun i : S => hK i i.2 (a i) (ha i)
  refine ⟨∑ i ∈ a.support, f i, sum_mem fun i _ => hfK i,
    sub_mem hG (sum_mem fun i _ => hfG i), ?_⟩
  rw [map_sub, map_sum, ← hsum, Finsupp.sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => (hfe i).symm

end FloerLinks.Webster.RedOrder

end
