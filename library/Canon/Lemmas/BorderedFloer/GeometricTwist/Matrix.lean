/-
The structure matrix of a twisted code.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding
import Canon.Lemmas.BorderedFloer.GeometricTwist.Strip

/-!
# The structure matrix of a twisted code

When the corner `2` at the extra point is in the region of the base point, the counted unions of
faces of the old code have at most one label, `1` or `3`, and exactly one between a generator in
`ι₀` and one in `ι₁`.  Those without the label `3` give the arrows between the old generators of
the twisted code, those without the label `1` the arrows from the new ones, the label `3` being
lost, and the strips give the arrows `r → ρ₂ p`.  So the matrix of the twisted code is that of the
twist.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.typeDMatrix_twist`: the matrix is the twisted one.
* `BorderedFloer.GeometricTwist.TwistSite.isHomotopyEquivalent_twist`: the structure of the
  twisted code is the twist of that of the code.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer CurveTwist CurveClassification

variable {m g : ℕ}

/-- A coefficient of a sum is the sum of the coefficients. -/
theorem coe_sum_apply {ι : Type*} (t : Finset ι) (f : ι → TorusAlgebra) (k l : Fin 4) :
    (∑ i ∈ t, f i).1 k l = ∑ i ∈ t, (f i).1 k l := by
  simp [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]

theorem incl_mul_apply {G G' : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    (M : Matrix G G' (ZMod 2)) (r : {x // i x = 0}) (y : G') :
    (incl i * M) r y = M r.1 y := by
  simp [Matrix.mul_apply, incl]

theorem incl_mul_mul_apply {G : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    (M : Matrix G G (ZMod 2)) (r t : {x // i x = 0}) :
    (incl i * M * (incl i).transpose) r t = M r.1 t.1 := by
  rw [Matrix.mul_apply]
  simp [incl_mul_apply, incl]

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)
  {up : Fin m → Fin (g + 1)} {x y : Finset (Fin m)} {S : Finset (Fin m × ZMod 4)}

/-! ### The old counted unions -/

include s in
theorem sum_pt_mem (hx : IsBorderedGenerator p₀ low up x) :
    ∑ k ∈ Finset.range n, (if s.pt (k + 1) ∈ x then (1 : ℤ) else 0) =
      if generatorIdem low x = 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi, hi', hix⟩ := (s.generatorIdem_eq_zero_iff hx).1 h
    rw [Finset.sum_eq_single (i - 1), Nat.sub_add_cancel hi, if_pos hix]
    · intro k hk hne
      rw [if_neg fun hk' => ?_]
      have := s.eq_of_pt_mem hx (by omega : 1 ≤ k + 1) (Finset.mem_range.1 hk) hi hi' hk' hix
      omega
    · exact fun h' => absurd (Finset.mem_range.2 (by omega)) h'
  · refine Finset.sum_eq_zero fun k hk => if_neg fun hk' => h ?_
    exact (s.generatorIdem_eq_zero_iff hx).2
      ⟨k + 1, by omega, Finset.mem_range.1 hk, hk'⟩

section Old

variable (h2P : (p₀, 2) ∈ P) (hS : S ∈ countedUnions p₀ edge P x y)

include s h2P hS

omit s in
/-- An old counted union avoids the labels `0` and `2`, and `1` and `3` together. -/
theorem labels_old : (p₀, 0) ∉ S ∧ (p₀, 2) ∉ S ∧ ¬((p₀, 1) ∈ S ∧ (p₀, 3) ∈ S) := by
  obtain ⟨-, hdis, hc⟩ := mem_countedUnions.1 hS
  have h2 : (p₀, 2) ∉ S := fun h => Finset.disjoint_left.1 hdis h h2P
  refine ⟨hc.2.2.2.2.1, h2, fun ⟨h1, h3⟩ => ?_⟩
  rcases hc.2.2.2.1.2.1 p₀ 1 h1 h3 with h | h
  · exact h2 h
  · exact hc.2.2.2.2.1 h

theorem canDouble_old (north : Bool) (h : (p₀, if north then 1 else 3) ∉ S) :
    s.CanDouble north S :=
  ⟨(mem_countedUnions.1 hS).1, (labels_old h2P hS).1, (labels_old h2P hS).2.1, h⟩

omit s in
/-- The element counted for an old union. -/
theorem reebTerm_old :
    reebTerm p₀ S = if (p₀, 1) ∈ S then TorusAlgebra.ρ {1}
      else if (p₀, 3) ∈ S then TorusAlgebra.ρ {3} else 1 := by
  obtain ⟨h0, h2, h13⟩ := labels_old h2P hS
  have key : ∀ j : ZMod 4, (p₀, j) ∈ S → j = 1 ∨ j = 3 := by
    intro j hj
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      clear hj; revert j; decide
    exacts [absurd hj h0, .inl rfl, absurd hj h2, .inr rfl]
  by_cases h1 : (p₀, 1) ∈ S
  · have e : (Finset.univ.filter fun j => (p₀, j) ∈ S) = {1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (key j h).resolve_right fun e => h13 ⟨h1, e ▸ h⟩, fun e => e ▸ h1⟩
    rw [reebTerm, cornerCount, e, if_pos h1, if_neg (by simp)]
  by_cases h3 : (p₀, 3) ∈ S
  · have e : (Finset.univ.filter fun j => (p₀, j) ∈ S) = {3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (key j h).resolve_left fun e => h1 (e ▸ h), fun e => e ▸ h3⟩
    rw [reebTerm, cornerCount, e, if_neg h1, if_pos h3, if_neg (by simp)]
  have e : cornerCount S p₀ = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
    fun j _ h => (key j h).elim (fun e => h1 (e ▸ h)) fun e => h3 (e ▸ h))
  rw [reebTerm, if_pos e, if_neg h1, if_neg h3]

/-- **The labels of an old union follow from the idempotents.** -/
theorem label_sum_old (hx : IsBorderedGenerator p₀ low up x)
    (hy : IsBorderedGenerator p₀ low up y) :
    (if (p₀, 1) ∈ S then (1 : ℤ) else 0) + (if (p₀, 3) ∈ S then 1 else 0) =
      (if generatorIdem low x = 0 then 1 else 0) - if generatorIdem low y = 0 then 1 else 0 := by
  obtain ⟨hcl, hdis, hc⟩ := mem_countedUnions.1 hS
  let v : ℕ → ℤ := fun k => s.sideValue true S k - s.sideValue false S k
  have hstep : ∀ k ∈ Finset.range n, v (k + 1) - v k =
      (if s.pt (k + 1) ∈ y then 1 else 0) - if s.pt (k + 1) ∈ x then 1 else 0 := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    rw [← hc.1 _ (s.pt_ne (by omega) hk'),
      alternating_eq (fun i => if (s.pt (k + 1), i) ∈ S then (1 : ℤ) else 0) (s.dir_eq _ hk')]
    simp only [v, sideValue, s.sideCorner_mem_iff hcl hk'.le, if_true, Bool.false_eq_true, if_false]
    simp only [sideCorner, if_true, Bool.false_eq_true, if_false, add_zero]
    ring
  have htot := Finset.sum_range_sub v n
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, s.sum_pt_mem hx, s.sum_pt_mem hy] at htot
  have e0 : v 0 = if (p₀, 1) ∈ S then 1 else 0 := by
    simp only [v, sideValue, sideCorner, s.pt_zero, s.dir_zero, if_true, Bool.false_eq_true,
      if_false, add_zero]
    rw [if_neg (labels_old h2P hS).2.1, sub_zero]
    rfl
  have en : v n = -if (p₀, 3) ∈ S then 1 else 0 := by
    simp only [v, sideValue, s.sideCorner_mem_iff hcl le_rfl, s.pt_succ_last, s.dir_succ_last,
      if_true, Bool.false_eq_true, if_false]
    rw [if_neg (show (p₀, (2 : ZMod 4) + 2) ∉ S from (labels_old h2P hS).1), zero_sub]
    rfl
  rw [e0, en] at htot
  linarith

end Old

/-! ### The new counted unions -/

theorem reebTerm_double_north (hS : s.CanDouble true S) :
    reebTerm (old n p₀) (s.double true S) = 1 := by
  rw [reebTerm, if_pos]
  rw [s.cornerCount_extra hS, if_neg (by simpa using hS.2.2.2)]

theorem restrictSet_double {north : Bool} (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    s.restrictSet (s.double north S) = S :=
  s.restrictSet_twistSet hS _

theorem double_mem_countedUnions (hsmall : HasSmallFaces p₀ edge P) {north : Bool}
    (hC : s.CanDouble north S) (hS : S ∈ countedUnions p₀ edge P x y) :
    s.double north S ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
      (x.image (s.mainCrossing north)) (y.image (s.mainCrossing north)) := by
  obtain ⟨hcl, hdis, hc⟩ := mem_countedUnions.1 hS
  exact mem_countedUnions.2 ⟨s.faceNext_mem_double hcl, (s.disjoint_twistBase_iff hcl _).2 hdis,
    (s.isCountedPolygon_double hsmall hC hdis).2 hc⟩

theorem restrictSet_mem_countedUnions (hsmall : HasSmallFaces p₀ edge P) {north : Bool}
    {T : Finset (Fin (m + n) × ZMod 4)}
    (hT : T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
      (x.image (s.mainCrossing north)) (y.image (s.mainCrossing north)))
    (he : T = s.double north (s.restrictSet T)) (hC : s.CanDouble north (s.restrictSet T)) :
    s.restrictSet T ∈ countedUnions p₀ edge P x y := by
  have hdis := s.disjoint_restrictSet hT
  refine mem_countedUnions.2 ⟨hC.1, hdis, (s.isCountedPolygon_double hsmall hC hdis).1 ?_⟩
  rw [← he]
  exact (mem_countedUnions.1 hT).2.2

section New

variable (h2P : (p₀, 2) ∈ P) (hsmall : HasSmallFaces p₀ edge P)

include h2P hsmall

/-- Between old generators the unions without the label `3` are counted. -/
theorem sum_reebTerm_south :
    ∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase (x.image (s.mainCrossing false))
        (y.image (s.mainCrossing false)), reebTerm (old n p₀) T =
      ∑ S ∈ (countedUnions p₀ edge P x y).filter (fun S => (p₀, 3) ∉ S), reebTerm p₀ S := by
  have hno : ∀ (z : Finset (Fin m)) k, 1 ≤ k → k ≤ n → s.copy k ∉ z.image (s.mainCrossing false) :=
    fun z k h h' => by simp [(s.pt_mem_image_iff (x := z) (north := false) h h').2]
  have hC : ∀ S ∈ (countedUnions p₀ edge P x y).filter (fun S => (p₀, 3) ∉ S),
      s.CanDouble false S := fun S hS =>
    s.canDouble_old h2P (Finset.mem_filter.1 hS).1 false (Finset.mem_filter.1 hS).2
  refine (Finset.sum_nbij' (fun S => s.double false S) (fun T => s.restrictSet T)
    (fun S hS => s.double_mem_countedUnions hsmall (hC S hS) (Finset.mem_filter.1 hS).1)
    (fun T hT => ?_) (fun S hS => s.restrictSet_double (hC S hS).1) (fun T hT => ?_)
    fun S hS => ?_).symm
  · obtain ⟨he, hC'⟩ := s.eq_double_south h2P hT (hno x) (hno y)
    exact Finset.mem_filter.2 ⟨s.restrictSet_mem_countedUnions hsmall hT he hC', hC'.2.2.2⟩
  · exact (s.eq_double_south h2P hT (hno x) (hno y)).1.symm
  · have h := hC S hS
    obtain ⟨hS', h3⟩ := Finset.mem_filter.1 hS
    rw [reebTerm_old h2P hS', if_neg h3, reebTerm, s.cornerCount_extra h]
    by_cases h1 : (p₀, 1) ∈ S
    · rw [if_pos h1, if_pos h1, if_neg one_ne_zero]
      congr 1
      ext j
      simp [s.mem_double_extra_iff h, h1]
    · rw [if_neg h1, if_neg h1, if_pos rfl]

/-- From the new generators the unions without the label `1` are counted, without labels. -/
theorem ι_mul_sum_reebTerm_north :
    TorusAlgebra.ι 1 * ∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
        (x.image (s.mainCrossing true)) (y.image (s.mainCrossing true)),
          reebTerm (old n p₀) T =
      TorusAlgebra.ι 1 *
        ((countedUnions p₀ edge P x y).filter (fun S => (p₀, 1) ∉ S)).card • 1 := by
  have hno : ∀ (z : Finset (Fin m)) k, 1 ≤ k → k ≤ n →
      old n (s.pt k) ∉ z.image (s.mainCrossing true) :=
    fun z k h h' => by simp [(s.pt_mem_image_iff (x := z) (north := true) h h').1]
  have hC : ∀ S ∈ (countedUnions p₀ edge P x y).filter (fun S => (p₀, 1) ∉ S),
      s.CanDouble true S := fun S hS =>
    s.canDouble_old h2P (Finset.mem_filter.1 hS).1 true (Finset.mem_filter.1 hS).2
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun T => (old n p₀, (2 : ZMod 4)) ∈ T), mul_add]
  have hzero : TorusAlgebra.ι 1 * ∑ T ∈ (countedUnions (old n p₀) s.twistEdge s.twistBase
      (x.image (s.mainCrossing true)) (y.image (s.mainCrossing true))).filter
        (fun T => (old n p₀, (2 : ZMod 4)) ∈ T), reebTerm (old n p₀) T = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun T hT => ?_
    obtain ⟨hT, h2⟩ := Finset.mem_filter.1 hT
    rw [reebTerm, cornerCount, s.labels_north h2P hT (hno x) (hno y) h2, if_neg (by decide)]
    decide +kernel
  rw [hzero, add_zero, ← Finset.sum_const]
  congr 1
  refine Finset.sum_nbij' (fun T => s.restrictSet T) (fun S => s.double true S) (fun T hT => ?_)
    (fun S hS => ?_) (fun T hT => ?_) (fun S hS => s.restrictSet_double (hC S hS).1)
    fun T hT => ?_
  · obtain ⟨hT, h2⟩ := Finset.mem_filter.1 hT
    obtain ⟨he, hC'⟩ := s.eq_double_north h2P hT (hno x) (hno y) h2
    exact Finset.mem_filter.2 ⟨s.restrictSet_mem_countedUnions hsmall hT he hC', hC'.2.2.2⟩
  · refine Finset.mem_filter.2
      ⟨s.double_mem_countedUnions hsmall (hC S hS) (Finset.mem_filter.1 hS).1, ?_⟩
    simp [s.mem_double_extra_iff (hC S hS), show (2 : ZMod 4) ≠ 1 from by decide]
  · obtain ⟨hT, h2⟩ := Finset.mem_filter.1 hT
    exact (s.eq_double_north h2P hT (hno x) (hno y) h2).1.symm
  · obtain ⟨hT, h2⟩ := Finset.mem_filter.1 hT
    obtain ⟨he, hC'⟩ := s.eq_double_north h2P hT (hno x) (hno y) h2
    rw [he, s.reebTerm_double_north hC']

omit hsmall in
/-- From a copy to an old generator of the loop only a strip is counted. -/
theorem countedUnions_copy_old (hx : IsBorderedGenerator p₀ low up x)
    (hy : IsBorderedGenerator p₀ low up y) (hx0 : generatorIdem low x = 0)
    (hy0 : generatorIdem low y = 0) :
    ∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase (x.image (s.mainCrossing true))
        (y.image (s.mainCrossing false)), reebTerm (old n p₀) T =
      if x = y then TorusAlgebra.ρ {2} else 0 := by
  obtain ⟨i, hi, hi', hix⟩ := (s.generatorIdem_eq_zero_iff hx).1 hx0
  obtain ⟨j, hj, hj', hjy⟩ := (s.generatorIdem_eq_zero_iff hy).1 hy0
  have key : ∀ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
      (x.image (s.mainCrossing true)) (y.image (s.mainCrossing false)),
      T = s.strip i ∧ x = y := by
    intro T hT
    obtain ⟨rfl, hTe⟩ := s.eq_strip h2P hT hi hi' hj hj'
      (fun k h h' => by simp [(s.pt_mem_image_iff (x := x) (north := true) h h').1])
      (fun k h h' => by
        rw [(s.pt_mem_image_iff (x := x) (north := true) h h').2]
        exact ⟨fun e => s.eq_of_pt_mem hx h h' hi hi' e.2 hix, fun e => ⟨rfl, e ▸ hix⟩⟩)
      (fun k h h' => by
        rw [(s.pt_mem_image_iff (x := y) (north := false) h h').1]
        exact ⟨fun e => s.eq_of_pt_mem hy h h' hj hj' e.2 hjy, fun e => ⟨rfl, e ▸ hjy⟩⟩)
      (fun k h h' => by simp [(s.pt_mem_image_iff (x := y) (north := false) h h').2])
    refine ⟨hTe, Finset.ext fun p => ?_⟩
    by_cases hp : p = p₀
    · subst hp
      exact iff_of_false hx.1 hy.1
    rcases s.pos_eq_zero_or p with ⟨h0, -⟩ | ⟨h, h', e⟩
    · have hd := (mem_countedUnions.1 hT).2.2.1 (old n p) fun e => hp (old_injective n e)
      have e : ∀ north, s.mainCrossing north p = old n p := fun north => by
        simp [s.mainCrossing_eq, h0]
      have hoff : ∀ j, (old n p, j) ∉ T := fun j hmem => by
        have := congrFun (s.pattern_strip_off hi' hp h0) j
        rw [hTe] at hmem
        simp [pattern, hmem] at this
      simp only [hoff, if_false, add_zero, sub_zero] at hd
      have hmx : old n p ∈ x.image (s.mainCrossing true) ↔ p ∈ x := by
        rw [← e true, s.mem_image_mainCrossing_iff]
      have hmy : old n p ∈ y.image (s.mainCrossing false) ↔ p ∈ y := by
        rw [← e false, s.mem_image_mainCrossing_iff]
      simp only [hmx, hmy] at hd
      split_ifs at hd <;> simp_all
    · rw [← e]
      exact ⟨fun hmem => by rw [s.eq_of_pt_mem hx h h' hi hi' hmem hix]; exact hjy,
        fun hmem => by rw [s.eq_of_pt_mem hy h h' hj hj' hmem hjy]; exact hix⟩
  split_ifs with hxy
  · subst hxy
    have he : countedUnions (old n p₀) s.twistEdge s.twistBase (x.image (s.mainCrossing true))
        (x.image (s.mainCrossing false)) = {s.strip i} :=
      Finset.eq_singleton_iff_unique_mem.2
        ⟨s.strip_mem_countedUnions hx hi hi' hix, fun T hT => (key T hT).1⟩
    rw [he, Finset.sum_singleton, reebTerm, cornerCount]
    have e : (Finset.univ.filter fun j => (old n p₀, j) ∈ s.strip i) = {2} := by
      ext j
      have := congrFun (s.pattern_strip_extra hi hi') j
      simpa [pattern] using this
    rw [e, if_neg (by simp)]
  · exact Finset.sum_eq_zero fun T hT => absurd (key T hT).2 hxy

omit hsmall in
/-- Nothing is counted from an old generator to a copy. -/
theorem countedUnions_old_copy (hy : IsBorderedGenerator p₀ low up y)
    (hy0 : generatorIdem low y = 0) :
    countedUnions (old n p₀) s.twistEdge s.twistBase (x.image (s.mainCrossing false))
      (y.image (s.mainCrossing true)) = ∅ := by
  obtain ⟨j, hj, hj', hjy⟩ := (s.generatorIdem_eq_zero_iff hy).1 hy0
  refine Finset.eq_empty_iff_forall_notMem.2 fun T hT =>
    s.false_of_copy_mem_target h2P hT hj hj'
      (fun k h h' => by simp [(s.pt_mem_image_iff (x := x) (north := false) h h').2])
      fun k h h' => ?_
  rw [(s.pt_mem_image_iff (x := y) (north := true) h h').2]
  exact ⟨fun e => s.eq_of_pt_mem hy h h' hj hj' e.2 hjy, fun e => ⟨rfl, e ▸ hjy⟩⟩

end New

/-! ### The matrix -/

variable (h2P : (p₀, 2) ∈ P) (hsmall : HasSmallFaces p₀ edge P)
  (N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x})
  (hidem : ∀ x, N.idem x = generatorIdem low x.1)
  (hδ : N.δ = typeDMatrix p₀ edge low up P)

include s hidem hδ in
theorem block_old (k l : Fin 4)
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    block N.δ k l x y = if sideIdem k = N.idem x ∧ sideIdem l = N.idem y then
      ∑ S ∈ countedUnions p₀ edge P x.1 y.1, (reebTerm p₀ S).1 k l else 0 := by
  show (N.δ x y).1 k l = _
  rw [hδ, typeDMatrix_eq_sum s.edge_edge s.faceNext_mem_iff, coe_ι_mul_mul_ι_apply,
    coe_sum_apply, hidem, hidem]

include s h2P hidem hδ in
/-- No counted union of the old code has the label `2`. -/
theorem block_old_eq_zero {k l : Fin 4}
    (hkl : (k = 1 ∧ l = 2) ∨ (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 3) ∨ (k = 0 ∧ l = 3)) :
    block N.δ k l = 0 := by
  ext x y
  rw [s.block_old N hidem hδ k l x y, Matrix.zero_apply]
  split_ifs
  · refine Finset.sum_eq_zero fun S hS => ?_
    rw [reebTerm_old h2P hS]
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      split_ifs <;> decide +kernel
  · rfl

include h2P hsmall hidem hδ in
/-- **The matrix of the twisted code is the twisted matrix.** -/
theorem typeDMatrix_twist (u v : TwistGen N.idem) :
    typeDMatrix (old n p₀) s.twistEdge s.twistLow (s.twistUp up) s.twistBase
        (s.generatorMap up u) (s.generatorMap up v) = twistδ N u v := by
  have hB : ∀ k l, _ → block N.δ k l = 0 := fun k l => s.block_old_eq_zero h2P N hidem hδ (k := k)
    (l := l)
  have z12 := hB 1 2 (by decide)
  have z02 := hB 0 2 (by decide)
  have z13 := hB 1 3 (by decide)
  have z03 := hB 0 3 (by decide)
  rw [typeDMatrix_eq_sum s.twistEdge_twistEdge s.faceNext_mem_twistBase,
    s.generatorIdem_generatorMap hidem, s.generatorIdem_generatorMap hidem]
  rcases u with x | x <;> rcases v with y | y
  · -- between old generators
    show TorusAlgebra.ι (N.idem x) * (∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
        (x.1.image (s.mainCrossing false)) (y.1.image (s.mainCrossing false)),
          reebTerm (old n p₀) T) * TorusAlgebra.ι (N.idem y) =
      twistδ N (Sum.inl x) (Sum.inl y)
    rw [s.sum_reebTerm_south h2P hsmall]
    have e : ∀ (k l : Fin 4), (k, l) ≠ (2, 3) →
        (TorusAlgebra.ι (N.idem x) * (∑ S ∈ (countedUnions p₀ edge P x.1 y.1).filter
          (fun S => (p₀, 3) ∉ S), reebTerm p₀ S) * TorusAlgebra.ι (N.idem y)).1 k l =
        block N.δ k l x y := fun k l hkl => by
      rw [s.block_old N hidem hδ, coe_ι_mul_mul_ι_apply, coe_sum_apply]
      refine if_congr Iff.rfl ?_ rfl
      refine Finset.sum_filter_of_ne fun S hS hne h3 => hne ?_
      rw [reebTerm_old h2P hS, if_neg fun h1 => (labels_old h2P hS).2.2 ⟨h1, h3⟩, if_pos h3]
      clear hne
      fin_cases k <;> fin_cases l <;> first
        | rfl
        | exact absurd rfl hkl
    have h23 : (TorusAlgebra.ι (N.idem x) * (∑ S ∈ (countedUnions p₀ edge P x.1 y.1).filter
        (fun S => (p₀, 3) ∉ S), reebTerm p₀ S) * TorusAlgebra.ι (N.idem y)).1 2 3 = 0 := by
      rw [coe_ι_mul_mul_ι_apply, coe_sum_apply, Finset.sum_eq_zero fun S hS => ?_, ite_self]
      obtain ⟨hS, h3⟩ := Finset.mem_filter.1 hS
      rw [reebTerm_old h2P hS, if_neg h3]
      split_ifs <;> decide +kernel
    simp only [twistδ, z12, z02, z13, z03, Matrix.mul_zero, Matrix.zero_mul, ofParts,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.fromBlocks_zero]
    exact TorusAlgebra.ext (e 0 0 (by decide)) (e 1 1 (by decide)) (e 0 1 (by decide))
      ((e 1 2 (by decide)).trans (by rw [z12]; rfl)) h23
      ((e 0 2 (by decide)).trans (by rw [z02]; rfl)) ((e 1 3 (by decide)).trans (by rw [z13]; rfl))
      ((e 0 3 (by decide)).trans (by rw [z03]; rfl))
  · -- nothing arrives at a copy
    show TorusAlgebra.ι (N.idem x) * (∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
        (x.1.image (s.mainCrossing false)) (y.1.1.image (s.mainCrossing true)),
          reebTerm (old n p₀) T) * TorusAlgebra.ι 1 = twistδ N (Sum.inl x) (Sum.inr y)
    rw [s.countedUnions_old_copy h2P y.1.2 ((hidem y.1).symm.trans y.2), Finset.sum_empty,
      mul_zero, zero_mul]
    simp only [twistδ, z12, z02, z13, z03, Matrix.mul_zero, Matrix.zero_mul, ofParts,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.fromBlocks_zero]
    exact TorusAlgebra.zero_def
  · show TorusAlgebra.ι 1 * (∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
        (x.1.1.image (s.mainCrossing true)) (y.1.image (s.mainCrossing false)),
          reebTerm (old n p₀) T) * TorusAlgebra.ι (N.idem y) = twistδ N (Sum.inr x) (Sum.inl y)
    simp only [twistδ, z12, z02, z13, z03, Matrix.mul_zero, Matrix.zero_mul, ofParts,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.fromBlocks_zero, incl_mul_apply]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (N.idem y) with hy | hy
    · -- the strips
      have hnone : block N.δ 2 3 x.1 y = 0 := by
        rw [s.block_old N hidem hδ, if_neg fun h => absurd (h.2.trans hy) (by decide)]
      rw [hnone, s.countedUnions_copy_old h2P x.1.2 y.2 ((hidem x.1).symm.trans x.2)
        ((hidem y).symm.trans hy), hy]
      simp only [incl, Subtype.ext_iff]
      by_cases hxy : x.1.1 = y.1
      · simp only [hxy, if_true]
        decide +kernel
      · simp only [hxy, if_false]
        decide +kernel
    · have hxy : x.1 ≠ y := fun e =>
        one_ne_zero ((hy.symm.trans (congrArg N.idem e.symm)).trans x.2)
      rw [← s.image_mainCrossing_of_idem_eq_one y.2 ((hidem y).symm.trans hy),
        s.ι_mul_sum_reebTerm_north h2P hsmall, hy, s.block_old N hidem hδ, if_pos
          (by rw [hy, x.2]; exact ⟨rfl, rfl⟩), show incl N.idem x y = 0 from if_neg hxy,
        mul_smul_comm, mul_one, smul_mul_assoc]
      have hD : ∑ S ∈ countedUnions p₀ edge P x.1.1 y.1, (reebTerm p₀ S).1 2 3 =
          (((countedUnions p₀ edge P x.1.1 y.1).filter fun S => (p₀, 1) ∉ S).card : ZMod 2) := by
        rw [Finset.natCast_card_filter]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hl := s.label_sum_old h2P hS x.1.2 y.2
        simp only [(hidem x.1).symm.trans x.2, (hidem y).symm.trans hy, if_true, one_ne_zero,
          if_false] at hl
        rw [reebTerm_old h2P hS]
        split_ifs at hl ⊢ <;> first | omega | decide +kernel
      rw [hD, show TorusAlgebra.ι 1 * TorusAlgebra.ι 1 = TorusAlgebra.ι 1 by decide +kernel,
        ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      generalize (((countedUnions p₀ edge P x.1.1 y.1).filter
        fun S => (p₀, 1) ∉ S).card : ZMod 2) = c
      revert c
      decide +kernel
  · -- between copies
    show TorusAlgebra.ι 1 * (∑ T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
        (x.1.1.image (s.mainCrossing true)) (y.1.1.image (s.mainCrossing true)),
          reebTerm (old n p₀) T) * TorusAlgebra.ι 1 = twistδ N (Sum.inr x) (Sum.inr y)
    simp only [twistδ, z12, z02, z13, z03, Matrix.mul_zero, Matrix.zero_mul, ofParts,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.fromBlocks_zero, incl_mul_mul_apply]
    rw [s.ι_mul_sum_reebTerm_north h2P hsmall, s.block_old N hidem hδ, if_pos
      (by rw [x.2, y.2]; exact ⟨rfl, rfl⟩), mul_smul_comm, mul_one, smul_mul_assoc]
    have hD : ∑ S ∈ countedUnions p₀ edge P x.1.1 y.1.1, (reebTerm p₀ S).1 0 0 =
        (((countedUnions p₀ edge P x.1.1 y.1.1).filter fun S => (p₀, 1) ∉ S).card : ZMod 2) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hl := s.label_sum_old h2P hS x.1.2 y.1.2
      simp only [(hidem x.1).symm.trans x.2, (hidem y.1).symm.trans y.2, if_true] at hl
      rw [reebTerm_old h2P hS]
      split_ifs at hl ⊢ <;> first | omega | decide +kernel
    rw [hD, show TorusAlgebra.ι 1 * TorusAlgebra.ι 1 = TorusAlgebra.ι 1 by decide +kernel,
      ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    generalize (((countedUnions p₀ edge P x.1.1 y.1.1).filter
      fun S => (p₀, 1) ∉ S).card : ZMod 2) = c
    revert c
    decide +kernel

include h2P hsmall hidem hδ in
/-- **The structure of the twisted code is the twist** of the structure of the code. -/
theorem isHomotopyEquivalent_twist
    (N' : TypeD {z : Finset (Fin (m + n)) //
      IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up) z})
    (hidem' : ∀ z, N'.idem z = generatorIdem s.twistLow z.1)
    (hδ' : N'.δ = typeDMatrix (old n p₀) s.twistEdge s.twistLow (s.twistUp up) s.twistBase) :
    (twist N).IsHomotopyEquivalent N' :=
  CurveUniqueness.isHomotopyEquivalent_of_renaming
    (Equiv.ofBijective _ (s.generatorMap_bijective (up := up) hidem))
    (fun u => (hidem' _).trans (s.generatorIdem_generatorMap hidem u))
    fun u v => (congrFun (congrFun hδ' _) _).trans
      (s.typeDMatrix_twist h2P hsmall N hidem hδ u v)

end TwistSite

end BorderedFloer.GeometricTwist
