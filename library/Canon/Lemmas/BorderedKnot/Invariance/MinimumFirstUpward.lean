/-
The zigzag of a leftmost minimum with an upward first point.
-/
import Canon.Lemmas.BorderedKnot.Duality.Inverse
import Canon.Lemmas.BorderedKnot.Invariance.Identity
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLowering
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstPair
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstStrict
import Canon.Lemmas.BorderedKnot.Invariance.Transport

/-!
# The zigzag with an upward first point

When the first point is upward the operation with one input returns it or zero.  Where it gives
zero the input has a full turn at the first point, and the element with the exterior generator
there in place of the turn is the term of a morphism to the straight bimodule.  Two such terms
multiply to zero, so the same family is the morphism back and the two bimodules are equivalent.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.zigzagLine`: the zigzag with the states of the line as generators.

## Main results

* `BorderedKnot.zigzagLine_isEquivalentAlong`: it is equivalent to the straight bimodule.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations Duality

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {u : Bool}

/-- The generators of the zigzag are the states of the line. -/
noncomputable def zigzagEquiv (hm : 1 ≤ m) : (zigzagFirst m k S u).Gen ≃ IdemState m k :=
  Equiv.ofBijective (fun p => (zigzagFirst m k S u).right p)
    ⟨fun _ _ h => zigzagFirst_gen_ext h, zigzagFirst_exists_gen hm⟩

/-- The zigzag with the states of the line as its generators. -/
noncomputable abbrev zigzagLine (m k : ℕ) (S : Finset ℕ) (u : Bool) (hm : 1 ≤ m) :
    DAOperations m k S m k S where
  Gen := IdemState m k
  fintype := inferInstance
  left x := x
  right x := x
  maslov _ := 0
  alexander _ := 0
  op x as y :=
    (zigzagFirst m k S u).op ((zigzagEquiv hm).symm x) as ((zigzagEquiv hm).symm y)

/-- The two forms of the zigzag differ by names only. -/
theorem zigzagFirst_isRelabelling (hm : 1 ≤ m) :
    IsRelabelling (zigzagFirst m k S u) (zigzagLine m k S u hm) (zigzagEquiv hm) :=
  ⟨fun p => (zigzagFirst_left_eq_right p).symm, fun _ => rfl, fun _ => (add_zero _).symm,
    fun _ => (add_zero _).symm, fun p as q => by simp [zigzagLine]⟩

/-- The generator of a state. -/
theorem zigzagEquiv_symm_states (hm : 1 ≤ m) (x : IdemState m k) :
    (zigzagFirst m k S u).right ((zigzagEquiv hm).symm x) = x ∧
      (zigzagFirst m k S u).left ((zigzagEquiv hm).symm x) = x := by
  have h : (zigzagFirst m k S u).right ((zigzagEquiv hm).symm x) = x :=
    (zigzagEquiv hm).apply_symm_apply x
  exact ⟨h, (zigzagFirst_left_eq_right _).trans h⟩

/-- The coefficient of an element through a map that keeps coefficients apart. -/
theorem coeff_extend_diag {f : PureElement m k S → SliceAlgebra m k S} {r : PureElement m k S}
    (h : ∀ p, p ≠ r → coeff (f p) r = 0) (v : SliceAlgebra m k S) :
    coeff (extend f v) r = coeff v r * coeff (f r) r := by
  induction v using SliceAlgebra.induction_linear with
  | zero => simp [coeff_eq]
  | add a b ha hb => simp only [coeff_eq, map_add, Finsupp.add_apply, add_mul] at *; rw [ha, hb]
  | single p c =>
    simp only [coeff_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, extend_basisElem,
      toFinsupp_basisElem]
    by_cases hp : p = r
    · subst hp; simp
    · rw [← coeff_eq, h p hp]; simp [Ne.symm hp]

/-- The boundary of a family on one and on two inputs. -/
theorem boundary_short (φ : Family (IdemState m k) m k S m k S) (x y : IdemState m k)
    (a b : PureElement m k S) (h : ∀ x as y, 2 ≤ as.length → φ x as y = 0) :
    boundary φ x [] y = differential (φ x [] y) ∧
      boundary φ x [a] y =
        differential (φ x [a] y) + extend (fun c => φ x [c] y) (differential (basisElem a)) ∧
      boundary φ x [a, b] y = extend (fun c => φ x [c] y) (basisElem a * basisElem b) ∧
      ∀ as, 3 ≤ as.length → boundary φ x as y = 0 := by
  let X : DAOperations m k S m k S :=
    { Gen := IdemState m k
      fintype := inferInstance
      left := id
      right := id
      maslov := 0
      alexander := 0
      op := φ }
  have hrel : ∀ as, X.relation x as y = boundary φ x as y + compose φ φ x as y :=
    fun as => relation_eq X x y as
  refine ⟨?_, ?_, ?_, fun as hl => ?_⟩
  · have e := hrel []
    rw [relation_nil] at e
    simp only [compose, Coefficients.splitSum] at e
    exact (add_right_cancel e).symm
  · have e := hrel [a]
    rw [relation_single] at e
    simp only [compose, Coefficients.splitSum] at e
    exact (add_right_cancel e).symm
  · have e := hrel [a, b]
    have h0 : ∀ z w c d, φ z [c, d] w = 0 := fun z w c d => h z [c, d] w le_rfl
    rw [relation_pair] at e
    simp only [compose, Coefficients.splitSum, X, h0, map_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at e
    have hz : ∀ v : SliceAlgebra m k S,
        extend (fun _ => (0 : SliceAlgebra m k S)) v = 0 := fun v => by
      induction v using SliceAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single p r => simp
    rw [hz, hz, zero_add, zero_add] at e
    exact (add_right_cancel e).symm
  · have e := hrel as
    rw [X.relation_eq_zero_of_long 2 h x as y (by omega) hl] at e
    have hc : compose φ φ x as y = 0 := by
      refine (Duality.splitSum_congr_of_append (f' := fun _ _ => 0) as fun s t hst => ?_).trans
        (Coefficients.splitSum_zero as)
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases le_or_gt 2 s.length with hs | hs
      · rw [h x s z hs, zero_mul]
      · rw [h z t y (by rw [← hst, List.length_append] at hl; omega), mul_zero]
    rw [hc, add_zero] at e
    exact e.symm

section Upward

variable (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (h1 : 1 ∈ S)

/-- The laws of the zigzag on the states of the line. -/
theorem zigzagLine_laws (hu : u = true ↔ 1 ∉ S) (hS : S ⊆ Finset.Icc 1 m) :
    (zigzagLine m k S u hm).IsDABimodule ∧ (zigzagLine m k S u hm).IsGradedBy Sum.swap :=
  ⟨(zigzagFirst_isRelabelling hm).isDABimodule (zigzagFirst_isDABimodule hS hm hu),
    (zigzagFirst_isRelabelling hm).isGradedBy (zigzagFirst_isGradedBy hS hm hu)⟩

/-- The coefficient with which an input is returned. -/
noncomputable def returned (a : PureElement m k S) : ZMod 2 :=
  coeff ((zigzagLine m k S false hm).op a.left [a] a.right) a

/-- The operation with one input. -/
theorem zigzagLine_op_single (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (x y : IdemState m k)
    (a : PureElement m k S) :
    (zigzagLine m k S false hm).op x [a] y =
      if a.left = x ∧ a.right = y then returned hm a • basisElem a else 0 := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine toFinsupp.injective (Finsupp.ext fun b => ?_)
    rw [map_smul, Finsupp.smul_apply, toFinsupp_basisElem, ← coeff_eq]
    by_cases hb : a = b
    · subst hb; simp [returned]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hb), smul_zero]
      by_contra hne
      exact hb (zigzagFirst_single_eq hS hm hu hne).symm
  · by_contra hne
    exact h ((zigzagLine_laws hm hu hS).1.incoming x [a] y hne)

/-- The inputs that are certainly returned. -/
theorem returned_eq_one (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (a : PureElement m k S)
    (h : (a.weight 1 ≤ 1 ∧ 1 ∉ a.gens) ∨ (a.weight 1 = 2 ∧ 1 ∉ a.gens ∧ 0 ∉ a.left.1) ∨
      (a.weight 1 = 0 ∧ 1 ∈ a.gens ∧ 0 ∉ a.left.1)) : returned hm a = 1 := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  have e : (zigzagLine m k S false hm).op a.left [a] a.right = basisElem a :=
    zigzagFirst_single hS hm hu _ _ a (zigzagEquiv_symm_states hm a.left).2.symm
      (zigzagEquiv_symm_states hm a.right).2.symm (h.imp_right (Or.imp_left
        fun ⟨x, y, z⟩ => ⟨x, y, Or.inl z⟩))
  rw [returned, e, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]

/-- A derivative is returned with the coefficient of its element. -/
theorem returned_deriv (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) {a r : PureElement m k S} {j : ℕ}
    (h : PureElement.deriv j a = some r) : returned hm r = returned hm a := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  have hj : j ∈ a.gens := by
    by_contra hj
    simp [PureElement.deriv, hj] at h
  obtain ⟨e1, e2, -⟩ := PureElement.of_deriv_eq_some h
  have hd : coeff (differential (basisElem a)) r = 1 := by
    rw [differential_basisElem, coeff_eq, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i hi hne => ?_) (fun h' => absurd hj h'), h]
    · simp [ofOption]
    · by_contra hne'
      have hi' := eq_some_of_coeff_ne_zero (o := PureElement.deriv i a) (b := r) hne'
      rw [PureElement.deriv, if_pos hi] at hi'
      rw [PureElement.deriv, if_pos hj] at h
      have hg := (PureElement.data_of_ofData hi').2.2.2
      rw [(PureElement.data_of_ofData h).2.2.2] at hg
      have : i ∈ a.gens.erase i := hg ▸ Finset.mem_erase.2 ⟨hne, hi⟩
      simp at this
  have hrel := (zigzagLine_laws hm hu hS).1.structure_eq a.left [a] a.right
  have hnil : ∀ x y, (zigzagLine m k S false hm).op x [] y = 0 := fun x y =>
    zigzagFirst_op_nil hS hm hu _ _
  rw [relation_single, Finset.sum_eq_zero fun z _ => by rw [hnil, zero_mul],
    Finset.sum_eq_zero fun z _ => by rw [hnil, mul_zero], add_zero, add_zero,
    zigzagLine_op_single hm hS h1, if_pos ⟨rfl, rfl⟩] at hrel
  have h0 := congrArg (coeff · r) hrel
  rw [map_smul] at h0
  simp only [coeff_eq, map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.zero_apply, smul_eq_mul] at h0
  rw [← coeff_eq, hd, ← coeff_eq, coeff_extend_diag (r := r) fun p hp => ?_, hd,
    zigzagLine_op_single hm hS h1, if_pos ⟨e1, e2⟩] at h0
  · simp [coeff_eq] at h0
    rw [← ZModModule.sub_eq_add, sub_eq_zero] at h0
    exact h0.symm
  · rw [zigzagLine_op_single hm hS h1]
    split_ifs <;> simp [coeff_eq, Ne.symm hp]

/-- An element that has no lowering or is certainly returned: the correction vanishes. -/
theorem correction_eq_zero (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (a : PureElement m k S)
    (hg : 1 ∉ a.gens) (h : a.weight 1 ≤ 1 ∨ a.weight 1 = 2 ∧ 0 ∉ a.left.1) :
    1 + returned hm a = 0 := by
  rw [returned_eq_one hm hS h1 a (by tauto)]
  exact ZModModule.add_self _

/-- The correction times an element on the left. -/
theorem mul_correction (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (a b : PureElement m k S) :
    basisElem a * ((1 + returned hm b) • lower b) = (1 + returned hm b) • lowerPair a b := by
  by_cases hg : 1 ∈ b.gens
  · rw [lower_eq_zero (Or.inl hg), smul_zero, mul_zero, lowerPair]
    split_ifs
    · rw [lowered, if_neg fun h => h.1 (Finset.mem_union_right _ hg), smul_zero]
    · rw [smul_zero]
  rcases le_or_gt 2 (b.weight 1) with hw | hw
  · rw [mul_def, map_smul, ← mul_def, basisElem_mul_lower h1 hm a b hg hw]
  · rw [correction_eq_zero hm hS h1 b hg (Or.inl (by omega)), zero_smul, zero_smul, mul_zero]

/-- The correction times an element on the right. -/
theorem correction_mul (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (a b : PureElement m k S) :
    ((1 + returned hm a) • lower a) * basisElem b = (1 + returned hm a) • lowerPair a b := by
  by_cases hg : 1 ∈ a.gens
  · rw [lower_eq_zero (Or.inl hg), smul_zero, zero_mul, lowerPair]
    split_ifs
    · rw [lowered, if_neg fun h => h.1 (Finset.mem_union_left _ hg), smul_zero]
    · rw [smul_zero]
  rcases le_or_gt 2 (a.weight 1) with hw | hw
  · rw [mul_def, map_smul, LinearMap.smul_apply, ← mul_def,
      lower_mul_basisElem h1 hm a b hg hw]
  · rw [correction_eq_zero hm hS h1 a hg (Or.inl (by omega)), zero_smul, zero_smul, zero_mul]

/-- The identity and the correction, as a family. -/
noncomputable def correction (x : IdemState m k) (as : List (PureElement m k S))
    (y : IdemState m k) : SliceAlgebra m k S :=
  match as with
  | [] => if x = y then basisElem (PureElement.idem x) else 0
  | [a] => if a.left = x ∧ a.right = y then (1 + returned hm a) • lower a else 0
  | _ => 0

/-- The correction has at most one input. -/
theorem correction_long (x : IdemState m k) (as : List (PureElement m k S)) (y : IdemState m k)
    (h : 2 ≤ as.length) : correction hm x as y = 0 := by
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at h
  · simp at h
  · rfl

/-- A term of the correction: its ends, and an exterior generator at the first point if it has an
input. -/
theorem coeff_correction {x y : IdemState m k} {as : List (PureElement m k S)}
    {b : PureElement m k S} (h : coeff (correction hm x as y) b ≠ 0) :
    b.left = x ∧ b.right = y ∧ (as = [] ∧ b = PureElement.idem x ∧ x = y ∨
      ∃ a, as = [a] ∧ a.left = x ∧ a.right = y ∧ 1 ∉ a.gens ∧ 2 ≤ a.weight 1 ∧
        b.weight = lowerWeight a.weight ∧ b.gens = insert 1 a.gens) := by
  rcases as with _ | ⟨a, _ | ⟨c, r⟩⟩
  · simp only [correction] at h
    split_ifs at h with e
    · obtain rfl := Duality.eq_of_coeff_idem h
      exact ⟨rfl, e, Or.inl ⟨rfl, rfl, e⟩⟩
    · exact absurd rfl h
  · simp only [correction] at h
    split_ifs at h with e
    · rw [coeff_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← coeff_eq] at h
      obtain ⟨hg, hw, e1, e2, e3, e4⟩ := coeff_lowered (right_ne_zero_of_mul h)
      exact ⟨e1.trans e.1, e2.trans e.2, Or.inr ⟨a, rfl, e.1, e.2, hg, hw, e3, e4⟩⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- A term of the operation with two inputs is the lowered product. -/
theorem zigzagLine_pair_term (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) {x y : IdemState m k}
    {a b c : PureElement m k S}
    (h : coeff ((zigzagLine m k S false hm).op x [a, b] y) c ≠ 0) :
    a.left = x ∧ b.right = y ∧ a.right = b.left ∧ 1 ∈ c.gens ∧
      lowerPair a b = basisElem c := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  obtain ⟨hl, hr⟩ := (zigzagLine_laws hm hu hS).1.outgoing x [a, b] y c h
  obtain ⟨c1, c2, c3⟩ := (zigzagLine_laws hm hu hS).1.incoming x [a, b] y
    fun e => h (by rw [e]; rfl)
  obtain ⟨-, -, hT, hG⟩ := zigzagFirst_coeff hS hu h
  obtain ⟨g1, ga, gb⟩ := zigzagFirst_pair_one_mem hS hm hu h
  have hcard := zigzagFirst_card hS hm hu h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left] at hcard hG
  have hgens : c.gens = insert 1 (a.gens ∪ b.gens) := by
    ext t
    rw [Finset.mem_insert, Finset.mem_union]
    have hpos : ∀ {d : PureElement m k S}, t ∈ d.gens → 1 ≤ t := fun {d} h' =>
      (Finset.mem_Icc.1 (Finset.mem_inter.1 (d.gens_subset h')).2).1
    refine ⟨fun h' => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le (hpos h') with e | e
      exacts [Or.inl e.symm, Or.inr ((hG t e).1 h')]
    · rintro (rfl | h')
      · exact g1
      · refine (hG t ?_).2 h'
        rcases h' with h' | h' <;> have := hpos h' <;>
          rcases Nat.eq_or_lt_of_le this with rfl | e <;> first | omega | contradiction
  have hdisj : Disjoint a.gens b.gens := by
    have hc := congrArg Finset.card hgens
    rw [Finset.card_insert_of_notMem (by simp [ga, gb])] at hc
    rw [← Finset.card_union_eq_card_add_card]
    omega
  have hW : ∀ t, 1 ≤ t → c.totalWeight t = a.totalWeight t + b.totalWeight t := fun t ht => by
    have := hT t ht
    simpa [inputWeight] using this
  have hw1 : c.weight 1 + 2 = a.weight 1 + b.weight 1 := by
    simpa [PureElement.totalWeight, g1, ga, gb] using hW 1 le_rfl
  refine ⟨c1, c3, c2.symm, g1, ?_⟩
  rw [lowerPair, if_pos ⟨c2.symm, hdisj⟩, lowered,
    if_pos ⟨by simp [ga, gb], by omega⟩,
    PureElement.ofData_eq (p := c) (hl.trans c1.symm) (hr.trans c3.symm) (funext fun t => ?_) hgens]
  · rfl
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [lowerWeight, c.support 0 (Or.inl rfl), a.support 0 (Or.inl rfl),
      b.support 0 (Or.inl rfl)]
  · by_cases e : t = 1
    · subst e; simp only [lowerWeight, if_true]; omega
    · have := hW t ht
      simp only [PureElement.totalWeight, hgens, Finset.mem_insert, Finset.mem_union, e,
        false_or] at this
      simp only [lowerWeight, if_neg e]
      by_cases ha : t ∈ a.gens
      · have hb := Finset.disjoint_left.1 hdisj ha
        simp [ha, hb] at this
        omega
      · by_cases hb : t ∈ b.gens <;> simp [ha, hb] at this <;> omega

/-- The operation with two inputs is a multiple of the lowered product. -/
theorem exists_zigzagLine_pair (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (x y : IdemState m k)
    (a b : PureElement m k S) :
    ∃ δ : ZMod 2, (zigzagLine m k S false hm).op x [a, b] y = δ • lowerPair a b := by
  by_cases h : (zigzagLine m k S false hm).op x [a, b] y = 0
  · exact ⟨0, by rw [h, zero_smul]⟩
  obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero h
  obtain ⟨-, -, -, -, hL⟩ := zigzagLine_pair_term hm hS h1 hc
  refine ⟨1, ?_⟩
  rw [one_smul, hL]
  refine toFinsupp.injective (Finsupp.ext fun d => ?_)
  rw [toFinsupp_basisElem, ← coeff_eq]
  by_cases hd : d = c
  · subst hd
    rw [Finsupp.single_eq_same]
    exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hc
  · rw [Finsupp.single_eq_of_ne hd]
    by_contra hne
    obtain ⟨-, -, -, -, hL'⟩ := zigzagLine_pair_term hm hS h1 hne
    rw [hL] at hL'
    exact hd (Finsupp.single_left_injective (one_ne_zero (α := ZMod 2))
      (congrArg toFinsupp hL')).symm

/-- Data with a turn at the first point that vanish, while the lowered ones do not. -/
theorem vanishes_of_mul_eq_none {a b : PureElement m k S} (h : PureElement.mul a b = none)
    (hab : a.right = b.left) (hd : Disjoint a.gens b.gens) :
    Vanishes m a.left.1 b.right.1 fun t => a.weight t + b.weight t := by
  have e := PureElement.map_mul a b
  rw [h, SlicePure.mul, if_pos ⟨congrArg Subtype.val hab, hd⟩, SlicePure.keep] at e
  split_ifs at e with hv
  · exact hv
  · exact absurd e (Option.some_ne_none _).symm

/-- A derivative that is not there vanishes. -/
theorem vanishes_of_deriv_eq_none {a : PureElement m k S} {j : ℕ}
    (h : PureElement.deriv j a = none) (hj : j ∈ a.gens) :
    Vanishes m a.left.1 a.right.1 (SlicePure.raise j a.weight) := by
  have e := PureElement.map_deriv j a
  rw [h, SlicePure.deriv, if_pos (show j ∈ a.toPure.gens from hj), SlicePure.keep] at e
  split_ifs at e with hv
  · exact hv
  · exact absurd e (Option.some_ne_none _).symm

/-- The morphism equation with one input. -/
theorem correction_single_eq (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (x y : IdemState m k)
    (a : PureElement m k S) (hl : a.left = x) (hr : a.right = y) :
    differential ((1 + returned hm a) • lower a) +
      extend (fun c => correction hm x [c] y) (differential (basisElem a)) =
        (1 + returned hm a) • basisElem a := by
  subst hl hr
  have hsum : extend (fun c => correction hm a.left [c] a.right) (differential (basisElem a)) =
      ∑ j ∈ a.gens, (match PureElement.deriv j a with
        | some r => (1 + returned hm a) • lower r
        | none => 0) := by
    rw [differential_basisElem, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases hd : PureElement.deriv j a with _ | r
    · exact map_zero _
    · obtain ⟨e1, e2, -⟩ := PureElement.of_deriv_eq_some hd
      rw [ofOption, extend_basisElem]
      show (if _ then _ else _) = _
      rw [if_pos ⟨e1, e2⟩, returned_deriv hm hS h1 hd]
  rw [hsum]
  have hdata : ∀ {j : ℕ} {r : PureElement m k S}, PureElement.deriv j a = some r → j ∈ a.gens →
      lower r = lowered a.left a.right (SlicePure.raise j a.weight) (a.gens.erase j) := by
    intro j r hd hj
    rw [PureElement.deriv, if_pos hj] at hd
    obtain ⟨e1, e2, e3, e4⟩ := PureElement.data_of_ofData hd
    rw [lower, e1, e2, e3, e4]
  by_cases hg : 1 ∈ a.gens
  · rw [lower_eq_zero (Or.inl hg), smul_zero, map_zero, zero_add,
      Finset.sum_eq_single 1 (fun j hj hne => ?_) (fun h => absurd hg h)]
    · rcases hd : PureElement.deriv 1 a with _ | r
      · have hnv : ¬ Vanishes m a.left.1 a.right.1
            (lowerWeight (SlicePure.raise 1 a.weight)) := by
          have e : lowerWeight (SlicePure.raise 1 a.weight) = a.weight := funext fun t => by
            simp only [lowerWeight, SlicePure.raise]; split_ifs <;> omega
          rw [e]; exact a.not_vanishes
        have hp := a.parity 1
        rw [Int.even_iff] at hp
        obtain ⟨hw, h0, -⟩ := full_turn_of_vanishes (by
          rw [Int.even_iff]; simp [SlicePure.raise]; omega)
          (vanishes_of_deriv_eq_none hd hg) hnv
        simp [SlicePure.raise] at hw
        rw [returned_eq_one hm hS h1 a (Or.inr (Or.inr ⟨hw, hg, h0⟩))]
        simp [ZModModule.add_self]
      · show _ • lower r = _
        rw [hdata hd hg, lowered, if_pos ⟨Finset.notMem_erase _ _, by simp [SlicePure.raise]⟩,
          Finset.insert_erase hg, PureElement.ofData_eq (p := a) rfl rfl (funext fun t => ?_) rfl]
        · rfl
        · simp only [lowerWeight, SlicePure.raise]; split_ifs <;> omega
    · rcases hd : PureElement.deriv j a with _ | r
      · rfl
      · show _ • lower r = _
        rw [hdata hd hj, lowered,
          if_neg fun h => h.1 (Finset.mem_erase.2 ⟨Ne.symm hne, hg⟩), smul_zero]
  have hj1 : ∀ j ∈ a.gens, SlicePure.raise j a.weight 1 = a.weight 1 := fun j hj => by
    simp only [SlicePure.raise]
    rw [if_neg fun e => hg (by rw [e]; exact hj), add_zero]
  rcases le_or_gt 2 (a.weight 1) with hw | hw
  · rw [map_smul, differential_lower h1 hm a hg hw, smul_add, Finset.smul_sum, add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero (fun j hj => ?_), add_zero]
    rcases hd : PureElement.deriv j a with _ | r
    · by_cases hL : lowered (S := S) a.left a.right (SlicePure.raise j a.weight)
          (a.gens.erase j) = 0
      · simp [hL]
      obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero hL
      obtain ⟨-, -, e1, e2, e3, -⟩ := coeff_lowered hc
      have hnv := c.not_vanishes
      rw [e1, e2, e3] at hnv
      obtain ⟨hw2, h0, -⟩ := full_turn_of_vanishes (by rw [hj1 j hj]; exact a.parity 1)
        (vanishes_of_deriv_eq_none hd hj) hnv
      rw [correction_eq_zero hm hS h1 a hg (Or.inr ⟨hj1 j hj ▸ hw2, h0⟩)]
      simp
    · show _ + _ • lower r = _
      rw [hdata hd hj]
      exact ZModModule.add_self _
  · rw [correction_eq_zero hm hS h1 a hg (Or.inl (by omega))]
    simp only [zero_smul, map_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ => by cases PureElement.deriv j a <;> rfl

/-- The morphism equation with two inputs. -/
theorem correction_pair_eq (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (x y : IdemState m k)
    (a b : PureElement m k S) (hl : a.left = x) (hab : a.right = b.left) (hr : b.right = y) :
    (zigzagLine m k S false hm).op x [a, b] y +
        extend (fun c => correction hm x [c] y) (basisElem a * basisElem b) +
        (returned hm a • (1 + returned hm b) • lowerPair a b +
          (1 + returned hm a) • lowerPair a b) = 0 := by
  subst hl hr
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  obtain ⟨δ, hδ⟩ := exists_zigzagLine_pair hm hS h1 a.left b.right a b
  by_cases hL : lowerPair a b = (0 : SliceAlgebra m k S)
  · have hext : extend (fun c => correction hm a.left [c] b.right)
        (basisElem a * basisElem b) = 0 := by
      rw [mul_def, mulHom_basisElem]
      rcases hm' : PureElement.mul a b with _ | r
      · exact map_zero _
      · rw [ofOption, extend_basisElem]
        show (if _ then _ else _) = _
        rw [lower_of_mul hm', hL, smul_zero, ite_self]
    rw [hδ, hext, hL]
    simp
  obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero hL
  have hd : a.right = b.left ∧ Disjoint a.gens b.gens := by
    by_contra hn
    exact hL (if_neg hn)
  rw [lowerPair, if_pos hd] at hc
  obtain ⟨hg, hw, -, -, e3, -⟩ := coeff_lowered hc
  rw [Finset.mem_union, not_or] at hg
  rcases hm' : PureElement.mul a b with _ | r
  · have hnv := c.not_vanishes
    obtain ⟨-, -, e1, e2, -, -⟩ := coeff_lowered hc
    rw [e1, e2, e3] at hnv
    have pa := a.parity 1
    have pb := b.parity 1
    rw [Int.even_iff] at pa pb
    rw [hab] at pa
    obtain ⟨hw2, h0a, -⟩ := full_turn_of_vanishes (by rw [Int.even_iff]; push_cast; omega)
      (vanishes_of_mul_eq_none hm' hd.1 hd.2) hnv
    have hz : (zigzagLine m k S false hm).op a.left [a, b] b.right = 0 :=
      zigzagFirst_pair_eq_zero hS hm h1 _ _ a b
        (by rw [(zigzagEquiv_symm_states hm a.left).1]; exact h0a) (le_of_eq hw2)
    have ha0 : 1 + returned hm a = 0 := correction_eq_zero hm hS h1 a hg.1 (by
      rcases le_or_gt (a.weight 1) 1 with h | h
      exacts [Or.inl h, Or.inr ⟨by omega, h0a⟩])
    have hb0 : 1 + returned hm b = 0 := correction_eq_zero hm hS h1 b hg.2 (by
      rcases le_or_gt (b.weight 1) 1 with h | h
      · exact Or.inl h
      refine Or.inr ⟨by omega, fun h0 => h0a ?_⟩
      have g1 := a.min_le 1
      rw [show a.weight 1 = 0 by omega, Nat.cast_zero, abs_nonpos_iff, hab] at g1
      have ea := countFrom_eq_succ_add_ind a.left.1 0
      have eb := countFrom_eq_succ_add_ind b.left.1 0
      rw [countFrom_zero, a.left.card] at ea
      rw [countFrom_zero, b.left.card] at eb
      simp only [Nat.reduceAdd, ind, if_pos h0] at ea eb
      by_contra hn
      rw [if_neg hn] at ea
      omega)
    rw [mul_def, mulHom_basisElem, hm', show (ofOption none : SliceAlgebra m k S) = 0 from rfl,
      map_zero, hz, ha0, hb0]
    simp
  obtain ⟨-, -, e1, e2, e3', e4⟩ := PureElement.of_mul_eq_some hm'
  have hext : extend (fun c => correction hm a.left [c] b.right) (basisElem a * basisElem b) =
      (1 + returned hm r) • lowerPair a b := by
    rw [mul_def, mulHom_basisElem, hm', ofOption, extend_basisElem]
    show (if _ then _ else _) = _
    rw [if_pos ⟨e1, e2⟩, lower_of_mul hm']
  have hgr : 1 ∉ r.gens := by rw [e4]; simp [hg.1, hg.2]
  have hwr : 2 ≤ r.weight 1 := by rw [e3']; exact hw
  have hrel := (zigzagLine_laws hm hu hS).1.structure_eq a.left [a, b] b.right
  have hnil : ∀ x y, (zigzagLine m k S false hm).op x [] y = 0 := fun x y =>
    zigzagFirst_op_nil hS hm hu _ _
  rw [relation_pair, Finset.sum_eq_zero fun z _ => by rw [hnil, zero_mul],
    Finset.sum_eq_zero (f := fun z => _ * (zigzagLine m k S false hm).op z [] b.right)
      fun z _ => by rw [hnil, mul_zero],
    Finset.sum_eq_single a.right (fun z _ hz => by
      rw [zigzagLine_op_single hm hS h1, if_neg fun h => hz h.2.symm, zero_mul]) (by simp),
    zigzagLine_op_single hm hS h1, zigzagLine_op_single hm hS h1, if_pos ⟨rfl, rfl⟩,
    if_pos ⟨hab.symm, rfl⟩, hδ, add_zero, zero_add] at hrel
  have h0 := congrArg (coeff · r) hrel
  have hpair : ∀ z w : PureElement m k S,
      coeff ((zigzagLine m k S false hm).op a.left [z, w] b.right) r = 0 := fun z w => by
    by_contra hne
    exact hgr (zigzagLine_pair_term hm hS h1 hne).2.2.2.1
  have hdl : coeff (differential (lowerPair a b)) r = 1 := by
    rw [← lower_of_mul hm', differential_lower h1 hm r hgr hwr, coeff_eq, map_add,
      Finsupp.add_apply, toFinsupp_basisElem, Finsupp.single_eq_same, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j _ => ?_, add_zero]
    by_contra hne
    exact hgr ((coeff_lowered hne).2.2.2.2.2 ▸ Finset.mem_insert_self _ _)
  simp only [coeff_eq, map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.zero_apply, smul_eq_mul, mul_def, LinearMap.smul_apply] at h0
  rw [← coeff_eq, hdl, ← coeff_eq, coeff_extend_diag (r := r) (fun p _ => hpair p b),
    ← coeff_eq (extend _ (differential (basisElem b))),
    coeff_extend_diag (r := r) (fun p _ => hpair a p), hpair, hpair,
    mulHom_basisElem, hm', ofOption, extend_basisElem, zigzagLine_op_single hm hS h1,
    if_pos ⟨e1, e2⟩, map_smul, Finsupp.smul_apply, toFinsupp_basisElem,
    Finsupp.single_eq_same] at h0
  have halg : ∀ d ea eb er : ZMod 2, d + er + ea * eb = 0 →
      d + (1 + er) + (ea * (1 + eb) + (1 + ea)) = 0 := by decide
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h0
  have hδr : δ + returned hm r + returned hm a * returned hm b = 0 := by
    rw [← h0]; ring
  have f1 := halg δ (returned hm a) (returned hm b) (returned hm r) hδr
  rw [hδ, hext]
  simp only [smul_smul, ← add_smul, f1, zero_smul]

/-- The identity part of the correction on the left. -/
theorem sum_correction_nil_mul (x : IdemState m k) (f : IdemState m k → SliceAlgebra m k S)
    (hf : ∀ p, coeff (f x) p ≠ 0 → p.left = x) :
    ∑ z, correction hm x [] z * f z = f x := by
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [correction, Ne.symm hz]) (by simp)]
  simp only [correction, if_true]
  exact idem_mul_of_left hf

/-- The identity part of the correction on the right. -/
theorem sum_mul_correction_nil (y : IdemState m k) (f : IdemState m k → SliceAlgebra m k S)
    (hf : ∀ p, coeff (f y) p ≠ 0 → p.right = y) :
    ∑ z, f z * correction hm z [] y = f y := by
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [correction, hz]) (by simp)]
  simp only [correction, if_true]
  exact mul_idem_of_right hf

/-- The correction is a morphism between two families with few inputs, the sums of whose
operations with one and with two inputs balance it. -/
theorem correction_closed_of (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S)
    (T T' : Family (IdemState m k) m k S m k S) (t t' : PureElement m k S → ZMod 2)
    (hout : ∀ x as y p, coeff (T x as y) p ≠ 0 → p.left = x ∧ p.right = y)
    (hout' : ∀ x as y p, coeff (T' x as y) p ≠ 0 → p.left = x ∧ p.right = y)
    (hnil : ∀ x y, T x [] y = 0 ∧ T' x [] y = 0)
    (hone : ∀ x a y, T x [a] y = (if a.left = x ∧ a.right = y then t a • basisElem a else 0) ∧
      T' x [a] y = if a.left = x ∧ a.right = y then t' a • basisElem a else 0)
    (hsum : ∀ a, 1 + returned hm a + t a + t' a = 0)
    (htwo : ∀ x a b y, a.left = x → a.right = b.left → b.right = y →
      extend (fun c => correction hm x [c] y) (basisElem a * basisElem b) +
        (T x [a, b] y + T' x [a, b] y) + (t a • (1 + returned hm b) • lowerPair a b +
          t' b • (1 + returned hm a) • lowerPair a b) = 0)
    (hmany : ∀ x u z v y, 3 ≤ u.length + v.length →
      T x u z * correction hm z v y = 0 ∧ correction hm x u z * T' z v y = 0)
    (x y : IdemState m k) (as : List (PureElement m k S)) (hw : Composable x as y) :
    boundary (correction hm) x as y +
      (compose T (correction hm) x as y + compose (correction hm) T' x as y) = 0 := by
  have hl : ∀ (x y : IdemState m k) as, ∑ z, correction hm x [] z * T' z as y = T' x as y :=
    fun x y as => sum_correction_nil_mul hm x (fun z => T' z as y) fun p hp => (hout' x as y p hp).1
  have hr : ∀ (x y : IdemState m k) as, ∑ z, T x as z * correction hm z [] y = T x as y :=
    fun x y as => sum_mul_correction_nil hm y (fun z => T x as z) fun p hp => (hout x as y p hp).2
  have n1 : ∀ x y, T x [] y = 0 := fun x y => (hnil x y).1
  have n2 : ∀ x y, T' x [] y = 0 := fun x y => (hnil x y).2
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · obtain ⟨e, -⟩ := boundary_short (correction hm) x y (PureElement.idem x) (PureElement.idem x)
      (correction_long hm)
    have hd : differential (correction (S := S) hm x [] y) = 0 := by
      simp only [correction]
      split_ifs
      exacts [differential_idem x, map_zero _]
    rw [e, hd, zero_add]
    simp only [compose, Coefficients.splitSum, n1, n2, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  · obtain ⟨-, e, -, -⟩ := boundary_short (correction hm) x y a a (correction_long hm)
    obtain ⟨hxl, (hyr : a.right = y)⟩ := hw
    have hK : correction hm x [a] y = (1 + returned hm a) • lower a := if_pos ⟨hxl, hyr⟩
    simp only [compose, Coefficients.splitSum, n1, n2, hl, hr, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, e, hK,
      correction_single_eq hm hS h1 x y a hxl hyr, (hone x a y).1, (hone x a y).2,
      ← add_assoc]
    rw [if_pos ⟨hxl, hyr⟩, if_pos ⟨hxl, hyr⟩, ← add_smul, ← add_smul, hsum a, zero_smul]
  · obtain ⟨-, -, e, -⟩ := boundary_short (correction hm) x y a b (correction_long hm)
    obtain ⟨hxl, hab, hyr⟩ := hw
    have hz : ∀ x y : IdemState m k, correction hm x [a, b] y = 0 := fun _ _ => rfl
    have hsumz : ∀ (φ ψ : Family (IdemState m k) m k S m k S),
        (∀ z, z ≠ a.right → φ x [a] z = 0) →
          ∑ z, φ x [a] z * ψ z [b] y = φ x [a] a.right * ψ a.right [b] y := fun φ ψ hφ =>
      Finset.sum_eq_single a.right (fun z _ hne => by rw [hφ z hne, zero_mul]) (by simp)
    have hTK : ∀ z, z ≠ a.right → correction hm x [a] z = 0 := fun z hne =>
      if_neg fun h => hne h.2.symm
    have hT : ∀ z, z ≠ a.right → T x [a] z = 0 := fun z hne => by
      rw [(hone x a z).1, if_neg fun h => hne h.2.symm]
    have hpush : ∀ (c : ZMod 2) (u v : SliceAlgebra m k S),
        (c • u) * v = c • (u * v) ∧ u * (c • v) = c • (u * v) := fun c u v =>
      ⟨by simp [mul_def], by simp [mul_def]⟩
    have f := htwo x a b y hxl hab.symm hyr
    have h1' : T x [a] a.right * correction hm a.right [b] y =
        t a • (1 + returned hm b) • lowerPair a b := by
      rw [(hone x a a.right).1, if_pos ⟨hxl, rfl⟩, show correction hm a.right [b] y = _ from
        if_pos ⟨hab, hyr⟩, (hpush _ _ _).1, mul_correction hm hS h1 a b]
    have h2' : correction hm x [a] a.right * T' a.right [b] y =
        t' b • (1 + returned hm a) • lowerPair a b := by
      rw [(hone a.right b y).2, if_pos ⟨hab, hyr⟩, show correction hm x [a] a.right = _ from
        if_pos ⟨hxl, rfl⟩, (hpush _ _ _).2, correction_mul hm hS h1 a b]
    simp only [compose, Coefficients.splitSum, n1, n2, hz, hl, hr, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, e, hsumz _ _ hTK, hsumz _ _ hT, h1', h2']
    rw [← f]
    abel
  · obtain ⟨-, -, -, hb⟩ := boundary_short (correction hm) x y a b (correction_long hm)
    have hlen : 3 ≤ (a :: b :: c :: r).length := by simp
    have hsplit : ∀ {u v : List (PureElement m k S)}, u ++ v = a :: b :: c :: r →
        3 ≤ u.length + v.length := fun {u v} h => by
      rw [← List.length_append, h]; simp
    have hzero : ∀ φ ψ : Family (IdemState m k) m k S m k S,
        (∀ u v, 3 ≤ u.length + v.length → ∀ z, φ x u z * ψ z v y = 0) →
          compose φ ψ x (a :: b :: c :: r) y = 0 := fun φ ψ h =>
      (Duality.splitSum_congr_of_append (f' := fun _ _ => 0) _ fun u v huv =>
        Finset.sum_eq_zero fun z _ => h u v (hsplit huv) z).trans (Coefficients.splitSum_zero _)
    rw [hb _ hlen, hzero _ _ fun u v h z => (hmany x u z v y h).1,
      hzero _ _ fun u v h z => (hmany x u z v y h).2, add_zero, add_zero]

/-- Products of a term of the correction and one with two inputs of the zigzag vanish, as do
products with more inputs. -/
theorem correction_mul_long (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S)
    (u v : List (PureElement m k S)) (x z y : IdemState m k) (huv : 3 ≤ u.length + v.length) :
    (zigzagLine m k S false hm).op x u z * correction hm z v y = 0 ∧
      correction hm x v z * (zigzagLine m k S false hm).op z u y = 0 := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  rcases le_or_gt 2 v.length with h | h
  · rw [correction_long hm z v y h, correction_long hm x v z h, mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  rcases le_or_gt 3 u.length with h3 | h3
  · have e3 : ∀ x y, (zigzagLine m k S false hm).op x u y = 0 := fun x y =>
      zigzagFirst_op_long hS hm hu _ _ _ (Or.inl h3)
    rw [e3, e3, mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 (show v.length = 1 by omega)
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (show u.length = 2 by omega)
  have hg2 : ∀ x y b, coeff ((zigzagLine m k S false hm).op x [p, q] y) b ≠ 0 →
      1 ∈ b.gens := fun x y b hb => (zigzagLine_pair_term hm hS h1 hb).2.2.2.1
  have hg1 : ∀ x y b, coeff (correction hm x [d] y) b ≠ 0 → 1 ∈ b.gens := by
    intro x y b hb
    obtain ⟨-, -, ⟨e, -⟩ | ⟨a, -, -, -, -, -, -, e⟩⟩ := coeff_correction hm hb
    · simp at e
    · rw [e]; exact Finset.mem_insert_self _ _
  have key : ∀ v w : SliceAlgebra m k S, (∀ b, coeff v b ≠ 0 → 1 ∈ b.gens) →
      (∀ b, coeff w b ≠ 0 → 1 ∈ b.gens) → v * w = 0 := by
    intro v w hv hw
    by_contra hne
    obtain ⟨b, hb⟩ := DAOperations.exists_coeff_ne_zero hne
    obtain ⟨v', w', h', h'', hmul⟩ := exists_mul_of_coeff_ne_zero hb
    exact Finset.disjoint_left.1 (PureElement.of_mul_eq_some hmul).2.1 (hv v' h') (hw w' h'')
  exact ⟨key _ _ (hg2 x z) (hg1 z y), key _ _ (hg1 x z) (hg2 z y)⟩

/-- Products of a term of the correction and one of the straight bimodule have at most two
inputs. -/
theorem straight_mul_long (u v : List (PureElement m k S)) (x z y : IdemState m k)
    (huv : 3 ≤ u.length + v.length) :
    (straight m k S).op x u z * correction hm z v y = 0 ∧
      correction hm x v z * (straight m k S).op z u y = 0 := by
  rcases le_or_gt 2 v.length with h | h
  · rw [correction_long hm z v y h, correction_long hm x v z h, mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  · rw [straight_op_of_length (by omega), straight_op_of_length (by omega), mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩

/-- The correction is a morphism to the straight bimodule. -/
theorem correction_closed (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) (x y : IdemState m k)
    (as : List (PureElement m k S)) (hw : Composable x as y) :
    boundary (correction hm) x as y +
        (compose (zigzagLine m k S false hm).op (correction hm) x as y +
          compose (correction hm) (straight m k S).op x as y) = 0 := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  have hZ := (zigzagLine_laws (k := k) hm hu hS).1
  have hQ := straight_isDABimodule (m := m) (k := k) (S := S)
  have hnil : ∀ x y, (zigzagLine m k S false hm).op x [] y = 0 := fun x y =>
    zigzagFirst_op_nil hS hm hu _ _
  have hQ1 : ∀ (x : IdemState m k) (a : PureElement m k S) (y : IdemState m k),
      (straight m k S).op x [a] y =
        if a.left = x ∧ a.right = y then (1 : ZMod 2) • basisElem a else 0 := fun x a y => by
    rw [straight_op_single, one_smul]
  have hQ2 : ∀ (z w : IdemState m k) (a b : PureElement m k S),
      (straight m k S).op z [a, b] w = 0 := fun _ _ _ _ => rfl
  have hε : ∀ e : ZMod 2, 1 + e + e + 1 = 0 := by decide
  refine correction_closed_of hm hS h1 _ _ (returned hm) (fun _ => 1) hZ.outgoing hQ.outgoing
    (fun x y => ⟨hnil x y, rfl⟩) (fun x a y => ⟨zigzagLine_op_single hm hS h1 x y a, hQ1 x a y⟩)
    (fun a => hε _) (fun x a b y h h' h'' => ?_)
    (fun x u z v y h => ⟨(correction_mul_long hm hS h1 u v x z y h).1,
      (straight_mul_long hm v u x z y (by omega)).2⟩) x y as hw
  rw [hQ2, one_smul, add_zero, ← correction_pair_eq hm hS h1 x y a b h h' h'']
  abel

/-- The correction is its own inverse. -/
theorem correction_compose_self (h1 : 1 ∈ S) (x y : IdemState m k)
    (as : List (PureElement m k S)) :
    compose (correction hm) (correction hm) x as y =
      if as = [] ∧ x = y then basisElem (PureElement.idem x) else 0 := by
  have hout : ∀ (x y : IdemState m k) as p, coeff (correction hm x as y) p ≠ 0 →
      p.left = x ∧ p.right = y := fun x y as p hp =>
    ⟨(coeff_correction (S := S) hm hp).1, (coeff_correction (S := S) hm hp).2.1⟩
  have h1' : ∀ (x y : IdemState m k) (as : List (PureElement m k S)),
      ∑ z, correction hm x [] z * correction hm z as y = correction hm x as y := fun x y as =>
    sum_correction_nil_mul hm x _ fun p hp => (hout x y as p hp).1
  have h2' : ∀ (x y : IdemState m k) (as : List (PureElement m k S)),
      ∑ z, correction hm x as z * correction hm z [] y = correction hm x as y := fun x y as =>
    sum_mul_correction_nil hm y _ fun p hp => (hout x y as p hp).2
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp only [compose, Coefficients.splitSum, h1']
    simp [correction]
  · simp only [compose, Coefficients.splitSum, h1', h2', ZModModule.add_self]
    simp
  rw [if_neg (by simp)]
  refine (Duality.splitSum_congr_of_append (f' := fun _ _ => 0) _ fun u v huv => ?_).trans
    (Coefficients.splitSum_zero _)
  refine Finset.sum_eq_zero fun z _ => ?_
  rcases le_or_gt 2 u.length with hu | hu
  · rw [correction_long hm x u z hu, zero_mul]
  rcases le_or_gt 2 v.length with hv | hv
  · rw [correction_long hm z v y hv, mul_zero]
  have hlen := congrArg List.length huv
  simp only [List.length_append, List.length_cons] at hlen
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (show u.length = 1 by omega)
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (show v.length = 1 by omega)
  simp only [correction]
  split_ifs <;> simp [mul_def, map_smul]
  simp [← mul_def, lower_mul_lower h1 hm]

/-- The zigzag with an upward first point is equivalent to the straight bimodule. -/
theorem zigzagLine_isEquivalentAlong (hS : S ⊆ Finset.Icc 1 m) (h1 : 1 ∈ S) :
    IsEquivalentAlong Sum.swap (zigzagLine m k S false hm) (straight m k S) := by
  have hu : (false = true) ↔ 1 ∉ S := by simp [h1]
  have hZ := (zigzagLine_laws (k := k) hm hu hS).1
  set P := zigzagLine m k S false hm
  set Q := straight m k S
  have hbal : ∀ {as : List (PureElement m k S)} {b : PureElement m k S},
      (∀ t, 1 ≤ t → b.totalWeight t = inputWeight as t) →
      ∀ p ∈ boundaryPoints m m, (0 : ℚ) + arcWeight S S Sum.swap (Sum.elim 0 (inputWeight as)) p =
        0 + arcWeight S S Sum.swap (Sum.elim b.totalWeight 0) p := fun {as b} h p hp => by
    rcases p with t | t <;>
      simp only [boundaryPoints, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_Icc] at hp <;>
      simp [arcWeight, h t hp.1]
  -- the weights and the degree of a term of the correction
  have hK : ∀ {x y : IdemState m k} {as : List (PureElement m k S)} {b : PureElement m k S},
      coeff (correction hm x as y) b ≠ 0 → b.left = x ∧ b.right = y ∧
        (∀ t, 1 ≤ t → b.totalWeight t = inputWeight as t) ∧
          b.maslov = wordDegree as ∧ IsWord x as y := by
    intro x y as b hb
    obtain ⟨e1, e2, ⟨rfl, rfl, e⟩ | ⟨a, rfl, a1, a2, hg, hw, hW, hG⟩⟩ := coeff_correction hm hb
    · obtain ⟨hM, -, hT⟩ := PureElement.idem_gradings (S := S) x
      exact ⟨e1, e2, fun t _ => by simp [inputWeight, hT], by simp [wordDegree, hM],
        e, fun a ha => absurd ha List.not_mem_nil⟩
    have hT : ∀ t, b.totalWeight t = a.totalWeight t := fun t => by
      simp only [PureElement.totalWeight, hW, hG, lowerWeight, Finset.mem_insert]
      by_cases ht : t = 1
      · subst ht; simp [hg]; omega
      · simp [ht]
    refine ⟨e1, e2, fun t _ => by simp [inputWeight, hT], ?_, ⟨a1, a2⟩, fun c hc => ?_⟩
    · simp only [wordDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil, PureElement.maslov, hT, hG,
        Finset.card_insert_of_notMem hg]
      push_cast
      ring
    · rw [List.mem_singleton.1 hc]
      have h2 : a.totalWeight 1 ≤ a.size :=
        Finset.single_le_sum (f := fun t => a.totalWeight t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
      have : a.weight 1 ≤ a.totalWeight 1 := Nat.le_add_right _ _
      omega
  have hne : ∀ {v : SliceAlgebra m k S}, v ≠ 0 → ∃ b, coeff v b ≠ 0 := fun h =>
    DAOperations.exists_coeff_ne_zero h
  refine isEquivalentAlong_of_inverse (gr := fun _ _ => 0) (φ := correction hm)
    (ψ := correction hm) hZ straight_isDABimodule (isOrientedMatching_swap m S)
    (fun _ _ _ => rfl) (fun x => by rcases x with x | x <;> simp [coneOf, P, Q]) ?_
    (fun x as y h => (hne h).elim fun b hb => (hK hb).2.2.2.2)
    (fun x as y h => (hne h).elim fun b hb => (hK hb).2.2.2.2) ?_ ?_ ?_ ?_
  · rintro (x | x) as (y | y) b hb
    · exact ⟨(hZ.outgoing x as y b hb).1, (hZ.outgoing x as y b hb).2, by
        have := hZ.maslov_op x as y b hb
        simp only [coneOf, Sum.elim_inl, wordDegree, P] at this ⊢
        linarith, hbal (zigzagFirst_coeff hS hu hb).2.2.1⟩
    · exact absurd rfl hb
    · exact absurd rfl hb
    · obtain ⟨rfl, e1, e2⟩ := straight_coeff hb
      exact ⟨e1, e2, by simp [coneOf, wordDegree, Q],
        hbal fun t _ => by simp [inputWeight]⟩
  · intro x as y b hb
    obtain ⟨e1, e2, e3, e4, -⟩ := hK hb
    exact ⟨e1, e2, by simp [coneOf, e4, P, Q], hbal e3⟩
  · intro x as y b hb
    obtain ⟨e1, e2, e3, e4, -⟩ := hK hb
    exact ⟨e1, e2, by simp [coneOf, e4, P, Q], hbal e3⟩
  · intro x as y hw
    show boundary _ _ as _ + (compose _ _ _ as _ + compose _ _ _ as _) = 0
    refine (congrArg (_ + ·) (congr_arg₂ (· + ·) (compose_coneOf _ _ _ _ as)
      (compose_coneOf _ _ _ _ as))).trans ?_
    have := correction_closed hm hS h1 x y as hw.1
    simp [boundary, evalAt, coneOf, crossFamily]
    exact this
  · funext x as y
    simp only [Pi.add_apply, compose_coneOf, unitFamily]
    rcases x with x | x <;> rcases y with y | y
    case inl.inl =>
      have := correction_compose_self hm h1 x y as
      simp [coneOf, crossFamily, backFamily]
      exact this
    case inr.inr =>
      have := correction_compose_self hm h1 x y as
      simp [coneOf, crossFamily, backFamily]
      exact this
    all_goals simp [coneOf, crossFamily, backFamily]

end Upward

/-- With an upward first point the zigzag is, up to names, equivalent to the straight
bimodule. -/
theorem exists_zigzagFirst_equivalent_straight (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m)
    (h1 : 1 ∈ S) :
    ∃ P, (zigzagFirst m k S false).IsRelabelledTo P ∧
      IsEquivalentAlong Sum.swap P (straight m k S) :=
  ⟨_, ⟨_, zigzagFirst_isRelabelling hm⟩, zigzagLine_isEquivalentAlong hm hS h1⟩

end BorderedKnot
