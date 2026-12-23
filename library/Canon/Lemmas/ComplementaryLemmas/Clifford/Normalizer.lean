import Canon.Lemmas.ComplementaryLemmas.Clifford.Lipschitz
import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Elements that normalise a space of vectors

An element `x` of a ring normalises a subset `V` if `x V = V x`. This file shows how the condition
behaves under inverses and products of rings, that `a + b u w` normalises the vectors for vectors
`u`, `w` and central `a`, `b`, and that the even normalising units of a Clifford algebra are the
even elements of the Lipschitz group.
-/

open CliffordAlgebra QuadraticMap

namespace ComplementaryLemmas.Clifford

section Ring

variable {C : Type*} [Ring C]

/-- The condition `x V = V x`. -/
def Normalizes (V : Set C) (x : C) : Prop :=
  (∀ v ∈ V, ∃ w ∈ V, x * v = w * x) ∧ ∀ w ∈ V, ∃ v ∈ V, x * v = w * x

/-- The unit normalises `V`. -/
theorem Normalizes.one (V : Set C) : Normalizes V 1 :=
  ⟨fun v hv => ⟨v, hv, by rw [one_mul, mul_one]⟩, fun v hv => ⟨v, hv, by rw [one_mul, mul_one]⟩⟩

/-- If `x` and `y` normalise `V`, then so does `x y`. -/
theorem Normalizes.mul {V : Set C} {x y : C} (hx : Normalizes V x) (hy : Normalizes V y) :
    Normalizes V (x * y) := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, hyw⟩ := hy.1 v hv
    obtain ⟨u, hu, hxu⟩ := hx.1 w hw
    exact ⟨u, hu, by rw [mul_assoc, hyw, ← mul_assoc, hxu, mul_assoc]⟩
  · obtain ⟨u, hu, hxu⟩ := hx.2 w hw
    obtain ⟨v, hv, hyv⟩ := hy.2 u hu
    exact ⟨v, hv, by rw [mul_assoc, hyv, ← mul_assoc, hxu, mul_assoc]⟩

/-- If `x` normalises `V`, then so does its inverse. -/
theorem Normalizes.of_mul_eq_one {V : Set C} {x y : C} (hx : Normalizes V x) (h : x * y = 1)
    (h' : y * x = 1) : Normalizes V y := by
  have key : ∀ {v w : C}, x * v = w * x → y * w = v * y := fun {v w} hvw => by
    rw [← mul_one (y * w), ← h, ← mul_assoc, mul_assoc y w, ← hvw, ← mul_assoc, h', one_mul]
  exact ⟨fun v hv => (hx.2 v hv).imp fun w hw => ⟨hw.1, key hw.2⟩,
    fun w hw => (hx.1 w hw).imp fun v hv => ⟨hv.1, key hv.2⟩⟩

/-- Let `V` be an additive group of elements with central squares, closed under multiplication with
the central elements `Z` in which these squares lie. If `a + u w b` and `c + u w d` are inverse to
each other, `u`, `w` in `V` and `a`, `b`, `c`, `d` in `Z`, then `v ↦ (a + u w b) v (c + u w d)`
maps `V` to itself. -/
theorem mul_mul_mem {V : AddSubgroup C} {Z : Subring C} (hZ : ∀ z ∈ Z, ∀ x, z * x = x * z)
    (hZV : ∀ z ∈ Z, ∀ v ∈ V, z * v ∈ V) (hV : ∀ v ∈ V, v * v ∈ Z) {u w v a b c d : C} (hu : u ∈ V)
    (hw : w ∈ V) (hv : v ∈ V) (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z)
    (h : (a + u * w * b) * (c + u * w * d) = 1) : (a + u * w * b) * v * (c + u * w * d) ∈ V := by
  have hp : ∀ x ∈ V, ∀ y ∈ V, x * y + y * x ∈ Z := fun x hx y hy => by
    have h1 : x * y + y * x = (x + y) * (x + y) - x * x - y * y := by noncomm_ring
    rw [h1]
    exact sub_mem (sub_mem (hV _ (add_mem hx hy)) (hV _ hx)) (hV _ hy)
  have hu' : u * w * u ∈ V := by
    have h1 : u * w * u = u * (w * u + u * w) - u * u * w := by noncomm_ring
    rw [h1, ← hZ _ (hp w hw u hu)]
    exact sub_mem (hZV _ (hp w hw u hu) u hu) (hZV _ (hV u hu) w hw)
  have hw' : u * w * w ∈ V := by
    rw [mul_assoc, ← hZ _ (hV w hw)]
    exact hZV _ (hV w hw) u hu
  obtain ⟨k, hk, hJk, hvk⟩ : ∃ k ∈ V, u * w * k ∈ V ∧ v * (u * w) = u * w * v - k := by
    refine ⟨(w * v + v * w) * u - (u * v + v * u) * w, sub_mem (hZV _ (hp w hw v hv) u hu)
      (hZV _ (hp u hu v hv) w hw), ?_, ?_⟩
    · rw [mul_sub, ← mul_assoc (u * w), ← mul_assoc (u * w), ← hZ _ (hp w hw v hv),
        ← hZ _ (hp u hu v hv), mul_assoc _ _ u, mul_assoc _ _ w]
      exact sub_mem (hZV _ (hp w hw v hv) _ hu') (hZV _ (hp u hu v hv) _ hw')
    · rw [hZ _ (hp w hw v hv)]
      noncomm_ring
  have h1 : v * (c + u * w * d) = (c + u * w * d) * v - d * k := by
    rw [mul_add, ← hZ c hc, ← mul_assoc, hvk, add_mul, mul_assoc (u * w) d, hZ d hd v, sub_mul,
      hZ d hd k, mul_assoc (u * w), add_sub_assoc]
  have h2 : (a + u * w * b) * v * (c + u * w * d) = v - (a * (d * k) + b * (d * (u * w * k))) := by
    rw [mul_assoc, h1, mul_sub, ← mul_assoc, h, one_mul, add_mul, mul_assoc (u * w), ← mul_assoc b,
      ← mul_assoc (u * w), ← hZ (b * d) (mul_mem hb hd), mul_assoc (b * d), mul_assoc b]
  rw [h2]
  exact sub_mem hv (add_mem (hZV a ha _ (hZV d hd k hk)) (hZV b hb _ (hZV d hd _ hJk)))

/-- In the situation of `mul_mul_mem`, the element `a + u w b` normalises `V`. -/
theorem normalizes_add_mul {V : AddSubgroup C} {Z : Subring C}
    (hZ : ∀ z ∈ Z, ∀ x, z * x = x * z) (hZV : ∀ z ∈ Z, ∀ v ∈ V, z * v ∈ V)
    (hV : ∀ v ∈ V, v * v ∈ Z) {u w a b c d : C} (hu : u ∈ V) (hw : w ∈ V) (ha : a ∈ Z) (hb : b ∈ Z)
    (hc : c ∈ Z) (hd : d ∈ Z) (h : (a + u * w * b) * (c + u * w * d) = 1)
    (h' : (c + u * w * d) * (a + u * w * b) = 1) : Normalizes (V : Set C) (a + u * w * b) :=
  ⟨fun _ hv => ⟨_, mul_mul_mem hZ hZV hV hu hw hv ha hb hc hd h, by rw [mul_assoc _ _ (a + _), h',
      mul_one]⟩,
    fun _ hv => ⟨_, mul_mul_mem hZ hZV hV hu hw hv hc hd ha hb h', by rw [← mul_assoc, ← mul_assoc,
      h, one_mul]⟩⟩

/-- Let `φ : C → ∏ Nᵢ` be an injective homomorphism that identifies `V ⊆ C` with `∏ Vᵢ`. Then `x`
normalises `V` if and only if each component of `φ(x)` normalises `Vᵢ`. -/
theorem normalizes_iff_forall {I : Type*} {N : I → Type*} [∀ i, Ring (N i)] {φ : C →+* ∀ i, N i}
    (hφ : Function.Injective φ) {V : Set C} {V' : ∀ i, Set (N i)} (h0 : ∀ i, 0 ∈ V' i)
    (hV : ∀ v, v ∈ V ↔ ∀ i, φ v i ∈ V' i) (hs : ∀ y, (∀ i, y i ∈ V' i) → ∃ v, φ v = y) (x : C) :
    Normalizes V x ↔ ∀ i, Normalizes (V' i) (φ x i) := by
  classical
  have hs' : ∀ i, ∀ y ∈ V' i, ∃ v ∈ V, φ v i = y := fun i y hy => by
    obtain ⟨v, hv⟩ := hs (Pi.single i y) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj]
        exact h0 j
    refine ⟨v, (hV v).2 fun j => ?_, by rw [hv, Pi.single_eq_same]⟩
    rw [hv]
    rcases eq_or_ne j i with rfl | hj
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      exact h0 j
  have hs2 : ∀ y, (∀ i, y i ∈ V' i) → ∃ v ∈ V, φ v = y := fun y hy => by
    obtain ⟨v, rfl⟩ := hs y hy
    exact ⟨v, (hV v).2 hy, rfl⟩
  refine ⟨fun h i => ⟨fun y hy => ?_, fun y hy => ?_⟩, fun h => ⟨fun v hv => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := hs' i y hy
    obtain ⟨w, hw, hvw⟩ := h.1 v hv
    exact ⟨φ w i, (hV w).1 hw i, by rw [← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, hvw, map_mul]⟩
  · obtain ⟨w, hw, rfl⟩ := hs' i y hy
    obtain ⟨v, hv, hvw⟩ := h.2 w hw
    exact ⟨φ v i, (hV v).1 hv i, by rw [← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, hvw, map_mul]⟩
  · choose y hy hvy using fun i => (h i).1 (φ v i) ((hV v).1 hv i)
    obtain ⟨w, hw, rfl⟩ := hs2 y hy
    exact ⟨w, hw, hφ (funext fun i => by rw [map_mul, map_mul]; exact hvy i)⟩
  · choose y hy hvy using fun i => (h i).2 (φ w i) ((hV w).1 hw i)
    obtain ⟨v, hv, rfl⟩ := hs2 y hy
    exact ⟨v, hv, hφ (funext fun i => by rw [map_mul, map_mul]; exact hvy i)⟩

/-- An element of a product of two rings normalises `V × W` if and only if its components normalise
`V` and `W`. -/
theorem normalizes_prod_iff {D : Type*} [Ring D] {V : Set C} {W : Set D} (hV : 0 ∈ V) (hW : 0 ∈ W)
    (x : C × D) : Normalizes (V ×ˢ W) x ↔ Normalizes V x.1 ∧ Normalizes W x.2 := by
  refine ⟨fun h => ⟨⟨fun v hv => ?_, fun w hw => ?_⟩, fun v hv => ?_, fun w hw => ?_⟩,
    fun h => ⟨fun v hv => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨w, hw, h⟩ := h.1 (v, 0) ⟨hv, hW⟩
    exact ⟨w.1, hw.1, congrArg Prod.fst h⟩
  · obtain ⟨v, hv, h⟩ := h.2 (w, 0) ⟨hw, hW⟩
    exact ⟨v.1, hv.1, congrArg Prod.fst h⟩
  · obtain ⟨w, hw, h⟩ := h.1 (0, v) ⟨hV, hv⟩
    exact ⟨w.2, hw.2, congrArg Prod.snd h⟩
  · obtain ⟨v, hv, h⟩ := h.2 (0, w) ⟨hV, hw⟩
    exact ⟨v.2, hv.2, congrArg Prod.snd h⟩
  · obtain ⟨w, hw, h1⟩ := h.1.1 v.1 hv.1
    obtain ⟨w', hw', h2⟩ := h.2.1 v.2 hv.2
    exact ⟨(w, w'), ⟨hw, hw'⟩, Prod.ext h1 h2⟩
  · obtain ⟨v, hv, h1⟩ := h.1.2 w.1 hw.1
    obtain ⟨v', hv', h2⟩ := h.2.2 w.2 hw.2
    exact ⟨(v, v'), ⟨hv, hv'⟩, Prod.ext h1 h2⟩

end Ring

section Lipschitz

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- An element of the Clifford algebra is even if and only if the grading involution fixes it. -/
theorem mem_even_iff {x : CliffordAlgebra Q} : x ∈ CliffordAlgebra.even Q ↔ involute x = x := by
  refine ⟨involute_eq_of_mem_even, fun h => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1
    ((evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1)
  rw [map_add, involute_eq_of_mem_even hy, involute_eq_of_mem_odd hz, add_right_inj,
    neg_eq_iff_add_eq_zero, ← two_smul K] at h
  rw [(smul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2), add_zero]
  exact hy

/-- The even elements of the Lipschitz group of a nondegenerate quadratic form are the even units
that normalise the space of vectors. -/
theorem exists_lipschitzGroup_iff [FiniteDimensional K V] [Nontrivial V]
    (hQ : (associated (R := K) Q).SeparatingLeft) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) :
    (∃ u ∈ lipschitzGroup Q, (u : CliffordAlgebra Q) = x) ↔
      IsUnit x ∧ Normalizes (LinearMap.range (ι Q) : Set (CliffordAlgebra Q)) x := by
  have key : ∀ u ∈ lipschitzGroup Q, ∀ v ∈ LinearMap.range (ι Q), ∃ w ∈ LinearMap.range (ι Q),
      (u : CliffordAlgebra Q) * v = w * u := by
    rintro u hu _ ⟨v, rfl⟩
    refine ⟨_, lipschitzGroup.conjAct_smul_ι_mem_range_ι hu v, ?_⟩
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.inv_mul_cancel_right]
  refine ⟨?_, fun ⟨⟨u, hu⟩, h⟩ => ⟨u, mem_lipschitzGroup_of_mem_even hQ (hu ▸ hx) fun v => ?_, hu⟩⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.isUnit, key u hu, fun w hw => ?_⟩
    obtain ⟨v, hv, h⟩ := key u⁻¹ (inv_mem hu) w hw
    refine ⟨v, hv, ?_⟩
    rw [← Units.inv_mul_cancel_right v u, ← h, ← mul_assoc, Units.mul_inv_cancel_left]
  · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h.1 (ι Q v) ⟨v, rfl⟩
    exact ⟨w, hu ▸ hw⟩

end Lipschitz

end ComplementaryLemmas.Clifford
