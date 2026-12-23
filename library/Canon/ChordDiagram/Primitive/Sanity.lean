/-
Tests for the coproduct and the primitive elements of unframed chord diagrams.
-/
import Canon.ChordDiagram.Primitive
import Canon.ChordDiagram.Coproduct.Sanity
import Canon.ChordDiagram.Space.Sanity
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.Lemmas.ChordDiagram.ReducedBialgebra
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.ReducedSmall
import Canon.Lemmas.ChordDiagram.FramedPrimitive
import Canon.RingTheory.HopfAlgebra.Graded.PrimitiveProjection

/-!
# Tests for primitive unframed chord diagrams

* The coproduct is `∑ D_J ⊗ D_J̄` on the classes of diagrams, commutes with the projection from
  framed chord diagrams, is multiplicative and cocommutative, and keeps the diagram without
  chords group-like.
* Values: `P_0 = 0`, `P_1 = 0`, `P_2 = A_2` and `P_3 = A_3`, both of dimension one, as in the
  table of Chmutov, Duzhin and Mostovoy from degree two on.
* What fails: the unit is not primitive, the crossing diagram is not of degree three, and its
  square is not primitive, so `P_4` is smaller than `A_4`.
* The coproduct makes a bialgebra, whose primitive elements of degree `n` are `P_n`; the `P_n`
  together span all its primitive elements.
* The framed primitives of degree `n`, in the sense of `GradedBialgebra.primitiveComponent`, go
  onto the primitives of degree `n`, one to one for `n ≥ 2`; in degree one the framed space
  contains the diagram with one chord, which is lost.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

namespace PrimitiveSanity

variable (R : Type*) [CommRing R]

/-- The coproduct commutes with the projection from framed chord diagrams. -/
theorem comul_toReduced {k : ℕ} (x : Space R k) :
    ReducedSpace.comul R k (Space.toReduced R k x)
      = TensorProduct.map (Space.toReduced R k) (Space.toReduced R k) (comul R k x) :=
  ReducedSpace.comul_toReduced R x

/-- The formula of the source: the class of the diagram with Gauss code `w` goes to the sum over
all sets `J` of its chords of the class of `D_J` tensor the class of `D_J̄`. -/
theorem comul_of_mk {k : ℕ} {w : Fin k → List ℕ} (hw : IsCode w) :
    ReducedSpace.comul R k (ReducedSpace.of R (OnCircles.mk w hw))
      = ∑ J ∈ (flat w).toFinset.powerset,
          ReducedSpace.of R (OnCircles.mk (restrict w J) (hw.restrict J))
            ⊗ₜ[R] ReducedSpace.of R
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)) := by
  rw [← Space.toReduced_of, comul_toReduced, ChordDiagram.comul_of_mk R hw, map_sum]
  simp only [TensorProduct.map_tmul, Space.toReduced_of]

/-- The coproduct of a product is the product of the coproducts. -/
theorem comul_mul (x y : ReducedSpace R 1) :
    ReducedSpace.comul R 1 (x * y) = ReducedSpace.comul R 1 x * ReducedSpace.comul R 1 y := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R y
  rw [← Space.toReduced_mul, comul_toReduced, comul_toReduced, comul_toReduced,
    ChordDiagram.comul_mul, Space.map_toReduced_mul]

/-- The diagram without chords is group-like. -/
theorem comul_one :
    ReducedSpace.comul R 1 (1 : ReducedSpace R 1)
      = (1 : ReducedSpace R 1) ⊗ₜ[R] (1 : ReducedSpace R 1) := by
  rw [← Space.toReduced_one, comul_toReduced, ChordDiagram.comul_one, TensorProduct.map_tmul]

/-- The coproduct is cocommutative. -/
theorem comm_comul {k : ℕ} (x : ReducedSpace R k) :
    TensorProduct.comm R (ReducedSpace R k) (ReducedSpace R k) (ReducedSpace.comul R k x)
      = ReducedSpace.comul R k x := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
  rw [comul_toReduced]
  conv_rhs => rw [← ChordDiagram.comm_comul R a]
  induction comul R k a using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The coproduct is coassociative: unframed chord diagrams form a bialgebra. -/
theorem comul_coassoc (x : ReducedSpace R 1) :
    TensorProduct.assoc R (ReducedSpace R 1) (ReducedSpace R 1) (ReducedSpace R 1)
        (LinearMap.rTensor (ReducedSpace R 1) (ReducedSpace.comul R 1) (ReducedSpace.comul R 1 x))
      = LinearMap.lTensor (ReducedSpace R 1) (ReducedSpace.comul R 1)
          (ReducedSpace.comul R 1 x) :=
  Coalgebra.coassoc_apply x

/-- The coproduct has a counit: erasing the first factor by the coefficient of the diagram
without chords gives the element back. -/
theorem counit_comul (x : ReducedSpace R 1) :
    LinearMap.rTensor (ReducedSpace R 1) (ReducedSpace.counit R) (ReducedSpace.comul R 1 x)
      = (1 : R) ⊗ₜ[R] x :=
  Coalgebra.rTensor_counit_comul x

/-- `P_n` is the degree-`n` part of the primitive elements of the bialgebra of unframed chord
diagrams, in the sense of `Bialgebra.primitiveSubmodule`. -/
theorem primitivePart_eq_degree_inf_primitiveSubmodule (n : ℕ) :
    ReducedSpace.primitivePart R n
      = ReducedSpace.degree R 1 n ⊓ Bialgebra.primitiveSubmodule R (ReducedSpace R 1) :=
  ReducedSpace.primitivePart_eq_degree_inf R n

/-- The definition read on elements: degree `n` and `δ(x) = x ⊗ 1 + 1 ⊗ x`. -/
theorem mem_primitivePart_iff {n : ℕ} {x : ReducedSpace R 1} :
    x ∈ ReducedSpace.primitivePart R n ↔ x ∈ ReducedSpace.degree R 1 n ∧
      ReducedSpace.comul R 1 x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x := by
  rw [ReducedSpace.primitivePart, Submodule.mem_inf, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [sub_sub, sub_eq_zero]

/-- The framed primitives of degree `n` go to primitive unframed diagrams of degree `n`. -/
theorem map_primitiveComponent_le (n : ℕ) :
    (GradedBialgebra.primitiveComponent (Space.degree R 1) n).map (Space.toReduced R 1)
      ≤ ReducedSpace.primitivePart R n := by
  rintro _ ⟨x, ⟨hd, hp⟩, rfl⟩
  refine (mem_primitivePart_iff R).mpr ⟨?_, ?_⟩
  · rw [ReducedSpace.degree_eq_map]
    exact ⟨x, hd, rfl⟩
  · have h : comul R 1 x = (1 : Space R 1) ⊗ₜ[R] x + x ⊗ₜ[R] (1 : Space R 1) := hp
    rw [comul_toReduced, h, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Space.toReduced_one, add_comm]

/-- The projection maps the framed primitives of degree `n` onto `P_n`. -/
theorem map_primitiveComponent_eq (n : ℕ) :
    (GradedBialgebra.primitiveComponent (Space.degree R 1) n).map (Space.toReduced R 1)
      = ReducedSpace.primitivePart R n := by
  refine le_antisymm (map_primitiveComponent_le R n) fun y hy => ?_
  obtain ⟨hd, hp⟩ := (mem_primitivePart_iff R).mp hy
  refine ⟨unframedSection R 1 y, ⟨unframedSection_mem_degree R hd, ?_⟩,
    toReduced_unframedSection R y⟩
  exact (comul_unframedSection R hp).trans (add_comm _ _)

/-- From degree two on the projection is one to one on the framed primitives, so that `P_n` is a
copy of the space of primitive elements of degree `n` of the framed algebra. -/
theorem bijOn_primitiveComponent {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    Set.BijOn (Space.toReduced K 1) (GradedBialgebra.primitiveComponent (Space.degree K 1) n)
      (ReducedSpace.primitivePart K n) := by
  refine ⟨fun x hx => map_primitiveComponent_le K n ⟨x, hx, rfl⟩, fun x hx x' hx' h => ?_,
    fun y hy => (map_primitiveComponent_eq K n).ge hy⟩
  obtain ⟨hd, hp⟩ := sub_mem hx hx'
  have hp' : comul K 1 (x - x') = (1 : Space K 1) ⊗ₜ[K] (x - x') + (x - x') ⊗ₜ[K] 1 := hp
  refine sub_eq_zero.mp ?_
  rw [← deframe_eq_self_of_comul_eq hn hd (hp'.trans (add_comm _ _)),
    ← unframedSection_toReduced, map_sub, h, sub_self, map_zero]

/-- In degree one the framed algebra has the primitive element `Θ`, which the projection kills. -/
theorem theta_mem_primitiveComponent_one [Nontrivial R] :
    Space.of R (OnCircles.mk ![[0, 0]] (by decide))
        ∈ GradedBialgebra.primitiveComponent (Space.degree R 1) 1
      ∧ Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ≠ 0
      ∧ Space.toReduced R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  refine ⟨⟨?_, (comul_of_one_chord R).trans (add_comm _ _)⟩, fun h => ?_, Space.toReduced_theta R⟩
  · simpa using Space.theta_pow_mem_degree R 1
  · have h1 := congrArg (Space.orderCount R 1 1) h
    rw [Space.orderCount_of, OnCircles.order_theta, if_pos rfl, map_zero] at h1
    exact one_ne_zero h1

/-- The coproduct respects the grading: a class of degree `n` goes to the sum of the tensor
products of the parts of degrees `p` and `n - p`. -/
theorem comul_mem_iSup_range_map {k n : ℕ} {x : ReducedSpace R k}
    (hx : x ∈ ReducedSpace.degree R k n) :
    ReducedSpace.comul R k x ∈ ⨆ p : Fin (n + 1), LinearMap.range
      (TensorProduct.map (ReducedSpace.degree R k p).subtype
        (ReducedSpace.degree R k (n - p)).subtype) := by
  rw [ReducedSpace.degree_eq_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [comul_toReduced]
  have h := Submodule.mem_map_of_mem
    (f := TensorProduct.map (Space.toReduced R k) (Space.toReduced R k))
    (ChordDiagram.comul_mem_iSup_range_map R ha)
  rw [Submodule.map_iSup] at h
  revert h
  refine SetLike.le_def.mp (iSup_mono fun p => ?_) (x := _)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add]; exact Submodule.add_mem _ hu hv
  | tmul u v =>
    refine ⟨⟨Space.toReduced R k u, ?_⟩ ⊗ₜ ⟨Space.toReduced R k v, ?_⟩, by simp⟩
    · rw [ReducedSpace.degree_eq_map]; exact Submodule.mem_map_of_mem u.2
    · rw [ReducedSpace.degree_eq_map]; exact Submodule.mem_map_of_mem v.2

/-- The class of the crossing diagram. -/
theorem comul_cross :
    ReducedSpace.comul ℚ 1 (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ⊗ₜ[ℚ] 1
        + 1 ⊗ₜ[ℚ] ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [← Space.toReduced_of, comul_toReduced, CoproductSanity.comul_cross]
  simp only [map_add, map_nsmul, TensorProduct.map_tmul, Space.toReduced_of,
    SpaceSanity.reduced_of_one_chord, TensorProduct.zero_tmul, smul_zero, add_zero]
  rw [ReducedSpace.of_emptyWord]

/-- The crossing diagram is a nonzero primitive element of degree two. -/
theorem cross_mem_primitivePart :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ∈ ReducedSpace.primitivePart ℚ 2
      ∧ ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ≠ 0 :=
  ⟨(mem_primitivePart_iff ℚ).mpr ⟨SpaceSanity.reduced_of_cross_mem_degree, comul_cross⟩,
    SpaceSanity.reduced_of_cross_ne_zero⟩

/-- The crossing diagram is not a primitive element of degree three: the degree is part of the
notion. -/
theorem cross_not_mem_primitivePart_three :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
      ∉ ReducedSpace.primitivePart ℚ 3 :=
  fun h => SpaceSanity.reduced_of_cross_not_mem_degree ((mem_primitivePart_iff ℚ).mp h).1

/-- The functional that takes the coefficient of the crossing diagram in both factors. -/
def crossCrossCoeff : ReducedSpace ℚ 1 ⊗[ℚ] ReducedSpace ℚ 1 →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map SpaceSanity.crossCoeffReduced
    SpaceSanity.crossCoeffReduced

/-- The coproduct of the square of the crossing diagram, with the coefficient `2` of the term that
splits it. -/
theorem comul_cross_sq :
    ReducedSpace.comul ℚ 1
        (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ^ 2)
      = (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ^ 2) ⊗ₜ[ℚ] 1
        + 2 • (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          ⊗ₜ[ℚ] ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        + 1 ⊗ₜ[ℚ] (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ^ 2) := by
  rw [sq, comul_mul, comul_cross]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- The example of three chords, one crossing the other two: each of the six middle terms has an
isolated chord, so only the two outer terms are left. -/
theorem comul_chain :
    ReducedSpace.comul ℚ 1 (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)))
      = ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) ⊗ₜ[ℚ] 1
        + 1 ⊗ₜ[ℚ] ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) := by
  rw [← Space.toReduced_of, comul_toReduced, CoproductSanity.comul_three]
  simp only [map_add, map_nsmul, TensorProduct.map_tmul, Space.toReduced_of,
    SpaceSanity.reduced_of_one_chord, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    smul_zero, add_zero]
  rw [ReducedSpace.of_emptyWord]

/-- The bialgebra is connected: degree zero is spanned by the unit. -/
theorem degree_zero_eq_span_one :
    ReducedSpace.degree ℚ 1 0 = Submodule.span ℚ {(1 : ReducedSpace ℚ 1)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rw [(SpaceSanity.order_eq_zero_iff D).mp hD, ReducedSpace.of_emptyWord]
    exact Submodule.mem_span_singleton_self _
  · rintro _ rfl
    exact Submodule.subset_span ⟨_, (SpaceSanity.order_eq_zero_iff _).mpr rfl,
      ReducedSpace.of_emptyWord ℚ⟩

/-- The counit law on the other side. -/
theorem comul_counit (x : ReducedSpace R 1) :
    LinearMap.lTensor (ReducedSpace R 1) (ReducedSpace.counit R) (ReducedSpace.comul R 1 x)
      = x ⊗ₜ[R] (1 : R) :=
  Coalgebra.lTensor_counit_comul x

/-- The unit is not primitive. -/
theorem one_not_mem_primitivePart : (1 : ReducedSpace ℚ 1) ∉ ReducedSpace.primitivePart ℚ 0 := by
  intro h
  have h1 := ((mem_primitivePart_iff ℚ).mp h).2
  rw [comul_one] at h1
  have h2 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map SpaceSanity.orderZeroReduced
    SpaceSanity.orderZeroReduced) h1
  have e : SpaceSanity.orderZeroReduced (1 : ReducedSpace ℚ 1) = 1 := by
    rw [ReducedSpace.one_eq_of, SpaceSanity.orderZeroReduced_of]
    exact if_pos (by decide)
  simp [e] at h2

/-- The square of the crossing diagram has degree four and is not primitive: its coproduct
contains twice the crossing diagram tensor itself. -/
theorem cross_sq_not_mem_primitivePart :
    ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ^ 2
        ∈ ReducedSpace.degree ℚ 1 4
      ∧ ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ^ 2
        ∉ ReducedSpace.primitivePart ℚ 4 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [sq]
    exact SetLike.GradedMul.mul_mem (A := ReducedSpace.degree ℚ 1) (i := 2) (j := 2)
      SpaceSanity.reduced_of_cross_mem_degree SpaceSanity.reduced_of_cross_mem_degree
  · have h1 := ((mem_primitivePart_iff ℚ).mp h).2
    rw [sq, comul_mul, comul_cross] at h1
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h1
    have e1 : SpaceSanity.crossCoeffReduced (1 : ReducedSpace ℚ 1) = 0 := by
      rw [ReducedSpace.one_eq_of, SpaceSanity.crossCoeffReduced_of]
      exact if_neg (by decide)
    have eX : SpaceSanity.crossCoeffReduced
        (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 := by
      rw [SpaceSanity.crossCoeffReduced_of, if_pos rfl]
    have h2 := congrArg crossCrossCoeff h1
    simp [crossCrossCoeff, e1, eX] at h2

/-- `P_0 = 0`. -/
theorem primitivePart_zero : ReducedSpace.primitivePart ℚ 0 = ⊥ := by
  have hspan := degree_zero_eq_span_one.le
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  obtain ⟨hd, -⟩ := (mem_primitivePart_iff ℚ).mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan hd)
  by_contra hc
  have hc' : c ≠ 0 := fun h => hc (by rw [h, zero_smul])
  refine one_not_mem_primitivePart ?_
  have h := (ReducedSpace.primitivePart ℚ 0).smul_mem c⁻¹ hx
  rwa [inv_smul_smul₀ hc'] at h

/-- `P_1 = 0` in the unframed algebra. -/
theorem primitivePart_one : ReducedSpace.primitivePart ℚ 1 = ⊥ := by
  rw [ReducedSpace.primitivePart, SpaceSanity.reduced_degree_one, bot_inf_eq]

/-- `P_2` is all of `A_2` and has dimension one. -/
theorem finrank_primitivePart_two :
    Module.finrank ℚ (ReducedSpace.primitivePart ℚ 2) = 1 := by
  have h : ReducedSpace.primitivePart ℚ 2 = ReducedSpace.degree ℚ 1 2 := by
    refine le_antisymm inf_le_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨D, hD, rfl⟩
    rcases (SpaceSanity.order_eq_two_iff D).mp hD with rfl | rfl
    · exact cross_mem_primitivePart.1
    · rw [SpaceSanity.reduced_of_eq_zero (D := OnCircles.mk ![[0, 0, 1, 1]] (by decide))
        (by decide)]
      exact Submodule.zero_mem _
  rw [h, SpaceSanity.finrank_reduced_degree_two]

/-- `P_3` is all of `A_3` and has dimension one: the chord that crosses two others is primitive,
although its framed coproduct has six terms. -/
theorem finrank_primitivePart_three :
    Module.finrank ℚ (ReducedSpace.primitivePart ℚ 3) = 1 := by
  have hchain : ReducedSpace.of ℚ SpaceSanity.chain ∈ ReducedSpace.primitivePart ℚ 3 := by
    refine (mem_primitivePart_iff ℚ).mpr ⟨Submodule.subset_span ⟨_, by decide +kernel, rfl⟩, ?_⟩
    have e : SpaceSanity.chain = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) := by
      decide +kernel
    rw [e]
    exact comul_chain
  have h : ReducedSpace.primitivePart ℚ 3 = ReducedSpace.degree ℚ 1 3 := by
    refine le_antisymm inf_le_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨D, hD, rfl⟩
    rcases (SpaceSanity.order_eq_three_iff D).mp hD with rfl | rfl | rfl | rfl | rfl
    · rw [SpaceSanity.reduced_of_eq_zero (D := SpaceSanity.threeApart) (by decide +kernel)]
      exact Submodule.zero_mem _
    · rw [SpaceSanity.reduced_of_eq_zero (D := SpaceSanity.threeParallel) (by decide +kernel)]
      exact Submodule.zero_mem _
    · rw [SpaceSanity.reduced_of_eq_zero (D := SpaceSanity.crossingApart) (by decide +kernel)]
      exact Submodule.zero_mem _
    · exact hchain
    · rw [SpaceSanity.reduced_of_triangle]
      exact Submodule.smul_mem _ _ hchain
  rw [h, SpaceSanity.finrank_reduced_degree_three]

/-! ### The primitive subspace is the sum of its parts -/

/-- The component of degree `n` of an unframed chord diagram: the diagrams of order `n` are kept
and those of other orders go to zero. -/
def component (k n : ℕ) : ReducedSpace R k →ₗ[R] ReducedSpace R k :=
  Submodule.mapQ (fourTerm R k ⊔ oneTerm R k) (fourTerm R k ⊔ oneTerm R k)
    (SpaceSanity.orderPart R k n)
    (sup_le (fun _ hx => Submodule.mem_sup_left (SpaceSanity.orderPart_mem_fourTerm R n hx))
      fun _ hx => Submodule.mem_sup_right (SpaceSanity.orderPart_mem_oneTerm R n hx))

theorem component_of {k : ℕ} (n : ℕ) (D : OnCircles k) :
    component R k n (ReducedSpace.of R D) = if D.order = n then ReducedSpace.of R D else 0 := by
  change Submodule.Quotient.mk (SpaceSanity.orderPart R k n (Finsupp.single D 1)) = _
  rw [SpaceSanity.orderPart_single]
  split_ifs <;> rfl

/-- The component of total degree `n` in the tensor square. -/
def squareComponent (k n : ℕ) :
    ReducedSpace R k ⊗[R] ReducedSpace R k →ₗ[R] ReducedSpace R k ⊗[R] ReducedSpace R k :=
  ∑ p ∈ Finset.range (n + 1), TensorProduct.map (component R k p) (component R k (n - p))

theorem squareComponent_of {k : ℕ} (n : ℕ) (A B : OnCircles k) :
    squareComponent R k n (ReducedSpace.of R A ⊗ₜ[R] ReducedSpace.of R B) =
      if A.order + B.order = n then ReducedSpace.of R A ⊗ₜ[R] ReducedSpace.of R B else 0 := by
  rw [squareComponent, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul, component_of]
  by_cases h : A.order + B.order = n
  · rw [if_pos h, Finset.sum_eq_single A.order, if_pos rfl, if_pos (by omega)]
    · intro p _ hp
      rw [if_neg (Ne.symm hp), TensorProduct.zero_tmul]
    · exact fun hA => absurd (Finset.mem_range.mpr (by omega)) hA
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_range] at hp
    by_cases hA : A.order = p
    · rw [if_neg (show ¬ B.order = n - p by omega), TensorProduct.tmul_zero]
    · rw [if_neg hA, TensorProduct.zero_tmul]

/-- The coproduct commutes with taking the components of a degree. -/
theorem comul_component {k : ℕ} (n : ℕ) (x : ReducedSpace R k) :
    ReducedSpace.comul R k (component R k n x) =
      squareComponent R k n (ReducedSpace.comul R k x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R x
  have h : ReducedSpace.comul R k ∘ₗ component R k n ∘ₗ Space.toReduced R k =
      squareComponent R k n ∘ₗ ReducedSpace.comul R k ∘ₗ Space.toReduced R k := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    simp only [LinearMap.comp_apply, Space.toReduced_of]
    rw [component_of, apply_ite (ReducedSpace.comul R k), map_zero, comul_of_mk, map_sum]
    have hord : ∀ J ∈ (flat w).toFinset.powerset,
        (OnCircles.mk (restrict w J) (hw.restrict J)).order
          + (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)).order
          = (OnCircles.mk w hw).order := by
      intro J hJ
      rw [OnCircles.order_mk_restrict hw (Finset.mem_powerset.mp hJ),
        OnCircles.order_mk_restrict hw Finset.sdiff_subset, OnCircles.order_mk_eq_card,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ),
        Nat.add_sub_of_le (Finset.card_le_card (Finset.mem_powerset.mp hJ))]
    simp only [squareComponent_of]
    split_ifs with h
    · exact Finset.sum_congr rfl fun J hJ => (if_pos ((hord J hJ).trans h)).symm
    · exact (Finset.sum_eq_zero fun J hJ => if_neg fun e => h ((hord J hJ).symm.trans e)).symm
  exact LinearMap.congr_fun h a

theorem component_one {n : ℕ} (hn : n ≠ 0) : component R 1 n (1 : ReducedSpace R 1) = 0 := by
  rw [ReducedSpace.one_eq_of, component_of, if_neg]
  intro h
  exact hn (h.symm.trans (by decide))

theorem component_one_zero : component R 1 0 (1 : ReducedSpace R 1) = 1 := by
  rw [ReducedSpace.one_eq_of, component_of, if_pos (by decide)]

theorem component_of_mem_degree (n : ℕ) {x : ReducedSpace R 1}
    (hx : x ∈ ReducedSpace.degree R 1 n) : component R 1 n x = x := by
  refine Submodule.span_induction (p := fun x _ => component R 1 n x = x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [component_of, if_pos (show D.order = n from hD)]
  · exact map_zero _
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro r x _ hx
    rw [map_smul, hx]

theorem component_of_mem_degree_ne {m n : ℕ} (hmn : m ≠ n) {x : ReducedSpace R 1}
    (hx : x ∈ ReducedSpace.degree R 1 m) : component R 1 n x = 0 := by
  refine Submodule.span_induction (p := fun x _ => component R 1 n x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [component_of, if_neg fun h => hmn ((show D.order = m from hD).symm.trans h)]
  · exact map_zero _
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [map_smul, hx, smul_zero]

theorem component_mem_degree (n : ℕ) (x : ReducedSpace R 1) :
    component R 1 n x ∈ ReducedSpace.degree R 1 n := by
  have h : x ∈ ⨆ m, ReducedSpace.degree R 1 m := by
    rw [(SpaceSanity.isInternal_reduced_degree R 1).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (ReducedSpace.degree R 1)
    (motive := fun y => component R 1 n y ∈ ReducedSpace.degree R 1 n) h (fun m y hy => ?_) ?_ ?_
  · by_cases hm : m = n
    · subst hm
      rwa [component_of_mem_degree R m hy]
    · rw [component_of_mem_degree_ne R hm hy]
      exact Submodule.zero_mem _
  · simp
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- Each component of a primitive element is primitive. -/
theorem component_mem_primitivePart (n : ℕ) {x : ReducedSpace R 1}
    (hx : ReducedSpace.comul R 1 x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    component R 1 n x ∈ ReducedSpace.primitivePart R n := by
  refine (mem_primitivePart_iff R).mpr ⟨component_mem_degree R n x, ?_⟩
  rw [comul_component, hx, map_add, squareComponent, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [TensorProduct.map_tmul]
  rw [Finset.sum_eq_single n, Finset.sum_eq_single 0, Nat.sub_self, Nat.sub_zero,
    component_one_zero]
  · intro p _ hp
    rw [component_one R hp, TensorProduct.zero_tmul]
  · simp
  · intro p hp hne
    rw [Finset.mem_range] at hp
    rw [component_one R (show n - p ≠ 0 by omega), TensorProduct.tmul_zero]
  · simp

/-- The parts `P_n` together make up the whole primitive subspace of the bialgebra: the subspace
is homogeneous, so nothing is lost by giving it degree by degree. -/
theorem iSup_primitivePart :
    ⨆ n, ReducedSpace.primitivePart R n
      = Bialgebra.primitiveSubmodule R (ReducedSpace R 1) := by
  refine le_antisymm (iSup_le fun n => ?_) fun x hx => ?_
  · rw [primitivePart_eq_degree_inf_primitiveSubmodule]
    exact inf_le_right
  · have hx' : ReducedSpace.comul R 1 x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x := hx
    have htop := (SpaceSanity.isInternal_reduced_degree R 1).submodule_iSup_eq_top
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp
      (htop.symm ▸ Submodule.mem_top : x ∈ ⨆ n, ReducedSpace.degree R 1 n)
    change (∑ i ∈ c.support, c i) ∈ _
    refine Submodule.sum_mem _ fun i hi => ?_
    have e : component R 1 i (c.sum fun _ y => y) = c i := by
      rw [Finsupp.sum, map_sum, Finset.sum_eq_single i]
      · exact component_of_mem_degree R i (hc i)
      · exact fun m _ hm => component_of_mem_degree_ne R hm (hc m)
      · intro h
        rw [Finsupp.notMem_support_iff.mp h, map_zero]
    exact Submodule.mem_iSup_of_mem i (e ▸ component_mem_primitivePart R i hx')

end PrimitiveSanity

end ChordDiagram

end
